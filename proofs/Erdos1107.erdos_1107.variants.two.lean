import FormalConjectures.ErdosProblems.«1107»
import Mathlib

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2
open Filter Finset
def H1:Prop:=∀ᶠ s:ℕ in atTop,Squarefree s →
  ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧s=S.sum
def H2:Prop :=
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  ∀ s:ℕ,Squarefree s → ¬ R s → ∀ᶠ p:ℕ in atTop,p.Prime → R (s*p^2)
def H3:Prop :=
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  ∀ s p:ℕ,Squarefree s → p.Prime → ¬ R (s*p^2) → ∃ e:ℕ,R (s*(p^e)^2)
lemma kernel_decomposition (n:ℕ) (hn:0 < n):∃ s m:ℕ,Squarefree s∧n=s*m^2:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs:Squarefree n
    · exact ⟨n,1,hs,by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p,hp,a,ha⟩:=hs
      have ha0:0 < a:=by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha; omega
      have hlt:a < n:=by
        rw [ha]
        exact lt_mul_of_one_lt_left ha0 (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
      obtain ⟨s,m,hs,hm⟩:=ih a hlt ha0
      exact ⟨s,p*m,hs,by rw [ha,hm]; ring⟩
lemma full_mul_square {n:ℕ} (h:Nat.Full 2 n) (m:ℕ):Nat.Full 2 (n*m^2):=by
  intro p hp
  obtain ⟨pp,hd,hn⟩:=Nat.mem_primeFactors.mp hp
  rcases pp.dvd_mul.mp hd with hd|hd
  · exact dvd_mul_of_dvd_left (h p (Nat.mem_primeFactors.mpr ⟨pp,hd,left_ne_zero_of_mul hn⟩)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow hd) 2) _
lemma scale_rep (x m:ℕ) (h:∃ S:Multiset ℕ,S.card ≤ 3 ∧
    (∀ t∈S,Nat.Full 2 t)∧x=S.sum) :
    ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x*m^2=S.sum:=by
  obtain ⟨S,hS,hf,rfl⟩:=h
  refine ⟨S.map (· * m^2),by simpa using hS,?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩:=Multiset.mem_map.mp ht
    exact full_mul_square (hf a ha) m
  · simpa using (Multiset.sum_map_mul_right (s:=S) (f:=id) (a:=m^2)).symm
lemma eventual_of_prime_tests (P:ℕ → Prop) (up:∀ a b,a∣b → P a → P b)
    (primes:∀ᶠ p:ℕ in atTop,p.Prime → P p)
    (towers:∀ p:ℕ,p.Prime → ∃ e:ℕ,P (p^e)):∀ᶠ m:ℕ in atTop,P m:=by
  classical
  obtain ⟨B,hB⟩:=eventually_atTop.mp primes
  let S:=(range B).filter Nat.Prime
  have exp:∀ p∈S,∃ e:ℕ,P (p^e):=fun p hp => towers p (mem_filter.mp hp).2
  choose e he using exp
  let f (p:ℕ):=if hp:p∈S then e p hp else 0
  let limit:=∏ p∈S,p^(f p)
  filter_upwards [eventually_gt_atTop limit] with m hm
  by_contra hbad
  have hm0:m ≠ 0:=by omega
  have sub:m.primeFactors ⊆ S:=by
    intro p hp
    obtain ⟨pp,hd,_⟩:=Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by
      by_contra! h
      exact hbad (up _ _ hd (hB p h pp))),pp⟩
  have powbound (p) (hp:p∈m.primeFactors):m.factorization p ≤ f p:=by
    by_contra! h
    have hit:P (p^(f p)):=by simpa [f,sub hp] using he p (sub hp)
    exact hbad (up _ _ ((pow_dvd_pow p h.le).trans (Nat.ordProj_dvd m p)) hit)
  have hd:m∣limit:=by
    calc
      m = ∏ p∈m.primeFactors,p^m.factorization p:=Nat.prod_primeFactors_pow_factorization hm0
      _ ∣ ∏ p∈m.primeFactors,p^f p:=Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => pow_dvd_pow p (powbound p hp))
      _ ∣ limit:=Finset.prod_dvd_prod_of_subset _ _ _ sub
  have hpos:0 < limit:=Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  exact (not_le_of_gt hm) (Nat.le_of_dvd hpos hd)
theorem main:H1 → H2 → H3 → ∀ᶠ x:ℕ in Filter.atTop,∃ S:Multiset ℕ,S.card ≤ 3∧(∀ s∈S,(2).Full s)∧x=S.sum:=by
  classical
  intro h1 h2 h3
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  have fixed (s:ℕ) (hs:Squarefree s):∀ᶠ m:ℕ in atTop,R (s*m^2):=by
    by_cases hr:R s
    · exact Eventually.of_forall (fun m => scale_rep s m hr)
    apply eventual_of_prime_tests (fun m => R (s*m^2)) _ (h2 s hs hr)
    · intro p hp
      by_cases hrp:R (s*p^2)
      · exact ⟨1,by simpa using hrp⟩
      · exact h3 s p hs hp hrp
    · rintro a b ⟨u,rfl⟩ ha
      simpa [mul_pow,mul_assoc] using scale_rep _ u ha
  obtain ⟨T,hT⟩:=eventually_atTop.mp h1
  have small (s) (_:s∈range T):∀ᶠ n:ℕ in atTop,Squarefree s →
      ∀ m:ℕ,n=s*m^2 → R n:=by
    by_cases hs:Squarefree s
    · obtain ⟨k,hk⟩:=eventually_atTop.mp (fixed s hs)
      filter_upwards [eventually_gt_atTop (s*k^2)] with n hn _ m he
      subst n
      apply hk
      by_contra! h
      exact (not_le_of_gt hn) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 2))
    · exact Eventually.of_forall fun _ h => (hs h).elim
  filter_upwards [(eventually_all_finset (range T)).mpr small,eventually_gt_atTop 0] with n hsmall hn
  obtain ⟨s,m,hs,he⟩:=kernel_decomposition n hn
  by_cases st:s < T
  · exact hsmall s (mem_range.mpr st) hs m he
  · rw [he]
    exact scale_rep _ _ (hT s (by omega) hs)
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1
def H1:Prop:=∀ n:ℕ,(∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
  ∃ x y z:ℕ,n=x^2+y^2+z^2
def H2:Prop :=
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  ∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 → ¬ R (s*p^2) →
    ∃ e:ℕ,R (s*(p^e)^2)
lemma full_cube_sq (q x:ℕ):Nat.Full 2 (q^3*x^2):=by
  intro r hr
  obtain ⟨hrp,hd,_⟩:=Nat.mem_primeFactors.mp hr
  rcases hrp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left
      ((pow_dvd_pow_of_dvd (hrp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow q (by norm_num))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hrp.dvd_of_dvd_pow h) 2) _
lemma rep3 (c n x y z:ℕ) (h:n=x^2+y^2+z^2) :
    ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧c^3*n=S.sum:=by
  refine ⟨c^3*x^2 ::ₘ c^3*y^2 ::ₘ c^3*z^2 ::ₘ 0,by simp,?_,?_⟩
  · intro t ht
    simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact full_cube_sq _ _
  · subst h
    simp only [Multiset.sum_cons,Multiset.sum_zero]
    ring
theorem main:H1 → H2 → OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3:=by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3
  dsimp only at h2 ⊢
  intro s p hs hp hR
  have e2:(2:ℕ)^2=4:=by norm_num
  have key:∃ a b:ℕ,s*p^2=4^a*(8*b+7):=by
    by_contra hne
    push_neg at hne
    obtain ⟨x,y,z,h⟩:=h1 _ hne
    obtain ⟨S,hS1,hS2,hS3⟩:=rep3 1 _ x y z h
    exact hR ⟨S,hS1,hS2,by rw [← hS3]; ring⟩
  obtain ⟨a,b,hab⟩:=key
  have hs4:¬ 4∣s:=by
    rintro ⟨k,hk⟩
    have:=hs 2 ⟨k,by omega⟩
    simp at this
  rcases hp.eq_two_or_odd with rfl | hodd
  ·
    rw [e2] at hab
    have hs7:s % 8=7:=by
      rcases a with _ | a
      · rw [pow_zero,one_mul] at hab; omega
      · have hs':s=4^a*(8*b+7) :=
          Nat.eq_of_mul_eq_mul_right (by norm_num:0 < 4) (by rw [hab,pow_succ]; ring)
        rcases a with _ | a
        · rw [pow_zero,one_mul] at hs'; omega
        · exact absurd ⟨4^a*(8*b+7),by rw [hs',pow_succ]; ring⟩ hs4
    have hne:∀ a' b':ℕ,8*s ≠ 4^a'*(8*b'+7):=by
      intro a' b' h
      rcases a' with _ | _ | a'
      · rw [pow_zero,one_mul] at h; omega
      · rw [zero_add,pow_one] at h; omega
      · obtain ⟨k,hk⟩:∃ k,4^(a'+1+1)*(8*b'+7)=16*k :=
          ⟨4^a'*(8*b'+7),by ring⟩
        rw [hk] at h; omega
    obtain ⟨x,y,z,h⟩:=h1 _ hne
    obtain ⟨S,hS1,hS2,hS3⟩:=rep3 2 _ x y z h
    exact ⟨3,S,hS1,hS2,by rw [← hS3]; ring⟩
  ·
    have hp8:p % 8=1∨p % 8=3∨p % 8=5∨p % 8=7:=by omega
    have hp2:p^2 % 8=1:=by
      rcases hp8 with h | h | h | h <;> simp [Nat.pow_mod,h]
    have hmod8:(s*p^2) % 8=s % 8:=by
      rw [Nat.mul_mod,hp2,mul_one,Nat.mod_mod]
    have hs7:s % 8=7:=by
      rcases a with _ | a
      · rw [pow_zero,one_mul] at hab; omega
      · have h4:4∣s*p^2:=⟨4^a*(8*b+7),by rw [hab,pow_succ]; ring⟩
        omega
    by_cases h1p:p % 8=1
    · exact h2 s p hs hp hs7 h1p hR
    · have hc:p % 8=3∨p % 8=5∨p % 8=7:=by omega
      have hm:(s*p^3) % 8=5∨(s*p^3) % 8=3∨(s*p^3) % 8=1:=by
        rcases hc with h | h | h
        · left; simp [Nat.mul_mod,Nat.pow_mod,hs7,h]
        · right; left; simp [Nat.mul_mod,Nat.pow_mod,hs7,h]
        · right; right; simp [Nat.mul_mod,Nat.pow_mod,hs7,h]
      have hne:∀ a' b':ℕ,s*p^3 ≠ 4^a'*(8*b'+7):=by
        intro a' b' h
        rcases a' with _ | a'
        · rw [pow_zero,one_mul] at h; omega
        · have h4:4∣s*p^3:=⟨4^a'*(8*b'+7),by rw [h,pow_succ]; ring⟩
          omega
      obtain ⟨x,y,z,h⟩:=h1 _ hne
      obtain ⟨S,hS1,hS2,hS3⟩:=rep3 p _ x y z h
      exact ⟨3,S,hS1,hS2,by rw [← hS3]; ring⟩
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1
def H1:Prop :=
  (∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 →
    (∀ a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3 ≠ s*p^2) →
    ∃ e a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3=s*(p^e)^2) →
  (
    let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
    ∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 → ¬ R (s*p^2) →
      ∃ e:ℕ,R (s*(p^e)^2)
  )
def H2:Prop :=
  ∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 →
    (∀ a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3 ≠ s*p^2) →
    ∃ e a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3=s*(p^e)^2
theorem main:H1 → H2 →
    OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H2 :=
  fun h1 h2 => h1 h2
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1

section
namespace Erdos940PrimeMultipliers
def Representable (n:ℕ):Prop:=∃ S:Multiset ℕ,S.card ≤ 3 ∧
  (∀ t∈S,Nat.Full 2 t)∧n=S.sum
theorem full_pow {x k:ℕ} (hk:2 ≤ k):Nat.Full 2 (x^k):=by
  intro p hp
  obtain ⟨hprime,hdiv,_⟩:=Nat.mem_primeFactors.mp hp
  exact (pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hdiv) k)
theorem full_mul {x y:ℕ} (hx:Nat.Full 2 x) (hy:Nat.Full 2 y) :
    Nat.Full 2 (x*y):=by
  intro p hp
  obtain ⟨hprime,hdiv,hne⟩:=Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hdiv with h | h
  · exact dvd_mul_of_dvd_left (hx p (Nat.mem_primeFactors.mpr ⟨hprime,h,left_ne_zero_of_mul hne⟩)) _
  · exact dvd_mul_of_dvd_right (hy p (Nat.mem_primeFactors.mpr ⟨hprime,h,right_ne_zero_of_mul hne⟩)) _
theorem representable_add_add {x y z:ℕ} (hx:Nat.Full 2 x) (hy:Nat.Full 2 y)
    (hz:Nat.Full 2 z):Representable (x+y+z):=by
  refine ⟨x ::ₘ y ::ₘ {z},by simp,?_,by simp [add_assoc]⟩
  intro t ht
  simp only [Multiset.mem_cons,Multiset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz
theorem representable_diagonal {a b c x y z:ℕ} (ha:Nat.Full 2 a)
    (hb:Nat.Full 2 b) (hc:Nat.Full 2 c) :
    Representable (a*x^2+b*y^2+c*z^2) :=
  representable_add_add (full_mul ha (full_pow le_rfl)) (full_mul hb (full_pow le_rfl))
    (full_mul hc (full_pow le_rfl))
theorem representable_of_int_diagonal {n:ℕ} {a b c:ℕ} {x y z:ℤ}
    (ha:Nat.Full 2 a) (hb:Nat.Full 2 b) (hc:Nat.Full 2 c)
    (h:(n:ℤ)=a*x^2+b*y^2+c*z^2):Representable n:=by
  have h':n=a*x.natAbs^2+b*y.natAbs^2+c*z.natAbs^2:=by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq] using h
  rw [h']
  exact representable_diagonal ha hb hc
end Erdos940PrimeMultipliers
namespace ThreeSquaresDirichlet
structure Form where
  a:ℤ
  b:ℤ
  c:ℤ
  e:ℤ
  f:ℤ
  g:ℤ
namespace Form
def eval (F:Form) (x y z:ℤ):ℤ :=
  F.a*x^2+F.b*y^2+F.c*z^2+2*F.e*x*y+2*F.f*x*z+2*F.g*y*z
def determinant (F:Form):ℤ :=
  F.a*F.b*F.c-F.a*F.g^2-F.b*F.f^2-F.c*F.e^2+2*F.e*F.f*F.g
def trace (F:Form):ℤ:=F.a+F.b+F.c
def Valid (n:ℤ) (F:Form):Prop :=
  F.determinant=1 ∧
  (∀ x y z:ℤ,x ≠ 0∨y ≠ 0∨z ≠ 0 → 0 < F.eval x y z) ∧
  ∃ x y z:ℤ,n=F.eval x y z
theorem valid_pos {n:ℤ} {F:Form} (h:F.Valid n):0 < F.a∧0 < F.b∧0 < F.c:=by
  have h₁:=h.2.1 1 0 0 (by simp)
  have h₂:=h.2.1 0 1 0 (by simp)
  have h₃:=h.2.1 0 0 1 (by simp)
  simpa [eval] using And.intro h₁ (And.intro h₂ h₃)
def swap12 (F:Form):Form:=⟨F.b,F.a,F.c,F.e,F.g,F.f⟩
def swap23 (F:Form):Form:=⟨F.a,F.c,F.b,F.f,F.e,F.g⟩
def shear (F:Form) (u v:ℤ):Form :=
  ⟨F.a,F.b,F.eval u v 1,F.e,F.f+F.a*u+F.e*v,F.g+F.e*u+F.b*v⟩
theorem swap12_valid {n:ℤ} {F:Form} (h:F.Valid n):F.swap12.Valid n:=by
  have he (x y z:ℤ):F.swap12.eval x y z=F.eval y x z:=by simp [swap12,eval]; ring
  refine ⟨?_,?_,?_⟩
  · calc
      F.swap12.determinant=F.determinant:=by simp [swap12,determinant]; ring
      _ = 1:=h.1
  · intro x y z hxyz
    rw [he]
    apply h.2.1
    tauto
  · obtain ⟨x,y,z,heq⟩:=h.2.2
    exact ⟨y,x,z,by simpa only [he] using heq⟩
theorem swap23_valid {n:ℤ} {F:Form} (h:F.Valid n):F.swap23.Valid n:=by
  have he (x y z:ℤ):F.swap23.eval x y z=F.eval x z y:=by simp [swap23,eval]; ring
  refine ⟨?_,?_,?_⟩
  · calc
      F.swap23.determinant=F.determinant:=by simp [swap23,determinant]; ring
      _ = 1:=h.1
  · intro x y z hxyz
    rw [he]
    apply h.2.1
    tauto
  · obtain ⟨x,y,z,heq⟩:=h.2.2
    exact ⟨x,z,y,by simpa only [he] using heq⟩
theorem shear_valid {n:ℤ} {F:Form} (h:F.Valid n) (u v:ℤ):(F.shear u v).Valid n:=by
  have he (x y z:ℤ):(F.shear u v).eval x y z=F.eval (x+u*z) (y+v*z) z:=by
    simp [shear,eval]
    ring
  refine ⟨?_,?_,?_⟩
  · calc
      (F.shear u v).determinant=F.determinant:=by simp [shear,determinant,eval]; ring
      _ = 1:=h.1
  · intro x y z hxyz
    rw [he]
    apply h.2.1
    by_cases hz:z=0
    · simpa [hz] using hxyz
    · exact Or.inr (Or.inr hz)
  · obtain ⟨x,y,z,heq⟩:=h.2.2
    refine ⟨x-u*z,y-v*z,z,?_⟩
    simpa only [he,sub_add_cancel] using heq
def Minimal (n:ℤ) (F:Form):Prop:=F.Valid n ∧ ∀ G:Form,G.Valid n → F.trace ≤ G.trace
theorem exists_minimal {n:ℤ} {F:Form} (h:F.Valid n):∃ G:Form,G.Minimal n:=by
  classical
  let P (k:ℕ):=∃ G:Form,G.Valid n∧G.trace.toNat=k
  have hP:∃ k,P k:=⟨F.trace.toNat,F,h,rfl⟩
  obtain ⟨G,hG,hgt⟩:=Nat.find_spec hP
  refine ⟨G,hG,fun K hK => ?_⟩
  have hk:Nat.find hP ≤ K.trace.toNat:=Nat.find_min' hP ⟨K,hK,rfl⟩
  rw [← hgt] at hk
  have hGp:=valid_pos hG
  have hKp:=valid_pos hK
  unfold trace at *
  omega
theorem minimal_swap12 {n:ℤ} {F:Form} (h:F.Minimal n):F.swap12.Minimal n:=by
  refine ⟨swap12_valid h.1,fun G hG => ?_⟩
  simpa [trace,swap12,add_comm F.b F.a] using h.2 G hG
theorem minimal_swap23 {n:ℤ} {F:Form} (h:F.Minimal n):F.swap23.Minimal n:=by
  refine ⟨swap23_valid h.1,fun G hG => ?_⟩
  simpa [trace,swap23,add_right_comm F.a F.c F.b] using h.2 G hG
theorem exists_ordered_minimal {n:ℤ} {F:Form} (h:F.Minimal n) :
    ∃ G:Form,G.Minimal n∧G.a ≤ G.b∧G.b ≤ G.c:=by
  by_cases hab:F.a ≤ F.b
  · by_cases hbc:F.b ≤ F.c
    · exact ⟨F,h,hab,hbc⟩
    by_cases hac:F.a ≤ F.c
    · exact ⟨F.swap23,minimal_swap23 h,hac,by exact le_of_not_ge hbc⟩
    · exact ⟨F.swap23.swap12,minimal_swap12 (minimal_swap23 h),by exact le_of_not_ge hac,hab⟩
  · by_cases hac:F.a ≤ F.c
    · exact ⟨F.swap12,minimal_swap12 h,by exact le_of_not_ge hab,hac⟩
    by_cases hbc:F.b ≤ F.c
    · exact ⟨F.swap12.swap23,minimal_swap23 (minimal_swap12 h),hbc,by exact le_of_not_ge hac⟩
    · exact ⟨F.swap12.swap23.swap12,minimal_swap12 (minimal_swap23 (minimal_swap12 h)),
        by exact le_of_not_ge hbc,by exact le_of_not_ge hab⟩
theorem minimal_shear {n:ℤ} {F:Form} (h:F.Minimal n) (u v:ℤ) :
    0 ≤ F.a*u^2+F.b*v^2+2*F.e*u*v+2*F.f*u+2*F.g*v:=by
  have hl:=h.2 (F.shear u v) (shear_valid h.1 u v)
  simp only [trace,shear,eval,mul_one] at hl
  linarith
theorem minor_bounds {n:ℤ} {F:Form} (h:F.Minimal n) :
    2*|F.e| ≤ F.a∧2*|F.f| ≤ F.a∧2*|F.g| ≤ F.b:=by
  have hf {G:Form} (hG:G.Minimal n):2*|G.f| ≤ G.a:=by
    have hp:=minimal_shear hG 1 0
    have hm:=minimal_shear hG (-1) 0
    simp at hp hm
    rcases le_total 0 G.f with hsg | hsg
    · rw [abs_of_nonneg hsg]; linarith
    · rw [abs_of_nonpos hsg]; linarith
  have hg:=minimal_shear h 0 1
  have hg':=minimal_shear h 0 (-1)
  refine ⟨hf (minimal_swap23 h),hf h,?_⟩
  simp at hg hg'
  rcases le_total 0 F.g with hsg | hsg
  · rw [abs_of_nonneg hsg]; linarith
  · rw [abs_of_nonpos hsg]; linarith
theorem negative_cross_bound {n:ℤ} {F:Form} (h:F.Minimal n)
    (hst:F.e*F.f*F.g < 0):2*(|F.e|+|F.f|+|F.g|) ≤ F.a+F.b:=by
  rcases le_total 0 F.f with hf | hf <;> rcases le_total 0 F.g with hg | hg
  · have he:F.e ≤ 0:=by
      by_contra! hh
      exact hst.not_ge (mul_nonneg (mul_nonneg hh.le hf) hg)
    have hx:=minimal_shear h (-1) (-1)
    rw [abs_of_nonpos he,abs_of_nonneg hf,abs_of_nonneg hg]
    norm_num at hx
    linarith
  · have he:0 ≤ F.e:=by
      by_contra! hh
      exact hst.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hh.le hf) hg)
    have hx:=minimal_shear h (-1) 1
    rw [abs_of_nonneg he,abs_of_nonneg hf,abs_of_nonpos hg]
    norm_num at hx
    linarith
  · have he:0 ≤ F.e:=by
      by_contra! hh
      exact hst.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hh.le hf) hg)
    have hx:=minimal_shear h 1 (-1)
    rw [abs_of_nonneg he,abs_of_nonpos hf,abs_of_nonneg hg]
    norm_num at hx
    linarith
  · have he:F.e ≤ 0:=by
      by_contra! hh
      exact hst.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hh.le hf) hg)
    have hx:=minimal_shear h 1 1
    rw [abs_of_nonpos he,abs_of_nonpos hf,abs_of_nonpos hg]
    norm_num at hx
    linarith
theorem determinant_lower {n:ℤ} {F:Form} (h:F.Minimal n) (hab:F.a ≤ F.b)
    (hbc:F.b ≤ F.c):F.a*F.b*F.c ≤ 4*F.determinant:=by
  obtain ⟨ha,hb,hc⟩:=valid_pos h.1
  obtain ⟨he,hf,hg⟩:=minor_bounds h
  generalize hea:|F.e| = E at he
  generalize hfa:|F.f| = D at hf
  generalize hga:|F.g| = C at hg
  have hE:0 ≤ E:=hea ▸ abs_nonneg _
  have hD:0 ≤ D:=hfa ▸ abs_nonneg _
  have hC:0 ≤ C:=hga ▸ abs_nonneg _
  have he2:E^2=F.e^2:=by rw [← hea,sq_abs]
  have hf2:D^2=F.f^2:=by rw [← hfa,sq_abs]
  have hg2:C^2=F.g^2:=by rw [← hga,sq_abs]
  by_cases hsg:0 ≤ F.e*F.f*F.g
  · have hE':=mul_le_mul_of_nonneg_right he (mul_nonneg hE hc.le)
    have hD':=mul_le_mul_of_nonneg_right hf (mul_nonneg hD hb.le)
    have hC':=mul_le_mul_of_nonneg_right hg (mul_nonneg hC ha.le)
    have hEe:=mul_le_mul_of_nonneg_right (he.trans hab) (mul_nonneg ha.le hc.le)
    have hDd:=mul_le_mul_of_nonneg_right (hf.trans (hab.trans hbc)) (mul_nonneg ha.le hb.le)
    have hCc:=mul_le_mul_of_nonneg_right (hg.trans hbc) (mul_nonneg ha.le hb.le)
    dsimp [determinant]
    nlinarith only [hE',hD',hC',hEe,hDd,hCc,he2,hf2,hg2,
      congrArg (F.c * ·) he2,congrArg (F.b * ·) hf2,congrArg (F.a * ·) hg2,hsg]
  · have ht:=negative_cross_bound h (lt_of_not_ge hsg)
    rw [hea,hfa,hga] at ht
    have hs:E*D*C = -(F.e*F.f*F.g):=by rw [← hea,← hfa,← hga,← abs_mul,← abs_mul,abs_of_neg (lt_of_not_ge hsg)]
    have h₁:=mul_le_mul_of_nonneg_right he (mul_nonneg hE hc.le)
    have h₂:=mul_le_mul_of_nonneg_right hf (mul_nonneg hD hb.le)
    have h₂':=mul_le_mul_of_nonneg_right hbc (mul_nonneg ha.le hD)
    have h₃:=mul_le_mul_of_nonneg_right hg (mul_nonneg hC ha.le)
    have h₄:=mul_le_mul_of_nonneg_right he (mul_nonneg hD hC)
    have h₅:=mul_le_mul_of_nonneg_right hf (mul_nonneg ha.le hC)
    have h₆:=mul_le_mul_of_nonneg_right hab (mul_nonneg ha.le hC)
    have h₇:=mul_le_mul_of_nonneg_right hbc (mul_nonneg ha.le hC)
    have h₈:=mul_le_mul_of_nonneg_right ht (mul_nonneg ha.le hc.le)
    have h₉:=mul_le_mul_of_nonneg_right hg (mul_nonneg ha.le hc.le)
    have h₁₀:=mul_le_mul_of_nonneg_right hab (mul_nonneg ha.le hc.le)
    dsimp [determinant]
    nlinarith only [h₁,h₂,h₂',h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hs,
      congrArg (F.c * ·) he2,congrArg (F.b * ·) hf2,congrArg (F.a * ·) hg2]
theorem three_squares_of_valid {n:ℤ} {F:Form} (h:F.Valid n) :
    ∃ x y z:ℤ,n=x^2+y^2+z^2:=by
  obtain ⟨F',hF'⟩:=exists_minimal h
  obtain ⟨G,hG,hab,hbc⟩:=exists_ordered_minimal hF'
  have hD:=determinant_lower hG hab hbc
  rw [hG.1.1] at hD
  obtain ⟨ha,hb,hc⟩:=valid_pos hG.1
  have ha1:G.a=1:=by
    by_contra! hna
    have ha2:2 ≤ G.a:=by omega
    have ht:=mul_le_mul (mul_le_mul ha2 (ha2.trans hab) (by decide) ha.le)
      (ha2.trans (hab.trans hbc)) (by decide) (mul_nonneg ha.le hb.le)
    norm_num at ht hD
    linarith
  obtain ⟨he,hf,hg⟩:=minor_bounds hG
  have he0:G.e=0:=by rw [ha1] at he; exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  have hf0:G.f=0:=by rw [ha1] at hf; exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  have hd:G.b*G.c-G.g^2=1:=by simpa [determinant,ha1,he0,hf0] using hG.1.1
  have hb1:G.b=1:=by
    by_contra! hnb
    have hb2:2 ≤ G.b:=by omega
    have hbc4:4 ≤ G.b*G.c:=by
      simpa using mul_le_mul hb2 (hb2.trans hbc) (by decide:0 ≤ (2:ℤ)) hb.le
    have hsq:=mul_le_mul (hg.trans hbc) hg (by positivity:0 ≤ 2*|G.g|) hc.le
    rw [mul_comm G.c G.b] at hsq
    have hsq':(2*|G.g|)*(2*|G.g|)=4*G.g^2:=by
      calc
        _ = 4*|G.g|^2:=by ring
        _ = _:=by rw [sq_abs]
    rw [hsq'] at hsq
    linarith
  have hg0:G.g=0:=by rw [hb1] at hg; exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  have hc1:G.c=1:=by simpa [hb1,hg0] using hd
  obtain ⟨x,y,z,hxyz⟩:=hG.1.2.2
  exact ⟨x,y,z,by simpa [eval,ha1,hb1,hc1,he0,hf0,hg0] using hxyz⟩
end Form
end ThreeSquaresDirichlet
namespace ThreeSquaresDirichlet
open scoped NumberTheorySymbols
private theorem prime_progression {a n m:ℕ} (hn:0 < n) (hm:m=4∨m=8)
    (ha:Odd a) (han:IsCoprime (a:ℤ) n) (halt:a < m*n) :
    ∃ p:ℕ,p.Prime∧p ≡ a [MOD m]∧p=a+m*n*(p/(m*n)):=by
  have hc:a.Coprime m:=by
    rcases hm with rfl | rfl
    · exact ha.coprime_two_right.pow_right 2
    · exact ha.coprime_two_right.pow_right 3
  have hm0:0 < m:=by omega
  obtain ⟨p,_,hpp,hp⟩:=Nat.forall_exists_prime_gt_and_modEq 2
    (mul_pos hm0 hn).ne' (hc.mul_right han.natCoprime)
  refine ⟨p,hpp,hp.of_dvd (dvd_mul_right m n),?_⟩
  have hm':p % (m*n)=a:=(show p % (m*n)=a % (m*n) from hp).trans (Nat.mod_eq_of_lt halt)
  simpa only [hm'] using (Nat.mod_add_div p (m*n)).symm
private theorem prime_root {p d:ℕ} (hp:p.Prime) (h:J(-(d:ℤ) | p)=1) :
    ∃ e:ℤ,(p:ℤ)∣e^2+d:=by
  let _:Fact p.Prime:=⟨hp⟩
  obtain ⟨x,hx⟩:=ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨e,rfl⟩:=ZMod.intCast_surjective x
  refine ⟨e,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast at hx ⊢
  linear_combination -hx
private theorem jacobi_congr_neg_one {a b:ℕ} (h:(b:ℤ)∣(a:ℤ)+1) :
    J(a | b)=J(-1 | b):=by
  apply jacobiSym.mod_left'
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  simpa only [sub_neg_eq_add] using h
private theorem choose_d12 {n:ℕ} (h₄:n % 4=1∨n % 4=2) :
    ∃ D:ℕ,0 < D∧0 < (D:ℤ)*n-1 ∧ ∃ E:ℤ,(D:ℤ)*n-1∣E^2+D:=by
  have hn:0 < n:=by omega
  let a:=2*n-1
  have ha:Odd a:=by rw [Nat.odd_iff]; dsimp [a]; omega
  have hea:(a:ℤ)=2*(n:ℤ)-1:=by dsimp [a]; omega
  have han:IsCoprime (a:ℤ) n:=⟨-1,2,by linarith⟩
  obtain ⟨p,hpp,hp8,hpsum⟩:=prime_progression hn (m:=8) (by decide) ha han (by dsimp [a]; omega)
  let e:=1+4*(p/(8*n))
  have he4:e % 4=1:=by dsimp [e]; omega
  have heodd:Odd e:=by rw [Nat.odd_iff]; omega
  have hp83:p % 8=1∨p % 8=3:=by
    change p % 8=a % 8 at hp8
    dsimp [a] at hp8
    omega
  have hpodd:Odd p:=by rw [Nat.odd_iff]; omega
  have hrel:(p:ℤ)+1=(2*(e:ℤ))*n:=by
    have hh:(p:ℤ)=(a:ℤ)+8*(n:ℤ)*(p/(8*n):ℕ):=by exact_mod_cast hpsum
    rw [hh,hea]
    dsimp [e]
    ring
  have hj:J(e | p)=1:=by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four he4 hpodd,jacobi_congr_neg_one,
      jacobiSym.at_neg_one heodd,ZMod.χ₄_nat_one_mod_four he4]
    exact ⟨2*n,by linarith⟩
  have hneg:J(-2 | p)=1:=by
    rw [jacobiSym.at_neg_two hpodd,ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases hp83 with ha' | ha' <;> simp [ha',Nat.odd_iff.mp hpodd]
  have hfin:J(-((2*e:ℕ):ℤ) | p)=1:=by
    push_cast
    rw [← neg_mul,jacobiSym.mul_left,hneg,hj,one_mul]
  obtain ⟨z,hz⟩:=prime_root hpp hfin
  have hsub:(2*(e:ℤ))*n-1=p:=by linarith
  refine ⟨2*e,by dsimp [e]; omega,?_,z,?_⟩
  · push_cast
    rw [hsub]
    exact_mod_cast hpp.pos
  · push_cast at hz ⊢
    simpa only [hsub] using hz
private theorem choose_d3 {n:ℕ} (h₈:n % 8=3) :
    ∃ D:ℕ,0 < D∧0 < (D:ℤ)*n-1 ∧ ∃ E:ℤ,(D:ℤ)*n-1∣E^2+D:=by
  have hn:0 < n:=by omega
  let a:=(5*n-1)/2
  have ha:Odd a:=by rw [Nat.odd_iff]; dsimp [a]; omega
  have hea:2*(a:ℤ)=5*(n:ℤ)-1:=by dsimp [a]; omega
  have han:IsCoprime (a:ℤ) n:=⟨-2,5,by linarith⟩
  obtain ⟨p,hpp,hp4,hpsum⟩:=prime_progression hn (m:=4) (by decide) ha han (by dsimp [a]; omega)
  let k:=p/(4*n)
  let d:=5+8*k
  have hd8:d % 8=5:=by dsimp [d]; omega
  have hd4:d % 4=1:=by omega
  have hdodd:Odd d:=by rw [Nat.odd_iff]; omega
  have hp4':p % 4=3:=by
    change p % 4=a % 4 at hp4
    dsimp [a] at hp4
    omega
  have hpodd:Odd p:=by rw [Nat.odd_iff]; omega
  have hrel:2*(p:ℤ)+1=(d:ℤ)*n:=by
    have hh:(p:ℤ)=(a:ℤ)+4*(n:ℤ)*(k:ℤ):=by exact_mod_cast hpsum
    have hd':(d:ℤ)=5+8*(k:ℤ):=by exact_mod_cast (show d=5+8*k from rfl)
    rw [hd']
    conv_lhs => rw [hh]
    nlinarith only [hea]
  have hneg:J(-1 | d)=1:=by rw [jacobiSym.at_neg_one hdodd,ZMod.χ₄_nat_one_mod_four hd4]
  have htwo:J(2 | d) = -1:=by
    rw [jacobiSym.at_two hdodd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hd8,Nat.odd_iff.mp hdodd]
  have hj:J(d | p) = -1:=by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd]
    have eq:=jacobi_congr_neg_one (a:=2*p) (b:=d) ⟨n,by push_cast; exact hrel⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,htwo,hneg] at eq
    linarith
  have hfin:J(-(d:ℤ) | p)=1:=by
    rw [jacobiSym.neg _ hpodd,ZMod.χ₄_nat_three_mod_four hp4',hj]
    norm_num
  obtain ⟨z,hz⟩:=prime_root hpp hfin
  let z':=if z % 2=1 then z else z+p
  have hzo:z' % 2=1:=by
    have hpo:p % 2=1:=by omega
    dsimp [z']
    split <;> omega
  have h2:(2:ℤ)∣z'^2+d:=by
    apply Int.dvd_iff_emod_eq_zero.mpr
    have hdo:((d:ℤ) % 2)=1:=by omega
    rw [Int.add_emod,pow_two,Int.mul_emod,hzo,hdo]
    decide
  have hpz:(z':ZMod p)=z:=by dsimp [z']; split <;> simp
  have hpdiv:(p:ℤ)∣z'^2+d:=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz ⊢
    push_cast at hz ⊢
    rwa [hpz]
  have hcp:IsCoprime (2:ℤ) p:=hpodd.coprime_two_right.symm.isCoprime
  have hsub:(d:ℤ)*n-1=2*p:=by linarith
  refine ⟨d,by dsimp [d]; omega,?_,z',?_⟩
  · rw [hsub]
    exact mul_pos (by decide) (by exact_mod_cast hpp.pos)
  · rw [hsub]
    exact hcp.mul_dvd h2 hpdiv
private theorem valid_of_root {n d:ℕ} (hd:0 < d) (hb:0 < (d:ℤ)*n-1)
    {e:ℤ} (he:(d:ℤ)*n-1∣e^2+d):∃ F:Form,F.Valid n:=by
  let b:ℤ:=(d:ℤ)*n-1
  obtain ⟨a,hab'⟩:=he
  have hb':0 < b:=hb
  have hd':0 < (d:ℤ):=by exact_mod_cast hd
  have hab:a*b-e^2=d:=by change e^2+(d:ℤ)=b*a at hab'; nlinarith only [hab']
  have ha:0 < a:=by
    by_contra! ha'
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha' hb'.le,sq_nonneg e,hab,hd']
  let F:Form:=⟨a,b,n,e,1,0⟩
  have hbdef:b=(d:ℤ)*n-1:=rfl
  have hdet:F.determinant=1:=by
    calc
      F.determinant=(a*b-e^2)*n-b:=by dsimp [F,Form.determinant]; ring
      _ = 1:=by rw [hab,hbdef]; ring
  refine ⟨F,hdet,?_,0,0,1,by simp [F,Form.eval]⟩
  intro x y z hnz
  have heval:a*(d:ℤ)*F.eval x y z =
      (d:ℤ)*(a*x+e*y+z)^2+((d:ℤ)*y-e*z)^2+a*z^2:=by
    dsimp [F,Form.eval]
    linear_combination ((d:ℤ)*y^2+z^2)*hab+a*(d:ℤ)*z^2*hbdef
  have hpos:0 < (d:ℤ)*(a*x+e*y+z)^2+((d:ℤ)*y-e*z)^2+a*z^2:=by
    by_cases hz:z=0
    · subst z
      by_cases hy:y=0
      · subst y
        have hx:x ≠ 0:=by tauto
        simp only [mul_zero,add_zero,sub_zero,zero_pow (by decide:(2:ℕ) ≠ 0)]
        exact mul_pos hd' (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx))
      · have hpos:=sq_pos_of_ne_zero (mul_ne_zero hd'.ne' hy)
        have hnon:=mul_nonneg hd'.le (sq_nonneg (a*x+e*y))
        simp at ⊢
        linarith
    · have hpos:=mul_pos ha (sq_pos_of_ne_zero hz)
      have hnon:=mul_nonneg hd'.le (sq_nonneg (a*x+e*y+z))
      linarith [sq_nonneg ((d:ℤ)*y-e*z)]
  rw [← heval] at hpos
  by_contra! hv
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hd'.le) hv)
theorem three_squares {n:ℕ} (h4:n % 4 ≠ 0) (h8:n % 8 ≠ 7) :
    ∃ x y z:ℤ,(n:ℤ)=x^2+y^2+z^2:=by
  have h:∃ D:ℕ,0 < D∧0 < (D:ℤ)*n-1 ∧ ∃ E:ℤ,(D:ℤ)*n-1∣E^2+D:=by
    by_cases h':n % 8=3
    · exact choose_d3 h'
    · exact choose_d12 (by omega)
  obtain ⟨D,hd,hB,E,he⟩:=h
  obtain ⟨F,hF⟩:=valid_of_root hd hB he
  exact Form.three_squares_of_valid hF
end ThreeSquaresDirichlet
namespace Erdos940Rotation
abbrev Vec (R:Type*):=R × R × R
abbrev Quat (R:Type*):=R × R × R × R
def vnorm {R:Type*} [CommRing R] (v:Vec R):R :=
  v.1^2+v.2.1^2+v.2.2^2
def qnorm {R:Type*} [CommRing R] (q:Quat R):R :=
  q.1^2+vnorm q.2
def vmap {R S:Type*} (f:R → S) (v:Vec R):Vec S:=(f v.1,f v.2.1,f v.2.2)
def qmap {R S:Type*} (f:R → S) (q:Quat R):Quat S:=(f q.1,vmap f q.2)
def rotation {R:Type*} [CommRing R] (q:Quat R) (t:Vec R):Vec R :=
  let (a,b,c,d):=q
  let (x,y,z):=t
  ((a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z,
   2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z,
   2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z)
theorem rotation_norm {R:Type*} [CommRing R] (q:Quat R) (v:Vec R) :
    vnorm (rotation q v)=qnorm q^2*vnorm v:=by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp only [rotation,qnorm,vnorm]
  ring
theorem rotation_scale {R:Type*} [CommRing R] (q:Quat R) (v:Vec R) (r:R) :
    rotation q (vmap (r * ·) v)=vmap (r * ·) (rotation q v):=by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp only [rotation,vmap,Prod.mk.injEq]
  constructor <;> [ring; constructor <;> ring]
def vp {R:Type*} (v:Vec R) (i:Fin 6):Vec R :=
  let (x,y,z):=v
  match i.val with
  | 0 => (x,y,z) | 1 => (x,z,y) | 2 => (y,x,z) | 3 => (y,z,x) | 4 => (z,x,y) | _ => (z,y,x)
def qi {R:Type*} (x:R) (v:Vec R) (i:Fin 4):Quat R :=
  let (a,b,c):=v
  match i.val with
  | 0 => (x,a,b,c) | 1 => (a,x,b,c) | 2 => (a,b,x,c) | _ => (a,b,c,x)
def vs {R:Type*} [Neg R] (v:Vec R) (b:Fin 8):Vec R :=
  (if b.val % 2=0 then v.1 else -v.1,
   if b.val/2 % 2=0 then v.2.1 else -v.2.1,
   if b.val/4=0 then v.2.2 else -v.2.2)
def twist {R:Type*} [Neg R] (x:R) (v:Vec R) (i:Fin 4) (j:Fin 6) (b:Fin 8):Quat R :=
  let q:=qi x (vp v j) i
  (q.1,vs q.2 b)
theorem vp_norm {R:Type*} [CommRing R] (v:Vec R) (i:Fin 6):vnorm (vp v i)=vnorm v:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> simp [vp,vnorm] <;> ring
theorem qi_norm {R:Type*} [CommRing R] (x:R) (v:Vec R) (i:Fin 4) :
    qnorm (qi x v i)=x^2+vnorm v:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> simp [qi,qnorm,vnorm] <;> ring
theorem vs_norm {R:Type*} [CommRing R] (v:Vec R) (b:Fin 8):vnorm (vs v b)=vnorm v:=by
  simp only [vs,vnorm,apply_ite (·^(2:ℕ)),neg_sq,ite_self]
theorem twist_norm {R:Type*} [CommRing R] (x:R) (v:Vec R) (i:Fin 4) (j:Fin 6) (b:Fin 8) :
    qnorm (twist x v i j b)=x^2+vnorm v:=by
  have hx:qnorm (twist x v i j b)=qnorm (qi x (vp v j) i):=by
    simp only [twist,qnorm,vs_norm]
  rw [hx,qi_norm,vp_norm]
theorem vp_map {R S:Type*} (f:R → S) (v:Vec R) (i:Fin 6) :
    vmap f (vp v i)=vp (vmap f v) i:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> rfl
theorem qi_map {R S:Type*} (f:R → S) (x:R) (v:Vec R) (i:Fin 4) :
    qmap f (qi x v i)=qi (f x) (vmap f v) i:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> rfl
theorem vs_map {R S:Type*} [Neg R] [Neg S] (f:R → S) (hf:∀ a,f (-a) = -f a)
    (v:Vec R) (b:Fin 8):vmap f (vs v b)=vs (vmap f v) b:=by
  simp only [vs,vmap,apply_ite f,hf]
theorem twist_map {R S:Type*} [Neg R] [Neg S] (f:R → S) (hf:∀ a,f (-a) = -f a)
    (x:R) (v:Vec R) (i:Fin 4) (j:Fin 6) (b:Fin 8) :
    qmap f (twist x v i j b)=twist (f x) (vmap f v) i j b:=by
  unfold twist
  rw [← vp_map,← qi_map]
  rcases qi x (vp v j) i with ⟨w,a⟩
  simp [qmap,vs_map f hf]
theorem rotation_cast {m:ℕ} (q:Quat ℤ) (v:Vec ℤ) :
    vmap (Int.cast:ℤ → ZMod m) (rotation q v) =
      rotation (qmap (Int.cast:ℤ → ZMod m) q) (vmap (Int.cast:ℤ → ZMod m) v):=by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp [rotation,qmap,vmap]
def key (i:Fin 7):Vec (ZMod 25) :=
  match i.val with
  | 0 => (5,1,2) | 1 => (5,1,7) | 2 => (5,1,12) | 3 => (5,1,17) | 4 => (5,1,22)
  | 5 => (5,5,5) | _ => (5,5,10)
def dist (x:ZMod 25):ℕ:=min x.val (25-x.val)
def vdist (v:Vec (ZMod 25)):Vec ℕ:=vmap dist v
def orientCheck (a b c:Fin 13):Bool :=
  (List.finRange 7).any fun i => (List.finRange 13).any fun r =>
    r.val % 5 != 0 && (List.finRange 6).any fun j =>
      decide (vdist (vmap ((r.val:ZMod 25) * ·) (key i))=vp (a.val,b.val,c.val) j)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem orient_complete (a b c:Fin 13) (ha:0 < a.val) (hab:a ≤ b) (hbc:b ≤ c)
    (h:(a.val^2+b.val^2+c.val^2) % 5=0):orientCheck a b c=true:=by
  revert b c ha
  fin_cases a <;> decide +kernel
def chosen (i:Fin 7) (p:Fin 25):ℕ :=
  let j:=(p.val/5)*4+p.val % 5-1
  match i.val with
  | 0 | 4 => [2,2,2,4,3,1,1,1,1,4,1,2,1,1,2,1,1,1,1,1][j]!
  | 1 => [2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1][j]!
  | 2 => [2,2,6,3,1,3,3,1,1,1,1,5,3,2,1,1,2,1,1,1][j]!
  | 3 => [2,2,1,3,1,1,1,4,7,1,1,1,1,3,5,1,2,1,2,1][j]!
  | _ => [4,2,1,3,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2][j]!
theorem chosen_le (i:Fin 7) (p:Fin 25):chosen i p ≤ 12:=by
  revert p
  fin_cases i <;> decide +kernel
def zeroCoord {R:Type*} [Zero R] (v:Vec R):Prop:=v.1=0∨v.2.1=0∨v.2.2=0
def goodCheck (d:ℕ) (w:Vec (ZMod 25)) (v:Vec (ZMod 25)):Bool :=
  (List.finRange 4).any fun i => (List.finRange 6).any fun j => (List.finRange 8).any fun b =>
    let u:=rotation (twist (d:ZMod 25) w i j b) v
    u.1 == 0 || u.2.1 == 0 || u.2.2 == 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem good_complete (k:Fin 7) (p:Fin 25) (a b c:Fin 13) (hp:p.val % 5 ≠ 0)
    (hab:a ≤ b) (hbc:b ≤ c)
    (hn:((chosen k p)^2+a.val^2+b.val^2+c.val^2) % 25=p.val) :
    goodCheck (chosen k p) (a.val,b.val,c.val) (key k)=true:=by
  revert a b c
  fin_cases k <;> fin_cases p <;> decide +kernel
end Erdos940Rotation
namespace Erdos940Rotation
abbrev res (v:Vec ℤ):=vmap (Int.cast:ℤ → ZMod 25) v
abbrev natRes (v:Vec ℕ):=vmap (Nat.cast:ℕ → ZMod 25) v
theorem dist_le (x:ZMod 25):dist x < 13:=by
  revert x
  decide +kernel
theorem dist_sign (x:ZMod 25):x=(dist x:ZMod 25) ∨ -x=(dist x:ZMod 25):=by
  revert x
  decide +kernel
theorem sorted3 (v:Vec ℕ):∃ j:Fin 6,
    (vp v j).1 ≤ (vp v j).2.1∧(vp v j).2.1 ≤ (vp v j).2.2:=by
  rcases v with ⟨a,b,c⟩
  by_cases hab:a ≤ b
  · by_cases hbc:b ≤ c
    · exact ⟨0,hab,hbc⟩
    by_cases hac:a ≤ c
    · exact ⟨1,hac,by change c ≤ b; omega⟩
    · exact ⟨4,by change c ≤ a; omega,hab⟩
  · by_cases hac:a ≤ c
    · exact ⟨2,by change b ≤ a; omega,hac⟩
    by_cases hbc:b ≤ c
    · exact ⟨3,hbc,by change c ≤ a; omega⟩
    · exact ⟨5,by change c ≤ b; omega,by change b ≤ a; omega⟩
private theorem lift_dist (x:ℤ):∃ y:ℤ,y^2=x^2 ∧
    (y:ZMod 25)=(dist (x:ZMod 25):ZMod 25):=by
  rcases dist_sign (x:ZMod 25) with h | h
  · exact ⟨x,rfl,h⟩
  · exact ⟨-x,neg_sq _,by simpa only [Int.cast_neg] using h⟩
theorem sorted_residues (v:Vec ℤ):∃ (w:Vec ℤ) (a b c:Fin 13),
    vnorm w=vnorm v∧a ≤ b∧b ≤ c∧res w=natRes (a.val,b.val,c.val):=by
  rcases v with ⟨x,y,z⟩
  obtain ⟨x',hx,hxc⟩:=lift_dist x
  obtain ⟨y',hy,hyc⟩:=lift_dist y
  obtain ⟨z',hz,hzc⟩:=lift_dist z
  let w:Vec ℤ:=(x',y',z')
  let t:Vec ℕ:=(dist (x:ZMod 25),dist (y:ZMod 25),dist (z:ZMod 25))
  have hvt:res w=natRes t:=by simp [w,t,vmap,hxc,hyc,hzc]
  have hvn:vnorm w=vnorm (x,y,z):=by simp [w,vnorm,hx,hy,hz]
  obtain ⟨j,hab,hbc⟩:=sorted3 t
  let t':=vp t j
  have hh:t'.1 < 13∧t'.2.1 < 13∧t'.2.2 < 13:=by
    fin_cases j <;> simp [t',t,vp,dist_le]
  refine ⟨vp w j,⟨t'.1,hh.1⟩,⟨t'.2.1,hh.2.1⟩,⟨t'.2.2,hh.2.2⟩,?_,hab,hbc,?_⟩
  · rw [vp_norm,hvn]
  · simp only [vp_map,hvt]
    rw [← vp_map]
private theorem align_dist (x:ℤ) (y:ZMod 25) (h:(x:ZMod 25)=(dist y:ZMod 25)) :
    ∃ t:ℤ,t^2=x^2∧(t:ZMod 25)=y:=by
  rcases dist_sign y with hy | hy
  · exact ⟨x,rfl,h.trans hy.symm⟩
  · refine ⟨-x,neg_sq _,?_⟩
    rw [Int.cast_neg,h,← hy,neg_neg]
theorem align_vector (w:Vec ℤ) (t:Vec (ZMod 25)) (h:res w=natRes (vdist t)) :
    ∃ w':Vec ℤ,vnorm w'=vnorm w∧res w'=t:=by
  rcases w with ⟨x,y,z⟩
  rcases t with ⟨a,b,c⟩
  simp only [vmap,vdist,Prod.mk.injEq] at h
  obtain ⟨x',hx,hx'⟩:=align_dist x a h.1
  obtain ⟨y',hy,hy'⟩:=align_dist y b h.2.1
  obtain ⟨z',hz,hz'⟩:=align_dist z c h.2.2
  exact ⟨(x',y',z'),by simp [vnorm,hx,hy,hz],by simp [vmap,hx',hy',hz']⟩
theorem vnorm_cast {m:ℕ} (w:Vec ℤ):((vnorm w:ℤ):ZMod m) =
    vnorm (vmap (Int.cast:ℤ → ZMod m) w):=by
  rcases w with ⟨x,y,z⟩
  simp [vnorm,vmap]
theorem vnorm_natCast {m:ℕ} (a b c:ℕ):((a^2+b^2+c^2:ℕ):ZMod m) =
    vnorm (vmap (Nat.cast:ℕ → ZMod m) (a,b,c)):=by
  simp [vnorm,vmap]
theorem orient_exists {s:ℕ} {w:Vec ℤ} (hw:vnorm w=5*(s:ℤ))
    {a b c:Fin 13} (ha:0 < a.val) (hab:a ≤ b) (hbc:b ≤ c)
    (hr:res w=natRes (a.val,b.val,c.val)) :
    ∃ (w':Vec ℤ) (k:Fin 7) (r:ZMod 25),
      vnorm w'=vnorm w∧res w'=vmap (r * ·) (key k):=by
  have hcast:(((a.val^2+b.val^2+c.val^2:ℕ):ZMod 25))=((5*s:ℕ):ZMod 25):=by
    calc
      _ = vnorm (natRes (a.val,b.val,c.val)):=vnorm_natCast _ _ _
      _ = vnorm (res w):=congrArg vnorm hr.symm
      _ = ((vnorm w:ℤ):ZMod 25):=(vnorm_cast w).symm
      _ = _:=by rw [hw]; push_cast; rfl
  have h5:=((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).of_dvd (by decide:5∣25)
  change (a.val^2+b.val^2+c.val^2)%5=(5*s)%5 at h5
  rw [Nat.mul_mod_right] at h5
  have ht:=orient_complete a b c ha hab hbc h5
  simp only [orientCheck,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq] at ht
  obtain ⟨k,r,_,j,hj⟩:=ht
  let target:=vmap ((r.val:ZMod 25) * ·) (key k)
  have hvp:res (vp w j)=natRes (vdist target):=by
    change vdist target=vp (a.val,b.val,c.val) j at hj
    rw [hj]
    exact (vp_map (Int.cast:ℤ → ZMod 25) w j).trans
      ((congrArg (fun w => vp w j) hr).trans (vp_map (Nat.cast:ℕ → ZMod 25) _ j).symm)
  obtain ⟨w',hw',hw'c⟩:=align_vector (vp w j) target hvp
  exact ⟨w',k,r.val,hw'.trans (vp_norm w j),hw'c⟩
theorem lift_exponent {d p:ℕ} (hd:d ≤ 12) (hp:p % 2=1) (hlarge:7569 < p) :
    ∃ D:ℕ,D^2 ≤ p∧D ≡ d [MOD 25]∧(p-D^2)%4 ≠ 0∧(p-D^2)%8 ≠ 7:=by
  let k:=if p%8=7 then (1+d)%2 else (4-d%4)%4
  let D:=d+25*k
  have hk:k ≤ 3:=by dsimp [k]; split <;> omega
  have hD:D ≤ 87:=by dsimp [D]; omega
  have hD2:D^2 ≤ p:=le_trans (Nat.pow_le_pow_left hD 2) (by norm_num; omega)
  have hsum:=Nat.sub_add_cancel hD2
  have hre:(((p-D^2)%8)+(D^2%8))%8=p%8:=by rw [← Nat.add_mod,hsum]
  refine ⟨D,hD2,by show D%25=d%25; dsimp [D]; omega,?_⟩
  by_cases hp7:p%8=7
  · have hDodd:D%2=1:=by dsimp [D,k]; simp [hp7]; omega
    have hDs:D^2%8=1:=by
      rw [Nat.pow_mod]
      have h:D%8=1∨D%8=3∨D%8=5∨D%8=7:=by omega
      rcases h with h | h | h | h <;> norm_num [h]
    rw [hDs,hp7] at hre
    omega
  · have hD4:D%4=0:=by dsimp [D,k]; simp [hp7]; omega
    have hDs:D^2%8=0:=by
      rw [Nat.pow_mod]
      have h:D%8=0∨D%8=4:=by omega
      rcases h with h | h <;> norm_num [h]
    rw [hDs,add_zero,Nat.mod_mod] at hre
    omega
theorem zero_scaled (v:Vec (ZMod 25)) (r:ZMod 25) (h:zeroCoord v) :
    zeroCoord (vmap (r * ·) v):=by
  rcases h with h | h | h
  · exact Or.inl (by simp [vmap,h])
  · exact Or.inr (Or.inl (by simp [vmap,h]))
  · exact Or.inr (Or.inr (by simp [vmap,h]))
theorem rotated_vector
    (three:∀ n:ℕ,n%4 ≠ 0 → n%8 ≠ 7 → ∃ x y z:ℤ,(n:ℤ)=x^2+y^2+z^2)
    {s p:ℕ} (hp:p%2=1) (hp5:p%5 ≠ 0) (hlarge:7569 < p)
    (v:Vec ℤ) (hv:vnorm v=5*(s:ℤ)) :
    ∃ w:Vec ℤ,vnorm w=5*((s*p^2:ℕ):ℤ)∧zeroCoord (res w):=by
  obtain ⟨u,a,b,c,hu,hab,hbc,hur⟩:=sorted_residues v
  rw [hv] at hu
  by_cases hz:zeroCoord (res u)
  · let w:=vmap ((p:ℤ) * ·) u
    refine ⟨w,?_,?_⟩
    · calc
        vnorm w=(p:ℤ)^2*vnorm u:=by simp only [vnorm,vmap,w]; ring
        _ = _:=by rw [hu]; push_cast; ring
    · have hr:res w=vmap ((p:ZMod 25) * ·) (res u):=by
        simp [w,vmap]
      rw [hr]
      exact zero_scaled _ _ hz
  have ha:0 < a.val:=by
    by_contra! hn
    have hae:a.val=0:=by omega
    apply hz
    exact Or.inl (by simp [hur,vmap,hae])
  obtain ⟨u',i,r,hu',hu'r⟩:=orient_exists hu ha hab hbc hur
  let p':Fin 25:=⟨p%25,Nat.mod_lt _ (by decide)⟩
  let d:=chosen i p'
  have hd:d ≤ 12:=chosen_le i p'
  obtain ⟨D,hD,hD25,hrem4,hrem8⟩:=lift_exponent hd hp hlarge
  obtain ⟨x,y,z,hxyz⟩:=three (p-D^2) hrem4 hrem8
  obtain ⟨W,a',b',c',hW,hab',hbc',hWr⟩:=sorted_residues (x,y,z)
  have hWn:vnorm W=((p-D^2:ℕ):ℤ):=hW.trans hxyz.symm
  have hpc:(d:ZMod 25)=(D:ZMod 25):=(ZMod.natCast_eq_natCast_iff _ _ _).mpr hD25.symm
  have hqn:(D:ℤ)^2+vnorm W=p:=by rw [hWn]; push_cast [Nat.cast_sub hD]; ring
  have hmod:(d^2+a'.val^2+b'.val^2+c'.val^2)%25=p'.val:=by
    change _ = p%25
    apply (ZMod.natCast_eq_natCast_iff' _ _ 25).mp
    simp only [Nat.cast_add,Nat.cast_pow]
    rw [hpc]
    have h:((vnorm W:ℤ):ZMod 25)=vnorm (natRes (a'.val,b'.val,c'.val)) :=
      (vnorm_cast W).trans (congrArg vnorm hWr)
    have hh:=congrArg (fun n:ℤ => (n:ZMod 25)) hqn
    push_cast at hh
    change ((vnorm W:ℤ):ZMod 25)=(a'.val:ZMod 25)^2+(b'.val:ZMod 25)^2 +
      (c'.val:ZMod 25)^2 at h
    linear_combination hh-h
  have hpu:p'.val % 5 ≠ 0:=by dsimp [p']; omega
  have hgood:=good_complete i p' a' b' c' hpu hab' hbc' hmod
  simp only [goodCheck,List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,beq_iff_eq] at hgood
  obtain ⟨j,k,e,he⟩:=hgood
  let q:=twist (D:ℤ) W j k e
  let q':=twist (d:ZMod 25) (natRes (a'.val,b'.val,c'.val)) j k e
  have hz':zeroCoord (rotation q' (key i)):=by
    simpa only [zeroCoord,or_assoc,q',d,natRes,vmap] using he
  have hqc:qmap (Int.cast:ℤ → ZMod 25) q=q':=by
    dsimp only [q,q']
    rw [twist_map (Int.cast:ℤ → ZMod 25) (fun x => Int.cast_neg x),Int.cast_natCast]
    change twist (D:ZMod 25) (res W) j k e = _
    rw [hWr,← hpc]
  refine ⟨rotation q u',?_,?_⟩
  · rw [rotation_norm,twist_norm,hqn,hu',hu]
    push_cast
    ring
  · have hcc:res (rotation q u')=rotation (qmap (Int.cast:ℤ → ZMod 25) q) (res u') :=
      rotation_cast q u'
    rw [hcc,hqc,hu'r,rotation_scale]
    exact zero_scaled _ _ hz'
end Erdos940Rotation
namespace Erdos940PrimeMultipliers
open Erdos940Rotation
theorem representable_of_five_norm {n:ℕ} {x y z:ℤ}
    (hn:x^2+y^2+z^2=5*(n:ℤ)) (hz:(z:ZMod 25)=0):Representable n:=by
  obtain ⟨w,hw⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd z 25).mp hz
  have hnc:=congrArg (fun a:ℤ => (a:ZMod 5)) hn
  rw [hw] at hnc
  push_cast at hnc
  have h0:(x:ZMod 5)^2+(y:ZMod 5)^2=0:=by
    have h5:(5:ZMod 5)=0:=by decide
    have h25:(25:ZMod 5)=0:=by decide
    simpa only [h25,h5,zero_mul,zero_pow (by decide:(2:ℕ) ≠ 0),add_zero] using hnc
  have hm:((x:ZMod 5)+2*(y:ZMod 5))*((x:ZMod 5)-2*(y:ZMod 5))=0:=by
    calc
      _ = (x:ZMod 5)^2-4*(y:ZMod 5)^2:=by ring
      _ = (x:ZMod 5)^2+(y:ZMod 5)^2:=by rw [show (4:ZMod 5) = -1 by decide]; ring
      _ = 0:=h0
  let _:Fact (Nat.Prime 5):=⟨Nat.prime_five⟩
  have hy:∃ Y:ℤ,Y^2=y^2∧((x:ZMod 5)+2*(Y:ZMod 5))=0:=by
    rcases mul_eq_zero.mp hm with h | h
    · exact ⟨y,rfl,h⟩
    · exact ⟨-y,neg_sq _,by simpa only [Int.cast_neg,mul_neg,← sub_eq_add_neg] using h⟩
  obtain ⟨Y,hY,hYc⟩:=hy
  have hAdiv:(5:ℤ)∣x+2*Y:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x+2*Y) 5).mp
    push_cast
    exact hYc
  obtain ⟨a,ha⟩:=hAdiv
  let b:=2*a-Y
  have hb:2*x-Y=5*b:=by dsimp [b]; linarith only [ha]
  have heq:25*(a^2+b^2)=5*(x^2+Y^2):=by
    calc
      _ = (5*a)^2+(5*b)^2:=by ring
      _ = _:=by rw [← ha,← hb]; ring
  have hn':(n:ℤ)=a^2+b^2+125*w^2:=by
    rw [hw] at hn
    push_cast at hn
    nlinarith only [heq,hn,hY]
  exact representable_of_int_diagonal (Nat.Full.one_right 2) (Nat.Full.one_right 2)
    (full_pow (x:=5) (k:=3) (by decide)) (by simpa using hn')
theorem representable_of_zero_coord {n:ℕ} {v:Vec ℤ} (hv:vnorm v=5*(n:ℤ))
    (hz:zeroCoord (res v)):Representable n:=by
  rcases v with ⟨x,y,z⟩
  change x^2+y^2+z^2=5*(n:ℤ) at hv
  rcases hz with hx | hy | hz
  · exact representable_of_five_norm (x:=y) (y:=z) (by linarith only [hv]) hx
  · exact representable_of_five_norm (x:=x) (y:=z) (by linarith only [hv]) hy
  · exact representable_of_five_norm hv hz
end Erdos940PrimeMultipliers
open Erdos940PrimeMultipliers Erdos940Rotation
theorem E940asm.h2:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H2:=by
  intro s hs hbad
  apply Filter.eventually_atTop.mpr
  refine ⟨7570,fun p hlarge hp => ?_⟩
  change Representable (s*p^2)
  by_cases h7:s % 8=7
  · have h5mod:(5*s)%8=3:=by omega
    obtain ⟨x,y,z,hsq⟩:=ThreeSquaresDirichlet.three_squares (n:=5*s) (by omega) (by omega)
    have hv:vnorm (x,y,z)=5*(s:ℤ):=by
      simpa only [vnorm,Nat.cast_mul,Nat.cast_ofNat] using hsq.symm
    have hp2:p % 2=1:=Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hp5:p % 5 ≠ 0:=by
      intro h
      have he:=(Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    obtain ⟨v,hnorm,hz⟩:=rotated_vector (fun _ => ThreeSquaresDirichlet.three_squares)
      hp2 hp5 (by omega) (x,y,z) hv
    exact representable_of_zero_coord hnorm hz
  · exfalso
    apply hbad
    change Representable s
    have h4:s % 4 ≠ 0:=by
      intro h
      exact (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨x,y,z,hn⟩:=ThreeSquaresDirichlet.three_squares h4 h7
    exact representable_of_int_diagonal (Nat.Full.one_right 2) (Nat.Full.one_right 2)
      (Nat.Full.one_right 2) (by simpa using hn)

end
section
open Matrix
namespace ThreeSquares
def IsSum3Sq (n:ℤ):Prop:=∃ x y z:ℤ,x^2+y^2+z^2=n
theorem IsSum3Sq.mul_sq {n:ℤ} (k:ℤ) (h:IsSum3Sq n) :
    IsSum3Sq (k^2*n):=by
  obtain ⟨x,y,z,hxyz⟩:=h
  exact ⟨k*x,k*y,k*z,by linear_combination (k^2)*hxyz⟩
lemma odd_sq_mod8 {k:ℕ} (hk:¬ 2∣k):k^2 % 8=1:=by
  obtain ⟨j,hj⟩:∃ j,k=2*j+1:=⟨k/2,by omega⟩
  obtain ⟨t,ht⟩:∃ t,j*(j+1)=2*t:=(Nat.even_mul_succ_self j).exists_two_nsmul _
  have:k^2=8*t+1:=by grind
  omega
theorem isSum3Sq_of_core
    (core:∀ m:ℕ,Squarefree m →
      (m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) →
      IsSum3Sq (m:ℤ)) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      IsSum3Sq (n:ℤ):=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4:4∣n
    · obtain ⟨m,rfl⟩:=h4
      have hm:IsSum3Sq (m:ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a+1) b (by rw [hab]; ring))
      obtain ⟨x,y,z,hxyz⟩:=hm
      exact ⟨2*x,2*y,2*z,by push_cast; linear_combination (4:ℤ)*hxyz⟩
    · by_cases h8:n % 8=7
      · exact absurd (by omega:n=4^0*(8*(n/8)+7))
          (hform 0 (n/8))
      ·
        obtain ⟨m,k,hmk,hsf⟩:=Nat.sq_mul_squarefree n
        have hk2:¬ 2∣k:=by
          intro ⟨j,hj⟩
          exact h4 ⟨j^2*m,by subst hj; rw [← hmk]; ring⟩
        have hkodd:k^2 % 8=1:=odd_sq_mod8 hk2
        have hmmod:m % 8=n % 8:=by
          have h1:n % 8=k^2 % 8*(m % 8) % 8:=by
            rw [← Nat.mul_mod,hmk]
          grind
        have hcore:IsSum3Sq (m:ℤ):=by grind
        have:=hcore.mul_sq (k:ℤ)
        rwa [show ((k:ℤ))^2*(m:ℤ)=((n:ℕ):ℤ) by
          rw [← hmk]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet
open Finset Function
end Dirichlet
namespace Ankeny
def formR (m c b t x y z:ℤ):ℤ:=t*(c*x+b*y)+m*z
def formPsi (c b h' x y:ℤ):ℤ:=c*x^2+2*b*x*y+h'*y^2
def formQ (m c b h' t x y z:ℤ):ℤ :=
  formR m c b t x y z^2+formPsi c b h' x y
theorem c_mul_formPsi {m c b h':ℤ} (hch:c*h'=b^2+m) (x y:ℤ) :
    c*formPsi c b h' x y=(c*x+b*y)^2+m*y^2:=by
  unfold formPsi
  linear_combination y^2*hch
theorem formPsi_nonneg {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) (x y:ℤ):0 ≤ formPsi c b h' x y:=by
  have h:=c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c*x+b*y),sq_nonneg y]
theorem formPsi_pos {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) {x y:ℤ} (hxy:x ≠ 0∨y ≠ 0) :
    0 < formPsi c b h' x y:=by
  have h:=c_mul_formPsi hch x y
  by_cases hy:y=0
  · subst hy
    have hx:x ≠ 0:=by omega
    have h2:0 < (c*x)^2:=by positivity
    nlinarith [h]
  · have hy2:0 < y^2:=by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h,sq_nonneg (c*x+b*y),mul_pos hm hy2]
theorem formQ_pos {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) {x y z:ℤ}
    (hxyz:¬(x=0∧y=0∧z=0)) :
    0 < formQ m c b h' t x y z:=by
  by_cases hxy:x=0∧y=0
  · obtain ⟨rfl,rfl⟩:=hxy
    have hz:z ≠ 0:=fun hz => hxyz ⟨rfl,rfl,hz⟩
    have hQ:formQ m c b h' t 0 0 z=(m*z)^2:=by simp [formQ,formR,formPsi]
    rw [hQ]
    have hmz:m*z ≠ 0:=mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy':x ≠ 0∨y ≠ 0:=by tauto
    have h1:=formPsi_pos hc hm hch hxy'
    have h2:=sq_nonneg (formR m c b t x y z)
    unfold formQ
    linarith
theorem m_dvd_formQ {m c b h' t:ℤ} (hch:c*h'=b^2+m)
    (hmt:m∣c*t^2+1) (hcm:IsCoprime c m) (x y z:ℤ) :
    m∣formQ m c b h' t x y z:=by
  obtain ⟨k,hk⟩:=hmt
  have hdvd:m∣c*formQ m c b h' t x y z:=by
    refine ⟨k*(c*x+b*y)^2+2*c*t*(c*x+b*y)*z
      + c*m*z^2+y^2,?_⟩
    unfold formQ formR formPsi
    grind
  exact hcm.symm.dvd_of_dvd_mul_left hdvd
theorem eq_of_dvd_of_lt_two_mul {m v:ℤ} (hm:0 < m) (hv:m∣v)
    (h0:0 < v) (h2:v < 2*m):v=m:=by
  obtain ⟨k,rfl⟩:=hv
  have h1:1 ≤ k:=by nlinarith
  have hk2:k < 2:=by nlinarith
  have hk:k=1:=by omega
  rw [hk,mul_one]
theorem formQ_eq_m {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) (hmt:m∣c*t^2+1) (hcm:IsCoprime c m)
    {x y z:ℤ} (hne:¬(x=0∧y=0∧z=0))
    (hlt:formQ m c b h' t x y z < 2*m) :
    formQ m c b h' t x y z=m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt
theorem even_padicValNat_of_not_isSquare {p m:ℕ} [hp:Fact p.Prime]
    (hns:¬ IsSquare (-(m:ZMod p))) :
    ∀ N a b:ℕ,N=a^2+m*b^2 → N ≠ 0 → Even (padicValNat p N):=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN:p∣N
    · have hpb:p∣b:=by
        by_contra hpb
        apply hns
        have hb0:(b:ZMod p) ≠ 0:=fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero:((a:ZMod p))^2+(m:ZMod p)*((b:ZMod p))^2=0:=by
          have h1:((N:ℕ):ZMod p)=0:=(CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          grind
        refine ⟨(a:ZMod p)*((b:ZMod p))⁻¹,?_⟩
        field_simp
        linear_combination -hzero
      have hpa:p∣a:=by
        have hmb:p∣m*b^2:=Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2:p∣a^2:=by
          have hsub:=Nat.dvd_sub hpN hmb
          have heq:N-m*b^2=a^2:=by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a',rfl⟩:=hpa
      obtain ⟨b',rfl⟩:=hpb
      have hNfac:N=p^2*(a'^2+m*b'^2):=by rw [hN]; ring
      have hN'0:a'^2+m*b'^2 ≠ 0:=by
        intro h0
        rw [h0,mul_zero] at hNfac
        exact hN0 hNfac
      have hplt:2 ≤ p:=hp.out.two_le
      have hlt:a'^2+m*b'^2 < N:=by
        have h1:0 < a'^2+m*b'^2:=Nat.pos_of_ne_zero hN'0
        have hp4:4 ≤ p^2:=by nlinarith
        nlinarith [hNfac,h1,hp4]
      have hp2:p^2 ≠ 0:=pow_ne_zero 2 hp.out.pos.ne'
      have hval:padicValNat p N
          = 2+padicValNat p (a'^2+m*b'^2):=by
        rw [hNfac,padicValNat.mul hp2 hN'0,padicValNat.prime_pow]
      rw [hval]
      exact Even.add ⟨1,rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]
      exact Even.zero
theorem core_of_minkowski_point
    {m:ℕ} (hm:0 < m) (hsf:Squarefree m)
    {q:ℕ} (hq:q.Prime) (hq4:q % 4=1)
    {δ c b h' t:ℤ} (hδ:δ=1∨δ=2) (hcδ:c=δ*q)
    (hch:c*h'=b^2+(m:ℤ))
    (hmt:(m:ℤ)∣c*t^2+1)
    (hcm:IsCoprime c (m:ℤ))
    (hC1:∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p))
    {x y z:ℤ} (hne:¬(x=0∧y=0∧z=0))
    (hlt:formQ (m:ℤ) c b h' t x y z < 2*m) :
    ThreeSquares.IsSum3Sq (m:ℤ):=by
  have hc:0 < c:=by grind
  have hmZ:(0:ℤ) < (m:ℤ):=by exact_mod_cast hm
  have hQm:=formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi:=c_mul_formPsi hch x y
  have hv0:0 ≤ formPsi c b h' x y:=formPsi_nonneg hc hmZ hch x y
  set v:ℤ:=formPsi c b h' x y with hvd
  set R₁:ℤ:=formR (m:ℤ) c b t x y z with hRd
  have hv:R₁^2+v=(m:ℤ):=by tauto
  have hVv:((v.toNat:ℕ):ℤ)=v:=Int.toNat_of_nonneg hv0
  have h2sq:∃ X Y:ℕ,v.toNat=X^2+Y^2:=by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp:p.Prime:=Nat.prime_of_mem_primeFactors hpmem
    haveI:Fact p.Prime:=⟨hpp⟩
    have hpV:p∣v.toNat:=Nat.dvd_of_mem_primeFactors hpmem
    have hV0:v.toNat ≠ 0:=(Nat.mem_primeFactors.mp hpmem).2.2
    have hp2:p ≠ 2:=by omega
    have hpq:p ≠ q:=by omega
    have hppZ:Prime ((p:ℕ):ℤ):=Nat.prime_iff_prime_int.mp hpp
    have hpvZ:((p:ℕ):ℤ)∣v:=by
      have h:=Int.natCast_dvd_natCast.mpr hpV
      grind
    have hpc:¬ ((p:ℕ):ℤ)∣c:=by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_unit (isUnit_of_dvd_one hdδ)
        · have h2':p∣2:=by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq':p∣q:=by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ:((c:ℤ):ZMod p) ≠ 0:=by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm:p∣m
    ·
      exfalso
      have hpmZ:((p:ℕ):ℤ)∣(m:ℤ):=Int.natCast_dvd_natCast.mpr hpm
      have hpR:((p:ℕ):ℤ)∣R₁:=by
        refine hppZ.dvd_of_dvd_pow (n:=2) ?_
        have hRe:R₁^2=(m:ℤ)-v:=by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA:((p:ℕ):ℤ)∣(c*x+b*y):=by
        refine hppZ.dvd_of_dvd_pow (n:=2) ?_
        have hAe:(c*x+b*y)^2=c*v-(m:ℤ)*y^2:=by omega
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y^2))
      obtain ⟨m₁,hm₁⟩:=hpm
      have hpm₁:¬ p∣m₁:=by
        rintro ⟨k,hk⟩
        have hu:=Nat.isUnit_iff.mp (hsf p ⟨k,by rw [hm₁,hk]; ring⟩)
        omega
      obtain ⟨R',hR'⟩:=hpR
      obtain ⟨A',hA'⟩:=hpA
      have hmZcast:(m:ℤ)=((p:ℕ):ℤ)*((m₁:ℕ):ℤ):=by omega
      have hpne:((p:ℕ):ℤ) ≠ 0:=by omega
      have hcancel:(c-y^2)*((m₁:ℕ):ℤ)
          = ((p:ℕ):ℤ)*(c*R'^2+A'^2):=by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c)*hv+hcpsi+(c*(R₁+((p:ℕ):ℤ)*R'))*hR'
          + ((c*x+b*y)+((p:ℕ):ℤ)*A')*hA'
          + (-(c-y^2))*hmZcast
      have hdvd2:((p:ℕ):ℤ)∣(c-y^2):=by
        rcases hppZ.dvd_mul.mp ⟨c*R'^2+A'^2,hcancel⟩ with h | h
        · exact h
        · omega
      have hsqc:IsSquare ((c:ℤ):ZMod p):=by
        have h0:((c-y^2:ℤ):ZMod p)=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y:ℤ):ZMod p),by linear_combination h0⟩
      have hsqnc:IsSquare ((-c:ℤ):ZMod p):=hC1 p hpp ⟨m₁,hm₁⟩ hp2
      have hsqneg:IsSquare (-1:ZMod p):=by
        have hmul:=hsqnc.mul hsqc.inv
        grind
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    ·
      have hmp0:((m:ℕ):ZMod p) ≠ 0:=by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm:¬ IsSquare (-((m:ℕ)):ZMod p):=by
        intro hsq
        have hsqm:IsSquare ((m:ℕ):ZMod p):=by
          have hveq:((v:ℤ):ZMod p)=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast:=congrArg (fun w:ℤ => (w:ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast
          exact ⟨((R₁:ℤ):ZMod p),by linear_combination -hcast⟩
        have hone:IsSquare (-1:ZMod p):=by
          have hmul:=hsq.mul hsqm.inv
          grind
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        omega
      have hEqN:c.natAbs*v.toNat
          = (c*x+b*y).natAbs^2+m*y.natAbs^2:=by
        have hcast:((c.natAbs*v.toNat:ℕ):ℤ)
            = (((c*x+b*y).natAbs^2+m*y.natAbs^2:ℕ):ℤ):=by
          push_cast
          rw [abs_of_nonneg hc.le,sq_abs,sq_abs,hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0:c.natAbs ≠ 0:=by omega
      have hprod0:c.natAbs*v.toNat ≠ 0:=Nat.mul_ne_zero hcabs0 hV0
      have heven:=even_padicValNat_of_not_isSquare hnsm
        (c.natAbs*v.toNat) (c*x+b*y).natAbs y.natAbs hEqN hprod0
      have hpcabs:¬ p∣c.natAbs:=by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs,zero_add] at heven
      exact heven
  obtain ⟨X,Y,hXY⟩:=h2sq
  refine ⟨R₁,X,Y,?_⟩
  have hvXY:v=(X:ℤ)^2+(Y:ℤ)^2:=by linarith
  linarith [hv,hvXY]
theorem exists_prime_delta (m₀:ℕ) (hm₀:0 < m₀) (hodd:¬ 2∣m₀)
    (δ:ℕ) (hδ:δ=1∨δ=2) (r:ℕ) (hr:r=1∨r=5) (N₀:ℕ) :
    ∃ q:ℕ,q.Prime∧N₀ < q∧q % 8=r∧(m₀:ℤ)∣(δ:ℤ)*q+1:=by
  haveI:NeZero m₀:=⟨hm₀.ne'⟩
  haveI:NeZero (8*m₀):=⟨by positivity⟩
  have h8m:Nat.Coprime 8 m₀:=by
    have h2:Nat.Coprime 2 m₀:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8:=h2.pow_left 3
    omega
  have hδu:IsUnit ((δ:ℕ):ZMod m₀):=by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru:IsUnit ((r:ℕ):ZMod 8):=by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · decide
  set w:ZMod m₀:=-(((δ:ℕ):ZMod m₀))⁻¹ with hw
  have hwu:IsUnit w:=by
    rw [hw]
    have hmul:(-((((δ:ℕ):ZMod m₀)))⁻¹)*(-(((δ:ℕ):ZMod m₀)))=1:=by grind [neg_mul_neg,mul_comm,ZMod.mul_inv_of_unit]
    exact ⟨⟨_,_,hmul,by rwa [mul_comm] at hmul⟩,rfl⟩
  set e2:=ZMod.chineseRemainder h8m with he2
  set α:ZMod (8*m₀):=e2.symm (((r:ℕ):ZMod 8),w) with hα
  have hunitα:IsUnit α:=by grind [Prod.isUnit_iff,IsUnit.map]
  obtain ⟨q,hqgt,hqp,hqeq⟩:=Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit:((q:ZMod 8),(q:ZMod m₀))=(((r:ℕ):ZMod 8),w):=by
    have h1:e2 ((q:ℕ):ZMod (8*m₀))=(((r:ℕ):ZMod 8),w):=by aesop
    rw [map_natCast] at h1
    omega
  have hq8:q % 8=r:=by
    have h1:(q:ZMod 8)=((r:ℕ):ZMod 8):=(Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2:q % 8=r % 8:=(ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    omega
  have hqm₀:(m₀:ℤ)∣(δ:ℤ)*q+1:=by
    have h1:(q:ZMod m₀)=w:=(Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2:(((δ:ℤ)*q+1:ℤ):ZMod m₀)=0:=by
      push_cast
      rw [h1,hw]
      have:=ZMod.mul_inv_of_unit _ hδu
      grind
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q,hqp,hqgt,hq8,hqm₀⟩
open scoped NumberTheorySymbols in
theorem jacobi_chain_odd {m:ℕ} (hm2:m % 2=1)
    {δ q:ℕ} (hq4:q % 4=1) (hqodd:q % 2=1)
    (hδcase:(δ=1∧m % 4=1)∨(δ=2∧m % 8=3))
    (hres:(m:ℤ)∣(δ:ℤ)*q+1) :
    J((-(m:ℤ)) | q)=1:=by
  have hoddm:Odd m:=Nat.odd_iff.mpr hm2
  have hoddq:Odd q:=Nat.odd_iff.mpr hqodd
  have h1:J((-(m:ℤ)) | q)=J((-1:ℤ) | q)*J(((m:ℕ):ℤ) | q):=by grind [jacobiSym.mul_left]
  have h2:J((-1:ℤ) | q)=1:=by
    rw [jacobiSym.at_neg_one hoddq,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm:Int.gcd ((δ:ℕ):ℤ) m=1:=by aesop
  have h4:J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)=J((-1:ℤ) | m):=by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq:(((δ:ℕ):ℤ)*((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ:ℕ):ℤ)*((q:ℕ):ℤ))-(-1)=(δ:ℤ)*q+1 by ring]
        exact hres))
    exact hmodeq
  have hsq:=jacobiSym.sq_one hδm
  have h5 : J(((q:ℕ):ℤ) | m)
      = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by
    calc J(((q:ℕ):ℤ) | m)
        = J(((δ:ℕ):ℤ) | m)^2*J(((q:ℕ):ℤ) | m):=by rw [hsq,one_mul]
      _ = J(((δ:ℕ):ℤ) | m)
          * (J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)):=by ring
      _ = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by rw [h4]
  rcases hδcase with ⟨h6,hm4⟩ | ⟨h6,hm8⟩ <;> subst h6
  · have e1:J(((1:ℕ):ℤ) | m)=1:=by
      norm_num [jacobiSym.one_left]
    have e2:J((-1:ℤ) | m)=1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2,hm4]
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
  · have hm4:m % 4=3:=by omega
    have e1:J(((2:ℕ):ℤ) | m) = -1:=by
      rw [show ((2:ℕ):ℤ)=(2:ℤ) by norm_num,
        jacobiSym.at_two hoddm,ZMod.χ₈_nat_eq_if_mod_eight]
      omega
    have e2:J((-1:ℤ) | m) = -1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      omega
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
open scoped NumberTheorySymbols in
theorem jacobi_chain_even {m₀:ℕ} (hm₀2:m₀ % 2=1)
    {q:ℕ} (hqodd:q % 2=1) (hq4:q % 4=1)
    (hcase:(m₀ % 4=1∧q % 8=1)∨(m₀ % 4=3∧q % 8=5))
    (hres:(m₀:ℤ)∣(q:ℤ)+1) :
    J((-((2*m₀:ℕ):ℤ)) | q)=1:=by
  have hoddm:Odd m₀:=Nat.odd_iff.mpr hm₀2
  have hoddq:Odd q:=Nat.odd_iff.mpr hqodd
  have h1:J((-((2*m₀:ℕ):ℤ)) | q)
      = J((-1:ℤ) | q)*(J((2:ℤ) | q)*J(((m₀:ℕ):ℤ) | q)):=by
    rw [← jacobiSym.mul_left,← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2:J((-1:ℤ) | q)=1:=by
    rw [jacobiSym.at_neg_one hoddq,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m₀:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4:J(((q:ℕ):ℤ) | m₀)=J((-1:ℤ) | m₀):=by
    refine jacobiSym.mod_left' ?_
    have hmodeq:(((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m₀:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q:ℕ):ℤ))-(-1)=(q:ℤ)+1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4,hq8⟩ | ⟨hm4,hq8⟩
  · have e1:J((2:ℤ) | q)=1:=by
      rw [jacobiSym.at_two hoddq,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd,hq8]
    have e2:J((-1:ℤ) | m₀)=1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2,hm4]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
  · have e1:J((2:ℤ) | q) = -1:=by
      rw [jacobiSym.at_two hoddq,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd,hq8]
    have e2:J((-1:ℤ) | m₀) = -1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2,hm4]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
theorem exists_b_h' {m q:ℕ} [Fact q.Prime] (hqodd:q % 2=1)
    {δ:ℕ} (hδ:δ=1∨δ=2) (hmδ:δ=2 → m % 2=1)
    (hsq:IsSquare (-((m:ℕ):ZMod q))) :
    ∃ b h':ℤ,((δ:ℤ)*q)*h'=b^2+(m:ℤ):=by
  obtain ⟨r,hr⟩:=hsq
  have hb₀:(q:ℤ)∣((r.val:ℤ))^2+m:=by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    grind
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h',hh'⟩:=hb₀
    refine ⟨(r.val:ℤ),h',?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b:ℤ:=if 2∣(r.val:ℤ) then (r.val:ℤ)+q else (r.val:ℤ) with hb
    have hqb:(q:ℤ)∣b^2+m:=by
      rw [hb]
      split_ifs with h
      · have hexp:((r.val:ℤ)+q)^2+m
            = ((r.val:ℤ)^2+m)+(q:ℤ)*(2*r.val+q):=by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have h2b:(2:ℤ)∣b^2+m:=by
      obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨(b-1)/2,by omega⟩
      obtain ⟨j,hj⟩:∃ j,(m:ℤ)=2*j+1:=⟨((m:ℤ)-1)/2,by omega⟩
      exact ⟨2*k^2+2*k+j+1,by rw [hk,hj]; ring⟩
    have hcop:IsCoprime (2:ℤ) (q:ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc:Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h',hh'⟩:=hcop.mul_dvd h2b hqb
    refine ⟨b,h',?_⟩
    push_cast
    linarith [hh']
theorem exists_ankeny_data {m:ℕ} (hm:0 < m)
    (hmod:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) :
    ∃ (q:ℕ) (δ c b h' t:ℤ),
      q.Prime∧q % 4=1∧(δ=1∨δ=2)∧c=δ*q ∧
      c*h'=b^2+(m:ℤ)∧((m:ℤ)∣c*t^2+1) ∧
      IsCoprime c (m:ℤ) ∧
      (∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p)):=by
  by_cases hpar:m % 2=1
  ·
    set δN:ℕ:=if m % 8=3 then 2 else 1 with hδN
    have hδN12:δN=1∨δN=2:=by grind
    obtain ⟨q,hqp,hqgt,hq8,hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI:Fact q.Prime:=⟨hqp⟩
    have hq4:q % 4=1:=by omega
    have hqodd:q % 2=1:=by omega
    have hδcase:(δN=1∧m % 4=1)∨(δN=2∧m % 8=3):=by grind
    have hJ:=jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      omega
    obtain ⟨b,h',hch⟩:=exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm:Nat.Coprime q m:=by
      have hd1:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3:(Nat.gcd q m:ℤ)∣1:=by
        have hsub:=dvd_sub hd1 hd2
        grind
      have hd4:(Nat.gcd q m:ℤ)=1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      omega
    have hδm:Nat.Coprime δN m:=by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm:IsCoprime ((δN:ℤ)*q) ((m:ℕ):ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast:((δN:ℤ)*q)=(((δN*q:ℕ)):ℤ):=by push_cast; ring
      rw [hcast,Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q,(δN:ℤ),(δN:ℤ)*q,b,h',1,hqp,hq4,?_,rfl,hch,?_,hcm,?_⟩
    · omega
    · grind
    · intro p hpp hpm hp2
      have hpd:((p:ℕ):ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0:(((δN:ℤ)*q+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  ·
    have hm₀odd:(m/2) % 2=1:=by omega
    have hm₀pos:0 < m/2:=by omega
    have hm2:m=2*(m/2):=by omega
    set r:ℕ:=if m % 8=2 then 1 else 5 with hrdef
    have hr15:r=1∨r=5:=by grind
    obtain ⟨q,hqp,hqgt,hq8,hres⟩ :=
      exists_prime_delta (m/2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    haveI:Fact q.Prime:=⟨hqp⟩
    have hq4:q % 4=1:=by omega
    have hqodd:q % 2=1:=by omega
    have hres':((m/2:ℕ):ℤ)∣(q:ℤ)+1:=by grind
    have hcase:((m/2) % 4=1∧q % 8=1)∨((m/2) % 4=3∧q % 8=5):=by grind
    have hJ:=jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm:jacobiSym (-(m:ℤ)) q=1:=by grind
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      omega
    obtain ⟨b,h',hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd:(m:ℤ)∣(q:ℤ)+1:=by
      have h2d:(2:ℤ)∣(q:ℤ)+1:=by omega
      have hcop2:IsCoprime (2:ℤ) ((m/2:ℕ):ℤ):=by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2:ℤ)=((2:ℕ):ℤ) by norm_num,Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul:=hcop2.mul_dvd h2d hres'
      grind
    have hqm:Nat.Coprime q m:=by
      have hd1:(Nat.gcd q m:ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2:(Nat.gcd q m:ℤ)∣(q:ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3:(Nat.gcd q m:ℤ)∣1:=by
        have hsub:=dvd_sub hd1 hd2
        grind
      have hd4:(Nat.gcd q m:ℤ)=1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      omega
    have hcm:IsCoprime ((1:ℤ)*q) ((m:ℕ):ℤ):=by grind [Int.isCoprime_iff_gcd_eq_one,one_mul,Int.gcd_natCast_natCast]
    refine ⟨q,1,(1:ℤ)*q,b,h',1,hqp,hq4,Or.inl rfl,rfl,?_,?_,hcm,?_⟩
    · omega
    · grind
    · intro p hpp hpm hp2
      have hpm₀:p∣m/2:=by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd:((p:ℕ):ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0:(((q:ℤ)+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
def MinkowskiPoint:Prop :=
  ∀ m c b h' t:ℤ,0 < m → 0 < c → c*h'=b^2+m →
    ∃ x y z:ℤ,¬(x=0∧y=0∧z=0)∧formQ m c b h' t x y z < 2*m
theorem isSum3Sq_of_minkowskiPoint (W3:MinkowskiPoint) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      ThreeSquares.IsSum3Sq (n:ℤ):=by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm:0 < m:=Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q,δ,c,b,h',t,hqp,hq4,hδ,hcδ,hch,hmt,hcm,hC1⟩ :=
    exists_ankeny_data hm hmod
  have hc:0 < c:=by grind
  obtain ⟨x,y,z,hne,hlt⟩ :=
    W3 ((m:ℕ):ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt
end Ankeny
open Matrix
namespace Ankeny
lemma gamma_five_half:Real.Gamma ((3:ℝ)/2+1)=3/4*Real.sqrt Real.pi:=by
  rw [Real.Gamma_add_one (by norm_num),show ((3:ℝ)/2)=1/2+1 by norm_num,
    Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  ring
lemma sqrt_pi_pos:0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos
lemma volume_const_gt {m:ℝ} (hm:0 < m) :
    8 * (m*Real.sqrt m)
      < Real.sqrt (2*m)^3
        * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1)):=by
  have hsm:0 < Real.sqrt m:=Real.sqrt_pos.mpr hm
  have hs2:0 < Real.sqrt 2:=Real.sqrt_pos.mpr (by norm_num)
  have hsπ:=sqrt_pi_pos
  have h2m:Real.sqrt (2*m)=Real.sqrt 2*Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm:Real.sqrt m*Real.sqrt m=m:=Real.mul_self_sqrt hm.le
  have h22:Real.sqrt 2*Real.sqrt 2=2:=Real.mul_self_sqrt (by norm_num)
  have hππ:Real.sqrt Real.pi*Real.sqrt Real.pi=Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3:(3:ℝ) < Real.pi:=Real.pi_gt_three
  have hs21:(1:ℝ) < Real.sqrt 2:=by nlinarith
  have hgam:Real.sqrt Real.pi^3/(3/4*Real.sqrt Real.pi)
      = 4/3*Real.pi:=by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi*hππ
  have hcube:(Real.sqrt 2*Real.sqrt m)^3
      = 2*Real.sqrt 2*(m*Real.sqrt m):=by
    linear_combination (Real.sqrt 2*Real.sqrt m^3)*h22
      + (2*Real.sqrt 2*Real.sqrt m)*hmm
  rw [gamma_five_half,h2m,hgam,hcube,
    show 2*Real.sqrt 2*(m*Real.sqrt m)*(4/3*Real.pi)
      = 2*Real.sqrt 2*(4/3*Real.pi)*(m*Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3,hs21,hs2]
noncomputable def matM (m c b t:ℝ):Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c,t*b,m;
     Real.sqrt c,b/Real.sqrt c,0;
     0,Real.sqrt (m/c),0]
lemma matM_entries (m c b t:ℝ) (w:Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0=t*c*w 0+t*b*w 1+m*w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c*w 0+b/Real.sqrt c*w 1
    ∧ (matM m c b t).mulVec w 2=Real.sqrt (m/c)*w 1:=by
  refine ⟨?_,?_,?_⟩ <;>
    simp [matM,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
lemma matM_det {m c b t:ℝ} (hc:0 < c) :
    (matM m c b t).det=m*Real.sqrt m:=by
  have h1:Real.sqrt c*Real.sqrt (m/c)=Real.sqrt m:=by
    rw [← Real.sqrt_mul hc.le,mul_div_cancel₀ _ hc.ne']
  rw [matM,Matrix.det_fin_three]
  simp only [Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_fin_const,
    Matrix.cons_val_fin_one,Matrix.of_apply]
  linear_combination m*h1
lemma matM_normsq {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (hch:c*h'=b^2+m) (w:Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0)^2+((matM m c b t).mulVec w 1)^2
      + ((matM m c b t).mulVec w 2)^2
      = (t*(c*w 0+b*w 1)+m*w 2)^2
        + (c*w 0^2+2*b*w 0*w 1+h'*w 1^2):=by
  obtain ⟨e0,e1,e2⟩:=matM_entries m c b t w
  rw [e0,e1,e2]
  set sc:ℝ:=Real.sqrt c with hscdef
  set u:ℝ:=Real.sqrt (m/c) with hudef
  have hsc:sc*sc=c:=Real.mul_self_sqrt hc.le
  have hu:u*u*c=m:=by
    rw [hudef,Real.mul_self_sqrt (by positivity)]
    grind
  have hbs:b/sc=b*sc/c:=by grind
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1^2*c)*hu+((c*w 0+b*w 1)^2)*hsc
    + (-(c*w 1^2))*hch
open MeasureTheory in
theorem exists_int_point {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (hch:c*h'=b^2+m) :
    ∃ n : Fin 3 → ℤ,¬(n 0=0∧n 1=0∧n 2=0) ∧
      (t * (c * (n 0:ℝ)+b*(n 1:ℝ))+m*(n 2:ℝ))^2
        + (c * (n 0:ℝ)^2+2*b*(n 0:ℝ)*(n 1:ℝ)
            + h'*(n 1:ℝ)^2) < 2*m:=by
  classical
  have hsqm:0 < Real.sqrt m:=Real.sqrt_pos.mpr hm
  have h2m:(0:ℝ) < 2*m:=by linarith
  have hrpos:(0:ℝ) < Real.sqrt (2*m):=Real.sqrt_pos.mpr h2m
  have hdet:LinearMap.det (Matrix.toLin' (matM m c b t))=m*Real.sqrt m:=by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos:(0:ℝ) < m*Real.sqrt m:=mul_pos hm hsqm
  have hdetne:LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0:=by grind
  have hs₀ball:{v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = (WithLp.toLp 2:(Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2*m)):=by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Metric.mem_ball,dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords:∀ i:Fin 3,
        ‖(WithLp.toLp 2 v:EuclideanSpace ℝ (Fin 3)) i‖ = |v i|:=fun i => rfl
    simp only [hcoords,Fin.sum_univ_three,sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol:volume {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv:Convex ℝ {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}:=by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f:=(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S:Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m} with hSdef
  have hSconv:Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (matM m c b t))
  have hSsymm:∀ x∈S,-x∈S:=by simp_all [map_neg]
  have hSvol:volume S
      = ENNReal.ofReal ((m*Real.sqrt m)⁻¹)
        * volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [hSdef,Measure.addHaar_preimage_linearMap volume hdetne,hdet,
      hs₀vol,abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund:=ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.volume_fundamentalDomain]
    have hone:(Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1:Matrix (Fin 3) (Fin 3) ℝ):=by
      ext i j
      simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
    rw [hone,Matrix.det_one]
    simp
  have hballvol:volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2*m)))
      = ENNReal.ofReal (Real.sqrt (2*m)^3
          * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1))):=by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le,← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2^Module.finrank ℝ (Fin 3 → ℝ) < volume S:=by
    rw [hvolF,one_mul,hSvol,hballvol,← ENNReal.ofReal_mul (by positivity)]
    have hrank:Module.finrank ℝ (Fin 3 → ℝ)=3:=by
      simp
    rw [hrank,show ((2:ENNReal)^3)=ENNReal.ofReal 8 by
      rw [show (8:ℝ)=2^3 by norm_num,ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey:=volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  haveI:Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x,hx0,hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem:(x:Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))):=by
    have:=x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n,hn⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun:∀ j,(x:Fin 3 → ℝ) j=(n j:ℝ):=by
    intro j
    rw [← hn]
    simp [Pi.single_apply]
  refine ⟨n,?_,?_⟩
  · rintro ⟨h0,h1,h2⟩
    apply hx0
    have hcoe:(x:Fin 3 → ℝ)=0:=by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0,h1,h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS':=hxS
    rw [hSdef,Set.mem_preimage,Matrix.toLin'_apply,Set.mem_setOf_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0,hxfun 1,hxfun 2] at hxS'
    exact hxS'
theorem minkowskiPoint_holds:MinkowskiPoint:=by
  intro m c b h' t hm hc hch
  have hmR:(0:ℝ) < (m:ℝ):=by exact_mod_cast hm
  have hcR:(0:ℝ) < (c:ℝ):=by exact_mod_cast hc
  have hchR:(c:ℝ)*(h':ℝ)=(b:ℝ)^2+(m:ℝ):=by exact_mod_cast hch
  obtain ⟨n,hn0,hnlt⟩:=exists_int_point (t:=(t:ℝ)) hmR hcR hchR
  refine ⟨n 0,n 1,n 2,hn0,?_⟩
  have hcast:((formQ m c b h' t (n 0) (n 1) (n 2):ℤ):ℝ)
      < (((2:ℤ)*m:ℤ):ℝ):=by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast
theorem sum_three_squares (n:ℕ) (hn:0 < n)
    (hform:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℤ,x^2+y^2+z^2=(n:ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform
end Ankeny
theorem natural940a (n:ℕ) (h:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℕ,n=x^2+y^2+z^2:=by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0,0,0,by decide⟩
  obtain ⟨x,y,z,he⟩:=Ankeny.sum_three_squares n hn h
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  zify [Int.natCast_natAbs,sq_abs]
  exact he.symm
theorem E940asm.h31:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H1:=natural940a

end
section
namespace Erdos940BridgeH1
theorem full_sq_cube (a b:ℕ):Nat.Full 2 (a^2*b^3):=by
  intro p hp
  have hpp:p.Prime:=Nat.prime_of_mem_primeFactors hp
  have hpd:p∣a^2*b^3:=Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
  · have ha:p∣a:=hpp.dvd_of_dvd_pow h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd ha 2) _
  · have hb:p∣b:=hpp.dvd_of_dvd_pow h
    have h3:p^2∣b^3 :=
      (pow_dvd_pow p (by norm_num:2 ≤ 3)).trans (pow_dvd_pow_of_dvd hb 3)
    exact Dvd.dvd.mul_left h3 _
theorem witness (x y z:ℕ) (a₁ b₁ a₂ b₂ a₃ b₃:ℕ)
    (hx:x=a₁^2*b₁^3) (hy:y=a₂^2*b₂^3) (hz:z=a₃^2*b₃^3) :
    ∃ S:Multiset ℕ,Multiset.card S ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x+y+z=S.sum:=by
  refine ⟨x ::ₘ y ::ₘ {z},?_,?_,?_⟩
  · simp
  · intro t ht
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rw [hx]; exact full_sq_cube _ _
    · rw [hy]; exact full_sq_cube _ _
    · rw [hz]; exact full_sq_cube _ _
  · simp only [Multiset.sum_cons,Multiset.sum_singleton]
    ring
end Erdos940BridgeH1
theorem E940asm.h3121:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1:=by
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1
  intro h2
  dsimp only
  intro s p hs hp hs8 hp8 hnR
  have hnot:∀ a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3 ≠ s*p^2:=by
    intro a₁ b₁ a₂ b₂ a₃ b₃ heq
    apply hnR
    obtain ⟨S,hS1,hS2,hS3⟩:=Erdos940BridgeH1.witness _ _ _ a₁ b₁ a₂ b₂ a₃ b₃ rfl rfl rfl
    exact ⟨S,hS1,hS2,by rw [← heq,hS3]⟩
  obtain ⟨e,a₁,b₁,a₂,b₂,a₃,b₃,heq⟩:=h2 s p hs hp hs8 hp8 hnot
  obtain ⟨S,hS1,hS2,hS3⟩:=Erdos940BridgeH1.witness _ _ _ a₁ b₁ a₂ b₂ a₃ b₃ rfl rfl rfl
  exact ⟨e,S,hS1,hS2,by rw [← heq,hS3]⟩

end
section
namespace Nat
private theorem ankeny_lattice_value_eq {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (hmk:m∣k+1) {b:ℤ} (hb:(k:ℤ)∣b^2+(m:ℤ))
    {R X T:ℤ} (hne:¬ (R=0∧X=0∧T=0))
    (hRX:(m:ℤ)∣R-X) (hXT:(k:ℤ)∣X-b*T)
    (hlt:(k:ℤ)*R^2+X^2+(m:ℤ)*T^2 < 2*(m:ℤ)*(k:ℤ)) :
    (k:ℤ)*R^2+X^2+(m:ℤ)*T^2=(m:ℤ)*(k:ℤ):=by
  have hmZ:(0:ℤ) < (m:ℤ):=by exact_mod_cast hm
  have hkZ:(0:ℤ) < (k:ℤ):=by exact_mod_cast hk
  have hVnn:(0:ℤ) ≤ (k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=by
    positivity
  have hVne:(k:ℤ)*R^2+X^2+(m:ℤ)*T^2 ≠ 0:=by
    intro hV0
    have e1:(0:ℤ) ≤ (k:ℤ)*R^2:=by positivity
    have e2:(0:ℤ) ≤ X^2:=by positivity
    have e3:(0:ℤ) ≤ (m:ℤ)*T^2:=by positivity
    have g1:(k:ℤ)*R^2=0:=le_antisymm (by linarith) e1
    have g2:X^2=0:=le_antisymm (by linarith) e2
    have g3:(m:ℤ)*T^2=0:=le_antisymm (by linarith) e3
    obtain ⟨hR,hX,hT⟩:(k:ℤ)*R^2=0∧X^2=0∧(m:ℤ)*T^2=0 :=
      ⟨g1,g2,g3⟩
    have hR0:R=0:=by
      by_contra hR
      have hpos2:(0:ℤ) < (k:ℤ)*R^2 :=
        mul_pos hkZ (sq_pos_of_ne_zero hR)
      linarith
    have hX0:X=0:=by
      by_contra hX
      have hpos:(0:ℤ) < X^2:=sq_pos_of_ne_zero hX
      linarith
    have hT0:T=0:=by
      by_contra hT
      have hpos2:(0:ℤ) < (m:ℤ)*T^2 :=
        mul_pos hmZ (sq_pos_of_ne_zero hT)
      linarith
    exact hne ⟨hR0,hX0,hT0⟩
  have hVpos:(0:ℤ) < (k:ℤ)*R^2+X^2+(m:ℤ)*T^2 :=
    lt_of_le_of_ne hVnn (Ne.symm hVne)
  have hX:b*T ≡ X [ZMOD (k:ℤ)]:=Int.modEq_iff_dvd.mpr hXT
  have hkV:(k:ℤ)∣(k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=by
    have e1:(b*T)^2 ≡ X^2 [ZMOD (k:ℤ)]:=hX.pow 2
    have e2:(b*T)^2+(m:ℤ)*T^2 ≡ X^2+(m:ℤ)*T^2
        [ZMOD (k:ℤ)]:=e1.add_right _
    have hrr:(b*T)^2+(m:ℤ)*T^2=(b^2+(m:ℤ))*T^2:=by
      ring
    rw [hrr] at e2
    have hzero:(b^2+(m:ℤ))*T^2 ≡ 0 [ZMOD (k:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have hfin:X^2+(m:ℤ)*T^2 ≡ 0 [ZMOD (k:ℤ)]:=e2.symm.trans hzero
    have hdvd:(k:ℤ)∣X^2+(m:ℤ)*T^2:=by
      have h:=hfin.dvd
      rwa [zero_sub,dvd_neg] at h
    have h1:(k:ℤ)∣(k:ℤ)*R^2:=dvd_mul_right _ _
    have h:=h1.add hdvd
    rwa [← add_assoc] at h
  have hR:X ≡ R [ZMOD (m:ℤ)]:=Int.modEq_iff_dvd.mpr hRX
  have hmV:(m:ℤ)∣(k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=by
    have e1:(k:ℤ)*X^2 ≡ (k:ℤ)*R^2 [ZMOD (m:ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have hmid:(k:ℤ)*X^2+X^2 ≡ (k:ℤ)*R^2+X^2
        [ZMOD (m:ℤ)]:=e1.add (Int.ModEq.refl _)
    have hring:(k:ℤ)*X^2+X^2=((k:ℤ)+1)*X^2:=by ring
    rw [hring] at hmid
    have hkm:((k:ℤ)+1)*X^2 ≡ 0 [ZMOD (m:ℤ)]:=by
      have hcast:(m:ℤ)∣((k:ℤ)+1):=by exact_mod_cast hmk
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hcast _)
    have hfin:(k:ℤ)*R^2+X^2 ≡ 0 [ZMOD (m:ℤ)] :=
      hmid.symm.trans hkm
    have hdvd:(m:ℤ)∣(k:ℤ)*R^2+X^2:=by
      have h:=hfin.dvd
      rwa [zero_sub,dvd_neg] at h
    have h2:(m:ℤ)∣(m:ℤ)*T^2:=dvd_mul_right _ _
    exact hdvd.add h2
  have hiso:IsCoprime (m:ℤ) (k:ℤ):=by
    obtain ⟨t,ht⟩:=hmk
    refine ⟨(t:ℤ),-1,?_⟩
    have h2:((k+1:ℕ):ℤ)=((m*t:ℕ):ℤ):=by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have hmkV:(m:ℤ)*(k:ℤ)
      ∣ (k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=hiso.mul_dvd hmV hkV
  have hmkZ:(0:ℤ) < (m:ℤ)*(k:ℤ):=mul_pos hmZ hkZ
  obtain ⟨j,hj⟩:=hmkV
  have hjpos:0 < j:=by
    by_contra h
    push Not at h
    have hle:(m:ℤ)*(k:ℤ)*j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmkZ) h
    linarith
  have hjlt:j < 2:=by
    by_contra h
    push Not at h
    have hle:2*((m:ℤ)*(k:ℤ)) ≤ (m:ℤ)*(k:ℤ)*j:=by
      calc 2*((m:ℤ)*(k:ℤ))=((m:ℤ)*(k:ℤ))*2:=by ring
        _ ≤ ((m:ℤ)*(k:ℤ))*j :=
          mul_le_mul_of_nonneg_left h (le_of_lt hmkZ)
    linarith
  have hj1:j=1:=by omega
  rw [hj1,mul_one] at hj
  exact hj
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p:ℕ} [Fact p.Prime]
    {d:ℤ} (hd:¬ IsSquare (-(d:ZMod p))) (X T:ℤ) :
    Even (padicValInt p (X^2+d*T^2)):=by
  have hp2:1 < p:=(Fact.out:p.Prime).one_lt
  have hpZ:_root_.Prime (p:ℤ):=Nat.prime_iff_prime_int.mp (Fact.out:p.Prime)
  have key : ∀ N : ℕ,∀ X T:ℤ,X.natAbs+T.natAbs=N →
      Even (padicValInt p (X^2+d*T^2)):=by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T hNT
      by_cases h0:X^2+d*T^2=0
      · rw [h0,padicValInt.zero]
        exact ⟨0,rfl⟩
      by_cases hdvd:(p:ℤ)∣X^2+d*T^2
      · have hT:(p:ℤ)∣T:=by
          by_contra hT
          have hTz:(T:ZMod p) ≠ 0:=fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have hcast:(X:ZMod p)^2+(d:ZMod p)*(T:ZMod p)^2=0:=by
            have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            push_cast at h
            exact h
          set x:ZMod p:=(X:ZMod p) with hx
          set t:ZMod p:=(T:ZMod p) with ht
          set δ:ZMod p:=(d:ZMod p) with hδ
          have hx2:x^2 = -(δ*t^2):=by linear_combination hcast
          have e2:(t⁻¹)^2*t^2=1:=by
            rw [← mul_pow,inv_mul_cancel₀ hTz,one_pow]
          have e3:-(δ*t^2)*(t⁻¹)^2 = -δ:=by
            have e4:-(δ*t^2)*(t⁻¹)^2 = -δ*((t⁻¹)^2*t^2):=by
              ring
            rw [e4,e2,mul_one]
          have hsq:-(δ)=(x*t⁻¹)*(x*t⁻¹):=by
            have e:(x*t⁻¹)*(x*t⁻¹)=x^2*(t⁻¹)^2:=by ring
            rw [e,hx2,e3]
          exact hd ⟨x*t⁻¹,hsq⟩
        have hT2:(p:ℤ)∣d*T^2 :=
          dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
        have hX2:(p:ℤ)∣X^2:=(dvd_add_left hT2).mp hdvd
        have hX:(p:ℤ)∣X:=hpZ.dvd_of_dvd_pow hX2
        obtain ⟨X',hX'⟩:=hX
        obtain ⟨T',hT'⟩:=hT
        have hfactor:X^2+d*T^2
            = (p:ℤ)^2*(X'^2+d*T'^2):=by
          rw [hX',hT']
          ring
        have hSne:X'^2+d*T'^2 ≠ 0:=by
          intro hcon
          apply h0
          rw [hfactor,hcon,mul_zero]
        have hpp:padicValInt p ((p:ℤ)^2)=2:=by
          have h1:(p:ℤ)^2=(p:ℤ)*(p:ℤ):=by ring
          have hp0:(p:ℤ) ≠ 0:=by
            have:=hp2
            omega
          rw [h1,padicValInt.mul hp0 hp0,padicValInt.self hp2]
        have hval:padicValInt p (X^2+d*T^2)
            = 2+padicValInt p (X'^2+d*T'^2):=by
          rw [hfactor,padicValInt.mul (by positivity) hSne,hpp]
        have eX:X.natAbs=p*X'.natAbs:=by
          rw [hX',Int.natAbs_mul,Int.natAbs_natCast]
        have eT:T.natAbs=p*T'.natAbs:=by
          rw [hT',Int.natAbs_mul,Int.natAbs_natCast]
        have hXle:X'.natAbs ≤ X.natAbs:=by
          rw [eX]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hTle:T'.natAbs ≤ T.natAbs:=by
          rw [eT]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hne00:X ≠ 0∨T ≠ 0:=by
          by_contra hcon
          push Not at hcon
          apply h0
          rw [hcon.1,hcon.2]
          simp
        have hltN:X'.natAbs+T'.natAbs < N:=by
          have hXlt:X ≠ 0 → X'.natAbs < X.natAbs:=by
            intro hneX
            have hneX':X' ≠ 0:=by
              intro hcon
              apply hneX
              rw [hX',hcon,mul_zero]
            rw [eX]
            have hpos:0 < X'.natAbs:=Int.natAbs_pos.mpr hneX'
            calc X'.natAbs=1*X'.natAbs:=(one_mul _).symm
              _ < p*X'.natAbs:=by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          have hTlt:T ≠ 0 → T'.natAbs < T.natAbs:=by
            intro hneT
            have hneT':T' ≠ 0:=by
              intro hcon
              apply hneT
              rw [hT',hcon,mul_zero]
            rw [eT]
            have hpos:0 < T'.natAbs:=Int.natAbs_pos.mpr hneT'
            calc T'.natAbs=1*T'.natAbs:=(one_mul _).symm
              _ < p*T'.natAbs:=by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          rcases hne00 with hneX | hneT
          · have:=hXlt hneX
            omega
          · have:=hTlt hneT
            omega
        have ihE:=ih _ hltN X' T' rfl
        rw [hval]
        obtain ⟨r,hr⟩:=ihE
        exact ⟨r+1,by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd hdvd]
        exact ⟨0,rfl⟩
  exact key _ X T rfl
private theorem ankeny_exists_two_sq_of_rep {m k:ℕ} (hm:Squarefree m)
    (hk:0 < k) (hmk:m∣k+1)
    (hk4:∀ p:ℕ,p.Prime → p∣k → p % 4 ≠ 3)
    {R X T:ℤ} {N:ℕ} (hRm:(m:ℤ)=R^2+(N:ℤ))
    (hrep:(k:ℤ)*(N:ℤ)=X^2+(m:ℤ)*T^2) :
    ∃ a c:ℕ,N=a^2+c^2:=by
  by_cases hN0:N=0
  · subst hN0
    exact ⟨0,0,by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq4
  have hqprime:q.Prime:=Nat.prime_of_mem_primeFactors hq
  have hqdvdN:q∣N:=Nat.dvd_of_mem_primeFactors hq
  have:Fact q.Prime:=⟨hqprime⟩
  have hpZq:_root_.Prime (q:ℤ):=Nat.prime_iff_prime_int.mp hqprime
  have hqN:(q:ℤ)∣(N:ℤ):=by exact_mod_cast hqdvdN
  have hq0:(q:ℤ) ≠ 0:=by exact_mod_cast hqprime.ne_zero
  by_cases hqm:(q:ℤ)∣(m:ℤ)
  ·
    have hqmN:q∣m:=Int.natCast_dvd_natCast.mp hqm
    have hqk1:q∣k+1:=dvd_trans hqmN hmk
    rcases hqmN with ⟨m₁,hm₁⟩
    have hqm1:¬ q∣m₁:=by
      intro hd
      obtain ⟨t,ht⟩:=hd
      have hqq:q*q∣m:=⟨t,by rw [hm₁,ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q hqprime hqq
    have hR2:(q:ℤ)∣R^2:=by
      have e:R^2=(m:ℤ)-(N:ℤ):=by omega
      rw [e]
      obtain ⟨a,ha⟩:=hqm
      obtain ⟨b,hb⟩:=hqN
      exact ⟨a-b,by linear_combination ha-hb⟩
    have hR:(q:ℤ)∣R:=hpZq.dvd_of_dvd_pow hR2
    have hX2:(q:ℤ)∣X^2:=by
      have e:X^2=(k:ℤ)*(N:ℤ)-(m:ℤ)*T^2:=by omega
      rw [e]
      obtain ⟨a,ha⟩:=dvd_mul_of_dvd_right hqN ((k:ℤ))
      obtain ⟨b,hb⟩:=dvd_mul_of_dvd_right hqm (T^2)
      exact ⟨a-b,by linear_combination ha-hb⟩
    have hX:(q:ℤ)∣X:=hpZq.dvd_of_dvd_pow hX2
    obtain ⟨R₁,hR₁⟩:=hR
    obtain ⟨X₁,hX₁⟩:=hX
    obtain ⟨N₁,hN₁⟩:=hqdvdN
    have hdiv:(k:ℤ)*(N₁:ℤ)=(q:ℤ)*X₁^2+(m₁:ℤ)*T^2:=by
      have h:=hrep
      rw [hN₁,hm₁,hX₁] at h
      push_cast at h
      have h2:((k:ℤ)*(N₁:ℤ))*(q:ℤ)
          = ((q:ℤ)*X₁^2+(m₁:ℤ)*T^2)*(q:ℤ):=by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm:(N₁:ℤ)=(m₁:ℤ)-(q:ℤ)*R₁^2:=by
      have h:=hRm
      rw [hN₁,hm₁,hR₁] at h
      push_cast at h
      have hcan:((m₁:ℤ)-(N₁:ℤ))*(q:ℤ)
          = ((q:ℤ)*R₁^2)*(q:ℤ):=by
        linear_combination h
      have hcan2:=mul_right_cancel₀ hq0 hcan
      omega
    have hdivZ:(k:ZMod q)*((N₁:ℕ):ZMod q)
        = ((m₁:ℕ):ZMod q)*(T:ZMod q)^2:=by
      have h:=congrArg (fun z:ℤ => (z:ZMod q)) hdiv
      simpa using h
    have hNmZ:((N₁:ℕ):ZMod q)=((m₁:ℕ):ZMod q):=by
      have h:=congrArg (fun z:ℤ => (z:ZMod q)) hNm
      simpa using h
    rw [hNmZ] at hdivZ
    have hm1z:((m₁:ℕ):ZMod q) ≠ 0:=by
      intro hz
      apply hqm1
      have hz':((((m₁:ℕ)):ℤ):ZMod q)=0:=by exact_mod_cast hz
      have hdvd:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
      exact Int.natCast_dvd_natCast.mp hdvd
    have hkT:(k:ZMod q)=(T:ZMod q)^2:=by
      have h:=hdivZ
      rw [mul_comm ((m₁:ℕ):ZMod q) _] at h
      exact mul_right_cancel₀ hm1z h
    have hk1:((k:ℕ):ZMod q) = -1:=by
      have hdvd:(q:ℤ)∣((k:ℕ):ℤ)+1:=by exact_mod_cast hqk1
      have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      have hz2:((k:ℕ):ZMod q)+1=0:=by
        simpa using hz
      linear_combination hz2
    have hsqN:IsSquare (-1:ZMod q):=⟨(T:ZMod q),by rw [← hk1,hkT,pow_two]⟩
    exact absurd hq4 (ZMod.exists_sq_eq_neg_one_iff.mp hsqN)
  ·
    have hqmB:¬ q∣m:=fun hd => hqm (by exact_mod_cast hd)
    have hqk:¬ q∣k:=fun hd => (hk4 q hqprime hd) hq4
    have hNq:((N:ℕ):ZMod q)=0:=by
      have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqN
      exact_mod_cast h
    have hRmZ:((m:ℕ):ZMod q)=(R:ZMod q)^2+((N:ℕ):ZMod q):=by
      have h:=congrArg (fun z:ℤ => (z:ZMod q)) hRm
      simpa using h
    have hnsqB:¬ IsSquare (-((((m:ℕ)):ℤ):ZMod q)):=by
      intro hs
      have hRz:(R:ZMod q) ≠ 0:=by
        intro hz
        apply hqmB
        have h:((m:ℕ):ZMod q)=0:=by
          rw [hRmZ,hz,hNq]
          simp
        have h':((((m:ℕ)):ℤ):ZMod q)=0:=by exact_mod_cast h
        have hdvd:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨s,hs⟩:=hs
      have hRmz:(R:ZMod q)^2=((((m:ℕ)):ℤ):ZMod q):=by
        have h:=hRmZ
        rw [hNq,add_zero] at h
        exact_mod_cast h.symm
      have hsq1:(-1:ZMod q)
          = (s*(R:ZMod q)⁻¹)*(s*(R:ZMod q)⁻¹):=by
        have eR:(R:ZMod q)*(R:ZMod q)⁻¹ = 1:=mul_inv_cancel₀ hRz
        have e:(s*(R:ZMod q)⁻¹)*(s*(R:ZMod q)⁻¹)
            = (s*s)*((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹):=by ring
        have e3:((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)*(R:ZMod q)^2=1:=by
          have e4:((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)*(R:ZMod q)^2
              = ((R:ZMod q)*(R:ZMod q)⁻¹)^2:=by ring
          rw [e4,eR,one_pow]
        have e6:-((R:ZMod q)^2)*((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)
            = -1:=by
          have e7:-((R:ZMod q)^2)*((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)
              = -(((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)*(R:ZMod q)^2):=by
            ring
          rw [e7,e3]
        rw [e,← hs,← hRmz]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_,hsq1⟩) hq4
    have hmul:padicValInt q ((k:ℤ)*(N:ℤ))
        = padicValNat q k+padicValNat q N:=by
      have hk0:(k:ℤ) ≠ 0:=by
        have:=hk
        omega
      have hN0':(N:ℤ) ≠ 0:=by
        have:=hN0
        omega
      rw [padicValInt.mul hk0 hN0',padicValInt.of_nat,padicValInt.of_nat]
    have heven:=even_padicValInt_sq_add_mul_sq_of_not_isSquare (p:=q) hnsqB X T
    rw [← hrep,hmul,padicValNat.eq_zero_of_not_dvd hqk,zero_add] at heven
    exact heven
private theorem isSquare_neg_of_one_mod_four_case {q m:ℕ} [Fact q.Prime]
    (hq:q % 4=1) (hm:m % 4=1) (hdvd:m∣q+1) :
    IsSquare (-((m:ℕ):ZMod q))∧(-((m:ℕ):ZMod q)) ≠ 0:=by
  have hqprime:q.Prime:=Fact.out
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hmodd:Odd m:=Nat.odd_iff.mpr (by omega)
  have h2q:=hqprime.two_le
  have hqm0:((m:ℕ):ZMod q) ≠ 0:=by
    intro hz
    have hdvdZ:(q:ℤ)∣((m:ℕ):ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN:q∣m:=Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s,hs⟩:=hdvd
    rcases hdvdN with ⟨t,ht⟩
    have hqq1:q∣q+1:=⟨t*s,by rw [hs,ht]; ring⟩
    have hqq1Z:(q:ℤ)∣(q:ℤ)+1:=by exact_mod_cast hqq1
    have hq1Z:(q:ℤ)∣1:=by
      obtain ⟨a,ha⟩:=hqq1Z
      exact ⟨a-1,by linear_combination ha⟩
    have hq1:q∣1:=Int.natCast_dvd_natCast.mp hq1Z
    have hle:=Nat.le_of_dvd (by norm_num:0 < 1) hq1
    omega
  have hmod:(q:ℤ) % ((m:ℕ):ℤ)=(-1:ℤ) % ((m:ℕ):ℤ):=by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hcast:((m:ℕ):ℤ)∣(q:ℤ)+1:=by exact_mod_cast hdvd
    have h0:((q:ℤ)+1) % ((m:ℕ):ℤ)=0:=Int.emod_eq_zero_of_dvd hcast
    have heq:(q:ℤ)-(-1)=(q:ℤ)+1:=by ring
    rw [heq]
    exact h0
  have hchiq:ZMod.χ₄ (↑q:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four hq
  have hchim:ZMod.χ₄ (↑m:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four hm
  have hleg:legendreSym q (-((m:ℕ):ℤ))=1:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ hqodd,hchiq,one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm hqodd,
      jacobiSym.mod_left' hmod,jacobiSym.at_neg_one hmodd,hchim]
  have hne':(Int.cast (-((m:ℕ):ℤ)):ZMod q) ≠ 0:=by
    intro h
    apply hqm0
    have h3:=h
    simp only [Int.cast_neg,Int.cast_natCast,neg_eq_zero] at h3
    exact h3
  have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
    have h:=(legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq,by simpa using hqm0⟩
private theorem isSquare_neg_of_three_mod_eight_case {q m:ℕ} [Fact q.Prime]
    (hq:q % 4=1) (hm:m % 8=3) (hdvd:m∣2*q+1) :
    IsSquare (-((m:ℕ):ZMod q))∧(-((m:ℕ):ZMod q)) ≠ 0:=by
  have hqprime:q.Prime:=Fact.out
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hmodd:Odd m:=Nat.odd_iff.mpr (by omega)
  have h2q:=hqprime.two_le
  have hqm0:((m:ℕ):ZMod q) ≠ 0:=by
    intro hz
    have hdvdZ:(q:ℤ)∣((m:ℕ):ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN:q∣m:=Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s,hs⟩:=hdvd
    rcases hdvdN with ⟨t,ht⟩
    have hqq1:q∣2*q+1:=⟨t*s,by rw [hs,ht]; ring⟩
    have hqq1Z:(q:ℤ)∣2*(q:ℤ)+1:=by exact_mod_cast hqq1
    have hq1Z:(q:ℤ)∣1:=by
      obtain ⟨a,ha⟩:=hqq1Z
      exact ⟨a-2,by linear_combination ha⟩
    have hq1:q∣1:=Int.natCast_dvd_natCast.mp hq1Z
    have hle:=Nat.le_of_dvd (by norm_num:0 < 1) hq1
    omega
  have hmod2:(-2*(q:ℤ)) % ((m:ℕ):ℤ)=(1:ℤ) % ((m:ℕ):ℤ):=by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd2:((m:ℕ):ℤ)∣(-2*(q:ℤ))-1:=by
      have hcast:((m:ℕ):ℤ)∣2*(q:ℤ)+1:=by exact_mod_cast hdvd
      obtain ⟨a,ha⟩:=hcast
      exact ⟨-a,by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd hdvd2
  have hchiq:ZMod.χ₄ (↑q:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four hq
  have hchi8:ZMod.χ₈' (↑m:ZMod 8)=1:=by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,if_neg (by omega:¬ m % 2=0),
      if_pos (Or.inr hm)]
  have hJq:jacobiSym ((q:ℤ)) m=1:=by
    have h2q1:jacobiSym (-2*(q:ℤ)) m=1:=by
      rw [jacobiSym.mod_left' hmod2,jacobiSym.one_left]
    have hsplit:=jacobiSym.mul_left (-2:ℤ) ((q:ℤ)) m
    have hneg2:jacobiSym (-2:ℤ) m=1:=by
      rw [jacobiSym.at_neg_two hmodd]
      exact hchi8
    rw [hsplit,hneg2,one_mul] at h2q1
    exact h2q1
  have hleg:legendreSym q (-((m:ℕ):ℤ))=1:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ hqodd,hchiq,one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq hmodd).symm,hJq]
  have hne':(Int.cast (-((m:ℕ):ℤ)):ZMod q) ≠ 0:=by
    intro h
    apply hqm0
    have h3:=h
    simp only [Int.cast_neg,Int.cast_natCast,neg_eq_zero] at h3
    exact h3
  have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
    have h:=(legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq,by simpa using hqm0⟩
private theorem isSquare_neg_of_two_mod_four_case {q m:ℕ} [Fact q.Prime]
    (hm:m % 4=2) (hdvd:m∣q+1) (hq8:q % 8=(m-1) % 8) :
    q % 4=1∧IsSquare (-((m:ℕ):ZMod q))
      ∧ (-((m:ℕ):ZMod q)) ≠ 0:=by
  have hqprime:q.Prime:=Fact.out
  have hq4:q % 4=1:=by omega
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hmeven:Even m:=Nat.even_iff.mpr (by omega)
  obtain ⟨m',hm'⟩:=hmeven
  have hm2:m=2*m':=by omega
  have hm'odd:Odd m':=by
    rw [Nat.odd_iff]
    omega
  have h2q:=hqprime.two_le
  have hqm0:((m:ℕ):ZMod q) ≠ 0:=by
    intro hz
    have hdvdZ:(q:ℤ)∣((m:ℕ):ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN:q∣m:=Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s,hs⟩:=hdvd
    rcases hdvdN with ⟨t,ht⟩
    have hqq1:q∣q+1:=⟨t*s,by rw [hs,ht]; ring⟩
    have hqq1Z:(q:ℤ)∣(q:ℤ)+1:=by exact_mod_cast hqq1
    have hq1Z:(q:ℤ)∣1:=by
      obtain ⟨a,ha⟩:=hqq1Z
      exact ⟨a-1,by linear_combination ha⟩
    have hq1:q∣1:=Int.natCast_dvd_natCast.mp hq1Z
    have hle:=Nat.le_of_dvd (by norm_num:0 < 1) hq1
    omega
  have hmZ:((m:ℕ):ℤ)=2*((m':ℕ):ℤ):=by exact_mod_cast hm2
  have hmod':(q:ℤ) % ((m':ℕ):ℤ)=(-1:ℤ) % ((m':ℕ):ℤ):=by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd':m'∣q+1 :=
      dvd_trans ⟨2,by rw [hm2]; ring⟩ hdvd
    have hcast:((m':ℕ):ℤ)∣(q:ℤ)+1:=by exact_mod_cast hdvd'
    have h0:((q:ℤ)+1) % ((m':ℕ):ℤ)=0:=Int.emod_eq_zero_of_dvd hcast
    have heq:(q:ℤ)-(-1)=(q:ℤ)+1:=by ring
    rw [heq]
    exact h0
  have e1:(-((m:ℕ):ℤ)) = -(2*((m':ℕ):ℤ)):=by rw [hmZ]
  have hchiq:ZMod.χ₄ (↑q:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four hq4
  have hleg:legendreSym q (-((m:ℕ):ℤ))=1:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,e1,jacobiSym.neg _ hqodd,
      jacobiSym.mul_left,jacobiSym.at_two hqodd,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd).symm,
      jacobiSym.mod_left' hmod',jacobiSym.at_neg_one hm'odd]
    have h2:m' % 2=1:=Nat.odd_iff.mp hm'odd
    have hm'4:m' % 4=1∨m' % 4=3:=by omega
    rcases hm'4 with h1 | h3
    · have e41:ZMod.χ₄ (↑q:ZMod 4)=1:=hchiq
      have e81:ZMod.χ₈ (↑q:ZMod 8)=1:=by
        have hq81:q % 8=1:=by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by omega:¬ q % 2=0),
          if_pos (by omega:q % 8=1∨q % 8=7)]
      have e4m:ZMod.χ₄ (↑m':ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four h1
      rw [e41,e81,e4m]
      norm_num
    · have e41:ZMod.χ₄ (↑q:ZMod 4)=1:=hchiq
      have e85:ZMod.χ₈ (↑q:ZMod 8) = -1:=by
        have hq85:q % 8=5:=by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by omega:¬ q % 2=0),
          if_neg (by omega:¬ (q % 8=1∨q % 8=7))]
      have e4m:ZMod.χ₄ (↑m':ZMod 4) = -1:=by
        rw [ZMod.χ₄_nat_eq_if_mod_four,if_neg (by omega:¬ m' % 2=0),
          if_neg (by omega:¬ m' % 4=1)]
      rw [e41,e85,e4m]
      norm_num
  have hne':(Int.cast (-((m:ℕ):ℤ)):ZMod q) ≠ 0:=by
    intro h
    apply hqm0
    have h3:=h
    simp only [Int.cast_neg,Int.cast_natCast,neg_eq_zero] at h3
    exact h3
  have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
    have h:=(legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hq4,hsq,by simpa using hqm0⟩
private theorem ankeny_coprime_aux {a n:ℕ} (hodd:Odd a)
    (hcop:Nat.Coprime a n):Nat.Coprime a (4*n):=by
  have h2:Nat.Coprime a 2:=by
    obtain ⟨t,ht⟩:=hodd
    have hbez:IsCoprime (((a:ℕ)):ℤ) (((2:ℕ)):ℤ):=by
      refine ⟨1,-(t:ℤ),?_⟩
      have htZ:((a:ℕ):ℤ)=2*(t:ℤ)+1:=by exact_mod_cast ht
      omega
    have h:=Int.isCoprime_iff_nat_coprime.mp hbez
    simpa using h
  have h4:Nat.Coprime a 4:=by
    have h:=Nat.coprime_mul_iff_right.mpr ⟨h2,h2⟩
    rwa [show (2:ℕ)*2=4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4,hcop⟩
private theorem ankeny_dirichlet_prime {m a:ℕ} (hm:0 < m)
    (hcop:Nat.Coprime a (4*m)) :
    ∃ q:ℕ,q.Prime∧(4*m) < q∧q % (4*m)=a % (4*m):=by
  have hne:NeZero (4*m):=⟨by omega⟩
  have hunit:IsUnit ((a:ℕ):ZMod (4*m)) :=
    (ZMod.isUnit_iff_coprime a (4*m)).mpr hcop
  obtain ⟨q,hqgt,hqprime,hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q:=4*m) hunit (4*m)
  exact ⟨q,hqprime,hqgt,
    (ZMod.natCast_eq_natCast_iff' q a (4*m)).mp hqeq⟩
private theorem ankeny_sq_root_mod {q m:ℕ} [NeZero q]
    (hsq:IsSquare (-((m:ℕ):ZMod q))) :
    ∃ b₀:ℤ,(q:ℤ)∣b₀^2+(m:ℤ):=by
  obtain ⟨s,hs⟩:=hsq
  refine ⟨((s.val:ℕ):ℤ),?_⟩
  have hsq0:(((s.val:ℕ)):ZMod q)=s:=ZMod.natCast_zmod_val s
  have hcast:(s^2+((m:ℕ):ZMod q))=0:=by
    rw [pow_two,← hs,neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add,Int.cast_pow,Int.cast_natCast,hsq0]
  exact hcast
private theorem volume_setOf_sum_sq_lt_fin_three {r:ℝ} (hr:0 < r) :
    MeasureTheory.volume {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
        = ENNReal.ofReal r^3*ENNReal.ofReal (Real.pi*4/3)
    ∧ Convex ℝ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
    ∧ (∀ x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2},
      -x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2})
    ∧ IsOpen {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
  have hmem:∀ x:Fin 3 → ℝ,
      (∑ i,(x i)^2 < r^2)
        ↔ WithLp.toLp 2 x∈Metric.ball (0:EuclideanSpace ℝ (Fin 3)) r:=by
    intro x
    rw [Metric.mem_ball,_root_.dist_zero_right,EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have hset:{x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0:EuclideanSpace ℝ (Fin 3)) r:=by
    ext x
    simp only [Set.mem_preimage]
    exact hmem x
  have hvol:MeasureTheory.volume {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
      = ENNReal.ofReal r^3*ENNReal.ofReal (Real.pi*4/3):=by
    rw [hset,(PiLp.volume_preserving_toLp (ι:=Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have hconv:Convex ℝ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
    rw [hset]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hsymm:∀ x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2},
      -x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
    intro x hx
    change ∑ i,((-x) i)^2 < r^2
    simp only [Pi.neg_apply,neg_sq]
    exact hx
  have hopen:IsOpen {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
    rw [hset]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨hvol,hconv,hsymm,hopen⟩
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M:Matrix (Fin 3) (Fin 3) ℝ) (hdet:M.det ≠ 0)
    (r:ℝ) (hr:0 < r)
    (hvol:8 * |M.det| < (Real.pi*4/3)*r^3) :
    ∃ u:Fin 3 → ℤ,u ≠ 0 ∧
      ∑ i,((M.mulVec (fun i => ((u i:ℤ):ℝ))) i)^2 < r^2:=by
  obtain ⟨hBvol,hBconv,hBsymm,-⟩:=volume_setOf_sum_sq_lt_fin_three hr
  set f:(Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ):=Matrix.toLin' M with hf
  set S:Set (Fin 3 → ℝ):=f ⁻¹' {x | ∑ i,(x i)^2 < r^2} with hS
  have hSconv:Convex ℝ S:=hBconv.linear_preimage f
  have hSsymm:∀ x∈S,-x∈S:=by
    intro x hx
    have hx':f x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=hx
    have hneg:f (-x) ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
      rw [map_neg]
      exact hBsymm _ hx'
    exact hneg
  have hdetf:LinearMap.det f ≠ 0:=by
    rw [hf,LinearMap.det_toLin']
    exact hdet
  have hSvol:MeasureTheory.volume S=ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r^3*ENNReal.ofReal (Real.pi*4/3)):=by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdetf,
      hBvol]
    congr 1
    rw [hf,LinearMap.det_toLin',abs_inv]
  have hFvol:MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.fundamentalDomain_pi_basisFun,Real.volume_pi_Ico]
    simp
  have hfin:Module.finrank ℝ (Fin 3 → ℝ)=3:=by simp
  have hDpos:0 < |M.det|:=abs_pos.mpr hdet
  have hlat:MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2^Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S:=by
    rw [hFvol,hfin,one_mul]
    have h2:(2:ENNReal)^3=ENNReal.ofReal 8:=by
      rw [show (8:ℝ)=2^3 by norm_num,
        ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat]
    rw [h2,hSvol,← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity:(0:ℝ) ≤ r^3),
      ← ENNReal.ofReal_mul (by positivity:(0:ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul:=mul_lt_mul_of_pos_right hvol (inv_pos.mpr hDpos)
    have hinv:(8:ℝ)=8 * |M.det| * |M.det|⁻¹:=by field_simp
    rw [hinv]
    linear_combination hmul
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x,hx0,hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      hSsymm hSconv hlat
  have hymem:(↑x:Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hymem
  choose u hu using hymem
  have hAlg:∀ n:ℤ,(algebraMap ℤ ℝ) n=(((n:ℤ)):ℝ):=fun n => by simp
  have hu':∀ i,(((u i:ℤ)):ℝ)=(↑x:Fin 3 → ℝ) i:=by
    intro i
    have h1:=hu i
    rw [Pi.basisFun_repr,hAlg] at h1
    exact h1
  refine ⟨u,?_,?_⟩
  · intro hu0
    apply hx0
    have hy0:(↑x:Fin 3 → ℝ)=0:=by
      funext i
      have h1:u i=0:=by simp [hu0]
      simp only [← hu' i,h1,Int.cast_zero,Pi.zero_apply]
    exact Subtype.ext (by simpa using hy0)
  · have hM:M.mulVec (fun i => ((u i:ℤ):ℝ))=f (↑x:Fin 3 → ℝ):=by
      rw [hf,Matrix.toLin'_apply]
      congr 1
      funext i
      exact hu' i
    rw [hM]
    simpa [hS] using hxS
private theorem ankeny_exists_small_lattice_point {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (b:ℤ) :
    ∃ R X T:ℤ,¬ (R=0∧X=0∧T=0)∧(m:ℤ)∣R-X∧(k:ℤ)∣X-b*T ∧
      (k:ℤ)*R^2+X^2+(m:ℤ)*T^2 < 2*(m:ℤ)*(k:ℤ):=by
  have hmR:(0:ℝ) < (m:ℝ):=by exact_mod_cast hm
  have hkR:(0:ℝ) < (k:ℝ):=by exact_mod_cast hk
  set M:Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k:ℝ)*(m:ℝ),Real.sqrt (k:ℝ)*(k:ℝ),
        Real.sqrt (k:ℝ)*((b:ℤ):ℝ);
       0,(k:ℝ),((b:ℤ):ℝ);
       0,0,Real.sqrt (m:ℝ)] with hM
  set r:ℝ:=Real.sqrt (2*(m:ℝ)*(k:ℝ)) with hr_def
  have hr_pos:0 < r:=by
    rw [hr_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdetM:M.det
      = Real.sqrt (k:ℝ)*(m:ℝ)*((k:ℝ)*Real.sqrt (m:ℝ)):=by
    rw [Matrix.det_fin_three,hM]
    simp only [Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
      Matrix.cons_val_fin_one,Matrix.cons_val_one,Matrix.cons_val]
    ring
  have hsk:(0:ℝ) < Real.sqrt (k:ℝ):=Real.sqrt_pos.mpr hkR
  have hsm:(0:ℝ) < Real.sqrt (m:ℝ):=Real.sqrt_pos.mpr hmR
  have hdetpos:0 < M.det:=by
    rw [hdetM]
    positivity
  have hdet:M.det ≠ 0:=ne_of_gt hdetpos
  have hsq:Real.sqrt (k:ℝ)*Real.sqrt (m:ℝ)
      = Real.sqrt ((m:ℝ)*(k:ℝ)):=by
    rw [mul_comm ((m:ℝ)) ((k:ℝ))]
    exact (Real.sqrt_mul hkR.le _).symm
  have hsq2:Real.sqrt (2*(m:ℝ)*(k:ℝ))
      = Real.sqrt 2*Real.sqrt ((m:ℝ)*(k:ℝ)):=by
    rw [show 2*(m:ℝ)*(k:ℝ)=2*((m:ℝ)*(k:ℝ)) by ring,
      Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
  have ht1:(1:ℝ) < Real.sqrt 2:=by
    rw [Real.lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8:(8:ℝ) < Real.pi*4/3*2*Real.sqrt 2:=by
    have hpi:=Real.pi_gt_three
    have h3:(3:ℝ) < Real.pi*Real.sqrt 2:=by
      nlinarith [hpi,ht1,Real.pi_pos,
        Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)]
    linarith
  have hr2:r^2=2*(m:ℝ)*(k:ℝ):=by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  have hvol:8 * |M.det| < (Real.pi*4/3)*r^3:=by
    have e1:|M.det|
        = (m:ℝ)*(k:ℝ)*Real.sqrt ((m:ℝ)*(k:ℝ)):=by
      have e1':Real.sqrt (k:ℝ)*(m:ℝ)*((k:ℝ)*Real.sqrt (m:ℝ))
          = (m:ℝ)*(k:ℝ)*(Real.sqrt (k:ℝ)*Real.sqrt (m:ℝ)):=by ring
      rw [abs_of_pos hdetpos,hdetM,e1',hsq]
    have e2:r^3
        = 2 * ((m:ℝ)*(k:ℝ))
          * (Real.sqrt 2*Real.sqrt ((m:ℝ)*(k:ℝ))):=by
      have er3:r^3=r^2*r:=by ring
      rw [er3,hr2,hr_def,hsq2]
      ring
    have hP:(0:ℝ) < (m:ℝ)*(k:ℝ)*Real.sqrt ((m:ℝ)*(k:ℝ)):=by
      positivity
    have hmain:=mul_lt_mul_of_pos_left h8 hP
    rw [e1,e2]
    linear_combination hmain
  obtain ⟨u,hu0,hult⟩:=exists_int_ne_zero_sum_sq_mulVec_lt M hdet r hr_pos hvol
  set T:ℤ:=u 2 with hT
  set X:ℤ:=(k:ℤ)*u 1+b*u 2 with hX
  set R:ℤ:=(m:ℤ)*u 0+X with hR
  have e0:(M.mulVec (fun i => ((u i:ℤ):ℝ))) 0
      = Real.sqrt (k:ℝ)*((R:ℤ):ℝ):=by
    rw [hR,hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.of_apply,
      Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,
      Matrix.cons_val_one,Matrix.cons_val]
    ring
  have e1:(M.mulVec (fun i => ((u i:ℤ):ℝ))) 1=((X:ℤ):ℝ):=by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.of_apply,
      Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,
      Matrix.cons_val_one,Matrix.cons_val]
    ring
  have e2:(M.mulVec (fun i => ((u i:ℤ):ℝ))) 2
      = Real.sqrt (m:ℝ)*((T:ℤ):ℝ):=by
    rw [hT,hM]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.of_apply,
      Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,
      Matrix.cons_val_one,Matrix.cons_val]
    ring
  have hksq:Real.sqrt (k:ℝ)^2=(k:ℝ):=Real.sq_sqrt hkR.le
  have hmsq:Real.sqrt (m:ℝ)^2=(m:ℝ):=Real.sq_sqrt hmR.le
  rw [Fin.sum_univ_three,e0,e1,e2,mul_pow,mul_pow,hksq,hmsq,hr2] at hult
  have hint:(k:ℤ)*R^2+X^2+(m:ℤ)*T^2
      < 2*(m:ℤ)*(k:ℤ):=by
    exact_mod_cast hult
  have hdivR:(m:ℤ)∣R-X:=⟨u 0,by rw [hR]; ring⟩
  have hdivX:(k:ℤ)∣X-b*T:=⟨u 1,by rw [hX,hT]; ring⟩
  have hne:¬ (R=0∧X=0∧T=0):=by
    rintro ⟨hR0,hX0,hT0⟩
    apply hu0
    have hk0:(k:ℤ) ≠ 0:=by exact_mod_cast hk.ne'
    have hm0:(m:ℤ) ≠ 0:=by exact_mod_cast hm.ne'
    have hu2:u 2=0:=by
      rw [hT] at hT0
      exact hT0
    have hu1:u 1=0:=by
      have hX':(k:ℤ)*u 1+b*u 2=0:=by
        rw [← hX]
        exact hX0
      rw [hu2,mul_zero,add_zero] at hX'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hk0 hX'
    have hu0':u 0=0:=by
      have hR':(m:ℤ)*u 0+X=0:=by
        rw [← hR]
        exact hR0
      rw [hX0,add_zero] at hR'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hm0 hR'
    funext i
    fin_cases i
    · simpa using hu0'
    · simpa using hu1
    · simpa using hu2
  exact ⟨R,X,T,hne,hdivR,hdivX,hint⟩
private theorem ankeny_exists_three_sq_of_aux {m k:ℕ} (hm:Squarefree m)
    (hk:0 < k) (hmk:m∣k+1) {b:ℤ} (hb:(k:ℤ)∣b^2+(m:ℤ))
    (hk4:∀ p:ℕ,p.Prime → p∣k → p % 4 ≠ 3) :
    ∃ x y z:ℕ,x^2+y^2+z^2=m:=by
  have hmpos:0 < m:=Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R,X,T,hne,hRX,hXT,hlt⟩ :=
    ankeny_exists_small_lattice_point hmpos hk b
  have hval:=ankeny_lattice_value_eq hmpos hk hmk hb hne hRX hXT hlt
  have hmZ:(0:ℤ) < (m:ℤ):=by exact_mod_cast hmpos
  have hkZ:(0:ℤ) < (k:ℤ):=by exact_mod_cast hk
  have hRle:R^2 ≤ (m:ℤ):=by
    have h1:(k:ℤ)*R^2 ≤ (k:ℤ)*(m:ℤ):=by
      have hnn:(0:ℤ) ≤ X^2+(m:ℤ)*T^2:=by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hkZ
  have hsq:((((R.natAbs^2:ℕ))):ℤ)=R^2:=by
    exact_mod_cast Int.natAbs_sq R
  have hRnat:R.natAbs^2 ≤ m:=by
    have h2:(((R.natAbs^2:ℕ)):ℤ) ≤ ((m:ℕ):ℤ):=by
      rw [hsq]
      exact hRle
    exact_mod_cast h2
  set N:ℕ:=m-R.natAbs^2 with hN
  have hNadd:R.natAbs^2+N=m:=Nat.add_sub_cancel' hRnat
  have hRm:(m:ℤ)=R^2+(N:ℤ):=by
    have h2:(N:ℤ)=(m:ℤ)-R^2:=by
      rw [hN,Nat.cast_sub hRnat,hsq]
    linarith
  have hrep:(k:ℤ)*(N:ℤ)=X^2+(m:ℤ)*T^2:=by
    linear_combination -hval-(k:ℤ)*hRm
  obtain ⟨a,c,hac⟩:=ankeny_exists_two_sq_of_rep hm hk hmk hk4 hRm hrep
  exact ⟨R.natAbs,a,c,by omega⟩
private theorem ankeny_exists_aux_modulus {m:ℕ} (hm:0 < m)
    (hmod:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) :
    ∃ k:ℕ,0 < k ∧ ∃ b:ℤ,m∣k+1∧(k:ℤ)∣b^2+(m:ℤ)
      ∧ ∀ p:ℕ,p.Prime → p∣k → p % 4 ≠ 3:=by
  have hcase:m % 4=1∨m % 4=2∨m % 8=3:=by omega
  rcases hcase with h4 | h4 | h8
  ·
    have hm1:1 ≤ m:=by omega
    have hodd:Odd (2*m-1):=Nat.odd_iff.mpr (by omega)
    have hcopm:Nat.Coprime (2*m-1) m:=by
      have haZ:(((2*m-1:ℕ)):ℤ)=2*(m:ℤ)-1:=by omega
      have hbez:IsCoprime (((2*m-1:ℕ)):ℤ) (((m:ℕ)):ℤ):=⟨-1,2,by omega⟩
      have h:=Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop:=ankeny_coprime_aux hodd hcopm
    obtain ⟨q,hqprime,hqgt,hqm_eq⟩:=ankeny_dirichlet_prime hm hcop
    have ha4:(2*m-1) % 4=1:=by omega
    have ha_lt:2*m-1 < 4*m:=by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4:q % 4=1:=by
      have hdiv:=Nat.div_add_mod q (4*m)
      rw [hqm_eq] at hdiv
      have hq:q=(2*m-1)+4*(m*(q/(4*m))):=by
        linear_combination -hdiv
      rw [hq,Nat.add_mul_mod_self_left,ha4]
    have hdivm:m∣q+1:=by
      have hdiv:=Nat.div_add_mod q (4*m)
      rw [hqm_eq] at hdiv
      refine ⟨4*(q/(4*m))+2,?_⟩
      calc q+1=(4*m*(q/(4*m))+(2*m-1))+1:=by omega
        _ = 4*m*(q/(4*m))+2*m:=by
          rw [add_assoc,Nat.sub_add_cancel (by omega:1 ≤ 2*m)]
        _ = m*(4*(q/(4*m))+2):=by ring
    have:Fact q.Prime:=⟨hqprime⟩
    have:NeZero q:=⟨hqprime.ne_zero⟩
    obtain ⟨hsq,hne⟩:=isSquare_neg_of_one_mod_four_case hq4 h4 hdivm
    obtain ⟨b₀,hb0⟩:=ankeny_sq_root_mod hsq
    refine ⟨q,hqprime.pos,b₀,hdivm,hb0,?_⟩
    intro p hpprime hpk
    have h2:=hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  ·
    have hm2:2 ≤ m:=by omega
    have hodd:Odd (m-1):=Nat.odd_iff.mpr (by omega)
    have hcopm:Nat.Coprime (m-1) m:=by
      have haZ:(((m-1:ℕ)):ℤ)=(m:ℤ)-1:=by omega
      have hbez:IsCoprime (((m-1:ℕ)):ℤ) (((m:ℕ)):ℤ):=⟨-1,1,by omega⟩
      have h:=Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop:=ankeny_coprime_aux hodd hcopm
    obtain ⟨q,hqprime,hqgt,hqm_eq⟩:=ankeny_dirichlet_prime hm hcop
    have ha4:(m-1) % 4=1:=by omega
    have ha_lt:m-1 < 4*m:=by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4:q % 4=1:=by
      have hdiv:=Nat.div_add_mod q (4*m)
      rw [hqm_eq] at hdiv
      have hq:q=(m-1)+4*(m*(q/(4*m))):=by
        linear_combination -hdiv
      rw [hq,Nat.add_mul_mod_self_left,ha4]
    have hdivm:m∣q+1:=by
      have hdiv:=Nat.div_add_mod q (4*m)
      rw [hqm_eq] at hdiv
      refine ⟨4*(q/(4*m))+1,?_⟩
      calc q+1=(4*m*(q/(4*m))+(m-1))+1:=by omega
        _ = 4*m*(q/(4*m))+m:=by
          rw [add_assoc,Nat.sub_add_cancel (by omega:1 ≤ m)]
        _ = m*(4*(q/(4*m))+1):=by ring
    have hq8:q % 8=(m-1) % 8:=by
      have hdiv:=Nat.div_add_mod q (4*m)
      rw [hqm_eq] at hdiv
      have e8:8*((m/2)*(q/(4*m)))=4*(m*(q/(4*m))):=by
        have hm2eq:m=2*(m/2):=by omega
        calc 8*((m/2)*(q/(4*m)))
            = 4*((2*(m/2))*(q/(4*m))):=by ring
          _ = 4*(m*(q/(4*m))):=by rw [← hm2eq]
      have hq:q=(m-1)+8*((m/2)*(q/(4*m))):=by
        linear_combination -hdiv-e8
      rw [hq,Nat.add_mul_mod_self_left]
    have:Fact q.Prime:=⟨hqprime⟩
    have:NeZero q:=⟨hqprime.ne_zero⟩
    obtain ⟨hq4',hsq,hne⟩:=isSquare_neg_of_two_mod_four_case h4 hdivm hq8
    obtain ⟨b₀,hb0⟩:=ankeny_sq_root_mod hsq
    refine ⟨q,hqprime.pos,b₀,hdivm,hb0,?_⟩
    intro p hpprime hpk
    have h2:=hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  ·
    have hmodd:Odd m:=Nat.odd_iff.mpr (by omega)
    have hodd:Odd ((m-1)/2):=Nat.odd_iff.mpr (by omega)
    have hcopm:Nat.Coprime ((m-1)/2) m:=by
      have haZ:2*((((m-1)/2:ℕ)):ℤ)=(m:ℤ)-1:=by omega
      have hbez:IsCoprime ((((m-1)/2:ℕ)):ℤ) (((m:ℕ)):ℤ):=⟨-2,1,by omega⟩
      have h:=Int.isCoprime_iff_nat_coprime.mp hbez
      simpa only [Int.natAbs_natCast] using h
    have hcop:=ankeny_coprime_aux hodd hcopm
    obtain ⟨q,hqprime,hqgt,hqm_eq⟩:=ankeny_dirichlet_prime hm hcop
    have ha4:((m-1)/2) % 4=1:=by omega
    have ha_lt:(m-1)/2 < 4*m:=by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4:q % 4=1:=by
      have hdiv:=Nat.div_add_mod q (4*m)
      rw [hqm_eq] at hdiv
      have hq:q=((m-1)/2)+4*(m*(q/(4*m))):=by
        linear_combination -hdiv
      rw [hq,Nat.add_mul_mod_self_left,ha4]
    have hdivm:m∣2*q+1:=by
      have hdiv:=Nat.div_add_mod q (4*m)
      rw [hqm_eq] at hdiv
      have e:2*((m-1)/2)+1=m:=by omega
      refine ⟨8*(q/(4*m))+1,?_⟩
      calc 2*q+1=2*(4*m*(q/(4*m))+(m-1)/2)+1:=by
            omega
        _ = 8*m*(q/(4*m))+(2*((m-1)/2)+1):=by ring
        _ = 8*m*(q/(4*m))+m:=by rw [e]
        _ = m*(8*(q/(4*m))+1):=by ring
    have:Fact q.Prime:=⟨hqprime⟩
    have:NeZero q:=⟨hqprime.ne_zero⟩
    obtain ⟨hsq,hne⟩:=isSquare_neg_of_three_mod_eight_case hq4 h8 hdivm
    obtain ⟨b₀,hb0⟩:=ankeny_sq_root_mod hsq
    have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
    obtain ⟨tq,htq⟩:=hqodd
    have hqoddZ:Odd (((q:ℕ)):ℤ):=⟨(tq:ℤ),by exact_mod_cast htq⟩
    obtain ⟨tm,htm⟩:=hmodd
    have hmoddZ:Odd (((m:ℕ)):ℤ):=⟨(tm:ℤ),by exact_mod_cast htm⟩
    have hqpos:0 < q:=hqprime.pos
    have hcop2q:IsCoprime (((2:ℕ)):ℤ) (((q:ℕ)):ℤ):=⟨-tq,1,by omega⟩
    have hdivs:∀ p:ℕ,p.Prime → p∣2*q → p % 4 ≠ 3:=by
      intro p hpprime hpk
      have h2:=hpprime.two_le
      rcases (Nat.Prime.dvd_mul hpprime).mp hpk with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2'
        · omega
        · rw [h2']
          decide
      · rcases (Nat.dvd_prime hqprime).mp h with h1 | h2'
        · omega
        · rw [h2']
          omega
    by_cases hbodd:Odd b₀
    · have h2dvd:(2:ℤ)∣b₀^2+(m:ℤ):=by
        have hsq_odd:Odd (b₀^2):=by
          rw [pow_two]
          exact hbodd.mul hbodd
        have heven2:Even (b₀^2+(m:ℤ)):=hsq_odd.add_odd hmoddZ
        obtain ⟨r,hr⟩:=heven2
        exact ⟨r,by omega⟩
      have h2q:(((2*q:ℕ)):ℤ)∣b₀^2+(m:ℤ):=by
        have h:=hcop2q.mul_dvd h2dvd hb0
        have e:(((2*q:ℕ)):ℤ)=((2:ℕ):ℤ)*(((q:ℕ)):ℤ):=by simp
        rw [e]
        exact h
      exact ⟨2*q,mul_pos (by norm_num) hqprime.pos,b₀,hdivm,h2q,hdivs⟩
    · have heven:Even b₀:=Int.not_odd_iff_even.mp hbodd
      have hbodd':Odd (b₀+((q:ℕ):ℤ)):=heven.add_odd hqoddZ
      have hqb:(q:ℤ)∣(b₀+((q:ℕ):ℤ))^2+(m:ℤ):=by
        have e:(b₀+((q:ℕ):ℤ))^2+(m:ℤ)
            = (b₀^2+(m:ℤ))+(q:ℤ)*(2*b₀+(q:ℤ)):=by ring
        rw [e]
        exact dvd_add hb0 (dvd_mul_right _ _)
      have h2dvd:(2:ℤ)∣(b₀+((q:ℕ):ℤ))^2+(m:ℤ):=by
        have hsq_odd:Odd ((b₀+((q:ℕ):ℤ))^2):=by
          rw [pow_two]
          exact hbodd'.mul hbodd'
        have heven2:Even ((b₀+((q:ℕ):ℤ))^2+(m:ℤ)) :=
          hsq_odd.add_odd hmoddZ
        obtain ⟨r,hr⟩:=heven2
        exact ⟨r,by omega⟩
      have h2q:(((2*q:ℕ)):ℤ)∣(b₀+((q:ℕ):ℤ))^2+(m:ℤ):=by
        have h:=hcop2q.mul_dvd h2dvd hqb
        have e:(((2*q:ℕ)):ℤ)=((2:ℕ):ℤ)*(((q:ℕ)):ℤ):=by simp
        rw [e]
        exact h
      exact ⟨2*q,mul_pos (by norm_num) hqprime.pos,b₀+((q:ℕ):ℤ),hdivm,h2q,hdivs⟩
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m:ℕ}
    (hm:Squarefree m) (h7:m % 8 ≠ 7) :
    ∃ x y z:ℕ,x^2+y^2+z^2=m:=by
  have hmpos:0 < m:=Nat.pos_of_ne_zero hm.ne_zero
  have h4:¬ 4∣m:=by
    intro hdvd
    have h22:2*2∣m:=by
      have h44:(4:ℕ)=2*2:=rfl
      rwa [h44] at hdvd
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two h22
  have hmod:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6:=by
    have h8:m % 8 < 8:=Nat.mod_lt _ (by norm_num)
    have h0:m % 8 ≠ 0:=by
      intro h0
      apply h4
      have hdvd8:8∣m:=Nat.dvd_of_mod_eq_zero h0
      omega
    have h44:m % 8 ≠ 4:=by
      intro h44
      apply h4
      have hdiv:=Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k,hk,b,hmk,hb,hk4⟩:=ankeny_exists_aux_modulus hmpos hmod
  exact ankeny_exists_three_sq_of_aux hm hk hmk hb hk4
private theorem odd_mod_eight {c:ℕ} (h:Odd c) :
    c % 8=1∨c % 8=3∨c % 8=5∨c % 8=7:=by
  obtain ⟨t,ht⟩:=h
  omega
theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n:Nat)
    (h:¬ ∃ a b:Nat,n=4^a*(8*b+7)) :
    ∃ x y z:Nat,x^2+y^2+z^2=n:=by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0,0,0,by simp⟩
  obtain ⟨e,n',hn4,hn_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have hn'pos:0 < n':=Nat.pos_of_ne_zero fun h0 => hn.ne' (by rw [hn_eq,h0,mul_zero])
  obtain ⟨m,c,hmpos,hc,hcm,hmsq⟩:=Nat.sq_mul_squarefree_of_pos hn'pos
  have hcodd:Odd c:=by
    by_contra hcon
    rw [Nat.not_odd_iff_even] at hcon
    obtain ⟨t,ht⟩:=hcon
    apply hn4
    have h4c:4∣c^2:=⟨t*t,by rw [ht]; ring⟩
    have hc2n:c^2∣n':=⟨m,hcm.symm⟩
    exact dvd_trans h4c hc2n
  have hc2:c^2 % 8=1:=by
    have hodd8:=odd_mod_eight hcodd
    rw [Nat.pow_mod]
    rcases hodd8 with h | h | h | h <;> rw [h]
  have hnm:n' % 8=m % 8:=by
    have e:(c^2*m) % 8=m % 8:=by
      rw [Nat.mul_mod,hc2,Nat.one_mul]
      omega
    rwa [hcm] at e
  have hm7:m % 8 ≠ 7:=by
    intro hm7
    apply h
    have hnm7:n' % 8=7:=hnm.trans hm7
    have hn'':n'=8*(n'/8)+7:=by omega
    refine ⟨e,n'/8,?_⟩
    rw [hn_eq,← hn'']
  obtain ⟨x,y,z,hxyz⟩ :=
    exists_three_sq_of_squarefree_of_mod_eight_ne_seven hmsq hm7
  have h4e:(4:ℕ)^e=(2^e)^2:=by
    have g1:(4:ℕ)^e=2^(2*e):=by
      rw [show (4:ℕ)=2^2 by norm_num,← pow_mul]
    have g2:(2^e)^2=2^(e*2):=by
      rw [← pow_mul]
    rw [g1,g2,mul_comm e 2]
  have hfin:(2^e*c*x)^2+(2^e*c*y)^2+(2^e*c*z)^2
      = 4^e*n':=by
    rw [← hcm,← hxyz,h4e]
    ring
  refine ⟨2^e*c*x,2^e*c*y,2^e*c*z,?_⟩
  rw [hn_eq]
  exact hfin
end Nat
namespace PowerfulShell
private lemma threeSq (n:ℕ) (hn:n % 8=3∨n % 8=5∨n % 8=1) :
    ∃ x y z:ℤ,x^2+y^2+z^2=n:=by
  have hn':¬ ∃ i j:ℕ,n=4^i*(8*j+7):=by
    rintro ⟨i,j,rfl⟩
    cases i with
    | zero => simp only [pow_zero,one_mul] at hn; omega
    | succ i =>
      have:4∣4^(i+1)*(8*j+7) :=
        dvd_mul_of_dvd_left (dvd_pow_self 4 (by omega)) _
      omega
  obtain ⟨x,y,z,h⟩:=Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n hn'
  exact ⟨x,y,z,by exact_mod_cast h⟩
private lemma five_dvd (x:ℤ):(x:ZMod 5)=0↔(5:ℤ)∣x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x 5
private lemma permute (a b c m:ℤ)
    (h:a^2+b^2+c^2=m) (hm:(m:ZMod 5) ≠ 0) :
    ∃ u v w:ℤ,u^2+v^2+w^2=m ∧
      (u:ZMod 5)^2+(v:ZMod 5)^2 ≠ 0:=by
  have hh:=congrArg (fun r:ℤ => (r:ZMod 5)) h
  push_cast at hh
  rw [← hh] at hm
  have check:∀ i j k:ZMod 5,i+j+k ≠ 0 → i+j ≠ 0∨i+k ≠ 0∨j+k ≠ 0 :=
    by decide
  rcases check _ _ _ hm with h1 | h2 | h3
  · exact ⟨a,b,c,h,h1⟩
  · exact ⟨a,c,b,by linarith,h2⟩
  · exact ⟨b,c,a,by linarith,h3⟩
private lemma auxiliary (p:ℕ) (hp:13 ≤ p) (hodd:Odd p) (h5:¬ 5∣p) :
    ∃ t a b c:ℤ,t^2+25*(a^2+b^2+c^2)=(p:ℤ)^2 ∧
      (t:ZMod 5) ≠ 0∧(a:ZMod 5)^2+(b:ZMod 5)^2 ≠ 0:=by
  obtain ⟨k,hk⟩:=hodd
  let m:=2*p-25
  have hm:m+25=2*p:=by unfold m; omega
  have hm8:m % 8=5∨m % 8=1:=by omega
  have hm5:((m:ℤ):ZMod 5) ≠ 0:=by
    push_cast
    rw [Ne,ZMod.natCast_eq_zero_iff]; omega
  obtain ⟨x,y,z,h⟩:=threeSq m (.inr hm8)
  obtain ⟨a,b,c,h',hab⟩:=permute x y z _ h hm5
  refine ⟨(p:ℤ)-25,a,b,c,?_,?_,hab⟩
  · rw [h']
    have hm':(m:ℤ)+25=2*(p:ℤ):=by exact_mod_cast hm
    linear_combination 25*hm'
  · rw [Ne,five_dvd]; omega
private lemma reorder (x y z s:ℤ) (h:x^2+y^2+z^2=5*s) :
    ∃ X Y q:ℤ,X^2+Y^2+(5*q)^2=5*s:=by
  have hh:=congrArg (fun r:ℤ => (r:ZMod 5)) h
  push_cast at hh
  rw [show (5:ZMod 5)=0 by decide,zero_mul] at hh
  have h0:∀ i j k:ZMod 5,i^2+j^2+k^2=0 → i=0∨j=0∨k=0:=by
    decide
  rcases h0 _ _ _ hh with hx | hy | hz
  · obtain ⟨q,rfl⟩:=(five_dvd x).mp hx
    exact ⟨y,z,q,by linarith⟩
  · obtain ⟨q,rfl⟩:=(five_dvd y).mp hy
    exact ⟨x,z,q,by linarith⟩
  · obtain ⟨q,rfl⟩:=(five_dvd z).mp hz
    exact ⟨x,y,q,h⟩
private lemma prepare (x y q s:ℤ) (h:x^2+y^2+(5*q)^2=5*s) :
    ∃ X Y Q:ℤ,X^2+Y^2+(5*Q)^2=5*s ∧
      ((X:ZMod 5) ≠ 0∨5∣Q):=by
  by_cases hx:(x:ZMod 5)=0
  · by_cases hy:(y:ZMod 5)=0
    · obtain ⟨u,rfl⟩:=(five_dvd x).mp hx
      obtain ⟨v,rfl⟩:=(five_dvd y).mp hy
      by_cases hu:5∣u
      · exact ⟨5*v,5*q,u,by linarith,.inr hu⟩
      by_cases h':(5:ℤ)∣3*u+4*v
      · refine ⟨3*u-4*v,4*u+3*v,q,?_,.inl ?_⟩
        · linarith
        · rw [Ne,five_dvd]; omega
      · refine ⟨3*u+4*v,4*u-3*v,q,?_,.inl ?_⟩
        · linarith
        · exact mt (five_dvd _).mp h'
    · exact ⟨y,x,q,by linarith,.inl hy⟩
  · exact ⟨x,y,q,h,.inl hx⟩
private lemma quarter_turns (a b x y q:ZMod 5)
    (hab:a^2+b^2 ≠ 0)
    (hxy:x^2+y^2=0) (hx:x ≠ 0) (hq:q ≠ 0) :
    q+2*(a*y-b*x)=0∨q-2*(a*y-b*x)=0 ∨
    q+2*(b*y+a*x)=0∨q-2*(b*y+a*x)=0:=by
  have check:∀ d e r:ZMod 5,d^2+e^2=0 → (d ≠ 0∨e ≠ 0) → r ≠ 0 →
      r+2*d=0∨r-2*d=0∨r+2*e=0∨r-2*e=0:=by decide
  apply check _ _ _ _ _ hq
  · rw [show (a*y-b*x)^2+(b*y+a*x)^2 =
        (a^2+b^2)*(x^2+y^2) by ring,hxy,mul_zero]
  · by_contra! h
    apply (by decide:∀ i j:ZMod 5,i ≠ 0 → j ≠ 0 → i*j ≠ 0) _ _ hab hx
    rw [show (a^2+b^2)*x=a*(b*y+a*x)-b*(a*y-b*x) by ring,
      h.1,h.2,mul_zero,mul_zero,sub_zero]
private lemma choose_turn (a b x y q:ℤ)
    (hab:(a:ZMod 5)^2+(b:ZMod 5)^2 ≠ 0)
    (hxy:(x:ZMod 5)^2+(y:ZMod 5)^2=0)
    (hx:(x:ZMod 5) ≠ 0) (hq:¬ 5∣q) :
    ∃ A B:ℤ,A^2+B^2=a^2+b^2∧5∣q+2*(A*y-B*x):=by
  rcases quarter_turns _ _ _ _ q hab hxy hx (mt (five_dvd q).mp hq) with h | h | h | h
  · refine ⟨a,b,rfl,?_⟩
    rw [← five_dvd]; push_cast; exact h
  · refine ⟨-a,-b,by ring,?_⟩
    rw [← five_dvd]; push_cast; linear_combination h
  · refine ⟨b,-a,by ring,?_⟩
    rw [← five_dvd]; push_cast; linear_combination h
  · refine ⟨-b,a,by ring,?_⟩
    rw [← five_dvd]; push_cast; linear_combination h
private lemma rotate (t a b c x y q:ℤ)
    (ht:5∣t*q+2*(a*y-b*x)) :
    ∃ X Y W:ℤ,X^2+Y^2+(25*W)^2 =
      (x^2+y^2+(5*q)^2)*(t^2+25*(a^2+b^2+c^2))^2:=by
  let R:=a^2+b^2+c^2
  let D:=t^2-25*R
  let E:=a*x+b*y+c*(5*q)
  let X:=D*x+50*a*E+10*t*(b*(5*q)-c*y)
  let Y:=D*y+50*b*E+10*t*(c*x-a*(5*q))
  let Z:=D*(5*q)+50*c*E+10*t*(a*y-b*x)
  obtain ⟨k,hk⟩:=ht
  have hd:25∣Z:=by
    refine ⟨t*k-5*R*q+2*c*E,?_⟩
    unfold Z D
    linear_combination 5*t*hk
  obtain ⟨w,hw⟩:=hd
  refine ⟨X,Y,w,?_⟩
  rw [← hw]
  unfold X Y Z D E R
  ring
private lemma scaled (s p:ℕ) (hs:s % 8=7)
    (hp:13 ≤ p) (hodd:Odd p) (h5p:¬ 5∣p) :
    ∃ X Y W:ℤ,X^2+Y^2+(25*W)^2 =
      5*(s:ℤ)*((p:ℤ)^2)^2:=by
  have h5s:(5*s) % 8=3:=by omega
  obtain ⟨u,v,w,hw⟩:=threeSq _ (.inl h5s)
  push_cast at hw
  obtain ⟨x₀,y₀,q₀,h₀⟩:=reorder _ _ _ _ hw
  obtain ⟨x,y,q,h,hq⟩:=prepare _ _ _ _ h₀
  by_cases h5:5∣q
  · obtain ⟨r,rfl⟩:=h5
    let m:=(p:ℤ)^2
    refine ⟨x*m,y*m,r*m,?_⟩
    rw [← h]
    change _ = _ * m^2
    ring
  have hxy:=congrArg (fun r:ℤ => (r:ZMod 5)) h
  push_cast at hxy
  rw [show (5:ZMod 5)=0 by decide,zero_mul,zero_mul,zero_pow (by decide),add_zero] at hxy
  obtain ⟨t,a,b,c,hm,ht5,hab⟩:=auxiliary p hp hodd h5p
  have htq:¬ 5∣t*q:=by
    rw [← five_dvd,Int.cast_mul]
    exact (by decide:∀ i j:ZMod 5,i ≠ 0 → j ≠ 0 → i*j ≠ 0) _ _ ht5
      (mt (five_dvd q).mp h5)
  obtain ⟨A,B,hAB,ht⟩:=choose_turn a b x y (t*q) hab hxy (hq.resolve_right h5) htq
  obtain ⟨X,Y,W,hrot⟩:=rotate t A B c x y q ht
  rw [h,hAB,hm] at hrot
  exact ⟨X,Y,W,hrot⟩
private lemma divide_five (x y:ℤ) (h:5∣x^2+y^2) :
    ∃ u v:ℤ,x^2+y^2=5*(u^2+v^2):=by
  have hh:=(five_dvd _).mpr h
  push_cast at hh
  have check:∀ i j:ZMod 5,i^2+j^2=0 →
      2*i+j=0∨2*i-j=0:=by decide
  have choice:∃ z:ℤ,z^2=y^2∧5∣2*x+z:=by
    rcases check _ _ hh with hp | hm
    · refine ⟨y,rfl,?_⟩
      rw [← five_dvd]; push_cast; exact hp
    · refine ⟨-y,by ring,?_⟩
      rw [← five_dvd]; push_cast; rw [← sub_eq_add_neg]; exact hm
  obtain ⟨z,hz,hu⟩:=choice
  have hv:5∣x-2*z:=by omega
  obtain ⟨u,hu⟩:=hu
  obtain ⟨v,hv⟩:=hv
  refine ⟨u,v,?_⟩
  rw [← hz]
  apply mul_left_cancel₀ (by decide:(5:ℤ) ≠ 0)
  calc 5*(x^2+z^2)=(2*x+z)^2+(x-2*z)^2:=by ring
    _ = _:=by rw [hu,hv]; ring
theorem representation (s p:ℕ) (hs:s % 8=7)
    (hp:13 ≤ p) (hodd:Odd p) (h5p:¬ 5∣p) :
    ∃ u v w:ℕ,u^2+v^2+w^2*5^3=s*(p^2)^2:=by
  obtain ⟨x,y,w,hw⟩:=scaled s p hs hp hodd h5p
  have hd:5∣x^2+y^2:=by
    refine ⟨(s:ℤ)*((p:ℤ)^2)^2-125*w^2,?_⟩
    linear_combination hw
  obtain ⟨u,v,huv⟩:=divide_five x y hd
  refine ⟨u.natAbs,v.natAbs,w.natAbs,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simp only [sq_abs]
  rw [huv] at hw
  apply mul_left_cancel₀ (by decide:(5:ℤ) ≠ 0)
  linear_combination hw
end PowerfulShell
theorem E940asm.h3122:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H2:=by
  intro s p _ hp hs hp8 _
  have h9:p ≠ 9:=by rintro rfl; norm_num at hp
  have hp2:=hp.two_le
  have h5:¬ 5∣p:=by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  have hodd:Odd p:=⟨p/2,by omega⟩
  obtain ⟨u,v,w,h⟩:=PowerfulShell.representation s p hs (by omega) hodd h5
  exact ⟨2,u,1,v,1,w,5,by simpa only [one_pow,mul_one] using h⟩

end
section
namespace FiveAdicLegendre
open Matrix
namespace ThreeSquares
private def IsSum3Sq (n:ℤ):Prop:=∃ x y z:ℤ,x^2+y^2+z^2=n
theorem IsSum3Sq.mul_sq {n:ℤ} (k:ℤ) (h:IsSum3Sq n) :
    IsSum3Sq (k^2*n):=by
  obtain ⟨x,y,z,hxyz⟩:=h
  exact ⟨k*x,k*y,k*z,by linear_combination (k^2)*hxyz⟩
lemma odd_sq_mod8 {k:ℕ} (hk:¬ 2∣k):k^2 % 8=1:=by
  obtain ⟨j,hj⟩:∃ j,k=2*j+1:=⟨k/2,by omega⟩
  obtain ⟨t,ht⟩:∃ t,j*(j+1)=2*t:=(Nat.even_mul_succ_self j).exists_two_nsmul _
  have:k^2=8*t+1:=by grind
  omega
theorem isSum3Sq_of_core
    (core:∀ m:ℕ,Squarefree m →
      (m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) →
      IsSum3Sq (m:ℤ)) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      IsSum3Sq (n:ℤ):=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4:4∣n
    · obtain ⟨m,rfl⟩:=h4
      have hm:IsSum3Sq (m:ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a+1) b (by rw [hab]; ring))
      obtain ⟨x,y,z,hxyz⟩:=hm
      exact ⟨2*x,2*y,2*z,by push_cast; linear_combination (4:ℤ)*hxyz⟩
    · by_cases h8:n % 8=7
      · exact absurd (by omega:n=4^0*(8*(n/8)+7))
          (hform 0 (n/8))
      ·
        obtain ⟨m,k,hmk,hsf⟩:=Nat.sq_mul_squarefree n
        have hk2:¬ 2∣k:=by
          intro ⟨j,hj⟩
          exact h4 ⟨j^2*m,by subst hj; rw [← hmk]; ring⟩
        have hkodd:k^2 % 8=1:=odd_sq_mod8 hk2
        have hmmod:m % 8=n % 8:=by
          have h1:n % 8=k^2 % 8*(m % 8) % 8:=by
            rw [← Nat.mul_mod,hmk]
          grind
        have hcore:IsSum3Sq (m:ℤ):=by grind
        have:=hcore.mul_sq (k:ℤ)
        rwa [show ((k:ℤ))^2*(m:ℤ)=((n:ℕ):ℤ) by
          rw [← hmk]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet
open Finset Function
end Dirichlet
namespace Ankeny
private def formR (m c b t x y z:ℤ):ℤ:=t*(c*x+b*y)+m*z
private def formPsi (c b h' x y:ℤ):ℤ:=c*x^2+2*b*x*y+h'*y^2
private def formQ (m c b h' t x y z:ℤ):ℤ :=
  formR m c b t x y z^2+formPsi c b h' x y
theorem c_mul_formPsi {m c b h':ℤ} (hch:c*h'=b^2+m) (x y:ℤ) :
    c*formPsi c b h' x y=(c*x+b*y)^2+m*y^2:=by
  unfold formPsi
  linear_combination y^2*hch
theorem formPsi_nonneg {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) (x y:ℤ):0 ≤ formPsi c b h' x y:=by
  have h:=c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c*x+b*y),sq_nonneg y]
theorem formPsi_pos {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) {x y:ℤ} (hxy:x ≠ 0∨y ≠ 0) :
    0 < formPsi c b h' x y:=by
  have h:=c_mul_formPsi hch x y
  by_cases hy:y=0
  · subst hy
    have hx:x ≠ 0:=by omega
    have h2:0 < (c*x)^2:=by positivity
    nlinarith [h]
  · have hy2:0 < y^2:=by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h,sq_nonneg (c*x+b*y),mul_pos hm hy2]
theorem formQ_pos {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) {x y z:ℤ}
    (hxyz:¬(x=0∧y=0∧z=0)) :
    0 < formQ m c b h' t x y z:=by
  by_cases hxy:x=0∧y=0
  · obtain ⟨rfl,rfl⟩:=hxy
    have hz:z ≠ 0:=fun hz => hxyz ⟨rfl,rfl,hz⟩
    have hQ:formQ m c b h' t 0 0 z=(m*z)^2:=by simp [formQ,formR,formPsi]
    rw [hQ]
    have hmz:m*z ≠ 0:=mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy':x ≠ 0∨y ≠ 0:=by tauto
    have h1:=formPsi_pos hc hm hch hxy'
    have h2:=sq_nonneg (formR m c b t x y z)
    unfold formQ
    linarith
theorem m_dvd_formQ {m c b h' t:ℤ} (hch:c*h'=b^2+m)
    (hmt:m∣c*t^2+1) (hcm:IsCoprime c m) (x y z:ℤ) :
    m∣formQ m c b h' t x y z:=by
  obtain ⟨k,hk⟩:=hmt
  have hdvd:m∣c*formQ m c b h' t x y z:=by
    refine ⟨k*(c*x+b*y)^2+2*c*t*(c*x+b*y)*z
      + c*m*z^2+y^2,?_⟩
    unfold formQ formR formPsi
    grind
  exact hcm.symm.dvd_of_dvd_mul_left hdvd
theorem eq_of_dvd_of_lt_two_mul {m v:ℤ} (hm:0 < m) (hv:m∣v)
    (h0:0 < v) (h2:v < 2*m):v=m:=by
  obtain ⟨k,rfl⟩:=hv
  have h1:1 ≤ k:=by nlinarith
  have hk2:k < 2:=by nlinarith
  have hk:k=1:=by omega
  rw [hk,mul_one]
theorem formQ_eq_m {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (hch:c*h'=b^2+m) (hmt:m∣c*t^2+1) (hcm:IsCoprime c m)
    {x y z:ℤ} (hne:¬(x=0∧y=0∧z=0))
    (hlt:formQ m c b h' t x y z < 2*m) :
    formQ m c b h' t x y z=m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt
theorem even_padicValNat_of_not_isSquare {p m:ℕ} [hp:Fact p.Prime]
    (hns:¬ IsSquare (-(m:ZMod p))) :
    ∀ N a b:ℕ,N=a^2+m*b^2 → N ≠ 0 → Even (padicValNat p N):=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN:p∣N
    · have hpb:p∣b:=by
        by_contra hpb
        apply hns
        have hb0:(b:ZMod p) ≠ 0:=fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero:((a:ZMod p))^2+(m:ZMod p)*((b:ZMod p))^2=0:=by
          have h1:((N:ℕ):ZMod p)=0:=(CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          grind
        refine ⟨(a:ZMod p)*((b:ZMod p))⁻¹,?_⟩
        field_simp
        linear_combination -hzero
      have hpa:p∣a:=by
        have hmb:p∣m*b^2:=Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2:p∣a^2:=by
          have hsub:=Nat.dvd_sub hpN hmb
          have heq:N-m*b^2=a^2:=by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a',rfl⟩:=hpa
      obtain ⟨b',rfl⟩:=hpb
      have hNfac:N=p^2*(a'^2+m*b'^2):=by rw [hN]; ring
      have hN'0:a'^2+m*b'^2 ≠ 0:=by
        intro h0
        rw [h0,mul_zero] at hNfac
        exact hN0 hNfac
      have hplt:2 ≤ p:=hp.out.two_le
      have hlt:a'^2+m*b'^2 < N:=by
        have h1:0 < a'^2+m*b'^2:=Nat.pos_of_ne_zero hN'0
        have hp4:4 ≤ p^2:=by nlinarith
        nlinarith [hNfac,h1,hp4]
      have hp2:p^2 ≠ 0:=pow_ne_zero 2 hp.out.pos.ne'
      have hval:padicValNat p N
          = 2+padicValNat p (a'^2+m*b'^2):=by
        rw [hNfac,padicValNat.mul hp2 hN'0,padicValNat.prime_pow]
      rw [hval]
      exact Even.add ⟨1,rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]
      exact Even.zero
theorem core_of_minkowski_point
    {m:ℕ} (hm:0 < m) (hsf:Squarefree m)
    {q:ℕ} (hq:q.Prime) (hq4:q % 4=1)
    {δ c b h' t:ℤ} (hδ:δ=1∨δ=2) (hcδ:c=δ*q)
    (hch:c*h'=b^2+(m:ℤ))
    (hmt:(m:ℤ)∣c*t^2+1)
    (hcm:IsCoprime c (m:ℤ))
    (hC1:∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p))
    {x y z:ℤ} (hne:¬(x=0∧y=0∧z=0))
    (hlt:formQ (m:ℤ) c b h' t x y z < 2*m) :
    ThreeSquares.IsSum3Sq (m:ℤ):=by
  have hc:0 < c:=by grind
  have hmZ:(0:ℤ) < (m:ℤ):=by exact_mod_cast hm
  have hQm:=formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi:=c_mul_formPsi hch x y
  have hv0:0 ≤ formPsi c b h' x y:=formPsi_nonneg hc hmZ hch x y
  set v:ℤ:=formPsi c b h' x y with hvd
  set R₁:ℤ:=formR (m:ℤ) c b t x y z with hRd
  have hv:R₁^2+v=(m:ℤ):=by tauto
  have hVv:((v.toNat:ℕ):ℤ)=v:=Int.toNat_of_nonneg hv0
  have h2sq:∃ X Y:ℕ,v.toNat=X^2+Y^2:=by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp:p.Prime:=Nat.prime_of_mem_primeFactors hpmem
    haveI:Fact p.Prime:=⟨hpp⟩
    have hpV:p∣v.toNat:=Nat.dvd_of_mem_primeFactors hpmem
    have hV0:v.toNat ≠ 0:=(Nat.mem_primeFactors.mp hpmem).2.2
    have hp2:p ≠ 2:=by omega
    have hpq:p ≠ q:=by omega
    have hppZ:Prime ((p:ℕ):ℤ):=Nat.prime_iff_prime_int.mp hpp
    have hpvZ:((p:ℕ):ℤ)∣v:=by
      have h:=Int.natCast_dvd_natCast.mpr hpV
      grind
    have hpc:¬ ((p:ℕ):ℤ)∣c:=by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_unit (isUnit_of_dvd_one hdδ)
        · have h2':p∣2:=by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq':p∣q:=by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ:((c:ℤ):ZMod p) ≠ 0:=by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm:p∣m
    ·
      exfalso
      have hpmZ:((p:ℕ):ℤ)∣(m:ℤ):=Int.natCast_dvd_natCast.mpr hpm
      have hpR:((p:ℕ):ℤ)∣R₁:=by
        refine hppZ.dvd_of_dvd_pow (n:=2) ?_
        have hRe:R₁^2=(m:ℤ)-v:=by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA:((p:ℕ):ℤ)∣(c*x+b*y):=by
        refine hppZ.dvd_of_dvd_pow (n:=2) ?_
        have hAe:(c*x+b*y)^2=c*v-(m:ℤ)*y^2:=by omega
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y^2))
      obtain ⟨m₁,hm₁⟩:=hpm
      have hpm₁:¬ p∣m₁:=by
        rintro ⟨k,hk⟩
        have hu:=Nat.isUnit_iff.mp (hsf p ⟨k,by rw [hm₁,hk]; ring⟩)
        omega
      obtain ⟨R',hR'⟩:=hpR
      obtain ⟨A',hA'⟩:=hpA
      have hmZcast:(m:ℤ)=((p:ℕ):ℤ)*((m₁:ℕ):ℤ):=by omega
      have hpne:((p:ℕ):ℤ) ≠ 0:=by omega
      have hcancel:(c-y^2)*((m₁:ℕ):ℤ)
          = ((p:ℕ):ℤ)*(c*R'^2+A'^2):=by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c)*hv+hcpsi+(c*(R₁+((p:ℕ):ℤ)*R'))*hR'
          + ((c*x+b*y)+((p:ℕ):ℤ)*A')*hA'
          + (-(c-y^2))*hmZcast
      have hdvd2:((p:ℕ):ℤ)∣(c-y^2):=by
        rcases hppZ.dvd_mul.mp ⟨c*R'^2+A'^2,hcancel⟩ with h | h
        · exact h
        · omega
      have hsqc:IsSquare ((c:ℤ):ZMod p):=by
        have h0:((c-y^2:ℤ):ZMod p)=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y:ℤ):ZMod p),by linear_combination h0⟩
      have hsqnc:IsSquare ((-c:ℤ):ZMod p):=hC1 p hpp ⟨m₁,hm₁⟩ hp2
      have hsqneg:IsSquare (-1:ZMod p):=by
        have hmul:=hsqnc.mul hsqc.inv
        grind
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    ·
      have hmp0:((m:ℕ):ZMod p) ≠ 0:=by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm:¬ IsSquare (-((m:ℕ)):ZMod p):=by
        intro hsq
        have hsqm:IsSquare ((m:ℕ):ZMod p):=by
          have hveq:((v:ℤ):ZMod p)=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast:=congrArg (fun w:ℤ => (w:ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast
          exact ⟨((R₁:ℤ):ZMod p),by linear_combination -hcast⟩
        have hone:IsSquare (-1:ZMod p):=by
          have hmul:=hsq.mul hsqm.inv
          grind
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        omega
      have hEqN:c.natAbs*v.toNat
          = (c*x+b*y).natAbs^2+m*y.natAbs^2:=by
        have hcast:((c.natAbs*v.toNat:ℕ):ℤ)
            = (((c*x+b*y).natAbs^2+m*y.natAbs^2:ℕ):ℤ):=by
          push_cast
          rw [abs_of_nonneg hc.le,sq_abs,sq_abs,hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0:c.natAbs ≠ 0:=by omega
      have hprod0:c.natAbs*v.toNat ≠ 0:=Nat.mul_ne_zero hcabs0 hV0
      have heven:=even_padicValNat_of_not_isSquare hnsm
        (c.natAbs*v.toNat) (c*x+b*y).natAbs y.natAbs hEqN hprod0
      have hpcabs:¬ p∣c.natAbs:=by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs,zero_add] at heven
      exact heven
  obtain ⟨X,Y,hXY⟩:=h2sq
  refine ⟨R₁,X,Y,?_⟩
  have hvXY:v=(X:ℤ)^2+(Y:ℤ)^2:=by linarith
  linarith [hv,hvXY]
theorem exists_prime_delta (m₀:ℕ) (hm₀:0 < m₀) (hodd:¬ 2∣m₀)
    (δ:ℕ) (hδ:δ=1∨δ=2) (r:ℕ) (hr:r=1∨r=5) (N₀:ℕ) :
    ∃ q:ℕ,q.Prime∧N₀ < q∧q % 8=r∧(m₀:ℤ)∣(δ:ℤ)*q+1:=by
  haveI:NeZero m₀:=⟨hm₀.ne'⟩
  haveI:NeZero (8*m₀):=⟨by positivity⟩
  have h8m:Nat.Coprime 8 m₀:=by
    have h2:Nat.Coprime 2 m₀:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8:=h2.pow_left 3
    omega
  have hδu:IsUnit ((δ:ℕ):ZMod m₀):=by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru:IsUnit ((r:ℕ):ZMod 8):=by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · decide
  set w:ZMod m₀:=-(((δ:ℕ):ZMod m₀))⁻¹ with hw
  have hwu:IsUnit w:=by
    rw [hw]
    have hmul:(-((((δ:ℕ):ZMod m₀)))⁻¹)*(-(((δ:ℕ):ZMod m₀)))=1:=by grind [neg_mul_neg,mul_comm,ZMod.mul_inv_of_unit]
    exact ⟨⟨_,_,hmul,by rwa [mul_comm] at hmul⟩,rfl⟩
  set e2:=ZMod.chineseRemainder h8m with he2
  set α:ZMod (8*m₀):=e2.symm (((r:ℕ):ZMod 8),w) with hα
  have hunitα:IsUnit α:=by grind [Prod.isUnit_iff,IsUnit.map]
  obtain ⟨q,hqgt,hqp,hqeq⟩:=Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit:((q:ZMod 8),(q:ZMod m₀))=(((r:ℕ):ZMod 8),w):=by
    have h1:e2 ((q:ℕ):ZMod (8*m₀))=(((r:ℕ):ZMod 8),w):=by aesop
    rw [map_natCast] at h1
    omega
  have hq8:q % 8=r:=by
    have h1:(q:ZMod 8)=((r:ℕ):ZMod 8):=(Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2:q % 8=r % 8:=(ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    omega
  have hqm₀:(m₀:ℤ)∣(δ:ℤ)*q+1:=by
    have h1:(q:ZMod m₀)=w:=(Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2:(((δ:ℤ)*q+1:ℤ):ZMod m₀)=0:=by
      push_cast
      rw [h1,hw]
      have:=ZMod.mul_inv_of_unit _ hδu
      grind
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q,hqp,hqgt,hq8,hqm₀⟩
open scoped NumberTheorySymbols in
theorem jacobi_chain_odd {m:ℕ} (hm2:m % 2=1)
    {δ q:ℕ} (hq4:q % 4=1) (hqodd:q % 2=1)
    (hδcase:(δ=1∧m % 4=1)∨(δ=2∧m % 8=3))
    (hres:(m:ℤ)∣(δ:ℤ)*q+1) :
    J((-(m:ℤ)) | q)=1:=by
  have hoddm:Odd m:=Nat.odd_iff.mpr hm2
  have hoddq:Odd q:=Nat.odd_iff.mpr hqodd
  have h1:J((-(m:ℤ)) | q)=J((-1:ℤ) | q)*J(((m:ℕ):ℤ) | q):=by grind [jacobiSym.mul_left]
  have h2:J((-1:ℤ) | q)=1:=by
    rw [jacobiSym.at_neg_one hoddq,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm:Int.gcd ((δ:ℕ):ℤ) m=1:=by aesop
  have h4:J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)=J((-1:ℤ) | m):=by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq:(((δ:ℕ):ℤ)*((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ:ℕ):ℤ)*((q:ℕ):ℤ))-(-1)=(δ:ℤ)*q+1 by ring]
        exact hres))
    exact hmodeq
  have hsq:=jacobiSym.sq_one hδm
  have h5 : J(((q:ℕ):ℤ) | m)
      = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by
    calc J(((q:ℕ):ℤ) | m)
        = J(((δ:ℕ):ℤ) | m)^2*J(((q:ℕ):ℤ) | m):=by rw [hsq,one_mul]
      _ = J(((δ:ℕ):ℤ) | m)
          * (J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)):=by ring
      _ = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by rw [h4]
  rcases hδcase with ⟨h6,hm4⟩ | ⟨h6,hm8⟩ <;> subst h6
  · have e1:J(((1:ℕ):ℤ) | m)=1:=by
      norm_num [jacobiSym.one_left]
    have e2:J((-1:ℤ) | m)=1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2,hm4]
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
  · have hm4:m % 4=3:=by omega
    have e1:J(((2:ℕ):ℤ) | m) = -1:=by
      rw [show ((2:ℕ):ℤ)=(2:ℤ) by norm_num,
        jacobiSym.at_two hoddm,ZMod.χ₈_nat_eq_if_mod_eight]
      omega
    have e2:J((-1:ℤ) | m) = -1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      omega
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
open scoped NumberTheorySymbols in
theorem jacobi_chain_even {m₀:ℕ} (hm₀2:m₀ % 2=1)
    {q:ℕ} (hqodd:q % 2=1) (hq4:q % 4=1)
    (hcase:(m₀ % 4=1∧q % 8=1)∨(m₀ % 4=3∧q % 8=5))
    (hres:(m₀:ℤ)∣(q:ℤ)+1) :
    J((-((2*m₀:ℕ):ℤ)) | q)=1:=by
  have hoddm:Odd m₀:=Nat.odd_iff.mpr hm₀2
  have hoddq:Odd q:=Nat.odd_iff.mpr hqodd
  have h1:J((-((2*m₀:ℕ):ℤ)) | q)
      = J((-1:ℤ) | q)*(J((2:ℤ) | q)*J(((m₀:ℕ):ℤ) | q)):=by
    rw [← jacobiSym.mul_left,← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2:J((-1:ℤ) | q)=1:=by
    rw [jacobiSym.at_neg_one hoddq,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m₀:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4:J(((q:ℕ):ℤ) | m₀)=J((-1:ℤ) | m₀):=by
    refine jacobiSym.mod_left' ?_
    have hmodeq:(((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m₀:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q:ℕ):ℤ))-(-1)=(q:ℤ)+1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4,hq8⟩ | ⟨hm4,hq8⟩
  · have e1:J((2:ℤ) | q)=1:=by
      rw [jacobiSym.at_two hoddq,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd,hq8]
    have e2:J((-1:ℤ) | m₀)=1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2,hm4]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
  · have e1:J((2:ℤ) | q) = -1:=by
      rw [jacobiSym.at_two hoddq,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd,hq8]
    have e2:J((-1:ℤ) | m₀) = -1:=by
      rw [jacobiSym.at_neg_one hoddm,ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2,hm4]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
theorem exists_b_h' {m q:ℕ} [Fact q.Prime] (hqodd:q % 2=1)
    {δ:ℕ} (hδ:δ=1∨δ=2) (hmδ:δ=2 → m % 2=1)
    (hsq:IsSquare (-((m:ℕ):ZMod q))) :
    ∃ b h':ℤ,((δ:ℤ)*q)*h'=b^2+(m:ℤ):=by
  obtain ⟨r,hr⟩:=hsq
  have hb₀:(q:ℤ)∣((r.val:ℤ))^2+m:=by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    grind
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h',hh'⟩:=hb₀
    refine ⟨(r.val:ℤ),h',?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b:ℤ:=if 2∣(r.val:ℤ) then (r.val:ℤ)+q else (r.val:ℤ) with hb
    have hqb:(q:ℤ)∣b^2+m:=by
      rw [hb]
      split_ifs with h
      · have hexp:((r.val:ℤ)+q)^2+m
            = ((r.val:ℤ)^2+m)+(q:ℤ)*(2*r.val+q):=by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have h2b:(2:ℤ)∣b^2+m:=by
      obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨(b-1)/2,by omega⟩
      obtain ⟨j,hj⟩:∃ j,(m:ℤ)=2*j+1:=⟨((m:ℤ)-1)/2,by omega⟩
      exact ⟨2*k^2+2*k+j+1,by rw [hk,hj]; ring⟩
    have hcop:IsCoprime (2:ℤ) (q:ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc:Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h',hh'⟩:=hcop.mul_dvd h2b hqb
    refine ⟨b,h',?_⟩
    push_cast
    linarith [hh']
theorem exists_ankeny_data {m:ℕ} (hm:0 < m)
    (hmod:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) :
    ∃ (q:ℕ) (δ c b h' t:ℤ),
      q.Prime∧q % 4=1∧(δ=1∨δ=2)∧c=δ*q ∧
      c*h'=b^2+(m:ℤ)∧((m:ℤ)∣c*t^2+1) ∧
      IsCoprime c (m:ℤ) ∧
      (∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p)):=by
  by_cases hpar:m % 2=1
  ·
    set δN:ℕ:=if m % 8=3 then 2 else 1 with hδN
    have hδN12:δN=1∨δN=2:=by grind
    obtain ⟨q,hqp,hqgt,hq8,hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI:Fact q.Prime:=⟨hqp⟩
    have hq4:q % 4=1:=by omega
    have hqodd:q % 2=1:=by omega
    have hδcase:(δN=1∧m % 4=1)∨(δN=2∧m % 8=3):=by grind
    have hJ:=jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      omega
    obtain ⟨b,h',hch⟩:=exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm:Nat.Coprime q m:=by
      have hd1:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3:(Nat.gcd q m:ℤ)∣1:=by
        have hsub:=dvd_sub hd1 hd2
        grind
      have hd4:(Nat.gcd q m:ℤ)=1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      omega
    have hδm:Nat.Coprime δN m:=by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm:IsCoprime ((δN:ℤ)*q) ((m:ℕ):ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast:((δN:ℤ)*q)=(((δN*q:ℕ)):ℤ):=by push_cast; ring
      rw [hcast,Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q,(δN:ℤ),(δN:ℤ)*q,b,h',1,hqp,hq4,?_,rfl,hch,?_,hcm,?_⟩
    · omega
    · grind
    · intro p hpp hpm hp2
      have hpd:((p:ℕ):ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0:(((δN:ℤ)*q+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  ·
    have hm₀odd:(m/2) % 2=1:=by omega
    have hm₀pos:0 < m/2:=by omega
    have hm2:m=2*(m/2):=by omega
    set r:ℕ:=if m % 8=2 then 1 else 5 with hrdef
    have hr15:r=1∨r=5:=by grind
    obtain ⟨q,hqp,hqgt,hq8,hres⟩ :=
      exists_prime_delta (m/2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    haveI:Fact q.Prime:=⟨hqp⟩
    have hq4:q % 4=1:=by omega
    have hqodd:q % 2=1:=by omega
    have hres':((m/2:ℕ):ℤ)∣(q:ℤ)+1:=by grind
    have hcase:((m/2) % 4=1∧q % 8=1)∨((m/2) % 4=3∧q % 8=5):=by grind
    have hJ:=jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm:jacobiSym (-(m:ℤ)) q=1:=by grind
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      omega
    obtain ⟨b,h',hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd:(m:ℤ)∣(q:ℤ)+1:=by
      have h2d:(2:ℤ)∣(q:ℤ)+1:=by omega
      have hcop2:IsCoprime (2:ℤ) ((m/2:ℕ):ℤ):=by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2:ℤ)=((2:ℕ):ℤ) by norm_num,Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul:=hcop2.mul_dvd h2d hres'
      grind
    have hqm:Nat.Coprime q m:=by
      have hd1:(Nat.gcd q m:ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2:(Nat.gcd q m:ℤ)∣(q:ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3:(Nat.gcd q m:ℤ)∣1:=by
        have hsub:=dvd_sub hd1 hd2
        grind
      have hd4:(Nat.gcd q m:ℤ)=1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      omega
    have hcm:IsCoprime ((1:ℤ)*q) ((m:ℕ):ℤ):=by grind [Int.isCoprime_iff_gcd_eq_one,one_mul,Int.gcd_natCast_natCast]
    refine ⟨q,1,(1:ℤ)*q,b,h',1,hqp,hq4,Or.inl rfl,rfl,?_,?_,hcm,?_⟩
    · omega
    · grind
    · intro p hpp hpm hp2
      have hpm₀:p∣m/2:=by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd:((p:ℕ):ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0:(((q:ℤ)+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
private def MinkowskiPoint:Prop :=
  ∀ m c b h' t:ℤ,0 < m → 0 < c → c*h'=b^2+m →
    ∃ x y z:ℤ,¬(x=0∧y=0∧z=0)∧formQ m c b h' t x y z < 2*m
theorem isSum3Sq_of_minkowskiPoint (W3:MinkowskiPoint) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      ThreeSquares.IsSum3Sq (n:ℤ):=by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm:0 < m:=Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q,δ,c,b,h',t,hqp,hq4,hδ,hcδ,hch,hmt,hcm,hC1⟩ :=
    exists_ankeny_data hm hmod
  have hc:0 < c:=by grind
  obtain ⟨x,y,z,hne,hlt⟩ :=
    W3 ((m:ℕ):ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt
end Ankeny
open Matrix
namespace Ankeny
lemma gamma_five_half:Real.Gamma ((3:ℝ)/2+1)=3/4*Real.sqrt Real.pi:=by
  rw [Real.Gamma_add_one (by norm_num),show ((3:ℝ)/2)=1/2+1 by norm_num,
    Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  ring
lemma sqrt_pi_pos:0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos
lemma volume_const_gt {m:ℝ} (hm:0 < m) :
    8 * (m*Real.sqrt m)
      < Real.sqrt (2*m)^3
        * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1)):=by
  have hsm:0 < Real.sqrt m:=Real.sqrt_pos.mpr hm
  have hs2:0 < Real.sqrt 2:=Real.sqrt_pos.mpr (by norm_num)
  have hsπ:=sqrt_pi_pos
  have h2m:Real.sqrt (2*m)=Real.sqrt 2*Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm:Real.sqrt m*Real.sqrt m=m:=Real.mul_self_sqrt hm.le
  have h22:Real.sqrt 2*Real.sqrt 2=2:=Real.mul_self_sqrt (by norm_num)
  have hππ:Real.sqrt Real.pi*Real.sqrt Real.pi=Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3:(3:ℝ) < Real.pi:=Real.pi_gt_three
  have hs21:(1:ℝ) < Real.sqrt 2:=by nlinarith
  have hgam:Real.sqrt Real.pi^3/(3/4*Real.sqrt Real.pi)
      = 4/3*Real.pi:=by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi*hππ
  have hcube:(Real.sqrt 2*Real.sqrt m)^3
      = 2*Real.sqrt 2*(m*Real.sqrt m):=by
    linear_combination (Real.sqrt 2*Real.sqrt m^3)*h22
      + (2*Real.sqrt 2*Real.sqrt m)*hmm
  rw [gamma_five_half,h2m,hgam,hcube,
    show 2*Real.sqrt 2*(m*Real.sqrt m)*(4/3*Real.pi)
      = 2*Real.sqrt 2*(4/3*Real.pi)*(m*Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3,hs21,hs2]
private noncomputable def matM (m c b t:ℝ):Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c,t*b,m;
     Real.sqrt c,b/Real.sqrt c,0;
     0,Real.sqrt (m/c),0]
lemma matM_entries (m c b t:ℝ) (w:Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0=t*c*w 0+t*b*w 1+m*w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c*w 0+b/Real.sqrt c*w 1
    ∧ (matM m c b t).mulVec w 2=Real.sqrt (m/c)*w 1:=by
  refine ⟨?_,?_,?_⟩ <;>
    simp [matM,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
lemma matM_det {m c b t:ℝ} (hc:0 < c) :
    (matM m c b t).det=m*Real.sqrt m:=by
  have h1:Real.sqrt c*Real.sqrt (m/c)=Real.sqrt m:=by
    rw [← Real.sqrt_mul hc.le,mul_div_cancel₀ _ hc.ne']
  rw [matM,Matrix.det_fin_three]
  simp only [Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_fin_const,
    Matrix.cons_val_fin_one,Matrix.of_apply]
  linear_combination m*h1
lemma matM_normsq {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (hch:c*h'=b^2+m) (w:Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0)^2+((matM m c b t).mulVec w 1)^2
      + ((matM m c b t).mulVec w 2)^2
      = (t*(c*w 0+b*w 1)+m*w 2)^2
        + (c*w 0^2+2*b*w 0*w 1+h'*w 1^2):=by
  obtain ⟨e0,e1,e2⟩:=matM_entries m c b t w
  rw [e0,e1,e2]
  set sc:ℝ:=Real.sqrt c with hscdef
  set u:ℝ:=Real.sqrt (m/c) with hudef
  have hsc:sc*sc=c:=Real.mul_self_sqrt hc.le
  have hu:u*u*c=m:=by
    rw [hudef,Real.mul_self_sqrt (by positivity)]
    grind
  have hbs:b/sc=b*sc/c:=by grind
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1^2*c)*hu+((c*w 0+b*w 1)^2)*hsc
    + (-(c*w 1^2))*hch
open MeasureTheory in
theorem exists_int_point {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (hch:c*h'=b^2+m) :
    ∃ n : Fin 3 → ℤ,¬(n 0=0∧n 1=0∧n 2=0) ∧
      (t * (c * (n 0:ℝ)+b*(n 1:ℝ))+m*(n 2:ℝ))^2
        + (c * (n 0:ℝ)^2+2*b*(n 0:ℝ)*(n 1:ℝ)
            + h'*(n 1:ℝ)^2) < 2*m:=by
  classical
  have hsqm:0 < Real.sqrt m:=Real.sqrt_pos.mpr hm
  have h2m:(0:ℝ) < 2*m:=by linarith
  have hrpos:(0:ℝ) < Real.sqrt (2*m):=Real.sqrt_pos.mpr h2m
  have hdet:LinearMap.det (Matrix.toLin' (matM m c b t))=m*Real.sqrt m:=by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos:(0:ℝ) < m*Real.sqrt m:=mul_pos hm hsqm
  have hdetne:LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0:=by grind
  have hs₀ball:{v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = (WithLp.toLp 2:(Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2*m)):=by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Metric.mem_ball,dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords:∀ i:Fin 3,
        ‖(WithLp.toLp 2 v:EuclideanSpace ℝ (Fin 3)) i‖ = |v i|:=fun i => rfl
    simp only [hcoords,Fin.sum_univ_three,sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol:volume {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv:Convex ℝ {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}:=by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f:=(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S:Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m} with hSdef
  have hSconv:Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (matM m c b t))
  have hSsymm:∀ x∈S,-x∈S:=by simp_all [map_neg]
  have hSvol:volume S
      = ENNReal.ofReal ((m*Real.sqrt m)⁻¹)
        * volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [hSdef,Measure.addHaar_preimage_linearMap volume hdetne,hdet,
      hs₀vol,abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund:=ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.volume_fundamentalDomain]
    have hone:(Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1:Matrix (Fin 3) (Fin 3) ℝ):=by
      ext i j
      simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
    rw [hone,Matrix.det_one]
    simp
  have hballvol:volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2*m)))
      = ENNReal.ofReal (Real.sqrt (2*m)^3
          * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1))):=by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le,← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2^Module.finrank ℝ (Fin 3 → ℝ) < volume S:=by
    rw [hvolF,one_mul,hSvol,hballvol,← ENNReal.ofReal_mul (by positivity)]
    have hrank:Module.finrank ℝ (Fin 3 → ℝ)=3:=by
      simp
    rw [hrank,show ((2:ENNReal)^3)=ENNReal.ofReal 8 by
      rw [show (8:ℝ)=2^3 by norm_num,ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey:=volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  haveI:Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x,hx0,hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem:(x:Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))):=by
    have:=x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n,hn⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun:∀ j,(x:Fin 3 → ℝ) j=(n j:ℝ):=by
    intro j
    rw [← hn]
    simp [Pi.single_apply]
  refine ⟨n,?_,?_⟩
  · rintro ⟨h0,h1,h2⟩
    apply hx0
    have hcoe:(x:Fin 3 → ℝ)=0:=by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0,h1,h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS':=hxS
    rw [hSdef,Set.mem_preimage,Matrix.toLin'_apply,Set.mem_setOf_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0,hxfun 1,hxfun 2] at hxS'
    exact hxS'
theorem minkowskiPoint_holds:MinkowskiPoint:=by
  intro m c b h' t hm hc hch
  have hmR:(0:ℝ) < (m:ℝ):=by exact_mod_cast hm
  have hcR:(0:ℝ) < (c:ℝ):=by exact_mod_cast hc
  have hchR:(c:ℝ)*(h':ℝ)=(b:ℝ)^2+(m:ℝ):=by exact_mod_cast hch
  obtain ⟨n,hn0,hnlt⟩:=exists_int_point (t:=(t:ℝ)) hmR hcR hchR
  refine ⟨n 0,n 1,n 2,hn0,?_⟩
  have hcast:((formQ m c b h' t (n 0) (n 1) (n 2):ℤ):ℝ)
      < (((2:ℤ)*m:ℤ):ℝ):=by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast
theorem sum_three_squares (n:ℕ) (hn:0 < n)
    (hform:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℤ,x^2+y^2+z^2=(n:ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform
end Ankeny
theorem natural940 (n:ℕ) (h:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℕ,n=x^2+y^2+z^2:=by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0,0,0,by decide⟩
  obtain ⟨x,y,z,he⟩:=Ankeny.sum_three_squares n hn h
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  zify [Int.natCast_natAbs,sq_abs]
  exact he.symm
end FiveAdicLegendre
section LowerBlock
section ModQuaternionLift
open Finset BigOperators
namespace E940.QuaternionLift
structure HQ where
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
  par:(a-b) % 2=0∧(a-c) % 2=0∧(a-d) % 2=0
namespace HQ
lemma ext {p q:HQ} (ha:p.a=q.a) (hb:p.b=q.b) (hc:p.c=q.c) (hd:p.d=q.d) :
    p=q:=by
  cases p; cases q; dsimp at ha hb hc hd; subst ha hb hc hd; rfl
instance:DecidableEq HQ:=fun p q =>
  if h:p.a=q.a∧p.b=q.b∧p.c=q.c∧p.d=q.d then
    isTrue (HQ.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse fun heq => h ⟨congrArg HQ.a heq,congrArg HQ.b heq,congrArg HQ.c heq,congrArg HQ.d heq⟩
lemma mul_par_aux (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂:ℤ)
    (h₁:(a₁-b₁) % 2=0∧(a₁-c₁) % 2=0∧(a₁-d₁) % 2=0)
    (h₂:(a₂-b₂) % 2=0∧(a₂-c₂) % 2=0∧(a₂-d₂) % 2=0) :
    let x:=(a₁*a₂-b₁*b₂-c₁*c₂-d₁*d₂)/2
    let y:=(a₁*b₂+b₁*a₂+c₁*d₂-d₁*c₂)/2
    let z:=(a₁*c₂-b₁*d₂+c₁*a₂+d₁*b₂)/2
    let w:=(a₁*d₂+b₁*c₂-c₁*b₂+d₁*a₂)/2
    2*x=a₁*a₂-b₁*b₂-c₁*c₂-d₁*d₂ ∧
    2*y=a₁*b₂+b₁*a₂+c₁*d₂-d₁*c₂ ∧
    2*z=a₁*c₂-b₁*d₂+c₁*a₂+d₁*b₂ ∧
    2*w=a₁*d₂+b₁*c₂-c₁*b₂+d₁*a₂ ∧
    (x-y) % 2=0∧(x-z) % 2=0∧(x-w) % 2=0:=by
  set r₁:=(b₁-a₁)/2
  set r₂:=(c₁-a₁)/2
  set r₃:=(d₁-a₁)/2
  set s₁:=(b₂-a₂)/2
  set s₂:=(c₂-a₂)/2
  set s₃:=(d₂-a₂)/2
  have hb₁:b₁=a₁+2*r₁:=by omega
  have hc₁:c₁=a₁+2*r₂:=by omega
  have hd₁:d₁=a₁+2*r₃:=by omega
  have hb₂:b₂=a₂+2*s₁:=by omega
  have hc₂:c₂=a₂+2*s₂:=by omega
  have hd₂:d₂=a₂+2*s₃:=by omega
  have e1:a₁*a₂-b₁*b₂-c₁*c₂-d₁*d₂ =
      2*(-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃)):=by
    rw [hb₁,hc₁,hd₁,hb₂,hc₂,hd₂]; ring
  have e2:a₁*b₂+b₁*a₂+c₁*d₂-d₁*c₂ =
      2*(a₁*a₂+a₁*(s₁+s₃-s₂)+a₂*(r₁+r₂-r₃)+2*(r₂*s₃-r₃*s₂)):=by
    rw [hb₁,hc₁,hd₁,hb₂,hc₂,hd₂]; ring
  have e3:a₁*c₂-b₁*d₂+c₁*a₂+d₁*b₂ =
      2*(a₁*a₂+a₁*(s₂+s₁-s₃)+a₂*(r₂+r₃-r₁)+2*(r₃*s₁-r₁*s₃)):=by
    rw [hb₁,hc₁,hd₁,hb₂,hc₂,hd₂]; ring
  have e4:a₁*d₂+b₁*c₂-c₁*b₂+d₁*a₂ =
      2*(a₁*a₂+a₁*(s₃+s₂-s₁)+a₂*(r₃+r₁-r₂)+2*(r₁*s₂-r₂*s₁)):=by
    rw [hb₁,hc₁,hd₁,hb₂,hc₂,hd₂]; ring
  dsimp only
  rw [e1,e2,e3,e4]
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [Int.mul_ediv_cancel_left _ (by decide),Int.mul_ediv_cancel_left _ (by decide)]
    have hsub:-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃) -
        (a₁*a₂+a₁*(s₁+s₃-s₂)+a₂*(r₁+r₂-r₃)+2*(r₂*s₃-r₃*s₂)) =
        2*(-(a₁*a₂)-a₁*(s₁+s₃)-a₂*(r₁+r₂)-(r₁*s₁+r₂*s₂+r₃*s₃+r₂*s₃-r₃*s₂)):=by ring
    rw [hsub]; omega
  · rw [Int.mul_ediv_cancel_left _ (by decide),Int.mul_ediv_cancel_left _ (by decide)]
    have hsub:-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃) -
        (a₁*a₂+a₁*(s₂+s₁-s₃)+a₂*(r₂+r₃-r₁)+2*(r₃*s₁-r₁*s₃)) =
        2*(-(a₁*a₂)-a₁*(s₁+s₂)-a₂*(r₂+r₃)-(r₁*s₁+r₂*s₂+r₃*s₃+r₃*s₁-r₁*s₃)):=by ring
    rw [hsub]; omega
  · rw [Int.mul_ediv_cancel_left _ (by decide),Int.mul_ediv_cancel_left _ (by decide)]
    have hsub:-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃) -
        (a₁*a₂+a₁*(s₃+s₂-s₁)+a₂*(r₃+r₁-r₂)+2*(r₁*s₂-r₂*s₁)) =
        2*(-(a₁*a₂)-a₁*(s₂+s₃)-a₂*(r₁+r₃)-(r₁*s₁+r₂*s₂+r₃*s₃+r₁*s₂-r₂*s₁)):=by ring
    rw [hsub]; omega
def zero:HQ:=⟨0,0,0,0,by omega⟩
def one:HQ:=⟨2,0,0,0,by omega⟩
def neg (q:HQ):HQ:=⟨-q.a,-q.b,-q.c,-q.d,by have:=q.par; omega⟩
def add (p q:HQ):HQ:=⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,by have:=p.par; have:=q.par; omega⟩
def sub (p q:HQ):HQ:=⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d,by have:=p.par; have:=q.par; omega⟩
def mul (p q:HQ):HQ :=
  ⟨(p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d)/2,
   (p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c)/2,
   (p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b)/2,
   (p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a)/2,
   let h:=mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par
   ⟨h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩
def conj (q:HQ):HQ:=⟨q.a,-q.b,-q.c,-q.d,by have:=q.par; omega⟩
def ofInt (n:ℤ):HQ:=⟨2*n,0,0,0,by omega⟩
def ofVec (x y z:ℤ):HQ:=⟨0,2*x,2*y,2*z,by omega⟩
instance:Zero HQ:=⟨zero⟩
instance:One HQ:=⟨one⟩
instance:Neg HQ:=⟨neg⟩
instance:Add HQ:=⟨add⟩
instance:Sub HQ:=⟨sub⟩
instance:Mul HQ:=⟨mul⟩
@[simp] lemma zero_a:(0:HQ).a=0:=rfl
@[simp] lemma zero_b:(0:HQ).b=0:=rfl
@[simp] lemma zero_c:(0:HQ).c=0:=rfl
@[simp] lemma zero_d:(0:HQ).d=0:=rfl
@[simp] lemma one_a:(1:HQ).a=2:=rfl
@[simp] lemma one_b:(1:HQ).b=0:=rfl
@[simp] lemma one_c:(1:HQ).c=0:=rfl
@[simp] lemma one_d:(1:HQ).d=0:=rfl
@[simp] lemma add_a (p q:HQ):(p+q).a=p.a+q.a:=rfl
@[simp] lemma add_b (p q:HQ):(p+q).b=p.b+q.b:=rfl
@[simp] lemma add_c (p q:HQ):(p+q).c=p.c+q.c:=rfl
@[simp] lemma add_d (p q:HQ):(p+q).d=p.d+q.d:=rfl
@[simp] lemma sub_a (p q:HQ):(p-q).a=p.a-q.a:=rfl
@[simp] lemma sub_b (p q:HQ):(p-q).b=p.b-q.b:=rfl
@[simp] lemma sub_c (p q:HQ):(p-q).c=p.c-q.c:=rfl
@[simp] lemma sub_d (p q:HQ):(p-q).d=p.d-q.d:=rfl
@[simp] lemma neg_a (q:HQ):(-q).a = -q.a:=rfl
@[simp] lemma neg_b (q:HQ):(-q).b = -q.b:=rfl
@[simp] lemma neg_c (q:HQ):(-q).c = -q.c:=rfl
@[simp] lemma neg_d (q:HQ):(-q).d = -q.d:=rfl
@[simp] lemma conj_a (q:HQ):(conj q).a=q.a:=rfl
@[simp] lemma conj_b (q:HQ):(conj q).b = -q.b:=rfl
@[simp] lemma conj_c (q:HQ):(conj q).c = -q.c:=rfl
@[simp] lemma conj_d (q:HQ):(conj q).d = -q.d:=rfl
@[simp] lemma ofInt_a (n:ℤ):(ofInt n).a=2*n:=rfl
@[simp] lemma ofInt_b (n:ℤ):(ofInt n).b=0:=rfl
@[simp] lemma ofInt_c (n:ℤ):(ofInt n).c=0:=rfl
@[simp] lemma ofInt_d (n:ℤ):(ofInt n).d=0:=rfl
lemma two_mul_a (p q:HQ):2*(p*q).a=p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).1
lemma two_mul_b (p q:HQ):2*(p*q).b=p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.1
lemma two_mul_c (p q:HQ):2*(p*q).c=p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.2.1
lemma two_mul_d (p q:HQ):2*(p*q).d=p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.2.2.1
lemma mul_assoc' (p q r:HQ):(p*q)*r=p*(q*r):=by
  apply HQ.ext
  · linarith [show 4*((p*q)*r).a=4*(p*(q*r)).a by
      linear_combination 2*(two_mul_a (p*q) r)-2*(two_mul_a p (q*r))
        + r.a*two_mul_a p q-r.b*two_mul_b p q-r.c*two_mul_c p q-r.d*two_mul_d p q
        - p.a*two_mul_a q r+p.b*two_mul_b q r+p.c*two_mul_c q r+p.d*two_mul_d q r]
  · linarith [show 4*((p*q)*r).b=4*(p*(q*r)).b by
      linear_combination 2*(two_mul_b (p*q) r)-2*(two_mul_b p (q*r))
        + r.b*two_mul_a p q+r.a*two_mul_b p q+r.d*two_mul_c p q-r.c*two_mul_d p q
        - p.a*two_mul_b q r-p.b*two_mul_a q r-p.c*two_mul_d q r+p.d*two_mul_c q r]
  · linarith [show 4*((p*q)*r).c=4*(p*(q*r)).c by
      linear_combination 2*(two_mul_c (p*q) r)-2*(two_mul_c p (q*r))
        + r.c*two_mul_a p q-r.d*two_mul_b p q+r.a*two_mul_c p q+r.b*two_mul_d p q
        - p.a*two_mul_c q r+p.b*two_mul_d q r-p.c*two_mul_a q r-p.d*two_mul_b q r]
  · linarith [show 4*((p*q)*r).d=4*(p*(q*r)).d by
      linear_combination 2*(two_mul_d (p*q) r)-2*(two_mul_d p (q*r))
        + r.d*two_mul_a p q+r.c*two_mul_b p q-r.b*two_mul_c p q+r.a*two_mul_d p q
        - p.a*two_mul_d q r-p.b*two_mul_c q r+p.c*two_mul_b q r-p.d*two_mul_a q r]
instance:Ring HQ where
  add_assoc p q r:=by apply HQ.ext <;> simp [add_assoc]
  zero_add q:=by apply HQ.ext <;> simp
  add_zero q:=by apply HQ.ext <;> simp
  nsmul:=nsmulRec
  add_comm p q:=by apply HQ.ext <;> simp [add_comm]
  zsmul:=zsmulRec
  neg_add_cancel q:=by apply HQ.ext <;> simp
  sub_eq_add_neg p q:=by apply HQ.ext <;> simp [sub_eq_add_neg]
  mul_assoc:=mul_assoc'
  one_mul q:=by
    apply HQ.ext
    · have h:=two_mul_a 1 q; simp at h; linarith
    · have h:=two_mul_b 1 q; simp at h; linarith
    · have h:=two_mul_c 1 q; simp at h; linarith
    · have h:=two_mul_d 1 q; simp at h; linarith
  mul_one q:=by
    apply HQ.ext
    · have h:=two_mul_a q 1; simp at h; linarith
    · have h:=two_mul_b q 1; simp at h; linarith
    · have h:=two_mul_c q 1; simp at h; linarith
    · have h:=two_mul_d q 1; simp at h; linarith
  left_distrib p q r:=by
    apply HQ.ext
    · have h1:=two_mul_a p (q+r); have h2:=two_mul_a p q; have h3:=two_mul_a p r; simp at h1 ⊢; linarith
    · have h1:=two_mul_b p (q+r); have h2:=two_mul_b p q; have h3:=two_mul_b p r; simp at h1 ⊢; linarith
    · have h1:=two_mul_c p (q+r); have h2:=two_mul_c p q; have h3:=two_mul_c p r; simp at h1 ⊢; linarith
    · have h1:=two_mul_d p (q+r); have h2:=two_mul_d p q; have h3:=two_mul_d p r; simp at h1 ⊢; linarith
  right_distrib p q r:=by
    apply HQ.ext
    · have h1:=two_mul_a (p+q) r; have h2:=two_mul_a p r; have h3:=two_mul_a q r; simp at h1 ⊢; linarith
    · have h1:=two_mul_b (p+q) r; have h2:=two_mul_b p r; have h3:=two_mul_b q r; simp at h1 ⊢; linarith
    · have h1:=two_mul_c (p+q) r; have h2:=two_mul_c p r; have h3:=two_mul_c q r; simp at h1 ⊢; linarith
    · have h1:=two_mul_d (p+q) r; have h2:=two_mul_d p r; have h3:=two_mul_d q r; simp at h1 ⊢; linarith
  zero_mul q:=by
    apply HQ.ext
    · have h:=two_mul_a 0 q; simp at h ⊢; linarith
    · have h:=two_mul_b 0 q; simp at h ⊢; linarith
    · have h:=two_mul_c 0 q; simp at h ⊢; linarith
    · have h:=two_mul_d 0 q; simp at h ⊢; linarith
  mul_zero q:=by
    apply HQ.ext
    · have h:=two_mul_a q 0; simp at h ⊢; linarith
    · have h:=two_mul_b q 0; simp at h ⊢; linarith
    · have h:=two_mul_c q 0; simp at h ⊢; linarith
    · have h:=two_mul_d q 0; simp at h ⊢; linarith
def normZ (q:HQ):ℤ:=(q.a^2+q.b^2+q.c^2+q.d^2)/4
def norm (q:HQ):ℕ:=(normZ q).toNat
lemma four_mul_normZ (q:HQ):4*normZ q=q.a^2+q.b^2+q.c^2+q.d^2:=by
  have h:=q.par
  dsimp only [normZ]
  have hdiv:(4:ℤ)∣q.a^2+q.b^2+q.c^2+q.d^2:=by
    refine ⟨q.a^2+q.a*((q.b-q.a)/2+(q.c-q.a)/2+(q.d-q.a)/2) +
      ((q.b-q.a)/2)^2+((q.c-q.a)/2)^2+((q.d-q.a)/2)^2,?_⟩
    have hb:q.b=q.a+2*((q.b-q.a)/2):=by omega
    have hc:q.c=q.a+2*((q.c-q.a)/2):=by omega
    have hd:q.d=q.a+2*((q.d-q.a)/2):=by omega
    conv_lhs => rw [hb,hc,hd]
    ring
  exact Int.mul_ediv_cancel' hdiv
lemma normZ_nonneg (q:HQ):0 ≤ normZ q:=by
  have h:=four_mul_normZ q
  nlinarith [sq_nonneg q.a,sq_nonneg q.b,sq_nonneg q.c,sq_nonneg q.d]
lemma norm_coe (q:HQ):(norm q:ℤ)=normZ q :=
  Int.toNat_of_nonneg (normZ_nonneg q)
lemma four_mul_norm (q:HQ):4*(norm q:ℤ)=q.a^2+q.b^2+q.c^2+q.d^2:=by
  rw [norm_coe,four_mul_normZ]
lemma norm_eq_zero_iff (q:HQ):norm q=0↔q=0:=by
  constructor
  · intro h
    have h4:=four_mul_norm q
    rw [h] at h4
    simp only [Nat.cast_zero,mul_zero] at h4
    apply HQ.ext <;> simp <;> nlinarith [sq_nonneg q.a,sq_nonneg q.b,sq_nonneg q.c,sq_nonneg q.d]
  · rintro rfl; simp [norm,normZ]
lemma norm_mul (p q:HQ):norm (p*q)=norm p*norm q:=by
  suffices h:16*(norm (p*q):ℤ)=16*((norm p*norm q:ℕ):ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide:(16:ℤ) ≠ 0) h)
  push_cast
  have h1:=four_mul_norm (p*q)
  have h2:=four_mul_norm p
  have h3:=four_mul_norm q
  have ha:=two_mul_a p q
  have hb:=two_mul_b p q
  have hc:=two_mul_c p q
  have hd:=two_mul_d p q
  linear_combination 4*h1-4*(norm q:ℤ)*h2-(p.a^2+p.b^2+p.c^2+p.d^2)*h3
    + (2*(p*q).a+(p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d))*ha
    + (2*(p*q).b+(p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c))*hb
    + (2*(p*q).c+(p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b))*hc
    + (2*(p*q).d+(p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a))*hd
lemma conj_conj (q:HQ):conj (conj q)=q:=by apply HQ.ext <;> simp
lemma conj_mul (p q:HQ):conj (p*q)=conj q*conj p:=by
  apply HQ.ext
  · have h1:=two_mul_a p q; have h2:=two_mul_a (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1:=two_mul_b p q; have h2:=two_mul_b (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1:=two_mul_c p q; have h2:=two_mul_c (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1:=two_mul_d p q; have h2:=two_mul_d (conj q) (conj p); simp at h2 ⊢; linarith
lemma conj_add (p q:HQ):conj (p+q)=conj p+conj q:=by apply HQ.ext <;> simp [add_comm]
lemma norm_conj (q:HQ):norm (conj q)=norm q:=by
  suffices h:4*(norm (conj q):ℤ)=4*(norm q:ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide:(4:ℤ) ≠ 0) h)
  rw [four_mul_norm,four_mul_norm]; simp
lemma ofInt_mul (n:ℤ) (q:HQ):ofInt n*q = ⟨n*q.a,n*q.b,n*q.c,n*q.d,by
    have:=q.par
    have h1:n*q.a-n*q.b=n*(q.a-q.b):=by ring
    have h2:n*q.a-n*q.c=n*(q.a-q.c):=by ring
    have h3:n*q.a-n*q.d=n*(q.a-q.d):=by ring
    rw [h1,h2,h3]; simp [Int.mul_emod,this]⟩:=by
  apply HQ.ext
  · have h:=two_mul_a (ofInt n) q; simp at h ⊢; linarith
  · have h:=two_mul_b (ofInt n) q; simp at h ⊢; linarith
  · have h:=two_mul_c (ofInt n) q; simp at h ⊢; linarith
  · have h:=two_mul_d (ofInt n) q; simp at h ⊢; linarith
lemma mul_ofInt (q:HQ) (n:ℤ):q*ofInt n=ofInt n*q:=by
  apply HQ.ext
  · have h1:=two_mul_a q (ofInt n); have h2:=two_mul_a (ofInt n) q; simp at h1 h2; linarith
  · have h1:=two_mul_b q (ofInt n); have h2:=two_mul_b (ofInt n) q; simp at h1 h2; linarith
  · have h1:=two_mul_c q (ofInt n); have h2:=two_mul_c (ofInt n) q; simp at h1 h2; linarith
  · have h1:=two_mul_d q (ofInt n); have h2:=two_mul_d (ofInt n) q; simp at h1 h2; linarith
lemma conj_mul_self (q:HQ):conj q*q=ofInt (norm q:ℤ):=by
  apply HQ.ext
  · have h1:=two_mul_a (conj q) q; have h2:=four_mul_norm q; simp at h1 ⊢; linarith
  · have h1:=two_mul_b (conj q) q; simp at h1 ⊢; linarith
  · have h1:=two_mul_c (conj q) q; simp at h1 ⊢; linarith
  · have h1:=two_mul_d (conj q) q; simp at h1 ⊢; linarith
lemma mul_conj_self (q:HQ):q*conj q=ofInt (norm q:ℤ):=by
  have:=conj_mul_self (conj q)
  rw [conj_conj,norm_conj] at this
  exact this
lemma norm_ofInt (n:ℕ):norm (ofInt (n:ℤ))=n^2:=by
  suffices h:4*(norm (ofInt (n:ℤ)):ℤ)=4*((n^2:ℕ):ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide:(4:ℤ) ≠ 0) h)
  rw [four_mul_norm]; simp; ring
lemma norm_ofVec (x y z:ℤ):(norm (ofVec x y z):ℤ)=x^2+y^2+z^2:=by
  have h:=four_mul_norm (ofVec x y z)
  have ha:(ofVec x y z).a=0:=rfl
  have hb:(ofVec x y z).b=2*x:=rfl
  have hc:(ofVec x y z).c=2*y:=rfl
  have hd:(ofVec x y z).d=2*z:=rfl
  rw [ha,hb,hc,hd] at h
  linarith
lemma ofInt_one:ofInt 1=1:=by apply HQ.ext <;> simp
lemma norm_one:norm (1:HQ)=1:=by
  rw [← ofInt_one]
  simpa using norm_ofInt 1
lemma conj_ofInt (n:ℤ):conj (ofInt n)=ofInt n:=by apply HQ.ext <;> simp
lemma conj_zero:conj 0=0:=by apply HQ.ext <;> simp
lemma ofInt_mul_ofInt (m n:ℤ):ofInt m*ofInt n=ofInt (m*n):=by
  rw [ofInt_mul]; apply HQ.ext <;> simp; ring
lemma mul_left_cancel_of_ne_zero {a b c:HQ} (ha:a ≠ 0) (h:a*b=a*c):b=c:=by
  have h1:conj a*(a*b)=conj a*(a*c):=congrArg (conj a * ·) h
  rw [← mul_assoc,← mul_assoc,conj_mul_self,ofInt_mul,ofInt_mul] at h1
  have hna:(norm a:ℤ) ≠ 0:=by
    intro hz
    exact ha ((norm_eq_zero_iff a).mp (by exact_mod_cast hz))
  apply HQ.ext
  · exact mul_left_cancel₀ hna (congrArg HQ.a h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.b h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.c h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.d h1)
lemma mul_right_cancel_of_ne_zero {a b c:HQ} (ha:a ≠ 0) (h:b*a=c*a):b=c:=by
  have h1:(b*a)*conj a=(c*a)*conj a:=congrArg (· * conj a) h
  rw [mul_assoc,mul_assoc,mul_conj_self,mul_ofInt,mul_ofInt,ofInt_mul,ofInt_mul] at h1
  have hna:(norm a:ℤ) ≠ 0:=by
    intro hz
    exact ha ((norm_eq_zero_iff a).mp (by exact_mod_cast hz))
  apply HQ.ext
  · exact mul_left_cancel₀ hna (congrArg HQ.a h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.b h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.c h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.d h1)
private lemma nearest_two_mul (u m:ℤ) (hm:0 < m) :
    ∃ k:ℤ,-m ≤ u-2*m*k∧u-2*m*k ≤ m:=by
  set k:=(u+m)/(2*m)
  have h1:(2*m)*k+(u+m) % (2*m)=u+m:=Int.mul_ediv_add_emod (u+m) (2*m)
  have h2:(u+m) % (2*m) < 2*m:=Int.emod_lt_of_pos _ (by omega)
  have h3:0 ≤ (u+m) % (2*m):=Int.emod_nonneg _ (by omega)
  exact ⟨k,by nlinarith,by nlinarith⟩
theorem right_euclid (x y:HQ) (hy:y ≠ 0) :
    ∃ q r:HQ,x=y*q+r∧norm r < norm y:=by
  set m:ℤ:=(norm y:ℤ)
  have hm:0 < m:=by
    have h0:norm y ≠ 0:=fun h => hy ((norm_eq_zero_iff y).mp h)
    dsimp only [m]; exact_mod_cast Nat.pos_of_ne_zero h0
  set u:=conj y*x
  obtain ⟨k₀,hk₀l,hk₀u⟩:=nearest_two_mul u.a m hm
  obtain ⟨k₁,hk₁l,hk₁u⟩:=nearest_two_mul u.b m hm
  obtain ⟨k₂,hk₂l,hk₂u⟩:=nearest_two_mul u.c m hm
  obtain ⟨k₃,hk₃l,hk₃u⟩:=nearest_two_mul u.d m hm
  by_cases hall:(u.a-2*m*k₀)^2+(u.b-2*m*k₁)^2 +
      (u.c-2*m*k₂)^2+(u.d-2*m*k₃)^2 < 4*m^2
  · let q:HQ:=⟨2*k₀,2*k₁,2*k₂,2*k₃,by omega⟩
    refine ⟨q,x-y*q,by abel,?_⟩
    have hmul:conj y*(x-y*q)=u-ofInt m*q:=by
      rw [mul_sub,← mul_assoc,conj_mul_self]
    have hnm:(norm (conj y*(x-y*q)):ℤ)=m*(norm (x-y*q):ℤ):=by
      rw [norm_mul,norm_conj]; push_cast; rfl
    have hlt:4*(m*(norm (x-y*q):ℤ)) < 4*m^2:=by
      rw [← hnm,hmul,four_mul_norm,ofInt_mul]
      simp only [sub_a,sub_b,sub_c,sub_d,q]
      linarith
    have hlt':(norm (x-y*q):ℤ) < m:=by nlinarith
    dsimp only [m] at hlt'
    exact_mod_cast hlt'
  · have hs0:(u.a-2*m*k₀)^2 ≤ m^2:=by nlinarith
    have hs1:(u.b-2*m*k₁)^2 ≤ m^2:=by nlinarith
    have hs2:(u.c-2*m*k₂)^2 ≤ m^2:=by nlinarith
    have hs3:(u.d-2*m*k₃)^2 ≤ m^2:=by nlinarith
    have he0:(u.a-2*m*k₀)^2=m^2:=by linarith
    have he1:(u.b-2*m*k₁)^2=m^2:=by linarith
    have he2:(u.c-2*m*k₂)^2=m^2:=by linarith
    have he3:(u.d-2*m*k₃)^2=m^2:=by linarith
    have hd:∀ (t k:ℤ),(t-2*m*k)^2=m^2 → ∃ s:ℤ,s % 2=1∧t=m*s:=by
      intro t k ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
      · exact ⟨2*k+1,by omega,by linarith⟩
      · exact ⟨2*k-1,by omega,by linarith⟩
    obtain ⟨s₀,hs₀,hu₀⟩:=hd u.a k₀ he0
    obtain ⟨s₁,hs₁,hu₁⟩:=hd u.b k₁ he1
    obtain ⟨s₂,hs₂,hu₂⟩:=hd u.c k₂ he2
    obtain ⟨s₃,hs₃,hu₃⟩:=hd u.d k₃ he3
    let q:HQ:=⟨s₀,s₁,s₂,s₃,by omega⟩
    have huq:u=ofInt m*q:=by
      rw [ofInt_mul]; apply HQ.ext <;> simp [q,hu₀,hu₁,hu₂,hu₃]
    have hxy:x=y*q:=by
      apply mul_left_cancel_of_ne_zero (a:=conj y)
      · intro h; exact hy (by have:=congrArg conj h; simpa [conj_conj,conj_zero] using this)
      · rw [← mul_assoc,conj_mul_self,← huq]
    refine ⟨q,0,by simp [hxy],?_⟩
    rw [show norm 0=0 from (norm_eq_zero_iff 0).mpr rfl]
    dsimp only [m] at hm
    exact_mod_cast hm
def leftDvd (q w:HQ):Prop:=∃ a:HQ,w=q*a
lemma right_ideal_gcd (q₁ q₂:HQ) (h:q₁ ≠ 0∨q₂ ≠ 0) :
    ∃ g x y:HQ,g=q₁*x+q₂*y∧leftDvd g q₁∧leftDvd g q₂:=by
  classical
  let S:Set ℕ:={k:ℕ | 0 < k ∧ ∃ x y:HQ,norm (q₁*x+q₂*y)=k}
  have hSne:S.Nonempty:=by
    rcases h with h₁ | h₂
    · refine ⟨norm q₁,Nat.pos_of_ne_zero (fun hz => h₁ ((norm_eq_zero_iff _).mp hz)),1,0,by simp⟩
    · refine ⟨norm q₂,Nat.pos_of_ne_zero (fun hz => h₂ ((norm_eq_zero_iff _).mp hz)),0,1,by simp⟩
  set k:=Nat.find hSne
  obtain ⟨hkpos,x,y,hxy⟩:=Nat.find_spec hSne
  set g:=q₁*x+q₂*y
  have hgne:g ≠ 0:=fun hz => by rw [hz,(norm_eq_zero_iff 0).mpr rfl] at hxy; omega
  have hdiv:∀ z:HQ,(∃ u v:HQ,z=q₁*u+q₂*v) → leftDvd g z:=by
    rintro z ⟨u,v,rfl⟩
    obtain ⟨t,r,htr,hrlt⟩:=right_euclid (q₁*u+q₂*v) g hgne
    have hr0:r=0:=by
      by_contra hrne
      have hrpos:0 < norm r:=Nat.pos_of_ne_zero (fun hz => hrne ((norm_eq_zero_iff _).mp hz))
      have hrmem:norm r∈S:=by
        refine ⟨hrpos,u-x*t,v-y*t,?_⟩
        have hreq:r=q₁*(u-x*t)+q₂*(v-y*t):=by
          have:r=(q₁*u+q₂*v)-g*t:=eq_sub_of_add_eq' htr.symm
          rw [this]; dsimp only [g]; noncomm_ring
        rw [← hreq]
      exact absurd (Nat.find_min' hSne hrmem) (by omega)
    rw [hr0,add_zero] at htr
    exact ⟨t,htr⟩
  exact ⟨g,x,y,rfl,hdiv q₁ ⟨1,0,by simp⟩,hdiv q₂ ⟨0,1,by simp⟩⟩
noncomputable def rep3Z (m:ℕ):Finset (ℤ × ℤ × ℤ) :=
  let box:=Finset.Icc (-(m:ℤ)) (m:ℤ)
  (box ×ˢ (box ×ˢ box)).filter fun v => v.1^2+v.2.1^2+v.2.2^2=(m:ℤ)
lemma mem_rep3Z_iff (m:ℕ) (v:ℤ × ℤ × ℤ) :
    v∈rep3Z m↔v.1^2+v.2.1^2+v.2.2^2=(m:ℤ):=by
  simp only [rep3Z,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,and_iff_right_iff_imp]
  intro h
  have h1:-(m:ℤ) ≤ v.1∧v.1 ≤ (m:ℤ):=by
    have hsq:v.1^2 ≤ (m:ℤ):=by nlinarith [sq_nonneg v.2.1,sq_nonneg v.2.2]
    exact ⟨by nlinarith [sq_nonneg (v.1+1)],by nlinarith [sq_nonneg (v.1-1)]⟩
  have h2:-(m:ℤ) ≤ v.2.1∧v.2.1 ≤ (m:ℤ):=by
    have hsq:v.2.1^2 ≤ (m:ℤ):=by nlinarith [sq_nonneg v.1,sq_nonneg v.2.2]
    exact ⟨by nlinarith [sq_nonneg (v.2.1+1)],by nlinarith [sq_nonneg (v.2.1-1)]⟩
  have h3:-(m:ℤ) ≤ v.2.2∧v.2.2 ≤ (m:ℤ):=by
    have hsq:v.2.2^2 ≤ (m:ℤ):=by nlinarith [sq_nonneg v.1,sq_nonneg v.2.1]
    exact ⟨by nlinarith [sq_nonneg (v.2.2+1)],by nlinarith [sq_nonneg (v.2.2-1)]⟩
  exact ⟨h1,h2,h3⟩
end HQ
end E940.QuaternionLift
end ModQuaternionLift
section ModSiegel
open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder
namespace E940.Siegel
lemma norm_char_partialSum_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) (N:ℕ) :
    ‖∑ k∈Finset.Icc 1 N,χ k‖ ≤ (q:ℝ):=by
  have hqpos:0 < q:=NeZero.pos q
  have hzero:∑ j:ZMod q,χ j=0:=χ.sum_eq_zero_of_ne_one hχ
  have hblock:∀ m:ℕ,∑ k∈Finset.Ico (m*q+1) ((m+1)*q+1),χ k=0:=by
    intro m
    have hmq:(m+1)*q=m*q+q:=by ring
    have hbij:∑ k∈Finset.Ico (m*q+1) ((m+1)*q+1),χ k =
        ∑ r∈Finset.range q,χ ((m*q+1+r:ℕ):ZMod q):=by
      refine Finset.sum_bij (fun k _ => k-(m*q+1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m*q+1+r,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 1; congr 1; omega
    rw [hbij]
    have hshift:∑ r∈Finset.range q,χ ((m*q+1+r:ℕ):ZMod q) =
        ∑ j:ZMod q,χ j:=by
      have heq:(fun r:ℕ => χ ((m*q+1+r:ℕ):ZMod q)) =
          (fun r:ℕ => χ ((r+1:ℕ):ZMod q)):=by
        ext r; congr 1; push_cast; simp [add_comm]
      rw [heq,← Finset.sum_coe_sort (Finset.range q)]
      refine Fintype.sum_equiv
        (Equiv.ofBijective (fun r:Finset.range q => ((r.1+1:ℕ):ZMod q)) ?_)
        _ _ (fun _ => rfl)
      constructor
      · intro a b hab
        have ha:=Finset.mem_range.mp a.2
        have hb:=Finset.mem_range.mp b.2
        have hmod:(a.1+1) % q=(b.1+1) % q :=
          (ZMod.natCast_eq_natCast_iff' (a.1+1) (b.1+1) q).mp hab
        apply Subtype.ext
        by_cases ha1:a.1+1=q
        · by_cases hb1:b.1+1=q
          · omega
          · rw [ha1,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hb1:b.1+1=q
          · rw [hb1,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro z
        by_cases hz:z.val=0
        · refine ⟨⟨q-1,Finset.mem_range.mpr (by omega)⟩,?_⟩
          dsimp only
          rw [show q-1+1=q by omega,ZMod.natCast_self]
          exact ((ZMod.val_eq_zero z).mp hz).symm
        · refine ⟨⟨z.val-1,Finset.mem_range.mpr (by have:=z.val_lt; omega)⟩,?_⟩
          dsimp only
          rw [show z.val-1+1=z.val by omega,ZMod.natCast_zmod_val]
    rw [hshift,hzero]
  have hfull:∀ M:ℕ,∑ k∈Finset.Ico 1 (M*q+1),χ k=0:=by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmq:(M+1)*q=M*q+q:=by ring
      have hsplit:Finset.Ico 1 ((M+1)*q+1) =
          Finset.Ico 1 (M*q+1) ∪ Finset.Ico (M*q+1) ((M+1)*q+1):=by
        ext x; simp only [Finset.mem_Ico,Finset.mem_union]; omega
      rw [hsplit,Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M*q+1) ((M+1)*q+1)),
        ih,hblock M,add_zero]
  set M:=N/q with hMdef
  have hdiv:N=M*q+N % q:=by
    rw [hMdef,mul_comm]
    exact (Nat.div_add_mod N q).symm
  have hmodlt:N % q < q:=Nat.mod_lt N hqpos
  have hIcc:Finset.Icc 1 N=Finset.Ico 1 (N+1):=rfl
  have hsplit:Finset.Ico 1 (N+1)=Finset.Ico 1 (M*q+1) ∪ Finset.Ico (M*q+1) (N+1):=by
    ext x; simp only [Finset.mem_Ico,Finset.mem_union]; omega
  rw [hIcc,hsplit,Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M*q+1) (N+1)),
    hfull M,zero_add]
  calc ‖∑ k∈Finset.Ico (M*q+1) (N+1),χ k‖
      ≤ ∑ k∈Finset.Ico (M*q+1) (N+1),‖χ k‖:=norm_sum_le _ _
    _ ≤ ∑ _k∈Finset.Ico (M*q+1) (N+1),(1:ℝ) :=
        Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = ((Finset.Ico (M*q+1) (N+1)).card:ℝ):=by simp
    _ ≤ (q:ℝ):=by
        rw [Nat.card_Ico]
        exact_mod_cast (show N+1-(M*q+1) ≤ q by omega)
lemma norm_cpow_neg_sub_le (n:ℕ) (s:ℂ) (hs:0 < s.re) :
    ‖((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)‖ ≤
      ‖s‖ * ((n+1:ℝ)^(-(s.re+1))):=by
  let f:ℝ → ℂ:=fun t => (t:ℂ)^(-s)
  have hsne:-s ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    simp at this
    linarith
  have hdiff:∀ t∈Set.Icc ((n+1:ℝ)) ((n+2:ℝ)),
      HasDerivAt f ((-s)*(t:ℂ)^(-s-1)) t:=by
    intro t ht
    have htpos:0 < t:=by linarith [ht.1,show (0:ℝ) < (n+1:ℝ) by positivity]
    have h1:=hasDerivAt_ofReal_cpow_const (x:=t) htpos.ne' (r:=-s) hsne
    simpa [f,mul_comm] using h1
  have hbound:∀ t∈Set.Icc ((n+1:ℝ)) ((n+2:ℝ)),
      ‖(-s)*(t:ℂ)^(-s-1)‖ ≤ ‖s‖ * ((n+1:ℝ)^(-(s.re+1))):=by
    intro t ht
    have htpos:0 < t:=by linarith [ht.1,show (0:ℝ) < (n+1:ℝ) by positivity]
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [sub_re,neg_re,one_re]
    have hexp:-s.re-1 = -(s.re+1):=by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
  have hmvt:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith:(n+1:ℝ) ≤ n+2))
    (Set.left_mem_Icc.mpr (by linarith:(n+1:ℝ) ≤ n+2))
  have h1:f (n+1:ℝ)=((n+1:ℕ):ℂ)^(-s):=by simp [f]
  have h2:f (n+2:ℝ)=((n+2:ℕ):ℂ)^(-s):=by simp [f]
  rw [h1,h2] at hmvt
  have hdist:‖(n+1:ℝ)-(n+2:ℝ)‖ = 1:=by
    rw [show (n+1:ℝ)-(n+2:ℝ) = -1 by ring,norm_neg,norm_one]
  rw [hdist,mul_one] at hmvt
  exact hmvt
lemma abel_partial_sum {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s:ℂ) (N:ℕ) :
    ∑ n ∈ Finset.range N,(∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)) =
      (∑ k∈Finset.Icc 1 N,χ k*((k:ℂ)^(-s))) -
        (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-s)):=by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    have hIcc:Finset.Icc 1 (N+1)=insert (N+1) (Finset.Icc 1 N):=by
      ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have hnotmem:N+1 ∉ Finset.Icc 1 N:=by simp
    rw [hIcc,Finset.sum_insert hnotmem,Finset.sum_insert hnotmem]
    ring
lemma summable_nat_add_one_rpow_neg {p:ℝ} (hp:1 < p) :
    Summable (fun n:ℕ => ((n+1:ℝ)^(-p))):=by
  have h1:Summable (fun n:ℕ => ((n:ℝ)^(-p))):=by
    rw [Real.summable_nat_rpow]; linarith
  have h2:=(summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add,Nat.cast_one] using h2
lemma hasSum_inv_sub_inv_shift (c:ℕ) :
    HasSum (fun n:ℕ => (((n+c+1:ℝ)⁻¹)-((n+c+2:ℝ)⁻¹))) (((c+1:ℝ)⁻¹)):=by
  have hnonneg:∀ n:ℕ,0 ≤ (((n+c+1:ℝ)⁻¹)-((n+c+2:ℝ)⁻¹)):=fun n =>
    sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart:∀ N:ℕ,∑ n∈Finset.range N,(((n+c+1:ℝ)⁻¹)-((n+c+2:ℝ)⁻¹)) =
      ((c+1:ℝ)⁻¹)-((N+c+1:ℝ)⁻¹):=by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      push_cast; ring
  simp_rw [hpart]
  have hlim:Tendsto (fun N:ℕ => ((N+c+1:ℝ)⁻¹)) atTop (𝓝 0):=by
    refine tendsto_inv_atTop_zero.comp ?_
    have h1:Tendsto (fun N:ℕ => (N:ℝ)+((c:ℝ)+1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert h1 using 1; ext N; ring
  simpa using tendsto_const_nhds.sub hlim
lemma LFunction_eq_abel_tsum {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1)
    {s:ℂ} (hs:0 < s.re) :
    DirichletCharacter.LFunction χ s =
      ∑' n:ℕ,(∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)):=by
  let S:ℕ → ℂ:=fun n => ∑ k∈Finset.Icc 1 (n+1),χ k
  let term:ℕ → ℂ → ℂ:=fun n z => S n*(((n+1:ℕ):ℂ)^(-z)-((n+2:ℕ):ℂ)^(-z))
  let g:ℂ → ℂ:=fun z => ∑' n:ℕ,term n z
  have hterm_bound:∀ (n:ℕ) (z:ℂ),0 < z.re →
      ‖term n z‖ ≤ (q:ℝ) * ‖z‖ * ((n+1:ℝ)^(-(z.re+1))):=by
    intro n z hz
    dsimp only [term,S]
    rw [norm_mul]
    have h1:=norm_char_partialSum_le χ hχ (n+1)
    have h2:=norm_cpow_neg_sub_le n z hz
    calc ‖∑ k∈Finset.Icc 1 (n+1),χ k‖ * ‖((n+1:ℕ):ℂ)^(-z)-((n+2:ℕ):ℂ)^(-z)‖
        ≤ (q:ℝ)*(‖z‖ * ((n+1:ℝ)^(-(z.re+1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (q:ℝ) * ‖z‖ * ((n+1:ℝ)^(-(z.re+1))):=by ring
  let U:Set ℂ:={z:ℂ | 0 < z.re}
  have hUopen:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hUnif:TendstoLocallyUniformlyOn (fun N z => ∑ n∈Finset.range N,term n z) g atTop U:=by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
    intro K hKU hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨z₀,hz₀K,hz₀min⟩:=hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨z₁,hz₁K,hz₁max⟩:=hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    set δ:=z₀.re
    have hδ:0 < δ:=hKU hz₀K
    set R:=‖z₁‖
    have hMsum:Summable (fun n:ℕ => (q:ℝ)*R*((n+1:ℝ)^(-(δ+1)))) :=
      (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
    refine tendstoUniformlyOn_tsum_nat hMsum fun n z hzK => ?_
    have hzδ:δ ≤ z.re:=hz₀min hzK
    have hzR:‖z‖ ≤ R:=hz₁max hzK
    calc ‖term n z‖ ≤ (q:ℝ) * ‖z‖ * ((n+1:ℝ)^(-(z.re+1))) :=
          hterm_bound n z (lt_of_lt_of_le hδ hzδ)
      _ ≤ (q:ℝ)*R*((n+1:ℝ)^(-(δ+1))):=by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hzR (by positivity))
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by linarith))
            (by positivity) (by positivity)
  have hdiffN:∀ N:ℕ,DifferentiableOn ℂ (fun z => ∑ n∈Finset.range N,term n z) U:=by
    intro N
    refine DifferentiableOn.fun_sum fun n _ => ?_
    refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
    · intro z _
      have h1:0 < (((n+1:ℕ):ℂ)).re:=by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).differentiableWithinAt
    · intro z _
      have h2:0 < (((n+2:ℕ):ℂ)).re:=by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2)).differentiableWithinAt
  have hdiffg:DifferentiableOn ℂ g U :=
    hUnif.differentiableOn (Eventually.of_forall hdiffN) hUopen
  have heq_gt:∀ z:ℂ,1 < z.re → DirichletCharacter.LFunction χ z=g z:=by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsumL:Summable (LSeries.term (fun n:ℕ => χ n) z) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have hlimL:Tendsto (fun N:ℕ => ∑ k∈Finset.range (N+1),LSeries.term (fun n:ℕ => χ n) z k)
        atTop (𝓝 (LSeries (fun n:ℕ => χ n) z)) :=
      (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsumG:Summable (fun n:ℕ => term n z) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith:1 < z.re+1)).mul_left ((q:ℝ) * ‖z‖))
        (fun n => hterm_bound n z (by linarith))
    have hrewrite:∀ N:ℕ,∑ n∈Finset.range N,term n z =
        (∑ k∈Finset.range (N+1),LSeries.term (fun n:ℕ => χ n) z k) -
          (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-z)):=by
      intro N
      rw [abel_partial_sum χ z N]
      congr 1
      have h0:Finset.range (N+1)=insert 0 (Finset.Icc 1 N):=by
        ext k; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]; omega
      rw [h0,Finset.sum_insert (by simp),LSeries.term_zero,zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0:k ≠ 0:=by rw [Finset.mem_Icc] at hk; omega
      rw [LSeries.term_of_ne_zero hk0,cpow_neg,div_eq_mul_inv]
    have hrem:Tendsto (fun N:ℕ => (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-z)))
        atTop (𝓝 0):=by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g:=fun N:ℕ => (q:ℝ)*(((N+1:ℕ):ℝ)^(-z.re)))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N),neg_re]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hpow:Tendsto (fun N:ℕ => ((N+1:ℕ):ℝ)^(-z.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith:0 < z.re)).comp
            ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hpow.const_mul (q:ℝ)
    have hlimG':Tendsto (fun N:ℕ => ∑ n∈Finset.range N,term n z)
        atTop (𝓝 (LSeries (fun n:ℕ => χ n) z-0)):=by
      simpa only [← hrewrite] using hlimL.sub hrem
    rw [sub_zero] at hlimG'
    exact tendsto_nhds_unique hlimG' hsumG.hasSum.tendsto_sum_nat
  have hUconn:IsPreconnected U:=Convex.isPreconnected fun x hx y hy a b ha hb hab => by
    simp only [U,Set.mem_ofPred_eq,add_re,real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hx hy ⊢
    rcases lt_or_eq_of_le ha with ha' | rfl <;> nlinarith
  have hAnL:AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUopen
  have hAng:AnalyticOnNhd ℂ g U:=hdiffg.analyticOnNhd hUopen
  have hEqOn:Set.EqOn (DirichletCharacter.LFunction χ) g U:=by
    refine hAnL.eqOn_of_preconnected_of_eventuallyEq hAng hUconn (show (2:ℂ)∈U by simp [U]) ?_
    have hmem:{z:ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    exact heq_gt z hz
  exact hEqOn hs
lemma tsum_rpow_neg_three_halves_le :
    ∑' n:ℕ,((n+1:ℝ)^(-(3/2:ℝ))) ≤ 3:=by
  have hsum:Summable (fun n:ℕ => ((n+1:ℝ)^(-(3/2:ℝ)))) :=
    summable_nat_add_one_rpow_neg (by norm_num)
  have hstep:∀ n:ℕ,((n+2:ℝ)^(-(3/2:ℝ))) ≤
      2*((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ))):=by
    intro n
    have ha:(0:ℝ) < n+1:=by positivity
    have hb:(0:ℝ) < n+2:=by positivity
    have hsq1:0 < Real.sqrt (n+1):=Real.sqrt_pos.mpr ha
    have hsq2:0 < Real.sqrt (n+2):=Real.sqrt_pos.mpr hb
    have hr1:(n+1:ℝ)^(-(1/2:ℝ))=(Real.sqrt (n+1))⁻¹:=by
      rw [Real.rpow_neg ha.le,Real.sqrt_eq_rpow]
    have hr2:(n+2:ℝ)^(-(1/2:ℝ))=(Real.sqrt (n+2))⁻¹:=by
      rw [Real.rpow_neg hb.le,Real.sqrt_eq_rpow]
    have hr3:(n+2:ℝ)^(-(3/2:ℝ))=((n+2)*Real.sqrt (n+2))⁻¹:=by
      rw [Real.rpow_neg hb.le,show (3/2:ℝ)=1+1/2 by norm_num,
        Real.rpow_add hb,Real.rpow_one,Real.sqrt_eq_rpow]
    rw [hr1,hr2,hr3]
    have hdiff:(Real.sqrt (n+1))⁻¹ - (Real.sqrt (n+2))⁻¹ =
        1/(Real.sqrt (n+1)*Real.sqrt (n+2)*(Real.sqrt (n+1)+Real.sqrt (n+2))):=by
      have hsqdiff:Real.sqrt (n+2)^2-Real.sqrt (n+1)^2=1:=by
        rw [Real.sq_sqrt hb.le,Real.sq_sqrt ha.le]; ring
      field_simp
      nlinarith [hsqdiff]
    rw [hdiff]
    have hle_sq:Real.sqrt (n+1) ≤ Real.sqrt (n+2):=Real.sqrt_le_sqrt (by linarith)
    have hden:Real.sqrt (n+1)*Real.sqrt (n+2)*(Real.sqrt (n+1)+Real.sqrt (n+2)) ≤
        2*((n+2)*Real.sqrt (n+2)):=by
      have hs2:Real.sqrt (n+2)*Real.sqrt (n+2)=n+2:=Real.mul_self_sqrt hb.le
      have hprod:Real.sqrt (n+1)*(Real.sqrt (n+1)+Real.sqrt (n+2)) ≤ 2*(n+2):=by
        have hs1:Real.sqrt (n+1)*Real.sqrt (n+1)=n+1:=Real.mul_self_sqrt ha.le
        nlinarith [hle_sq,hs1,hs2]
      calc Real.sqrt (n+1)*Real.sqrt (n+2)*(Real.sqrt (n+1)+Real.sqrt (n+2))
          = Real.sqrt (n+1)*(Real.sqrt (n+1)+Real.sqrt (n+2))*Real.sqrt (n+2):=by ring
        _ ≤ 2*(n+2)*Real.sqrt (n+2):=mul_le_mul_of_nonneg_right hprod hsq2.le
        _ = 2*((n+2)*Real.sqrt (n+2)):=by ring
    rw [inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpart:∀ N:ℕ,∑ n∈Finset.range (N+1),((n+1:ℝ)^(-(3/2:ℝ))) ≤ 3:=by
    intro N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_add,Real.one_rpow]
    have htele:∑ n∈Finset.range N,((n+2:ℝ)^(-(3/2:ℝ))) ≤
        2*(1-((N+1:ℝ)^(-(1/2:ℝ)))):=by
      calc ∑ n∈Finset.range N,((n+2:ℝ)^(-(3/2:ℝ)))
          ≤ ∑ n∈Finset.range N,2*((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ))) :=
            Finset.sum_le_sum fun n _ => hstep n
        _ = 2 * ∑ n∈Finset.range N,((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ))):=by
            rw [Finset.mul_sum]
        _ = 2*(1-((N+1:ℝ)^(-(1/2:ℝ)))):=by
            congr 1
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
    have hnonneg:(0:ℝ) ≤ (N+1:ℝ)^(-(1/2:ℝ)):=by positivity
    have hrew:∑ k∈Finset.range N,(((k+1:ℕ):ℝ)+1)^(-(3/2:ℝ)) =
        ∑ n∈Finset.range N,((n+2:ℝ)^(-(3/2:ℝ))):=by
      refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
    rw [hrew]; linarith
  exact le_of_tendsto ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)
lemma norm_LFunction_le_of_re_ge_half {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1)
    {s:ℂ} (hs:(1/2:ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3*(q:ℝ) * ‖s‖:=by
  rw [LFunction_eq_abel_tsum χ hχ (by linarith)]
  have hsum:Summable (fun n:ℕ => (q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ)))) :=
    (summable_nat_add_one_rpow_neg (by norm_num)).mul_left _
  have hbound:∀ n:ℕ,‖(∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖ ≤
      (q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ))):=by
    intro n
    rw [norm_mul]
    have h1:=norm_char_partialSum_le χ hχ (n+1)
    have h2:=norm_cpow_neg_sub_le n s (by linarith)
    have h3:((n+1:ℝ)^(-(s.re+1))) ≤ ((n+1:ℝ)^(-(3/2:ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by linarith)
    calc ‖∑ k∈Finset.Icc 1 (n+1),χ k‖ * ‖((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)‖
        ≤ (q:ℝ)*(‖s‖ * ((n+1:ℝ)^(-(s.re+1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (q:ℝ)*(‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ)))):=by gcongr
      _ = (q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ))):=by ring
  have hnorm_sum:Summable (fun n:ℕ => ‖(∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  calc ‖∑' n:ℕ,(∑ k∈Finset.Icc 1 (n+1),χ k) *
          (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖
      ≤ ∑' n:ℕ,‖(∑ k∈Finset.Icc 1 (n+1),χ k) *
          (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n:ℕ,(q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ))) :=
        hnorm_sum.tsum_le_tsum hbound hsum
    _ = (q:ℝ) * ‖s‖ * ∑' n:ℕ,((n+1:ℝ)^(-(3/2:ℝ))):=tsum_mul_left
    _ ≤ (q:ℝ) * ‖s‖ * 3:=mul_le_mul_of_nonneg_left tsum_rpow_neg_three_halves_le (by positivity)
    _ = 3*(q:ℝ) * ‖s‖:=by ring
lemma harmonic_le_one_add_log (N:ℕ) (hN:0 < N) :
    ∑ k∈Finset.Icc 1 N,((k:ℝ)⁻¹) ≤ 1+Real.log (N:ℝ):=by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm:0 < m+1:=Nat.succ_pos m
      have hIcc:Finset.Icc 1 (m+2)=insert (m+2) (Finset.Icc 1 (m+1)):=by
        ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
      rw [hIcc,Finset.sum_insert (by simp)]
      have h1:=ih hm
      have hlog:((m+2:ℝ)⁻¹) ≤ Real.log (m+2:ℝ)-Real.log (m+1:ℝ):=by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hsub:=Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity:(0:ℝ) < m+2) (by positivity:(0:ℝ) < m+1))
        have heq:1-((m+2:ℝ)/(m+1:ℝ))⁻¹ = (m+2:ℝ)⁻¹:=by field_simp; ring
        linarith
      have hcast:((m+1+1:ℕ):ℝ)=(m:ℝ)+2:=by push_cast; ring
      have hcast1:((m+1:ℕ):ℝ)=(m:ℝ)+1:=by push_cast; ring
      rw [hcast]
      rw [hcast1] at h1
      linarith
lemma norm_LFunction_one_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 3+Real.log (q:ℝ):=by
  have hqpos:0 < q:=NeZero.pos q
  rw [LFunction_eq_abel_tsum χ hχ (by simp)]
  let f:ℕ → ℂ:=fun n => (∑ k∈Finset.Icc 1 (n+1),χ k) *
    (((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ)))
  have hf_bound:∀ n:ℕ,‖f n‖ ≤ (q:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=by
    intro n
    dsimp only [f]
    rw [norm_mul]
    have hdiff:((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ)) =
        ((((n+1:ℝ)⁻¹ - (n+2:ℝ)⁻¹:ℝ)):ℂ):=by
      simp only [cpow_neg_one,ofReal_sub,ofReal_inv,ofReal_add,ofReal_natCast,ofReal_one,
        Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      norm_num
    have hnn:0 ≤ (n+1:ℝ)⁻¹ - (n+2:ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
    rw [hdiff,Complex.norm_real,Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ (n+1)) hnn
  have htele0:HasSum (fun n:ℕ => (((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹))) 1:=by
    simpa using hasSum_inv_sub_inv_shift 0
  have hf_sum:Summable f:=Summable.of_norm_bounded (htele0.summable.mul_left _) hf_bound
  rw [← hf_sum.sum_add_tsum_nat_add q]
  have hhead:∑ n∈Finset.range q,f n =
      (∑ k∈Finset.Icc 1 q,χ k*((k:ℂ)^(-(1:ℂ)))) -
        (∑ k∈Finset.Icc 1 q,χ k)*(((q+1:ℕ):ℂ)^(-(1:ℂ))) :=
    abel_partial_sum χ 1 q
  have hhead_norm:‖∑ n∈Finset.range q,f n‖ ≤ (1+Real.log (q:ℝ))+1:=by
    rw [hhead]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ k∈Finset.Icc 1 q,χ k*((k:ℂ)^(-(1:ℂ)))‖
          ≤ ∑ k∈Finset.Icc 1 q,‖χ k*((k:ℂ)^(-(1:ℂ)))‖:=norm_sum_le _ _
        _ ≤ ∑ k∈Finset.Icc 1 q,((k:ℝ)⁻¹):=by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul,cpow_neg_one,norm_inv,Complex.norm_natCast]
            exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
        _ ≤ 1+Real.log (q:ℝ):=harmonic_le_one_add_log q hqpos
    · rw [norm_mul,cpow_neg_one,norm_inv,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
      calc ‖∑ k∈Finset.Icc 1 q,χ k‖ * ((q:ℝ)+1)⁻¹
          ≤ (q:ℝ)*((q:ℝ)+1)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ q) (by positivity)
        _ ≤ 1:=by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have htail_norm:‖∑' n:ℕ,f (n+q)‖ ≤ 1:=by
    have hsum_shift:Summable (fun n:ℕ => f (n+q)):=(summable_nat_add_iff q).mpr hf_sum
    have htele_q:=hasSum_inv_sub_inv_shift q
    have hbound_q:∀ n:ℕ,‖f (n+q)‖ ≤ (q:ℝ)*(((n+q+1:ℝ)⁻¹)-((n+q+2:ℝ)⁻¹)):=by
      intro n
      have h:=hf_bound (n+q)
      have he1:((n+q:ℕ):ℝ)+1=(n:ℝ)+(q:ℝ)+1:=by push_cast; ring
      have he2:((n+q:ℕ):ℝ)+2=(n:ℝ)+(q:ℝ)+2:=by push_cast; ring
      rwa [he1,he2] at h
    calc ‖∑' n:ℕ,f (n+q)‖
        ≤ ∑' n:ℕ,‖f (n+q)‖:=norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' n:ℕ,(q:ℝ)*(((n+q+1:ℝ)⁻¹)-((n+q+2:ℝ)⁻¹)) :=
          hsum_shift.norm.tsum_le_tsum hbound_q (htele_q.summable.mul_left _)
      _ = (q:ℝ)*((q+1:ℝ)⁻¹):=by rw [tsum_mul_left,htele_q.tsum_eq]
      _ ≤ 1:=by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  calc ‖(∑ n∈Finset.range q,f n) + ∑' n:ℕ,f (n+q)‖
      ≤ ‖∑ n∈Finset.range q,f n‖ + ‖∑' n:ℕ,f (n+q)‖:=norm_add_le _ _
    _ ≤ ((1+Real.log (q:ℝ))+1)+1:=add_le_add hhead_norm htail_norm
    _ = 3+Real.log (q:ℝ):=by ring
lemma real_char_im_eq_zero {q:ℕ} {χ:DirichletCharacter ℂ q} (hχ2:χ^2=1) (k:ZMod q) :
    (χ k).im=0∧((χ k).re=0∨(χ k).re=1∨(χ k).re = -1):=by
  have hsq:χ k^2=0∨χ k^2=1:=by
    by_cases hu:IsUnit k
    · right
      have h1:(χ^2) k=(1:DirichletCharacter ℂ q) k:=congrFun (congrArg DFunLike.coe hχ2) k
      rw [MulChar.pow_apply' χ (by norm_num:(2:ℕ) ≠ 0),MulChar.one_apply hu] at h1
      exact h1
    · left
      rw [MulChar.map_nonunit χ hu]; simp
  rcases hsq with h0 | h1
  · have hz:χ k=0:=sq_eq_zero_iff.mp h0
    simp [hz]
  · rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]
lemma LFunction_im_eq_zero_of_real {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (hχ2:χ^2=1) {x:ℝ} (hx:0 < x) :
    (DirichletCharacter.LFunction χ (x:ℂ)).im=0:=by
  rw [LFunction_eq_abel_tsum χ hχ (by simpa using hx)]
  have hterm:∀ n:ℕ,(((∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-(x:ℂ))-((n+2:ℕ):ℂ)^(-(x:ℂ))))).im=0:=by
    intro n
    have hS:(∑ k∈Finset.Icc 1 (n+1),χ k).im=0:=by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun k _ => (real_char_im_eq_zero hχ2 _).1
    have hc1:(((n+1:ℕ):ℂ)^(-(x:ℂ))).im=0:=by
      rw [← ofReal_natCast,← ofReal_neg,← ofReal_cpow (by positivity),ofReal_im]
    have hc2:(((n+2:ℕ):ℂ)^(-(x:ℂ))).im=0:=by
      rw [← ofReal_natCast,← ofReal_neg,← ofReal_cpow (by positivity),ofReal_im]
    rw [Complex.mul_im,Complex.sub_im,hS,hc1,hc2]; ring
  have hsum:Summable (fun n:ℕ => (∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-(x:ℂ))-((n+2:ℕ):ℂ)^(-(x:ℂ)))):=by
    refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith:1 < x+1)).mul_left ((q:ℝ) * ‖(x:ℂ)‖)) ?_
    intro n
    rw [norm_mul]
    have h1:=norm_char_partialSum_le χ hχ (n+1)
    have h2:=norm_cpow_neg_sub_le n (x:ℂ) (by simpa using hx)
    simp only [ofReal_re] at h2
    calc _ ≤ (q:ℝ)*(‖(x:ℂ)‖ * ((n+1:ℝ)^(-(x+1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _:=by ring
  rw [Complex.im_tsum hsum]
  simp_rw [hterm]
  simp
lemma LFunction_re_pos_of_one_le {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (hχ2:χ^2=1) {x:ℝ} (hx:1 ≤ x) :
    0 < (DirichletCharacter.LFunction χ (x:ℂ)).re:=by
  have hpos3:0 < (DirichletCharacter.LFunction χ (3:ℂ)).re:=by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    have hsum:Summable (LSeries.term (fun n:ℕ => χ n) 3) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)
    rw [LSeries,← hsum.sum_add_tsum_nat_add 2]
    have hhead:∑ n∈Finset.range 2,LSeries.term (fun n:ℕ => χ n) 3 n=1:=by
      rw [Finset.sum_range_succ,Finset.sum_range_one,LSeries.term_zero,zero_add,
        LSeries.term_of_ne_zero one_ne_zero]
      simp
    rw [hhead,add_re,one_re]
    have htail:‖∑' n:ℕ,LSeries.term (fun n:ℕ => χ n) 3 (n+2)‖ ≤ 1/2:=by
      have hshift:Summable (fun n:ℕ => LSeries.term (fun n:ℕ => χ n) 3 (n+2)) :=
        (summable_nat_add_iff 2).mpr hsum
      have htele0:HasSum (fun n:ℕ => (((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹))) 1:=by
        simpa using hasSum_inv_sub_inv_shift 0
      have hb:∀ n:ℕ,‖LSeries.term (fun n:ℕ => χ n) 3 (n+2)‖ ≤
          (1/2:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=by
        intro n
        rw [LSeries.term_of_ne_zero (by omega),norm_div,Complex.norm_natCast_cpow_of_pos (by omega)]
        have h3:((3:ℂ).re)=3:=by norm_num
        rw [h3]
        have h1:‖χ (n+2:ℕ)‖ ≤ 1:=χ.norm_le_one _
        have h2:((n+2:ℕ):ℝ)^(3:ℝ)=((n+2:ℝ)^3):=by
          push_cast; exact Real.rpow_natCast _ 3
        rw [h2]
        have hstep:(1:ℝ)/((n+2:ℝ)^3) ≤ (1/2:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=by
          have hsub:((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)=1/((n+1:ℝ)*(n+2:ℝ)):=by
            field_simp; ring
          rw [hsub,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
          have hcub:2*((n+1:ℝ)*(n+2)) ≤ (n+2:ℝ)^3:=by
            have hsq:0 ≤ (n:ℝ)^2:=sq_nonneg _
            have hnn:(0:ℝ) ≤ n:=Nat.cast_nonneg n
            nlinarith
          linarith
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hstep
      calc ‖∑' n:ℕ,LSeries.term (fun n:ℕ => χ n) 3 (n+2)‖
          ≤ ∑' n:ℕ,‖LSeries.term (fun n:ℕ => χ n) 3 (n+2)‖:=norm_tsum_le_tsum_norm hshift.norm
        _ ≤ ∑' n:ℕ,(1/2:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)) :=
            hshift.norm.tsum_le_tsum hb (htele0.summable.mul_left _)
        _ = (1/2:ℝ) * ∑' n:ℕ,(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=tsum_mul_left
        _ = 1/2:=by rw [htele0.tsum_eq,mul_one]
    have hre_le:|(∑' n:ℕ,LSeries.term (fun n:ℕ => χ n) 3 (n+2)).re| ≤ 1/2 :=
      (Complex.abs_re_le_norm _).trans htail
    linarith [(abs_le.mp hre_le).1]
  have hne:∀ t:ℝ,1 ≤ t → (DirichletCharacter.LFunction χ (t:ℂ)).re ≠ 0:=by
    intro t ht hzero
    have him:(DirichletCharacter.LFunction χ (t:ℂ)).im=0 :=
      LFunction_im_eq_zero_of_real hχ hχ2 (by linarith)
    have h0:DirichletCharacter.LFunction χ (t:ℂ)=0:=Complex.ext hzero him
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ:=χ) (Or.inl hχ) (by simpa using ht) h0
  by_contra hle
  push Not at hle
  have hlt:(DirichletCharacter.LFunction χ (x:ℂ)).re < 0:=lt_of_le_of_ne hle (hne x hx)
  let g:ℝ → ℝ:=fun t => (DirichletCharacter.LFunction χ (t:ℂ)).re
  have hcont:Continuous g :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  rcases le_total x 3 with hx3 | h3x
  · have h0mem:(0:ℝ)∈Set.Icc (g x) (g 3):=⟨hlt.le,hpos3.le⟩
    obtain ⟨t,ht,hgt⟩:=intermediate_value_Icc hx3 hcont.continuousOn h0mem
    exact hne t (le_trans hx ht.1) hgt
  · have h0mem:(0:ℝ)∈Set.Icc (g x) (g 3):=⟨hlt.le,hpos3.le⟩
    obtain ⟨t,ht,hgt⟩:=intermediate_value_Icc' h3x hcont.continuousOn h0mem
    exact hne t (by linarith [ht.1]) hgt
lemma riemannZeta_neg_of_Ioo {x:ℝ} (hx0:0 < x) (hx1:x < 1) :
    (riemannZeta (x:ℂ)).im=0∧(riemannZeta (x:ℂ)).re < 0:=by
  let Φ:ZMod 2 → ℂ:=fun j => if j=0 then -1 else 1
  have hsumΦ:∑ j:ZMod 2,Φ j=0:=by
    rw [show (Finset.univ:Finset (ZMod 2)) = {0,1} by decide,Finset.sum_pair (by decide)]
    simp [Φ]
  have hdiffΦ:Differentiable ℂ (ZMod.LFunction Φ):=fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr hsumΦ)
  have hrel:∀ s:ℂ,1 < s.re → ZMod.LFunction Φ s=(1-(2:ℂ)^(1-s))*riemannZeta s:=by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs,← LSeries_one_eq_riemannZeta hs]
    have hsum1:LSeriesSummable (1:ℕ → ℂ) s:=LSeriesSummable_one_iff.mpr hs
    have hterm_eq:∀ n:ℕ,LSeries.term (fun k:ℕ => Φ k) s n =
        LSeries.term 1 s n-2*(if 2∣n then LSeries.term 1 s n else 0):=by
      intro n
      by_cases hn:n=0
      · subst hn; simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hn,Pi.one_apply,Φ]
        by_cases h2:2∣n
        · have hz:(n:ZMod 2)=0:=(ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2,hz]; ring
        · have hz:(n:ZMod 2) ≠ 0:=fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2,hz]
    have heven_sum:∑' n:ℕ,(if 2∣n then LSeries.term 1 s n else 0) =
        (2:ℂ)^(-s)*LSeries 1 s:=by
      have heq : (∑' n:ℕ,if 2∣n then LSeries.term 1 s n else 0) =
          ∑' m:ℕ,LSeries.term 1 s (2*m):=by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2*m.1) ?_ ?_ ?_
        · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support,ne_eq] at hn
          by_cases h2:2∣n
          · obtain ⟨m,rfl⟩:=h2
            have hm:LSeries.term 1 s (2*m) ≠ 0:=by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m,hm⟩,rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [heq,LSeries,← tsum_mul_left]
      congr 1; ext m
      by_cases hm:m=0
      · subst hm; simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega),LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply,Nat.cast_mul,Nat.cast_ofNat]
        have hcpow:((2:ℂ)*(m:ℂ))^s=(2:ℂ)^s*(m:ℂ)^s:=by
          have:=Complex.mul_cpow_ofReal_nonneg (a:=(2:ℝ)) (b:=(m:ℝ)) (by norm_num) (by positivity) (r:=s)
          simpa using this
        rw [hcpow,cpow_neg]
        ring
    have hsum_if:Summable (fun n:ℕ => if 2∣n then LSeries.term 1 s n else 0) :=
      Summable.of_norm_bounded hsum1.norm (fun n => by split_ifs <;> simp)
    rw [LSeries,show (fun n => LSeries.term (fun k:ℕ => Φ k) s n) =
        (fun n => LSeries.term 1 s n-2*(if 2∣n then LSeries.term 1 s n else 0)) from funext hterm_eq,
      hsum1.tsum_sub (hsum_if.mul_left 2),tsum_mul_left,heven_sum]
    have h2pow:(2:ℂ)^(1-s)=2*(2:ℂ)^(-s):=by
      rw [sub_eq_add_neg,Complex.cpow_add _ _ (by norm_num),cpow_one]
    rw [h2pow,LSeries]; ring
  have hrel_all:∀ s:ℂ,s ≠ 1 → ZMod.LFunction Φ s=(1-(2:ℂ)^(1-s))*riemannZeta s:=by
    let U:Set ℂ:={s:ℂ | s ≠ 1}
    have hUopen:IsOpen U:=isOpen_ne
    have hUconn:IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1:ℂ)).isPreconnected
    have hAn1:AnalyticOnNhd ℂ (ZMod.LFunction Φ) U:=hdiffΦ.differentiableOn.analyticOnNhd hUopen
    have hAn2:AnalyticOnNhd ℂ (fun s => (1-(2:ℂ)^(1-s))*riemannZeta s) U:=by
      refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro s hs
      have h1:DifferentiableAt ℂ (fun z:ℂ => 1-(2:ℂ)^(1-z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2:ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hEqOn:Set.EqOn (ZMod.LFunction Φ) (fun s => (1-(2:ℂ)^(1-s))*riemannZeta s) U:=by
      refine hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hUconn (show (2:ℂ) ≠ 1 by norm_num) ?_
      have hmem:{z:ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with z hz
      exact hrel z hz
    exact fun s hs => hEqOn hs
  have heta_pos:(ZMod.LFunction Φ (x:ℂ)).im=0∧0 < (ZMod.LFunction Φ (x:ℂ)).re:=by
    let g:ℂ → ℂ:=fun z => ∑' m:ℕ,(((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z))
    let V:Set ℂ:={z:ℂ | 0 < z.re}
    have hVopen:IsOpen V:=isOpen_lt continuous_const Complex.continuous_re
    have hterm_b:∀ (m:ℕ) (z:ℂ),0 < z.re →
        ‖((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)‖ ≤
          ‖z‖ * ((2*m+1:ℝ)^(-(z.re+1))):=fun m z hz => by
      simpa [Nat.cast_add,Nat.cast_mul] using norm_cpow_neg_sub_le (2*m) z hz
    have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ m∈Finset.range N,
        (((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z))) g atTop V:=by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hVopen]
      intro K hKV hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀,hz₀K,hz₀min⟩:=hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁,hz₁K,hz₁max⟩:=hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      set δ:=z₀.re
      have hδ:0 < δ:=hKV hz₀K
      have hMsum:Summable (fun m:ℕ => ‖z₁‖ * ((m+1:ℝ)^(-(δ+1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat hMsum fun m z hzK => ?_
      calc ‖((2 * m + 1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)‖
          ≤ ‖z‖ * ((2*m+1:ℝ)^(-(z.re+1))):=hterm_b m z (lt_of_lt_of_le hδ (hz₀min hzK))
        _ ≤ ‖z₁‖ * ((m+1:ℝ)^(-(δ+1))):=by
            refine mul_le_mul (hz₁max hzK) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m+1:ℝ)^(-(z.re+1)))
                ≤ ((2*m+1:ℝ)^(-(δ+1))) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) m])
                    (by have hle:z₀.re ≤ z.re:=hz₀min hzK; dsimp only [δ]; linarith)
              _ ≤ ((m+1:ℝ)^(-(δ+1))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hdiffg:DifferentiableOn ℂ g V:=by
      refine hUnif.differentiableOn (Eventually.of_forall fun N => ?_) hVopen
      refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity:0 < (((2*m+1:ℕ):ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity:0 < (((2*m+2:ℕ):ℂ)).re))).differentiableWithinAt
    have heq_gt:∀ z:ℂ,1 < z.re → ZMod.LFunction Φ z=g z:=by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have hsumL:=ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have hlimL:Tendsto (fun N:ℕ => ∑ k∈Finset.range (2*N+1),LSeries.term (fun n:ℕ => Φ n) z k)
          atTop (𝓝 (LSeries (fun n:ℕ => Φ n) z)) :=
        (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (fun N => show N ≤ 2*N+1 by omega) tendsto_id)
      have hsumG:Summable (fun m:ℕ => ((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)):=by
        refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith:1 < z.re+1)).mul_left ‖z‖) ?_
        intro m
        refine (hterm_b m z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpair:∀ N:ℕ,∑ k∈Finset.range (2*N+1),LSeries.term (fun n:ℕ => Φ n) z k =
          ∑ m∈Finset.range N,(((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)):=by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2*(N+1)+1=(2*N+1)+1+1 by omega,
            Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
          have h1:LSeries.term (fun n:ℕ => Φ n) z (2*N+1)=((2*N+1:ℕ):ℂ)^(-z):=by
            rw [LSeries.term_of_ne_zero (by omega)]
            have hz1:((2*N+1:ℕ):ZMod 2) ≠ 0:=by
              rw [ne_eq,ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_neg hz1,cpow_neg,one_div]
          have h2:LSeries.term (fun n:ℕ => Φ n) z (2*N+1+1) = -((2*N+2:ℕ):ℂ)^(-z):=by
            rw [show 2*N+1+1=2*N+2 by omega,LSeries.term_of_ne_zero (by omega)]
            have hz2:((2*N+2:ℕ):ZMod 2)=0:=by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_pos hz2,cpow_neg,neg_div,one_div]
          rw [h1,h2]; ring
      simp_rw [hpair] at hlimL
      exact tendsto_nhds_unique hlimL hsumG.hasSum.tendsto_sum_nat
    have hVconn:IsPreconnected V:=Convex.isPreconnected fun a ha b hb u v hu hv huv => by
      simp only [V,Set.mem_ofPred_eq,add_re,real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with hu' | rfl <;> nlinarith
    have hEqV:ZMod.LFunction Φ (x:ℂ)=g (x:ℂ):=by
      have hEqOn:=(hdiffΦ.differentiableOn.analyticOnNhd hVopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiffg.analyticOnNhd hVopen) hVconn (show (2:ℂ)∈V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
          fun z hz => heq_gt z hz)
      exact hEqOn (show (x:ℂ)∈V by simpa [V] using hx0)
    rw [hEqV]
    have hsumx:Summable (fun m:ℕ => ((2*m+1:ℕ):ℂ)^(-(x:ℂ))-((2*m+2:ℕ):ℂ)^(-(x:ℂ))):=by
      refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith:1 < x+1)).mul_left ‖(x:ℂ)‖) ?_
      intro m
      refine (hterm_b m (x:ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hreal_m:∀ m:ℕ,(((2*m+1:ℕ):ℂ)^(-(x:ℂ))-((2*m+2:ℕ):ℂ)^(-(x:ℂ))) =
        ((((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x):ℝ)):ℂ):=by
      intro m
      rw [← ofReal_natCast,← ofReal_natCast,← ofReal_neg,← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity),← ofReal_sub]
      push_cast; rfl
    have hre_pos_m:∀ m:ℕ,0 < ((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x)):=by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum hsumx]
      simp_rw [hreal_m,ofReal_im]
      simp
    · rw [Complex.re_tsum hsumx]
      have hsum_re:Summable (fun m:ℕ => ((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x))):=by
        have:=Complex.reCLM.summable hsumx
        simp_rw [Complex.reCLM_apply,hreal_m,ofReal_re] at this
        exact this
      have htsum:(∑' m:ℕ,((((2*m+1:ℕ):ℂ)^(-(x:ℂ))-((2*m+2:ℕ):ℂ)^(-(x:ℂ)))).re) =
          ∑' m:ℕ,((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x)):=by
        congr 1; ext m; rw [hreal_m,ofReal_re]
      rw [htsum]
      exact hsum_re.tsum_pos (fun m => (hre_pos_m m).le) 0 (hre_pos_m 0)
  have hxne:(x:ℂ) ≠ 1:=by exact_mod_cast hx1.ne
  have heq:=hrel_all (x:ℂ) hxne
  have hfac:(1-(2:ℂ)^(1-(x:ℂ)))=((1-(2:ℝ)^(1-x):ℝ):ℂ):=by
    rw [← ofReal_one,← ofReal_sub,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      ← ofReal_cpow (by norm_num:(0:ℝ) ≤ 2),ofReal_sub,ofReal_one]
  have hfac_neg:1-(2:ℝ)^(1-x) < 0:=by
    have:(1:ℝ) < (2:ℝ)^(1-x):=Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [hfac] at heq
  have him_eq:=congrArg Complex.im heq
  have hre_eq:=congrArg Complex.re heq
  simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,mul_re,sub_zero] at him_eq hre_eq
  rw [heta_pos.1] at him_eq
  have hzim:(riemannZeta (x:ℂ)).im=0:=by
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · linarith
    · exact h
  have hzre:(riemannZeta (x:ℂ)).re < 0:=by nlinarith [heta_pos.2]
  exact ⟨hzim,hzre⟩
noncomputable def zetaTimesSubOne (z:ℂ):ℂ :=
  Function.update (fun w:ℂ => (w-1)*riemannZeta w) 1 1 z
lemma differentiable_zetaTimesSubOne:Differentiable ℂ zetaTimesSubOne:=by
  have hcont:ContinuousAt zetaTimesSubOne 1:=by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev:zetaTimesSubOne =ᶠ[𝓝[≠] (1:ℂ)] fun w => (w-1)*riemannZeta w:=by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact Function.update_of_ne hw _ _
    have htend:Tendsto zetaTimesSubOne (𝓝[≠] (1:ℂ)) (𝓝 1) :=
      riemannZeta_residue_one.congr' hev.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ,hδ,hball⟩:=htend ε hε
    refine ⟨δ,hδ,fun w hw => ?_⟩
    rw [show zetaTimesSubOne 1=1 from Function.update_self 1 1 _]
    by_cases h1:w=1
    · subst h1; simp [zetaTimesSubOne,hε]
    · exact hball h1 hw
  have hdiff_ne:DifferentiableOn ℂ zetaTimesSubOne (Set.univ \ {1}):=by
    intro z hz
    have hne:z ≠ 1:=by simpa using hz.2
    have hev:zetaTimesSubOne =ᶠ[𝓝 z] fun w => (w-1)*riemannZeta w:=by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      exact Function.update_of_ne hw _ _
    have hd:DifferentiableAt ℂ (fun w => (w-1)*riemannZeta w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hne)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hdiffOn:DifferentiableOn ℂ zetaTimesSubOne Set.univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp ⟨hdiff_ne,hcont⟩
  exact differentiableOn_univ.mp hdiffOn
lemma zetaTimesSubOne_one:zetaTimesSubOne 1=1:=Function.update_self 1 1 _
lemma zetaTimesSubOne_ne_one {z:ℂ} (hz:z ≠ 1) :
    zetaTimesSubOne z=(z-1)*riemannZeta z:=Function.update_of_ne hz _ _
lemma exists_zeta_sphere_bound :
    ∃ C₀:ℝ,1 ≤ C₀ ∧ ∀ z∈Metric.sphere (2:ℂ) (3/2:ℝ),‖riemannZeta z‖ ≤ C₀:=by
  have hcomp:IsCompact (Metric.sphere (2:ℂ) (3/2:ℝ)):=isCompact_sphere _ _
  have hne:(Metric.sphere (2:ℂ) (3/2:ℝ)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hcont:ContinuousOn (fun z => ‖riemannZeta z‖) (Metric.sphere (2:ℂ) (3/2:ℝ)):=by
    refine ContinuousOn.norm fun z hz => ?_
    have hz1:z ≠ 1:=by
      intro h
      rw [h,Metric.mem_sphere,dist_eq_norm] at hz
      norm_num at hz
    exact (differentiableAt_riemannZeta hz1).continuousAt.continuousWithinAt
  obtain ⟨z₀,_,hmax⟩:=hcomp.exists_isMaxOn hne hcont
  exact ⟨max 1 ‖riemannZeta z₀‖,le_max_left _ _,fun z hz => (hmax hz).trans (le_max_right _ _)⟩
lemma conv4_prime_pow_nonneg (x y:ℝ) (hx:x=0∨x=1∨x = -1) (hy:y=0∨y=1∨y = -1)
    (k:ℕ) :
    0 ≤ ∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
      ∑ c∈Finset.range (k+1-a-b),x^a*y^b*(x*y)^c:=by
  have h1m1:∀ m:ℕ,0 ≤ ∑ j∈Finset.range (m+1),(-1:ℝ)^j:=by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases Nat.even_or_odd m with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · have:∑ j∈Finset.range (r+r+1+1),(-1:ℝ)^j=0:=by
          clear ih
          induction r with
          | zero => simp [Finset.sum_range_succ]
          | succ r ih' =>
            rw [show (r+1)+(r+1)+1+1=(r+r+1+1)+1+1 by omega,
              Finset.sum_range_succ,Finset.sum_range_succ,ih']
            have h1:(-1:ℝ)^(r+r+1+1)=1:=by
              rw [show r+r+1+1=2*(r+1) by omega,pow_mul]; norm_num
            have h2:(-1:ℝ)^(r+r+1+1+1) = -1:=by
              rw [pow_succ,h1]; norm_num
            linarith
        linarith
      · rw [Finset.sum_range_succ]
        have h1:(-1:ℝ)^(2*r+1+1)=1:=by
          rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
        linarith
  have htri_val:∀ m:ℕ,
      (∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+1-b),(-1:ℝ)^(b+c)) =
        if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ):=by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit:(∑ b∈Finset.range (m+2),∑ c∈Finset.range (m+2-b),(-1:ℝ)^(b+c)) =
          (∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+1-b),(-1:ℝ)^(b+c)) +
          ((m+2:ℕ):ℝ)*(-1:ℝ)^(m+1):=by
        rw [Finset.sum_range_succ]
        have hlast:∑ c∈Finset.range (m+2-(m+1)),(-1:ℝ)^((m+1)+c)=(-1:ℝ)^(m+1):=by
          rw [show m+2-(m+1)=1 by omega]; simp
        rw [hlast]
        have hinner:∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+2-b),(-1:ℝ)^(b+c) =
            (∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+1-b),(-1:ℝ)^(b+c)) +
            ∑ _b∈Finset.range (m+1),(-1:ℝ)^(m+1):=by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_range] at hb
          rw [show m+2-b=(m+1-b)+1 by omega,Finset.sum_range_succ]
          congr 1; congr 1; omega
        rw [hinner,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        push_cast; ring
      rw [hsplit,ih]
      rcases Nat.even_or_odd m with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · have hev:Even (r+r):=⟨r,rfl⟩
        have hnev:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
        rw [if_pos hev,if_neg hnev]
        have hp:(-1:ℝ)^(r+r+1) = -1:=by
          rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
        rw [hp,show (r+r)/2=r by omega,show (r+r+1)/2=r by omega]
        push_cast; ring
      · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
        have hev:Even (2*r+1+1):=⟨r+1,by omega⟩
        rw [if_neg hnev,if_pos hev]
        have hp:(-1:ℝ)^(2*r+1+1)=1:=by
          rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
        rw [hp,show (2*r+1)/2=r by omega,show (2*r+1+1)/2=r+1 by omega]
        push_cast; ring
  have hsum_tri_nn:∀ n:ℕ,
      0 ≤ ∑ a∈Finset.range (n+1),∑ b∈Finset.range (n+1-a),
        ∑ c∈Finset.range (n+1-a-b),(-1:ℝ)^(b+c):=by
    intro n
    have hrew:(∑ a∈Finset.range (n+1),∑ b∈Finset.range (n+1-a),
        ∑ c∈Finset.range (n+1-a-b),(-1:ℝ)^(b+c)) =
        ∑ m ∈ Finset.range (n+1),
          (if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ)):=by
      rw [← Finset.sum_range_reflect (fun m =>
        if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ)) (n+1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      have hm:n+1-1-a=n-a:=by omega
      rw [hm,← htri_val (n-a)]
      have hlen:n-a+1=n+1-a:=by omega
      rw [hlen]
    rw [hrew]
    have hval:∀ n:ℕ,(∑ m∈Finset.range (n+1),
        (if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ))) =
        if Even n then ((n/2+1:ℕ):ℝ) else 0:=by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ,ih]
        rcases Nat.even_or_odd m with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · have hev:Even (r+r):=⟨r,rfl⟩
          have hnev:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
          simp only [hev,hnev,↓reduceIte,show (r+r)/2=r by omega,show (r+r+1)/2=r by omega]
          ring
        · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
          have hev:Even (2*r+1+1):=⟨r+1,by omega⟩
          simp only [hev,hnev,↓reduceIte]
          ring
    rw [hval n]
    split_ifs <;> positivity
  have hcube_tri:∀ f:ℕ → ℕ → ℕ → ℝ,
      (∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),f a b c) =
      ∑ p ∈ ((Finset.range (k+1) ×ˢ Finset.range (k+1)) ×ˢ Finset.range (k+1)).filter
        (fun p => p.1.1+p.1.2+p.2 ≤ k),f p.1.1 p.1.2 p.2:=by
    intro f
    rw [Finset.sum_filter,Finset.sum_product,Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [← Finset.sum_subset (show Finset.range (k+1-a) ⊆ Finset.range (k+1) by
      intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [← Finset.sum_subset (show Finset.range (k+1-a-b) ⊆ Finset.range (k+1) by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_range] at hc
        dsimp only; rw [if_pos (by omega)]
      · intro c hc hnc
        rw [Finset.mem_range] at hc hnc
        dsimp only; rw [if_neg (by omega)]
    · intro b hb hnb
      rw [Finset.mem_range] at hb hnb
      refine Finset.sum_eq_zero fun c _ => by dsimp only; rw [if_neg (by omega)]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · have hrew:(∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(0:ℝ)^a*(-1:ℝ)^b*(0 * -1:ℝ)^c) =
        ∑ b∈Finset.range (k+1),(-1:ℝ)^b:=by
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero,one_mul,Nat.sub_zero,zero_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at hb ⊢; omega
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [zero_pow ha0]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
    rw [hrew]; exact h1m1 k
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  ·
    convert hsum_tri_nn k using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [one_pow,one_mul,one_mul,pow_add]
  ·
    have hrew:(∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^a*(0:ℝ)^b*(-1*0:ℝ)^c) =
        ∑ a∈Finset.range (k+1),(-1:ℝ)^a:=by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero,mul_one,Nat.sub_zero,mul_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
      · intro b _ hb0
        refine Finset.sum_eq_zero fun c _ => by simp [zero_pow hb0]
      · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
    rw [hrew]; exact h1m1 k
  ·
    have hswap:(∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^a*(1:ℝ)^b*(-1*1:ℝ)^c) =
        ∑ a ∈ Finset.range (k+1),∑ b∈Finset.range (k+1-a),
          ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^(b+c):=by
      rw [hcube_tri,hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.1.2,p.1.1),p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁,b₁⟩,c₁⟩; rcases p₂ with ⟨⟨a₂,b₂⟩,c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl,rfl⟩,rfl⟩:=heq; rfl
      · intro q hq
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
        exact ⟨((q.1.2,q.1.1),q.2),by simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega,rfl⟩
      · intro p _; simp [pow_add]
    rw [hswap]; exact hsum_tri_nn k
  ·
    have hrot:(∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^a*(-1:ℝ)^b*(-1 * -1:ℝ)^c) =
        ∑ a ∈ Finset.range (k+1),∑ b∈Finset.range (k+1-a),
          ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^(b+c):=by
      rw [hcube_tri,hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.2,p.1.1),p.1.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁,b₁⟩,c₁⟩; rcases p₂ with ⟨⟨a₂,b₂⟩,c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl,rfl⟩,rfl⟩:=heq; rfl
      · intro q hq
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
        exact ⟨((q.1.2,q.2),q.1.1),by simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega,rfl⟩
      · intro p _; simp [show (-1:ℝ) * -1=1 by norm_num,pow_add]
    rw [hrot]; exact hsum_tri_nn k
private noncomputable def charToAF {N:ℕ} (χ:DirichletCharacter ℂ N):ArithmeticFunction ℂ :=
  ⟨fun n => if n=0 then 0 else χ n,by simp⟩
private lemma charToAF_isMultiplicative {N:ℕ} (χ:DirichletCharacter ℂ N) :
    (charToAF χ).IsMultiplicative:=by
  refine ⟨by simp [charToAF],fun {m n} _ => ?_⟩
  by_cases hm:m=0
  · subst hm; simp [charToAF]
  · by_cases hn:n=0
    · subst hn; simp [charToAF]
    · have hmn:m*n ≠ 0:=mul_ne_zero hm hn
      simp [charToAF,hm,hn,hmn,map_mul]
private lemma charToAF_LSeries_eq {N:ℕ} (χ:DirichletCharacter ℂ N) (z:ℂ) :
    LSeries (charToAF χ ·) z=LSeries (fun n:ℕ => χ n) z:=by
  refine LSeries_congr ?_ z
  intro n hn
  simp [charToAF,hn]
private lemma charToAF_LSeriesSummable {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N)
    {z:ℂ} (hz:1 < z.re):LSeriesSummable (charToAF χ ·) z:=by
  refine (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).congr fun n => ?_
  by_cases hn:n=0
  · subst hn; simp [LSeries.term_zero]
  · simp [charToAF,hn]
private noncomputable def estChi3 {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁*q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
  DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
private noncomputable def estConv {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta:ArithmeticFunction ℂ) *
    charToAF χ₁*charToAF χ₂*charToAF (estChi3 χ₁ χ₂)
private lemma zetaAF_LSeriesSummable {z:ℂ} (hz:1 < z.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.zeta:ArithmeticFunction ℂ) n) z:=by
  refine (LSeriesSummable_one_iff.mpr hz).congr fun n => ?_
  by_cases hn:n=0
  · subst hn; simp [LSeries.term_zero]
  · simp [LSeries.term_of_ne_zero hn,ArithmeticFunction.zeta_apply,hn,one_div]
private lemma zetaAF_LSeries_eq {z:ℂ} (hz:1 < z.re) :
    LSeries (fun n => (ArithmeticFunction.zeta:ArithmeticFunction ℂ) n) z=riemannZeta z:=by
  rw [← LSeries_one_eq_riemannZeta hz]
  refine LSeries_congr ?_ z
  intro n hn
  simp [ArithmeticFunction.zeta_apply,hn]
private lemma estChi3_prime {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
    {p:ℕ} (hp:p.Prime) :
    estChi3 χ₁ χ₂ p=χ₁ p*χ₂ p:=by
  have:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  dsimp only [estChi3]
  rw [MulChar.mul_apply]
  by_cases h1:p∣q₁
  · have hc1:χ₁ p=0:=χ₁.map_nonunit (by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have:=Nat.dvd_gcd (dvd_refl p) h1
      rw [hcop] at this
      exact hp.not_dvd_one this)
    have hc3:DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ p=0 :=
      (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁).map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have:=Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_left h1 q₂)
        rw [hcop] at this
        exact hp.not_dvd_one this)
    rw [hc1,hc3,zero_mul,zero_mul]
  · by_cases h2:p∣q₂
    · have hc2:χ₂ p=0:=χ₂.map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have:=Nat.dvd_gcd (dvd_refl p) h2
        rw [hcop] at this
        exact hp.not_dvd_one this)
      have hc3:DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ p=0 :=
        (DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).map_nonunit (by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have:=Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right h2 q₁)
          rw [hcop] at this
          exact hp.not_dvd_one this)
      rw [hc2,hc3,mul_zero,mul_zero]
    · have hcop:Nat.Coprime p (q₁*q₂) :=
        (hp.coprime_iff_not_dvd.mpr h1).mul_right (hp.coprime_iff_not_dvd.mpr h2)
      have hu:IsUnit ((p:ℕ):ZMod (q₁*q₂)):=(ZMod.isUnit_iff_coprime p (q₁*q₂)).mpr hcop
      have hpeq:((p:ℕ):ZMod (q₁*q₂))=(hu.unit:ZMod (q₁*q₂)):=hu.unit_spec.symm
      rw [hpeq,DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) hu.unit,
        ← hpeq,ZMod.cast_natCast (dvd_mul_right q₁ q₂) p,ZMod.cast_natCast (dvd_mul_left q₂ q₁) p]
private lemma estConv_isMultiplicative {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    (estConv χ₁ χ₂).IsMultiplicative:=by
  have hz:((ArithmeticFunction.zeta:ArithmeticFunction ℂ)).IsMultiplicative:=by
    refine ⟨by simp [ArithmeticFunction.zeta_apply],fun {m n} _ => ?_⟩
    by_cases hm:m=0
    · subst hm; simp [ArithmeticFunction.zeta_apply]
    · by_cases hn:n=0
      · subst hn; simp [ArithmeticFunction.zeta_apply]
      · simp [ArithmeticFunction.zeta_apply,hm,hn,mul_ne_zero]
  exact ((hz.mul (charToAF_isMultiplicative χ₁)).mul
    (charToAF_isMultiplicative χ₂)).mul (charToAF_isMultiplicative (estChi3 χ₁ χ₂))
private lemma estConv_prime_pow_nonneg {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
    (hχ₁₂:χ₁^2=1) (hχ₂₂:χ₂^2=1) {p:ℕ} (hp:p.Prime) (k:ℕ) :
    0 ≤ estConv χ₁ χ₂ (p^k):=by
  let χ₃:=estChi3 χ₁ χ₂
  have h1:∀ (f g:ArithmeticFunction ℂ) (m:ℕ),
      (f*g) (p^m) = ∑ i∈Finset.range (m+1),f (p^i)*g (p^(m-i)):=by
    intro f g m
    rw [ArithmeticFunction.mul_apply]
    symm
    refine Finset.sum_bij (fun i _ => (p^i,p^(m-i))) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨by rw [← pow_add,show i+(m-i)=m by omega],pow_ne_zero m hp.ne_zero⟩
    · intro i₁ _ i₂ _ heq
      have hfst:p^i₁=p^i₂:=congrArg Prod.fst heq
      exact Nat.pow_right_injective hp.two_le hfst
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨i,him,hx1⟩:=(Nat.dvd_prime_pow hp).mp ⟨x.2,hx.1.symm⟩
      have hx2:x.2=p^(m-i):=by
        apply mul_left_cancel₀ (pow_ne_zero i hp.ne_zero)
        rw [← hx1,hx.1,hx1,← pow_add,show i+(m-i)=m by omega]
      exact ⟨i,Finset.mem_range.mpr (by omega),Prod.ext hx1.symm hx2.symm⟩
    · intro _ _; rfl
  have hval:∀ {N:ℕ} (χ:DirichletCharacter ℂ N) (m:ℕ),
      charToAF χ (p^m)=(χ p)^m:=fun {N} χ m => by
    simp [charToAF,hp.ne_zero,map_pow]
  have hstep1:∀ m:ℕ,((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^m) =
      ∑ i∈Finset.range (m+1),(χ₁ p)^i:=fun m => by
    rw [h1]
    have hrev:∑ i∈Finset.range (m+1),(ArithmeticFunction.zeta:ArithmeticFunction ℂ) (p^i) *
        charToAF χ₁ (p^(m-i)) = ∑ i∈Finset.range (m+1),(χ₁ p)^(m-i):=by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval]; simp [ArithmeticFunction.zeta_apply,hp.ne_zero]
    rw [hrev]; exact Finset.sum_range_reflect (fun i => (χ₁ p)^i) (m+1)
  have hstep2 : ∀ m:ℕ,(((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
      charToAF χ₂) (p^m) =
      ∑ i∈Finset.range (m+1),∑ j∈Finset.range (m+1-i),(χ₁ p)^i*(χ₂ p)^j:=fun m => by
    rw [h1]
    have hrev : ∑ j∈Finset.range (m+1),
        ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^j) *
          charToAF χ₂ (p^(m-j)) =
        ∑ j∈Finset.range (m+1),∑ i∈Finset.range (m-j+1),(χ₁ p)^i*(χ₂ p)^j:=by
      have hr:=Finset.sum_range_reflect (fun j =>
        ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^(m-j)) *
          charToAF χ₂ (p^j)) (m+1)
      calc ∑ j ∈ Finset.range (m+1),
            ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^j) *
              charToAF χ₂ (p^(m-j))
          = ∑ j ∈ Finset.range (m+1),
              ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^(m-(m+1-1-j))) *
                charToAF χ₂ (p^(m+1-1-j)):=by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [show m+1-1-j=m-j by omega,show m-(m-j)=j by omega]
        _ = ∑ j ∈ Finset.range (m+1),
              ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^(m-j)) *
                charToAF χ₂ (p^j):=hr
        _ = ∑ j∈Finset.range (m+1),∑ i∈Finset.range (m-j+1),(χ₁ p)^i*(χ₂ p)^j :=
              Finset.sum_congr rfl fun j _ => by rw [hstep1,hval,Finset.sum_mul]
    rw [hrev,Finset.sum_sigma',Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨q.2,q.1⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_sigma,Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨a₁,b₁⟩; rcases q₂ with ⟨a₂,b₂⟩
      simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq; obtain ⟨rfl,rfl⟩:=heq; rfl
    · intro q hq; simp only [Finset.mem_sigma,Finset.mem_range] at hq
      exact ⟨⟨q.2,q.1⟩,by simp only [Finset.mem_sigma,Finset.mem_range]; omega,rfl⟩
    · intro _ _; rfl
  have hconv_val : estConv χ₁ χ₂ (p^k) =
      ∑ i ∈ Finset.range (k+1),∑ j∈Finset.range (k+1-i),
        ∑ l∈Finset.range (k+1-i-j),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l:=by
    dsimp only [estConv]; rw [h1]
    have h3 : ∑ l ∈ Finset.range (k+1),
        (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
          charToAF χ₂) (p^l)*charToAF χ₃ (p^(k-l)) =
        ∑ l ∈ Finset.range (k+1),∑ i∈Finset.range (k-l+1),
          ∑ j∈Finset.range (k-l+1-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l:=by
      have hr:=Finset.sum_range_reflect (fun l =>
        (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
          charToAF χ₂) (p^(k-l))*charToAF χ₃ (p^l)) (k+1)
      calc ∑ l ∈ Finset.range (k+1),
            (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
              charToAF χ₂) (p^l)*charToAF χ₃ (p^(k-l))
          = ∑ l ∈ Finset.range (k+1),
              (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
                charToAF χ₂) (p^(k-(k+1-1-l)))*charToAF χ₃ (p^(k+1-1-l)):=by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [Finset.mem_range] at hl
              rw [show k+1-1-l=k-l by omega,show k-(k-l)=l by omega]
        _ = ∑ l ∈ Finset.range (k+1),
              (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
                charToAF χ₂) (p^(k-l))*charToAF χ₃ (p^l):=hr
        _ = ∑ l ∈ Finset.range (k+1),∑ i∈Finset.range (k-l+1),
              ∑ j∈Finset.range (k-l+1-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l :=
              Finset.sum_congr rfl fun l _ => by
                rw [hstep2,hval,Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [h3]
    have hcube:∀ f:ℕ → ℕ → ℕ → ℂ,
        (∑ x∈Finset.range (k+1),∑ y∈Finset.range (k+1-x),
          ∑ z∈Finset.range (k+1-x-y),f x y z) =
        ∑ q ∈ ((Finset.range (k+1) ×ˢ Finset.range (k+1)) ×ˢ Finset.range (k+1)).filter
          (fun q => q.1.1+q.1.2+q.2 ≤ k),f q.1.1 q.1.2 q.2:=by
      intro f
      rw [Finset.sum_filter,Finset.sum_product,Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [← Finset.sum_subset (show Finset.range (k+1-x) ⊆ Finset.range (k+1) by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_range] at hy
        rw [← Finset.sum_subset (show Finset.range (k+1-x-y) ⊆ Finset.range (k+1) by
          intro z hz; rw [Finset.mem_range] at hz ⊢; omega)]
        · refine Finset.sum_congr rfl fun z hz => by rw [Finset.mem_range] at hz; dsimp only; rw [if_pos (by omega)]
        · intro z hz hnz; rw [Finset.mem_range] at hz hnz; dsimp only; rw [if_neg (by omega)]
      · intro y hy hny; rw [Finset.mem_range] at hy hny
        exact Finset.sum_eq_zero fun z _ => by dsimp only; rw [if_neg (by omega)]
    have hlhs_eq:(∑ l∈Finset.range (k+1),∑ i∈Finset.range (k-l+1),
        ∑ j∈Finset.range (k-l+1-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l) =
        ∑ l ∈ Finset.range (k+1),∑ i∈Finset.range (k+1-l),
          ∑ j∈Finset.range (k+1-l-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l:=by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [show k-l+1=k+1-l by omega]
    rw [hlhs_eq,hcube,hcube]
    refine Finset.sum_bij (fun q _ => ((q.1.2,q.2),q.1.1)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨⟨l₁,i₁⟩,j₁⟩; rcases q₂ with ⟨⟨l₂,i₂⟩,j₂⟩
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨rfl,rfl⟩,rfl⟩:=heq; rfl
    · intro q hq; simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
      exact ⟨((q.2,q.1.1),q.1.2),by simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega,rfl⟩
    · intro _ _; rfl
  rw [hconv_val,estChi3_prime χ₁ χ₂ hp]
  obtain ⟨hi1,hr1⟩:=real_char_im_eq_zero hχ₁₂ p
  obtain ⟨hi2,hr2⟩:=real_char_im_eq_zero hχ₂₂ p
  have hc1:χ₁ p=((χ₁ p).re:ℂ):=Complex.ext rfl (by simpa using hi1)
  have hc2:χ₂ p=((χ₂ p).re:ℂ):=Complex.ext rfl (by simpa using hi2)
  rw [hc1,hc2]
  have hcast:(∑ i∈Finset.range (k+1),∑ j∈Finset.range (k+1-i),
      ∑ l ∈ Finset.range (k+1-i-j),
        (((χ₁ p).re:ℂ)^i*((χ₂ p).re:ℂ)^j*(((χ₁ p).re:ℂ)*((χ₂ p).re:ℂ))^l)) =
      (((∑ i∈Finset.range (k+1),∑ j∈Finset.range (k+1-i),
        ∑ l ∈ Finset.range (k+1-i-j),
          ((χ₁ p).re)^i*((χ₂ p).re)^j*(((χ₁ p).re)*((χ₂ p).re))^l:ℝ)):ℂ):=by
    push_cast; rfl
  rw [hcast,Complex.zero_le_real]
  exact conv4_prime_pow_nonneg _ _ hr1 hr2 k
private lemma estermann_conv_props {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
    (hχ₁₂:χ₁^2=1) (hχ₂₂:χ₂^2=1) :
    estConv χ₁ χ₂ 1=1∧(∀ n:ℕ,0 ≤ estConv χ₁ χ₂ n) ∧
      (∀ z : ℂ,1 < z.re →
        LSeries (estConv χ₁ χ₂ ·) z=riemannZeta z*DirichletCharacter.LFunction χ₁ z *
          DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction (estChi3 χ₁ χ₂) z) ∧
      LSeries.abscissaOfAbsConv (estConv χ₁ χ₂ ·) ≤ 1:=by
  have:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let χ₃:=estChi3 χ₁ χ₂
  let a:=estConv χ₁ χ₂
  have ha_mult:a.IsMultiplicative:=estConv_isMultiplicative χ₁ χ₂
  have ha1:a 1=1:=ha_mult.1
  have ha_nonneg:∀ n:ℕ,0 ≤ a n:=by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a]
    · rw [ha_mult.multiplicative_factorization a hn0]
      exact Finset.prod_nonneg fun p hp =>
        estConv_prime_pow_nonneg χ₁ χ₂ hχ₁₂ hχ₂₂
          (Nat.prime_of_mem_primeFactors (by simpa using hp)) (n.factorization p)
  have hLa_eq:∀ z:ℂ,1 < z.re →
      LSeries (a ·) z=riemannZeta z*DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z:=by
    intro z hz
    have hsζ:=zetaAF_LSeriesSummable hz
    have hs1:=charToAF_LSeriesSummable χ₁ hz
    have hs2:=charToAF_LSeriesSummable χ₂ hz
    have hs3:=charToAF_LSeriesSummable χ₃ hz
    have hmul1:=ArithmeticFunction.LSeriesSummable_mul hsζ hs1
    have hmul2:=ArithmeticFunction.LSeriesSummable_mul hmul1 hs2
    have h1:LSeries (a ·) z =
        LSeries (fun n => (ArithmeticFunction.zeta:ArithmeticFunction ℂ) n) z *
        LSeries (fun n => charToAF χ₁ n) z *
        LSeries (fun n => charToAF χ₂ n) z *
        LSeries (fun n => charToAF χ₃ n) z:=by
      dsimp only [a,estConv]
      rw [ArithmeticFunction.LSeries_mul' hmul2 hs3,ArithmeticFunction.LSeries_mul' hmul1 hs2,
        ArithmeticFunction.LSeries_mul' hsζ hs1]
    rw [h1,zetaAF_LSeries_eq hz,charToAF_LSeries_eq,charToAF_LSeries_eq,charToAF_LSeries_eq,
      DirichletCharacter.LFunction_eq_LSeries χ₁ hz,DirichletCharacter.LFunction_eq_LSeries χ₂ hz,
      DirichletCharacter.LFunction_eq_LSeries χ₃ hz]
  have habs_le:LSeries.abscissaOfAbsConv (a ·) ≤ 1:=by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    have hz:1 < (x:ℂ).re:=by simpa using hx
    exact ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz) (charToAF_LSeriesSummable χ₁ hz))
        (charToAF_LSeriesSummable χ₂ hz))
      (charToAF_LSeriesSummable χ₃ hz)
  exact ⟨ha1,ha_nonneg,hLa_eq,habs_le⟩
set_option maxHeartbeats 600000 in
theorem estermann_ineq :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
        (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
        (hχ₁:χ₁ ≠ 1) (hχ₂:χ₂ ≠ 1) (hχ₁₂:χ₁^2=1) (hχ₂₂:χ₂^2=1),
        letI:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
        let χ₃:DirichletCharacter ℂ (q₁*q₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
        χ₃ ≠ 1 →
        ∀ β : ℝ,(7/8:ℝ) ≤ β → β < 1 →
          let lam:ℝ:=(DirichletCharacter.LFunction χ₁ 1 *
            DirichletCharacter.LFunction χ₂ 1*DirichletCharacter.LFunction χ₃ 1).re
          let Fβ:ℝ:=(riemannZeta (β:ℂ)*DirichletCharacter.LFunction χ₁ (β:ℂ) *
            DirichletCharacter.LFunction χ₂ (β:ℂ)*DirichletCharacter.LFunction χ₃ (β:ℂ)).re
          ∀ M : ℕ,1 ≤ M →
            1 - lam*((2-β)^M)/(1-β) -
              4*C₁*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M) ≤ Fβ:=by
  obtain ⟨C₀,hC₀ge,hC₀⟩:=exists_zeta_sphere_bound
  refine ⟨1331*C₀+54,by linarith,?_⟩
  intro q₁ q₂ _ _ χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ χ₃ hχ₃ β hβl hβu lam Fβ M hM1
  have:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hχ₃₂:χ₃^2=1:=by
    dsimp only [χ₃]
    rw [mul_pow,← map_pow,← map_pow,hχ₁₂,hχ₂₂,map_one,map_one,one_mul]
  let a:ArithmeticFunction ℂ:=estConv χ₁ χ₂
  obtain ⟨ha1,ha_nonneg,hLa_eq,habs_le⟩:=estermann_conv_props χ₁ χ₂ hχ₁₂ hχ₂₂
  let H:ℂ → ℂ:=fun z => zetaTimesSubOne z*DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z
  have hHdiff:Differentiable ℂ H :=
    ((differentiable_zetaTimesSubOne.mul (DirichletCharacter.differentiable_LFunction hχ₁)).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hχ₃)
  let lamC:ℂ:=DirichletCharacter.LFunction χ₁ 1 *
    DirichletCharacter.LFunction χ₂ 1*DirichletCharacter.LFunction χ₃ 1
  have hH1:H 1=lamC:=by simp [H,lamC,zetaTimesSubOne_one]
  let G:ℂ → ℂ:=dslope H 1
  have hGdiff:Differentiable ℂ G:=by
    have hOn:=(Complex.differentiableOn_dslope (c:=(1:ℂ)) (s:=Set.univ) Filter.univ_mem).mpr
      hHdiff.differentiableOn
    exact differentiableOn_univ.mp hOn
  have hG_ne:∀ z:ℂ,z ≠ 1 →
      G z = riemannZeta z*DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z-lamC/(z-1):=by
    intro z hz
    dsimp only [G]
    rw [dslope_of_ne _ hz,slope_def_field,hH1]
    dsimp only [H]
    rw [zetaTimesSubOne_ne_one hz]
    have hsub:z-1 ≠ 0:=sub_ne_zero.mpr hz
    field_simp
  have hlam_im:lamC.im=0:=by
    have h1:=LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
    have h2:=LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
    have h3:=LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
    simp only [lamC,ofReal_one] at h1 h2 h3 ⊢
    simp [Complex.mul_im,h1,h2,h3]
  have hlam_eq:lamC=(lam:ℂ):=Complex.ext rfl (by simpa using hlam_im)
  have hG_sphere:∀ z∈Metric.sphere (2:ℂ) (3/2:ℝ),
      ‖G z‖ ≤ (1331*C₀+54)*((q₁*q₂:ℝ)^2):=by
    intro z hz
    have hdist:‖z-2‖ = 3/2:=by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    have hzre:(1/2:ℝ) ≤ z.re:=by
      have:|z.re-2| ≤ 3/2:=by
        have:=Complex.abs_re_le_norm (z-2)
        simpa [hdist] using this
      linarith [(abs_le.mp this).1]
    have hznorm:‖z‖ ≤ 7/2:=by
      calc ‖z‖ = ‖(z-2)+2‖:=by ring_nf
        _ ≤ ‖z-2‖ + ‖(2:ℂ)‖:=norm_add_le _ _
        _ = 3/2+2:=by rw [hdist]; norm_num
        _ = 7/2:=by norm_num
    have hz1norm:(1/2:ℝ) ≤ ‖z-1‖:=by
      have htri:‖z-2‖ ≤ ‖z-1‖ + ‖(-1:ℂ)‖:=by
        have:z-2=(z-1)+(-1):=by ring
        rw [this]; exact norm_add_le _ _
      rw [hdist,norm_neg,norm_one] at htri
      linarith
    have hz1:z ≠ 1:=by
      intro h; rw [h,sub_self,norm_zero] at hz1norm; linarith
    rw [hG_ne z hz1]
    have hbζ:‖riemannZeta z‖ ≤ C₀:=hC₀ z hz
    have hb1:‖DirichletCharacter.LFunction χ₁ z‖ ≤ 11*(q₁:ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₁ hχ₁ hzre).trans (by nlinarith [show (0:ℝ) ≤ q₁ by positivity])
    have hb2:‖DirichletCharacter.LFunction χ₂ z‖ ≤ 11*(q₂:ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₂ hχ₂ hzre).trans (by nlinarith [show (0:ℝ) ≤ q₂ by positivity])
    have hb3:‖DirichletCharacter.LFunction χ₃ z‖ ≤ 11*((q₁*q₂:ℕ):ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₃ hχ₃ hzre).trans (by nlinarith [show (0:ℝ) ≤ (q₁*q₂:ℕ) by positivity])
    have hbl1:‖DirichletCharacter.LFunction χ₁ 1‖ ≤ 3*(q₁:ℝ):=by
      simpa using norm_LFunction_le_of_re_ge_half χ₁ hχ₁ (s:=1) (by norm_num)
    have hbl2:‖DirichletCharacter.LFunction χ₂ 1‖ ≤ 3*(q₂:ℝ):=by
      simpa using norm_LFunction_le_of_re_ge_half χ₂ hχ₂ (s:=1) (by norm_num)
    have hbl3:‖DirichletCharacter.LFunction χ₃ 1‖ ≤ 3*((q₁*q₂:ℕ):ℝ):=by
      simpa using norm_LFunction_le_of_re_ge_half χ₃ hχ₃ (s:=1) (by norm_num)
    have hF:‖riemannZeta z*DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z‖ ≤
        1331*C₀*((q₁*q₂:ℝ)^2):=by
      rw [norm_mul,norm_mul,norm_mul]
      push_cast at hb3
      have h12:‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ ≤ C₀*(11*q₁) :=
        mul_le_mul hbζ hb1 (norm_nonneg _) (by positivity)
      have h123:‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ ≤ C₀*(11*q₁)*(11*q₂) :=
        mul_le_mul h12 hb2 (norm_nonneg _) (by positivity)
      have h1234:‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction χ₃ z‖ ≤
          C₀*(11*q₁)*(11*q₂)*(11*(q₁*q₂)) :=
        mul_le_mul h123 hb3 (norm_nonneg _) (by positivity)
      linarith
    have hL:‖lamC/(z-1)‖ ≤ 54*((q₁*q₂:ℝ)^2):=by
      rw [norm_div]
      have hlam_b:‖lamC‖ ≤ 27*((q₁*q₂:ℝ)^2):=by
        dsimp only [lamC]; rw [norm_mul,norm_mul]; push_cast at hbl3
        have h12:=mul_le_mul hbl1 hbl2 (norm_nonneg _) (by positivity)
        have h123:=mul_le_mul h12 hbl3 (norm_nonneg _) (by positivity)
        linarith
      calc ‖lamC‖ / ‖z-1‖ ≤ (27*((q₁*q₂:ℝ)^2))/(1/2) :=
            div_le_div₀ (by positivity) hlam_b (by norm_num) hz1norm
        _ = 54*((q₁*q₂:ℝ)^2):=by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hTaylor:=Complex.hasSum_taylorSeries_of_entire hGdiff 2 (β:ℂ)
  have hEqGt1:Set.EqOn G (fun z => LSeries (a ·) z-lamC*(z-1)⁻¹) {z:ℂ | 1 < z.re}:=by
    intro z hz
    have hz1:z ≠ 1:=by intro h; rw [h] at hz; simp at hz
    rw [hG_ne z hz1]
    exact congrArg (· - lamC*(z-1)⁻¹) (hLa_eq z hz).symm |>.trans (by ring) |> fun h => by
      rw [div_eq_mul_inv]; exact h
  have hOpenGt1:IsOpen {z:ℂ | 1 < z.re}:=isOpen_lt continuous_const Complex.continuous_re
  have h2mem:(2:ℂ) ∈ {z:ℂ | 1 < z.re}:=by simp
  have hinv_deriv:∀ m:ℕ,iteratedDeriv m (fun z:ℂ => lamC*(z-1)⁻¹) (2:ℂ) =
      lamC*((-1:ℂ)^m*(m.factorial:ℂ)):=by
    have hgen:∀ m:ℕ,∀ z:ℂ,z ≠ 1 →
        iteratedDeriv m (fun w:ℂ => lamC*(w-1)⁻¹) z =
          lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(z-1)^(-(m+1:ℤ))):=by
      intro m
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev:iteratedDeriv m (fun w:ℂ => lamC*(w-1)⁻¹) =ᶠ[𝓝 z]
            fun w => lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(w-1)^(-(m+1:ℤ))):=by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          exact ih w hw
        rw [hev.deriv_eq]
        have hd:HasDerivAt (fun w:ℂ => lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(w-1)^(-(m+1:ℤ))))
            (lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(((-(m+1:ℤ):ℤ):ℂ)*(z-1)^(-(m+1:ℤ)-1)))) z:=by
          refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
          have hsub:HasDerivAt (fun w:ℂ => w-1) 1 z :=
            (hasDerivAt_id z).sub_const 1
          have hzpow:=hasDerivAt_zpow (-(m+1:ℤ)) (z-1) (Or.inl (sub_ne_zero.mpr hz))
          have hcomp:=hzpow.comp z hsub
          simpa only [Function.comp_def,mul_one] using hcomp
        rw [hd.deriv]
        have hexp:(-(m+1:ℤ)-1:ℤ) = -((m+1:ℕ)+1:ℤ):=by omega
        rw [hexp,Nat.factorial_succ]
        push_cast
        ring
    intro m
    have h:=hgen m 2 (by norm_num)
    rw [show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] at h
    exact h
  have hderivG : ∀ m:ℕ,
      iteratedDeriv m G 2 =
        iteratedDeriv m (LSeries (a ·)) 2-lamC*((-1:ℂ)^m*(m.factorial:ℂ)):=by
    intro m
    rw [hEqGt1.iteratedDeriv_of_isOpen hOpenGt1 m h2mem]
    have hAn1:AnalyticAt ℂ (LSeries (a ·)) 2:=by
      have hdiff:DifferentiableOn ℂ (LSeries (a ·)) {z:ℂ | 1 < z.re}:=by
        have hEqRhs:Set.EqOn (LSeries (a ·))
            (fun z => riemannZeta z*DirichletCharacter.LFunction χ₁ z *
              DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z)
            {z:ℂ | 1 < z.re}:=fun z hz => hLa_eq z hz
        refine DifferentiableOn.congr ?_ hEqRhs
        intro z hz
        have hz1:z ≠ 1:=by intro h; rw [h] at hz; simp at hz
        exact ((((differentiableAt_riemannZeta hz1).mul
          (DirichletCharacter.differentiable_LFunction hχ₁ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₂ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₃ z)).differentiableWithinAt
      exact hdiff.analyticAt (hOpenGt1.mem_nhds h2mem)
    have hinvAn:AnalyticAt ℂ (fun z:ℂ => (z-1)⁻¹) 2 :=
      (analyticAt_id.sub analyticAt_const).inv (by norm_num)
    have hAn2:AnalyticAt ℂ (fun z:ℂ => lamC*(z-1)⁻¹) 2 :=
      analyticAt_const.mul hinvAn
    change iteratedDeriv m ((LSeries (a ·))-(fun z => lamC*(z-1)⁻¹)) 2 = _
    rw [iteratedDeriv_sub (hAn1.contDiffAt.of_le le_top) (hAn2.contDiffAt.of_le le_top),
      hinv_deriv m]
  let c:ℕ → ℂ:=fun m => (m.factorial:ℂ)⁻¹ * ((β:ℂ)-2)^m*iteratedDeriv m G 2
  have hTaylor':HasSum c (G (β:ℂ)) :=
    hTaylor.congr_fun fun m => by simp [c,smul_eq_mul,mul_assoc]
  have hsplit:G (β:ℂ)=(∑ m∈Finset.range M,c m) + ∑' m:ℕ,c (m+M) :=
    hTaylor'.tsum_eq.symm.trans (hTaylor'.summable.sum_add_tsum_nat_add M).symm
  have hhead_re:∀ m:ℕ,(c m).re =
      (((m.factorial:ℝ)⁻¹ * ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re)-lam) *
        (2-β)^m:=by
    intro m
    dsimp only [c]
    rw [hderivG m]
    have hneg:((β:ℂ)-2)^m=(-1:ℂ)^m*((2-β:ℝ):ℂ)^m:=by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hfact_ne:(m.factorial:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrew:(m.factorial:ℂ)⁻¹ * ((β:ℂ)-2)^m *
        (iteratedDeriv m (LSeries (a ·)) 2-lamC*((-1:ℂ)^m*(m.factorial:ℂ))) =
        ((m.factorial:ℂ)⁻¹ * ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2)-lamC) *
          ((2-β:ℝ):ℂ)^m:=by
      rw [hneg]
      have hsq:(-1:ℂ)^m*(-1:ℂ)^m=1:=by rw [← mul_pow]; norm_num
      field_simp
      linear_combination -lamC*(m.factorial:ℂ)*((2-β:ℝ):ℂ)^m*hsq
    rw [hrew,← ofReal_pow,mul_re,ofReal_im,mul_zero,sub_zero,sub_re,← ofReal_natCast,
      ← ofReal_inv,mul_re,ofReal_im,zero_mul,sub_zero,hlam_eq,ofReal_re,ofReal_re,ofReal_re]
  have hb_nonneg:∀ m:ℕ,0 ≤ ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re:=by
    intro m
    have hlt2:(1:EReal) < ((2:ℝ):EReal):=by
      change ((1:ℝ):EReal) < ((2:ℝ):EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have h:=LSeries.iteratedDeriv_alternating ha_nonneg (x:=(2:ℝ))
      (lt_of_le_of_lt habs_le hlt2) m
    have h2c:((2:ℝ):ℂ)=2:=by norm_num
    rw [h2c] at h
    exact (Complex.le_def.mp h).1
  have hb0_ge_one:1 ≤ (LSeries (a ·) 2).re:=by
    have hsum:Summable (LSeries.term (a ·) 2):=by
      have hz2:1 < (2:ℂ).re:=by norm_num
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul
          (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz2) (charToAF_LSeriesSummable χ₁ hz2))
          (charToAF_LSeriesSummable χ₂ hz2))
        (charToAF_LSeriesSummable χ₃ hz2)
    have hsum_re:Summable (fun n:ℕ => (LSeries.term (a ·) 2 n).re) :=
      Complex.reCLM.summable hsum
    rw [LSeries,Complex.re_tsum hsum]
    have h1:(LSeries.term (a ·) 2 1).re=1:=by
      rw [LSeries.term_of_ne_zero one_ne_zero,ha1]; simp
    have hnn:∀ n:ℕ,0 ≤ (LSeries.term (a ·) 2 n).re:=fun n =>
      (Complex.le_def.mp (LSeries.term_nonneg (ha_nonneg n) 2)).1
    have:=hsum_re.le_tsum 1 (fun n _ => hnn n)
    linarith
  have hhead_ge:1-lam*((2-β)^M-1)/(1-β) ≤ (∑ m∈Finset.range M,c m).re:=by
    rw [Complex.re_sum]
    simp_rw [hhead_re]
    have hsplit_sum:∑ m∈Finset.range M,
        ((m.factorial:ℝ)⁻¹ * ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re-lam) *
          (2-β)^m =
        (∑ m∈Finset.range M,(m.factorial:ℝ)⁻¹ *
          ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re*(2-β)^m) -
        lam*(∑ m∈Finset.range M,(2-β)^m):=by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit_sum]
    have hgeom:∑ m∈Finset.range M,(2-β)^m=((2-β)^M-1)/(1-β):=by
      have hne:(2-β:ℝ) ≠ 1:=by linarith
      rw [geom_sum_eq hne]
      congr 1; ring
    rw [hgeom]
    have hfirst_ge:(if M=0 then 0 else 1) ≤ ∑ m∈Finset.range M,(m.factorial:ℝ)⁻¹ *
        ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re*(2-β)^m:=by
      cases M with
      | zero => simp
      | succ M =>
        simp only [Nat.succ_ne_zero,↓reduceIte]
        rw [Finset.sum_range_succ']
        have hrest:0 ≤ ∑ k∈Finset.range M,((k+1).factorial:ℝ)⁻¹ *
            ((-1:ℂ)^(k+1)*iteratedDeriv (k+1) (LSeries (a ·)) 2).re*(2-β)^(k+1) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hb_nonneg _))
            (pow_nonneg (by linarith) _)
        simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_mul,mul_one,
          iteratedDeriv_zero]
        linarith
    cases M with
    | zero => omega
    | succ M =>
      simp only [Nat.succ_ne_zero,↓reduceIte] at hfirst_ge
      rw [← mul_div_assoc]; linarith
  have htail_le:‖∑' m:ℕ,c (m+M)‖ ≤ 4*(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M):=by
    have hcoeff:∀ m:ℕ,‖c m‖ ≤ (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^m):=by
      intro m
      dsimp only [c]
      rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
      have hcauchy:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by norm_num:(0:ℝ) < 3/2) hGdiff.diffContOnCl hG_sphere
      have hβ2:‖(β:ℂ)-2‖ ≤ 9/8:=by
        rw [show (β:ℂ)-2=((β-2:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,
          Real.norm_eq_abs,abs_of_neg (by linarith)]
        linarith
      have hfac_pos:(0:ℝ) < (m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
      calc (m.factorial:ℝ)⁻¹ * ‖(β:ℂ)-2‖^m * ‖iteratedDeriv m G 2‖
          ≤ (m.factorial:ℝ)⁻¹ * (9/8:ℝ)^m *
            ((m.factorial:ℝ)*((1331*C₀+54)*((q₁*q₂:ℝ)^2))/(3/2:ℝ)^m):=by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ2 m) (by positivity))
                hcauchy (norm_nonneg _) (by positivity)
        _ = (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^m):=by
              have hdiv:(9/8:ℝ)^m/(3/2:ℝ)^m=(3/4:ℝ)^m:=by
                rw [← div_pow]; norm_num
              have hne:(m.factorial:ℝ) ≠ 0:=hfac_pos.ne'
              calc (m.factorial:ℝ)⁻¹ * (9/8:ℝ)^m *
                    ((m.factorial:ℝ)*((1331*C₀+54)*((q₁*q₂:ℝ)^2))/(3/2:ℝ)^m)
                  = ((m.factorial:ℝ)⁻¹ * (m.factorial:ℝ)) *
                    ((1331*C₀+54)*((q₁*q₂:ℝ)^2)) *
                    ((9/8:ℝ)^m/(3/2:ℝ)^m):=by ring
                _ = (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^m):=by
                    rw [inv_mul_cancel₀ hne,one_mul,hdiv]
    have hshift:Summable (fun m:ℕ => c (m+M)):=(summable_nat_add_iff M).mpr hTaylor'.summable
    have hgeom_sum:Summable (fun m:ℕ => (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^(m+M))):=by
      have h1:Summable (fun m:ℕ => (3/4:ℝ)^m):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2:=(summable_nat_add_iff M).mpr h1
      exact h2.mul_left _
    calc ‖∑' m:ℕ,c (m+M)‖
        ≤ ∑' m:ℕ,‖c (m+M)‖:=norm_tsum_le_tsum_norm hshift.norm
      _ ≤ ∑' m:ℕ,(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^(m+M)) :=
          hshift.norm.tsum_le_tsum (fun m => hcoeff (m+M)) hgeom_sum
      _ = (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M * ∑' m:ℕ,(3/4:ℝ)^m):=by
          simp_rw [pow_add,mul_comm ((3/4:ℝ)^_:ℝ) ((3/4:ℝ)^M),← mul_assoc,tsum_mul_left]
      _ = 4*(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M):=by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hGβ_re:(G (β:ℂ)).re=Fβ+lam/(1-β):=by
    have hβne:(β:ℂ) ≠ 1:=by exact_mod_cast hβu.ne
    rw [hG_ne (β:ℂ) hβne,sub_re,hlam_eq]
    have hdiv:((lam:ℂ)/((β:ℂ)-1)).re = -(lam/(1-β)):=by
      rw [show (β:ℂ)-1=((β-1:ℝ):ℂ) by push_cast; rfl,← ofReal_div,ofReal_re]
      have:β-1 = -(1-β):=by ring
      rw [this,div_neg]
    dsimp only [Fβ]; linarith
  have hre_split:(G (β:ℂ)).re=(∑ m∈Finset.range M,c m).re+(∑' m:ℕ,c (m+M)).re:=by
    rw [hsplit,add_re]
  have htail_re:-(4*(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M)) ≤
      (∑' m:ℕ,c (m+M)).re:=by
    have:=(abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le)).1
    linarith
  have hcancel:lam*((2-β)^M-1)/(1-β)+lam/(1-β)=lam*(2-β)^M/(1-β):=by
    have h1β:(1-β:ℝ) ≠ 0:=by linarith
    field_simp; ring
  linarith
lemma exists_legendreSym_eq_neg_one (p:ℕ) [Fact p.Prime] (hp2:p ≠ 2) :
    ∃ r:ℕ,legendreSym p (r:ℤ) = -1∧Nat.Coprime r p:=by
  have hp:p.Prime:=Fact.out
  obtain ⟨u,hu⟩:=FiniteField.exists_nonsquare (F:=ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hu0:u ≠ 0:=by
    intro h; subst h; exact hu ⟨0,by simp⟩
  have hleg:legendreSym p (u.val:ℤ) = -1:=by
    have h1:(legendreSym p (u.val:ℤ)) = -1:=by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu
    exact h1
  have hcop:Nat.Coprime u.val p:=by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hu0
  exact ⟨u.val,hleg,hcop⟩
def jacobiChar (d:ℕ) (hd:1 < d):DirichletCharacter ℂ d where
  toFun x:=(jacobiSym (x.val:ℤ) d:ℂ)
  map_one':=by
    have:Fact (1 < d):=⟨hd⟩
    simp [ZMod.val_one,jacobiSym.one_left]
  map_mul' x y:=by
    have:NeZero d:=⟨by omega⟩
    have hmod:(((x*y).val:ℤ)) % (d:ℤ)=((x.val:ℤ)*(y.val:ℤ)) % (d:ℤ):=by
      rw [ZMod.val_mul]
      push_cast
      rw [Int.emod_emod]
    rw [jacobiSym.mod_left' hmod,jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' x hx:=by
    have:NeZero d:=⟨by omega⟩
    have hnc:Nat.gcd x.val d ≠ 1:=by
      intro h; exact hx ((ZMod.isUnit_iff_coprime x.val d).mpr h |> fun h' => by simpa [ZMod.natCast_zmod_val] using h')
    have hgcd:((x.val:ℤ)).gcd d ≠ 1:=by
      rwa [Int.gcd_natCast_natCast]
    have h0:jacobiSym (x.val:ℤ) d=0:=jacobiSym.eq_zero_iff_not_coprime.mpr hgcd
    rw [h0,Int.cast_zero]
lemma jacobiChar_apply_nat (d:ℕ) (hd:1 < d) (n:ℕ) :
    jacobiChar d hd (n:ZMod d)=(jacobiSym (n:ℤ) d:ℂ):=by
  have:NeZero d:=⟨by omega⟩
  change (jacobiSym ((n:ZMod d).val:ℤ) d:ℂ) = _
  have hmod:((n % d:ℕ):ℤ)=(n:ℤ) % (d:ℤ):=by omega
  rw [ZMod.val_natCast,hmod,← jacobiSym.mod_left]
lemma jacobiChar_sq_eq_one (d:ℕ) (hd:1 < d):jacobiChar d hd^2=1:=by
  have:NeZero d:=⟨by omega⟩
  ext x
  rw [MulChar.pow_apply' _ (by norm_num:(2:ℕ) ≠ 0),MulChar.one_apply x.isUnit]
  have hcop:Nat.Coprime (x:ZMod d).val d:=by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]; exact x.isUnit
  have hsq:jacobiSym ((x:ZMod d).val:ℤ) d^2=1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop)
  change ((jacobiSym ((x:ZMod d).val:ℤ) d:ℂ)^2)=1
  exact_mod_cast hsq
lemma jacobiChar_prod_ne_one {q₁ d₂:ℕ} [NeZero q₁] (hd₂_sf:Squarefree d₂)
    (hd₂_odd:Odd d₂) (hd₂_gt:q₁ < d₂) (χ₁:DirichletCharacter ℂ q₁) :
    let hd₂:1 < d₂:=by have:=NeZero.pos q₁; omega
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) (jacobiChar d₂ hd₂) ≠ 1:=by
  intro hd₂ hEq
  have hq₁pos:0 < q₁:=NeZero.pos q₁
  have hd₂pos:0 < d₂:=by omega
  have hndvd:¬ d₂∣q₁:=fun h => by have:=Nat.le_of_dvd hq₁pos h; omega
  have hex_p:∃ p:ℕ,p.Prime∧p∣d₂ ∧ ¬ p∣q₁:=by
    by_contra hall
    push Not at hall
    have hprod:d₂ = ∏ p∈d₂.primeFactors,p:=(Nat.prod_primeFactors_of_squarefree hd₂_sf).symm
    have hdvd:d₂∣q₁:=by
      rw [hprod]
      refine Finset.prod_primes_dvd q₁ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)) ?_
      intro p hp
      exact hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact hndvd hdvd
  obtain ⟨p,hp,hpd₂,hnpq₁⟩:=hex_p
  have:Fact p.Prime:=⟨hp⟩
  have hp2:p ≠ 2:=by
    intro h; subst h; obtain ⟨k,hk⟩:=hpd₂; obtain ⟨m,hm⟩:=hd₂_odd; omega
  obtain ⟨d',hd'⟩:=hpd₂
  have hnpd':¬ p∣d':=by
    intro h
    have hsq:p*p∣d₂:=by rw [hd']; exact mul_dvd_mul_left p h
    exact hp.not_isUnit (hd₂_sf p hsq)
  have hcop_rest:Nat.Coprime p (q₁*d') :=
    (hp.coprime_iff_not_dvd.mpr hnpq₁).mul_right (hp.coprime_iff_not_dvd.mpr hnpd')
  obtain ⟨r,hleg,hrcop⟩:=exists_legendreSym_eq_neg_one p hp2
  let crt:=Nat.chineseRemainder hcop_rest r 1
  set m:ℕ:=crt.1
  have hm_p:m ≡ r [MOD p]:=crt.2.1
  have hm_rest:m ≡ 1 [MOD q₁*d']:=crt.2.2
  have hm_q1:m ≡ 1 [MOD q₁]:=hm_rest.of_dvd (dvd_mul_right q₁ d')
  have hm_d':m ≡ 1 [MOD d']:=hm_rest.of_dvd (dvd_mul_left d' q₁)
  have hm_cop_p:Nat.Coprime m p:=by
    rw [Nat.Coprime,Nat.ModEq.gcd_eq hm_p]; exact hrcop
  have hm_cop_rest:Nat.Coprime m (q₁*d'):=by
    rw [Nat.Coprime,Nat.ModEq.gcd_eq hm_rest]; simp
  have hm_cop_all:Nat.Coprime m (q₁*d₂):=by
    rw [hd',show q₁*(p*d')=p*(q₁*d') by ring]
    exact hm_cop_p.mul_right hm_cop_rest
  have hunit:IsUnit ((m:ℕ):ZMod (q₁*d₂)) :=
    (ZMod.isUnit_iff_coprime m (q₁*d₂)).mpr hm_cop_all
  have heval:=congrFun (congrArg DFunLike.coe hEq) ((m:ℕ):ZMod (q₁*d₂))
  have hmeq:((m:ℕ):ZMod (q₁*d₂))=(hunit.unit:ZMod (q₁*d₂)):=hunit.unit_spec.symm
  rw [MulChar.mul_apply,MulChar.one_apply hunit,hmeq,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ d₂) hunit.unit,
    DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d₂ hd₂) (dvd_mul_left d₂ q₁) hunit.unit,
    ← hmeq] at heval
  have hcast1:(ZMod.cast (m:ZMod (q₁*d₂)):ZMod q₁)=(1:ZMod q₁):=by
    rw [ZMod.cast_natCast (dvd_mul_right q₁ d₂),← Nat.cast_one,ZMod.natCast_eq_natCast_iff]
    exact hm_q1
  have hcast2:(ZMod.cast (m:ZMod (q₁*d₂)):ZMod d₂)=(m:ZMod d₂) :=
    ZMod.cast_natCast (dvd_mul_left d₂ q₁) m
  rw [hcast1,hcast2,map_one,one_mul,jacobiChar_apply_nat] at heval
  have hjac:jacobiSym (m:ℤ) d₂ = -1:=by
    have:NeZero p:=⟨hp.ne_zero⟩
    have hd'ne:d' ≠ 0:=by intro h; rw [h,mul_zero] at hd'; omega
    have:NeZero d':=⟨hd'ne⟩
    rw [hd',jacobiSym.mul_right]
    have hjp:jacobiSym (m:ℤ) p = -1:=by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      have hmod:((m:ℤ) % (p:ℤ))=((r:ℤ) % (p:ℤ)):=by
        exact_mod_cast hm_p
      rw [legendreSym.mod,hmod,← legendreSym.mod,hleg]
    have hjd':jacobiSym (m:ℤ) d'=1:=by
      have hmod:((m:ℤ) % (d':ℤ))=((1:ℤ) % (d':ℤ)):=by
        exact_mod_cast hm_d'
      rw [jacobiSym.mod_left' hmod,jacobiSym.one_left]
    rw [hjp,hjd']; ring
  rw [hjac] at heval
  norm_num at heval
lemma jacobiChar_ne_one {d:ℕ} (hd_sf:Squarefree d) (hd_odd:Odd d) (hd_gt:1 < d) :
    jacobiChar d hd_gt ≠ 1:=by
  have h:=jacobiChar_prod_ne_one (q₁:=1) hd_sf hd_odd hd_gt (1:DirichletCharacter ℂ 1)
  intro heq
  apply h
  simp [heq]
theorem tendsto_conv_one_char {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (hχ:χ ≠ 1) (hχ2:χ^2=1) :
    Tendsto (fun X:ℕ => (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re):=by
  have hpart_lim:Tendsto (fun N:ℕ => ∑ k∈Finset.Icc 1 N,(χ k).re/(k:ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re):=by
    have hL1:=LFunction_eq_abel_tsum χ hχ (s:=1) (by simp)
    have hsum:Summable (fun n:ℕ => (∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ)))):=by
      have htele:HasSum (fun n:ℕ => ((n+1:ℝ)⁻¹ - (n+2:ℝ)⁻¹)) 1:=by
        simpa using hasSum_inv_sub_inv_shift 0
      refine Summable.of_norm_bounded (htele.summable.mul_left (q:ℝ)) fun n => ?_
      rw [norm_mul]
      have h1:=norm_char_partialSum_le χ hχ (n+1)
      have h2:‖((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ))‖ =
          ((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹):=by
        rw [cpow_neg_one,cpow_neg_one,← ofReal_natCast,← ofReal_natCast,← ofReal_inv,
          ← ofReal_inv,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) (by push_cast; linarith)))]
        push_cast; rfl
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith)))
    have hlim_abel:Tendsto (fun N:ℕ => ∑ n∈Finset.range N,(∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)):=by
      rw [hL1]; exact hsum.hasSum.tendsto_sum_nat
    have hrem:Tendsto (fun N:ℕ => (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-(1:ℂ))))
        atTop (𝓝 0):=by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g:=fun N:ℕ => (q:ℝ)*(((N+1:ℕ):ℝ)⁻¹))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul,cpow_neg_one,norm_inv,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hinv:Tendsto (fun N:ℕ => ((N+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hinv.const_mul (q:ℝ)
    have hlimC:Tendsto (fun N:ℕ => ∑ k∈Finset.Icc 1 N,χ k*((k:ℂ)^(-(1:ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)):=by
      have hadd:=hlim_abel.add hrem
      rw [add_zero] at hadd
      refine hadd.congr fun N => ?_
      rw [abel_partial_sum χ 1 N]; ring
    have hlimR:=(Complex.continuous_re.tendsto _).comp hlimC
    refine hlimR.congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cpow_neg_one,← ofReal_natCast,← ofReal_inv,mul_re,ofReal_re,ofReal_im,mul_zero,
      sub_zero,div_eq_mul_inv]
  have hsqrt_lim:Tendsto (fun X:ℕ => ∑ k∈Finset.Icc 1 (Nat.sqrt X),(χ k).re/(k:ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re):=by
    refine hpart_lim.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b*b,fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr hn
  suffices hdiff:Tendsto (fun X:ℕ =>
      (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ) -
      ∑ k∈Finset.Icc 1 (Nat.sqrt X),(χ k).re/(k:ℝ)) atTop (𝓝 0) by
    have:=hsqrt_lim.add hdiff
    rw [add_zero] at this
    exact this.congr fun X => by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g:=fun X:ℕ => ((2*(q:ℝ)+1)*(Nat.sqrt X:ℝ))/(X:ℝ))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    set D:=Nat.sqrt X
    have hDX:D ≤ X:=Nat.sqrt_le_self X
    have hswap:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
        ∑ k∈Finset.Icc 1 X,((X/k:ℕ):ℝ)*(χ k).re:=by
      have h1:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
          ∑ p∈(Finset.Icc 1 X).sigma (fun n => n.divisors),(χ p.2).re :=
        Finset.sum_sigma' (Finset.Icc 1 X) (fun n => n.divisors) (fun _ k => (χ k).re)
      have h2:(∑ k∈Finset.Icc 1 X,((X/k:ℕ):ℝ)*(χ k).re) =
          ∑ q∈(Finset.Icc 1 X).sigma (fun k => Finset.Icc 1 (X/k)),(χ q.1).re:=by
        rw [← Finset.sum_sigma' (Finset.Icc 1 X) (fun k => Finset.Icc 1 (X/k)) (fun k _ => (χ k).re)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]
      rw [h1,h2]
      refine Finset.sum_bij (fun p _ => ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hn1,hnX⟩,⟨hdvd,hn0⟩⟩:=hp
        have hkpos:0 < p.2:=Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hkle:p.2 ≤ p.1:=Nat.le_of_dvd (by omega) hdvd
        exact ⟨⟨hkpos,le_trans hkle hnX⟩,
          ⟨Nat.div_pos hkle hkpos,Nat.div_le_div_right hnX⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at hp₁ hp₂
        rcases p₁ with ⟨n₁,k₁⟩; rcases p₂ with ⟨n₂,k₂⟩
        dsimp only at hp₁ hp₂
        simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
        obtain ⟨rfl,hdiv⟩:=heq
        have heq_n:n₁=n₂:=by
          rw [← Nat.mul_div_cancel' hp₁.2.1,← Nat.mul_div_cancel' hp₂.2.1,hdiv]
        subst heq_n; rfl
      · intro p hp
        simp only [Finset.mem_sigma,Finset.mem_Icc] at hp
        obtain ⟨⟨hk1,hkX⟩,⟨hm1,hmX⟩⟩:=hp
        have hmul_le:p.1*p.2 ≤ X:=by
          calc p.1*p.2 ≤ p.1*(X/p.1):=Nat.mul_le_mul_left p.1 hmX
            _ ≤ X:=Nat.mul_div_le X p.1
        refine ⟨⟨p.1*p.2,p.1⟩,?_,?_⟩
        · simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors]
          exact ⟨⟨by nlinarith,hmul_le⟩,dvd_mul_right _ _,by nlinarith⟩
        · have hdiv:p.1*p.2/p.1=p.2:=Nat.mul_div_cancel_left p.2 hk1
          rcases p with ⟨a,b⟩; dsimp only at hdiv ⊢; rw [hdiv]
      · intro _ _; rfl
    have hsplit_k:Finset.Icc 1 X=Finset.Icc 1 D ∪ Finset.Ioc D X:=by
      ext k; simp only [Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union]; omega
    have hdisj:Disjoint (Finset.Icc 1 D) (Finset.Ioc D X):=by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hswap,hsplit_k,Finset.sum_union hdisj]
    have hpart1:|∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re| ≤ (D:ℝ):=by
      calc |∑ k ∈ Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re|
          ≤ ∑ k∈Finset.Icc 1 D,|(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k∈Finset.Icc 1 D,(1:ℝ):=by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            rw [abs_mul]
            have hχ1:|(χ k).re| ≤ 1:=(Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
            have hfrac:|((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ)| ≤ 1:=by
              have hle:((X/k:ℕ):ℝ)*(k:ℝ) ≤ (X:ℝ):=by
                exact_mod_cast Nat.div_mul_le_self X k
              have hlt:(X:ℝ) < (((X/k:ℕ):ℝ)+1)*(k:ℝ):=by
                have:=Nat.lt_mul_div_succ X (by omega:0 < k)
                have:X < (X/k+1)*k:=by linarith [mul_comm k (X/k+1)]
                exact_mod_cast this
              have hkpos:(0:ℝ) < (k:ℝ):=by exact_mod_cast (by omega:0 < k)
              have hdiv_ge:((X/k:ℕ):ℝ) ≤ (X:ℝ)/(k:ℝ):=(le_div_iff₀ hkpos).mpr hle
              have hdiv_lt:(X:ℝ)/(k:ℝ) < ((X/k:ℕ):ℝ)+1:=(div_lt_iff₀ hkpos).mpr hlt
              rw [abs_le]
              constructor <;> linarith
            exact mul_le_one₀ hfrac (abs_nonneg _) hχ1
        _ = (D:ℝ):=by simp [Nat.card_Icc]
    have hpart2:|∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re| ≤ 2*(q:ℝ)*(D:ℝ):=by
      have hswap2:(∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re) =
          ∑ m∈Finset.Icc 1 D,∑ k∈Finset.Ioc D (X/m),(χ k).re:=by
        have hl:(∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re) =
            ∑ p∈(Finset.Ioc D X).sigma (fun k => Finset.Icc 1 (X/k)),(χ p.1).re:=by
          rw [← Finset.sum_sigma' (Finset.Ioc D X) (fun k => Finset.Icc 1 (X/k)) (fun k _ => (χ k).re)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]
        have hr:(∑ m∈Finset.Icc 1 D,∑ k∈Finset.Ioc D (X/m),(χ k).re) =
            ∑ p∈(Finset.Icc 1 D).sigma (fun m => Finset.Ioc D (X/m)),(χ p.2).re :=
          Finset.sum_sigma' (Finset.Icc 1 D) (fun m => Finset.Ioc D (X/m)) (fun _ k => (χ k).re)
        rw [hl,hr]
        refine Finset.sum_bij (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma,Finset.mem_Ioc,Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hkD,hkX⟩,⟨hm1,hmX⟩⟩:=hp
          have hkm:p.1*p.2 ≤ X:=(Nat.mul_le_mul_left p.1 hmX).trans (Nat.mul_div_le X p.1)
          have hDsq:X < (D+1)*(D+1):=Nat.lt_succ_sqrt X
          have hmD:p.2 ≤ D:=by nlinarith
          have hkXm:p.1 ≤ X/p.2:=(Nat.le_div_iff_mul_le (by omega)).mpr hkm
          exact ⟨⟨hm1,hmD⟩,⟨hkD,hkXm⟩⟩
        · intro p₁ _ p₂ _ heq
          rcases p₁ with ⟨k₁,m₁⟩; rcases p₂ with ⟨k₂,m₂⟩
          simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
          obtain ⟨rfl,rfl⟩:=heq; rfl
        · intro p hp
          simp only [Finset.mem_sigma,Finset.mem_Ioc,Finset.mem_Icc] at hp
          obtain ⟨⟨hm1,hmD⟩,⟨hkD,hkXm⟩⟩:=hp
          have hmk:p.2*p.1 ≤ X:=(Nat.mul_le_mul_right p.1 hkXm).trans (Nat.div_mul_le_self X p.1)
          have hkX:p.2 ≤ X:=by nlinarith
          have hmXk:p.1 ≤ X/p.2:=(Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          exact ⟨⟨p.2,p.1⟩,by simp only [Finset.mem_sigma,Finset.mem_Ioc,Finset.mem_Icc]; exact ⟨⟨hkD,hkX⟩,⟨hm1,hmXk⟩⟩,rfl⟩
        · intro _ _; rfl
      rw [hswap2]
      calc |∑ m ∈ Finset.Icc 1 D,∑ k∈Finset.Ioc D (X/m),(χ k).re|
          ≤ ∑ m∈Finset.Icc 1 D,|∑ k∈Finset.Ioc D (X/m),(χ k).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m∈Finset.Icc 1 D,(2*(q:ℝ)):=by
            refine Finset.sum_le_sum fun m _ => ?_
            by_cases hle:D ≤ X/m
            · have hdiff_sum:∑ k∈Finset.Ioc D (X/m),(χ k).re =
                  (∑ k∈Finset.Icc 1 (X/m),χ k - ∑ k∈Finset.Icc 1 D,χ k).re:=by
                rw [sub_re,Complex.re_sum,Complex.re_sum]
                have hun:Finset.Icc 1 (X/m)=Finset.Icc 1 D ∪ Finset.Ioc D (X/m):=by
                  ext k; simp only [Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union]; omega
                have hdj:Disjoint (Finset.Icc 1 D) (Finset.Ioc D (X/m)):=by
                  rw [Finset.disjoint_left]; intro k h1 h2
                  rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
                rw [hun,Finset.sum_union hdj]; ring
              rw [hdiff_sum]
              calc |(∑ k∈Finset.Icc 1 (X/m),χ k - ∑ k∈Finset.Icc 1 D,χ k).re|
                  ≤ ‖∑ k∈Finset.Icc 1 (X/m),χ k - ∑ k∈Finset.Icc 1 D,χ k‖ :=
                    Complex.abs_re_le_norm _
                _ ≤ ‖∑ k∈Finset.Icc 1 (X/m),χ k‖ + ‖∑ k∈Finset.Icc 1 D,χ k‖ :=
                    norm_sub_le _ _
                _ ≤ (q:ℝ)+(q:ℝ):=add_le_add (norm_char_partialSum_le χ hχ _) (norm_char_partialSum_le χ hχ _)
                _ = 2*(q:ℝ):=by ring
            · have hemp:Finset.Ioc D (X/m) = ∅:=by
                ext k; simp only [Finset.mem_Ioc,Finset.notMem_empty,iff_false]; omega
              rw [hemp,Finset.sum_empty,abs_zero]; positivity
        _ = 2*(q:ℝ)*(D:ℝ):=by rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]; push_cast; ring
    have hXpos:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX1
    have hrew:((∑ k∈Finset.Icc 1 D,((X/k:ℕ):ℝ)*(χ k).re) +
        ∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re)/(X:ℝ) -
        ∑ k∈Finset.Icc 1 D,(χ k).re/(k:ℝ) =
        ((∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re) +
          ∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re)/(X:ℝ):=by
      have hmulX:(X:ℝ) * ∑ k∈Finset.Icc 1 D,(χ k).re/(k:ℝ) =
          ∑ k∈Finset.Icc 1 D,((X:ℝ)/(k:ℝ))*(χ k).re:=by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsub:∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re =
          (∑ k∈Finset.Icc 1 D,((X/k:ℕ):ℝ)*(χ k).re) -
          ∑ k∈Finset.Icc 1 D,((X:ℝ)/(k:ℝ))*(χ k).re:=by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub,← hmulX]
      field_simp [hXpos.ne']; ring
    rw [Real.norm_eq_abs,hrew,abs_div,abs_of_pos hXpos]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    calc |(∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re) +
          ∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re|
        ≤ |∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re| +
          |∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re|:=abs_add_le _ _
      _ ≤ (D:ℝ)+2*(q:ℝ)*(D:ℝ):=add_le_add hpart1 hpart2
      _ = (2*(q:ℝ)+1)*(D:ℝ):=by ring
  · have h0:Tendsto (fun X:ℕ => (2*(q:ℝ)+1)*(Real.sqrt (X:ℝ))⁻¹) atTop (𝓝 0):=by
      have hsq:Tendsto (fun X:ℕ => Real.sqrt (X:ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (2*(q:ℝ)+1)
    refine squeeze_zero (fun X => by positivity) (fun X => ?_) h0
    by_cases hX:X=0
    · subst hX; simp
    · have hXpos:(0:ℝ) < (X:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hX
      have hle:(Nat.sqrt X:ℝ) ≤ Real.sqrt (X:ℝ):=by
        rw [Real.le_sqrt (by positivity) hXpos.le,sq]
        exact_mod_cast Nat.sqrt_le X
      have hsqmul:Real.sqrt (X:ℝ)/(X:ℝ)=(Real.sqrt (X:ℝ))⁻¹:=by
        have hsqpos:0 < Real.sqrt (X:ℝ):=Real.sqrt_pos.mpr hXpos
        rw [div_eq_iff hXpos.ne',inv_mul_eq_div,eq_div_iff hsqpos.ne',Real.mul_self_sqrt hXpos.le]
      calc ((2*(q:ℝ)+1)*(Nat.sqrt X:ℝ))/(X:ℝ)
          ≤ ((2*(q:ℝ)+1)*Real.sqrt (X:ℝ))/(X:ℝ):=by gcongr
        _ = (2*(q:ℝ)+1)*(Real.sqrt (X:ℝ)/(X:ℝ)):=by ring
        _ = (2*(q:ℝ)+1)*(Real.sqrt (X:ℝ))⁻¹:=by rw [hsqmul]
end E940.Siegel
end ModSiegel
section ModUniform
open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder
namespace E940.Siegel
set_option maxHeartbeats 1000000 in
theorem uniform_siegel (ε:ℝ) (hε:0 < ε) :
    ∃ (q₁ : ℕ) (_:NeZero q₁) (χ₁:DirichletCharacter ℂ q₁) (C:ℝ),0 < C ∧
      ∀ (d₂:ℕ) [NeZero d₂] (χ₂:DirichletCharacter ℂ d₂),χ₂ ≠ 1 → χ₂^2=1 →
        DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂ ≠ 1 →
        C*(d₂:ℝ)^(-ε) ≤ (DirichletCharacter.LFunction χ₂ 1).re:=by
  obtain ⟨C₁,hC₁ge,hEst⟩:=estermann_ineq
  set η:ℝ:=min (1/8) (ε/16)
  have hηpos:0 < η:=lt_min (by norm_num) (by positivity)
  have hηle8:η ≤ 1/8:=min_le_left _ _
  have hηle16:η ≤ ε/16:=min_le_right _ _
  have hAnchor:∃ (q₁:ℕ) (_:NeZero q₁) (χ₁:DirichletCharacter ℂ q₁) (β:ℝ),
      χ₁ ≠ 1∧χ₁^2=1∧1-η ≤ β∧β < 1 ∧
      ∀ (d₂:ℕ) [NeZero d₂] (χ₂:DirichletCharacter ℂ d₂),χ₂ ≠ 1 → χ₂^2=1 →
        DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂ ≠ 1 →
        letI:NeZero (q₁*d₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
        let χ₃:DirichletCharacter ℂ (q₁*d₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
        (riemannZeta (β:ℂ)*DirichletCharacter.LFunction χ₁ (β:ℂ) *
          DirichletCharacter.LFunction χ₂ (β:ℂ) *
          DirichletCharacter.LFunction χ₃ (β:ℂ)).re ≤ 0:=by
    by_cases hex:∃ (q₁:ℕ) (_:NeZero q₁) (χ₁:DirichletCharacter ℂ q₁) (β:ℝ),
        χ₁ ≠ 1∧χ₁^2=1∧1-η ≤ β∧β < 1 ∧
        DirichletCharacter.LFunction χ₁ (β:ℂ)=0
    · obtain ⟨q₁,hnz,χ₁,β,hχ₁,hχ₁₂,hβl,hβu,hzero⟩:=hex
      refine ⟨q₁,hnz,χ₁,β,hχ₁,hχ₁₂,hβl,hβu,fun d₂ _ χ₂ _ _ _ => ?_⟩
      simp [hzero]
    · push Not at hex
      set t₀:ℝ:=1-η
      have hall_pos:∀ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q),
          χ ≠ 1 → χ^2=1 → 0 < (DirichletCharacter.LFunction χ (t₀:ℂ)).re:=by
        intro q _ χ hχ hχ2
        have hpos1:0 < (DirichletCharacter.LFunction χ ((1:ℝ):ℂ)).re :=
          LFunction_re_pos_of_one_le hχ hχ2 le_rfl
        have hne:∀ t∈Set.Icc t₀ 1,(DirichletCharacter.LFunction χ (t:ℂ)).re ≠ 0:=by
          intro t ht hzero
          have him:(DirichletCharacter.LFunction χ (t:ℂ)).im=0 :=
            LFunction_im_eq_zero_of_real hχ hχ2 (by dsimp only [t₀] at ht; linarith [ht.1])
          have h0:DirichletCharacter.LFunction χ (t:ℂ)=0:=Complex.ext hzero him
          rcases lt_or_eq_of_le ht.2 with hlt | rfl
          · exact hex q inferInstance χ t hχ hχ2 ht.1 hlt h0
          · exact absurd hzero hpos1.ne'
        by_contra hle
        push Not at hle
        have hlt:(DirichletCharacter.LFunction χ (t₀:ℂ)).re < 0 :=
          lt_of_le_of_ne hle (hne t₀ ⟨le_rfl,by dsimp only [t₀]; linarith⟩)
        let g:ℝ → ℝ:=fun t => (DirichletCharacter.LFunction χ (t:ℂ)).re
        have hcont:Continuous g :=
          Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
        obtain ⟨t,ht,hgt⟩:=intermediate_value_Icc (by dsimp only [t₀]; linarith:t₀ ≤ 1)
          hcont.continuousOn ⟨hlt.le,hpos1.le⟩
        exact hne t ht hgt
      have h3sf:Squarefree 3:=(Nat.prime_iff.mp (by decide:Nat.Prime 3)).squarefree
      have h3odd:Odd 3:=⟨1,rfl⟩
      have h3gt:1 < 3:=by omega
      have hχ1:jacobiChar 3 h3gt ≠ 1:=jacobiChar_ne_one h3sf h3odd h3gt
      have hχ12:jacobiChar 3 h3gt^2=1:=jacobiChar_sq_eq_one 3 h3gt
      refine ⟨3,inferInstance,jacobiChar 3 h3gt,t₀,hχ1,hχ12,le_rfl,by dsimp only [t₀]; linarith,?_⟩
      intro d₂ _ χ₂ hχ2 hχ22 hχ3
      have hd₂:=NeZero.pos d₂
      have:NeZero (3*d₂):=⟨by omega⟩
      dsimp only
      let χ₃:DirichletCharacter ℂ (3*d₂) :=
        DirichletCharacter.changeLevel (dvd_mul_right 3 d₂) (jacobiChar 3 h3gt) *
        DirichletCharacter.changeLevel (dvd_mul_left d₂ 3) χ₂
      have hχ32:χ₃^2=1:=by
        dsimp only [χ₃]
        rw [mul_pow,← map_pow,← map_pow,hχ12,hχ22,map_one,map_one,one_mul]
      have ⟨hzim,hzre⟩:=riemannZeta_neg_of_Ioo (x:=t₀) (by dsimp only [t₀]; linarith) (by dsimp only [t₀]; linarith)
      have hi1:=LFunction_im_eq_zero_of_real hχ1 hχ12 (x:=t₀) (by dsimp only [t₀]; linarith)
      have hi2:=LFunction_im_eq_zero_of_real hχ2 hχ22 (x:=t₀) (by dsimp only [t₀]; linarith)
      have hi3:=LFunction_im_eq_zero_of_real hχ3 hχ32 (x:=t₀) (by dsimp only [t₀]; linarith)
      have hr1:=hall_pos (jacobiChar 3 h3gt) hχ1 hχ12
      have hr2:=hall_pos χ₂ hχ2 hχ22
      have hr3:=hall_pos χ₃ hχ3 hχ32
      have hre_prod:(riemannZeta (t₀:ℂ) *
          DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀:ℂ) *
          DirichletCharacter.LFunction χ₂ (t₀:ℂ) *
          DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re =
          (riemannZeta (t₀:ℂ)).re *
          (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re:=by
        simp [Complex.mul_re,Complex.mul_im,hzim,hi1,hi2,hi3]
      change (riemannZeta (t₀:ℂ)*DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀:ℂ) *
        DirichletCharacter.LFunction χ₂ (t₀:ℂ) *
        DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re ≤ 0
      rw [hre_prod]
      have hpos123:0 < (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re:=by positivity
      nlinarith
  obtain ⟨q₁,hnz₁,χ₁,β,hχ₁,hχ₁₂,hβl,hβu,hFneg⟩:=hAnchor
  have hL1pos:0 < (DirichletCharacter.LFunction χ₁ 1).re:=by
    simpa using LFunction_re_pos_of_one_le hχ₁ hχ₁₂ (x:=1) le_rfl
  let K_exp:ℝ:=Real.exp (2*η)*(8*C₁)^(4*η)*(3+2/ε)*(q₁:ℝ)^ε *
    (DirichletCharacter.LFunction χ₁ 1).re
  have hKpos:0 < K_exp:=by
    have hq1pos:(0:ℝ) < (q₁:ℝ):=Nat.cast_pos.mpr (NeZero.pos q₁)
    positivity
  let c_big:ℝ:=(1-β)/(2*K_exp)
  have hcbig_pos:0 < c_big:=div_pos (by linarith) (by positivity)
  refine ⟨q₁,inferInstance,χ₁,c_big,hcbig_pos,?_⟩
  intro d₂ _ χ₂ hχ₂ hχ₂₂ hχ₃
  have hd₂:=NeZero.pos d₂
  have:NeZero (q₁*d₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
  let χ₃:DirichletCharacter ℂ (q₁*d₂) :=
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
  have hχ₃₂:χ₃^2=1:=by
    dsimp only [χ₃]
    rw [mul_pow,← map_pow,← map_pow,hχ₁₂,hχ₂₂,map_one,map_one,one_mul]
  set Q:ℝ:=(q₁*d₂:ℝ)
  have hQge1:1 ≤ Q:=by
    have h1:(1:ℝ) ≤ (q₁:ℝ):=by exact_mod_cast NeZero.pos q₁
    have h2:(1:ℝ) ≤ (d₂:ℝ):=by exact_mod_cast (by omega:1 ≤ d₂)
    dsimp only [Q]; nlinarith
  have hA_ge:(1:ℝ) ≤ 8*C₁*Q^2:=by nlinarith
  have hlog43:(1/4:ℝ) ≤ Real.log (4/3:ℝ):=by
    have:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 4/3)
    linarith
  have hlog43_pos:0 < Real.log (4/3:ℝ):=by linarith
  set R:ℝ:=Real.log (8*C₁*Q^2)/Real.log (4/3:ℝ)
  have hRnn:0 ≤ R:=div_nonneg (Real.log_nonneg hA_ge) hlog43_pos.le
  set M:ℕ:=Nat.ceil R+1
  have hM1:1 ≤ M:=by omega
  have hMge:R ≤ (M:ℝ):=by
    have:=Nat.le_ceil R
    dsimp only [M]; push_cast; linarith
  have hMle:(M:ℝ) ≤ R+2:=by
    have hlt:(Nat.ceil R:ℝ) < R+1:=Nat.ceil_lt_add_one hRnn
    dsimp only [M]; push_cast; linarith
  have htail:4*C₁*Q^2*((3/4:ℝ)^M) ≤ 1/2:=by
    have hpow:(8*C₁*Q^2) ≤ (4/3:ℝ)^M:=by
      rw [← Real.rpow_natCast (4/3:ℝ) M]
      have h1:Real.log (8*C₁*Q^2) ≤ (M:ℝ)*Real.log (4/3:ℝ):=by
        have:=mul_le_mul_of_nonneg_right hMge hlog43_pos.le
        rwa [div_mul_cancel₀ _ hlog43_pos.ne'] at this
      have h2:Real.exp (Real.log (8*C₁*Q^2)) ≤ Real.exp ((M:ℝ)*Real.log (4/3:ℝ)) :=
        Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by linarith)] at h2
      rw [Real.rpow_def_of_pos (by norm_num:(0:ℝ) < 4/3)]
      simpa [mul_comm] using h2
    have hinv:(3/4:ℝ)^M=((4/3:ℝ)^M)⁻¹:=by
      rw [← inv_pow]; norm_num
    rw [hinv,mul_inv_le_iff₀ (by positivity)]
    linarith
  have hEstM:=hEst χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ hχ₃ β (by linarith) hβu M hM1
  have hF0:=hFneg d₂ χ₂ hχ₂ hχ₂₂ hχ₃
  have hhalf:(1/2:ℝ) ≤
      (DirichletCharacter.LFunction χ₁ 1*DirichletCharacter.LFunction χ₂ 1 *
        DirichletCharacter.LFunction χ₃ 1).re*((2-β)^M)/(1-β):=by
    dsimp only [Q] at htail
    linarith
  have hi1:(DirichletCharacter.LFunction χ₁ 1).im=0:=by
    simpa using LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
  have hi2:(DirichletCharacter.LFunction χ₂ 1).im=0:=by
    simpa using LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
  have hi3:(DirichletCharacter.LFunction χ₃ 1).im=0:=by
    simpa using LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
  have hlam_re:(DirichletCharacter.LFunction χ₁ 1*DirichletCharacter.LFunction χ₂ 1 *
      DirichletCharacter.LFunction χ₃ 1).re =
      (DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
      (DirichletCharacter.LFunction χ₃ 1).re:=by
    simp [Complex.mul_re,Complex.mul_im,hi1,hi2,hi3]
  rw [hlam_re] at hhalf
  have hL3le:(DirichletCharacter.LFunction χ₃ 1).re ≤ (3+2/ε)*Q^(ε/2):=by
    have h1:(DirichletCharacter.LFunction χ₃ 1).re ≤ 3+Real.log Q:=by
      have hnorm:=norm_LFunction_one_le χ₃ hχ₃
      push_cast at hnorm
      exact (Complex.re_le_norm _).trans hnorm
    have hlogQ:Real.log Q ≤ (2/ε)*Q^(ε/2):=by
      have hQpos:0 < Q:=by linarith
      have hstep:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQpos (ε/2))
      rw [Real.log_rpow hQpos] at hstep
      have h2:(ε/2)*Real.log Q ≤ Q^(ε/2):=by linarith
      have h3:=mul_le_mul_of_nonneg_left h2 (by positivity:(0:ℝ) ≤ 2/ε)
      have hcancel:(2/ε)*((ε/2)*Real.log Q)=Real.log Q:=by field_simp
      linarith
    have hQpow_ge1:1 ≤ Q^(ε/2):=Real.one_le_rpow hQge1 (by positivity)
    nlinarith
  have hpowM:(2-β)^M ≤ Real.exp (2*η)*(8*C₁)^(4*η)*Q^(ε/2):=by
    have h2β:2-β ≤ Real.exp η:=by
      have:=Real.add_one_le_exp η
      linarith
    have h1:(2-β)^M ≤ Real.exp (η*(M:ℝ)):=by
      calc (2-β)^M ≤ (Real.exp η)^M:=pow_le_pow_left₀ (by linarith) h2β M
        _ = Real.exp ((M:ℝ)*η):=(Real.exp_nat_mul η M).symm
        _ = Real.exp (η*(M:ℝ)):=by ring_nf
    have h2:η*(M:ℝ) ≤ 2*η+4*η*Real.log (8*C₁*Q^2):=by
      have hRle:R ≤ 4*Real.log (8*C₁*Q^2):=by
        dsimp only [R]
        rw [div_le_iff₀ hlog43_pos]
        have hln:0 ≤ Real.log (8*C₁*Q^2):=Real.log_nonneg hA_ge
        nlinarith
      nlinarith
    have h3:Real.exp (η*(M:ℝ)) ≤ Real.exp (2*η)*(8*C₁*Q^2)^(4*η):=by
      calc Real.exp (η*(M:ℝ))
          ≤ Real.exp (2*η+4*η*Real.log (8*C₁*Q^2)):=Real.exp_le_exp.mpr h2
        _ = Real.exp (2*η)*Real.exp (Real.log (8*C₁*Q^2)*(4*η)):=by
            rw [Real.exp_add]; ring_nf
        _ = Real.exp (2*η)*(8*C₁*Q^2)^(4*η):=by
            rw [Real.rpow_def_of_pos (by linarith)]
    have h4:(8*C₁*Q^2)^(4*η) ≤ (8*C₁)^(4*η)*Q^(ε/2):=by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show Q^2=Q^(2:ℝ) by norm_cast,← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith)
    calc (2 - β)^M ≤ Real.exp (η*(M:ℝ)):=h1
      _ ≤ Real.exp (2*η)*(8*C₁*Q^2)^(4*η):=h3
      _ ≤ Real.exp (2*η)*((8*C₁)^(4*η)*Q^(ε/2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Real.exp (2*η)*(8*C₁)^(4*η)*Q^(ε/2):=by ring
  have hL2pos:0 < (DirichletCharacter.LFunction χ₂ 1).re:=by
    simpa using LFunction_re_pos_of_one_le hχ₂ hχ₂₂ (x:=1) le_rfl
  have hL3pos:0 < (DirichletCharacter.LFunction χ₃ 1).re:=by
    simpa using LFunction_re_pos_of_one_le hχ₃ hχ₃₂ (x:=1) le_rfl
  have hQpow:Q^(ε/2)*Q^(ε/2)=(q₁:ℝ)^ε*(d₂:ℝ)^ε:=by
    rw [← Real.rpow_add (by linarith),show ε/2+ε/2=ε by ring]
    dsimp only [Q]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hprod_le:(DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
      (DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M ≤
      (DirichletCharacter.LFunction χ₂ 1).re*K_exp*(d₂:ℝ)^ε:=by
    have hmul:=mul_le_mul hL3le hpowM (pow_nonneg (by linarith) M) (by positivity)
    have hmul2:=mul_le_mul_of_nonneg_left hmul (mul_pos hL1pos hL2pos).le
    calc (DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
          (DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M
        = ((DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re) *
          ((DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M):=by ring
      _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re) *
          (((3+2/ε)*Q^(ε/2))*(Real.exp (2*η)*(8*C₁)^(4*η)*Q^(ε/2))):=hmul2
      _ = (DirichletCharacter.LFunction χ₂ 1).re *
          (Real.exp (2*η)*(8*C₁)^(4*η)*(3+2/ε) *
            (DirichletCharacter.LFunction χ₁ 1).re)*(Q^(ε/2)*Q^(ε/2)):=by ring
      _ = (DirichletCharacter.LFunction χ₂ 1).re*K_exp*(d₂:ℝ)^ε:=by
          rw [hQpow]; dsimp only [K_exp]; ring
  have h1β:0 < 1-β:=by linarith
  have hhalf':(1-β)/2 ≤ (DirichletCharacter.LFunction χ₂ 1).re*K_exp*(d₂:ℝ)^ε:=by
    have hstep:(1-β)/2 ≤ (DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
        (DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M:=by
      rw [le_div_iff₀ h1β] at hhalf; linarith
    exact hstep.trans hprod_le
  rw [Real.rpow_neg (by positivity)]
  have hd2pow:0 < (d₂:ℝ)^ε:=by positivity
  dsimp only [c_big]
  rw [mul_inv_le_iff₀ hd2pow,div_le_iff₀ (by positivity:(0:ℝ) < 2*K_exp)]
  linarith
end E940.Siegel
end ModUniform
namespace E940.Siegel
noncomputable def chiFour:DirichletCharacter ℂ 4 where
  toFun x:=(ZMod.χ₄ x:ℂ)
  map_one':=by simp
  map_mul' x y:=by rw [map_mul,Int.cast_mul]
  map_nonunit' x hx:=by simp [MulChar.map_nonunit ZMod.χ₄ hx]
noncomputable def twist (d:ℕ) (hd:1 < d):DirichletCharacter ℂ (4*d) :=
  DirichletCharacter.changeLevel (dvd_mul_right 4 d) chiFour *
    DirichletCharacter.changeLevel (dvd_mul_left d 4) (jacobiChar d hd)
def twistVal (d n:ℕ):ℤ:=ZMod.χ₄ (n:ZMod 4)*jacobiSym (n:ℤ) d
lemma twist_apply_nat (d:ℕ) (hd:1 < d) (n:ℕ) :
    twist d hd (n:ZMod (4*d))=(twistVal d n:ℂ):=by
  have:NeZero d:=⟨by omega⟩
  have:NeZero (4*d):=⟨by omega⟩
  have heq:(twistVal d n:ℂ)=chiFour (n:ZMod 4)*jacobiChar d hd (n:ZMod d):=by
    rw [twistVal,Int.cast_mul,jacobiChar_apply_nat]
    rfl
  rw [heq]
  by_cases hu:IsUnit (n:ZMod (4*d))
  · unfold twist
    have hu':(n:ZMod (4*d))=(hu.unit:ZMod (4*d)):=hu.unit_spec.symm
    rw [MulChar.mul_apply,hu',
        DirichletCharacter.changeLevel_eq_cast_of_dvd chiFour (dvd_mul_right 4 d) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d hd) (dvd_mul_left d 4) hu.unit,
        ← hu',ZMod.cast_natCast (dvd_mul_right 4 d),ZMod.cast_natCast (dvd_mul_left d 4)]
  · rw [MulChar.map_nonunit _ hu]
    by_cases h4:IsUnit (n:ZMod 4)
    · have hdn:¬ IsUnit (n:ZMod d):=by
        intro hdn
        exact hu ((ZMod.isUnit_iff_coprime _ _).mpr
          (((ZMod.isUnit_iff_coprime _ _).mp h4).mul_right ((ZMod.isUnit_iff_coprime _ _).mp hdn)))
      rw [MulChar.map_nonunit _ hdn,mul_zero]
    · rw [MulChar.map_nonunit _ h4,zero_mul]
lemma twistVal_one (d:ℕ):twistVal d 1=1:=by
  simp [twistVal,jacobiSym.one_left]
lemma twistVal_mul (d a b:ℕ):twistVal d (a*b)=twistVal d a*twistVal d b:=by
  simp only [twistVal,Nat.cast_mul,map_mul,jacobiSym.mul_left]
  ring
lemma twistVal_two (d:ℕ):twistVal d 2=0:=by
  rw [twistVal,ZMod.χ₄_nat_eq_if_mod_four]
  norm_num
lemma twistVal_prime {d:ℕ} (hm:d%4=1) (p:ℕ) (hp:p.Prime) (hp2:p ≠ 2) :
    twistVal d p=jacobiSym (-(d:ℤ)) p:=by
  have ho:Odd p:=hp.odd_of_ne_two hp2
  rw [twistVal,show -(d:ℤ)=(-1:ℤ)*d by ring,jacobiSym.mul_left,
      jacobiSym.at_neg_one ho,jacobiSym.quadratic_reciprocity_one_mod_four hm ho]
lemma chiFour_sq_eq_one:chiFour^2=1:=by
  ext u
  rw [MulChar.pow_apply' _ two_ne_zero,MulChar.one_apply u.isUnit]
  change ((ZMod.χ₄ (u:ZMod 4):ℂ)^2)=1
  have h:∀ v:(ZMod 4)ˣ,ZMod.χ₄ (v:ZMod 4)^2=1:=by decide
  exact_mod_cast h u
lemma twist_sq_eq_one (d:ℕ) (hd:1 < d):twist d hd^2=1:=by
  rw [twist,mul_pow,← map_pow,← map_pow,chiFour_sq_eq_one,
      jacobiChar_sq_eq_one,map_one,map_one,one_mul]
lemma twist_ne_one {d:ℕ} (hsf:Squarefree d) (hm:d%4=1) (hd:1 < d) :
    twist d hd ≠ 1 :=
  jacobiChar_prod_ne_one (q₁:=4) hsf (Nat.odd_iff.mpr (by omega)) (by omega) chiFour
lemma twist_prod_ne_one {q d:ℕ} [NeZero q] (hsf:Squarefree d) (ho:Odd d)
    (hsize:q*4 < d) (χ:DirichletCharacter ℂ q) (hd:1 < d) :
    DirichletCharacter.changeLevel (dvd_mul_right q (4*d)) χ *
      DirichletCharacter.changeLevel (dvd_mul_left (4*d) q) (twist d hd) ≠ 1:=by
  let ψ:=DirichletCharacter.changeLevel (dvd_mul_right q 4) χ *
    DirichletCharacter.changeLevel (dvd_mul_left 4 q) chiFour
  have hn:=jacobiChar_prod_ne_one hsf ho hsize ψ
  have aux:∀ (N:ℕ) (hN:q*4*d=N) (ha:q*4∣N) (hb:d∣N),
      DirichletCharacter.changeLevel ha ψ *
        DirichletCharacter.changeLevel hb (jacobiChar d hd) ≠ 1:=by
    rintro N rfl ha hb
    exact hn
  have hx:=aux (q*(4*d)) (mul_assoc q 4 d) (by rw [← mul_assoc]; exact dvd_mul_right _ _)
    (dvd_trans (dvd_mul_left _ _) (dvd_mul_left (4*d) q))
  dsimp only [ψ] at hx
  rw [map_mul,← DirichletCharacter.changeLevel_trans,← DirichletCharacter.changeLevel_trans] at hx
  rw [twist,map_mul,← mul_assoc (DirichletCharacter.changeLevel (dvd_mul_right q (4*d)) χ),← DirichletCharacter.changeLevel_trans,
    ← DirichletCharacter.changeLevel_trans]
  exact hx
end E940.Siegel
section ModClassNumber
open Finset BigOperators Filter Topology Matrix
namespace E940.ClassNumber
structure BQF (d:ℕ) where
  a:ℤ
  b:ℤ
  c:ℤ
  ha:0 < a
  hc:0 < c
  hdisc:4*a*c-b^2=(d:ℤ)
namespace BQF
lemma ext {d:ℕ} {f g:BQF d} (ha:f.a=g.a) (hb:f.b=g.b) (hc:f.c=g.c):f=g:=by
  cases f; cases g; dsimp at ha hb hc; subst ha hb hc; rfl
instance (d:ℕ):DecidableEq (BQF d):=fun f g =>
  if h:f.a=g.a∧f.b=g.b∧f.c=g.c then
    isTrue (BQF.ext h.1 h.2.1 h.2.2)
  else
    isFalse fun heq => h ⟨congrArg BQF.a heq,congrArg BQF.b heq,congrArg BQF.c heq⟩
def eval {d:ℕ} (f:BQF d) (x y:ℤ):ℤ :=
  f.a*x^2+f.b*x*y+f.c*y^2
def conj {d:ℕ} (f:BQF d):BQF d :=
  ⟨f.a,-f.b,f.c,f.ha,f.hc,by linear_combination f.hdisc⟩
lemma eval_pos {d:ℕ} (hd:0 < d) (f:BQF d) {x y:ℤ} (hxy:x ≠ 0∨y ≠ 0) :
    0 < f.eval x y:=by
  have h4:4*f.a*f.eval x y=(2*f.a*x+f.b*y)^2+(d:ℤ)*y^2:=by
    dsimp only [eval]; linear_combination y^2*f.hdisc
  have hdZ:(0:ℤ) < (d:ℤ):=by exact_mod_cast hd
  by_cases hy:y=0
  · subst hy
    have hx:x ≠ 0:=hxy.resolve_right (not_not.mpr rfl)
    have hx2:0 < x^2:=by rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
    have hax:0 < (2*f.a*x)^2:=by
      have:2*f.a*x ≠ 0:=mul_ne_zero (mul_ne_zero (by decide) f.ha.ne') hx
      rcases lt_or_gt_of_ne this with h | h <;> nlinarith
    nlinarith [f.ha]
  · have hy2:0 < y^2:=by rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
    nlinarith [f.ha,sq_nonneg (2*f.a*x+f.b*y)]
def isReduced {d:ℕ} (f:BQF d):Prop :=
  |f.b| ≤ f.a∧f.a ≤ f.c
def shift {d:ℕ} (f:BQF d) (k:ℤ) (hd:0 < d):BQF d :=
  ⟨f.a,f.b+2*k*f.a,f.a*k^2+f.b*k+f.c,f.ha,
    by have:=eval_pos hd f (x:=k) (y:=1) (Or.inr one_ne_zero); dsimp only [eval] at this; linarith,
    by linear_combination f.hdisc⟩
def swap {d:ℕ} (f:BQF d):BQF d :=
  ⟨f.c,-f.b,f.a,f.hc,f.ha,by linear_combination f.hdisc⟩
def SL2Equiv {d:ℕ} (f g:BQF d):Prop :=
  ∃ M:Matrix (Fin 2) (Fin 2) ℤ,M.det=1 ∧
    ∀ x y:ℤ,f.eval (M 0 0*x+M 0 1*y) (M 1 0*x+M 1 1*y)=g.eval x y
def GL2Equiv {d:ℕ} (f g:BQF d):Prop :=
  ∃ M:Matrix (Fin 2) (Fin 2) ℤ,(M.det=1∨M.det = -1) ∧
    ∀ x y:ℤ,f.eval (M 0 0*x+M 0 1*y) (M 1 0*x+M 1 1*y)=g.eval x y
lemma SL2Equiv.refl {d:ℕ} (f:BQF d):SL2Equiv f f :=
  ⟨1,Matrix.det_one,fun x y => by simp⟩
lemma SL2Equiv.trans {d:ℕ} {f g h:BQF d} (h1:SL2Equiv f g) (h2:SL2Equiv g h) :
    SL2Equiv f h:=by
  obtain ⟨M₁,hd₁,he₁⟩:=h1
  obtain ⟨M₂,hd₂,he₂⟩:=h2
  refine ⟨M₁*M₂,by rw [Matrix.det_mul,hd₁,hd₂,mul_one],fun x y => ?_⟩
  have hlin:f.eval ((M₁*M₂) 0 0*x+(M₁*M₂) 0 1*y) ((M₁*M₂) 1 0*x+(M₁*M₂) 1 1*y) =
      f.eval (M₁ 0 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 0 1*(M₂ 1 0*x+M₂ 1 1*y))
        (M₁ 1 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 1 1*(M₂ 1 0*x+M₂ 1 1*y)):=by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]; congr 1 <;> ring
  rw [hlin,he₁,he₂]
lemma GL2Equiv.trans {d:ℕ} {f g h:BQF d} (h1:GL2Equiv f g) (h2:GL2Equiv g h) :
    GL2Equiv f h:=by
  obtain ⟨M₁,hd₁,he₁⟩:=h1
  obtain ⟨M₂,hd₂,he₂⟩:=h2
  refine ⟨M₁*M₂,?_,fun x y => ?_⟩
  · rw [Matrix.det_mul]; rcases hd₁ with h1 | h1 <;> rcases hd₂ with h2 | h2 <;> simp [h1,h2]
  · have hlin:f.eval ((M₁*M₂) 0 0*x+(M₁*M₂) 0 1*y) ((M₁*M₂) 1 0*x+(M₁*M₂) 1 1*y) =
        f.eval (M₁ 0 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 0 1*(M₂ 1 0*x+M₂ 1 1*y))
          (M₁ 1 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 1 1*(M₂ 1 0*x+M₂ 1 1*y)):=by
      simp only [Matrix.mul_apply,Fin.sum_univ_two]; congr 1 <;> ring
    rw [hlin,he₁,he₂]
lemma GL2Equiv.symm {d:ℕ} {f g:BQF d} (h:GL2Equiv f g):GL2Equiv g f:=by
  obtain ⟨M,hdet,he⟩:=h
  let N:Matrix (Fin 2) (Fin 2) ℤ:=M.det • !![M 1 1,-M 0 1; -M 1 0,M 0 0]
  have hdsq:M.det^2=1:=by rcases hdet with h1 | h1 <;> simp [h1]
  have hMN:M*N=1:=by
    ext i j
    have hdetf:M 0 0*M 1 1-M 0 1*M 1 0=M.det:=(Matrix.det_fin_two M).symm
    fin_cases i <;> fin_cases j <;> simp [N,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination M.det*hdetf+hdsq
    · ring
    · ring
    · linear_combination M.det*hdetf+hdsq
  refine ⟨N,?_,fun x y => ?_⟩
  · have h1:M.det*N.det=1:=by rw [← Matrix.det_mul,hMN,Matrix.det_one]
    rcases hdet with hd1 | hd1 <;> rw [hd1] at h1
    · left; linarith
    · right; linarith
  · have hx:M 0 0*(N 0 0*x+N 0 1*y)+M 0 1*(N 1 0*x+N 1 1*y)=x:=by
      have h00:=congrFun (congrFun hMN 0) 0
      have h01:=congrFun (congrFun hMN 0) 1
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq,Matrix.one_apply_ne (by decide:(0:Fin 2) ≠ 1)] at h00 h01
      linear_combination x*h00+y*h01
    have hy:M 1 0*(N 0 0*x+N 0 1*y)+M 1 1*(N 1 0*x+N 1 1*y)=y:=by
      have h10:=congrFun (congrFun hMN 1) 0
      have h11:=congrFun (congrFun hMN 1) 1
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq,Matrix.one_apply_ne (by decide:(1:Fin 2) ≠ 0)] at h10 h11
      linear_combination x*h10+y*h11
    have h:=he (N 0 0*x+N 0 1*y) (N 1 0*x+N 1 1*y)
    rw [hx,hy] at h
    exact h.symm
lemma sl2Equiv_shift {d:ℕ} (f:BQF d) (k:ℤ) (hd:0 < d) :
    SL2Equiv f (f.shift k hd):=by
  refine ⟨!![1,k; 0,1],by simp [Matrix.det_fin_two],fun x y => ?_⟩
  simp [eval,shift]; ring
lemma sl2Equiv_swap {d:ℕ} (f:BQF d):SL2Equiv f f.swap:=by
  refine ⟨!![0,-1; 1,0],by simp [Matrix.det_fin_two],fun x y => ?_⟩
  simp [eval,swap]; ring
inductive StepEquiv {d:ℕ} (hd:0 < d):BQF d → BQF d → Prop
  | refl (f:BQF d):StepEquiv hd f f
  | shift (f g:BQF d) (k:ℤ):StepEquiv hd (f.shift k hd) g → StepEquiv hd f g
  | swap (f g:BQF d):StepEquiv hd f.swap g → StepEquiv hd f g
lemma StepEquiv.toSL2 {d:ℕ} {hd:0 < d} {f g:BQF d} (h:StepEquiv hd f g) :
    SL2Equiv f g:=by
  induction h with
  | refl f => exact SL2Equiv.refl f
  | shift f g k _ ih => exact (sl2Equiv_shift f k hd).trans ih
  | swap f g _ ih => exact (sl2Equiv_swap f).trans ih
theorem exists_reduced_stepEquiv {d:ℕ} (hd:0 < d) (f:BQF d) :
    ∃ g:BQF d,g.isReduced∧StepEquiv hd f g:=by
  suffices h:∀ n:ℕ,∀ f:BQF d,f.a.toNat ≤ n → ∃ g:BQF d,g.isReduced∧StepEquiv hd f g from
    h f.a.toNat f le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hfn
    set m:=f.a
    have hm:0 < m:=f.ha
    set k:=(-(f.b)+m)/(2*m)
    have hdiv:(2*m)*k+(-(f.b)+m) % (2*m) = -(f.b)+m :=
      Int.mul_ediv_add_emod (-(f.b)+m) (2*m)
    have hrem_nn:0 ≤ (-(f.b)+m) % (2*m):=Int.emod_nonneg _ (by omega)
    have hrem_lt:(-(f.b)+m) % (2*m) < 2*m:=Int.emod_lt_of_pos _ (by omega)
    set f₁:=f.shift k hd
    have hb1:|f₁.b| ≤ f₁.a:=by
      dsimp only [f₁,shift]
      rw [abs_le]
      constructor <;> nlinarith
    by_cases hac:f₁.a ≤ f₁.c
    · exact ⟨f₁,⟨hb1,hac⟩,StepEquiv.shift f f₁ k (StepEquiv.refl f₁)⟩
    · have hlt:f₁.swap.a.toNat < n:=by
        dsimp only [swap,f₁,shift] at hac ⊢
        omega
      obtain ⟨g,hgr,hstep⟩:=ih f₁.swap.a.toNat hlt f₁.swap le_rfl
      exact ⟨g,hgr,StepEquiv.shift f g k (StepEquiv.swap f₁ g hstep)⟩
noncomputable def reducedForms (d:ℕ):Finset (BQF d) :=
  let boxA:=Finset.Icc (1:ℤ) (d:ℤ)
  let boxB:=Finset.Icc (-(d:ℤ)) (d:ℤ)
  let boxC:=Finset.Icc (1:ℤ) (d:ℤ)
  let S:Finset (ℤ × ℤ × ℤ):=(boxA ×ˢ (boxB ×ˢ boxC)).filter fun t =>
    4*t.1*t.2.2-t.2.1^2=(d:ℤ) ∧ |t.2.1| ≤ t.1∧t.1 ≤ t.2.2
  S.attach.image fun (t:{p // p∈S}) =>
    let h1:=(Finset.mem_product.mp (Finset.mem_filter.mp t.2).1)
    let h2:=(Finset.mem_product.mp h1.2)
    let ha:0 < t.1.1:=by have:=(Finset.mem_Icc.mp h1.1).1; omega
    let hc:0 < t.1.2.2:=by have:=(Finset.mem_Icc.mp h2.2).1; omega
    ⟨t.1.1,t.1.2.1,t.1.2.2,ha,hc,(Finset.mem_filter.mp t.2).2.1⟩
lemma mem_reducedForms_iff {d:ℕ} (hd:0 < d) (f:BQF d) :
    f∈reducedForms d↔f.isReduced:=by
  constructor
  · intro hf
    simp only [reducedForms,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists] at hf
    obtain ⟨t,ht,heq⟩:=hf
    have hfilt:=(Finset.mem_filter.mp ht).2
    have ha:=congrArg BQF.a heq
    have hb:=congrArg BQF.b heq
    have hc:=congrArg BQF.c heq
    dsimp only at ha hb hc
    dsimp only [isReduced]
    rw [← ha,← hb,← hc]; exact ⟨hfilt.2.1,hfilt.2.2⟩
  · intro ⟨hba,hac⟩
    have ha_le:f.a ≤ (d:ℤ):=by
      have hb2:f.b^2 ≤ f.a^2:=by nlinarith [(abs_le.mp hba).1,(abs_le.mp hba).2]
      have h3a2:3*f.a^2 ≤ (d:ℤ):=by nlinarith [f.hdisc,f.ha]
      nlinarith [f.ha]
    have hb_le:-(d:ℤ) ≤ f.b∧f.b ≤ (d:ℤ):=by
      have:=abs_le.mp hba; constructor <;> linarith
    have hc_le:f.c ≤ (d:ℤ):=by
      have hb2:f.b^2 ≤ f.a*f.c:=by nlinarith [(abs_le.mp hba).1,(abs_le.mp hba).2,f.ha]
      have h3c:3*f.a*f.c ≤ (d:ℤ):=by linarith [f.hdisc]
      nlinarith [f.ha,f.hc]
    simp only [reducedForms,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists]
    refine ⟨(f.a,(f.b,f.c)),?_,BQF.ext rfl rfl rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [f.ha],ha_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb_le,Finset.mem_Icc.mpr ⟨by linarith [f.hc],hc_le⟩⟩⟩,
      f.hdisc,hba,hac⟩
noncomputable def repForm {d:ℕ} (f:BQF d) (n:ℕ):Finset (ℤ × ℤ) :=
  let B:ℤ:=2*(n:ℤ)+1
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p => f.eval p.1 p.2=(n:ℤ)
lemma mem_repForm_iff {d:ℕ} (hd:0 < d) {f:BQF d} (hf:f.isReduced) (n:ℕ) (p:ℤ × ℤ) :
    p∈repForm f n↔f.eval p.1 p.2=(n:ℤ):=by
  simp only [repForm,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,and_iff_right_iff_imp]
  intro h
  have h4:4*f.a*(n:ℤ)=(2*f.a*p.1+f.b*p.2)^2+(d:ℤ)*p.2^2:=by
    rw [← h]; dsimp only [eval]; linear_combination p.2^2*f.hdisc
  have hy_sq:p.2^2 ≤ 4*f.a*(n:ℤ):=by
    have hd1:(1:ℤ) ≤ (d:ℤ):=by exact_mod_cast hd
    nlinarith [sq_nonneg (2*f.a*p.1+f.b*p.2),sq_nonneg p.2]
  have hy_sq2:3*p.2^2 ≤ 4*(n:ℤ):=by
    have hb2:f.b^2 ≤ f.a^2:=by nlinarith [(abs_le.mp hf.1).1,(abs_le.mp hf.1).2]
    have h3:3*f.a^2 ≤ (d:ℤ):=by nlinarith [f.hdisc,hf.2,f.ha]
    have h3a:3*f.a*p.2^2 ≤ (d:ℤ)*p.2^2:=by
      have:3*f.a ≤ (d:ℤ):=by nlinarith [f.ha]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg p.2)
    have h3a2y:3*f.a^2*p.2^2 ≤ 4*f.a*(n:ℤ):=by
      nlinarith [sq_nonneg (2*f.a*p.1+f.b*p.2),sq_nonneg p.2]
    nlinarith [f.ha,sq_nonneg p.2]
  have hy_le:|p.2| ≤ 2*(n:ℤ)+1:=by
    have h1:p.2^2 ≤ (2*(n:ℤ)+1)^2:=by nlinarith [sq_nonneg p.2]
    rw [abs_le]
    exact ⟨by nlinarith,by nlinarith⟩
  have hx_le:|p.1| ≤ 2*(n:ℤ)+1:=by
    have h2ax:(2*f.a*p.1+f.b*p.2)^2 ≤ 4*f.a*(n:ℤ):=by
      have hd0:(0:ℤ) ≤ (d:ℤ):=Nat.cast_nonneg d
      nlinarith [sq_nonneg p.2]
    have h2ax_abs:|2*f.a*p.1+f.b*p.2| ≤ 2*f.a*(n:ℤ)+2*f.a:=by
      have:(2*f.a*p.1+f.b*p.2)^2 ≤ (2*f.a*(n:ℤ)+2*f.a)^2:=by
        nlinarith [f.ha,sq_nonneg (n:ℤ)]
      rw [abs_le]; exact ⟨by nlinarith [f.ha],by nlinarith [f.ha]⟩
    have hby_abs:|f.b*p.2| ≤ f.a*(2*(n:ℤ)+1):=by
      rw [abs_mul]; exact mul_le_mul hf.1 hy_le (abs_nonneg p.2) f.ha.le
    have h2a_p1:|2*f.a*p.1| ≤ |2*f.a*p.1+f.b*p.2| + |f.b*p.2|:=by
      have:=abs_sub (2*f.a*p.1+f.b*p.2) (f.b*p.2)
      simpa using this
    have h2a_bound:2*f.a * |p.1| ≤ 2*f.a*(2*(n:ℤ)+1)+f.a:=by
      have heq:|2*f.a*p.1| = 2*f.a * |p.1|:=by
        rw [abs_mul,abs_of_pos (by linarith [f.ha])]
      rw [← heq]; linarith
    have h2a_strict:2*f.a * |p.1| < 2*f.a*(2*(n:ℤ)+2):=by linarith [f.ha]
    have hp1_lt:|p.1| < 2*(n:ℤ)+2:=by nlinarith [f.ha]
    omega
  exact ⟨abs_le.mp hx_le,abs_le.mp hy_le⟩
def rootCount (d n:ℕ):ℕ :=
  ((Finset.range (2*n)).filter fun b => 4*n∣b^2+d).card
lemma rootCount_one (d:ℕ) (hd:d % 4=3):rootCount d 1=1:=by
  have h:(Finset.range 2).filter (fun b => 4∣b^2+d) = {1}:=by
    ext b
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · intro ⟨hb,hdvd⟩
      have hb01:b=0∨b=1:=by omega
      rcases hb01 with rfl | rfl
      · exfalso; obtain ⟨k,hk⟩:=hdvd; omega
      · rfl
    · rintro rfl; exact ⟨by omega,⟨(d+1)/4,by omega⟩⟩
  simpa [rootCount] using congrArg Finset.card h
lemma rootCount_even_eq_zero (d n:ℕ) (hd:d % 8=3) (hn:2∣n) (hn0:0 < n) :
    rootCount d n=0:=by
  rw [rootCount,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro b _ h4n
  have h8:8∣b^2+d:=dvd_trans (by obtain ⟨k,rfl⟩:=hn; exact ⟨k,by ring⟩) h4n
  obtain ⟨k,hk⟩:=h8
  have hbm:b % 8=0∨b % 8=1∨b % 8=2∨b % 8=3∨b % 8=4∨b % 8=5∨b % 8=6∨b % 8=7:=by omega
  have hsq:(b^2) % 8=((b % 8)^2) % 8:=by rw [Nat.pow_mod]
  rcases hbm with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> omega
lemma rootCount_odd_eq (d n:ℕ) [NeZero n] (hd:d % 4=3) (hn:Odd n) :
    rootCount d n=(Finset.univ.filter fun r:ZMod n => r^2+(d:ZMod n)=0).card:=by
  have hn0:0 < n:=NeZero.pos n
  rw [rootCount]
  refine Finset.card_bij (fun b _ => (b:ZMod n)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_,h4n⟩:=Finset.mem_filter.mp hb
    have hnd:n∣b^2+d:=dvd_trans ⟨4,by ring⟩ h4n
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    have h0:((b^2+d:ℕ):ZMod n)=0:=(ZMod.natCast_eq_zero_iff _ n).mpr hnd
    push_cast at h0; exact h0
  · intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨hb₁r,h4n₁⟩:=Finset.mem_filter.mp hb₁
    obtain ⟨hb₂r,h4n₂⟩:=Finset.mem_filter.mp hb₂
    rw [Finset.mem_range] at hb₁r hb₂r
    have h41:4∣b₁^2+d:=dvd_trans ⟨n,by ring⟩ h4n₁
    have h42:4∣b₂^2+d:=dvd_trans ⟨n,by ring⟩ h4n₂
    have hb₁odd:b₁ % 2=1:=by
      rcases Nat.even_or_odd b₁ with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · obtain ⟨t,ht⟩:=h41
        have:(k+k)^2=4*k^2:=by ring
        omega
      · omega
    have hb₂odd:b₂ % 2=1:=by
      rcases Nat.even_or_odd b₂ with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · obtain ⟨t,ht⟩:=h42
        have:(k+k)^2=4*k^2:=by ring
        omega
      · omega
    have hmodn:b₁ % n=b₂ % n:=(ZMod.natCast_eq_natCast_iff' b₁ b₂ n).mp heq
    have hcases1:b₁=b₁ % n∨b₁=b₁ % n+n:=by
      have hdm:=Nat.div_add_mod b₁ n
      have hdiv:b₁/n < 2:=Nat.div_lt_of_lt_mul (by omega)
      interval_cases h:b₁/n <;> [left; right] <;> omega
    have hcases2:b₂=b₂ % n∨b₂=b₂ % n+n:=by
      have hdm:=Nat.div_add_mod b₂ n
      have hdiv:b₂/n < 2:=Nat.div_lt_of_lt_mul (by omega)
      interval_cases h:b₂/n <;> [left; right] <;> omega
    obtain ⟨m,rfl⟩:=hn
    rcases hcases1 with h1 | h1 <;> rcases hcases2 with h2 | h2 <;> omega
  · intro r hr
    have hr0:r^2+(d:ZMod n)=0:=(Finset.mem_filter.mp hr).2
    let b:ℕ:=if r.val % 2=1 then r.val else r.val+n
    have hbodd:b % 2=1:=by
      dsimp only [b]; obtain ⟨m,hm⟩:=hn; split_ifs <;> omega
    have hbrange:b < 2*n:=by
      have:=r.val_lt; dsimp only [b]; split_ifs <;> omega
    have hbmod:(b:ZMod n)=r:=by
      dsimp only [b]; split_ifs
      · exact ZMod.natCast_zmod_val r
      · push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
    have hndvd:n∣b^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hbmod]; exact hr0
    have h4dvd:4∣b^2+d:=by
      obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨b/2,by omega⟩
      have:b^2=4*(k^2+k)+1:=by rw [hk]; ring
      exact ⟨k^2+k+(d+1)/4,by omega⟩
    have hcop:Nat.Coprime 4 n:=by
      have h2:Nat.Coprime 2 n:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by obtain ⟨m,rfl⟩:=hn; omega)
      simpa using h2.pow_left 2
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbrange,hcop.mul_dvd_of_dvd_of_dvd h4dvd hndvd⟩,hbmod⟩
lemma rootCount_mul (d m n:ℕ) (hd:d % 8=3) (hcop:Nat.Coprime m n) (hm:0 < m) (hn:0 < n) :
    rootCount d (m*n)=rootCount d m*rootCount d n:=by
  by_cases hm2:2∣m
  · rw [rootCount_even_eq_zero d m hd hm2 hm,rootCount_even_eq_zero d (m*n) hd (dvd_mul_of_dvd_left hm2 n) (Nat.mul_pos hm hn),zero_mul]
  · by_cases hn2:2∣n
    · rw [rootCount_even_eq_zero d n hd hn2 hn,rootCount_even_eq_zero d (m*n) hd (dvd_mul_of_dvd_right hn2 m) (Nat.mul_pos hm hn),mul_zero]
    · have hmodd:Odd m:=Nat.odd_iff.mpr (by omega)
      have hnodd:Odd n:=Nat.odd_iff.mpr (by omega)
      have hmnodd:Odd (m*n):=hmodd.mul hnodd
      have:NeZero m:=⟨hm.ne'⟩
      have:NeZero n:=⟨hn.ne'⟩
      have:NeZero (m*n):=⟨(Nat.mul_pos hm hn).ne'⟩
      rw [rootCount_odd_eq d (m*n) (by omega) hmnodd,
        rootCount_odd_eq d m (by omega) hmodd,
        rootCount_odd_eq d n (by omega) hnodd,← Finset.card_product]
      let e:=ZMod.chineseRemainder hcop
      refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
      · intro r hr
        have hr0:r^2+(d:ZMod (m*n))=0:=(Finset.mem_filter.mp hr).2
        have he:=congrArg e hr0
        rw [map_add,map_pow,map_natCast,map_zero] at he
        rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _,by simpa using congrArg Prod.fst he⟩,
          ⟨Finset.mem_univ _,by simpa using congrArg Prod.snd he⟩⟩
      · intro r₁ _ r₂ _ heq; exact e.injective heq
      · intro p hp
        rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hp
        refine ⟨e.symm p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply p⟩
        apply e.injective
        rw [map_add,map_pow,map_natCast,map_zero,e.apply_symm_apply]
        exact Prod.ext (by simpa using hp.1.2) (by simpa using hp.2.2)
lemma rootCount_four_eq (d n:ℕ) [NeZero n] :
    rootCount (4*d) n=(Finset.univ.filter fun r:ZMod n => r^2+(d:ZMod n)=0).card:=by
  have heven (b:ℕ) (hb:4*n∣b^2+4*d):b=2*(b/2):=by
    have hh:4∣b^2+4*d:=dvd_trans (dvd_mul_right 4 n) hb
    rcases Nat.even_or_odd b with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · omega
    · rw [show (2*k+1)^2=4*(k^2+k)+1 by ring] at hh
      omega
  rw [rootCount]
  refine Finset.card_bij (fun b _ => (↑(b/2):ZMod n)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_,h4n⟩:=Finset.mem_filter.mp hb
    have hd:n∣(b/2)^2+d:=by
      apply (Nat.dvd_of_mul_dvd_mul_left (by decide:0 < 4))
      rw [show 4*((b/2)^2+d)=(2*(b/2))^2+4*d by ring,← heven b h4n]
      exact h4n
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have h0:=(ZMod.natCast_eq_zero_iff _ n).mpr hd
    push_cast at h0
    exact h0
  · intro b hb b' hb' heq
    obtain ⟨h,hd⟩:=Finset.mem_filter.mp hb
    obtain ⟨h',hd'⟩:=Finset.mem_filter.mp hb'
    rw [Finset.mem_range] at h h'
    have hm:=(ZMod.natCast_eq_natCast_iff' _ _ n).mp heq
    rw [Nat.mod_eq_of_lt (by omega:b/2 < n),Nat.mod_eq_of_lt (by omega:b'/2 < n)] at hm
    have:=heven b hd
    have:=heven b' hd'
    omega
  · intro r hr
    have hr0:r^2+(d:ZMod n)=0:=(Finset.mem_filter.mp hr).2
    have hndvd:n∣r.val^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rwa [ZMod.natCast_zmod_val]
    refine ⟨2*r.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have:=r.val_lt; omega),?_⟩,?_⟩
    · rw [show (2*r.val)^2+4*d=4*(r.val^2+d) by ring]
      exact Nat.mul_dvd_mul_left 4 hndvd
    · rw [show 2*r.val/2=r.val by omega,ZMod.natCast_zmod_val]
lemma rootCount_four_one (d:ℕ):rootCount (4*d) 1=1:=by
  rw [rootCount_four_eq]
  simp [Subsingleton.elim (_:ZMod 1) (0:ZMod 1)]
lemma rootCount_four_mul (d m n:ℕ) (hcop:Nat.Coprime m n) (hm:0 < m) (hn:0 < n) :
    rootCount (4*d) (m*n)=rootCount (4*d) m*rootCount (4*d) n:=by
  have:NeZero m:=⟨hm.ne'⟩
  have:NeZero n:=⟨hn.ne'⟩
  have:NeZero (m*n):=⟨(Nat.mul_pos hm hn).ne'⟩
  rw [rootCount_four_eq d (m*n),rootCount_four_eq d m,rootCount_four_eq d n,← Finset.card_product]
  let e:=ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    have hr0:r^2+(d:ZMod (m*n))=0:=(Finset.mem_filter.mp hr).2
    have he:=congrArg e hr0
    rw [map_add,map_pow,map_natCast,map_zero] at he
    rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _,by simpa using congrArg Prod.fst he⟩,
      ⟨Finset.mem_univ _,by simpa using congrArg Prod.snd he⟩⟩
  · intro r₁ _ r₂ _ heq; exact e.injective heq
  · intro p hp
    rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hp
    refine ⟨e.symm p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply p⟩
    apply e.injective
    rw [map_add,map_pow,map_natCast,map_zero,e.apply_symm_apply]
    exact Prod.ext (by simpa using hp.1.2) (by simpa using hp.2.2)
lemma rootCount_four_prime_pow_not_dvd {d p:ℕ} (hp:p.Prime) (hp2:p ≠ 2)
    (hnpd:¬ p∣d) (k:ℕ) (hk:1 ≤ k) :
    rootCount (4*d) (p^k)=if jacobiSym (-(d:ℤ)) p=1 then 2 else 0:=by
  have:Fact p.Prime:=⟨hp⟩
  have hcount : ∀ m:ℕ,1 ≤ m →
      have:NeZero (p^m):=⟨pow_ne_zero m hp.ne_zero⟩
      (Finset.univ.filter fun r:ZMod (p^m) => r^2+(d:ZMod (p^m))=0).card =
        if legendreSym p (-(d:ℤ))=1 then 2 else 0:=by
    intro m hm
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' hm
    induction j with
    | zero =>
      dsimp only
      have hrew:∀ (q:ℕ) [NeZero q],q=p →
          (Finset.univ.filter fun r:ZMod q => r^2+(d:ZMod q)=0).card =
          (Finset.univ.filter fun r:ZMod p => r^2+(d:ZMod p)=0).card:=by
        rintro q _ rfl; rfl
      have:NeZero (p^(0+1)):=⟨pow_ne_zero _ hp.ne_zero⟩
      rw [hrew (p^(0+1)) (by simp)]
      have hdne:((-(d:ℤ):ℤ):ZMod p) ≠ 0:=by
        intro h; apply hnpd
        push_cast at h
        have h0:((d:ℕ):ZMod p)=0:=by linear_combination -h
        exact (ZMod.natCast_eq_zero_iff d p).mp h0
      by_cases hleg:legendreSym p (-(d:ℤ))=1
      · rw [if_pos hleg]
        have hsq:IsSquare ((-(d:ℤ):ℤ):ZMod p):=(legendreSym.eq_one_iff p hdne).mp hleg
        obtain ⟨u,hu⟩:=hsq
        have hune:u ≠ 0:=by intro h; subst h; rw [mul_zero] at hu; exact hdne hu
        have hune_neg:u ≠ -u:=by
          intro h
          have h2u:(2:ZMod p)*u=0:=by linear_combination h
          have h2ne:(2:ZMod p) ≠ 0:=by
            intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          exact hune ((mul_eq_zero.mp h2u).resolve_left h2ne)
        have hset:(Finset.univ.filter fun r:ZMod p => r^2+(d:ZMod p)=0) = {u,-u}:=by
          ext r
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
          have hu2:u^2 = -(d:ZMod p):=by
            push_cast at hu; linear_combination -hu
          constructor
          · intro hr
            have hsq_eq:r^2=u^2:=by linear_combination hr-hu2
            exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
          · rintro (rfl | rfl) <;> linear_combination hu2
        rw [hset,Finset.card_pair hune_neg]
      · rw [if_neg hleg,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
        intro r _ hr
        apply hleg
        rw [legendreSym.eq_one_iff p hdne]
        refine ⟨r,?_⟩
        push_cast; linear_combination -hr
    | succ j ih =>
      have:NeZero (p^(j+1)):=⟨pow_ne_zero _ hp.ne_zero⟩
      have:NeZero (p^(j+2)):=⟨pow_ne_zero _ hp.ne_zero⟩
      rw [← ih (by omega)]
      let proj:ZMod (p^(j+2)) →+* ZMod (p^(j+1)) :=
        ZMod.castHom (pow_dvd_pow p (by omega)) (ZMod (p^(j+1)))
      have h2p:Nat.Coprime (2:ℕ) p:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
      refine Finset.card_bij (fun r _ => proj r) ?_ ?_ ?_
      · intro r hr
        have hr0:r^2+(d:ZMod (p^(j+2)))=0:=(Finset.mem_filter.mp hr).2
        have hp0:=congrArg proj hr0
        rw [map_add,map_pow,map_natCast,map_zero] at hp0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp0⟩
      · intro r₁ hr₁ r₂ hr₂ hproj
        have h1:r₁^2+(d:ZMod (p^(j+2)))=0:=(Finset.mem_filter.mp hr₁).2
        have h2:r₂^2+(d:ZMod (p^(j+2)))=0:=(Finset.mem_filter.mp hr₂).2
        have hdvd_diff:(p^(j+1):ℤ)∣(r₁.val:ℤ)-(r₂.val:ℤ):=by
          rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have h1':(r₁.val:ZMod (p^(j+1)))=proj r₁:=by
            rw [← map_natCast proj,ZMod.natCast_zmod_val]
          have h2':(r₂.val:ZMod (p^(j+1)))=proj r₂:=by
            rw [← map_natCast proj,ZMod.natCast_zmod_val]
          rw [h1',h2',hproj,sub_self]
        obtain ⟨t,ht⟩:=hdvd_diff
        have hdiff_sq:(p^(j+2):ℤ)∣(r₁.val:ℤ)^2-(r₂.val:ℤ)^2:=by
          rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
          linear_combination h1-h2
        have hfac:(r₁.val:ℤ)^2-(r₂.val:ℤ)^2 =
            (p^(j+1):ℤ)*t*((r₁.val:ℤ)+(r₂.val:ℤ)):=by
          linear_combination ((r₁.val:ℤ)+(r₂.val:ℤ))*ht
        rw [hfac,pow_succ] at hdiff_sq
        have hp_dvd_prod:(p:ℤ)∣t*((r₁.val:ℤ)+(r₂.val:ℤ)):=by
          obtain ⟨w,hw⟩:=hdiff_sq
          have hpne:((p:ℤ)^(j+1)) ≠ 0:=pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
          refine ⟨w,mul_left_cancel₀ hpne ?_⟩
          linear_combination hw
        have hnp_sum:¬ (p:ℤ)∣(r₁.val:ℤ)+(r₂.val:ℤ):=by
          intro hsum
          have hp_r2:(p:ℤ)∣2*(r₂.val:ℤ):=by
            have hd2:(p:ℤ)∣(r₁.val:ℤ)-(r₂.val:ℤ) :=
              dvd_trans (dvd_pow_self (p:ℤ) (by omega)) ⟨t,ht⟩
            have:2*(r₂.val:ℤ)=((r₁.val:ℤ)+(r₂.val:ℤ))-((r₁.val:ℤ)-(r₂.val:ℤ)):=by ring
            rw [this]; exact dvd_sub hsum hd2
          have hpZ:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
          have hp_r2':(p:ℤ)∣(r₂.val:ℤ):=by
            rcases hpZ.dvd_mul.mp hp_r2 with h2 | hr2
            · exfalso; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h2))
            · exact hr2
          have hp_d:(p:ℤ)∣(r₂.val:ℤ)^2+(d:ℤ):=by
            have h2':(p^(j+2):ℤ)∣(r₂.val:ℤ)^2+(d:ℤ):=by
              rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact h2
            exact dvd_trans (dvd_pow_self (p:ℤ) (by omega)) h2'
          have hpd:(p:ℤ)∣(d:ℤ):=by
            have:=dvd_sub hp_d (dvd_pow hp_r2' two_ne_zero)
            simpa using this
          exact hnpd (Int.natCast_dvd_natCast.mp hpd)
        have hpt:(p:ℤ)∣t :=
          ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hp_dvd_prod).resolve_right hnp_sum
        have hdvd_full:((p^(j+2):ℕ):ℤ)∣(r₁.val:ℤ)-(r₂.val:ℤ):=by
          obtain ⟨t',rfl⟩:=hpt
          exact ⟨t',by push_cast; rw [ht,pow_succ]; ring⟩
        have h0:(((r₁.val:ℤ)-(r₂.val:ℤ):ℤ):ZMod (p^(j+2)))=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
        push_cast at h0; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h0
        exact sub_eq_zero.mp h0
      · intro s hs
        have hs0:s^2+(d:ZMod (p^(j+1)))=0:=(Finset.mem_filter.mp hs).2
        have hdvd_s:(p^(j+1):ℤ)∣(s.val:ℤ)^2+(d:ℤ):=by
          rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact hs0
        obtain ⟨q,hq⟩:=hdvd_s
        have hs_ne:(2*(s.val:ZMod p)) ≠ 0:=by
          intro h0
          have h2ne:(2:ZMod p) ≠ 0:=by
            intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          have hs_p:(s.val:ZMod p)=0:=(mul_eq_zero.mp h0).resolve_left h2ne
          have hp_s:(p:ℤ)∣(s.val:ℤ):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using hs_p)
          have hp_sd:(p:ℤ)∣(s.val:ℤ)^2+(d:ℤ) :=
            dvd_trans (dvd_pow_self (p:ℤ) (by omega)) ⟨q,hq⟩
          have hp_d:(p:ℤ)∣(d:ℤ):=by
            have:=dvd_sub hp_sd (dvd_pow hp_s two_ne_zero); simpa using this
          exact hnpd (Int.natCast_dvd_natCast.mp hp_d)
        let tZ:ZMod p:=-((q:ZMod p))*(2*(s.val:ZMod p))⁻¹
        let rInt:ℤ:=(s.val:ℤ)+(tZ.val:ℤ)*(p^(j+1):ℤ)
        refine ⟨(rInt:ZMod (p^(j+2))),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · have hr_sq:((p^(j+2):ℕ):ℤ)∣rInt^2+(d:ℤ):=by
            have hlin:(p:ℤ)∣q+2*(s.val:ℤ)*(tZ.val:ℤ):=by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val]
              dsimp only [tZ]
              have:2*(s.val:ZMod p)*(-(q:ZMod p)*(2*(s.val:ZMod p))⁻¹) = -(q:ZMod p):=by
                rw [mul_comm (-(q:ZMod p)),← mul_assoc,mul_inv_cancel₀ hs_ne,one_mul]
              linear_combination this
            obtain ⟨u,hu⟩:=hlin
            refine ⟨u+(tZ.val:ℤ)^2*(p^j:ℤ),?_⟩
            dsimp only [rInt]
            have hp2eq:(p^(j+2):ℤ)=(p^(j+1):ℤ)*(p:ℤ):=by rw [pow_succ]
            have hp2eq2:(p^(j+1):ℤ)^2=(p^(j+2):ℤ)*(p^j:ℤ):=by
              rw [← pow_mul,← pow_add]; congr 1; omega
            push_cast
            linear_combination hq+(p^(j+1):ℤ)*hu+(tZ.val:ℤ)^2*hp2eq2-u*hp2eq
          have h0:((rInt^2+(d:ℤ):ℤ):ZMod (p^(j+2)))=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr_sq
          push_cast at h0; exact h0
        · rw [map_intCast]
          dsimp only [rInt]
          push_cast
          rw [ZMod.natCast_zmod_val,← Nat.cast_pow,ZMod.natCast_self,mul_zero,add_zero]
  have:NeZero (p^k):=⟨pow_ne_zero k hp.ne_zero⟩
  rw [rootCount_four_eq,hcount k hk,jacobiSym.legendreSym.to_jacobiSym]
lemma rootCount_four_prime_pow_dvd {d p:ℕ} (hd:d % 4=1) (hd_sf:Squarefree d)
    (hp:p.Prime) (hpd:p∣4*d) (k:ℕ) (hk:1 ≤ k) :
    rootCount (4*d) (p^k)=if k=1 then 1 else 0:=by
  by_cases hp2:p=2
  · subst p
    have:NeZero (2^k):=⟨pow_ne_zero _ (by decide)⟩
    by_cases hk1:k=1
    · rw [hk1,pow_one,if_pos rfl,rootCount_four_eq]
      have hd':(d:ZMod 2)=1:=by
        rw [← Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff']
        omega
      rw [hd']
      decide
    · rw [rootCount_four_eq,if_neg hk1,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro r _ hr
      have hpk:2^k∣r.val^2+d:=by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact hr
      have h4:4∣r.val^2+d:=dvd_trans (pow_dvd_pow 2 (show 2 ≤ k by omega)) hpk
      have hsq:r.val^2 % 4=(r.val % 4)^2 % 4:=Nat.pow_mod _ _ _
      have hm:r.val % 4=0∨r.val % 4=1∨r.val % 4=2∨r.val % 4=3:=by omega
      rcases hm with he | he | he | he <;> rw [he] at hsq <;> norm_num at hsq <;> omega
  have hpd':p∣d:=by
    refine (hp.dvd_mul.mp hpd).resolve_left (fun hp4 => hp2 ?_)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p∣2^2 from hp4))
  by_cases hk1:k=1
  · subst hk1
    have:NeZero p:=⟨hp.ne_zero⟩
    rw [pow_one,rootCount_four_eq]
    simp only [↓reduceIte]
    have:Fact p.Prime:=⟨hp⟩
    have hset:(Finset.univ.filter fun r:ZMod p => r^2+(d:ZMod p)=0) = {0}:=by
      ext r
      have hd0:(d:ZMod p)=0:=(ZMod.natCast_eq_zero_iff d p).mpr hpd'
      simp [hd0]
    rw [hset,Finset.card_singleton]
  · have:NeZero (p^k):=⟨pow_ne_zero k hp.ne_zero⟩
    rw [rootCount_four_eq]
    rw [if_neg hk1,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro r _ hr
    have hpk:p^k∣r.val^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hr
    have hp2_dvd:p^2∣r.val^2+d:=dvd_trans (pow_dvd_pow p (by omega)) hpk
    have hp_dvd:p∣r.val^2:=by
      have h1:p∣r.val^2+d:=dvd_trans (dvd_pow_self p two_ne_zero) hp2_dvd
      have h2:=Nat.dvd_sub h1 hpd'
      simpa using h2
    have hpr:p∣r.val:=hp.dvd_of_dvd_pow hp_dvd
    have hp2_r2:p^2∣r.val^2:=pow_dvd_pow_of_dvd hpr 2
    have hp2_d:p^2∣d:=by
      have h2:=Nat.dvd_sub hp2_dvd hp2_r2
      simpa using h2
    exact hp.not_isUnit (hd_sf p (by simpa [sq] using hp2_d))
lemma rootCount_prime_pow_not_dvd {d p:ℕ} (hd:d % 8=3) (hp:p.Prime) (hp2:p ≠ 2)
    (hnpd:¬ p∣d) (k:ℕ) (hk:1 ≤ k) :
    rootCount d (p^k)=if jacobiSym (p:ℤ) d=1 then 2 else 0:=by
  have:Fact p.Prime:=⟨hp⟩
  have hodd_p:Odd p:=hp.odd_of_ne_two hp2
  have hodd_d:Odd d:=⟨d/2,by omega⟩
  have hrec:legendreSym p (-(d:ℤ))=jacobiSym (p:ℤ) d:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,show -(d:ℤ)=(-1:ℤ)*(d:ℤ) by ring,
      jacobiSym.mul_left,jacobiSym.at_neg_one hodd_p]
    have hpm:p % 4=1∨p % 4=3:=by obtain ⟨m,rfl⟩:=hodd_p; omega
    rcases hpm with hp1 | hp3
    · have h1:ZMod.χ₄ (p:ZMod 4)=1:=by
        rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [show p % 2=1 by omega,hp1]
      rw [h1,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four hp1 hodd_d]
    · have h1:ZMod.χ₄ (p:ZMod 4) = -1:=by
        rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [show p % 2=1 by omega,hp3]
      rw [h1,jacobiSym.quadratic_reciprocity_three_mod_four (show d % 4=3 by omega) hp3]
      ring
  have:NeZero (p^k):=⟨pow_ne_zero k hp.ne_zero⟩
  rw [rootCount_odd_eq d (p^k) (by omega) (Odd.pow hodd_p),
      ← rootCount_four_eq,rootCount_four_prime_pow_not_dvd hp hp2 hnpd k hk,
      ← jacobiSym.legendreSym.to_jacobiSym,hrec]
lemma rootCount_prime_pow_dvd {d p:ℕ} (hd:d % 8=3) (hd_sf:Squarefree d)
    (hp:p.Prime) (hpd:p∣d) (k:ℕ) (hk:1 ≤ k) :
    rootCount d (p^k)=if k=1 then 1 else 0:=by
  have hp2:p ≠ 2:=by intro h; subst h; obtain ⟨m,hm⟩:=hpd; omega
  have hodd_p:Odd p:=hp.odd_of_ne_two hp2
  by_cases hk1:k=1
  · subst hk1
    have:NeZero p:=⟨hp.ne_zero⟩
    rw [pow_one,rootCount_odd_eq d p (by omega) hodd_p]
    simp only [↓reduceIte]
    haveI:Fact p.Prime:=⟨hp⟩
    have hset:(Finset.univ.filter fun r:ZMod p => r^2+(d:ZMod p)=0) = {0}:=by
      ext r
      have hd0:(d:ZMod p)=0:=(ZMod.natCast_eq_zero_iff d p).mpr hpd
      simp [hd0]
    rw [hset,Finset.card_singleton]
  · have:NeZero (p^k):=⟨pow_ne_zero k hp.ne_zero⟩
    rw [rootCount_odd_eq d (p^k) (by omega) (Odd.pow hodd_p)]
    rw [if_neg hk1,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro r _ hr
    have hpk:p^k∣r.val^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hr
    have hp2_dvd:p^2∣r.val^2+d:=dvd_trans (pow_dvd_pow p (by omega)) hpk
    have hp_dvd:p∣r.val^2:=by
      have h1:p∣r.val^2+d:=dvd_trans (dvd_pow_self p two_ne_zero) hp2_dvd
      have h2:=Nat.dvd_sub h1 hpd
      simpa using h2
    have hpr:p∣r.val:=hp.dvd_of_dvd_pow hp_dvd
    have hp2_r2:p^2∣r.val^2:=pow_dvd_pow_of_dvd hpr 2
    have hp2_d:p^2∣d:=by
      have h2:=Nat.dvd_sub hp2_dvd hp2_r2
      simpa using h2
    exact hp.not_isUnit (hd_sf p (by simpa [sq] using hp2_d))
lemma conv_eq_sum_sq_div_rootCount {d:ℕ} (hd_sf:Squarefree d) (hd:d % 8=3)
    (n:ℕ) (hn:1 ≤ n) :
    (∑ k∈n.divisors,(jacobiSym (k:ℤ) d:ℝ)) =
      ∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount d (n/m^2):ℝ):=by
  let f:ArithmeticFunction ℝ:=⟨fun k => if k=0 then 0 else
    ∑ j∈k.divisors,(jacobiSym (j:ℤ) d:ℝ),by simp⟩
  let g:ArithmeticFunction ℝ:=⟨fun k => if k=0 then 0 else
    ∑ m∈k.divisors.filter (fun m => m^2∣k),(rootCount d (k/m^2):ℝ),by simp⟩
  have h1:f n = ∑ k∈n.divisors,(jacobiSym (k:ℤ) d:ℝ):=by simp [f,show n ≠ 0 by omega]
  have h2:g n = ∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount d (n/m^2):ℝ):=by
    simp [g,show n ≠ 0 by omega]
  rw [← h1,← h2]
  have hf_mult:f.IsMultiplicative:=by
    refine ⟨by simp [f,jacobiSym.one_left],fun {a b} hcop => ?_⟩
    by_cases ha:a=0
    · subst ha; simp [f]
    · by_cases hb:b=0
      · subst hb; simp [f]
      · simp only [f,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have hdiv_eq:(a*b).divisors=(a.divisors ×ˢ b.divisors).image fun p => p.1*p.2:=by
          ext m
          simp only [Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨hm,_⟩
            refine ⟨Nat.gcd m a,Nat.gcd m b,⟨⟨Nat.gcd_dvd_right m a,ha⟩,⟨Nat.gcd_dvd_right m b,hb⟩⟩,?_⟩
            have hmul:Nat.gcd m a*Nat.gcd m b=Nat.gcd m (a*b):=(hcop.gcd_mul m).symm
            rw [hmul,Nat.gcd_eq_left hm]
          · rintro ⟨m₁,m₂,⟨⟨h1,_⟩,⟨h2,_⟩⟩,rfl⟩
            exact ⟨mul_dvd_mul h1 h2,mul_ne_zero ha hb⟩
        have hinj:Set.InjOn (fun p:ℕ × ℕ => p.1*p.2)
            ((a.divisors ×ˢ b.divisors:Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe,Finset.mem_product] at hp₁ hp₂
          have h1a:=(Nat.mem_divisors.mp hp₁.1).1
          have h1b:=(Nat.mem_divisors.mp hp₁.2).1
          have h2a:=(Nat.mem_divisors.mp hp₂.1).1
          have h2b:=(Nat.mem_divisors.mp hp₂.2).1
          have hd1:p₁.1∣p₂.1:=((hcop.coprime_dvd_left h1a).coprime_dvd_right h2b).dvd_of_dvd_mul_right ⟨p₁.2,heq.symm⟩
          have hd2:p₂.1∣p₁.1:=((hcop.coprime_dvd_left h2a).coprime_dvd_right h1b).dvd_of_dvd_mul_right ⟨p₂.2,heq⟩
          have heq1:p₁.1=p₂.1:=Nat.dvd_antisymm hd1 hd2
          have hp1pos:0 < p₁.1:=Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2:p₁.2=p₂.2:=mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hdiv_eq,Finset.sum_image hinj,Finset.sum_product]
        have : ∑ x∈a.divisors,∑ y∈b.divisors,(jacobiSym ((x*y:ℕ):ℤ) d:ℝ) =
            ∑ x∈a.divisors,(jacobiSym (x:ℤ) d:ℝ) * ∑ y∈b.divisors,(jacobiSym (y:ℤ) d:ℝ):=by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [Nat.cast_mul,jacobiSym.mul_left]; push_cast; rfl
        rw [this,← Finset.sum_mul]
  have hg_mult:g.IsMultiplicative:=by
    refine ⟨?_,fun {a b} hcop => ?_⟩
    · simp only [g,ArithmeticFunction.coe_mk,one_ne_zero,↓reduceIte,Nat.divisors_one]
      rw [show (({1}:Finset ℕ).filter fun m => m^2∣1) = {1} by decide,
        Finset.sum_singleton,one_pow,Nat.div_one,rootCount_one d (by omega),Nat.cast_one]
    by_cases ha:a=0
    · subst ha; simp [g]
    · by_cases hb:b=0
      · subst hb; simp [g]
      · simp only [g,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have hbij:((a*b).divisors.filter fun m => m^2∣a*b) =
            ((a.divisors.filter fun m₁ => m₁^2∣a) ×ˢ (b.divisors.filter fun m₂ => m₂^2∣b)).image
              fun p => p.1*p.2:=by
          ext m
          simp only [Finset.mem_filter,Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨⟨hmd,_⟩,hm2⟩
            set m₁:=Nat.gcd m a
            set m₂:=Nat.gcd m b
            have hm12:m₁*m₂=m:=by rw [← hcop.gcd_mul m,Nat.gcd_eq_left hmd]
            have hm₁a:m₁∣a:=Nat.gcd_dvd_right m a
            have hm₂b:m₂∣b:=Nat.gcd_dvd_right m b
            rw [← hm12] at hm2
            have hm₁2:m₁^2∣a:=(hcop.coprime_dvd_left hm₁a |>.pow_left 2).dvd_of_dvd_mul_right
              (dvd_trans ⟨m₂^2,by ring⟩ hm2)
            have hm₂2:m₂^2∣b:=(hcop.symm.coprime_dvd_left hm₂b |>.pow_left 2).dvd_of_dvd_mul_left
              (dvd_trans ⟨m₁^2,by ring⟩ hm2)
            exact ⟨m₁,m₂,⟨⟨⟨hm₁a,ha⟩,hm₁2⟩,⟨⟨hm₂b,hb⟩,hm₂2⟩⟩,hm12⟩
          · rintro ⟨m₁,m₂,⟨⟨⟨hm₁a,_⟩,hm₁2⟩,⟨⟨hm₂b,_⟩,hm₂2⟩⟩,rfl⟩
            exact ⟨⟨mul_dvd_mul hm₁a hm₂b,mul_ne_zero ha hb⟩,
              by rw [mul_pow]; exact mul_dvd_mul hm₁2 hm₂2⟩
        have hinj:Set.InjOn (fun p:ℕ × ℕ => p.1*p.2)
            (((a.divisors.filter fun m₁ => m₁^2∣a) ×ˢ (b.divisors.filter fun m₂ => m₂^2∣b):Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe,Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hp₁ hp₂
          have h1a:=(Nat.mem_divisors.mp hp₁.1.1).1
          have h1b:=(Nat.mem_divisors.mp hp₁.2.1).1
          have h2a:=(Nat.mem_divisors.mp hp₂.1.1).1
          have h2b:=(Nat.mem_divisors.mp hp₂.2.1).1
          have hcop12:Nat.Coprime p₁.1 p₂.2:=(hcop.coprime_dvd_left h1a).coprime_dvd_right h2b
          have hcop21:Nat.Coprime p₂.1 p₁.2:=(hcop.coprime_dvd_left h2a).coprime_dvd_right h1b
          have hd1:p₁.1∣p₂.1:=hcop12.dvd_of_dvd_mul_right ⟨p₁.2,heq.symm⟩
          have hd2:p₂.1∣p₁.1:=hcop21.dvd_of_dvd_mul_right ⟨p₂.2,heq⟩
          have heq1:p₁.1=p₂.1:=Nat.dvd_antisymm hd1 hd2
          have hp1pos:0 < p₁.1:=Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2:p₁.2=p₂.2:=mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hbij,Finset.sum_image hinj,Finset.sum_product]
        have hterm:∀ m₁∈a.divisors.filter (fun m => m^2∣a),
            ∀ m₂ ∈ b.divisors.filter (fun m => m^2∣b),
              (rootCount d (a*b/(m₁*m₂)^2):ℝ) =
                (rootCount d (a/m₁^2):ℝ)*(rootCount d (b/m₂^2):ℝ):=by
          intro m₁ hm₁ m₂ hm₂
          obtain ⟨h1d,h12⟩:=Finset.mem_filter.mp hm₁
          obtain ⟨h2d,h22⟩:=Finset.mem_filter.mp hm₂
          obtain ⟨a',ha'⟩:=h12
          obtain ⟨b',hb'⟩:=h22
          have hm1pos:0 < m₁^2:=pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h1d).1 (Nat.pos_of_ne_zero ha)) 2
          have hm2pos:0 < m₂^2:=pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h2d).1 (Nat.pos_of_ne_zero hb)) 2
          have ha'pos:0 < a':=Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at ha'; exact ha ha'
          have hb'pos:0 < b':=Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hb'; exact hb hb'
          have hdiv1:a/m₁^2=a':=by rw [ha',Nat.mul_div_cancel_left _ hm1pos]
          have hdiv2:b/m₂^2=b':=by rw [hb',Nat.mul_div_cancel_left _ hm2pos]
          have hdiv12:a*b/(m₁*m₂)^2=a'*b':=by
            rw [ha',hb',mul_pow,show m₁^2*a'*(m₂^2*b')=(m₁^2*m₂^2)*(a'*b') by ring,
              Nat.mul_div_cancel_left _ (Nat.mul_pos hm1pos hm2pos)]
          have hcop':Nat.Coprime a' b' :=
            (hcop.coprime_dvd_left ⟨m₁^2,by rw [ha',mul_comm]⟩).coprime_dvd_right ⟨m₂^2,by rw [hb',mul_comm]⟩
          rw [hdiv1,hdiv2,hdiv12,rootCount_mul d a' b' hd hcop' ha'pos hb'pos,Nat.cast_mul]
        rw [Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => hterm m₁ hm₁ m₂ hm₂]
        simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  have hpp:∀ p k:ℕ,p.Prime → f (p^k)=g (p^k):=by
    intro p k hp
    have hpk0:p^k ≠ 0:=pow_ne_zero k hp.ne_zero
    simp only [f,g,ArithmeticFunction.coe_mk,hpk0,↓reduceIte]
    have hdiv_pk:(p^k).divisors=(Finset.range (k+1)).image (p^·):=by
      rw [Nat.divisors_prime_pow hp,Finset.map_eq_image]; rfl
    have hflhs:∑ j∈(p^k).divisors,(jacobiSym (j:ℤ) d:ℝ) =
        ∑ i∈Finset.range (k+1),(jacobiSym (p:ℤ) d:ℝ)^i:=by
      rw [hdiv_pk,Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun i _ => by rw [Nat.cast_pow,jacobiSym.pow_left]; push_cast; rfl
    have hgrhs:∑ m∈(p^k).divisors.filter (fun m => m^2∣p^k),(rootCount d (p^k/m^2):ℝ) =
        ∑ j∈Finset.range (k/2+1),(rootCount d (p^(k-2*j)):ℝ):=by
      have hfilt:(p^k).divisors.filter (fun m => m^2∣p^k) =
          (Finset.range (k/2+1)).image (p^·):=by
        ext m
        simp only [Finset.mem_filter,hdiv_pk,Finset.mem_image,Finset.mem_range]
        constructor
        · rintro ⟨⟨j,hj,rfl⟩,h2⟩
          rw [← pow_mul,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
          exact ⟨j,by omega,rfl⟩
        · rintro ⟨j,hj,rfl⟩
          exact ⟨⟨j,by omega,rfl⟩,by rw [← pow_mul]; exact pow_dvd_pow p (by omega)⟩
      rw [hfilt,Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul,Nat.pow_div (by omega) hp.pos,mul_comm j 2]
    rw [hflhs,hgrhs]
    by_cases hp2:p=2
    · subst hp2
      have hj2:jacobiSym (2:ℤ) d = -1:=by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
        simp [show d % 2=1 by omega,hd]
      simp only [Nat.cast_ofNat,hj2]
      have hlhs_val:∑ i∈Finset.range (k+1),((-1:ℤ):ℝ)^i=if Even k then 1 else 0:=by
        clear hdiv_pk hflhs hgrhs hpk0
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ,ih]
          rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · have hev:Even (r+r):=⟨r,rfl⟩
            have hnev:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
            have hpow:(-1:ℝ)^(r+r+1) = -1:=by rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
            simp [hev,hnev,hpow]
          · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
            have hev:Even (2*r+1+1):=⟨r+1,by omega⟩
            have hpow:(-1:ℝ)^(2*r+1+1)=1:=by rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
            simp [hev,hnev,hpow]
      rw [hlhs_val]
      rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · have hev:Even (r+r):=⟨r,rfl⟩
        rw [if_pos hev,show (r+r)/2=r by omega,Finset.sum_eq_single r]
        · rw [show r+r-2*r=0 by omega,pow_zero,rootCount_one d (by omega)]; simp
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hpos:0 < r+r-2*j:=by omega
          have h2dvd:2∣2^(r+r-2*j):=dvd_pow_self 2 (by omega)
          rw [rootCount_even_eq_zero d _ hd h2dvd (pow_pos (by omega) _)]; simp
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
        rw [if_neg hnev]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        rw [Finset.mem_range] at hj
        have hpos:0 < 2*r+1-2*j:=by omega
        have h2dvd:2∣2^(2*r+1-2*j):=dvd_pow_self 2 (by omega)
        rw [rootCount_even_eq_zero d _ hd h2dvd (pow_pos (by omega) _)]; simp
    · by_cases hpd:p∣d
      · have hj0:jacobiSym (p:ℤ) d=0:=by
          have:NeZero d:=⟨by omega⟩
          rw [jacobiSym.eq_zero_iff_not_coprime,Int.gcd_natCast_natCast]
          intro hcop
          have:=Nat.dvd_gcd (dvd_refl p) hpd
          rw [hcop] at this; exact hp.not_dvd_one this
        rw [hj0,Int.cast_zero]
        have hlhs1:∑ i∈Finset.range (k+1),(0:ℝ)^i=1:=by
          rw [Finset.sum_eq_single 0] <;> simp (config:={ contextual:=true }) [zero_pow]
        rw [hlhs1]
        rw [Finset.sum_eq_single (k/2)]
        · rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · rw [show (r+r)/2=r by omega,show r+r-2*r=0 by omega,pow_zero,
              rootCount_one d (by omega)]; simp
          · rw [show (2*r+1)/2=r by omega,show 2*r+1-2*r=1 by omega,
              rootCount_prime_pow_dvd hd hd_sf hp hpd 1 le_rfl]; simp
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hge2:2 ≤ k-2*j:=by omega
          rw [rootCount_prime_pow_dvd hd hd_sf hp hpd _ (by omega),if_neg (by omega)]; simp
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      · have hne0:jacobiSym (p:ℤ) d ≠ 0:=by
          apply jacobiSym.ne_zero
          rw [Int.gcd_natCast_natCast]; exact hp.coprime_iff_not_dvd.mpr hpd
        rcases jacobiSym.trichotomy (p:ℤ) d with h0 | h1 | hm1
        · exact absurd h0 hne0
        · rw [h1, Int.cast_one]
          simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
          rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · rw [show (r+r)/2=r by omega,Finset.sum_range_succ,show r+r-2*r=0 by omega,
              pow_zero,rootCount_one d (by omega)]
            have hrest:∑ j∈Finset.range r,(rootCount d (p^(r+r-2*j)):ℝ)=2*(r:ℝ):=by
              have:∀ j∈Finset.range r,(rootCount d (p^(r+r-2*j)):ℝ)=2:=by
                intro j hj; rw [Finset.mem_range] at hj
                rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega),if_pos h1]; simp
              rw [Finset.sum_congr rfl this,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
            rw [hrest]; push_cast; ring
          · rw [show (2*r+1)/2=r by omega]
            have hall:∀ j∈Finset.range (r+1),(rootCount d (p^(2*r+1-2*j)):ℝ)=2:=by
              intro j hj; rw [Finset.mem_range] at hj
              rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega),if_pos h1]; simp
            rw [Finset.sum_congr rfl hall,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring
        · rw [hm1]
          have hlhs_val:∑ i∈Finset.range (k+1),((-1:ℤ):ℝ)^i=if Even k then 1 else 0:=by
            clear hdiv_pk hflhs hgrhs hpk0
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ,ih]
              rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
              · have hev:Even (r+r):=⟨r,rfl⟩
                have hnev:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
                have hpow:(-1:ℝ)^(r+r+1) = -1:=by rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
                simp [hev,hnev,hpow]
              · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
                have hev:Even (2*r+1+1):=⟨r+1,by omega⟩
                have hpow:(-1:ℝ)^(2*r+1+1)=1:=by rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
                simp [hev,hnev,hpow]
          rw [hlhs_val]
          rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · have hev:Even (r+r):=⟨r,rfl⟩
            rw [if_pos hev,show (r+r)/2=r by omega,Finset.sum_eq_single r]
            · rw [show r+r-2*r=0 by omega,pow_zero,rootCount_one d (by omega)]; simp
            · intro j hj hne
              rw [Finset.mem_range] at hj
              rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega),if_neg (by omega)]; simp
            · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
          · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
            rw [if_neg hnev]
            refine (Finset.sum_eq_zero fun j hj => ?_).symm
            rw [Finset.mem_range] at hj
            rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega),if_neg (by omega)]; simp
  rw [hf_mult.multiplicative_factorization f (by omega),hg_mult.multiplicative_factorization g (by omega)]
  exact Finset.prod_congr rfl fun p hp => hpp p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))
lemma sum_sq_div_rootCount_le_repForm {d:ℕ} (hd:0 < d) (n:ℕ) (hn:1 ≤ n) :
    (∑ m∈n.divisors.filter (fun m => m^2∣n),rootCount d (n/m^2)) ≤
      ∑ g∈reducedForms d,(repForm g n).card:=by
  classical
  have hprim : ∀ n':ℕ,1 ≤ n' →
      rootCount d n' ≤ ∑ g∈reducedForms d,
        ((repForm g n').filter fun p => Int.gcd p.1 p.2=1).card:=by
    intro n' hn'
    let roots:=(Finset.range (2*n')).filter fun b => 4*n'∣b^2+d
    have hred : ∀ b (hb:b∈roots),∃ (g:BQF d) (M:Matrix (Fin 2) (Fin 2) ℤ),
        g∈reducedForms d∧M.det=1 ∧
        ∀ x y : ℤ,(⟨(n':ℤ),(b:ℤ),(((b^2+d)/(4*n'):ℕ):ℤ),
          by exact_mod_cast hn',
          by
            have h4n:=(Finset.mem_filter.mp hb).2
            have hpos:0 < (b^2+d)/(4*n'):=Nat.div_pos (Nat.le_of_dvd (by omega) h4n) (by omega)
            exact_mod_cast hpos,
          by
            have h4n:=(Finset.mem_filter.mp hb).2
            have hmul:4*n'*((b^2+d)/(4*n'))=b^2+d:=Nat.mul_div_cancel' h4n
            have hZ:(4*(n':ℤ))*(((b^2+d)/(4*n'):ℕ):ℤ)=(b:ℤ)^2+(d:ℤ):=by
              exact_mod_cast hmul
            linarith⟩:BQF d).eval (M 0 0*x+M 0 1*y) (M 1 0*x+M 1 1*y)=g.eval x y:=by
      intro b hb
      have h4n:=(Finset.mem_filter.mp hb).2
      let fb : BQF d:=⟨(n':ℤ),(b:ℤ),(((b^2+d)/(4*n'):ℕ):ℤ),
        by exact_mod_cast hn',
        by
          have hpos:0 < (b^2+d)/(4*n'):=Nat.div_pos (Nat.le_of_dvd (by omega) h4n) (by omega)
          exact_mod_cast hpos,
        by
          have hmul:4*n'*((b^2+d)/(4*n'))=b^2+d:=Nat.mul_div_cancel' h4n
          have hZ:(4*(n':ℤ))*(((b^2+d)/(4*n'):ℕ):ℤ)=(b:ℤ)^2+(d:ℤ):=by
            exact_mod_cast hmul
          linarith⟩
      obtain ⟨g,hgr,hstep⟩:=exists_reduced_stepEquiv hd fb
      obtain ⟨M,hMdet,hMe⟩:=hstep.toSL2
      exact ⟨g,M,(mem_reducedForms_iff hd g).mpr hgr,hMdet,hMe⟩
    choose g_b M_b hg_mem hM_det hM_eq using hred
    let Φ:(b:{x // x∈roots}) → (g:BQF d) × (ℤ × ℤ):=fun b =>
      ⟨g_b b.1 b.2,(M_b b.1 b.2 1 1,-(M_b b.1 b.2 1 0))⟩
    let Target:=(reducedForms d).sigma fun g => (repForm g n').filter fun p => Int.gcd p.1 p.2=1
    have hTarget_card:Target.card = ∑ g∈reducedForms d,((repForm g n').filter fun p => Int.gcd p.1 p.2=1).card :=
      Finset.card_sigma _ _
    rw [← hTarget_card,rootCount]
    calc roots.card=roots.attach.card:=(Finset.card_attach).symm
      _ ≤ Target.card:=by
        refine Finset.card_le_card_of_injOn Φ ?_ ?_
        · intro b _
          rw [Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter]
          refine ⟨hg_mem b.1 b.2,?_,?_⟩
          · rw [mem_repForm_iff hd ((mem_reducedForms_iff hd _).mp (hg_mem b.1 b.2))]
            have h1:=hM_eq b.1 b.2 (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0))
            have hdet:=hM_det b.1 b.2
            rw [Matrix.det_fin_two] at hdet
            have hx:M_b b.1 b.2 0 0*M_b b.1 b.2 1 1+M_b b.1 b.2 0 1 * -(M_b b.1 b.2 1 0)=1:=by linarith
            have hy:M_b b.1 b.2 1 0*M_b b.1 b.2 1 1+M_b b.1 b.2 1 1 * -(M_b b.1 b.2 1 0)=0:=by ring
            rw [hx,hy] at h1
            simp only [eval,mul_one,mul_zero,add_zero,one_pow,zero_pow two_ne_zero] at h1
            exact h1.symm
          · have hdet:=hM_det b.1 b.2
            rw [Matrix.det_fin_two] at hdet
            have hcop:IsCoprime (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0)) :=
              ⟨M_b b.1 b.2 0 0,M_b b.1 b.2 0 1,by linarith⟩
            exact Int.isCoprime_iff_gcd_eq_one.mp hcop
        · intro b₁ _ b₂ _ heq
          dsimp only [Φ] at heq
          have hg_eq:g_b b₁.1 b₁.2=g_b b₂.1 b₂.2:=congrArg Sigma.fst heq
          have hp_eq:(M_b b₁.1 b₁.2 1 1,-(M_b b₁.1 b₁.2 1 0))=(M_b b₂.1 b₂.2 1 1,-(M_b b₂.1 b₂.2 1 0)) :=
            congrArg Sigma.snd heq
          have h11:M_b b₁.1 b₁.2 1 1=M_b b₂.1 b₂.2 1 1:=congrArg Prod.fst hp_eq
          have h10:M_b b₁.1 b₁.2 1 0=M_b b₂.1 b₂.2 1 0:=by
            have:=congrArg Prod.snd hp_eq; dsimp only at this; omega
          set M₁:=M_b b₁.1 b₁.2
          set M₂:=M_b b₂.1 b₂.2
          have hd₁:=hM_det b₁.1 b₁.2
          have hd₂:=hM_det b₂.1 b₂.2
          rw [Matrix.det_fin_two] at hd₁ hd₂
          set k:ℤ:=-(M₁ 0 0*M₂ 0 1)+M₁ 0 1*M₂ 0 0
          have hfb_eq:∀ u v:ℤ,
              ((n':ℤ)*(u+k*v)^2+(b₁.1:ℤ)*(u+k*v)*v+(((b₁.1^2+d)/(4*n'):ℕ):ℤ)*v^2) =
              ((n':ℤ)*u^2+(b₂.1:ℤ)*u*v+(((b₂.1^2+d)/(4*n'):ℕ):ℤ)*v^2):=by
            intro u v
            set x:ℤ:=M₂ 1 1*u-M₂ 0 1*v
            set y:ℤ:=-(M₂ 1 0)*u+M₂ 0 0*v
            have h1:=hM_eq b₁.1 b₁.2 x y
            have h2:=hM_eq b₂.1 b₂.2 x y
            rw [hg_eq] at h1
            have h12:_ = _:=h1.trans h2.symm
            have hx2:M₂ 0 0*x+M₂ 0 1*y=u:=by dsimp only [x,y]; linear_combination u*hd₂
            have hy2:M₂ 1 0*x+M₂ 1 1*y=v:=by dsimp only [x,y]; linear_combination v*hd₂
            have hx1:M₁ 0 0*x+M₁ 0 1*y=u+k*v:=by
              dsimp only [x,y,k]; rw [← h11,← h10]; linear_combination u*hd₁
            have hy1:M₁ 1 0*x+M₁ 1 1*y=v:=by
              dsimp only [x,y]; rw [h10,h11]; linear_combination v*hd₂
            dsimp only [eval] at h12
            rw [hx1,hy1,hx2,hy2] at h12
            exact h12
          have h11':=hfb_eq 1 1
          have hm11':=hfb_eq (-1) 1
          have hb_diff:(b₂.1:ℤ)=(b₁.1:ℤ)+2*(n':ℤ)*k:=by linarith
          have hr₁:=Finset.mem_range.mp (Finset.mem_filter.mp b₁.2).1
          have hr₂:=Finset.mem_range.mp (Finset.mem_filter.mp b₂.2).1
          have hk0:k=0:=by nlinarith
          have hb_eq:b₁.1=b₂.1:=by
            rw [hk0] at hb_diff; omega
          exact Subtype.ext hb_eq
  have hdisj_sum:∀ g∈reducedForms d,
      ∑ m ∈ n.divisors.filter (fun m => m^2∣n),
        ((repForm g (n/m^2)).filter fun p => Int.gcd p.1 p.2=1).card ≤ (repForm g n).card:=by
    intro g hg
    let Dom:=(n.divisors.filter fun m => m^2∣n).sigma fun m =>
      (repForm g (n/m^2)).filter fun p => Int.gcd p.1 p.2=1
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun t => ((t.1:ℤ)*t.2.1,(t.1:ℤ)*t.2.2)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_filter] at ht
      obtain ⟨⟨hmd,hm2⟩,hrep,_⟩:=ht
      rw [Finset.mem_coe,mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg)]
      have hev:=(mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg) _ _).mp hrep
      have hmul:(t.1:ℤ)^2*((n/t.1^2:ℕ):ℤ)=(n:ℤ):=by
        exact_mod_cast Nat.mul_div_cancel' hm2
      dsimp only [eval] at hev ⊢
      linear_combination (t.1:ℤ)^2*hev+hmul
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_filter] at ht₁ ht₂
      have hm1pos:0 < t₁.1:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht₁.1.1).1 (by omega)
      have hm2pos:0 < t₂.1:=Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht₂.1.1).1 (by omega)
      have hx:(t₁.1:ℤ)*t₁.2.1=(t₂.1:ℤ)*t₂.2.1:=congrArg Prod.fst heq
      have hy:(t₁.1:ℤ)*t₁.2.2=(t₂.1:ℤ)*t₂.2.2:=congrArg Prod.snd heq
      have hgcd1:Int.gcd ((t₁.1:ℤ)*t₁.2.1) ((t₁.1:ℤ)*t₁.2.2)=t₁.1:=by
        rw [Int.gcd_mul_left,ht₁.2.2,mul_one]; exact Int.natAbs_natCast t₁.1
      have hgcd2:Int.gcd ((t₂.1:ℤ)*t₂.2.1) ((t₂.1:ℤ)*t₂.2.2)=t₂.1:=by
        rw [Int.gcd_mul_left,ht₂.2.2,mul_one]; exact Int.natAbs_natCast t₂.1
      have hm_eq:t₁.1=t₂.1:=by rw [← hgcd1,hx,hy,hgcd2]
      rcases t₁ with ⟨m₁,x₁,y₁⟩; rcases t₂ with ⟨m₂,x₂,y₂⟩
      dsimp only at hm_eq hx hy hm1pos; subst hm_eq
      have hmne:(m₁:ℤ) ≠ 0:=by exact_mod_cast hm1pos.ne'
      have hx':x₁=x₂:=mul_left_cancel₀ hmne hx
      have hy':y₁=y₂:=mul_left_cancel₀ hmne hy
      subst hx' hy'; rfl
  calc ∑ m ∈ n.divisors.filter (fun m => m^2∣n),rootCount d (n/m^2)
      ≤ ∑ m ∈ n.divisors.filter (fun m => m^2∣n),
          ∑ g∈reducedForms d,((repForm g (n/m^2)).filter fun p => Int.gcd p.1 p.2=1).card:=by
        refine Finset.sum_le_sum fun m hm => hprim (n/m^2) ?_
        have ⟨hmd,hm2⟩:=Finset.mem_filter.mp hm
        have hmpos:0 < m^2:=pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hmd).1 (by omega)) 2
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hm2) hmpos
    _ = ∑ g ∈ reducedForms d,∑ m∈n.divisors.filter (fun m => m^2∣n),
          ((repForm g (n/m^2)).filter fun p => Int.gcd p.1 p.2=1).card:=Finset.sum_comm
    _ ≤ ∑ g∈reducedForms d,(repForm g n).card:=Finset.sum_le_sum hdisj_sum
lemma sum_repForm_le_ellipse {d:ℕ} (hd:0 < d) {f:BQF d} (hf:f.isReduced) (X:ℕ) (hX:1 ≤ X) :
    (∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤
      (8/Real.sqrt (d:ℝ))*(X:ℝ) +
      (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1:=by
  have hfa_pos:(0:ℝ) < (f.a:ℝ):=by exact_mod_cast f.ha
  have hd_pos:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd
  have hX_pos:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX
  set Y:ℕ:=Nat.floor (Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)))
  set S_y:Finset ℤ:=Finset.Icc (-(Y:ℤ)) (Y:ℤ)
  let xLo (y:ℤ):ℤ:=Int.ceil ((-(f.b:ℝ)*(y:ℝ)-Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)))
  let xHi (y:ℤ):ℤ:=Int.floor ((-(f.b:ℝ)*(y:ℝ)+Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)))
  let Box:Finset (ℤ × ℤ):=S_y.biUnion fun y => (Finset.Icc (xLo y) (xHi y)).image fun x => (x,y)
  have hcard_le:(∑ n∈Finset.Icc 1 X,(repForm f n).card) ≤ Box.card:=by
    let All:=(Finset.Icc 1 X).biUnion fun n => repForm f n
    have hdisj:Set.PairwiseDisjoint (Finset.Icc 1 X:Set ℕ) (fun n => repForm f n):=by
      intro n₁ _ n₂ _ hne
      change Disjoint (repForm f n₁) (repForm f n₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1:=(mem_repForm_iff hd hf n₁ p).mp hp₁
      have h2:=(mem_repForm_iff hd hf n₂ p).mp hp₂
      exact hne (by exact_mod_cast h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_biUnion] at hp
    obtain ⟨n,hn,hp_rep⟩:=hp
    have hnX:n ≤ X:=(Finset.mem_Icc.mp hn).2
    have hev:f.eval p.1 p.2=(n:ℤ):=(mem_repForm_iff hd hf n p).mp hp_rep
    have h4R:(2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))^2+(d:ℝ)*(p.2:ℝ)^2 ≤
        4*(f.a:ℝ)*(X:ℝ):=by
      have h4Z:(2*f.a*p.1+f.b*p.2)^2+(d:ℤ)*p.2^2=4*f.a*(n:ℤ):=by
        rw [← hev]; dsimp only [eval]; linear_combination -(p.2^2*f.hdisc)
      have h4R':(2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))^2+(d:ℝ)*(p.2:ℝ)^2 =
          4*(f.a:ℝ)*(n:ℝ):=by exact_mod_cast h4Z
      have hnXR:(n:ℝ) ≤ (X:ℝ):=by exact_mod_cast hnX
      nlinarith
    have hy_mem:p.2∈S_y:=by
      have hysq:(p.2:ℝ)^2 ≤ 4*(f.a:ℝ)*(X:ℝ)/(d:ℝ):=by
        rw [le_div_iff₀ hd_pos]; nlinarith [sq_nonneg (2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))]
      have hyabs:|(p.2:ℝ)| ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)):=by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hysq
      have hyNat:p.2.natAbs ≤ Y:=by
        refine Nat.le_floor ?_
        have:(p.2.natAbs:ℝ) = |(p.2:ℝ)|:=by rw [← Int.cast_abs,Int.abs_eq_natAbs]; rfl
        rwa [this]
      rw [Finset.mem_Icc]; omega
    have hx_mem:p.1∈Finset.Icc (xLo p.2) (xHi p.2):=by
      have hsq:(2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))^2 ≤ 4*(f.a:ℝ)*(X:ℝ):=by
        nlinarith [sq_nonneg (p.2:ℝ)]
      have habs:|2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ)| ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ)):=by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      have ⟨hl,hu⟩:=abs_le.mp habs
      rw [Finset.mem_Icc]
      refine ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]; linarith
    rw [Finset.mem_biUnion]
    exact ⟨p.2,hy_mem,Finset.mem_image.mpr ⟨p.1,hx_mem,by cases p; rfl⟩⟩
  have hBox_card:(Box.card:ℝ) ≤
      (2*Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1) *
      (2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1):=by
    have hstep1:Box.card ≤ ∑ y∈S_y,(Finset.Icc (xLo y) (xHi y)).card:=by
      calc Box.card ≤ ∑ y∈S_y,((Finset.Icc (xLo y) (xHi y)).image fun x => (x,y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ y∈S_y,(Finset.Icc (xLo y) (xHi y)).card:=Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hrow:∀ y:ℤ,((Finset.Icc (xLo y) (xHi y)).card:ℝ) ≤ 2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1:=by
      intro y
      by_cases hle:xLo y ≤ xHi y
      · have hcard:((Finset.Icc (xLo y) (xHi y)).card:ℝ)=(xHi y:ℝ)-(xLo y:ℝ)+1:=by
          rw [Int.card_Icc]; have:0 ≤ xHi y+1-xLo y:=by omega
          have h1:((xHi y+1-xLo y).toNat:ℤ)=xHi y+1-xLo y:=Int.toNat_of_nonneg this
          have h2:(((xHi y+1-xLo y).toNat:ℕ):ℝ)=(xHi y:ℝ)+1-(xLo y:ℝ):=by
            exact_mod_cast h1
          linarith
        rw [hcard]
        have hlo:(-(f.b:ℝ)*(y:ℝ)-Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) ≤ (xLo y:ℝ) :=
          Int.le_ceil _
        have hhi:(xHi y:ℝ) ≤ (-(f.b:ℝ)*(y:ℝ)+Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) :=
          Int.floor_le _
        have hdiff:(xHi y:ℝ)-(xLo y:ℝ) ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ))/(f.a:ℝ):=by
          have : (-(f.b:ℝ)*(y:ℝ)+Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) -
              (-(f.b:ℝ)*(y:ℝ)-Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) =
              Real.sqrt (4*(f.a:ℝ)*(X:ℝ))/(f.a:ℝ):=by field_simp; ring
          linarith
        have hsq:Real.sqrt (4*(f.a:ℝ)*(X:ℝ))/(f.a:ℝ)=2*Real.sqrt ((X:ℝ)/(f.a:ℝ)):=by
          have h1:Real.sqrt (4*(f.a:ℝ)*(X:ℝ))=2*Real.sqrt (f.a:ℝ)*Real.sqrt (X:ℝ):=by
            rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),show Real.sqrt 4=2 by norm_num]
          rw [h1,Real.sqrt_div hX_pos.le]
          have hsqa:Real.sqrt (f.a:ℝ)*Real.sqrt (f.a:ℝ)=(f.a:ℝ):=Real.mul_self_sqrt hfa_pos.le
          have hsqapos:0 < Real.sqrt (f.a:ℝ):=Real.sqrt_pos.mpr hfa_pos
          rw [← hsqa]; field_simp; rw [Real.sq_sqrt (sq_nonneg _)]
        linarith
      · have hemp:Finset.Icc (xLo y) (xHi y) = ∅:=by
          ext x; simp only [Finset.mem_Icc,Finset.notMem_empty,iff_false]; omega
        rw [hemp,Finset.card_empty,Nat.cast_zero]; positivity
    have hSy_card:(S_y.card:ℝ) ≤ 2*Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1:=by
      have hc:S_y.card=2*Y+1:=by
        dsimp only [S_y]; rw [Int.card_Icc]; omega
      rw [hc]; push_cast
      have hYle:(Y:ℝ) ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)):=Nat.floor_le (by positivity)
      linarith
    calc (Box.card:ℝ) ≤ ∑ y∈S_y,((Finset.Icc (xLo y) (xHi y)).card:ℝ):=by exact_mod_cast hstep1
      _ ≤ ∑ _y∈S_y,(2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1):=Finset.sum_le_sum fun y _ => hrow y
      _ = (S_y.card:ℝ)*(2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1):=by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (2*Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1)*(2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1) :=
          mul_le_mul_of_nonneg_right hSy_card (by positivity)
  have hprod_eq:(2*Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1) *
      (2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1) =
      (8/Real.sqrt (d:ℝ))*(X:ℝ) +
      (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1:=by
    have h1:Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)) =
        Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ):=by
      rw [show 4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)=(4*(f.a:ℝ)/(d:ℝ))*(X:ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have h2:Real.sqrt ((X:ℝ)/(f.a:ℝ))=Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ) :=
      Real.sqrt_div hX_pos.le _
    have h3:Real.sqrt (4*(f.a:ℝ)/(d:ℝ))/Real.sqrt (f.a:ℝ)=2/Real.sqrt (d:ℝ):=by
      rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num),show Real.sqrt 4=2 by norm_num]
      have hsqa:Real.sqrt (f.a:ℝ) ≠ 0:=(Real.sqrt_pos.mpr hfa_pos).ne'
      field_simp
    have h4:Real.sqrt (X:ℝ)*Real.sqrt (X:ℝ)=(X:ℝ):=Real.mul_self_sqrt hX_pos.le
    rw [h1,h2]
    have hcross:2*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ)) *
        (2*(Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ)))=(8/Real.sqrt (d:ℝ))*(X:ℝ):=by
      calc _ = 4*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))/Real.sqrt (f.a:ℝ))*(Real.sqrt (X:ℝ)*Real.sqrt (X:ℝ)):=by ring
        _ = 4*(2/Real.sqrt (d:ℝ))*(X:ℝ):=by rw [h3,h4]
        _ = (8/Real.sqrt (d:ℝ))*(X:ℝ):=by ring
    linarith [show (2*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ))+1) *
        (2*(Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ))+1) =
        2*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ))*(2*(Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ))) +
        (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1 by ring]
  have hcast:(∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤ (Box.card:ℝ):=by
    exact_mod_cast hcard_le
  linarith
theorem class_number_lower_bound {d:ℕ} [NeZero d] (hd_gt:1 < d)
    (hd_sf:Squarefree d) (hd_mod:d % 8=3) :
    (Real.sqrt (d:ℝ)/8)*(DirichletCharacter.LFunction (E940.Siegel.jacobiChar d hd_gt) 1).re ≤
      ((reducedForms d).card:ℝ):=by
  have hd_pos:0 < d:=by omega
  have hd_odd:Odd d:=⟨d/2,by omega⟩
  let χ:=E940.Siegel.jacobiChar d hd_gt
  have hχne:χ ≠ 1:=E940.Siegel.jacobiChar_ne_one hd_sf hd_odd hd_gt
  have hχ2:χ^2=1:=E940.Siegel.jacobiChar_sq_eq_one d hd_gt
  have hlim:=E940.Siegel.tendsto_conv_one_char χ hχne hχ2
  let C_err:ℝ:=∑ f∈reducedForms d,(2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))
  let R:ℝ:=((reducedForms d).card:ℝ)
  have hupper:∀ X:ℕ,1 ≤ X →
      (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ) ≤
        (8/Real.sqrt (d:ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ):=by
    intro X hX
    have hXpos:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX
    have hnum:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) ≤
        (8/Real.sqrt (d:ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=by
      have h1:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
          ∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount d (n/m^2):ℝ):=by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1:1 ≤ n:=(Finset.mem_Icc.mp hn).1
        rw [← conv_eq_sum_sq_div_rootCount hd_sf hd_mod n hn1]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [χ,E940.Siegel.jacobiChar_apply_nat]
      have h2:(∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount d (n/m^2):ℝ)) ≤
          ∑ f∈reducedForms d,∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ):=by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun n hn => ?_
        exact_mod_cast sum_sq_div_rootCount_le_repForm hd_pos n (Finset.mem_Icc.mp hn).1
      have h3:(∑ f∈reducedForms d,∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤
          ∑ f ∈ reducedForms d,((8/Real.sqrt (d:ℝ))*(X:ℝ) +
            (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1) :=
        Finset.sum_le_sum fun f hf => sum_repForm_le_ellipse hd_pos ((mem_reducedForms_iff hd_pos f).mp hf) X hX
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_mul] at h3
      dsimp only [R,C_err]
      linarith
    have hmul_sq:C_err/Real.sqrt (X:ℝ)*(X:ℝ)=C_err*Real.sqrt (X:ℝ):=by
      have hsqpos:0 < Real.sqrt (X:ℝ):=Real.sqrt_pos.mpr hXpos
      rw [div_mul_eq_mul_div,div_eq_iff hsqpos.ne',mul_assoc,Real.mul_self_sqrt hXpos.le]
    rw [div_le_iff₀ hXpos]
    calc _ ≤ (8/Real.sqrt (d:ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=hnum
      _ = ((8/Real.sqrt (d:ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))*(X:ℝ):=by
        rw [add_mul,add_mul,div_mul_cancel₀ _ hXpos.ne',hmul_sq]
  have hlim_rhs:Tendsto (fun X:ℕ => (8/Real.sqrt (d:ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))
      atTop (𝓝 ((8/Real.sqrt (d:ℝ))*R+0+0)):=by
    refine (tendsto_const_nhds.add ?_).add ?_
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_err
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul R
  rw [add_zero,add_zero] at hlim_rhs
  have hle:(DirichletCharacter.LFunction χ 1).re ≤ (8/Real.sqrt (d:ℝ))*R :=
    le_of_tendsto_of_tendsto hlim hlim_rhs (by filter_upwards [Filter.eventually_ge_atTop 1] with X hX; exact hupper X hX)
  have hsqd:0 < Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num:(0:ℝ) < 8)]
  have h1:=mul_le_mul_of_nonneg_left hle hsqd.le
  have hcancel:Real.sqrt (d:ℝ)*(8/Real.sqrt (d:ℝ)*R)=8*R:=by field_simp
  linarith
lemma conv_eq_sum_sq_div_rootCount4 {d:ℕ} (hd_sf:Squarefree d) (hd:d % 4=1)
    (f:ℕ → ℤ) (hf1:f 1=1) (hmul:∀ a b,f (a*b)=f a*f b)
    (hf2:f 2=0)
    (hpval:∀ (p:ℕ),p.Prime → p ≠ 2 → f p=jacobiSym (-(d:ℤ)) p)
    (n:ℕ) (hn:1 ≤ n) :
    (∑ k∈n.divisors,(f k:ℝ)) =
      ∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount (4*d) (n/m^2):ℝ):=by
  have hpow:∀ a i:ℕ,f (a^i)=f a^i:=by
    intro a i
    induction i with
    | zero => simp [hf1]
    | succ i ih => rw [pow_succ,hmul,ih,pow_succ]
  let F:ArithmeticFunction ℝ:=⟨fun k => if k=0 then 0 else
    ∑ j∈k.divisors,(f j:ℝ),by simp⟩
  let g:ArithmeticFunction ℝ:=⟨fun k => if k=0 then 0 else
    ∑ m∈k.divisors.filter (fun m => m^2∣k),(rootCount (4*d) (k/m^2):ℝ),by simp⟩
  have h1:F n = ∑ k∈n.divisors,(f k:ℝ):=by simp [F,show n ≠ 0 by omega]
  have h2:g n = ∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount (4*d) (n/m^2):ℝ):=by
    simp [g,show n ≠ 0 by omega]
  rw [← h1,← h2]
  have hf_mult:F.IsMultiplicative:=by
    refine ⟨by simp [F,hf1],fun {a b} hcop => ?_⟩
    by_cases ha:a=0
    · subst ha; simp [F]
    · by_cases hb:b=0
      · subst hb; simp [F]
      · simp only [F,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have hdiv_eq:(a*b).divisors=(a.divisors ×ˢ b.divisors).image fun p => p.1*p.2:=by
          ext m
          simp only [Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨hm,_⟩
            refine ⟨Nat.gcd m a,Nat.gcd m b,⟨⟨Nat.gcd_dvd_right m a,ha⟩,⟨Nat.gcd_dvd_right m b,hb⟩⟩,?_⟩
            have hmul:Nat.gcd m a*Nat.gcd m b=Nat.gcd m (a*b):=(hcop.gcd_mul m).symm
            rw [hmul,Nat.gcd_eq_left hm]
          · rintro ⟨m₁,m₂,⟨⟨h1,_⟩,⟨h2,_⟩⟩,rfl⟩
            exact ⟨mul_dvd_mul h1 h2,mul_ne_zero ha hb⟩
        have hinj:Set.InjOn (fun p:ℕ × ℕ => p.1*p.2)
            ((a.divisors ×ˢ b.divisors:Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe,Finset.mem_product] at hp₁ hp₂
          have h1a:=(Nat.mem_divisors.mp hp₁.1).1
          have h1b:=(Nat.mem_divisors.mp hp₁.2).1
          have h2a:=(Nat.mem_divisors.mp hp₂.1).1
          have h2b:=(Nat.mem_divisors.mp hp₂.2).1
          have hd1:p₁.1∣p₂.1:=((hcop.coprime_dvd_left h1a).coprime_dvd_right h2b).dvd_of_dvd_mul_right ⟨p₁.2,heq.symm⟩
          have hd2:p₂.1∣p₁.1:=((hcop.coprime_dvd_left h2a).coprime_dvd_right h1b).dvd_of_dvd_mul_right ⟨p₂.2,heq⟩
          have heq1:p₁.1=p₂.1:=Nat.dvd_antisymm hd1 hd2
          have hp1pos:0 < p₁.1:=Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2:p₁.2=p₂.2:=mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hdiv_eq,Finset.sum_image hinj,Finset.sum_product]
        have : ∑ x∈a.divisors,∑ y∈b.divisors,(f (x*y):ℝ) =
            ∑ x∈a.divisors,(f x:ℝ) * ∑ y∈b.divisors,(f y:ℝ):=by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [hmul,Int.cast_mul]
        rw [this,← Finset.sum_mul]
  have hg_mult:g.IsMultiplicative:=by
    refine ⟨?_,fun {a b} hcop => ?_⟩
    · simp only [g,ArithmeticFunction.coe_mk,one_ne_zero,↓reduceIte,Nat.divisors_one]
      rw [show (({1}:Finset ℕ).filter fun m => m^2∣1) = {1} by decide,
        Finset.sum_singleton,one_pow,Nat.div_one,rootCount_four_one d,Nat.cast_one]
    by_cases ha:a=0
    · subst ha; simp [g]
    · by_cases hb:b=0
      · subst hb; simp [g]
      · simp only [g,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have hbij:((a*b).divisors.filter fun m => m^2∣a*b) =
            ((a.divisors.filter fun m₁ => m₁^2∣a) ×ˢ (b.divisors.filter fun m₂ => m₂^2∣b)).image
              fun p => p.1*p.2:=by
          ext m
          simp only [Finset.mem_filter,Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨⟨hmd,_⟩,hm2⟩
            set m₁:=Nat.gcd m a
            set m₂:=Nat.gcd m b
            have hm12:m₁*m₂=m:=by rw [← hcop.gcd_mul m,Nat.gcd_eq_left hmd]
            have hm₁a:m₁∣a:=Nat.gcd_dvd_right m a
            have hm₂b:m₂∣b:=Nat.gcd_dvd_right m b
            rw [← hm12] at hm2
            have hm₁2:m₁^2∣a:=(hcop.coprime_dvd_left hm₁a |>.pow_left 2).dvd_of_dvd_mul_right
              (dvd_trans ⟨m₂^2,by ring⟩ hm2)
            have hm₂2:m₂^2∣b:=(hcop.symm.coprime_dvd_left hm₂b |>.pow_left 2).dvd_of_dvd_mul_left
              (dvd_trans ⟨m₁^2,by ring⟩ hm2)
            exact ⟨m₁,m₂,⟨⟨⟨hm₁a,ha⟩,hm₁2⟩,⟨⟨hm₂b,hb⟩,hm₂2⟩⟩,hm12⟩
          · rintro ⟨m₁,m₂,⟨⟨⟨hm₁a,_⟩,hm₁2⟩,⟨⟨hm₂b,_⟩,hm₂2⟩⟩,rfl⟩
            exact ⟨⟨mul_dvd_mul hm₁a hm₂b,mul_ne_zero ha hb⟩,
              by rw [mul_pow]; exact mul_dvd_mul hm₁2 hm₂2⟩
        have hinj:Set.InjOn (fun p:ℕ × ℕ => p.1*p.2)
            (((a.divisors.filter fun m₁ => m₁^2∣a) ×ˢ (b.divisors.filter fun m₂ => m₂^2∣b):Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe,Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hp₁ hp₂
          have h1a:=(Nat.mem_divisors.mp hp₁.1.1).1
          have h1b:=(Nat.mem_divisors.mp hp₁.2.1).1
          have h2a:=(Nat.mem_divisors.mp hp₂.1.1).1
          have h2b:=(Nat.mem_divisors.mp hp₂.2.1).1
          have hcop12:Nat.Coprime p₁.1 p₂.2:=(hcop.coprime_dvd_left h1a).coprime_dvd_right h2b
          have hcop21:Nat.Coprime p₂.1 p₁.2:=(hcop.coprime_dvd_left h2a).coprime_dvd_right h1b
          have hd1:p₁.1∣p₂.1:=hcop12.dvd_of_dvd_mul_right ⟨p₁.2,heq.symm⟩
          have hd2:p₂.1∣p₁.1:=hcop21.dvd_of_dvd_mul_right ⟨p₂.2,heq⟩
          have heq1:p₁.1=p₂.1:=Nat.dvd_antisymm hd1 hd2
          have hp1pos:0 < p₁.1:=Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2:p₁.2=p₂.2:=mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hbij,Finset.sum_image hinj,Finset.sum_product]
        have hterm:∀ m₁∈a.divisors.filter (fun m => m^2∣a),
            ∀ m₂ ∈ b.divisors.filter (fun m => m^2∣b),
              (rootCount (4*d) (a*b/(m₁*m₂)^2):ℝ) =
                (rootCount (4*d) (a/m₁^2):ℝ)*(rootCount (4*d) (b/m₂^2):ℝ):=by
          intro m₁ hm₁ m₂ hm₂
          obtain ⟨h1d,h12⟩:=Finset.mem_filter.mp hm₁
          obtain ⟨h2d,h22⟩:=Finset.mem_filter.mp hm₂
          obtain ⟨a',ha'⟩:=h12
          obtain ⟨b',hb'⟩:=h22
          have hm1pos:0 < m₁^2:=pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h1d).1 (Nat.pos_of_ne_zero ha)) 2
          have hm2pos:0 < m₂^2:=pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h2d).1 (Nat.pos_of_ne_zero hb)) 2
          have ha'pos:0 < a':=Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at ha'; exact ha ha'
          have hb'pos:0 < b':=Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hb'; exact hb hb'
          have hdiv1:a/m₁^2=a':=by rw [ha',Nat.mul_div_cancel_left _ hm1pos]
          have hdiv2:b/m₂^2=b':=by rw [hb',Nat.mul_div_cancel_left _ hm2pos]
          have hdiv12:a*b/(m₁*m₂)^2=a'*b':=by
            rw [ha',hb',mul_pow,show m₁^2*a'*(m₂^2*b')=(m₁^2*m₂^2)*(a'*b') by ring,
              Nat.mul_div_cancel_left _ (Nat.mul_pos hm1pos hm2pos)]
          have hcop':Nat.Coprime a' b' :=
            (hcop.coprime_dvd_left ⟨m₁^2,by rw [ha',mul_comm]⟩).coprime_dvd_right ⟨m₂^2,by rw [hb',mul_comm]⟩
          rw [hdiv1,hdiv2,hdiv12,rootCount_four_mul d a' b' hcop' ha'pos hb'pos,Nat.cast_mul]
        rw [Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => hterm m₁ hm₁ m₂ hm₂]
        simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  have hpp:∀ p k:ℕ,p.Prime → F (p^k)=g (p^k):=by
    intro p k hp
    have hpk0:p^k ≠ 0:=pow_ne_zero k hp.ne_zero
    simp only [F,g,ArithmeticFunction.coe_mk,hpk0,↓reduceIte]
    have hdiv_pk:(p^k).divisors=(Finset.range (k+1)).image (p^·):=by
      rw [Nat.divisors_prime_pow hp,Finset.map_eq_image]; rfl
    have hflhs:∑ j∈(p^k).divisors,(f j:ℝ) =
        ∑ i∈Finset.range (k+1),(f p:ℝ)^i:=by
      rw [hdiv_pk,Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun i _ => by rw [hpow,Int.cast_pow]
    have hgrhs:∑ m∈(p^k).divisors.filter (fun m => m^2∣p^k),(rootCount (4*d) (p^k/m^2):ℝ) =
        ∑ j∈Finset.range (k/2+1),(rootCount (4*d) (p^(k-2*j)):ℝ):=by
      have hfilt:(p^k).divisors.filter (fun m => m^2∣p^k) =
          (Finset.range (k/2+1)).image (p^·):=by
        ext m
        simp only [Finset.mem_filter,hdiv_pk,Finset.mem_image,Finset.mem_range]
        constructor
        · rintro ⟨⟨j,hj,rfl⟩,h2⟩
          rw [← pow_mul,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
          exact ⟨j,by omega,rfl⟩
        · rintro ⟨j,hj,rfl⟩
          exact ⟨⟨j,by omega,rfl⟩,by rw [← pow_mul]; exact pow_dvd_pow p (by omega)⟩
      rw [hfilt,Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul,Nat.pow_div (by omega) hp.pos,mul_comm j 2]
    rw [hflhs,hgrhs]
    by_cases hpd:p∣4*d
    · have hj0:f p=0:=by
        by_cases hp2:p=2
        · rwa [hp2]
        have hpd':p∣d:=(hp.dvd_mul.mp hpd).resolve_left (by
          intro h
          have hpdiv:p∣2:=hp.dvd_of_dvd_pow (n:=2) h
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv))
        have:NeZero p:=⟨hp.ne_zero⟩
        rw [hpval p hp hp2,jacobiSym.eq_zero_iff_not_coprime]
        change (-(d:ℤ)).natAbs.gcd p ≠ 1
        rw [Int.natAbs_neg,Int.natAbs_natCast,Nat.gcd_eq_right hpd']
        exact hp.ne_one
      rw [hj0,Int.cast_zero]
      have hlhs1:∑ i∈Finset.range (k+1),(0:ℝ)^i=1:=by
        rw [Finset.sum_eq_single 0] <;> simp (config:={ contextual:=true }) [zero_pow]
      rw [hlhs1]
      rw [Finset.sum_eq_single (k/2)]
      · rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · rw [show (r+r)/2=r by omega,show r+r-2*r=0 by omega,pow_zero,
            rootCount_four_one d]; simp
        · rw [show (2*r+1)/2=r by omega,show 2*r+1-2*r=1 by omega,
            rootCount_four_prime_pow_dvd hd hd_sf hp hpd 1 le_rfl]; simp
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hge2:2 ≤ k-2*j:=by omega
        rw [rootCount_four_prime_pow_dvd hd hd_sf hp hpd _ (by omega),if_neg (by omega)]; simp
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    · have hp2 : p ≠ 2:=by rintro rfl; exact hpd (dvd_mul_of_dvd_left (by decide) d)
      have hnd:¬ p∣d:=fun h => hpd (dvd_mul_of_dvd_right h 4)
      have hne0:jacobiSym (-(d:ℤ)) p ≠ 0:=by
        apply jacobiSym.ne_zero
        change (-(d:ℤ)).natAbs.gcd p=1
        rw [Int.natAbs_neg,Int.natAbs_natCast]
        exact (hp.coprime_iff_not_dvd.mpr hnd).symm
      rw [hpval p hp hp2]
      rcases jacobiSym.trichotomy (-(d:ℤ)) p with h0 | h1 | hm1
      · exact absurd h0 hne0
      · rw [h1, Int.cast_one]
        simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
        rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · rw [show (r+r)/2=r by omega,Finset.sum_range_succ,show r+r-2*r=0 by omega,
            pow_zero,rootCount_four_one d]
          have hrest:∑ j∈Finset.range r,(rootCount (4*d) (p^(r+r-2*j)):ℝ)=2*(r:ℝ):=by
            have:∀ j∈Finset.range r,(rootCount (4*d) (p^(r+r-2*j)):ℝ)=2:=by
              intro j hj; rw [Finset.mem_range] at hj
              rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega),if_pos h1]; simp
            rw [Finset.sum_congr rfl this,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
          rw [hrest]; push_cast; ring
        · rw [show (2*r+1)/2=r by omega]
          have hall:∀ j∈Finset.range (r+1),(rootCount (4*d) (p^(2*r+1-2*j)):ℝ)=2:=by
            intro j hj; rw [Finset.mem_range] at hj
            rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega),if_pos h1]; simp
          rw [Finset.sum_congr rfl hall,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring
      · rw [hm1]
        have hlhs_val:∑ i∈Finset.range (k+1),((-1:ℤ):ℝ)^i=if Even k then 1 else 0:=by
          clear hdiv_pk hflhs hgrhs hpk0
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ,ih]
            rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
            · have hev:Even (r+r):=⟨r,rfl⟩
              have hnev:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
              have hpow:(-1:ℝ)^(r+r+1) = -1:=by rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
              simp [hev,hnev,hpow]
            · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
              have hev:Even (2*r+1+1):=⟨r+1,by omega⟩
              have hpow:(-1:ℝ)^(2*r+1+1)=1:=by rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
              simp [hev,hnev,hpow]
        rw [hlhs_val]
        rcases Nat.even_or_odd k with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · have hev:Even (r+r):=⟨r,rfl⟩
          rw [if_pos hev,show (r+r)/2=r by omega,Finset.sum_eq_single r]
          · rw [show r+r-2*r=0 by omega,pow_zero,rootCount_four_one d]; simp
          · intro j hj hne
            rw [Finset.mem_range] at hj
            rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega),if_neg (by omega)]; simp
          · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
        · have hnev:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
          rw [if_neg hnev]
          refine (Finset.sum_eq_zero fun j hj => ?_).symm
          rw [Finset.mem_range] at hj
          rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega),if_neg (by omega)]; simp
  rw [hf_mult.multiplicative_factorization F (by omega),hg_mult.multiplicative_factorization g (by omega)]
  exact Finset.prod_congr rfl fun p hp => hpp p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))
theorem class_number_lower_bound4 {d:ℕ} [NeZero d] (hd_gt:1 < d)
    (hd_sf:Squarefree d) (hd_mod:d % 4=1) :
    (Real.sqrt ((4*d:ℕ):ℝ)/8)*(DirichletCharacter.LFunction (E940.Siegel.twist d hd_gt) 1).re ≤
      ((reducedForms (4*d)).card:ℝ):=by
  have hd_pos:0 < 4*d:=by omega
  let χ:=E940.Siegel.twist d hd_gt
  have hχne:χ ≠ 1:=E940.Siegel.twist_ne_one hd_sf hd_mod hd_gt
  have hχ2:χ^2=1:=E940.Siegel.twist_sq_eq_one d hd_gt
  have hlim:=E940.Siegel.tendsto_conv_one_char χ hχne hχ2
  let C_err:ℝ:=∑ f∈reducedForms (4*d),(2*Real.sqrt (4*(f.a:ℝ)/((4*d:ℕ):ℝ))+2/Real.sqrt (f.a:ℝ))
  let R:ℝ:=((reducedForms (4*d)).card:ℝ)
  have hupper:∀ X:ℕ,1 ≤ X →
      (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ) ≤
        (8/Real.sqrt ((4*d:ℕ):ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ):=by
    intro X hX
    have hXpos:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX
    have hnum:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) ≤
        (8/Real.sqrt ((4*d:ℕ):ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=by
      have h1:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
          ∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount (4*d) (n/m^2):ℝ):=by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1:1 ≤ n:=(Finset.mem_Icc.mp hn).1
        rw [← conv_eq_sum_sq_div_rootCount4 hd_sf hd_mod (E940.Siegel.twistVal d)
          (E940.Siegel.twistVal_one d) (E940.Siegel.twistVal_mul d)
          (E940.Siegel.twistVal_two d) (E940.Siegel.twistVal_prime hd_mod) n hn1]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [χ,E940.Siegel.twist_apply_nat]
      have h2:(∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (fun m => m^2∣n),(rootCount (4*d) (n/m^2):ℝ)) ≤
          ∑ f∈reducedForms (4*d),∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ):=by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun n hn => ?_
        exact_mod_cast sum_sq_div_rootCount_le_repForm hd_pos n (Finset.mem_Icc.mp hn).1
      have h3:(∑ f∈reducedForms (4*d),∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤
          ∑ f ∈ reducedForms (4*d),((8/Real.sqrt ((4*d:ℕ):ℝ))*(X:ℝ) +
            (2*Real.sqrt (4*(f.a:ℝ)/((4*d:ℕ):ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1) :=
        Finset.sum_le_sum fun f hf => sum_repForm_le_ellipse hd_pos ((mem_reducedForms_iff hd_pos f).mp hf) X hX
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_mul] at h3
      dsimp only [R,C_err]
      linarith
    have hmul_sq:C_err/Real.sqrt (X:ℝ)*(X:ℝ)=C_err*Real.sqrt (X:ℝ):=by
      have hsqpos:0 < Real.sqrt (X:ℝ):=Real.sqrt_pos.mpr hXpos
      rw [div_mul_eq_mul_div,div_eq_iff hsqpos.ne',mul_assoc,Real.mul_self_sqrt hXpos.le]
    rw [div_le_iff₀ hXpos]
    calc _ ≤ (8/Real.sqrt ((4*d:ℕ):ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=hnum
      _ = ((8/Real.sqrt ((4*d:ℕ):ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))*(X:ℝ):=by
        rw [add_mul,add_mul,div_mul_cancel₀ _ hXpos.ne',hmul_sq]
  have hlim_rhs:Tendsto (fun X:ℕ => (8/Real.sqrt ((4*d:ℕ):ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))
      atTop (𝓝 ((8/Real.sqrt ((4*d:ℕ):ℝ))*R+0+0)):=by
    refine (tendsto_const_nhds.add ?_).add ?_
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_err
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul R
  rw [add_zero,add_zero] at hlim_rhs
  have hle:(DirichletCharacter.LFunction χ 1).re ≤ (8/Real.sqrt ((4*d:ℕ):ℝ))*R :=
    le_of_tendsto_of_tendsto hlim hlim_rhs (by filter_upwards [Filter.eventually_ge_atTop 1] with X hX; exact hupper X hX)
  have hsqd:0 < Real.sqrt ((4*d:ℕ):ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num:(0:ℝ) < 8)]
  have h1:=mul_le_mul_of_nonneg_left hle hsqd.le
  have hcancel:Real.sqrt ((4*d:ℕ):ℝ)*(8/Real.sqrt ((4*d:ℕ):ℝ)*R)=8*R:=by field_simp
  linarith
end BQF
end E940.ClassNumber
end ModClassNumber
namespace E940.Hurwitz
open E940.QuaternionLift E940.QuaternionLift.HQ E940.ClassNumber
open Finset
private lemma ofInt_add (m n:ℤ):ofInt (m+n)=ofInt m+ofInt n:=by
  apply HQ.ext <;> simp [mul_add]
private lemma ofInt_sub (m n:ℤ):ofInt (m-n)=ofInt m-ofInt n:=by
  apply HQ.ext <;> simp [mul_sub]
private lemma ofInt_ne {m:ℤ} (h:0 < m):ofInt m ≠ 0:=by
  intro he
  have:=congrArg HQ.a he
  simp at this
  omega
private lemma mod_four (a:ℤ):a^2 % 4=a % 2:=by
  have hh:a=a % 2+2*(a/2):=(Int.emod_add_mul_ediv _ _).symm
  have h:a^2=(a%2)^2+4*((a%2)*(a/2)+(a/2)^2):=by
    conv => lhs; rw [hh]
    ring
  rw [h,Int.add_mul_emod_self_left]
  rcases (show a%2=0∨a%2=1 by omega) with he|he <;> rw [he] <;> decide
private structure Model (D:ℕ) (s q:HQ):Prop where
  pos:0 < D
  disc:q.a^2+(D:ℤ)=4*(norm q:ℤ)
  scale:∃ t n:ℤ,ofInt t*q=ofInt n+s
  center:∀ {w:HQ},w*s=s*w → ∃ a b:ℤ,w=ofInt a+ofInt b*q
private lemma norm_combo {s q:HQ} {D:ℕ} (m:Model D s q) (a b:ℤ) :
    4*(norm (ofInt a+ofInt b*q):ℤ)=(2*a+q.a*b)^2+D*b^2:=by
  have hd:=m.disc
  rw [four_mul_norm] at hd
  rw [four_mul_norm]
  simp only [add_a,add_b,add_c,add_d,ofInt_a,ofInt_b,ofInt_c,ofInt_d,ofInt_mul]
  linear_combination -b^2*hd
private lemma centralizer {d:ℕ} (hd_sf:Squarefree d)
    {x y z:ℤ} (hs:x^2+y^2+z^2=(d:ℤ))
    {w:HQ} (hw:w*ofVec x y z=ofVec x y z*w) :
    ∃ b:ℤ,w.b=b*x∧w.c=b*y∧w.d=b*z∧w.a^2+(d:ℤ)*b^2=4*(norm w:ℤ):=by
  have hby:w.b*y=w.c*x:=by
    have h:=two_mul_d w (ofVec x y z)
    rw [hw,two_mul_d] at h
    simp only [ofVec] at h
    linarith
  have hbz:w.b*z=w.d*x:=by
    have h:=two_mul_c w (ofVec x y z)
    rw [hw,two_mul_c] at h
    simp only [ofVec] at h
    linarith
  have hcz:w.c*z=w.d*y:=by
    have h:=two_mul_b w (ofVec x y z)
    rw [hw,two_mul_b] at h
    simp only [ofVec] at h
    linarith
  let u:=w.b*x+w.c*y+w.d*z
  have hu:u^2=(d:ℤ)*(w.b^2+w.c^2+w.d^2):=by
    dsimp only [u]
    rw [← hs]
    linear_combination -(w.b*y-w.c*x)*hby-(w.b*z-w.d*x)*hbz-(w.c*z-w.d*y)*hcz
  have hdvd:(d:ℤ)∣u:=by
    have hi:(d:ℤ)∣u^2:=⟨_,hu⟩
    have hnat:=Int.natAbs_dvd_natAbs.mpr hi
    rw [Int.natAbs_natCast,Int.natAbs_pow] at hnat
    have:=(hd_sf.dvd_pow_iff_dvd (by decide:(2:ℕ) ≠ 0)).mp hnat
    exact Int.natAbs_dvd_natAbs.mp (by simpa using this)
  obtain ⟨b,hb⟩:=hdvd
  have hd:(d:ℤ) ≠ 0:=by exact_mod_cast hd_sf.ne_zero
  have hwx:w.b=b*x:=by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.b*hs+x*hb+y*hby+z*hbz
  have hwy:w.c=b*y:=by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.c*hs+y*hb-x*hby+z*hcz
  have hwz:w.d=b*z:=by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.d*hs+z*hb-x*hbz-y*hcz
  refine ⟨b,hwx,hwy,hwz,?_⟩
  rw [four_mul_norm,hwx,hwy,hwz,← hs]
  ring
private lemma first_model {d:ℕ} (hd_sf:Squarefree d) (hd_mod:d%4=1)
    {x y z:ℤ} (hs:x^2+y^2+z^2=(d:ℤ)) :
    Model (4*d) (ofVec x y z) (ofVec x y z):=by
  refine ⟨by omega,?_,⟨1,0,by rw [ofInt_one,one_mul,show ofInt 0=0 by rfl,zero_add]⟩,?_⟩
  · rw [norm_ofVec,hs]
    simp [ofVec]
  intro w hw
  obtain ⟨b,hwx,hwy,hwz,hn⟩:=centralizer hd_sf hs hw
  have hmod:=congrArg (fun r:ℤ => r % 4) hn
  change (w.a^2+(d:ℤ)*b^2) % 4=(4*(norm w:ℤ))%4 at hmod
  rw [Int.add_emod,mod_four,Int.mul_emod,mod_four,show (d:ℤ)%4=1 by omega,
    one_mul,Int.mul_emod_right] at hmod
  have ha:w.a=2*(w.a/2):=by omega
  have hb':b=2*(b/2):=by omega
  refine ⟨w.a/2,b/2,?_⟩
  apply HQ.ext <;> simp only [add_a,add_b,add_c,add_d,ofInt_a,ofInt_b,
    ofInt_c,ofInt_d,ofInt_mul,ofVec]
  · linarith
  · rw [hwx]; linear_combination x*hb'
  · rw [hwy]; linear_combination y*hb'
  · rw [hwz]; linear_combination z*hb'
private lemma second_model {d:ℕ} (hd_sf:Squarefree d) (hd_mod:d%8=3)
    {x y z:ℤ} (hs:x^2+y^2+z^2=(d:ℤ)) :
    ∃ q:HQ,Model d (ofVec x y z) q:=by
  have h4:=congrArg (fun r:ℤ => r % 4) hs
  change (x^2+y^2+z^2)%4=(d:ℤ)%4 at h4
  rw [Int.add_emod,Int.add_emod (x^2),mod_four,mod_four,mod_four] at h4
  let q:HQ:=⟨1,x,y,z,by omega⟩
  refine ⟨q,by omega,?_,⟨2,1,?_⟩,?_⟩
  · rw [four_mul_norm,←hs]
    dsimp only [q]
    ring
  · apply HQ.ext <;> simp [q,ofInt_mul,ofVec]
  intro w hw
  obtain ⟨b,hwx,hwy,hwz,hn⟩:=centralizer hd_sf hs hw
  have hmod:=congrArg (fun r:ℤ => r % 4) hn
  change (w.a^2+(d:ℤ)*b^2) % 4=(4*(norm w:ℤ))%4 at hmod
  rw [Int.add_emod,mod_four,Int.mul_emod,mod_four,show (d:ℤ)%4=3 by omega,
    Int.mul_emod_right] at hmod
  have ha:w.a=2*((w.a-b)/2)+b:=by omega
  refine ⟨(w.a-b)/2,b,?_⟩
  apply HQ.ext <;> simp [ofInt_mul,q,hwx,hwy,hwz]
  exact ha
private lemma combo_inj {s q:HQ} {D:ℕ} (m:Model D s q) {a b c e:ℤ}
    (h:ofInt a+ofInt b*q=ofInt c+ofInt e*q):b=e:=by
  have h0:ofInt (a-c)+ofInt (b-e)*q=0:=by
    rw [ofInt_sub,ofInt_sub,sub_mul,show ofInt a=ofInt c+ofInt e*q-ofInt b*q
      by exact eq_sub_of_add_eq h]
    abel
  have hu:=norm_combo m (a-c) (b-e)
  rw [h0,(norm_eq_zero_iff 0).mpr rfl,Nat.cast_zero] at hu
  by_contra hb
  have hD:0 < (D:ℤ):=by exact_mod_cast m.pos
  have hn:=mul_pos hD (sq_pos_of_ne_zero (sub_ne_zero.mpr hb))
  linarith [sq_nonneg (2*(a-c)+q.a*(b-e))]
private lemma scalar_dvd {s q:HQ} {D:ℕ} (m:Model D s q)
    {l n:ℤ} {g:HQ} (hz:leftDvd g (ofInt l+q))
    (hn:leftDvd g (ofInt n)):(norm g:ℤ)∣n:=by
  obtain ⟨v,hv⟩:=hz
  obtain ⟨k,hk⟩:=hn
  have hpos:0 < (norm g:ℤ):=by
    have hne:g ≠ 0:=by
      intro he
      rw [he,zero_mul] at hv
      have hbad:ofInt l+ofInt 1*q=ofInt 0+ofInt 0*q:=by
        rw [ofInt_one,one_mul,show ofInt 0=0 by rfl,zero_mul,zero_add,hv]
      exact one_ne_zero (combo_inj m hbad)
    exact_mod_cast Nat.pos_of_ne_zero (mt (norm_eq_zero_iff g).mp hne)
  have he:ofInt (norm g:ℤ)*(conj k*v) =
      ofInt n*(ofInt l+q):=by
    have hnk:=congrArg HQ.conj hk
    rw [conj_ofInt,conj_mul] at hnk
    rw [hv,hnk,mul_assoc,← mul_assoc (conj g),conj_mul_self,
      ← mul_assoc (conj k),mul_ofInt,mul_assoc]
  have hcomm:(conj k*v)*q=q*(conj k*v):=by
    apply HQ.mul_left_cancel_of_ne_zero (ofInt_ne hpos)
    rw [← mul_assoc,he,← mul_assoc,← mul_ofInt q,mul_assoc q,he,
      ← mul_assoc q,mul_ofInt q,mul_assoc,mul_assoc,
      add_mul,mul_add q,mul_ofInt q]
  have hc:(conj k*v)*s=s*(conj k*v):=by
    obtain ⟨t,c,hsc⟩:=m.scale
    rw [show s=ofInt t*q-ofInt c from eq_sub_of_add_eq' hsc.symm]
    rw [mul_sub,sub_mul,←mul_assoc,mul_ofInt,mul_ofInt (conj k*v),mul_assoc,hcomm,mul_assoc]
  obtain ⟨a,b,hab⟩:=m.center hc
  rw [hab,mul_add,← mul_assoc,ofInt_mul_ofInt,ofInt_mul_ofInt,mul_add,ofInt_mul_ofInt] at he
  exact ⟨b,(combo_inj m he).symm⟩
private lemma norm_sum (q r:HQ) :
    (norm (q+r):ℤ)=(norm q:ℤ)+(norm r:ℤ)+(q*conj r).a:=by
  have h:=four_mul_norm (q+r)
  have h':=two_mul_a q (conj r)
  simp only [add_a,add_b,add_c,add_d] at h
  simp only [conj_a,conj_b,conj_c,conj_d] at h'
  linarith [four_mul_norm q,four_mul_norm r]
private lemma exists_factor {s Q:HQ} {D:ℕ} (m:Model D s Q)
    {l a c:ℤ} (ha:0<a) (hc:(norm (ofInt l+Q):ℤ)=a*c) :
    ∃ g v:HQ,(norm g:ℤ)=a∧ofInt l+Q=g*v:=by
  let q:=ofInt l+Q
  have hq:(norm q:ℤ)=a*c:=hc
  obtain ⟨g,u,v,he,hu,hv⟩:=right_ideal_gcd (ofInt a) q (Or.inl (ofInt_ne ha))
  have hg1:(norm g:ℤ)∣a:=scalar_dvd m hv hu
  have hg2:a∣(norm g:ℤ):=by
    have ha':(norm (ofInt a):ℤ)=a^2:=by
      have hh:=four_mul_norm (ofInt a)
      simp only [ofInt_a,ofInt_b,ofInt_c,ofInt_d] at hh
      linarith
    rw [he,norm_sum,norm_mul,norm_mul,Nat.cast_mul,Nat.cast_mul,ha',hq,
      mul_assoc (ofInt a),ofInt_mul]
    exact ⟨a*(norm u:ℤ)+c*(norm v:ℤ)+(u*conj (q*v)).a,by dsimp; ring⟩
  have heq:(norm g:ℤ)=a :=
    le_antisymm (Int.le_of_dvd ha hg1) (Int.le_of_dvd (by
      have hg0:(norm g:ℤ) ≠ 0:=fun h => (by
        rw [h,zero_dvd_iff] at hg1
        exact ha.ne' hg1)
      omega) hg2)
  obtain ⟨w,hw⟩:=hv
  exact ⟨g,w,heq,hw⟩
private def mid {D:ℕ} (q:HQ) (f:BQF D):=(f.b-q.a)/2
private lemma middle {s q:HQ} {D:ℕ} (m:Model D s q) (f:BQF D) :
    f.b=2*mid q f+q.a∧(norm (ofInt (mid q f)+q):ℤ)=f.a*f.c:=by
  have h4:4∣f.b^2-q.a^2:=⟨f.a*f.c-norm q,by linarith [f.hdisc,m.disc]⟩
  have hm:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h4)
  rw [mod_four,mod_four] at hm
  have hb:f.b=2*mid q f+q.a:=by unfold mid; omega
  have hn:=norm_combo m (mid q f) 1
  rw [ofInt_one,one_mul,mul_one,one_pow,mul_one,←hb] at hn
  exact ⟨hb,by linarith [f.hdisc]⟩
private def Rel {D:ℕ} (s q:HQ) (f:BQF D) (t:HQ) (g:HQ):Prop :=
  (norm g:ℤ)=f.a∧leftDvd g (ofInt (mid q f)+q)∧s*g=g*t
private lemma associate_form {d D:ℕ} {x y z:ℤ} {q:HQ}
    (m:Model D (ofVec x y z) q) (hs:x^2+y^2+z^2=(d:ℤ)) (f:BQF D) :
    ∃ (g:HQ) (p:ℤ × ℤ × ℤ),p∈rep3Z d ∧
      Rel (ofVec x y z) q f (ofVec p.1 p.2.1 p.2.2) g:=by
  obtain ⟨g,w,hg,hw⟩:=exists_factor m f.ha (middle m f).2
  obtain ⟨r,n,hr⟩:=m.scale
  let v:=ofInt r*w
  let u:=r*mid q f+n
  have hv:ofInt u+ofVec x y z=g*v:=by
    dsimp only [u,v]
    rw [←mul_assoc,mul_ofInt,mul_assoc,←hw,mul_add,hr,ofInt_mul_ofInt,ofInt_add,add_assoc]
  let t:=v*g-ofInt u
  have he:ofVec x y z*g=g*t:=by
    dsimp only [t]
    rw [mul_sub,←mul_assoc,←hv,add_mul,mul_ofInt]
    abel
  have ht:t.a=0:=by
    have h1:=two_mul_a v g
    have h2:=two_mul_a g v
    rw [←hv] at h2
    dsimp only [t]
    simp only [sub_a,add_a,ofInt_a,ofVec] at h2 ⊢
    linarith
  have hnorm:(norm t:ℤ)=d:=by
    have h:=congrArg (fun q => (norm q:ℤ)) he
    rw [norm_mul,norm_mul,Nat.cast_mul,Nat.cast_mul,hg,norm_ofVec,hs,mul_comm (d:ℤ)] at h
    exact (mul_left_cancel₀ f.ha.ne' h).symm
  let p:=(t.b/2,t.c/2,t.d/2)
  have hp:t=ofVec p.1 p.2.1 p.2.2:=by
    have hpar:=t.par
    apply HQ.ext <;> dsimp only [p,ofVec] <;> omega
  refine ⟨g,p,?_,hg,⟨w,hw⟩,?_⟩
  · rw [hp,norm_ofVec] at hnorm
    exact (mem_rep3Z_iff d p).mpr hnorm
  · rwa [←hp]
private lemma cross_commutes {x y z x' y' z':ℤ} {g h:HQ}
    (hg:ofVec x y z*g=g*ofVec x' y' z')
    (hh:ofVec x y z*h=h*ofVec x' y' z') :
    g*conj h*ofVec x y z=ofVec x y z*(g*conj h):=by
  have hcc (u v w:ℤ):conj (ofVec u v w) = -ofVec u v w:=by
    apply HQ.ext <;> simp [ofVec]
  have he:=congrArg HQ.conj hh
  rw [conj_mul,conj_mul,hcc,hcc,mul_neg,neg_mul,neg_inj] at he
  rw [mul_assoc,he,←mul_assoc,←hg,mul_assoc]
private lemma length_bound {d:ℕ} {f:BQF d} (hf:f.isReduced)
    {t b u:ℤ} (hu:0 < u) (he:u=f.a*t^2+f.b*t*b+f.c*b^2) :
    f.a ≤ u∧(b ≠ 0 → f.c ≤ u):=by
  obtain ⟨hb,hac⟩:=hf
  have ha:=f.ha
  by_cases hb0:b=0
  · rw [hb0] at he
    have ht:t ≠ 0:=by intro ht; rw [ht] at he; simp at he; omega
    have ht1:1 ≤ t^2:=by rcases lt_or_gt_of_ne ht with h|h <;> nlinarith
    exact ⟨by nlinarith,fun h => (h hb0).elim⟩
  have hb1:1 ≤ b^2:=by rcases lt_or_gt_of_ne hb0 with h|h <;> nlinarith
  have hc:f.c ≤ u:=by
    have hm:0 ≤ (f.c-f.a)*(b^2-1):=mul_nonneg (by omega) (by omega)
    rcases le_total 0 (t*b) with h|h
    · have h1:1 ≤ t^2-t*b+b^2:=by
        have h0:0 < t^2-t*b+b^2:=by nlinarith [sq_nonneg (t-b)]
        omega
      have h2:=mul_le_mul_of_nonneg_right (abs_le.mp hb).1 h
      have h3:=mul_le_mul_of_nonneg_left h1 ha.le
      linarith
    · have h1:1 ≤ t^2+t*b+b^2:=by
        have h0:0 < t^2+t*b+b^2:=by nlinarith [sq_nonneg (t+b)]
        omega
      have h2:=mul_le_mul_of_nonpos_right (abs_le.mp hb).2 h
      have h3:=mul_le_mul_of_nonneg_left h1 ha.le
      linarith
  exact ⟨hac.trans hc,fun _ => hc⟩
private lemma compare_norm {D:ℕ} {s q t g h:HQ} (m:Model D s q)
    {f f':BQF D} (hf:f.isReduced)
    (hg:Rel s q f t g) (hh:Rel s q f' t h)
    {a b:ℤ} (he:g*conj h=ofInt a+ofInt b*q) :
    f.a ≤ f'.a∧(b ≠ 0 → f.c ≤ f'.a):=by
  have hm:(norm g:ℤ)∣a-b*(mid q f):=by
    obtain ⟨v,hv⟩:=hg.2.1
    apply scalar_dvd m hg.2.1
    refine ⟨conj h-v*ofInt b,?_⟩
    rw [mul_sub,←mul_assoc,←hv,he,mul_ofInt (ofInt (mid q f) + _),mul_add,
      ofInt_mul_ofInt,ofInt_sub]
    abel
  rw [hg.1] at hm
  obtain ⟨k,hk⟩:=hm
  have hn:=norm_combo m a b
  rw [←he,norm_mul,norm_conj,Nat.cast_mul,hg.1,hh.1] at hn
  apply length_bound (t:=k) hf f'.ha
  apply mul_left_cancel₀ f.ha.ne'
  have hmid:2*a+q.a*b=2*f.a*k+f.b*b:=by
    linear_combination 2*hk-b*(middle m f).1
  rw [hmid] at hn
  apply mul_left_cancel₀ (by decide:(4:ℤ) ≠ 0)
  linear_combination hn-b^2*f.hdisc
private lemma agree_divisor {g h:HQ} {a:ℤ} (he:g*conj h=ofInt a)
    (hpos:0 < (norm h:ℤ)) (hn:(norm g:ℤ)=(norm h:ℤ)) :
    g=h∨g = -h:=by
  have ha:a^2=(norm h:ℤ)^2:=by
    have hm:=four_mul_norm (ofInt a)
    simp only [ofInt_a,ofInt_b,ofInt_c,ofInt_d] at hm
    rw [←he,norm_mul,norm_conj,Nat.cast_mul,hn] at hm
    linarith
  have h1:g*ofInt (norm h:ℤ)=ofInt a*h:=by
    rw [←he,mul_assoc,conj_mul_self]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h2|h2
  · left
    apply HQ.mul_right_cancel_of_ne_zero (ofInt_ne hpos)
    rw [h1,h2,mul_ofInt h]
  · right
    apply HQ.mul_right_cancel_of_ne_zero (ofInt_ne hpos)
    have hneg (n:ℤ):ofInt (-n) = -ofInt n:=by apply HQ.ext <;> simp
    rw [h1,h2,hneg,neg_mul,neg_mul,mul_ofInt h]
private lemma equal_forms {D:ℕ} {x y z:ℤ} {q:HQ}
    (m:Model D (ofVec x y z) q) {t:ℤ × ℤ × ℤ} {g h:HQ}
    {f f':BQF D} (hf:f.isReduced) (hf':f'.isReduced)
    (hg:Rel (ofVec x y z) q f (ofVec t.1 t.2.1 t.2.2) g)
    (hh:Rel (ofVec x y z) q f' (ofVec t.1 t.2.1 t.2.2) h)
    (hsgn:f.b < 0↔f'.b < 0):f=f':=by
  obtain ⟨a,b,he⟩:=m.center (cross_commutes hg.2.2 hh.2.2)
  have he':h*conj g=ofInt (a+b*q.a)+ofInt (-b)*q:=by
    have hec:=congrArg HQ.conj he
    rw [conj_mul,conj_conj,conj_add,conj_ofInt,conj_mul,conj_ofInt,mul_ofInt] at hec
    rw [hec]
    apply HQ.ext <;> simp [ofInt_mul]
    ring
  have h1:=compare_norm m hf hg hh he
  have h2:=compare_norm m hf' hh hg he'
  have ha:=le_antisymm h1.1 h2.1
  have hb:f.b=f'.b:=by
    by_cases hz:b=0
    · rw [hz,show ofInt 0=0 by rfl,zero_mul,add_zero] at he
      have hegh:=agree_divisor he (by rw [hh.1]; exact f'.ha) (by rw [hg.1,hh.1,ha])
      have hdiv:f.a∣mid q f-mid q f':=by
        obtain ⟨v,hv⟩:=hg.2.1
        obtain ⟨w,hw⟩:=hh.2.1
        rw [←hg.1]
        apply scalar_dvd m hg.2.1
        have hpre:ofInt (mid q f-mid q f')=g*v-h*w:=by
          rw [←hv,←hw,ofInt_sub]
          abel
        rw [hpre]
        rcases hegh with hgh | hgh
        · exact ⟨v-w,by rw [hgh,mul_sub]⟩
        · exact ⟨v+w,by rw [hgh,mul_add,neg_mul,neg_mul]; abel⟩
      have hm:=(middle m f).1
      have hm':=(middle m f').1
      have hf1:=abs_le.mp hf.1
      have hf2:=abs_le.mp hf'.1
      have hpa:=f.ha
      have hlt:(mid q f-mid q f').natAbs < f.a.natAbs:=by omega
      have hzero:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hlt
      omega
    · have hfac:f.a=f.c:=le_antisymm hf.2 ((h1.2 hz).trans ha.ge)
      have hfac':f'.a=f'.c:=le_antisymm hf'.2 ((h2.2 (neg_ne_zero.mpr hz)).trans ha.le)
      have hsquare:f.b^2=f'.b^2:=by
        have hd:=f.hdisc
        have hd':=f'.hdisc
        rw [←hfac,ha] at hd
        rw [←hfac'] at hd'
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h|h <;> omega
  have hc:f.c=f'.c:=by
    apply mul_left_cancel₀ f'.ha.ne'
    have h:=f.hdisc
    rw [ha,hb] at h
    linarith [f'.hdisc]
  exact BQF.ext ha hb hc
private lemma r3_from_forms {d D:ℕ} {x y z:ℤ} {q:HQ}
    (m:Model D (ofVec x y z) q) (hs:x^2+y^2+z^2=(d:ℤ)) :
    (BQF.reducedForms D).card ≤ 2*(rep3Z d).card:=by
  classical
  choose g p hp hgp using associate_form m hs
  let code:=fun f:BQF D => (decide (f.b<0),p f)
  have hpos:0 < D:=m.pos
  have hle:(BQF.reducedForms D).card ≤
      ((Finset.univ:Finset Bool) ×ˢ rep3Z d).card:=by
    apply Finset.card_le_card_of_injOn code
    · intro f _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,hp f⟩
    · intro f hf f' hf' he
      have hm:=(BQF.mem_reducedForms_iff hpos f).mp hf
      have hm':=(BQF.mem_reducedForms_iff hpos f').mp hf'
      have hs':=congrArg Prod.fst he
      have hp':p f=p f':=congrArg Prod.snd he
      have hh:=hgp f
      rw [hp'] at hh
      exact equal_forms m hm hm' hh (hgp f') (by simpa [code] using hs')
  simpa using hle
theorem r3_ge_class_number {d:ℕ} (hd_sf:Squarefree d) (hd_mod:d%4=1)
    (hrep:∃ x y z:ℤ,x^2+y^2+z^2=(d:ℤ)) :
    (BQF.reducedForms (4*d)).card ≤ 2*(rep3Z d).card:=by
  obtain ⟨x,y,z,hs⟩:=hrep
  exact r3_from_forms (first_model hd_sf hd_mod hs) hs
theorem r3_ge_class_number3 {d:ℕ} (hd_sf:Squarefree d) (hd_mod:d%8=3)
    (hrep:∃ x y z:ℤ,x^2+y^2+z^2=(d:ℤ)) :
    (BQF.reducedForms d).card ≤ 2*(rep3Z d).card:=by
  obtain ⟨x,y,z,hs⟩:=hrep
  obtain ⟨q,m⟩:=second_model hd_sf hd_mod hs
  exact r3_from_forms m hs
end E940.Hurwitz
section SquarefreeLower
open E940.Siegel E940.ClassNumber.BQF
open E940.QuaternionLift.HQ (rep3Z mem_rep3Z_iff)
namespace E940.Main
private lemma admit_three {d:ℕ} (hodd:Odd d) (h7:d % 8 ≠ 7) :
    ∃ x y z:ℤ,x^2+y^2+z^2=(d:ℤ):=by
  obtain ⟨x,y,z,he⟩:=FiveAdicLegendre.natural940 d (by
    intro a b ha
    cases a with
    | zero => simp only [pow_zero,one_mul] at ha; omega
    | succ k =>
      rw [pow_succ,mul_comm (4^k),mul_assoc] at ha
      obtain ⟨r,hr⟩:=hodd
      omega)
  exact ⟨x,y,z,by exact_mod_cast he.symm⟩
private lemma compare_sizes {D d:ℕ} (hd:1 ≤ d) (hle:d ≤ D) (hhi:D ≤ 4*d)
    {C ε L N:ℝ} (hC:0 < C) (hε:0 < ε)
    (hL:C*(D:ℝ)^(-ε) ≤ L)
    (hN:Real.sqrt (D:ℝ)/8*L ≤ 2*N) :
    C*(4:ℝ)^(-ε)/16*(d:ℝ)^((1:ℝ)/2-ε) ≤ N:=by
  have hdpos:(0:ℝ) < d:=by exact_mod_cast hd
  have hDpos:(0:ℝ) < D:=by exact_mod_cast (show 0 < D by omega)
  have h₁:Real.sqrt d ≤ Real.sqrt D:=Real.sqrt_le_sqrt (by exact_mod_cast hle)
  have h₂:(4*(d:ℝ))^(-ε) ≤ (D:ℝ)^(-ε) :=
    Real.rpow_le_rpow_of_nonpos hDpos (by exact_mod_cast hhi) (by linarith)
  have h₃:Real.sqrt d*(C*((4*(d:ℝ))^(-ε))) ≤ Real.sqrt D*L :=
    mul_le_mul h₁ ((mul_le_mul_of_nonneg_left h₂ hC.le).trans hL) (by positivity) (by positivity)
  rw [Real.mul_rpow (by norm_num) hdpos.le] at h₃
  rw [sub_eq_add_neg,Real.rpow_add hdpos,← Real.sqrt_eq_rpow]
  linarith
set_option maxHeartbeats 600000 in
theorem squarefree_lower :
    ∀ ε:ℝ,0 < ε → ∃ C:ℝ,0 < C ∧ ∀ d:ℕ,Squarefree d → Odd d → d % 8 ≠ 7 →
      C*(d:ℝ)^((1:ℝ)/2-ε) ≤ ((rep3Z d).card:ℝ):=by
  intro ε hε
  obtain ⟨q,hq,χ,C,hC,hbound⟩:=uniform_siegel ε hε
  let c:=C*(4:ℝ)^(-ε)/16
  have hc:0 < c:=by unfold c; positivity
  have hqpos:=NeZero.pos q
  refine ⟨min c (1/(q*4:ℝ)),lt_min hc (by positivity),?_⟩
  intro d hsf ho h7
  have hd:1 ≤ d:=Nat.pos_of_ne_zero hsf.ne_zero
  have hdpos:0 < (d:ℝ):=by exact_mod_cast hd
  have hr:=admit_three ho h7
  by_cases hsmall:d ≤ q*4
  · obtain ⟨x,y,z,hxyz⟩:=hr
    have hcard:1 ≤ (rep3Z d).card :=
      Finset.card_pos.mpr ⟨(x,y,z),(mem_rep3Z_iff _ _).mpr hxyz⟩
    have hdq:(d:ℝ) ≤ q*4:=by exact_mod_cast hsmall
    calc
      _ ≤ 1/(q*4:ℝ)*(d:ℝ)^((1:ℝ)/2-ε) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 1/(q*4:ℝ)*d:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ d by exact_mod_cast hd)
          (show (1:ℝ)/2-ε ≤ 1 by linarith)
      _ ≤ 1:=by rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; simpa using hdq
      _ ≤ _:=by exact_mod_cast hcard
  have hgt:1 < d:=by omega
  have:NeZero d:=⟨by omega⟩
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
  by_cases hm:d % 8=3
  · have hc₃:=class_number_lower_bound hgt hsf hm
    have hcount:((reducedForms d).card:ℝ) ≤ 2*((rep3Z d).card:ℝ):=by
      exact_mod_cast E940.Hurwitz.r3_ge_class_number3 hsf hm hr
    exact compare_sizes hd (le_refl d) (by omega) hC hε
      (hbound d (jacobiChar d hgt) (jacobiChar_ne_one hsf ho hgt)
        (jacobiChar_sq_eq_one _ _) (jacobiChar_prod_ne_one hsf ho (by omega) χ))
      (hc₃.trans hcount)
  · have hm4:d % 4=1:=by have:=Nat.odd_iff.mp ho; omega
    have hc₄:=class_number_lower_bound4 hgt hsf hm4
    have hcount:((reducedForms (4*d)).card:ℝ) ≤ 2*((rep3Z d).card:ℝ):=by
      exact_mod_cast E940.Hurwitz.r3_ge_class_number hsf hm4 hr
    exact compare_sizes hd (by omega:d ≤ 4*d) (le_refl _) hC hε
      (hbound (4*d) (twist d hgt) (twist_ne_one hsf hm4 hgt)
        (twist_sq_eq_one _ _) (twist_prod_ne_one hsf ho (by omega) χ hgt))
      (hc₄.trans hcount)
lemma card_signed_triples (n:ℕ) :
    Nat.card {v:ℤ × ℤ × ℤ // v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)} =
      (rep3Z n).card:=by
  have h:=Equiv.subtypeEquivRight (fun v => (mem_rep3Z_iff n v).symm)
  rw [Nat.card_congr h,Nat.card_eq_fintype_card,Fintype.card_coe]
end E940.Main
end SquarefreeLower
end LowerBlock
namespace SphereWalk
abbrev V (R:Type):=Fin 3 → R
section Algebra
variable {R:Type} [CommRing R]
def dot (x y:V R):R:=x 0*y 0+x 1*y 1+x 2*y 2
def N (x:V R):R:=dot x x
def cr (x y:V R):V R :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]
theorem dot_cr_left (x y:V R):dot x (cr x y)=0:=by simp [dot,cr]; ring
theorem dot_cr_right (x y:V R):dot y (cr x y)=0:=by simp [dot,cr]; ring
theorem lagrange (x y:V R):N (cr x y)=N x*N y-dot x y^2:=by
  simp [N,dot,cr]; ring
theorem dot_symm (x y:V R):dot x y=dot y x:=by unfold dot; ring
theorem dot_smul (x y:V R) (c:R):dot x (c • y)=c*dot x y:=by
  simp [dot]; ring
theorem dot_smul_left (x y:V R) (c:R):dot (c • x) y=c*dot x y:=by
  simp [dot]; ring
theorem N_smul (x:V R) (c:R):N (c • x)=c^2*N x:=by
  simp [N,dot]; ring
theorem cr_smul (x y:V R) (c:R):cr x (c • y)=c • cr x y:=by
  funext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_smul₂ (x y:V R) (c:R):cr (c • x) (c • y)=c^2 • cr x y:=by
  funext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_cr (x y z:V R) :
    cr x (cr y z)=dot x z • y-dot x y • z:=by
  funext i; fin_cases i <;> simp [cr,dot] <;> ring
end Algebra
abbrev L:=Fin 6
def A {R:Type} [CommRing R] (i:L) (x:V R):V R :=
  match i.val with
  | 0 => ![5*x 0,3*x 1+4*x 2,4*x 1-3*x 2]
  | 1 => ![5*x 0,3*x 1-4*x 2,-4*x 1-3*x 2]
  | 2 => ![4*x 2-3*x 0,5*x 1,3*x 2+4*x 0]
  | 3 => ![-4*x 2-3*x 0,5*x 1,3*x 2-4*x 0]
  | 4 => ![3*x 0+4*x 1,4*x 0-3*x 1,5*x 2]
  | _ => ![3*x 0-4*x 1,-4*x 0-3*x 1,5*x 2]
section Action
variable {R:Type} [CommRing R]
theorem Asmul (i:L) (c:R) (x:V R):A i (c • x)=c • A i x:=by
  funext j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
theorem AA (i:L) (x:V R):A i (A i x)=(25:R) • x:=by
  funext j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
theorem NA (i:L) (x:V R):N (A i x)=25*N x:=by
  fin_cases i <;> simp [A,N,dot] <;> ring
theorem crA (i:L) (x y:V R) :
    cr (A i x) (A i y)=(-5:R) • A i (cr x y):=by
  funext j; fin_cases i <;> fin_cases j <;> simp [A,cr] <;> ring
end Action
abbrev F:=ZMod 5
set_option maxHeartbeats 0 in
theorem f_two (x:V F) (h:N x=1∨N x=4) :
    ∃ i j:L,i ≠ j ∧ ∀ k:L,A k x=0↔k=i∨k=j:=by
  have t : ∀ a b c:F,let x:V F:=![a,b,c];
      N x = 1∨N x=4 →
        ∃ i j:L,i ≠ j ∧ ∀ k:L,A k x=0↔k=i∨k=j:=by decide +kernel
  have he:![x 0,x 1,x 2]=x:=by funext i; fin_cases i <;> rfl
  have tt:=t (x 0) (x 1) (x 2)
  simp only [he] at tt
  exact tt h
set_option maxHeartbeats 0 in
theorem f_zero (x z:V F) (h:N x=1∨N x=4) (i j:L)
    (hi:A i x=0) (hj:A j x=0) (hne:i ≠ j)
    (hzi:A i z=0) (hzj:A j z=0) (hxz:dot x z=0):z=0:=by
  have t : ∀ a b c:F,let x:V F:=![a,b,c];
      N x = 1 ∨ N x=4 →
        ∀ i : L,A i x=0 → ∀ j:L,A j x=0 → i ≠ j →
          ∀ r s t:F,let z:V F:=![r,s,t];
            dot x z=0 → A i z=0 → A j z=0 → z=0:=by decide +kernel
  have he (v:V F):![v 0,v 1,v 2]=v:=by funext k; fin_cases k <;> rfl
  have tt:=t (x 0) (x 1) (x 2)
  simp only [he] at tt
  have ts:=tt h i hi j hj hne (z 0) (z 1) (z 2)
  simp only [he] at ts
  exact ts hxz hzi hzj
def red (d:ℕ) (x:V ℤ):V (ZMod d):=fun i => x i
theorem red_dot (d:ℕ) (x y:V ℤ) :
    dot (red d x) (red d y)=(dot x y:ℤ):=by simp [dot,red]
theorem red_N (d:ℕ) (x:V ℤ):N (red d x)=(N x:ℤ):=red_dot d x x
theorem red_A (d:ℕ) (i:L) (x:V ℤ) :
    A i (red d x)=red d (A i x):=by
  funext j; fin_cases i <;> fin_cases j <;> simp [red,A]
theorem red_smul (d:ℕ) (a:ℤ) (x:V ℤ) :
    red d (a • x)=(a:ZMod d) • red d x:=by
  funext j; simp [red]
theorem red_zero (d:ℕ) (x:V ℤ) :
    red d x=0 ↔ ∃ y:V ℤ,x=(d:ℤ) • y:=by
  constructor
  · intro h
    have hx:∀ i,(d:ℤ)∣x i:=fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (congrFun h i)
    choose y hy using hx
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    rw [red_smul]; simp
def Move (i:L) (x y:V ℤ):Prop:=A i x=(5:ℤ) • y
theorem Move.symm {i:L} {x y:V ℤ} (h:Move i x y):Move i y x:=by
  unfold Move at *
  have he:=AA i x
  rw [h,Asmul] at he
  funext j
  have hj:=congrFun he j
  simp at hj ⊢
  omega
theorem Move.norm {i:L} {x y:V ℤ} (h:Move i x y):N y=N x:=by
  have he:=NA i x
  rw [show A i x=(5:ℤ) • y from h,N_smul] at he
  norm_num at he
  omega
theorem Move.red5 {i:L} {x y:V ℤ} (h:Move i x y):A i (red 5 x)=0:=by
  rw [red_A,red_zero]
  exact ⟨y,h⟩
theorem edge_cr {x x' y y':V ℤ} {i:L} (hx:Move i x x') (hy:Move i y y') :
    A i (cr x y)=(-5:ℤ) • cr x' y':=by
  have e:=crA i x y
  unfold Move at hx hy
  rw [hx,hy,cr_smul₂] at e
  funext j
  have hj:=congrFun e j
  simp only [Pi.smul_apply,smul_eq_mul] at hj ⊢
  linarith
theorem edge_lower {x x' y y' z z':V ℤ} {i:L} (hx:Move i x x') (hy:Move i y y')
    {k:ℕ} (hz:cr x y=((5:ℤ)^k) • z) (hz':cr x' y'=((5:ℤ)^k) • z') :
    A i (red 5 z)=0:=by
  have e:=edge_cr hx hy
  rw [hz,hz',Asmul] at e
  rw [red_A,red_zero]
  refine ⟨-z',?_⟩
  funext j
  apply mul_left_cancel₀ (by positivity:(5:ℤ)^k ≠ 0)
  have hj:=congrFun e j
  simp only [Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at hj ⊢
  rw [hj]; ring
def Split (M:ℕ):Prop:=M % 5=1∨M % 5=4
theorem split_N {M:ℕ} (h:Split M) {x:V ℤ} (hx:N x=(M:ℤ)) :
    N (red 5 x)=1∨N (red 5 x)=4:=by
  rw [red_N,hx,Int.cast_natCast]
  have he:((M % 5:ℕ):F)=(M:F):=ZMod.natCast_mod M 5
  rw [← he]
  rcases h with h | h <;> rw [h] <;> decide
theorem shadow {M s:ℕ} (hs:Split M) (x y:ℕ → V ℤ) (i:ℕ → L)
    (hn:∀ n,N (x n)=(M:ℤ))
    (hne:∀ n,i n ≠ i (n+1))
    (hx:∀ n < 2*s,Move (i n) (x n) (x (n+1)))
    (hy:∀ n < 2*s,Move (i n) (y n) (y (n+1))) :
    ∃ z:V ℤ,cr (x s) (y s)=((5:ℤ)^s) • z:=by
  suffices h:∀ k n:ℕ,k ≤ n → n+k ≤ 2*s →
      ∃ z:V ℤ,cr (x n) (y n)=((5:ℤ)^k) • z from h s s le_rfl (by omega)
  intro k
  induction k with
  | zero => intro n _ _; exact ⟨cr (x n) (y n),by simp⟩
  | succ k ih =>
    rintro (_ | n) hl hr
    · omega
    obtain ⟨u,hu⟩:=ih n (by omega) (by omega)
    obtain ⟨z,hz⟩:=ih (n+1) (by omega) (by omega)
    obtain ⟨v,hv⟩:=ih (n+2) (by omega) (by omega)
    have hperp:dot (red 5 (x (n+1))) (red 5 z)=0:=by
      have he:=dot_cr_left (x (n+1)) (y (n+1))
      rw [hz,dot_smul] at he
      rw [red_dot,(mul_eq_zero.mp he).resolve_left (by positivity),Int.cast_zero]
    have h₁:=(hx n (by omega)).symm
    have h₂:=hx (n+1) (by omega)
    have hzero:=f_zero _ _ (split_N hs (hn (n+1))) _ _ h₁.red5 h₂.red5 (hne n)
      (edge_lower h₁ (hy n (by omega)).symm hz hu)
      (edge_lower h₂ (hy (n+1) (by omega)) hz hv) hperp
    obtain ⟨z',hz'⟩:=(red_zero 5 z).mp hzero
    exact ⟨z',by rw [hz,hz',pow_succ,mul_smul]; rfl⟩
theorem other {M:ℕ} (hs:Split M) {x:V ℤ} (hx:N x=(M:ℤ))
    {i:L} (hi:A i (red 5 x)=0) :
    ∃ j:L,j ≠ i∧A j (red 5 x)=0 ∧ ∀ k:L,k ≠ i → A k (red 5 x)=0 → k=j:=by
  obtain ⟨a,b,hab,h⟩:=f_two _ (split_N hs hx)
  rcases (h i).mp hi with rfl | rfl
  · exact ⟨b,Ne.symm hab,(h b).mpr (Or.inr rfl),fun k hki hk => ((h k).mp hk).resolve_left hki⟩
  · exact ⟨a,hab,(h a).mpr (Or.inl rfl),fun k hki hk => ((h k).mp hk).resolve_right hki⟩
theorem exists_move {x:V ℤ} {i:L} (hi:A i (red 5 x)=0) :
    ∃ y,Move i x y:=by
  rw [red_A,red_zero] at hi
  exact hi
structure Walk (M:ℕ) where
  X:ℕ → V ℤ
  letter:ℕ → L
  hm:∀ n,N (X n)=(M:ℤ)
  step:∀ n,Move (letter n) (X n) (X (n+1))
  reduced:∀ n,letter n ≠ letter (n+1)
theorem forward {M:ℕ} (hs:Split M) {x:V ℤ} (hx:N x=(M:ℤ)) :
    ∃ w:Walk M,w.X 0=x:=by
  let T:={ p:V ℤ × L // N p.1=(M:ℤ)∧A p.2 (red 5 p.1)=0 }
  obtain ⟨a,b,_,hab⟩:=f_two _ (split_N hs hx)
  let t:T:=⟨(x,a),hx,(hab a).mpr (Or.inl rfl)⟩
  have next (u:T):∃ v:T,Move u.val.2 u.val.1 v.val.1∧u.val.2 ≠ v.val.2:=by
    obtain ⟨y,hy⟩:=exists_move u.property.2
    have hny:=hy.norm.trans u.property.1
    obtain ⟨j,hj,he,_⟩:=other hs hny hy.symm.red5
    exact ⟨⟨(y,j),hny,he⟩,hy,Ne.symm hj⟩
  choose f hf using next
  let run (i:ℕ):=f^[i] t
  have e (i:ℕ):run (i+1)=f (run i):=Function.iterate_succ_apply' f i t
  refine ⟨⟨fun i => (run i).val.1,fun i => (run i).val.2,
    fun i => (run i).property.1,?_,?_⟩,rfl⟩
  · intro i; rw [e]; exact (hf _).1
  · intro i; rw [e]; exact (hf _).2
theorem centered {M:ℕ} (hs:Split M) {x:V ℤ} (hx:N x=(M:ℤ)) (s:ℕ) :
    ∃ w:Walk M,w.X s=x:=by
  induction s with
  | zero => exact forward hs hx
  | succ s ih =>
    obtain ⟨w,hw⟩:=ih
    obtain ⟨j,hj,he,_⟩:=other hs (w.hm 0) (w.step 0).red5
    obtain ⟨y,hy⟩:=exists_move he
    let X:ℕ → V ℤ:=fun n => Nat.casesOn n y w.X
    let i:ℕ → L:=fun n => Nat.casesOn n j w.letter
    refine ⟨⟨X,i,?_,?_,?_⟩,hw⟩
    · rintro (_ | n)
      · exact hy.norm.trans (w.hm 0)
      · exact w.hm n
    · rintro (_ | n)
      · exact hy.symm
      · exact w.step n
    · rintro (_ | n)
      · exact hj
      · exact w.reduced n
theorem collide {M s:ℕ} (hs:Split M) (u v:Walk M)
    (h:∀ n < 2*s,u.letter n=v.letter n) :
    (5:ℤ)^(2*s)∣(M:ℤ)^2-dot (u.X s) (v.X s)^2:=by
  obtain ⟨z,hz⟩:=shadow (s:=s) hs u.X v.X u.letter u.hm u.reduced
    (fun n _ => u.step n) (fun n hn => by rw [h n hn]; exact v.step n)
  have he:=lagrange (u.X s) (v.X s)
  rw [u.hm,v.hm,← sq,hz,N_smul] at he
  exact ⟨N z,by rw [← he,mul_comm 2 s,pow_mul]⟩
abbrev D:=Fin 5
abbrev R (d:ℕ):=ZMod (d^2)
def Allowed (d:ℕ):=d=13∨d=17∨d=29
theorem inv5 (d:ℕ) (hd:Allowed d):(5:R d)⁻¹ * 5=1:=by
  rcases hd with rfl | rfl | rfl <;> decide +kernel
def B {d:ℕ} (i:L) (x:V (R d)):V (R d):=(5:R d)⁻¹ • A i x
theorem BB {d:ℕ} (hd:Allowed d) (i:L) (x:V (R d)) :
    B i (B i x)=x:=by
  rw [B,B,Asmul,AA,smul_smul,smul_smul]
  have e:(5:R d)⁻¹ * (5:R d)⁻¹ * 25=1:=by
    calc
      _ = ((5:R d)⁻¹ * 5)^2:=by ring
      _ = _:=by rw [inv5 d hd]; simp
  rw [e,one_smul]
theorem Move.reduce {d:ℕ} (hd:Allowed d) {x y:V ℤ} {i:L} (h:Move i x y) :
    red (d^2) y=B i (red (d^2) x):=by
  unfold Move at h
  rw [B,red_A,h,red_smul,smul_smul]
  push_cast
  rw [inv5 d hd,one_smul]
theorem turn {i j:L} (h:i ≠ j):∃ k:D,i.succAbove k=j :=
  Fin.exists_succAbove_eq (Ne.symm h)
noncomputable def digit {M:ℕ} (w:Walk M) (n:ℕ):D:=(turn (w.reduced n)).choose
theorem digit_spec {M:ℕ} (w:Walk M) (n:ℕ) :
    (w.letter n).succAbove (digit w n)=w.letter (n+1) :=
  (turn (w.reduced n)).choose_spec
def occurrence {M:ℕ} (w:Walk M) (n:ℕ) (l:List D):Prop :=
  ∀ i:Fin l.length,digit w (n+i.val)=l.get i
theorem occ_cons {M:ℕ} {w:Walk M} {n:ℕ} {a:D} {l:List D} :
    occurrence w n (a :: l)↔digit w n=a∧occurrence w (n+1) l:=by
  constructor
  · intro h
    refine ⟨h 0,fun i => ?_⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h i.succ
  · rintro ⟨ha,h⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha
    · simpa [Nat.add_assoc,Nat.add_comm 1] using h j
theorem occ_append {M:ℕ} {w:Walk M} (n:ℕ) (l r:List D)
    (h:occurrence w n (l ++ r)):occurrence w n l∧occurrence w (n+l.length) r:=by
  induction l generalizing n with
  | nil => exact ⟨fun i => Fin.elim0 i,h⟩
  | cons a l ih =>
    obtain ⟨ha,h'⟩:=occ_cons.mp h
    obtain ⟨hl,hr⟩:=ih (n+1) h'
    exact ⟨occ_cons.mpr ⟨ha,hl⟩,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr⟩
abbrev State (d:ℕ):=L × V (R d)
def update {d:ℕ} (s:State d) (a:D):State d :=
  (s.1.succAbove a,B (s.1.succAbove a) s.2)
def state (d:ℕ) {M:ℕ} (w:Walk M) (n:ℕ):State d :=
  (w.letter n,red (d^2) (w.X (n+1)))
theorem update_digit {d:ℕ} (hd:Allowed d) {M:ℕ} (w:Walk M) (n:ℕ) :
    update (state d w n) (digit w n)=state d w (n+1):=by
  simp only [update,state,digit_spec,(w.step (n+1)).reduce hd]
theorem state_fold {d:ℕ} (hd:Allowed d) {M:ℕ} (w:Walk M) (n:ℕ)
    (l:List D) (h:occurrence w n l) :
    state d w (n+l.length)=l.foldl update (state d w n):=by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,h'⟩:=occ_cons.mp h
    rw [List.foldl_cons,← ha,update_digit hd,← ih (n+1) h']
    congr 1; simp [Nat.add_assoc,Nat.add_comm 1]
def Hit (M d:ℕ):Prop :=
  ∃ x y z:ℤ,x^2+y^2+z^2=(M:ℤ)∧5*(d:ℤ)^2∣z
def Safe {d:ℕ} (s:State d):Prop :=
  ∀ l:List D,∃ (M:ℕ) (w:Walk M) (n:ℕ),
    ¬ Hit M d∧state d w n=s∧occurrence w n l
theorem safe_step {d:ℕ} (hd:Allowed d) {i j:L} (hne:i ≠ j) {x:V (R d)}
    (h:Safe (d:=d) (i,x)):Safe (d:=d) (j,B j x):=by
  obtain ⟨a,ha⟩:=turn hne
  intro l
  obtain ⟨M,w,n,hM,hs,ho⟩:=h (a :: l)
  obtain ⟨hn,hl⟩:=occ_cons.mp ho
  refine ⟨M,w,n+1,hM,?_,hl⟩
  rw [← update_digit hd,hs,hn]
  simp [update,ha]
theorem Binj {d:ℕ} (hd:Allowed d) (i:L):Function.Injective (B (d:=d) i) :=
  Function.LeftInverse.injective (BB hd i)
theorem safe_turn {d:ℕ} (hd:Allowed d) {i:L} (k:L) {x:V (R d)}
    (h:Safe (d:=d) (i,x)):Safe (d:=d) (k,x):=by
  have hne:∃ j:L,i ≠ j∧k ≠ j:=by
    exact (by decide:∀ a b:L,∃ c:L,a ≠ c∧b ≠ c) i k
  obtain ⟨j,ij,kj⟩:=hne
  have:NeZero (d^2):=by rcases hd with rfl | rfl | rfl <;> exact ⟨by decide⟩
  let T (a:L):={z:V (R d) // Safe (d:=d) (a,z)}
  let f:T k → T j:=fun z => ⟨B j z.val,safe_step hd kj z.property⟩
  let g:T j → T k:=fun z => ⟨B k z.val,safe_step hd (Ne.symm kj) z.property⟩
  have hinj:Function.Injective (f ∘ g):=by
    intro u v h
    exact Subtype.ext (Binj hd k (Binj hd j (congrArg Subtype.val h)))
  obtain ⟨z,hz⟩:=Finite.surjective_of_injective hinj ⟨B j x,safe_step hd ij h⟩
  have e:(g z).val=x:=Binj hd j (congrArg Subtype.val hz)
  rw [← e]
  exact (g z).property
def Free {d:ℕ} (x:V (R d)):Prop:=∀ i:L,Safe (d:=d) (i,x)
theorem Free.step {d:ℕ} (hd:Allowed d) {x:V (R d)}
    (h:Free (d:=d) x) (i:L):Free (d:=d) (B i x):=by
  obtain ⟨j,hj⟩:=(by decide:∀ i:L,∃ j:L,j ≠ i) i
  exact fun k => safe_turn hd k (safe_step hd hj (h j))
theorem hits_of_coordinate {d M:ℕ} (hd:Allowed d) (x:V ℤ) (hx:N x=(M:ℤ))
    (j:Fin 3) (h5:red 5 x j=0) (hz:red (d^2) x j=0):Hit M d:=by
  have hg:Nat.Coprime 5 (d^2):=by rcases hd with rfl | rfl | rfl <;> decide
  have h5':(5:ℤ)∣x j:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h5
  have hz':((d^2:ℕ):ℤ)∣x j:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hdiv:5*(d:ℤ)^2∣x j:=by
    have h:IsCoprime (5:ℤ) ((d^2:ℕ):ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hg.gcd_eq_one
    simpa using h.mul_dvd h5' hz'
  have ex:x 0^2+x 1^2+x 2^2=(M:ℤ):=by simpa [N,dot,sq] using hx
  fin_cases j
  · exact ⟨x 1,x 2,x 0,by rw [← ex]; ring,hdiv⟩
  · exact ⟨x 0,x 2,x 1,by rw [← ex]; ring,hdiv⟩
  · exact ⟨x 0,x 1,x 2,ex,hdiv⟩
theorem vanish_test (k:Fin 3) :
    ∃ i j:L,i ≠ j ∧ ∀ z:V F,A i z=0 → A j z=0 → z k=0:=by
  have h:∀ k:Fin 3,∃ i j:L,i ≠ j ∧ ∀ a b c:F,
      let z:V F:=![a,b,c]; A i z=0 → A j z=0 → z k=0:=by decide +kernel
  obtain ⟨i,j,hij,e⟩:=h k
  refine ⟨i,j,hij,fun z => ?_⟩
  have he:![z 0,z 1,z 2]=z:=by funext p; fin_cases p <;> rfl
  simpa only [he] using e (z 0) (z 1) (z 2)
theorem Free.ne_zero {d:ℕ} (hd:Allowed d) {x:V (R d)}
    (h:Free (d:=d) x) (k:Fin 3):x k ≠ 0:=by
  intro hz
  obtain ⟨i,j,hij,h5⟩:=vanish_test k
  obtain ⟨a,ha⟩:=turn hij
  obtain ⟨M,w,n,hM,hs,ho⟩:=h i [a]
  have hi:w.letter n=i:=congrArg Prod.fst hs
  have hj:w.letter (n+1)=j:=by rw [← digit_spec,(occ_cons.mp ho).1,hi,ha]
  have hzi:A i (red 5 (w.X (n+1)))=0:=by rw [← hi]; exact (w.step n).symm.red5
  have hzj:A j (red 5 (w.X (n+1)))=0:=by rw [← hj]; exact (w.step (n+1)).red5
  have e:red (d^2) (w.X (n+1))=x:=congrArg Prod.snd hs
  exact hM (hits_of_coordinate hd _ (w.hm _) k (h5 _ hzi hzj) (by rw [e,hz]))
theorem dprime {d:ℕ} (hd:Allowed d):d.Prime:=by
  rcases hd with rfl | rfl | rfl <;> decide
theorem d2zero (d:ℕ):(d:R d)^2=0:=by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _
theorem d_ne {d:ℕ} (hd:Allowed d):(d:R d) ≠ 0:=by
  rcases hd with rfl | rfl | rfl <;> decide
theorem d_multiple {d:ℕ} (hd:Allowed d) {a:R d} (ha:¬ IsUnit a) :
    ∃ u:R d,a=(d:R d)*u:=by
  have:NeZero (d^2):=⟨pow_ne_zero _ (dprime hd).ne_zero⟩
  have hb:d∣a.val:=by
    by_contra h
    exact ha (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow (dprime hd) (by decide:0 < 2)).mpr h)
  obtain ⟨n,hn⟩:=hb
  exact ⟨n,by rw [← Nat.cast_mul,← hn,ZMod.natCast_zmod_val]⟩
theorem d_res {d:ℕ} (hd:Allowed d) (a:R d) :
    ∃ u:Fin d,(d:R d)*a=(d:R d)*u.val:=by
  have:NeZero (d^2):=⟨pow_ne_zero _ (dprime hd).ne_zero⟩
  refine ⟨⟨a.val % d,Nat.mod_lt _ (dprime hd).pos⟩,?_⟩
  have e:((a.val % d:ℕ):R d)+d*((a.val/d:ℕ):R d)=a:=by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  change (d:R d)*a=(d:R d)*((a.val % d:ℕ):R d)
  linear_combination -(d:R d)*e+((a.val/d:ℕ):R d)*(d2zero d)
def cyc {α:Type} (x:V α):V α:=![x 1,x 2,x 0]
def project {d:ℕ} (x:V (R d)) (l:List L):V (R d) :=
  l.foldl (fun z i => B i z) x
theorem pcons {d:ℕ} (x:V (R d)) (i:L) (l:List L) :
    project x (i :: l)=project (B i x) l:=rfl
theorem psmul {d:ℕ} (x:V (R d)) (a:R d) (l:List L) :
    project (a • x) l=a • project x l:=by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [pcons,pcons,← ih]
    congr 1
    rw [B,B,Asmul,smul_comm]
theorem prot {d:ℕ} (x:V (R d)) (l:List L) :
    project (cyc x) l=cyc (project x (l.map (· + 2))):=by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have e:B i (cyc x)=cyc (B (i+2) x):=by
      funext j; fin_cases i <;> fin_cases j <;> rfl
    rw [pcons,e,ih,List.map_cons,pcons]
def Unhit {d:ℕ} (x:V (R d)):=∀ l:List L,∀ k:Fin 3,project x l k ≠ 0
theorem Unhit.zero {d:ℕ} {x:V (R d)} (h:Unhit x) (k:Fin 3):x k ≠ 0 :=
  h [] k
theorem Unhit.step {d:ℕ} {x:V (R d)} (h:Unhit x) (i:L) :
    Unhit (B i x):=fun l => h (i :: l)
theorem Unhit.word {d:ℕ} {x:V (R d)} (h:Unhit x) (l:List L) :
    Unhit (project x l):=by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih => exact ih (h.step i)
theorem Unhit.rotate {d:ℕ} {x:V (R d)} (h:Unhit x):Unhit (cyc x):=by
  intro l k
  rw [prot]
  fin_cases k
  · exact h _ 1
  · exact h _ 2
  · exact h _ 0
theorem Unhit.scale {d:ℕ} {x:V (R d)} (h:Unhit x) (a:R d) (ha:IsUnit a) :
    Unhit (a • x):=by
  intro l k
  rw [psmul,Pi.smul_apply,smul_eq_mul]
  intro e
  apply h l k
  calc
    _ = (1:R d)*project x l k:=by rw [one_mul]
    _ = a⁻¹ * (a*project x l k):=by rw [← mul_assoc,ZMod.inv_mul_of_unit _ ha]
    _ = 0:=by rw [e,mul_zero]
theorem Free.unhit {d:ℕ} (hd:Allowed d) {x:V (R d)} (h:Free x):Unhit x:=by
  intro l
  induction l generalizing x with
  | nil => exact h.ne_zero hd
  | cons i l ih => exact ih (h.step hd i)
def three (t:ℕ):List L :=
  [⟨t % 8 % 6,by omega⟩,⟨(t >>> 3) % 8 % 6,by omega⟩,⟨(t >>> 6) % 8 % 6,by omega⟩]
def covers (d table:ℕ):Prop :=
  ∀ a b:Fin d,
    ∃ k:Fin 3,project ((d:R d) • ![1,(a.val:R d),(b.val:R d)])
      (three (table >>> (9*(a.val*d+b.val)))) k=0
set_option maxHeartbeats 0 in
theorem cover {d:ℕ} (hd:Allowed d):∃ t:ℕ,covers d t:=by
  rcases hd with rfl | rfl | rfl
  · refine ⟨0x148881008108a838290000022191006422180c00010000404020291108000200c000402010080101010020400010020302010080401000080102008820301801000100c080400011100a800180c02032210004020081508044080c0600029088202010000284019000603014040004410080203220040a00018140a05028080205000100205018040a050281400020280008014210c06010000400020100c84440110c8000021020885208040084220080402010080402010080402010000,?_⟩
    unfold covers
    decide +kernel
  · refine ⟨0x880c3202040a8001114820340011884082110028220816060320011008101108088002101880320008800301108008141814840102104084402a0102022180404052110c00020210006816200008040200c0802008000604010100804008100b03211000602210000203021080205219050801008140a03028080a050181404050280000040110102842000404022210c00010190602852201088828110400020210886010001482c0619100000020100604010100803020080804008040801611108203021080200018088400019088b04008140a050181404000080c0a02028140a000200506800210c0002019108601010088200602100a410210406042100586830190800022000888004210000830190400c46000884058080886840210e0a444000d0204219000281003088082220080402010080402010080402010080402010000,?_⟩
    unfold covers
    decide +kernel
  · refine ⟨0x11004204a3082c22081088c002210804105101820520200060b4202d0645213100441a110086832080c028261001000522824070301a2c840002205020a0420088052203180000010e0602811080ad02230c884329808854202904120100b108a0c00a0412006110888430190684004232400044290c044205006040b20b0000434600c11410190a28820580d004100110144306105800420208044465d54800441110030040830170c22300044001000864062b0812c30081482014110a08402190288050400880842020c86056080800c040104128221800088201911080a223040a440001008040200408030201004040201008040200c0804010100004020100801020068a4461025844141811a042000110200023240600a18480a8421a0c8680611100442a611086410000c02c4690108b0841116008302260840100000808521d018801028140a00028140605028080a05028140a05018140a0202814020502814000401a1508d22040188430080104046081018400220c044001011004020c102283420108203203088808a1805168200008868a62904060044308008421021104001110020a069000a0a8082c00042100c87016020a140b00a04040021a1482026190088002110d020421300860100b08060ba420505422181080020082e88080210c120c0190000406503480c30020d14010210d04cb2000c0281650020a0a2020882042200982c568d008040418000642023000a45048150600608080a404050c84134131000040201002040200c08040101008040201008030201004040200008040200408004141080c020004060022b4800c081101830d2181532820000404452210e16440110108822131088c30234204010222002046000c0044090058641418350841820040a05028140005018140a02028140a05028140605028080a01028140a0500010084102a08880d6110c08c00100c82c10410500830081104022031080c3200101800811008843a1905820420808028306201044021800044002214854c048218b0401911800422c55144302a148001421081644041040042610081ac389104010206001104000a088409a180c164202111800102221860181108084221901020105a10080c20a0402010610c070221011aa4222a008613019160402a01000004420308800203081209623000602213280b010203080006180d02c20080884c021106064401a1084404282104080031082004110410452230008842080c828521a2c1045620080402010080402010080402010080402010080402010080402010080402010000,?_⟩
    unfold covers
    decide +kernel
theorem no_scaled_head {d:ℕ} (hd:Allowed d) (x:V (R d)) (hx:IsUnit (x 0))
    (h:Unhit ((d:R d) • x)):False:=by
  have hs:=h.scale (x 0)⁻¹ (isUnit_iff_exists_inv.mpr ⟨x 0,ZMod.inv_mul_of_unit _ hx⟩)
  obtain ⟨a,ha⟩:=d_res hd ((x 0)⁻¹ * x 1)
  obtain ⟨b,hb⟩:=d_res hd ((x 0)⁻¹ * x 2)
  have e:(x 0)⁻¹ • ((d:R d) • x)=(d:R d) • ![1,(a.val:R d),(b.val:R d)]:=by
    rw [smul_comm]
    funext j
    fin_cases j
    · simp [ZMod.inv_mul_of_unit _ hx]
    · exact ha
    · exact hb
  rw [e] at hs
  obtain ⟨t,ht⟩:=cover hd
  obtain ⟨k,hk⟩:=ht a b
  exact hs _ k hk
theorem no_scaled {d:ℕ} (hd:Allowed d) (x:V (R d)):¬ Unhit ((d:R d) • x):=by
  intro h
  have hu:IsUnit (x 0):=by
    by_contra ne
    obtain ⟨a,ha⟩:=d_multiple hd ne
    apply h.zero 0
    rw [Pi.smul_apply,smul_eq_mul,ha,← mul_assoc,← sq,d2zero,zero_mul]
  exact no_scaled_head hd x hu h
theorem padd {d:ℕ} (x y:V (R d)) (l:List L) :
    project (x+y) l=project x l+project y l:=by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    rw [pcons,pcons,pcons,← ih]
    congr 1
    have e:A i (x+y)=A i x+A i y:=by
      funext j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
    rw [B,B,B,e,smul_add]
def shear {d:ℕ} (a:R d) (x:V (R d)):V (R d) :=
  ![x 0+a*x 1,x 1-a*x 0,x 2]
def plane (n:ℕ):List L:=(List.replicate n [4,5]).flatten
set_option maxHeartbeats 0 in
theorem columns {d:ℕ} (hd:Allowed d) :
    ∃ (b n:ℕ),b.Coprime (d^2) ∧
      project ![(1:R d),0,0] (plane n) = ![1,-((d:R d)*b),0] ∧
      project ![(0:R d),1,0] (plane n) = ![(d:R d)*b,1,0] ∧
      project ![(0:R d),0,1] (plane n) = ![0,0,1]:=by
  rcases hd with rfl | rfl | rfl
  · exact ⟨2,6,by decide +kernel⟩
  · exact ⟨14,8,by decide +kernel⟩
  · exact ⟨19,7,by decide +kernel⟩
theorem small_rotation {d:ℕ} (hd:Allowed d) :
    ∃ b:R d,IsUnit b ∧ ∀ x:V (R d),Unhit x → Unhit (shear ((d:R d)*b) x):=by
  obtain ⟨b,n,hb,h₀,h₁,h₂⟩:=columns hd
  refine ⟨b,(ZMod.isUnit_iff_coprime b (d^2)).mpr hb,fun x hx => ?_⟩
  have e:project x (plane n)=shear ((d:R d)*(b:R d)) x:=by
    have ex:x=x 0 • ![(1:R d),0,0]+x 1 • ![(0:R d),1,0]+x 2 • ![(0:R d),0,1]:=by
      funext j; fin_cases j <;> simp
    calc
      _ = project (x 0 • ![(1:R d),0,0]+x 1 • ![(0:R d),1,0]+x 2 • ![(0:R d),0,1])
          (plane n):=congrArg (fun z => project z (plane n)) ex
      _ = _:=by
        rw [padd,padd,psmul,psmul,psmul,h₀,h₁,h₂]
        funext j; fin_cases j <;> simp [shear] <;> ring
  rw [← e]
  exact hx.word _
theorem shear_add {d:ℕ} (a b:R d) (x:V (R d)) :
    shear ((d:R d)*a) (shear ((d:R d)*b) x)=shear ((d:R d)*(a+b)) x:=by
  funext j
  fin_cases j
  · simp [shear]; linear_combination -(a*b*x 0)*(d2zero d)
  · simp [shear]; linear_combination -(a*b*x 1)*(d2zero d)
  · rfl
theorem Unhit.shear_mul {d:ℕ} (hd:Allowed d) {x:V (R d)} (hx:Unhit x)
    (c:R d):Unhit (shear ((d:R d)*c) x):=by
  have:NeZero (d^2):=⟨pow_ne_zero _ (dprime hd).ne_zero⟩
  obtain ⟨b,hb,h⟩:=small_rotation hd
  have iter (n:ℕ):Unhit (shear ((d:R d)*((n:R d)*b)) x):=by
    induction n with
    | zero =>
      have e:shear ((d:R d)*(((0:ℕ):R d)*b)) x=x:=by
        funext j; fin_cases j <;> simp [shear]
      rwa [e]
    | succ n ih =>
      have e:=h _ ih
      rw [shear_add] at e
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ b]
      exact e
  have e:=iter (c*b⁻¹).val
  rw [ZMod.natCast_zmod_val,mul_assoc c,ZMod.inv_mul_of_unit _ hb,mul_one] at e
  exact e
theorem Unhit.no_first {d:ℕ} (hd:Allowed d) {x:V (R d)} (hx:Unhit x) :
    (d:R d)*x 0 ≠ 0:=by
  intro h
  have n:¬ IsUnit (x 0):=by
    intro hu
    apply d_ne hd
    calc
      _ = (d:R d)*(x 0*(x 0)⁻¹):=by rw [ZMod.mul_inv_of_unit _ hu,mul_one]
      _ = 0:=by rw [← mul_assoc,h,zero_mul]
  obtain ⟨a,ha⟩:=d_multiple hd n
  by_cases h1:IsUnit (x 1)
  · apply (hx.shear_mul hd (-a*(x 1)⁻¹)).zero 0
    change x 0+d*(-a*(x 1)⁻¹)*x 1=0
    rw [ha,mul_assoc (d:R d) _ (x 1),mul_assoc (-a),ZMod.inv_mul_of_unit _ h1]
    ring
  by_cases h2:IsUnit (x 2)
  · apply (hx.rotate.rotate.shear_mul hd (a*(x 2)⁻¹)).zero 1
    change x 0-d*(a*(x 2)⁻¹)*x 2=0
    rw [ha,mul_assoc (d:R d) _ (x 2),mul_assoc a,ZMod.inv_mul_of_unit _ h2]
    ring
  obtain ⟨b,hb⟩:=d_multiple hd h1
  obtain ⟨c,hc⟩:=d_multiple hd h2
  apply no_scaled hd ![a,b,c]
  have e:(d:R d) • ![a,b,c]=x:=by
    funext j; fin_cases j
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
  rwa [e]
theorem no_unhit {d:ℕ} (hd:Allowed d) (x:V (R d)):¬ Unhit x:=by
  intro hx
  apply no_scaled hd x
  intro l k
  rw [psmul,Pi.smul_apply,smul_eq_mul]
  have hy:=hx.word l
  fin_cases k
  · exact hy.no_first hd
  · exact hy.rotate.no_first hd
  · exact hy.rotate.rotate.no_first hd
theorem no_safe {d:ℕ} (hd:Allowed d) (s:State d):¬ Safe s:=by
  rcases s with ⟨i,x⟩
  intro h
  have hf:Free x:=fun k => safe_turn hd k h
  exact no_unhit hd _ (hf.unhit hd)
theorem forbidden {d:ℕ} (hd:Allowed d) :
    ∃ l:List D,0 < l.length ∧ ∀ (M:ℕ) (w:Walk M),¬ Hit M d →
      ∀ n:ℕ,¬ occurrence w n l:=by
  classical
  have:NeZero (d^2):=⟨pow_ne_zero _ (dprime hd).ne_zero⟩
  have go (S:Finset (State d)):∃ l:List D,0 < l.length ∧
      ∀ (M:ℕ) (w:Walk M) (n:ℕ),¬ Hit M d → state d w n∈S → ¬ occurrence w n l:=by
    induction S using Finset.induction_on with
    | empty => exact ⟨[0],by decide,by simp⟩
    | @insert s S _ ih =>
      obtain ⟨l,hl,ih⟩:=ih
      obtain ⟨r,hr⟩:=not_forall.mp (no_safe hd (l.foldl update s))
      refine ⟨l ++ r,by simp; omega,?_⟩
      intro M w n hM hs h
      obtain ⟨h₁,h₂⟩:=occ_append n l r h
      rcases Finset.mem_insert.mp hs with he | hs
      · exact hr ⟨M,w,n+l.length,hM,by rw [state_fold hd _ _ _ h₁,he],h₂⟩
      · exact ih M w n hM hs h₁
  obtain ⟨l,hl,h⟩:=go Finset.univ
  exact ⟨l,hl,fun M w hM n => h M w n hM (Finset.mem_univ _)⟩
abbrev Code (l:List D) (r:ℕ) :=
  L × (Fin (2*r) → {f:Fin l.length → D // f ≠ l.get})
theorem code_card (l:List D) (r:ℕ) :
    Fintype.card (Code l r)=6*(5^l.length-1)^(2*r):=by
  classical
  have e:Fintype.card {f:Fin l.length → D // f ≠ l.get}=5^l.length-1:=by
    rw [Fintype.card_subtype_compl (fun f => f=l.get),Fintype.card_subtype_eq]
    simp [D]
  rw [Fintype.card_prod,Fintype.card_fun,e]
  simp [L]
noncomputable def code {l:List D} (r:ℕ) {M:ℕ} (w:Walk M)
    (h:∀ n:ℕ,¬ occurrence w n l):Code l r :=
  (w.letter 0,fun j => ⟨fun i => digit w (j.val*l.length+i.val),by
    intro e
    exact h (j.val*l.length) fun i => congrFun e i⟩)
theorem same_letter {l:List D} (hl:0 < l.length) {r M:ℕ} {u v:Walk M}
    {hu:∀ n,¬ occurrence u n l} {hv:∀ n,¬ occurrence v n l}
    (e:code r u hu=code r v hv) (n:ℕ) (hn:n ≤ 2*(r*l.length)) :
    u.letter n=v.letter n:=by
  induction n with
  | zero => exact congrArg Prod.fst e
  | succ n ih =>
    have hn':n < 2*r*l.length:=by rw [mul_assoc]; omega
    let j:Fin (2*r):=⟨n/l.length,(Nat.div_lt_iff_lt_mul hl).mpr hn'⟩
    let i:Fin l.length:=⟨n%l.length,Nat.mod_lt _ hl⟩
    have he:digit u (j.val*l.length+i.val)=digit v (j.val*l.length+i.val) :=
      congrArg (fun c:Code l r => (c.2 j).val i) e
    have he':j.val*l.length+i.val=n:=by
      dsimp [i,j]
      rw [Nat.mul_comm,Nat.div_add_mod]
    rw [he'] at he
    rw [←digit_spec u n,←digit_spec v n,he,ih (by omega)]
theorem encoding {d:ℕ} (hd:Allowed d) :
    ∃ l : List D,0 < l.length ∧ ∀ (M:ℕ),Split M → ¬ Hit M d → ∀ r:ℕ,
      ∃ f:{x:V ℤ // N x=(M:ℤ)} → Code l r,∀ x y,f x=f y →
        (5:ℤ)^(2*(r*l.length))∣(M:ℤ)^2-dot x.val y.val^2:=by
  obtain ⟨l,hl,h⟩:=forbidden hd
  refine ⟨l,hl,?_⟩
  intro M hs hm r
  choose w hw using fun x:{x:V ℤ // N x=(M:ℤ)} =>
    centered hs x.property (r*l.length)
  refine ⟨fun x => code r (w x) (h M (w x) hm),?_⟩
  intro x y he
  have hdiv:=collide (s:=r*l.length) hs (w x) (w y) fun n hn =>
    same_letter hl he n hn.le
  rwa [hw x,hw y] at hdiv
theorem gcd_mul {n a b:ℤ} (h:n∣a*b):n∣(Int.gcd n a:ℤ)*b:=by
  rw [Int.gcd_eq_gcd_ab]
  have e:(n*Int.gcdA n a+a*Int.gcdB n a)*b =
      n*(Int.gcdA n a*b)+(a*b)*Int.gcdB n a:=by ring
  rw [e]
  exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_left h _)
theorem sqfree_cancel {n M r z:ℤ} (hn:n ≠ 0) (hm:Squarefree M)
    (hr:n∣r^2+M) (h₁:n∣z*r) (h₂:n∣z*z):n∣z:=by
  let g:=Int.gcd n z
  have hg:(g:ℤ)∣n:=Int.gcd_dvd_left ..
  obtain ⟨u,hu⟩:=hg
  have rem' (b:ℤ) (h:n∣z*b):u∣b:=by
    have he:(g:ℤ) ≠ 0:=left_ne_zero_of_mul (hu ▸ hn)
    have hh:n∣(g:ℤ)*b:=gcd_mul h
    rw [hu] at hh
    exact (mul_dvd_mul_iff_left he).mp hh
  have hur:=rem' _ h₁
  have huz:=rem' _ h₂
  have hug:u∣(g:ℤ):=by
    dsimp [g]
    rw [Int.gcd_eq_gcd_ab]
    have hd:u∣n:=⟨g,by rw [hu,mul_comm]⟩
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left huz _)
  have hu2:u*u∣n:=by rw [hu]; exact mul_dvd_mul hug (dvd_refl _)
  have hum:u*u∣M:=by
    have hh:=dvd_sub (dvd_trans hu2 hr) (mul_dvd_mul hur hur)
    simpa [sq] using hh
  have e:=hm u hum
  have hz:(g:ℤ)∣z:=Int.gcd_dvd_right ..
  rw [hu]
  exact dvd_trans (show (g:ℤ)*u∣(g:ℤ) by simpa using mul_dvd_mul (dvd_refl (g:ℤ)) (e.dvd:u∣(1:ℤ))) hz
theorem root_gcd {n M r s b:ℤ} (hn:n ≠ 0) (hm:Squarefree M)
    (hr:n∣r^2+M) (hs:n∣s^2+M) (hb:n∣b^2+M)
    (he:Int.gcd n (r-b)=Int.gcd n (s-b)):n∣2*(r-s):=by
  let g:=Int.gcd n (r-b)
  have gr:n∣(g:ℤ)*(r+b):=by
    apply gcd_mul
    rw [show (r-b)*(r+b)=(r^2+M)-(b^2+M) by ring]
    exact dvd_sub hr hb
  have gs:n∣(g:ℤ)*(s+b):=by
    unfold g
    rw [he]
    apply gcd_mul
    rw [show (s-b)*(s+b)=(s^2+M)-(b^2+M) by ring]
    exact dvd_sub hs hb
  have gd:(g:ℤ)∣r-s:=by
    have h:(g:ℤ)∣s-b:=by unfold g; rw [he]; exact Int.gcd_dvd_right ..
    simpa using dvd_sub (show (g:ℤ)∣r-b from Int.gcd_dvd_right ..) h
  have hsq:n∣(r-s)^2:=by
    have h:n∣(g:ℤ)*(r-s):=by rw [mul_sub]; simpa [mul_add] using dvd_sub gr gs
    apply dvd_trans h
    exact by rw [sq]; exact mul_dvd_mul gd (dvd_refl _)
  apply sqfree_cancel hn hm hr
  · rw [show 2*(r-s)*r=((r^2+M)-(s^2+M))+(r-s)^2 by ring]
    exact dvd_add (dvd_sub hr hs) hsq
  · rw [show 2*(r-s)*(2*(r-s))=4*(r-s)^2 by ring]
    exact dvd_mul_of_dvd_right hsq _
open scoped Classical in
noncomputable def rootRef (M n:ℕ):ℤ :=
  if h:∃ r:ℤ,(n:ℤ)∣r^2+(M:ℤ) then h.choose else 0
def half (n:ℕ) (r:ℤ):Bool:=decide (2*r < (n:ℤ))
noncomputable def rtag (M n:ℕ) (r:ℤ):ℕ × Bool :=
  (Int.gcd n (r-rootRef M n),half n r)
theorem rtag_dvd (M n:ℕ) (r:ℤ):(rtag M n r).1∣n :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..)
theorem rtag_inj {M n:ℕ} {r s:ℤ} (hm:Squarefree M) (hn:0 < n)
    (hr:(n:ℤ)∣r^2+(M:ℤ)) (hs:(n:ℤ)∣s^2+(M:ℤ))
    (hr0:0 ≤ r) (hrn:r < (n:ℤ)) (hs0:0 ≤ s) (hsn:s < (n:ℤ))
    (he:rtag M n r=rtag M n s):r=s:=by
  have hroot:(n:ℤ)∣rootRef M n^2+(M:ℤ):=by
    have h:∃ u:ℤ,(n:ℤ)∣u^2+(M:ℤ):=⟨r,hr⟩
    rw [rootRef,dif_pos h]
    exact h.choose_spec
  have hd:=root_gcd (by positivity:(n:ℤ) ≠ 0) (Int.squarefree_natCast.mpr hm)
    hr hs hroot (congrArg Prod.fst he)
  have ht:half n r=half n s:=congrArg Prod.snd he
  simp only [half,decide_eq_decide] at ht
  have ha:|2*(r-s)| < |(n:ℤ)|:=by rw [abs_of_nonneg (Int.natCast_nonneg n),abs_lt]; omega
  have e:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega
abbrev Z:=V ℤ
theorem content (z:Z):∃ (h:ℕ) (l:Z),dot l z=(h:ℤ) ∧ ∀ i,(h:ℤ)∣z i:=by
  let a:=Int.gcd (z 0) (z 1)
  let h:=Int.gcd (a:ℤ) (z 2)
  let b:=Int.gcdA (a:ℤ) (z 2)
  refine ⟨h,![b*Int.gcdA (z 0) (z 1),b*Int.gcdB (z 0) (z 1),
    Int.gcdB (a:ℤ) (z 2)],?_,?_⟩
  · have e:(a:ℤ)=z 0*Int.gcdA (z 0) (z 1)+z 1*Int.gcdB (z 0) (z 1) :=
      Int.gcd_eq_gcd_ab _ _
    simp [dot,h,b]
    rw [Int.gcd_eq_gcd_ab (a:ℤ) (z 2)]
    linear_combination -(Int.gcdA (a:ℤ) (z 2))*e
  · have ha:(h:ℤ)∣(a:ℤ):=Int.gcd_dvd_left ..
    intro i
    fin_cases i
    · exact dvd_trans ha (Int.gcd_dvd_left ..)
    · exact dvd_trans ha (Int.gcd_dvd_right ..)
    · exact Int.gcd_dvd_right ..
theorem primitive {D:ℕ} (hD:0 < D) {z:Z} (hz:N z=(D:ℤ)) :
    ∃ (h n:ℕ) (w l:Z),0 < h∧0 < n∧D=h^2*n ∧
      z=(h:ℤ) • w∧N w=(n:ℤ)∧dot l w=1:=by
  obtain ⟨h,l,hl,hd⟩:=content z
  choose w hw using hd
  have he:z=(h:ℤ) • w:=funext hw
  rw [he,N_smul] at hz
  have hh:h ≠ 0:=by rintro rfl; norm_num at hz; omega
  have hdvd:h^2∣D:=by
    have e:(h:ℤ)^2∣(D:ℤ):=⟨N w,hz.symm⟩
    exact_mod_cast e
  obtain ⟨n,hn⟩:=hdvd
  have hn0:n ≠ 0:=by rintro rfl; simp at hn; omega
  refine ⟨h,n,w,l,Nat.pos_of_ne_zero hh,Nat.pos_of_ne_zero hn0,hn,he,?_,?_⟩
  · rw [hn,Nat.cast_mul,Nat.cast_pow] at hz
    exact mul_left_cancel₀ (by positivity) hz
  · rw [he,dot_smul] at hl
    exact mul_left_cancel₀ (by positivity:(h:ℤ) ≠ 0) (by simpa using hl :
      (h:ℤ)*dot l w=(h:ℤ)*1)
theorem scalar_witness {x w l:Z} {M n:ℕ} (hx:N x=(M:ℤ)) (hw:N w=(n:ℤ))
    (ho:dot x w=0) (hl:dot l w=1) (hn:0 < n) :
    ∃ (r:ℤ) (v:Z),0 ≤ r∧r < (n:ℤ)∧(n:ℤ)∣r^2+(M:ℤ) ∧
      -(cr x w)=r • w+(n:ℤ) • v:=by
  let c:=dot l (-(cr x w))
  have e:-(cr x w)=c • w+(n:ℤ) • cr l x:=by
    have h:cr w (-(cr x w)) = -(n:ℤ) • x:=by
      have h':=cr_cr w x w
      rw [dot_symm w x,ho,zero_smul,sub_zero,show dot w w=(n:ℤ) from hw] at h'
      rw [← neg_one_smul ℤ (cr x w),cr_smul,h',smul_smul,neg_one_mul]
    have h':=cr_cr l w (-(cr x w))
    rw [h,cr_smul,hl,one_smul] at h'
    unfold c
    rw [neg_smul] at h'
    exact (eq_add_of_sub_eq' (show -(cr x w)-dot l (-(cr x w)) • w =
      (n:ℤ) • cr l x by linear_combination h'))
  let r:=c % (n:ℤ)
  let v:=cr l x+(c/(n:ℤ)) • w
  have ev:-(cr x w)=r • w+(n:ℤ) • v:=by
    rw [e]
    unfold v r
    rw [smul_add,smul_smul,add_left_comm _ ((n:ℤ) • cr l x),← add_smul,Int.emod_add_mul_ediv]
    exact add_comm _ _
  have hn':(0:ℤ) < n:=by exact_mod_cast hn
  refine ⟨r,v,Int.emod_nonneg _ hn'.ne',Int.emod_lt_of_pos _ hn',?_,ev⟩
  have e2:cr x (-(cr x w))=(M:ℤ) • w:=by
    rw [← neg_one_smul ℤ (cr x w),cr_smul,cr_cr,ho,zero_smul,
      show dot x x=(M:ℤ) from hx,zero_sub,neg_one_smul,neg_neg]
  have e3:cr x (r • w+(n:ℤ) • v)=r • cr x w+(n:ℤ) • cr x v:=by
    funext i; fin_cases i <;> simp [cr] <;> ring
  rw [ev,e3,show cr x w = -(r • w+(n:ℤ) • v) from neg_eq_iff_eq_neg.mp ev] at e2
  have hdot (u v:Z):dot l (u+v)=dot l u+dot l v:=by
    simp [dot]; ring
  have hneg (u:Z):dot l (-u) = -dot l u:=by simp [dot]; ring
  have e4:=congrArg (dot l) e2
  simp only [hdot,hneg,dot_smul,hl,mul_one] at e4
  exact ⟨dot l (cr x v)-r*dot l v,by linear_combination -e4⟩
structure Frame (M:ℕ) (t:ℤ) where
  x:Z
  y:Z
  hx:N x=(M:ℤ)
  hy:N y=(M:ℤ)
  hxy:dot x y=t
namespace Frame
variable {M D:ℕ} {t:ℤ}
def z (p:Frame M t):Z:=cr p.x p.y
def u (p:Frame M t):Z:=(M:ℤ) • p.y-t • p.x
def a (p:Frame M t):Z:=(M:ℤ) • p.x-t • p.y
theorem norm_z (p:Frame M t) (e:(M:ℤ)^2-t^2=(D:ℤ)):N p.z=(D:ℤ):=by
  rw [z,lagrange,p.hx,p.hy,p.hxy,← sq,e]
theorem formula (p:Frame M t):-(cr p.x p.z)=p.u:=by
  rw [z,cr_cr,show dot p.x p.x=(M:ℤ) from p.hx,p.hxy,neg_sub,u]
structure Data (p:Frame M t) (D:ℕ) where
  h:ℕ
  n:ℕ
  w:Z
  v:Z
  r:ℤ
  hh:0 < h
  hn:0 < n
  hD:D=h^2*n
  hz:p.z=(h:ℤ) • w
  hu:p.u=(h:ℤ) • (r • w+(n:ℤ) • v)
  h0:0 ≤ r
  hr:r < (n:ℤ)
  hsq:(n:ℤ)∣r^2+(M:ℤ)
theorem data (p:Frame M t) (hd:0 < D) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    Nonempty (Data p D):=by
  obtain ⟨h,n,w,l,hh,hn,hD,hz,hw,hl⟩:=primitive hd (p.norm_z e)
  have ho:dot p.x w=0:=by
    have he:dot p.x p.z=0:=dot_cr_left ..
    rw [hz,dot_smul] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  obtain ⟨r,v,h0,hr,hsq,hu⟩:=scalar_witness p.hx hw ho hl hn
  refine ⟨⟨h,n,w,v,r,hh,hn,hD,hz,?_,h0,hr,hsq⟩⟩
  rw [← p.formula,hz,cr_smul,← smul_neg,hu]
abbrev Tag (D:ℕ):=D.divisors × D.divisors × Bool
theorem tag_card (D:ℕ):Fintype.card (Tag D)=2*D.divisors.card^2:=by
  simp [Tag]; ring
noncomputable def Data.mark {p:Frame M t} (s:Data p D):Tag D :=
  (⟨s.h,Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self s.h (by decide:2 ≠ 0)) _) (dvd_of_eq s.hD.symm),
    by rw [s.hD]; exact mul_ne_zero (pow_ne_zero _ s.hh.ne') s.hn.ne'⟩⟩,
   ⟨(rtag M s.n s.r).1,Nat.mem_divisors.mpr
    ⟨dvd_trans (rtag_dvd ..) (dvd_trans (dvd_mul_left ..) (dvd_of_eq s.hD.symm)),
      by rw [s.hD]; exact mul_ne_zero (pow_ne_zero _ s.hh.ne') s.hn.ne'⟩⟩,
   (rtag M s.n s.r).2)
theorem mark_eq (hm:Squarefree M) {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark):s.h=s'.h∧s.n=s'.n∧s.r=s'.r:=by
  have hh:s.h=s'.h:=congrArg (fun c:Tag D => c.1.val) he
  have hn:s.n=s'.n:=by
    have e:=s.hD.symm.trans s'.hD
    rw [← hh] at e
    exact mul_left_cancel₀ (pow_ne_zero _ s.hh.ne') e
  have hg:rtag M s.n s.r=rtag M s'.n s'.r:=congrArg
    (fun c:Tag D => (c.2.1.val,c.2.2)) he
  rw [← hn] at hg
  exact ⟨hh,hn,rtag_inj hm s.hn s.hsq (by rw [hn]; exact s'.hsq)
    s.h0 s.hr s'.h0 (by rw [hn];exact s'.hr) hg⟩
theorem matching (hm:Squarefree M) {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark) (i j:Fin 3) :
    (D:ℤ)∣(M:ℤ)*q.z i*p.z j+q.u i*p.u j:=by
  obtain ⟨hh,hn,hr⟩:=mark_eq hm he
  obtain ⟨k,hk⟩:=s.hsq
  rw [s.hD,s.hz,s'.hz,s.hu,s'.hu,←hh,←hn,←hr]
  push_cast
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  refine ⟨k*s'.w i*s.w j+s.r*(s'.w i*s.v j+s'.v i*s.w j) +
    (s.n:ℤ)*s'.v i*s.v j,?_⟩
  linear_combination (s.h:ℤ)^2*s'.w i*s.w j*hk
end Frame
theorem dot_add (x y z:Z):dot x (y+z)=dot x y+dot x z:=by simp [dot]; ring
theorem dot_add_left (x y z:Z):dot (x+y) z=dot x z+dot y z:=by simp [dot]; ring
theorem frame_identity {K:Type} [CommRing K] (x y:V K) (i j:Fin 3) :
    (N y*x i-dot x y*y i)*x j+(N x*y i-dot x y*x i)*y j +
      cr x y i*cr x y j=if i=j then N x*N y-dot x y^2 else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [N,dot,cr] <;> ring!
structure Orth (g:ℕ) where
  row:Fin 3 → Z
  ortho:∀ i j:Fin 3,dot (row i) (row j)=if i=j then (g:ℤ)^2 else 0
namespace Frame
variable {M D:ℕ} {t:ℤ}
def E (p q:Frame M t) (i:Fin 3):Z :=
  q.a i • p.x+q.u i • p.y+q.z i • p.z
theorem multX (p q:Frame M t) (i:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) p.x=(D:ℤ)*q.x i:=by
  rw [E,dot_add_left,dot_add_left,dot_smul_left,dot_smul_left,dot_smul_left,
    show dot p.x p.x=(M:ℤ) from p.hx,dot_symm p.y p.x,p.hxy,
    dot_symm p.z p.x,show dot p.x p.z=0 from dot_cr_left ..,←e]
  simp only [a,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem multY (p q:Frame M t) (i:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) p.y=(D:ℤ)*q.y i:=by
  rw [E,dot_add_left,dot_add_left,dot_smul_left,dot_smul_left,dot_smul_left,
    show dot p.y p.y=(M:ℤ) from p.hy,p.hxy,dot_symm p.z p.y,
    show dot p.y p.z=0 from dot_cr_right ..,←e]
  simp only [a,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem multZ (p q:Frame M t) (i:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) p.z=(D:ℤ)*q.z i:=by
  rw [E,dot_add_left,dot_add_left,dot_smul_left,dot_smul_left,dot_smul_left,
    show dot p.x p.z=0 from dot_cr_left ..,show dot p.y p.z=0 from dot_cr_right ..,
    show dot p.z p.z=(D:ℤ) from p.norm_z e]
  ring
theorem gram_E (p q:Frame M t) (i j:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) (E p q j)=if i=j then (D:ℤ)^2 else 0:=by
  have hf:=frame_identity q.x q.y j i
  rw [q.hx,q.hy,q.hxy,← sq,e] at hf
  rw [show E p q j=q.a j • p.x+q.u j • p.y+q.z j • p.z from rfl,
    dot_add,dot_add,dot_smul,dot_smul,dot_smul,multX p q i e,multY p q i e,multZ p q i e]
  simp only [a,u,z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h:i=j
  · rw [if_pos h.symm] at hf
    rw [if_pos h]
    linear_combination (D:ℤ)*hf
  · rw [if_neg (Ne.symm h)] at hf
    rw [if_neg h]
    linear_combination (D:ℤ)*hf
theorem dvd_E (hm:Squarefree M) (e:(M:ℤ)^2-t^2=(D:ℤ))
    {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark) (i j:Fin 3) :
    (D:ℤ)∣(Int.gcd (M:ℤ) t:ℤ)*E p q i j:=by
  have h:(D:ℤ)∣(M:ℤ)*E p q i j:=by
    have k:(M:ℤ)*E p q i j=(D:ℤ)*(q.x i*p.x j) +
        ((M:ℤ)*q.z i*p.z j+q.u i*p.u j):=by
      rw [←e]
      simp only [E,a,u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [k]
    exact dvd_add (dvd_mul_right ..) (matching hm he i j)
  let a:=(Int.gcd D M:ℤ)
  have ha:a∣(D:ℤ):=Int.gcd_dvd_left ..
  have hb:a∣(M:ℤ):=Int.gcd_dvd_right ..
  have hc:a∣t:=by
    apply ((Int.squarefree_natCast.mpr hm).squarefree_of_dvd hb).isRadical 2
    rw [show t^2=(M:ℤ)^2-D by linarith]
    exact dvd_sub (dvd_pow hb (by decide)) ha
  have hg:a∣(Int.gcd (M:ℤ) t:ℤ):=by
    rw [Int.gcd_eq_gcd_ab]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hc _)
  exact dvd_trans (gcd_mul h) (mul_dvd_mul hg (dvd_refl _))
theorem transport (hm:Squarefree M) (hD:0 < D) (e:(M:ℤ)^2-t^2=(D:ℤ))
    {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark) :
    let g:=Int.gcd (M:ℤ) t
    ∃ R:Orth g,∀ i,dot (R.row i) p.x=(g:ℤ)*q.x i∧dot (R.row i) p.y=(g:ℤ)*q.y i:=by
  intro g
  choose r hr using dvd_E hm e he
  have heq (i:Fin 3):(D:ℤ) • r i=(g:ℤ) • E p q i:=funext fun j => (hr i j).symm
  have h0:(D:ℤ) ≠ 0:=by positivity
  have gram (i j:Fin 3):dot (r i) (r j)=if i=j then (g:ℤ)^2 else 0:=by
    have hh:=congrArg₂ dot (heq i) (heq j)
    simp only [dot_smul_left,dot_smul,gram_E p q i j e] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    by_cases hij:i=j <;> simp only [hij,if_true,if_false] at hh ⊢ <;> linear_combination hh
  refine ⟨⟨r,gram⟩,fun i => ?_⟩
  have hx:=congrArg (fun z => dot z p.x) (heq i)
  have hy:=congrArg (fun z => dot z p.y) (heq i)
  simp only [dot_smul_left,multX p q i e,multY p q i e] at hx hy
  exact ⟨mul_left_cancel₀ h0 (by change (D:ℤ)*dot (r i) p.x = _;linear_combination hx),
    mul_left_cancel₀ h0 (by change (D:ℤ)*dot (r i) p.y = _;linear_combination hy)⟩
end Frame
section Field
variable {K:Type} [Field K]
theorem isotropic_line {x y:V K} (hx:N x=0) (hy:N y=0) (hxy:dot x y=0)
    (j:Fin 3) (hj:x j=1):∃ a:K,y=a • x:=by
  have e:cr x y=0:=by
    funext i
    have h:=frame_identity x y i i
    simp only [hx,hy,hxy,zero_mul,sub_zero,zero_add,if_true,zero_pow (by decide:2 ≠ 0)] at h
    exact (mul_eq_zero.mp h).elim id id
  let b:V K:=fun i => if i=j then 1 else 0
  have hb:dot b x=1:=by
    unfold b; fin_cases j <;> simp [dot] <;> exact hj
  have h:=cr_cr b x y
  rw [e,hb,one_smul,show cr b 0=0 by funext i;fin_cases i <;> simp [cr]] at h
  exact ⟨dot b y,(sub_eq_zero.mp h.symm).symm⟩
theorem Ncyc (x:V K) (j:Fin 3) :
    N x=x j^2+x (j+1)^2+x (j+2)^2:=by
  fin_cases j <;> norm_num [N,dot] <;> ring!
end Field
abbrev Chart (p:ℕ):={u:Fin 3 × V (ZMod p) // u.2 u.1=1∧N u.2=0}
abbrev Label (p:ℕ):=Option (Fin 3 × Fin p × Bool)
def flag {p:ℕ} (r:ZMod p):Bool:=decide (r.val ≤ (-r).val)
def chartKey {p:ℕ} [NeZero p] (c:Chart p):Fin 3 × Fin p × Bool :=
  let j:=c.val.1
  let x:=c.val.2
  (j,⟨(x (j+1)).val,(x (j+1)).val_lt⟩,flag (x (j+2)))
theorem chartKey_inj {p:ℕ} [Fact p.Prime]:Function.Injective (chartKey (p:=p)):=by
  rintro ⟨⟨j,x⟩,hx,hx0⟩ ⟨⟨k,y⟩,hy,hy0⟩ h
  have ej:j=k:=congrArg Prod.fst h
  subst k
  change x j=1 at hx
  change y j=1 at hy
  change N x=0 at hx0
  change N y=0 at hy0
  have e₁:x (j+1)=y (j+1):=ZMod.val_injective p
    (congrArg (fun c:Fin 3 × Fin p × Bool => c.2.1.val) h)
  have ef:flag (x (j+2))=flag (y (j+2)):=congrArg (fun c => c.2.2) h
  have he:x (j+2)^2=y (j+2)^2:=by
    rw [Ncyc x j,hx,e₁] at hx0
    rw [Ncyc y j,hy] at hy0
    exact add_left_cancel (hx0.trans hy0.symm)
  have e₂:x (j+2)=y (j+2):=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
    · exact e
    rw [e] at ef ⊢
    simp only [flag,neg_neg,decide_eq_decide] at ef
    apply ZMod.val_injective p
    omega
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  change x=y
  funext i
  rcases (by decide:∀ i j:Fin 3,i=j∨i=j+1∨i=j+2) i j with rfl | rfl | rfl
  · exact hx.trans hy.symm
  · exact e₁
  · exact e₂
def chartVec {p:ℕ} (o:Option (Chart p)):V (ZMod p) :=
  match o with
  | none => 0
  | some c => c.val.2
def label {p:ℕ} [NeZero p] (o:Option (Chart p)):Label p :=
  o.map chartKey
theorem label_inj {p:ℕ} [Fact p.Prime]:Function.Injective (label (p:=p)):=by
  intro u v h
  cases u <;> cases v <;> simp [label] at h ⊢
  exact chartKey_inj h
namespace Orth
variable {g p:ℕ} [Fact p.Prime]
def Fits (r:Orth g) (u:V (ZMod p)):Prop :=
  ∃ A:Z,red p A=u∧(p:ℤ)^2∣N A ∧
    (∀ i,(p:ℤ)^2∣dot A (r.row i)) ∧
    ∀ i,∃ c:ℤ,red p (r.row i)=(c:ZMod p) • u
omit [Fact p.Prime] in
theorem row_dvd (r:Orth g) (hp:p∣g) (i j:Fin 3) :
    (p:ℤ)^2∣dot (r.row i) (r.row j):=by
  rw [r.ortho]
  split
  · exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp) 2
  · exact dvd_zero _
theorem exists_chart (r:Orth g) (hp:p∣g) :
    ∃ o:Option (Chart p),r.Fits (chartVec o):=by
  have e (i j:Fin 3):dot (red p (r.row i)) (red p (r.row j))=0:=by
    rw [red_dot,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (dvd_pow_self _ (by decide:2 ≠ 0)) (r.row_dvd hp i j)
  by_cases hz:∀ i,red p (r.row i)=0
  · exact ⟨none,0,by funext i;simp [red,chartVec],by simp [N,dot],
      fun i => by simp [dot],fun i => ⟨0,by simp [hz i]⟩⟩
  push Not at hz
  obtain ⟨i,hi⟩:=hz
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hi
  change red p (r.row i) j ≠ 0 at hj
  let a:=(red p (r.row i) j)⁻¹
  let u:=a • red p (r.row i)
  have hu:u j=1:=inv_mul_cancel₀ hj
  have hn:N u=0:=by unfold u; rw [N_smul,show N (red p (r.row i))=0 from e i i,mul_zero]
  refine ⟨some ⟨(j,u),hu,hn⟩,(a.val:ℤ) • r.row i,?_,?_,?_,?_⟩
  · rw [red_smul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rfl
  · rw [N_smul]
    exact dvd_mul_of_dvd_right (r.row_dvd hp i i) _
  · intro k
    rw [dot_smul_left]
    exact dvd_mul_of_dvd_right (r.row_dvd hp i k) _
  · intro k
    have hk:N (red p (r.row k))=0:=e k k
    have he:dot u (red p (r.row k))=0:=by unfold u;rw [dot_smul_left,e,mul_zero]
    obtain ⟨c,hc⟩:=isotropic_line hn hk he j hu
    exact ⟨c.val,by rw [Int.cast_natCast,ZMod.natCast_zmod_val]; exact hc⟩
end Orth
theorem dot_dvd {p:ℕ} {x y:Z} (hx:red p x=0) (hy:red p y=0) :
    (p:ℤ)^2∣dot x y:=by
  obtain ⟨a,rfl⟩:=(red_zero _ _).mp hx
  obtain ⟨b,rfl⟩:=(red_zero _ _).mp hy
  rw [dot_smul_left,dot_smul,← mul_assoc,← sq]
  exact dvd_mul_right ..
theorem red_sub (p:ℕ) (x y:Z):red p (x-y)=red p x-red p y:=by
  funext i; simp [red]
theorem pair_base {p:ℕ} (x y a:Z) {c d:ℤ}
    (hx:red p x=(c:ZMod p) • red p a) (hy:red p y=(d:ZMod p) • red p a)
    (haa:(p:ℤ)^2∣N a) (hax:(p:ℤ)^2∣dot a x) :
    (p:ℤ)^2∣dot x y-c*dot a y:=by
  have he:red p (x-c • a)=0:=by rw [red_sub,red_smul,hx,sub_self]
  have hf:red p (y-d • a)=0:=by rw [red_sub,red_smul,hy,sub_self]
  have h:dot x y-c*dot a y=dot (x-c • a) (y-d • a) +
      d*(dot a x-c*N a):=by
    simp [dot,N]; ring
  rw [h]
  exact dvd_add (dot_dvd he hf)
    (dvd_mul_of_dvd_right (dvd_sub hax (dvd_mul_of_dvd_right haa _)) _)
namespace Orth
theorem fits_pair {g p:ℕ} [Fact p.Prime] {r s:Orth g} {u:V (ZMod p)}
    (hr:r.Fits u) (hs:s.Fits u) (i j:Fin 3) :
    (p:ℤ)^2∣2*dot (r.row i) (s.row j):=by
  obtain ⟨a,ha,haa,hax,h₁⟩:=hr
  obtain ⟨b,hb,hbb,hby,h₂⟩:=hs
  obtain ⟨c,hc⟩:=h₁ i
  obtain ⟨d,hd⟩:=h₂ j
  have he:red p (a-b)=0:=by rw [red_sub,ha,hb,sub_self]
  have hab:(p:ℤ)^2∣2*dot a b:=by
    rw [show 2*dot a b=(N a+N b)-dot (a-b) (a-b) by simp [dot,N];ring]
    exact dvd_sub (dvd_add haa hbb) (dot_dvd he he)
  have h₃:=pair_base (p:=p) (c:=c) (d:=d) (r.row i) (s.row j) a
    (by rw [ha,hc]) (by rw [ha,hd]) haa (hax i)
  have h₄:=pair_base (p:=p) (c:=d) (d:=1) (s.row j) a b
    (by rw [hb,hd]) (by rw [ha,hb,Int.cast_one,one_smul]) hbb (hby j)
  rw [dot_symm (s.row j) a,dot_symm b a] at h₄
  rw [show 2*dot (r.row i) (s.row j) =
    2*(dot (r.row i) (s.row j)-c*dot a (s.row j)) +
    2*c*(dot a (s.row j)-d*dot a b)+c*d*(2*dot a b) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₃ _) (dvd_mul_of_dvd_right h₄ _))
    (dvd_mul_of_dvd_right hab _)
abbrev Mark (g:ℕ):=(p:g.primeFactors) → Label p.val
noncomputable def chart {g:ℕ} (r:Orth g) (p:g.primeFactors):Option (Chart p.val) :=
  have:Fact p.val.Prime:=⟨Nat.prime_of_mem_primeFactors p.property⟩
  (r.exists_chart (Nat.dvd_of_mem_primeFactors p.property)).choose
noncomputable def mark {g:ℕ} (r:Orth g):Mark g:=fun p =>
  have:NeZero p.val:=⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  label (r.chart p)
theorem mark_equal {g:ℕ} (hg:Squarefree g) {r s:Orth g}
    (e:r.mark=s.mark) (i j:Fin 3):(g:ℤ)^2∣2*dot (r.row i) (s.row j):=by
  have h (p:ℕ) (hp:p∈g.primeFactors):(p:ℤ)^2∣2*dot (r.row i) (s.row j):=by
    have:Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors hp⟩
    let k:g.primeFactors:=⟨p,hp⟩
    have he:r.chart k=s.chart k:=label_inj (congrFun e k)
    have hr:r.Fits (chartVec (r.chart k)) :=
      (r.exists_chart (Nat.dvd_of_mem_primeFactors hp)).choose_spec
    have hs:s.Fits (chartVec (s.chart k)) :=
      (s.exists_chart (Nat.dvd_of_mem_primeFactors hp)).choose_spec
    rw [he] at hr
    exact fits_pair hr hs i j
  have he:g = ∏ p∈g.primeFactors,p:=(Nat.prod_primeFactors_of_squarefree hg).symm
  conv_lhs => rw [he,Nat.cast_prod,← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    have hc:=(Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab
    have hcop:IsCoprime (a:ℤ) (b:ℤ):=by rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast];exact hc.gcd_eq_one
    exact hcop.pow
  · exact h
theorem mark_card {g:ℕ} (hg:Squarefree g) :
    Fintype.card (Mark g) ≤ 7^g.primeFactors.card*g:=by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ p:g.primeFactors,7*p.val:=by
      apply Finset.prod_le_prod'
      intro p _
      simp [Label]
      have hp:=(Nat.prime_of_mem_primeFactors p.property).pos
      omega
    _ = _:=by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
        Finset.prod_coe_sort g.primeFactors (fun x:ℕ => x),Nat.prod_primeFactors_of_squarefree hg]
end Orth
theorem norm_nonneg (x:Z):0 ≤ N x:=by
  unfold N dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
namespace Orth
variable {g:ℕ}
theorem normrow (s:Orth g) (i:Fin 3):N (s.row i)=(g:ℤ)^2:=by
  rw [N,s.ortho,if_pos rfl]
theorem separates (hg:0 < g) (s:Orth g) {u:Z}
    (hu:∀ j,dot u (s.row j)=0):u=0:=by
  let z:=cr (s.row 0) (s.row 1)
  have hz:N z=(g:ℤ)^4:=by
    unfold z
    rw [lagrange,normrow,normrow,s.ortho,if_neg (by decide:(0:Fin 3) ≠ 1)]
    ring
  have e₁:cr (s.row 2) z=0:=by
    unfold z
    rw [cr_cr,s.ortho,s.ortho,if_neg (by decide:(2:Fin 3) ≠ 1),
      if_neg (by decide:(2:Fin 3) ≠ 0),zero_smul,zero_smul,sub_zero]
  have hne:dot (s.row 2) z ≠ 0:=by
    have e:=lagrange (s.row 2) z
    intro hc
    rw [e₁,hc,hz,normrow,show N (0:Z)=0 by simp [N,dot],zero_pow (by decide:2 ≠ 0),
      sub_zero] at e
    exact (by positivity:(g:ℤ)^2*g^4 ≠ 0) e.symm
  have e₂:cr u z=0:=by
    unfold z
    rw [cr_cr,hu,hu,zero_smul,zero_smul,sub_zero]
  have e:=cr_cr (s.row 2) u z
  rw [e₂,dot_symm _ u,hu,zero_smul,sub_zero,
    show cr (s.row 2) 0=0 by funext j;fin_cases j <;> simp [cr]] at e
  funext i
  have h:=congrFun e.symm i
  exact (mul_eq_zero.mp (show dot (s.row 2) z*u i=0 from h)).resolve_left hne
theorem by_dots (hg:0 < g) (s:Orth g) {u v:Z}
    (he:∀ j,dot u (s.row j)=dot v (s.row j)):u=v:=by
  apply sub_eq_zero.mp
  apply separates hg s
  intro j
  rw [show dot (u-v) (s.row j)=dot u (s.row j)-dot v (s.row j) by simp [dot];ring,he,sub_self]
abbrev Small:=Fin 3 → Fin 3 → Fin 5
theorem small_card:Fintype.card Small=5^9:=by simp [Small]
theorem small_code (hg:Squarefree g) {r s:Orth g} (hm:r.mark=s.mark) :
    ∃ f:Small,∀ i j,2*dot (r.row i) (s.row j)=(g:ℤ)^2*(((f i j).val:ℤ)-2):=by
  have hp:0 < (g:ℤ)^2:=by have:=hg.ne_zero; positivity
  have h (i j:Fin 3):∃ c:Fin 5,
      2*dot (r.row i) (s.row j)=(g:ℤ)^2*((c.val:ℤ)-2):=by
    obtain ⟨a,ha⟩:=mark_equal hg hm i j
    have h₁:-2 ≤ a:=by
      apply le_of_mul_le_mul_left _ hp
      rw [← ha]
      let x:=r.row i
      let y:=s.row j
      have e:N (x+y)=N x+N y+2*dot x y:=by simp [N,dot];ring
      have h:=norm_nonneg (x+y)
      rw [e,show N x = _ from normrow r i,show N y = _ from normrow s j] at h
      unfold x y at h
      linarith
    have h₂:a ≤ 2:=by
      apply le_of_mul_le_mul_left _ hp
      rw [← ha]
      let x:=r.row i
      let y:=s.row j
      have e:N (x-y)=N x+N y-2*dot x y:=by simp [N,dot];ring
      have h:=norm_nonneg (x-y)
      rw [e,show N x = _ from normrow r i,show N y = _ from normrow s j] at h
      unfold x y at h
      linarith
    exact ⟨⟨(a+2).toNat,by omega⟩,by simp only;rw [ha,show ((a+2).toNat:ℤ)-2=a by omega]⟩
  choose f hf using h
  exact ⟨f,hf⟩
noncomputable def reference (g:ℕ) (m:Mark g) (r:Orth g):Orth g:=by
  classical
  exact if h:∃ s:Orth g,s.mark=m then h.choose else r
theorem encodable (hg:Squarefree g) :
    ∃ f:Orth g → Mark g × Small,Function.Injective f:=by
  classical
  have h (r:Orth g):r.mark=(reference g r.mark r).mark:=by
    have hex:∃ s:Orth g,s.mark=r.mark:=⟨r,rfl⟩
    rw [reference,dif_pos hex]
    exact hex.choose_spec.symm
  choose c hc using fun r => small_code hg (h r)
  refine ⟨fun r => (r.mark,c r),?_⟩
  intro r s he
  have hm:r.mark=s.mark:=congrArg Prod.fst he
  have hf:c r=c s:=congrArg Prod.snd he
  have hq:reference g r.mark r=reference g s.mark s:=by
    have hex:∃ u:Orth g,u.mark=s.mark:=⟨s,rfl⟩
    rw [hm,reference,reference,dif_pos hex,dif_pos hex]
  have hr:r.row=s.row:=by
    funext i
    apply by_dots (Nat.pos_of_ne_zero hg.ne_zero) (reference g s.mark s)
    intro j
    have h₁:=hc r i j
    rw [hf,hq] at h₁
    exact mul_left_cancel₀ (by decide:(2:ℤ) ≠ 0) (h₁.trans (hc s i j).symm)
  cases r;cases s;congr
end Orth
namespace Frame
variable {M D:ℕ} {t:ℤ}
noncomputable def pick {α β:Type} (f:α → β) (b:β) (x:α):α:=by
  classical
  exact if h:∃ y,f y=b then h.choose else x
theorem pick_spec {α β:Type} (f:α → β) (x:α):f (pick f (f x) x)=f x:=by
  classical
  have h:∃ y,f y=f x:=⟨x,rfl⟩
  rw [pick,dif_pos h]
  exact h.choose_spec
theorem pick_eq {α β:Type} (f:α → β) (x y:α) (he:f x=f y) :
    pick f (f x) x=pick f (f y) y:=by
  classical
  have h:∃ z,f z=f y:=⟨y,rfl⟩
  rw [he,pick,pick,dif_pos h,dif_pos h]
theorem gcd_sqfree (hm:Squarefree M) (t:ℤ):Squarefree (Int.gcd M t) :=
  hm.squarefree_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..))
theorem frame_encodable (hm:Squarefree M) (hD:0 < D) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    let g:=Int.gcd M t
    ∃ f:Frame M t → Tag D × Orth.Mark g × Orth.Small,Function.Injective f:=by
  classical
  intro g
  let d:∀ p:Frame M t,Data p D:=fun p => Classical.choice (p.data hD e)
  let f:Frame M t → Tag D:=fun p => (d p).mark
  let b (p:Frame M t):=pick f (f p) p
  have h (p:Frame M t):(d (b p)).mark=(d p).mark:=pick_spec f p
  choose r hr using fun p => transport hm hD e (h p)
  have hg:Squarefree g:=gcd_sqfree hm t
  obtain ⟨k,hk⟩:=Orth.encodable hg
  refine ⟨fun p => (f p,k (r p)),?_⟩
  intro p q he
  have hf:f p=f q:=congrArg Prod.fst he
  have er:r p=r q:=hk (congrArg Prod.snd he)
  have eb:b p=b q:=pick_eq f p q hf
  have h0:(g:ℤ) ≠ 0:=Int.natCast_ne_zero.mpr hg.ne_zero
  have ex:p.x=q.x:=by
    funext i
    have v:=(hr p i).1
    rw [er,eb] at v
    exact mul_left_cancel₀ h0 (v.symm.trans (hr q i).1)
  have ey:p.y=q.y:=by
    funext i
    have v:=(hr p i).2
    rw [er,eb] at v
    exact mul_left_cancel₀ h0 (v.symm.trans (hr q i).2)
  cases p;cases q;congr
end Frame
abbrev Sphere (M:ℕ):={x:Z // N x=(M:ℤ)}
theorem sq_coord (x:Z) (i:Fin 3):x i^2 ≤ N x:=by
  fin_cases i <;> simp [N,dot] <;>
    nlinarith! [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
instance sphere_finite (M:ℕ):Finite (Sphere M):=by
  have e (x:Sphere M) (i:Fin 3):0 ≤ x.val i+M∧x.val i+M ≤ 2*(M:ℤ):=by
    have h:=sq_coord x.val i
    rw [x.property] at h
    have lo:(0:ℤ) ≤ x.val i*(x.val i+1):=by
      rcases le_or_gt 0 (x.val i) with hl | hl
      · exact mul_nonneg hl (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hi:(0:ℤ) ≤ x.val i*(x.val i-1):=by
      rcases le_or_gt (x.val i) 0 with hl | hl
      · exact mul_nonneg_of_nonpos_of_nonpos hl (by omega)
      · exact mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith
  let f:Sphere M → Fin 3 → Fin (2*M+1):=fun x i =>
    ⟨(x.val i+M).toNat,by have:=e x i;omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have h:(x.val i+M).toNat=(y.val i+M).toNat:=congrArg Fin.val (congrFun he i)
  have:=(e x i).1
  have:=(e y i).1
  omega
theorem r_count (M:ℕ):Nat.card (Sphere M) =
    Nat.card {v:ℤ × ℤ × ℤ // v.1^2+v.2.1^2+v.2.2^2=(M:ℤ)}:=by
  apply Nat.card_congr
  refine ⟨fun x => ⟨(x.val 0,x.val 1,x.val 2),by simpa [sq,N,dot] using x.property⟩,
    fun v => ⟨![v.val.1,v.val.2.1,v.val.2.2],by simpa [sq,N,dot] using v.property⟩,?_,?_⟩
  · intro x
    apply Subtype.ext; funext i; fin_cases i <;> rfl
  · intro v; rfl
theorem basic {M D:ℕ} {t:ℤ} (hm:Squarefree M) (hD:0 < D)
    (e:(M:ℤ)^2-t^2=(D:ℤ)) (s:Finset (Sphere M × Sphere M))
    (hs:∀ p∈s,dot p.1.val p.2.val=t) :
    s.card ≤ (2*D.divisors.card^2) *
      (7^(Int.gcd M t).primeFactors.card*Int.gcd M t*5^9):=by
  let g:=Int.gcd M t
  have hg:Squarefree g:=Frame.gcd_sqfree hm t
  obtain ⟨f,hf⟩:=Frame.frame_encodable hm hD e
  let k:s → Frame M t:=fun p =>
    ⟨p.val.1.val,p.val.2.val,p.val.1.property,p.val.2.property,hs _ p.property⟩
  have hk:Function.Injective k:=by
    intro p q h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Frame.x h)) (Subtype.ext (congrArg Frame.y h)))
  have h:=Fintype.card_le_of_injective (f ∘ k) (hf.comp hk)
  rw [Fintype.card_coe,Fintype.card_prod,Frame.tag_card,Fintype.card_prod,Orth.small_card] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Orth.mark_card hg)))
open Finset
abbrev Pair (M:ℕ):=Sphere M × Sphere M
def angle {M:ℕ} (p:Pair M):=dot p.1.val p.2.val
def Interior (M:ℕ) (t:ℤ):=-(M:ℤ) < t∧t < (M:ℤ)
def SizeBound (M K:ℕ):=∀ D:ℕ,D ≤ M^2 → D.divisors.card ≤ K
theorem seven_bound {g K:ℕ} (hg:Squarefree g) (hk:g.divisors.card ≤ K) :
    7^g.primeFactors.card ≤ K^3:=by
  have e:g.divisors.card=2^g.primeFactors.card:=by
    rw [Nat.card_divisors hg.ne_zero,← Finset.prod_const (s:=g.primeFactors)]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree hg (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  rw [e] at hk
  apply le_trans _ (Nat.pow_le_pow_left hk 3)
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _
theorem interior_bound {M K g:ℕ} {t:ℤ} (hm:Squarefree M) (hk:SizeBound M K)
    (ht:Interior M t) (hg:Int.gcd M t=g)
    (s:Finset (Pair M)) (hs:∀ p∈s,angle p=t) :
    s.card ≤ 2*5^9*K^5*g:=by
  obtain ⟨ht₁,ht₂⟩:=ht
  have h:0 < (M:ℤ)^2-t^2:=by nlinarith
  let D:=((M:ℤ)^2-t^2).toNat
  have he:(M:ℤ)^2-t^2=(D:ℤ):=(Int.toNat_of_nonneg h.le).symm
  have hD:0 < D:=by omega
  have hD':D ≤ M^2:=by
    have e:(D:ℤ) ≤ (M:ℤ)^2:=by rw [←he]; exact sub_le_self _ (sq_nonneg _)
    exact_mod_cast e
  have hgb:Int.gcd M t ≤ M^2:=by
    have h₁:Int.gcd M t ≤ M:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero)
      (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..))
    exact h₁.trans (Nat.le_self_pow (by decide) _)
  have hh:=basic hm hD he s hs
  have hb:=seven_bound (Frame.gcd_sqfree hm t) (hk _ hgb)
  rw [hg] at hh hb
  calc
    _ ≤ _:=hh
    _ ≤ (2*K^2)*(K^3*g*5^9):=by
      gcongr
      exact hk _ hD'
    _ = _:=by ring
theorem split_power {M:ℕ} (h:Split M) {t:ℤ} {k:ℕ}
    (he:(5:ℤ)^k∣(M:ℤ)^2-t^2) :
    (5:ℤ)^k∣(M:ℤ)-t∨(5:ℤ)^k∣(M:ℤ)+t:=by
  rw [sq_sub_sq,mul_comm] at he
  have hp:Prime (5:ℤ):=by decide
  by_cases ht:(5:ℤ)∣(M:ℤ)-t
  · left
    apply hp.pow_dvd_of_dvd_mul_right k _ he
    intro h'
    have hd:(5:ℤ)∣2*(M:ℤ):=by rw [show 2*(M:ℤ)=((M:ℤ)-t)+((M:ℤ)+t) by ring]; exact dvd_add ht h'
    have hn:5∣M:=by exact_mod_cast (hp.dvd_or_dvd hd).resolve_left (by decide)
    unfold Split at h
    omega
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left k ht he)
def tList (M g q:ℕ):Finset ℤ :=
  let t:=(Icc 1 (2*M/(g*q))).image (fun a => (M:ℤ)-((g*q*a:ℕ):ℤ))
  t ∪ t.image (fun a => -a)
theorem tList_card (M g q:ℕ):(tList M g q).card ≤ 2*(2*M/(g*q)):=by
  let s:=Icc 1 (2*M/(g*q))
  let t:=s.image (fun a => (M:ℤ)-((g*q*a:ℕ):ℤ))
  have h:t.card ≤ s.card:=Finset.card_image_le
  have h':s.card=2*M/(g*q):=by simp [s,Nat.card_Icc]
  unfold tList
  apply le_trans (Finset.card_union_le _ _)
  have e:=Finset.card_image_le (s:=t) (f:=fun a => -a)
  change t.card+(t.image (fun a => -a)).card ≤ _
  omega
theorem tList_mem {M g k:ℕ} (h:Split M) {t:ℤ} (ht:Interior M t)
    (hg:Int.gcd M t=g) (he:(5:ℤ)^k∣(M:ℤ)^2-t^2) :
    t∈tList M g (5^k):=by
  have hm:g∣M:=Int.natCast_dvd_natCast.mp (by rw [←hg];exact Int.gcd_dvd_left ..)
  have hd:(g:ℤ)∣t:=by rw [←hg]; exact Int.gcd_dvd_right ..
  have hc:Nat.Coprime g (5^k):=by
    have hf:¬ 5∣g:=by intro h';have:=dvd_trans h' hm;unfold Split at h;omega
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide:Nat.Prime 5)).mpr hf).symm.pow_right _
  have key (u:ℤ) (hu:Interior M u) (hg':(g:ℤ)∣u) (hq:(5:ℤ)^k∣(M:ℤ)-u) :
      u∈(Icc 1 (2*M/(g*5^k))).image (fun a => (M:ℤ)-((g*5^k*a:ℕ):ℤ)):=by
    obtain ⟨hl,hr⟩:=hu
    let v:=((M:ℤ)-u).toNat
    have ev:(v:ℤ)=(M:ℤ)-u:=Int.toNat_of_nonneg (by omega)
    have hvg:g∣v:=Int.natCast_dvd_natCast.mp (by rw [ev];exact dvd_sub (Int.natCast_dvd_natCast.mpr hm) hg')
    have hvq:5^k∣v:=Int.natCast_dvd_natCast.mp (by rw [ev];push_cast;exact hq)
    obtain ⟨a,ha⟩:=hc.mul_dvd_of_dvd_of_dvd hvg hvq
    have hpos:0 < g*5^k:=Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ha;omega)
    refine mem_image.mpr ⟨a,mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · by_contra! hh
      rw [show a=0 by omega,mul_zero] at ha
      omega
    · rw [Nat.le_div_iff_mul_le hpos,mul_comm,←ha]
      omega
    · rw [←ha,ev];ring
  apply mem_union.mpr
  rcases split_power h he with e | e
  · exact Or.inl (key t ht hd e)
  · exact Or.inr (mem_image.mpr ⟨-t,key (-t) (by unfold Interior at *;omega)
      (dvd_neg.mpr hd) (by simpa using e),neg_neg t⟩)
open Finset
theorem fixed_g_bound {M K k g:ℕ} (hm:Squarefree M) (hk:SizeBound M K) (h:Split M)
    (s:Finset (Pair M))
    (hs:∀ p∈s,Interior M (angle p)∧Int.gcd M (angle p)=g ∧
      (5:ℤ)^k∣(M:ℤ)^2-angle p^2) :
    5^k*s.card ≤ 8*5^9*K^5*M:=by
  have hmap:∀ p∈s,angle p∈tList M g (5^k):=by
    intro p hp
    obtain ⟨ht,hg,he⟩:=hs p hp
    exact tList_mem h ht hg he
  have hcnt (t:ℤ) (_:t∈tList M g (5^k)) :
      (s.filter fun p => angle p=t).card ≤ 2*5^9*K^5*g:=by
    by_cases hp:(s.filter fun p => angle p=t).Nonempty
    · obtain ⟨p,hp⟩:=hp
      obtain ⟨hps,rfl⟩:=mem_filter.mp hp
      exact interior_bound hm hk (hs p hps).1 (hs p hps).2.1 _
        fun q hq => (mem_filter.mp hq).2
    · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
      exact Nat.zero_le _
  have ht:=card_le_mul_card_image_of_maps_to hmap _ hcnt
  calc
    _ ≤ 5^k*((2*5^9*K^5*g)*(2*(2*M/(g*5^k)))):=by
      exact Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ (tList_card ..)))
    _ = 4*5^9*K^5*(g*5^k*(2*M/(g*5^k))):=by ring
    _ ≤ 4*5^9*K^5*(2*M):=Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = _:=by ring
theorem off_bound {M K k:ℕ} (hm:Squarefree M) (hk:SizeBound M K) (h:Split M)
    (s:Finset (Pair M))
    (hs:∀ p∈s,Interior M (angle p)∧(5:ℤ)^k∣(M:ℤ)^2-angle p^2) :
    5^k*s.card ≤ 8*5^9*K^6*M:=by
  let f (p:Pair M):=Int.gcd M (angle p)
  have hmap:∀ p∈s,f p∈M.divisors:=fun p _ =>
    Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..),hm.ne_zero⟩
  rw [card_eq_sum_card_fiberwise hmap,mul_sum]
  calc
    _ ≤ ∑ _ ∈ M.divisors,8*5^9*K^5*M:=by
      apply sum_le_sum
      intro g _
      apply fixed_g_bound (g:=g) hm hk h
      intro p hp
      obtain ⟨hs',hg⟩:=mem_filter.mp hp
      exact ⟨(hs p hs').1,hg,(hs p hs').2⟩
    _ = M.divisors.card*(8*5^9*K^5*M):=by simp
    _ ≤ K*(8*5^9*K^5*M) :=
      Nat.mul_le_mul_right _ (hk M (Nat.le_self_pow (by decide) _))
    _ = _:=by ring
theorem zero_norm {x:Z} (h:N x=0):x=0:=by
  funext i
  have hs:=sq_coord x i
  rw [h] at hs
  exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
theorem classify {M:ℕ} (p:Pair M) :
    p.2.val=p.1.val∨p.2.val = -p.1.val∨Interior M (angle p):=by
  let x:=p.1.val
  let y:=p.2.val
  have e₁:N (y-x)=2*((M:ℤ)-angle p):=by
    have hx:N x=(M:ℤ):=p.1.property
    have hy:N y=(M:ℤ):=p.2.property
    change N (y-x)=2*((M:ℤ)-dot x y)
    simp only [N,dot,Pi.sub_apply] at *
    linear_combination hx+hy
  have e₂:N (y+x)=2*((M:ℤ)+angle p):=by
    have hx:N x=(M:ℤ):=p.1.property
    have hy:N y=(M:ℤ):=p.2.property
    change N (y+x)=2*((M:ℤ)+dot x y)
    simp only [N,dot,Pi.add_apply] at hx hy ⊢
    linear_combination hx+hy
  by_cases h₁:angle p < M
  · by_cases h₂:-(M:ℤ) < angle p
    · exact Or.inr (Or.inr ⟨h₂,h₁⟩)
    · have:=norm_nonneg (y+x)
      exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left (zero_norm (x:=y+x) (by omega))))
  · have:=norm_nonneg (y-x)
    exact Or.inl (sub_eq_zero.mp (zero_norm (x:=y-x) (by omega)))
theorem graph_bound {M:ℕ} (s:Finset (Pair M)) (f:Z → Z)
    (hf:∀ p∈s,p.2.val=f p.1.val):s.card ≤ Nat.card (Sphere M):=by
  let _:=Fintype.ofFinite (Sphere M)
  rw [Nat.card_eq_fintype_card,←card_univ]
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  intro p hp q hq h
  change p.1=q.1 at h
  exact Prod.ext h (Subtype.ext (by rw [hf p hp,hf q hq,h]))
theorem collision_bound {M K k:ℕ} (hm:Squarefree M) (hk:SizeBound M K) (h:Split M)
    (s:Finset (Pair M)) (hs:∀ p∈s,(5:ℤ)^k∣(M:ℤ)^2-angle p^2) :
    5^k*s.card ≤ 2*5^k*Nat.card (Sphere M)+8*5^9*K^6*M:=by
  classical
  let a:=s.filter fun p => p.2.val=p.1.val
  let b:=s.filter fun p => p.2.val = -p.1.val
  let c:=s.filter fun p => Interior M (angle p)
  have hsub:s ⊆ a ∪ b ∪ c:=by
    intro p hp
    simp only [a,b,c,mem_union,mem_filter,hp,true_and,or_assoc]
    exact classify p
  have ht:=(card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le a b) c.card))
  have ha:a.card ≤ Nat.card (Sphere M):=graph_bound a id (fun _ e => (mem_filter.mp e).2)
  have hb:b.card ≤ Nat.card (Sphere M):=graph_bound b (fun x => -x) (fun _ e => (mem_filter.mp e).2)
  have hc:=off_bound (k:=k) hm hk h c fun p e =>
    ⟨(mem_filter.mp e).2,hs p (mem_filter.mp e).1⟩
  calc
    _ ≤ 5^k*(Nat.card (Sphere M)+Nat.card (Sphere M)+c.card) :=
      Nat.mul_le_mul_left _ (ht.trans (by omega))
    _ = 2*5^k*Nat.card (Sphere M)+5^k*c.card:=by ring
    _ ≤ _:=Nat.add_le_add_left hc _
open Finset
theorem collision_lower {α β:Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f:α → β) :
    Fintype.card α^2 ≤ Fintype.card β *
      (univ.filter (fun p:α × α => f p.1=f p.2)).card:=by
  classical
  let s:=univ.filter (fun p:α × α => f p.1=f p.2)
  let fiber (b:β):=univ.filter (fun x:α => f x=b)
  have h₁:Fintype.card α = ∑ b,(fiber b).card :=
    card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  have h₂:s.card = ∑ b,(fiber b).card^2:=by
    rw [card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=fun p => f p.1)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun b _ => ?_
    have he:s.filter (fun p => f p.1=b)=(fiber b) ×ˢ (fiber b):=by
      ext p
      simp only [s,fiber,mem_filter,mem_univ,true_and,mem_product]
      exact ⟨fun ⟨h,h'⟩ => ⟨h',h.symm.trans h'⟩,fun ⟨h,h'⟩ => ⟨h.trans h'.symm,h⟩⟩
    rw [he,card_product,sq]
  change Fintype.card α^2 ≤ Fintype.card β*s.card
  rw [h₁,h₂,←card_univ (α:=β)]
  exact sq_sum_le_card_mul_sum_sq
theorem quadratic {d:ℕ} (hd:Allowed d) :
    ∃ L : ℕ,0 < L ∧ ∀ M K:ℕ,Squarefree M → Split M → ¬ Hit M d → SizeBound M K →
      ∀ r:ℕ,
      (5^L)^(2*r)*Nat.card (Sphere M)^2 ≤
        6*(5^L-1)^(2*r)*(2*(5^L)^(2*r)*Nat.card (Sphere M)+8*5^9*K^6*M):=by
  classical
  obtain ⟨l,hl,h⟩:=encoding hd
  refine ⟨l.length,hl,?_⟩
  intro M K hm hs hM hk r
  let _:=Fintype.ofFinite (Sphere M)
  obtain ⟨f,hf⟩:=h M hs hM r
  let S:=univ.filter (fun p:Pair M => f p.1=f p.2)
  have hu:=collision_bound (k:=2*(r*l.length)) hm hk hs S
    (fun p hp => hf _ _ (mem_filter.mp hp).2)
  have hc:Nat.card (Sphere M)^2 ≤ 6*(5^l.length-1)^(2*r)*S.card:=by
    rw [Nat.card_eq_fintype_card,←code_card]
    exact collision_lower f
  have e:5^(2*(r*l.length))=(5^l.length:ℕ)^(2*r):=by
    rw [←pow_mul];congr 1;ring
  rw [e] at hu
  exact (Nat.mul_le_mul_left ((5^l.length)^(2*r)) hc).trans
    (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hu)
open Finset
theorem divisor_bound (ε:ℝ) (hε:0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ n:ℕ,(n.divisors.card:ℝ) ≤ C*(n:ℝ)^ε:=by
  let a:ℝ:=(2:ℝ)^ε-1
  have ha:0 < a:=sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  let B:=1+a⁻¹
  have hB:1 ≤ B:=by unfold B; exact le_add_of_nonneg_right (by positivity)
  have hB':0 < B:=lt_of_lt_of_le zero_lt_one hB
  obtain ⟨T,hT⟩:=exists_nat_gt ((2:ℝ)^ε⁻¹)
  refine ⟨B^T,by positivity,?_⟩
  intro n
  by_cases h0:n=0
  · subst n; simp; positivity
  have hsmall:(∏ p∈n.primeFactors,if p < T then B else 1) ≤ B^T:=by
    rw [← Finset.prod_filter,Finset.prod_const]
    apply pow_le_pow_right₀ hB
    have hsub:n.primeFactors.filter (· < T) ⊆ Finset.range T :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have he (p:ℕ) (hp:p∈n.primeFactors) (k:ℕ) :
      ((k+1:ℕ):ℝ) ≤ (if p < T then B else 1)*((p:ℝ)^k)^ε:=by
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Nat.cast_add,Nat.cast_one,← Real.rpow_natCast_mul (by positivity),
      mul_comm (k:ℝ) ε,Real.rpow_mul_natCast (by positivity)]
    split_ifs with ht
    · have h₁:1+k*a ≤ ((p:ℝ)^ε)^k:=by
        apply le_trans (one_add_mul_sub_le_pow (by linarith [show 0 < (2:ℝ)^ε by positivity]:-(1:ℝ) ≤ (2:ℝ)^ε) k)
        exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _
      apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hB'.le)
      unfold B
      have he:a⁻¹ * ((k:ℝ)*a)=k:=by field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ha.le,inv_pos.mpr ha]
    · rw [one_mul]
      have hge:(2:ℝ)^ε⁻¹ ≤ p:=hT.le.trans (Nat.cast_le.mpr (le_of_not_gt ht))
      have hle:=Real.rpow_le_rpow (by positivity) hge hε.le
      rw [Real.rpow_inv_rpow (by norm_num) hε.ne'] at hle
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) hle k)
      have h:=one_add_mul_sub_le_pow (by norm_num:-(1:ℝ) ≤ 2) k
      linarith
  rw [Nat.card_divisors h0,Nat.cast_prod]
  calc
    _ ≤ ∏ p∈n.primeFactors,(if p < T then B else 1)*((p:ℝ)^n.factorization p)^ε :=
      prod_le_prod (fun p _ => by positivity) fun p hp => he p hp _
    _ = (∏ p∈n.primeFactors,if p < T then B else 1)*(n:ℝ)^ε:=by
      rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
      simp_rw [← Nat.cast_pow,← Nat.cast_prod,← Nat.prod_primeFactors_pow_factorization h0]
    _ ≤ _:=mul_le_mul_of_nonneg_right hsmall (by positivity)
theorem uniform_bound (ε:ℝ) (hε:0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ M:ℕ,∃ K:ℕ,SizeBound M K∧(K:ℝ) ≤ C*(M:ℝ)^ε:=by
  obtain ⟨C,hC,h⟩:=divisor_bound (ε/2) (by positivity)
  refine ⟨C,hC,fun M => ⟨⌊C*(M:ℝ)^ε⌋₊,?_,Nat.floor_le (by positivity)⟩⟩
  intro n hn
  apply Nat.le_floor
  apply le_trans (h n)
  apply mul_le_mul_of_nonneg_left _ hC.le
  have he:=Real.rpow_le_rpow (by positivity:0 ≤ (n:ℝ))
    (show (n:ℝ) ≤ (M:ℝ)^2 by exact_mod_cast hn) (by positivity:0 ≤ ε/2)
  rw [← Real.rpow_natCast_mul (by positivity)] at he
  norm_num at he
  rw [show (2:ℝ)*(ε/2)=ε by ring] at he
  exact he
theorem geometric_gap (B:ℝ) (hB:1 < B):∃ η:ℝ,0 < η∧(B-1)*(B^2)^η=B:=by
  have h₁:0 < B-1:=by linarith
  have h₂:1 < B/(B-1):=by rw [lt_div_iff₀ h₁];linarith
  have h₃:1 < B^2:=by nlinarith
  refine ⟨Real.log (B/(B-1))/Real.log (B^2),
    div_pos (Real.log_pos h₂) (Real.log_pos h₃),?_⟩
  rw [Real.rpow_def_of_pos (by linarith:0 < B^2),
    mul_div_cancel₀ _ (Real.log_pos h₃).ne',Real.exp_log (by linarith:0 < B/(B-1))]
  field_simp
theorem near_power (B M:ℕ) (hB:1 < B) (hM:0 < M) :
    ∃ r:ℕ,(B^(2*r))^2 ≤ M∧M ≤ B^4*(B^(2*r))^2:=by
  have hb:1 < B^4:=one_lt_pow₀ hB (by decide)
  let r:=Nat.log (B^4) M
  have h₁:(B^4)^r ≤ M:=Nat.pow_log_le_self _ hM.ne'
  have h₂:M ≤ (B^4)^(r+1):=(Nat.lt_pow_succ_log_self hb M).le
  have he:(B^(2*r))^2=(B^4)^r:=by rw [←pow_mul,←pow_mul];congr 1;ring
  exact ⟨r,by rwa [he],by rwa [he,← pow_succ']⟩
theorem compress (B:ℕ) (hB:1 < B) :
    ∃ η C:ℝ,0 < η∧0 < C ∧ ∀ M:ℕ,0 < M →
      ∃ r:ℕ,(B^(2*r))^2 ≤ M ∧
        ((6*(B-1)^(2*r):ℕ):ℝ)*(M:ℝ)^η ≤ C*((B^(2*r):ℕ):ℝ):=by
  have hb:(1:ℝ) < B:=by exact_mod_cast hB
  have hb':(0:ℝ) < B:=by linarith
  obtain ⟨η,hη,e⟩:=geometric_gap B hb
  refine ⟨η,6*((B:ℝ)^4)^η,hη,by positivity,?_⟩
  intro M hM
  obtain ⟨r,h₁,h₂⟩:=near_power B M hB hM
  refine ⟨r,h₁,?_⟩
  have he:(M:ℝ) ≤ (B:ℝ)^4*((B:ℝ)^2)^(2*r):=by
    rw [←pow_mul,mul_comm 2 (2*r),pow_mul]
    exact_mod_cast h₂
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hB.le,Nat.cast_one,Nat.cast_pow]
  push_cast
  calc
    _ ≤ 6*((B:ℝ)-1)^(2*r)*((B:ℝ)^4*((B:ℝ)^2)^(2*r))^η:=by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he hη.le)
      have:(0:ℝ) ≤ B-1:=by linarith
      positivity
    _ = _:=by
      have he':(((B:ℝ)^2)^(2*r))^η=(((B:ℝ)^2)^η)^(2*r):=by
        rw [← Real.rpow_natCast_mul (by positivity),mul_comm _ η,Real.rpow_mul_natCast (by positivity)]
      rw [Real.mul_rpow (by positivity) (by positivity),he']
      have hpow:=congrArg (fun z:ℝ => z^(2*r)) e
      simp only [mul_pow] at hpow
      linear_combination 6*((B:ℝ)^4)^η*hpow
theorem absorb {m q a k c s η:ℝ} (hm:0 < m) (hq:0 < q)
    (hc:0 < c) (hk:1 ≤ k) (hs:0 ≤ s)
    (hq':q^2 ≤ m) (hgap:a*m^η ≤ c*q) (hbig:2*c ≤ m^η)
    (h:q*s^2 ≤ a*(2*q*s+8*5^9*k^6*m)) :
    s^2*m^η ≤ 2*c*(1+8*5^9)*k^6*m:=by
  have hk0:0 < k:=by linarith
  have h₁:s^2*m^η ≤ c*(2*q*s+8*5^9*k^6*m):=by
    apply le_of_mul_le_mul_left _ hq
    calc
      _ = (q*s^2)*m^η:=by ring
      _ ≤ a*(2*q*s+8*5^9*k^6*m)*m^η :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = (a*m^η)*(2*q*s+8*5^9*k^6*m):=by ring
      _ ≤ c*q*(2*q*s+8*5^9*k^6*m) :=
        mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _:=by ring
  have h₂:2*q*s ≤ s^2+m:=by nlinarith [sq_nonneg (q-s)]
  have hk':1 ≤ k^6:=one_le_pow₀ hk
  have h₃:=mul_le_mul_of_nonneg_left h₂ hc.le
  have h₄:=mul_le_mul_of_nonneg_right hbig (sq_nonneg s)
  have h₅:=mul_le_mul_of_nonneg_left hk' (show 0 ≤ c*m by positivity)
  linarith
theorem final_bound {m k c b s η:ℝ} (hm:0 < m) (hc:0 < c) (_hb:0 < b)
    (hk:0 ≤ k) (hk':k ≤ b*m^(η/24))
    (hbig:2*c*(1+8*5^9)*b^6 ≤ m^(η/4))
    (h:s^2*m^η ≤ 2*c*(1+8*5^9)*k^6*m):s ≤ m^(1/2-η/4):=by
  have he:(m^(η/24))^6=m^(η/4):=by
    rw [← Real.rpow_mul_natCast hm.le]
    congr 1
    push_cast
    ring
  have h₁:s^2*m^η ≤ (m^(1/2-η/4))^2*m^η:=by
    calc
      _ ≤ 2*c*(1+8*5^9)*k^6*m:=h
      _ ≤ 2*c*(1+8*5^9)*(b*m^(η/24))^6*m:=by gcongr
      _ = 2*c*(1+8*5^9)*b^6*m^(η/4)*m:=by rw [mul_pow,he];ring
      _ ≤ m^(η/4)*m^(η/4)*m:=by gcongr
      _ = _:=by
        rw [← Real.rpow_mul_natCast hm.le,← Real.rpow_add hm,← Real.rpow_add hm,
          ← Real.rpow_add_one hm.ne']
        congr 1
        push_cast
        ring
  have h₂:s^2 ≤ (m^(1/2-η/4))^2:=le_of_mul_le_mul_right h₁ (by positivity)
  exact le_of_sq_le_sq h₂ (by positivity)
open Filter
theorem grows {α:ℝ} (h:0 < α) (c:ℝ):∀ᶠ M:ℕ in atTop,c ≤ (M:ℝ)^α:=by
  have ht:Tendsto (fun M:ℕ => (M:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop
  exact ht.eventually_ge_atTop c
theorem from_nat {M Q A K S:ℕ} {η C b:ℝ} (hM:0 < M) (hQ:0 < Q)
    (hK:1 ≤ K) (hc:0 < C) (hb:0 < b)
    (hk':(K:ℝ) ≤ b*(M:ℝ)^(η/24)) (hQ':Q^2 ≤ M)
    (hg:(A:ℝ)*(M:ℝ)^η ≤ C*(Q:ℝ))
    (hbig:2*C ≤ (M:ℝ)^η)
    (hbig':2*C*(1+8*5^9)*b^6 ≤ (M:ℝ)^(η/4))
    (h:Q*S^2 ≤ A*(2*Q*S+8*5^9*K^6*M)) :
    (S:ℝ) ≤ (M:ℝ)^(1/2-η/4):=by
  have h0:(0:ℝ) < M:=by exact_mod_cast hM
  apply final_bound h0 hc hb (Nat.cast_nonneg _) hk' hbig'
  exact absorb h0 (by exact_mod_cast hQ) hc (by exact_mod_cast hK)
    (Nat.cast_nonneg _) (by exact_mod_cast hQ') hg hbig (by exact_mod_cast h)
theorem saving (d:ℕ) (hd:Allowed d) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ M:ℕ in atTop,Squarefree M → Split M → ¬ Hit M d →
      (Nat.card (Sphere M):ℝ) ≤ (M:ℝ)^(1/2-δ):=by
  obtain ⟨L,hL,hquad⟩:=quadratic hd
  obtain ⟨η,C,hη,hC,hcomp⟩:=compress (5^L) (one_lt_pow₀ (by decide) hL.ne')
  obtain ⟨b,hb,hbound⟩:=uniform_bound (η/24) (by positivity)
  refine ⟨η/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),grows hη (2*C),
    grows (by positivity:0 < η/4) (2*C*(1+8*5^9)*b^6)] with M hM hbig hbig'
  intro hm hs hh
  obtain ⟨K,hK,hK'⟩:=hbound M
  obtain ⟨r,hr,hg⟩:=hcomp M hM
  have h1:1 ≤ K:=by
    simpa using hK 1 (one_le_pow₀ hM)
  exact from_nat hM (by positivity) h1 hC hb hK' hr hg hbig hbig' (hquad M K hm hs hh hK r)
end SphereWalk
namespace Powerful940
open Filter FiveAdicLegendre
private lemma eventually_domination
    {a b c C:ℝ} (hab:b < a) (hc:0 < c) :
    ∀ᶠ n:ℕ in atTop,C*(n:ℝ)^b < c*(n:ℝ)^a:=by
  have ht:Tendsto (fun n:ℕ => (n:ℝ)^(a-b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_gt_atTop (C/c)] with n hn ht
  have hnR:0 < (n:ℝ):=by exact_mod_cast (show 0 < n by omega)
  have hbPos:0 < (n:ℝ)^b:=Real.rpow_pos_of_pos hnR b
  rw [Real.rpow_sub hnR a b] at ht
  have hRatio:=(lt_div_iff₀ hbPos).mp ht
  calc
    C*(n:ℝ)^b=c*(C/c*(n:ℝ)^b):=by field_simp
    _ < c*(n:ℝ)^a:=mul_lt_mul_of_pos_left hRatio hc
private def Good (n:ℕ):Prop :=
  ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧n=S.sum
private lemma full_sq (u:ℕ):Nat.Full 2 (u^2):=by
  intro p hp
  obtain ⟨pp,hd,_⟩:=Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow hd) 2
private lemma pack {n u v z:ℕ} (he:n=u^2+v^2+z) (hz:Nat.Full 2 z) :
    Good n:=by
  refine ⟨{u^2,v^2,z},by simp,?_,by simp [he,add_assoc]⟩
  intro t ht
  simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact full_sq _
  · exact full_sq _
  · exact hz
private lemma ordinary {n:ℕ} (hn:Squarefree n) (h8:n % 8 ≠ 7):Good n:=by
  have hform:∀ a b:ℕ,n ≠ 4^a*(8*b+7):=by
    rintro (_ | a) b he
    · simp only [pow_zero,one_mul] at he
      omega
    · apply Nat.squarefree_iff_prime_squarefree.mp hn 2 (by decide)
      exact ⟨4^a*(8*b+7),by rw [he,pow_succ]; ring⟩
  obtain ⟨u,v,w,he⟩:=natural940 n hform
  exact pack he (full_sq w)
private lemma divide_pair {a b B k:ℕ}
    (hB:B=1∨B.Prime∧B % 4=1) (he:B*k=a^2+b^2) :
    ∃ u v:ℕ,k=u^2+v^2:=by
  rcases hB with rfl | ⟨hb,h4⟩
  · exact ⟨a,b,by simpa using he⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hp4
  obtain ⟨pp,pd,k0⟩:=Nat.mem_primeFactors.mp hp
  let:Fact p.Prime:=⟨pp⟩
  have hbp:¬ p∣B:=by
    intro h
    have eq:=(Nat.prime_dvd_prime_iff_eq pp hb).mp h
    omega
  have pm:p∈(B*k).primeFactors:=Nat.mem_primeFactors.mpr
    ⟨pp,dvd_mul_of_dvd_right pd _,mul_ne_zero hb.ne_zero k0⟩
  have ev:=Nat.eq_sq_add_sq_iff.mp ⟨a,b,he⟩ p pm hp4
  simpa [padicValNat.mul hb.ne_zero k0,padicValNat.eq_zero_of_not_dvd hbp] using ev
private lemma descend {m A B:ℕ} (hA:∃ x y:ℕ,A=x^2+y^2)
    (hB:B=1∨B.Prime∧B % 4=1) {x y z:ℤ}
    (he:x^2+y^2+z^2=((B*m:ℕ):ℤ))
    (hz:(A:ℤ)*(B:ℤ)^2∣z):Good (A*m):=by
  obtain ⟨w,rfl⟩:=hz
  have hb:0 < B:=hB.elim (by rintro rfl; decide) fun h => h.1.pos
  let t:=A^2*B^3*w.natAbs^2
  have h:B*m=x.natAbs^2+y.natAbs^2+B*t:=by
    dsimp [t]
    zify [Int.natCast_natAbs,sq_abs]
    push_cast at he
    rw [← he]
    ring
  have hle:t ≤ m:=le_of_mul_le_mul_left (by omega:B*t ≤ B*m) hb
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hle
  have hpair:B*k=x.natAbs^2+y.natAbs^2:=by
    rw [hk,mul_add] at h
    omega
  obtain ⟨u,v,huv⟩:=divide_pair hB hpair
  obtain ⟨r,s,hrs⟩:=hA
  obtain ⟨i,j,hij⟩:=Nat.sq_add_sq_mul hrs huv
  have hsum:A*m=i^2+j^2+(A*B)^3*w.natAbs^2:=by
    rw [← hij,hk]
    dsimp [t]
    ring
  apply pack hsum
  apply OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.full_mul_square
  intro p hp
  obtain ⟨pp,hd,_⟩:=Nat.mem_primeFactors.mp hp
  exact dvd_trans (pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow hd) 2)
    (pow_dvd_pow (A*B) (by decide:2 ≤ 3))
private lemma extend_sf {d m:ℕ} (hp:d.Prime) (hs:Squarefree m)
    (hn:¬ d∣m):Squarefree (d*m) :=
  Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr hn,hp.prime.squarefree,hs⟩
private lemma split_mul {d n:ℕ} (hd:d=13∨d=17)
    (h5:¬ 5∣n) (hr:¬ (n % 5=1∨n % 5=4)) :
    (d*n) % 5=1∨(d*n) % 5=4:=by
  have h:n % 5=2∨n % 5=3:=by omega
  rw [Nat.mul_mod d n 5]
  rcases hd with rfl | rfl <;> rcases h with h | h <;> rw [h] <;> decide
private lemma split_div {d m:ℕ} (hd:d=13∨d=17)
    (h5:¬ 5∣d*m) (hr:¬ ((d*m) % 5=1∨(d*m) % 5=4)) :
    (1*m) % 5=1∨(1*m) % 5=4:=by
  rw [one_mul]
  by_contra h
  exact hr (split_mul hd (fun hdv => h5 (dvd_mul_of_dvd_right hdv _)) h)
private lemma switch {n:ℕ} (hn:Squarefree n) (h8:n % 8=7) :
    ∃ A B m d:ℕ,n=A*m∧n ≤ 85*(B*m) ∧
      (∃ x y:ℕ,A=x^2+y^2)∧(B=1∨B.Prime∧B % 4=1) ∧
      (d=13∨d=17∨d=29)∧A*B^2∣5*d^2 ∧
      Squarefree (B*m)∧(B*m) % 8=3 ∧
      ((B*m) % 5=1∨(B*m) % 5=4):=by
  by_cases h5:5∣n
  · obtain ⟨h,rfl⟩:=h5
    have hs:=(Nat.squarefree_mul_iff.mp hn).2.2
    have h5':=(Nat.Prime.coprime_iff_not_dvd (by decide:Nat.Prime 5)).mp
      (Nat.squarefree_mul_iff.mp hn).1
    by_cases hres:h % 5=1∨h % 5=4
    · exact ⟨5,1,h,17,rfl,by omega,⟨1,2,rfl⟩,by decide,by decide,by decide,
        by simpa using hs,by omega,by omega⟩
    by_cases hd:17∣h
    · obtain ⟨m,rfl⟩:=hd
      exact ⟨85,1,m,17,by omega,by omega,⟨2,9,rfl⟩,by decide,by decide,by decide,
        by simpa using (Nat.squarefree_mul_iff.mp hs).2.2,by omega,split_div (by decide) h5' hres⟩
    · exact ⟨5,17,h,17,rfl,by omega,⟨1,2,rfl⟩,by decide,by decide,by decide,
        extend_sf (by decide) hs hd,by omega,split_mul (d:=17) (by decide) h5' hres⟩
  by_cases hres:n % 5=1∨n % 5=4
  · by_cases hd:29∣n
    · obtain ⟨m,rfl⟩:=hd
      exact ⟨29,1,m,29,rfl,by omega,⟨2,5,rfl⟩,by decide,by decide,by decide,
        by simpa using (Nat.squarefree_mul_iff.mp hn).2.2,by omega,by omega⟩
    · exact ⟨1,29,n,29,by simp,by omega,⟨1,0,rfl⟩,by decide,by decide,by decide,
        extend_sf (by decide) hn hd,by omega,by omega⟩
  · by_cases hd:13∣n
    · obtain ⟨m,rfl⟩:=hd
      exact ⟨13,1,m,13,rfl,by omega,⟨2,3,rfl⟩,by decide,by decide,by decide,
        by simpa using (Nat.squarefree_mul_iff.mp hn).2.2,by omega,split_div (by decide) h5 hres⟩
    · exact ⟨1,13,n,13,by simp,by omega,⟨1,0,rfl⟩,by decide,by decide,by decide,
        extend_sf (by decide) hn hd,by omega,split_mul (d:=13) (by decide) h5 hres⟩
private lemma point (d:ℕ) (hd:SphereWalk.Allowed d) :
    ∀ᶠ M:ℕ in atTop,Squarefree M → M % 8=3 → SphereWalk.Split M →
      SphereWalk.Hit M d:=by
  obtain ⟨δ,hδ,hU⟩:=SphereWalk.saving d hd
  obtain ⟨c,hc,hL⟩:=E940.Main.squarefree_lower (δ/2) (by positivity)
  have hlt:(1:ℝ)/2-δ < 1/2-δ/2:=by linarith
  filter_upwards [hU,eventually_domination (C:=1) hlt hc] with M hup hcomp
  intro hs h8 h5
  have ho:Odd M:=⟨M/2,by omega⟩
  by_contra hn
  rw [one_mul] at hcomp
  have hlow:=hL M hs ho (by omega)
  rw [← E940.Main.card_signed_triples M,← SphereWalk.r_count M] at hlow
  exact hcomp.not_ge (hlow.trans (hup hs h5 hn))
theorem close:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H1:=by
  have hp:∀ᶠ M:ℕ in atTop,Squarefree M → M % 8=3 → SphereWalk.Split M →
      ∀ d:ℕ,(d=13∨d=17∨d=29) → SphereWalk.Hit M d:=by
    filter_upwards [point 13 (Or.inl rfl),point 17 (Or.inr (Or.inl rfl)),
      point 29 (Or.inr (Or.inr rfl))] with M a b c
    intro hs h8 h5 d hd
    rcases hd with rfl | rfl | rfl
    · exact a hs h8 h5
    · exact b hs h8 h5
    · exact c hs h8 h5
  obtain ⟨N,hN⟩:=eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (85*N)] with n hn
  intro hs
  by_cases h8:n % 8=7
  · obtain ⟨A,B,m,d,he,hbound,hA,hB,hd,hdiv,hM,hM8,hM5⟩:=switch hs h8
    obtain ⟨x,y,z,hxyz,hz⟩:=hN (B*m) (by omega) hM hM8 hM5 d hd
    rw [he]
    exact descend hA hB hxyz (dvd_trans (by exact_mod_cast hdiv) hz)
  · exact ordinary hs h8
end Powerful940
theorem E940asm.h1:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H1 :=
  Powerful940.close

end
theorem E940asm.h3:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3 :=
  OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.main E940asm.h31 (OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.main E940asm.h3121 E940asm.h3122)
theorem OMA.solution:type_of% @Erdos1107.erdos_1107.variants.two:=by
  filter_upwards [OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.main E940asm.h1 E940asm.h2 E940asm.h3] with n ⟨S,h3,hf,he⟩
  exact ⟨S.toList,by simpa using h3,fun x hx=>hf x (Multiset.mem_toList.mp hx),by simp [he]⟩
