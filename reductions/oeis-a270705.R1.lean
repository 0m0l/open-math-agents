import OMAStatements.S_oeis_a270705
/-!
Z.-W. Sun, OEIS A270705. Arithmetic tests for a quartic shift,
using the principal binary quadratic forms of determinants 1,2,3.
For the mixed pair 2 pen + 3 pen we use the nonprincipal form
of determinant 6, with an index-three shortest vector test.
Both directions are proved for all 33 forms. The hypotheses only
concern n > 200000, by a common kernel bitset certificate.
The determinant-six reduction reuses our A270533 argument.
-/
namespace OMA.R_oeis_a270705_R1
open OMA.S_oeis_a270705

def H1 : Prop := ∀ a b c : ℤ, (a,b,c) ∈ triples → ∀ n : ℕ, 200000 < n →
    ∃ x : ℤ, let m := (n:ℤ) - a*x^2*pen x
    if b=2 then
      ∃ f D r s : ℤ, 0 < f ∧ 0 < D ∧ 24*m+5=f^2*D ∧ D*s=r^2+6 ∧
        (∀ t u : ℤ, D*t^2+6*r*t*u+9*s*u^2≠2)
    else
      ∃ f D r : ℤ, 0 < f ∧ 0 < D ∧
        (if c=3 then 6*m+1 else 24*m+1+c)=f^2*D ∧
        D ∣ r^2+(if c=4 then 1 else c) ∧ f%3≠0

def H2 : Prop := ∀ n : ℕ, 200000 < n →
    ∃ x f D r : ℤ, 0 < f ∧ 0 < D ∧
      8*((n:ℤ)-x^2*pen x)+2=f^2*D ∧ D ∣ r^2+1

def H3 : Prop := ∀ a c : ℤ, (a,c) ∈ pairs → ∀ n : ℕ, 200000 < n →
    ∃ x : ℤ, let m := (n:ℤ) - a*x^2*tri x
    ∃ f D r : ℤ, 0 < f ∧ 0 < D ∧ 8*m+1+c=f^2*D ∧ D ∣ r^2+(if c=4 then 1 else c)

def H4 : Prop := ∀ P ∈ polys, ∀ n : ℕ, 200000 < n →
    ∃ x f D r : ℤ, 0 < f ∧ 0 < D ∧
      24*((n:ℤ)-x^2*P x)+2=f^2*D ∧ D ∣ r^2+1 ∧ f%3≠0

lemma center (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2*(b-k*a) ∧ 2*(b-k*a) ≤ a := by
  have e := Int.emod_add_mul_ediv b a
  have h := Int.emod_nonneg b (ne_of_gt ha)
  have i := Int.emod_lt_of_pos b ha
  by_cases j : 2*(b%a) ≤ a
  · exact ⟨b/a,by constructor <;> linarith⟩
  · exact ⟨b/a+1,by constructor <;> linarith⟩


lemma reduced (a b c d : ℤ) (dp : 1 ≤ d) (du : d ≤ 3)
    (h : d=3 → a%2=1 ∨ c%2=1)
    (ha : 0 < a) (lo : -a ≤ 2*b) (hi : 2*b ≤ a) (hc : a ≤ c)
    (e : a*c-b^2=d) : a=1 ∧ b=0 ∧ c=d := by
  have t : a ≤ 2 := by
    have m := mul_nonneg (show 0≤a+2*b by omega) (show 0≤a-2*b by omega)
    nlinarith
  have l : -1 ≤ b := by omega
  have u : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

lemma gauss (d : ℤ) (dp : 1 ≤ d) (du : d ≤ 3) (N : ℕ) :
    ∀ a b c : ℤ, a.toNat=N → 0 < a → a*c-b^2=d → (d=3 → a%2=1 ∨ c%2=1) →
    ∃ p q r s : ℤ, p*s-q*r=1 ∧ a=p^2+d*q^2 ∧ b=p*r+d*q*s ∧ c=r^2+d*s^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c en ha he good
    obtain ⟨k,lo,hi⟩ := center a b ha
    let t := b-k*a
    let u := c-2*k*b+k^2*a
    have e : a*u-t^2=d := by dsimp [u,t]; linear_combination he
    have hu : 0 < u := by nlinarith only [ha,e,sq_nonneg t,dp]
    have eb : b=t+k*a := by dsimp [t]; ring
    have ec : c=u+2*k*t+k^2*a := by dsimp [t,u]; ring
    have new : d=3 → a%2=1 ∨ u%2=1 := by
      intro hd
      by_cases h : a%2=1
      · exact Or.inl h
      obtain ⟨v,hv⟩ : ∃ v, a=2*v := ⟨a/2,by omega⟩
      have uu : u=c+2*(k^2*v-k*b) := by dsimp [u];rw [hv];ring
      have := good hd
      omega
    by_cases h : a ≤ u
    · obtain ⟨ea,et,eu⟩ := reduced a t u d dp du new ha lo hi h e
      refine ⟨1,0,k,1,by ring,by simpa using ea,?_,?_⟩
      · rw [eb,et,ea];ring
      · rw [ec,et,eu,ea];ring
    obtain ⟨p,q,r,s,det,h₁,h₂,h₃⟩ :=
      ih u.toNat (by omega) u (-t) a rfl hu (by linear_combination e)
        (fun h => (new h).symm)
    refine ⟨r,s,k*r-p,k*s-q,?_,h₃,?_,?_⟩
    · linear_combination det
    · linear_combination eb + k*h₃ - h₂
    · linear_combination ec + h₁ - 2*k*h₂ + k^2*h₃

lemma root (N d : ℤ) (flag : Prop) (dp : 1 ≤ d) (du : d ≤ 3) (ho : d=3 → N%2=1) :
    (∃ p q : ℤ, 0 < N ∧ N=p^2+d*q^2 ∧ (flag → p%3≠0 ∨ q%3≠0)) ↔
    ∃ f D b : ℤ, 0 < f ∧ 0 < D ∧ N=f^2*D ∧ D ∣ b^2+d ∧ (flag → f%3≠0) := by
  constructor
  · rintro ⟨p,q,hp,e,j⟩
    have non : 0 < p.gcd q := by
      by_cases h : p=0
      · have v : q≠0 := by intro t; simp [h,t] at e;omega
        rw [Int.gcd_comm]
        exact Int.gcd_pos_of_ne_zero_left p v
      exact Int.gcd_pos_of_ne_zero_left q h
    obtain ⟨g,u,v,hg,one,ep,eq⟩ := Int.exists_gcd_one' non
    let r := -u.gcdB v
    let s := u.gcdA v
    have det : u*s-v*r=1 := by
      have t := Int.gcd_eq_gcd_ab u v
      rw [one] at t
      simpa [s,r] using t.symm
    have ht : N=(g:ℤ)^2*(u^2+d*v^2) := by rw [e,ep,eq];ring
    have pos : 0 < u^2+d*v^2 := by
      apply pos_of_mul_pos_right (ht ▸ hp) (sq_nonneg _)
    refine ⟨g,u^2+d*v^2,u*r+d*v*s,by omega,pos,ht,?_,?_⟩
    · refine ⟨r^2+d*s^2,?_⟩
      linear_combination -d*(u*s-v*r+1)*det
    intro hf bad
    have t := j hf
    rw [ep,eq,Int.mul_emod u,Int.mul_emod v,bad] at t
    simp at t
  · rintro ⟨f,D,b,hf,hD,e,⟨c,hc⟩,j⟩
    have odd : d=3 → D%2=1 ∨ c%2=1 := by
      intro t
      have u := ho t
      rw [e,Int.mul_emod] at u
      by_cases h : D%2=0
      · simp [h] at u
      omega
    obtain ⟨p,q,r,s,det,g,_⟩ := gauss d dp du D.toNat D b c rfl hD (by linarith) odd
    refine ⟨f*p,f*q,by rw [e];positivity,by rw [e,g];ring,?_⟩
    intro ht
    by_contra bad
    push Not at bad
    have w : f = (f*p)*s - (f*q)*r := by linear_combination -f*det
    have s₁ : ((f*p)*s)%3=0 := by rw [Int.mul_emod,bad.1];simp
    have s₂ : ((f*q)*r)%3=0 := by rw [Int.mul_emod,bad.2];simp
    have := j ht
    omega

lemma mod8 (p : ℤ) :
    (p%2=1 ∧ p^2%8=1) ∨ (p%4=0 ∧ p^2%8=0) ∨ (p%4=2 ∧ p^2%8=4) := by
  rw [pow_two,Int.mul_emod]
  have l : 0 ≤ p%8 := by omega
  have u : p%8 < 8 := by omega
  interval_cases h : p%8 <;> norm_num <;> omega

lemma mod3 (p : ℤ) :
    (p%3≠0 ∧ p^2%3=1) ∨ (p%3=0 ∧ p^2%3=0) := by
  rw [pow_two,Int.mul_emod]
  have l : 0 ≤ p%3 := by omega
  have u : p%3 < 3 := by omega
  interval_cases p%3 <;> norm_num

lemma odd12 (N c : ℤ) (flag : Prop) (hc : c=1 ∨ c=2)
    (h8 : N%8=(1+c)%8) (h3 : flag → N%3=(1+c)%3) :
    (∃ p q : ℤ, N=p^2+c*q^2 ∧ p%2=1 ∧ q%2=1 ∧ (flag → p%3≠0 ∧ q%3≠0)) ↔
    ∃ f D b : ℤ, 0 < f ∧ 0 < D ∧ N=f^2*D ∧ D ∣ b^2+c ∧ (flag → f%3≠0) := by
  rw [← root N c flag (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨p,q,e,h,_,j⟩
    have : p≠0 := by omega
    have : 0<c := by omega
    exact ⟨p,q,by rw [e]; positivity,e,fun l => Or.inl (j l).1⟩
  · rintro ⟨p,q,_,e,j⟩
    have odd : p%2=1 ∧ q%2=1 := by
      have := mod8 p
      have := mod8 q
      rcases hc with rfl|rfl <;> omega
    refine ⟨p,q,e,odd.1,odd.2,?_⟩
    intro l
    have := mod3 p
    have := mod3 q
    have := j l
    have := h3 l
    rcases hc with rfl|rfl <;> omega

lemma odd4 (N : ℤ) (flag : Prop) (h8 : N%8=5) (h3 : flag → N%3=2) :
    (∃ p q : ℤ, N=p^2+4*q^2 ∧ p%2=1 ∧ q%2=1 ∧ (flag → p%3≠0 ∧ q%3≠0)) ↔
    ∃ f D b : ℤ, 0 < f ∧ 0 < D ∧ N=f^2*D ∧ D ∣ b^2+1 ∧ (flag → f%3≠0) := by
  rw [← root N 1 flag (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨p,q,e,h,_,j⟩
    have : p≠0 := by omega
    exact ⟨p,2*q,by rw [e];positivity,by rw [e];ring,fun k => Or.inl (j k).1⟩
  · rintro ⟨p,q,_,e,_⟩
    have odd : (p%2=1 ∧ q%4=2) ∨ (q%2=1 ∧ p%4=2) := by
      have := mod8 p
      have := mod8 q
      omega
    obtain ⟨u,v,hu,hv,eq⟩ : ∃ u v : ℤ, u%2=1 ∧ v%4=2 ∧ N=u^2+v^2 := by
      rcases odd with o|o
      · exact ⟨p,q,o.1,o.2,by linarith⟩
      · exact ⟨q,p,o.1,o.2,by linarith⟩
    obtain ⟨t,rfl⟩ : ∃ t, v=2*t := ⟨v/2,by omega⟩
    have g : N=u^2+4*t^2 := by nlinarith only [eq]
    refine ⟨u,t,g,hu,by omega,fun hf => ?_⟩
    have := h3 hf
    have := mod3 u
    have := mod3 t
    omega

lemma odd3 (N : ℤ) (h2 : N%2=1) (h3 : N%3=1) :
    (∃ p q : ℤ, 4*N=p^2+3*q^2 ∧ p%2=1 ∧ q%2=1 ∧ p%3≠0 ∧ q%3≠0) ↔
    ∃ f D b : ℤ, 0 < f ∧ 0 < D ∧ N=f^2*D ∧ D ∣ b^2+3 ∧ f%3≠0 := by
  have t := root N 3 True (by omega) (by omega) (by omega)
  simp only [true_implies] at t
  rw [← t]
  constructor
  · rintro ⟨p,q,e,hp,hq,_,_⟩
    obtain ⟨j,hj,eq⟩ : ∃ j : ℤ, (p-j)%4=0 ∧ j^2=q^2 := by
      by_cases h : (p-q)%4=0
      · exact ⟨q,h,rfl⟩
      · exact ⟨-q,by omega,by ring⟩
    obtain ⟨v,hv⟩ : ∃ v, p=j+4*v := ⟨(p-j)/4,by omega⟩
    rw [←eq,hv] at e
    have g : N=(j+v)^2+3*v^2 := by nlinarith only [e]
    have := mod3 (j+v)
    have pos : 0 < N := by have : 0 ≤ N := by rw [g];positivity
                           omega
    exact ⟨j+v,v,pos,g,Or.inl (by omega)⟩
  · rintro ⟨p,q,_,e,_⟩
    have h : p%3≠0 := by have := mod3 p;omega
    have o : (p+q)%2=1 := by have := mod8 p;have := mod8 q;omega
    by_cases hq : (p-q)%3=0
    · exact ⟨p-3*q,p+q,by rw [e];ring,by omega,o,by omega,by omega⟩
    · exact ⟨p+3*q,p-q,by rw [e];ring,by omega,by omega,by omega,hq⟩

lemma shapes (z : ℤ) :
    24*pen z+1=(6*z+1)^2 ∧ 8*tri z+1=(2*z+1)^2 := by
  have ev (k : ℤ) (h : k%2=1) : z*(k*z+1)%2=0 := by
    rw [Int.mul_emod,Int.add_emod,Int.mul_emod k z,h]
    have t : z%2=0 ∨ z%2=1 := by omega
    rcases t with t|t <;> rw [t] <;> decide
  have s := ev 3 (by decide)
  have t := ev 1 (by decide)
  simp only [one_mul] at t
  have a : 2*pen z=z*(3*z+1) := by unfold pen;omega
  have b : 2*tri z=z*(z+1) := by unfold tri;omega
  exact ⟨by linear_combination 12*a,by linear_combination 4*b⟩

lemma pentSq (p : ℤ) (h : p%2=1) (t : p%3≠0) : ∃ z, 24*pen z+1=p^2 := by
  have u : p%6=1 ∨ p%6=5 := by omega
  rcases u with u|u
  · exact ⟨(p-1)/6,by rw [(shapes _).1,show 6*((p-1)/6)+1=p by omega]⟩
  · exact ⟨(-p-1)/6,by rw [(shapes _).1,show 6*((-p-1)/6)+1= -p by omega,neg_sq]⟩

lemma pentPair (m b c : ℤ) :
    (∃ y z, m=b*pen y+c*pen z) ↔
      ∃ p q : ℤ, 24*m+b+c=b*p^2+c*q^2 ∧ p%2=1 ∧ q%2=1 ∧ p%3≠0 ∧ q%3≠0 := by
  constructor
  · rintro ⟨y,z,rfl⟩
    refine ⟨6*y+1,6*z+1,?_,by omega,by omega,by omega,by omega⟩
    rw [←(shapes y).1,←(shapes z).1];ring
  · rintro ⟨p,q,e,h,k,t,u⟩
    obtain ⟨y,a⟩ := pentSq p h t
    obtain ⟨z,d⟩ := pentSq q k u
    rw [←a,←d] at e
    exact ⟨y,z,by nlinarith only [e]⟩

lemma triPair (m c : ℤ) :
    (∃ y z, m=c*tri y+tri z) ↔
      ∃ p q : ℤ, 8*m+1+c=p^2+c*q^2 ∧ p%2=1 ∧ q%2=1 := by
  constructor
  · rintro ⟨y,z,rfl⟩
    refine ⟨2*z+1,2*y+1,?_,by omega,by omega⟩
    rw [←(shapes y).2,←(shapes z).2];ring
  · rintro ⟨p,q,e,h,k⟩
    obtain ⟨z,rfl⟩ : ∃ z, p=2*z+1 := ⟨p/2,by omega⟩
    obtain ⟨y,rfl⟩ : ∃ y, q=2*y+1 := ⟨q/2,by omega⟩
    rw [←(shapes y).2,←(shapes z).2] at e
    exact ⟨y,z,by nlinarith only [e]⟩
lemma reducedSix (a b c : ℤ) (ha : 0<a) (hb : -a ≤ 2*b) (hb' : 2*b ≤ a)
    (hc : a ≤ c) (e : a*c-b^2=6) : b=0 ∧ (a=1 ∧ c=6 ∨ a=2 ∧ c=3) := by
  have z : a ≤ 2 := by
    have m := mul_nonneg (show 0≤a+2*b by omega) (show 0≤a-2*b by omega)
    nlinarith
  have l : -1 ≤ b := by omega
  have u : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

lemma gaussSix (N : ℕ) : ∀ a b c : ℤ, a.toNat=N → 0<a → a*c-b^2=6 →
    ∃ A B p q r s : ℤ, (A=1 ∧ B=6 ∨ A=2 ∧ B=3) ∧
      p*s-q*r=1 ∧ a=A*p^2+B*q^2 ∧ b=A*p*r+B*q*s ∧ c=A*r^2+B*s^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c en ha he
    obtain ⟨k,lo,hi⟩ := center a b ha
    let t := b-k*a
    let u := c-2*k*b+k^2*a
    have e : a*u-t^2=6 := by dsimp [u,t]; linear_combination he
    have hu : 0 < u := by nlinarith only [ha,e,sq_nonneg t]
    have eb : b=t+k*a := by dsimp [t]; ring
    have ec : c=u+2*k*t+k^2*a := by dsimp [t,u]; ring
    by_cases h : a ≤ u
    · obtain ⟨z,ab⟩ := reducedSix a t u ha lo hi h e
      refine ⟨a,u,1,0,k,1,ab,by ring,by ring,?_,?_⟩
      · rw [eb,z]; ring
      · rw [ec,z]; ring
    obtain ⟨A,B,p,q,r,s,ab,d,h₁,h₂,h₃⟩ :=
      ih u.toNat (by omega) u (-t) a rfl hu (by linear_combination e)
    refine ⟨A,B,r,s,k*r-p,k*s-q,ab,?_,h₃,?_,?_⟩
    · linear_combination d
    · linear_combination eb + k*h₃ - h₂
    · linear_combination ec + h₁ - 2*k*h₂ + k^2*h₃


-- The unique shortest vector up to sign must miss the index-three sublattice.
lemma probe (p q r s : ℤ) (det : p*s-q*r=1) :
    q%3≠0 ↔ ∀ t u : ℤ, (2*p^2+3*q^2)*t^2 + 6*(2*p*r+3*q*s)*t*u +
      9*(2*r^2+3*s^2)*u^2 ≠ 2 := by
  have form (t u : ℤ) : (2*p^2+3*q^2)*t^2 + 6*(2*p*r+3*q*s)*t*u +
      9*(2*r^2+3*s^2)*u^2 = 2*(p*t+3*r*u)^2 + 3*(q*t+3*s*u)^2 := by ring
  constructor
  · intro ne t u e
    rw [form] at e
    let x := p*t+3*r*u
    let y := q*t+3*s*u
    change 2*x^2+3*y^2=2 at e
    have iy : y=0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with l | l <;> nlinarith only [e,l,sq_nonneg x]
    have ix : x=1 ∨ x= -1 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [iy] at e
      linarith
    have v : p*y-q*x=3*u := by dsimp [x,y]; linear_combination 3*u*det
    rw [iy] at v
    rcases ix with h|h <;> rw [h] at v <;> omega
  · intro h bad
    obtain ⟨v,hv⟩ : ∃ v, q=3*v := ⟨q/3,by omega⟩
    apply h s (-v)
    rw [form,show p*s+3*r*(-v)=1 by rw [hv] at det;linear_combination det,
      show q*s+3*s*(-v)=0 by rw [hv];ring]
    norm_num

lemma mixed (m : ℤ) :
    (∃ y z, m=2*pen y+3*pen z) ↔
    ∃ f D b c : ℤ, 0 < f ∧ 0 < D ∧ 24*m+5=f^2*D ∧ D*c=b^2+6 ∧
      (∀ t u : ℤ, D*t^2+6*b*t*u+9*c*u^2≠2) := by
  rw [pentPair]
  constructor
  · rintro ⟨p,q,e,hp,_,_,hq⟩
    obtain ⟨g,u,v,hg,h,ep,eq⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left q (by omega : p≠0))
    let r := -u.gcdB v
    let s := u.gcdA v
    have det : u*s-v*r=1 := by
      have t := Int.gcd_eq_gcd_ab u v
      rw [h] at t
      simpa [s,r] using t.symm
    have vm : v%3≠0 := by intro bad;rw [eq,Int.mul_emod,bad] at hq;simp at hq
    have : v≠0 := by omega
    refine ⟨g,2*u^2+3*v^2,2*u*r+3*v*s,2*r^2+3*s^2,by omega,by positivity,?_,?_,
      (probe _ _ _ _ det).mp vm⟩
    · rw [ep,eq] at e
      linear_combination e
    · linear_combination 6*(u*s-v*r+1)*det
  · rintro ⟨f,D,b,c,_,hD,he,hc,norm⟩
    obtain ⟨A,B,p,q,r,s,h,det,e,l,u⟩ :=
      gaussSix D.toNat D b c rfl hD (by linarith only [hc])
    have form : 24*m+5=A*(f*p)^2+B*(f*q)^2 := by rw [he,e];ring
    have mp := mod3 (f*p)
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · omega
    have gp : (f*p)%3≠0 := by omega
    have vm : q%3≠0 := by
      apply (probe _ _ _ _ det).mpr
      rw [←e,←l,←u]
      exact norm
    have fm : f%3≠0 := by intro bad; rw [Int.mul_emod,bad] at gp; simp at gp
    have qm : (f*q)%3≠0 := by
      rw [Int.mul_emod]
      have a : f%3=1 ∨ f%3=2 := by omega
      have b : q%3=1 ∨ q%3=2 := by omega
      rcases a with h|h <;> rcases b with j|j <;> rw [h,j] <;> decide
    have o := mod8 (f*p)
    have t := mod8 (f*q)
    exact ⟨f*p,f*q,by omega,by omega,by omega,gp,qm⟩

lemma pentRoot (m c : ℤ) (hc : c=1 ∨ c=2 ∨ c=3 ∨ c=4) :
    (∃ y z, m=pen y+c*pen z) ↔
    ∃ f D r : ℤ, 0 < f ∧ 0 < D ∧
        (if c=3 then 6*m+1 else 24*m+1+c)=f^2*D ∧
        D ∣ r^2+(if c=4 then 1 else c) ∧ f%3≠0 := by
  have h := pentPair m 1 c
  simp only [one_mul] at h
  rw [h]
  rcases hc with rfl|rfl|rfl|rfl
  · simpa using odd12 (24*m+1+1) 1 True (by omega) (by omega) (by omega)
  · simpa using odd12 (24*m+1+2) 2 True (by omega) (by omega) (by omega)
  · rw [show 24*m+1+3=4*(6*m+1) by ring]
    simpa using odd3 (6*m+1) (by omega) (by omega)
  · simpa using odd4 (24*m+1+4) True (by omega) (by omega)

lemma triRoot (m c : ℤ) (hc : c=1 ∨ c=2 ∨ c=4) :
    (∃ y z, m=c*tri y+tri z) ↔
    ∃ f D r : ℤ, 0 < f ∧ 0 < D ∧ 8*m+1+c=f^2*D ∧ D ∣ r^2+(if c=4 then 1 else c) := by
  rw [triPair]
  rcases hc with rfl|rfl|rfl
  · simpa using odd12 (8*m+1+1) 1 False (by omega) (by omega) False.elim
  · simpa using odd12 (8*m+1+2) 2 False (by omega) (by omega) False.elim
  · simpa using odd4 (8*m+1+4) False (by omega) False.elim

lemma tripleRoot (m : ℤ) (a b c : ℤ) (h : (a,b,c) ∈ triples) :
    (∃ y z, m=b*pen y+c*pen z) ↔
    if b=2 then
      ∃ f D r s : ℤ, 0 < f ∧ 0 < D ∧ 24*m+5=f^2*D ∧ D*s=r^2+6 ∧
        (∀ t u : ℤ, D*t^2+6*r*t*u+9*s*u^2≠2)
    else
      ∃ f D r : ℤ, 0 < f ∧ 0 < D ∧
        (if c=3 then 6*m+1 else 24*m+1+c)=f^2*D ∧
        D ∣ r^2+(if c=4 then 1 else c) ∧ f%3≠0 := by
  have forms : b=2 ∧ c=3 ∨ b=1 ∧ (c=1 ∨ c=2 ∨ c=3 ∨ c=4) := by
    simp only [triples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    omega
  rcases forms with ⟨rfl,rfl⟩|⟨rfl,g⟩
  · simpa using mixed m
  · simpa using pentRoot m c g

lemma pairsC (a b : ℤ) (h : (a,b) ∈ pairs) : b=1 ∨ b=2 ∨ b=4 := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma masks :
    let I := (List.range 635).map (fun (j : ℕ) => (j:ℤ)) ++
      (List.range 635).map (fun (j : ℕ) => -(j:ℤ))
    let J := (List.range 28).map (fun (j : ℕ) => (j:ℤ)) ++
      (List.range 28).map (fun (j : ℕ) => -(j:ℤ))
    let sh := fun (L : List ℤ) (f : ℤ → ℤ) (v : ℕ) =>
      L.foldr (fun j r => if 0 ≤ f j ∧ f j ≤ 200000 then r ||| (v <<< (f j).toNat) else r) 0
    let hit := fun (f g h : ℤ → ℤ) =>
      sh J f (sh I g (sh I h 1)) % 2^200001 = 2^200001-1
    (∀ t ∈ triples, hit (fun x => t.1*x^2*pen x) (fun y => t.2.1*pen y) (fun z => t.2.2*pen z)) ∧
    hit (fun x => x^2*pen x) tri tri ∧
    (∀ q ∈ pairs, hit (fun x => q.1*x^2*tri x) (fun y => q.2*tri y) tri) ∧
    (∀ P ∈ polys, hit (fun x => x^2*P x) pen pen) := by
  decide +kernel

lemma getbit (b n m : ℕ) (h : n < m) (e : b % 2^m = 2^m-1) : b.testBit n := by
  have t := congrArg (fun k : ℕ => k.testBit n) e
  simpa [Nat.testBit_mod_two_pow,h] using t


lemma read (L : List ℤ) (f : ℤ → ℤ) (v n : ℕ)
    (h : (L.foldr (fun j r => if 0 ≤ f j ∧ f j ≤ 200000 then
      r ||| (v <<< (f j).toNat) else r) 0).testBit n) :
    ∃ (i : ℤ) (j : ℕ), v.testBit j ∧ (n:ℤ)=f i+j := by
  induction L with
  | nil => simp at h
  | cons i L ih =>
    rw [List.foldr_cons] at h
    by_cases k : 0 ≤ f i ∧ f i ≤ 200000
    · rw [if_pos k,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨i,n-(f i).toNat,h.2,by omega⟩
    rw [if_neg k] at h
    exact ih h

lemma decode (I J : List ℤ) (f g h : ℤ → ℤ) (n : ℕ) (hn : n ≤ 200000) :
    let sh := fun (L : List ℤ) (f : ℤ → ℤ) (v : ℕ) =>
      L.foldr (fun j r => if 0 ≤ f j ∧ f j ≤ 200000 then r ||| (v <<< (f j).toNat) else r) 0
    sh J f (sh I g (sh I h 1)) % 2^200001 = 2^200001-1 →
    ∃ x y z, (n:ℤ)=f x+g y+h z := by
  intro sh e
  have q := getbit _ n _ (by omega) e
  obtain ⟨x,i,a,b⟩ := read J f _ n q
  obtain ⟨y,j,c,d⟩ := read I g _ i a
  obtain ⟨z,k,t,u⟩ := read I h 1 j c
  rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at t
  exact ⟨x,y,z,by omega⟩

set_option maxRecDepth 5000 in
theorem finite_range (n : ℕ) (hn : n ≤ 200000) :
    (∀ t ∈ triples, ∃ x y z, (n:ℤ)=t.1*x^2*pen x+t.2.1*pen y+t.2.2*pen z) ∧
    (∃ x y z, (n:ℤ)=x^2*pen x+tri y+tri z) ∧
    (∀ q ∈ pairs, ∃ x y z, (n:ℤ)=q.1*x^2*tri x+q.2*tri y+tri z) ∧
    (∀ P ∈ polys, ∃ x y z, (n:ℤ)=x^2*P x+pen y+pen z) := by
  let I := (List.range 635).map (fun (j : ℕ) => (j:ℤ)) ++
    (List.range 635).map (fun (j : ℕ) => -(j:ℤ))
  let J := (List.range 28).map (fun (j : ℕ) => (j:ℤ)) ++
    (List.range 28).map (fun (j : ℕ) => -(j:ℤ))
  let sh := fun (L : List ℤ) (f : ℤ → ℤ) (v : ℕ) =>
    L.foldr (fun j r => if 0 ≤ f j ∧ f j ≤ 200000 then r ||| (v <<< (f j).toNat) else r) 0
  let hit := fun (f g h : ℤ → ℤ) =>
    sh J f (sh I g (sh I h 1)) % 2^200001 = 2^200001-1
  have all : (∀ t ∈ triples, hit (fun x => t.1*x^2*pen x) (fun y => t.2.1*pen y) (fun z => t.2.2*pen z)) ∧
    hit (fun x => x^2*pen x) tri tri ∧
    (∀ q ∈ pairs, hit (fun x => q.1*x^2*tri x) (fun y => q.2*tri y) tri) ∧
    (∀ P ∈ polys, hit (fun x => x^2*P x) pen pen) := masks
  have cover (f g h : ℤ → ℤ) (hf : hit f g h) : ∃ x y z, (n:ℤ)=f x+g y+h z :=
    decode I J f g h n hn hf
  exact ⟨fun t ht => cover _ _ _ (all.1 t ht),cover _ _ _ all.2.1,
    fun q hq => cover _ _ _ (all.2.2.1 q hq),fun P hp => cover _ _ _ (all.2.2.2 P hp)⟩

lemma triOne (m : ℤ) :
    (∃ y z, m=tri y+tri z) ↔ ∃ f D r : ℤ, 0<f ∧ 0<D ∧ 8*m+2=f^2*D ∧ D ∣ r^2+1 := by
  have h := triRoot m 1 (Or.inl rfl)
  rw [show 8*m+1+1=8*m+2 by ring] at h
  simpa using h

lemma penOne (m : ℤ) :
    (∃ y z, m=pen y+pen z) ↔
    ∃ f D r : ℤ, 0<f ∧ 0<D ∧ 24*m+2=f^2*D ∧ D ∣ r^2+1 ∧ f%3≠0 := by
  have h := pentRoot m 1 (Or.inl rfl)
  rw [show 24*m+1+1=24*m+2 by ring] at h
  simpa using h

theorem necessary (sol : type_of% @OMA.S_oeis_a270705.main) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b c h n _
    obtain ⟨x,y,z,e⟩ := sol.1 (a,b,c) h n
    change (n:ℤ)=a*x^2*pen x+b*pen y+c*pen z at e
    exact ⟨x,(tripleRoot _ _ _ _ h).mp ⟨y,z,by omega⟩⟩
  · intro n _
    obtain ⟨x,y,z,e⟩ := sol.2.1 n
    exact ⟨x,(triOne _).mp ⟨y,z,by omega⟩⟩
  · intro a c h n _
    obtain ⟨x,y,z,e⟩ := sol.2.2.1 (a,c) h n
    change (n:ℤ)=a*x^2*tri x+c*tri y+tri z at e
    exact ⟨x,(triRoot _ _ (pairsC a c h)).mp ⟨y,z,by omega⟩⟩
  · intro P h n _
    obtain ⟨x,y,z,e⟩ := sol.2.2.2 P h n
    exact ⟨x,(penOne _).mp ⟨y,z,by omega⟩⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a270705.main := by
  intro u v w t
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨a,b,c⟩ h n
    by_cases sm : n ≤ 200000
    · exact (finite_range n sm).1 _ h
    obtain ⟨x,g⟩ := u a b c h n (by omega)
    obtain ⟨y,z,e⟩ := (tripleRoot ((n:ℤ)-a*x^2*pen x) _ _ _ h).mpr g
    exact ⟨x,y,z,by change (n:ℤ)=a*x^2*pen x+b*pen y+c*pen z;omega⟩
  · intro n
    by_cases sm : n ≤ 200000
    · exact (finite_range n sm).2.1
    obtain ⟨x,g⟩ := v n (by omega)
    obtain ⟨y,z,e⟩ := (triOne ((n:ℤ)-x^2*pen x)).mpr g
    exact ⟨x,y,z,by omega⟩
  · rintro ⟨a,c⟩ h n
    by_cases sm : n ≤ 200000
    · exact (finite_range n sm).2.2.1 _ h
    obtain ⟨x,g⟩ := w a c h n (by omega)
    obtain ⟨y,z,e⟩ := (triRoot ((n:ℤ)-a*x^2*tri x) c (pairsC a c h)).mpr g
    exact ⟨x,y,z,by change (n:ℤ)=a*x^2*tri x+c*tri y+tri z;omega⟩
  · intro P h n
    by_cases sm : n ≤ 200000
    · exact (finite_range n sm).2.2.2 _ h
    obtain ⟨x,g⟩ := t P h n (by omega)
    obtain ⟨y,z,e⟩ := (penOne ((n:ℤ)-x^2*P x)).mpr g
    exact ⟨x,y,z,by omega⟩

end OMA.R_oeis_a270705_R1
