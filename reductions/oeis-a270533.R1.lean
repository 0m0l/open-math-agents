import OMAStatements.S_oeis_a270533

/-!
Z.-W. Sun, OEIS A270533. Binary quadratic forms of determinant six.

For each quartic shift factor 24(n-x⁴-x³)+1 as f²D. Primitive
representations correspond to square roots of -6 modulo D up to
sign. We prove the existence and multiplicity criteria directly
by reducing unimodular bases. Composite residuals already give
a second representation. The only remaining multiplicity test
is a change of shift or scale for prime or unit residuals.
A kernel bitset certificate checks both assertions through 10^6.
All listed exceptions are actual singletons.
-/
namespace OMA.R_oeis_a270533_R1
open OMA.S_oeis_a270533

def H1 : Prop := ∀ n : ℕ, 1000000 < n →
    ∃ (x : ℕ) (f D b : ℤ), 0 < f ∧ 0 < D ∧ 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D ∧ D ∣ b^2+6

def H2 : Prop := ∀ (n x : ℕ) (f D b : ℤ), 1000000 < n →
    0 < f → 0 < D → 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D → D ∣ b^2+6 → (D=1 ∨ Prime D) →
    ∃ (X : ℕ) (F G B : ℤ), 0 < F ∧ 0 < G ∧ 24*((n:ℤ)-(X:ℤ)^4-(X:ℤ)^3)+1=F^2*G ∧
      G ∣ B^2+6 ∧ (x ≠ X ∨ f ≠ F)

lemma center (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2*(b-k*a) ∧ 2*(b-k*a) ≤ a := by
  have e := Int.emod_add_mul_ediv b a
  have h := Int.emod_nonneg b (ne_of_gt ha)
  have i := Int.emod_lt_of_pos b ha
  by_cases j : 2*(b%a) ≤ a
  · exact ⟨b/a,by constructor <;> linarith⟩
  · exact ⟨b/a+1,by constructor <;> linarith⟩

lemma reduced (a b c : ℤ) (ha : 0<a) (hb : -a ≤ 2*b) (hb' : 2*b ≤ a)
    (hc : a ≤ c) (e : a*c-b^2=6) : b=0 ∧ (a=1 ∧ c=6 ∨ a=2 ∧ c=3) := by
  have z : a ≤ 2 := by
    have m := mul_nonneg (show 0≤a+2*b by omega) (show 0≤a-2*b by omega)
    nlinarith
  have l : -1 ≤ b := by omega
  have u : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

lemma gauss (N : ℕ) : ∀ a b c : ℤ, a.toNat=N → 0<a → a*c-b^2=6 →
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
    · obtain ⟨z,ab⟩ := reduced a t u ha lo hi h e
      refine ⟨a,u,1,0,k,1,ab,by ring,by ring,?_,?_⟩
      · rw [eb,z]; ring
      · rw [ec,z]; ring
    obtain ⟨A,B,p,q,r,s,ab,d,h₁,h₂,h₃⟩ :=
      ih u.toNat (by omega) u (-t) a rfl hu (by linear_combination e)
    refine ⟨A,B,r,s,k*r-p,k*s-q,ab,?_,h₃,?_,?_⟩
    · linear_combination d
    · linear_combination eb + k*h₃ - h₂
    · linear_combination ec + h₁ - 2*k*h₂ + k^2*h₃

-- Only the principal class represents 1 modulo 3.
lemma principal (D b : ℤ) (hD : 0 < D) (hm : D%3=1) (hd : D ∣ b^2+6) :
    ∃ p q r s : ℤ, p*s-q*r=1 ∧ D=p^2+6*q^2 ∧ b=p*r+6*q*s := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨A,B,p,q,r,s,h,det,e,f,_⟩ :=
    gauss D.toNat D b c rfl hD (by linarith)
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨p,q,r,s,det,by simpa using e,by simpa using f⟩
  · have : p^2%3=0 ∨ p^2%3=1 := by
      rw [pow_two,Int.mul_emod]
      have l : 0 ≤ p%3 := by omega
      have u : p%3 < 3 := by omega
      interval_cases p%3 <;> decide
    omega

lemma root_eq (D b p q r s : ℤ) (det : p*s-q*r=1)
    (e : D=p^2+6*q^2) (f : b=p*r+6*q*s) : b*q+p=D*s := by
  rw [e,f]
  linear_combination -p*det

lemma cross (D b B p q P Q s S : ℤ) (hD : 0 < D)
    (e : D=p^2+6*q^2) (E : D=P^2+6*Q^2)
    (f : b*q+p=D*s) (F : B*Q+P=D*S)
    (h : D ∣ b-B) : q^2 = Q^2 := by
  obtain ⟨t,ht⟩ := h
  let u := s*Q-S*q-t*q*Q
  have g : p*Q-q*P=D*u := by
    dsimp [u]
    linear_combination Q*f-q*F-q*Q*ht
  have norm : (p*P+6*q*Q)^2 + 6*(D*u)^2 = D^2 := by
    rw [← g]
    linear_combination -(P^2+6*Q^2)*e - D*E
  have z : u=0 := by
    by_contra ne
    have o : 1 ≤ u^2 := by
      rcases lt_or_gt_of_ne ne with h|h <;> nlinarith only [h]
    have le := mul_le_mul_of_nonneg_left o (sq_nonneg D)
    nlinarith only [norm,le,hD,sq_nonneg (p*P+6*q*Q)]
  rw [z,mul_zero] at g
  have eq : D*(Q^2-q^2)=0 := by
    linear_combination Q^2*e-q^2*E+(p*Q+q*P)*g
  exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (ne_of_gt hD))).symm

lemma multiple (p q r s R S : ℤ)
    (h : p*s-q*r=1) (j : p*S-q*R=1) :
    p^2+6*q^2 ∣ p*r+6*q*s-(p*R+6*q*S) := by
  refine ⟨r*S-s*R,?_⟩
  linear_combination (p*R+6*q*S)*h-(p*r+6*q*s)*j

lemma congruent (p q r s P Q R S : ℤ)
    (h : p*s-q*r=1) (j : P*S-Q*R=1)
    (hp : p^2=P^2) (hq : q^2=Q^2) :
    p^2+6*q^2 ∣ p*r+6*q*s-(P*R+6*Q*S) ∨
    p^2+6*q^2 ∣ p*r+6*q*s+(P*R+6*Q*S) := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hp.symm with rfl | ep <;>
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hq.symm with rfl | eq
  · exact Or.inl (multiple _ _ _ _ _ _ h j)
  · subst Q
    right
    convert multiple _ _ _ _ (-R) S h (by linarith only [j]) using 1
    ring
  · subst P
    right
    convert multiple _ _ _ _ R (-S) h (by linarith only [j]) using 1
    ring
  · subst P
    subst Q
    left
    convert multiple _ _ _ _ (-R) (-S) h (by linarith only [j]) using 1
    ring

lemma complete (n x y : ℕ) (z : ℤ) :
    (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=(n:ℤ) ↔
    24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=(6*z-1)^2+6*(2*(y:ℤ))^2 := by
  have ev : z*(3*z-1)%2 = 0 := by
    rw [Int.mul_emod]
    by_cases h : z%2=0
    · rw [h]; norm_num
    · have : (3*z-1)%2=0 := by omega
      rw [this]; norm_num
  have h : z*(3*z-1)=2*(z*(3*z-1)/2) := by omega
  constructor <;> intro e <;> nlinarith only [h,e]

lemma bounds (n : ℕ) : {t : ℕ × ℕ × ℤ | (t.1:ℤ)^4+(t.1:ℤ)^3+(t.2.1:ℤ)^2+t.2.2*(3*t.2.2-1)/2=(n:ℤ)}.Finite := by
  let N := (n:ℤ)+1
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Icc (-N) N))).subset ?_
  rintro ⟨x,y,z⟩ p
  change (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=(n:ℤ) at p
  change x ≤ n ∧ y ≤ n ∧ -N ≤ z ∧ z ≤ N
  have a := Nat.le_self_pow (by decide : 4 ≠ 0) x
  have b := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have a' : (x:ℤ) ≤ (x:ℤ)^4 := by exact_mod_cast a
  have b' : (y:ℤ) ≤ (y:ℤ)^2 := by exact_mod_cast b
  have c : 0 ≤ (x:ℤ)^3 := by positivity
  have l : 2*z ≤ z*(3*z-1) ∧ -2*z ≤ z*(3*z-1) := by
    rcases lt_trichotomy z 0 with h|h|h <;> constructor <;> nlinarith only [h]
  dsimp [N]
  omega

lemma undo (n x : ℕ) (P Q : ℤ) (h : 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=P^2+6*Q^2) :
    ∃ (y : ℕ) (z : ℤ), (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=(n:ℤ) ∧
      (6*z-1)^2=P^2 ∧ (2*(y:ℤ))^2=Q^2 := by
  have hp : P^2%6=1 := by omega
  rw [pow_two,Int.mul_emod] at hp
  have hl : 0 ≤ P%6 := by omega
  have hu : P%6 < 6 := by omega
  have ep : P%6=1 ∨ P%6=5 := by
    interval_cases P%6 <;> norm_num at *
  have sq (t : ℤ) : t^2%4=0 ∨ t^2%4=1 := by
    rw [pow_two,Int.mul_emod]
    have hl : 0 ≤ t%4 := by omega
    have hu : t%4 < 4 := by omega
    interval_cases t%4 <;> decide
  have eq : Q%2=0 := by
    have := sq P
    have t : Q^2%2=0 := by omega
    rw [pow_two,Int.mul_emod] at t
    by_contra bad
    have : Q%2=1 := by omega
    rw [this] at t
    norm_num at t
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (6*z-1)^2=P^2 := by
    rcases ep with e|e
    · exact ⟨(1-P)/6,by rw [show 6*((1-P)/6)-1 = -P by omega,neg_sq]⟩
    · exact ⟨(1+P)/6,by rw [show 6*((1+P)/6)-1=P by omega]⟩
  obtain ⟨y,hy⟩ : ∃ y : ℕ, (2*(y:ℤ))^2=Q^2 := by
    by_cases e : 0 ≤ Q
    · exact ⟨(Q/2).toNat,by rw [show 2*((Q/2).toNat:ℤ)=Q by omega]⟩
    · exact ⟨((-Q/2).toNat),by rw [show 2*((-Q/2).toNat:ℤ)= -Q by omega,neg_sq]⟩
  refine ⟨y,z,(complete n x y z).mpr ?_,hz,hy⟩
  rw [hz,hy,h]

lemma extract (n x y : ℕ) (z : ℤ) (h : (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=(n:ℤ)) :
    ∃ f D b p q s : ℤ, (fun (u : ℕ × ℤ × ℤ × ℤ) =>
    let (x,f,D,b) := u
    0 < f ∧ 0 < D ∧ D%3=1 ∧ 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D ∧ D ∣ b^2+6) (x,f,D,b) ∧
      D=p^2+6*q^2 ∧ b*q+p=D*s ∧ 2*(y:ℤ)=f*q := by
  have h' := (complete n x y z).mp h
  obtain ⟨g,p,q,hg,one,ep,eq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left (2*(y:ℤ)) (by omega : 6*z-1 ≠ 0))
  let r := -p.gcdB q
  let s := p.gcdA q
  have d : p*s-q*r=1 := by
    have t := Int.gcd_eq_gcd_ab p q
    rw [one] at t
    simpa [s,r] using t.symm
  let D := p^2+6*q^2
  let b := p*r+6*q*s
  have pn : p%3≠0 := by
    intro bad
    have h := congrArg (· % 3) ep
    rw [Int.mul_emod p,bad,zero_mul,Int.zero_emod] at h
    omega
  have dm : D%3=1 := by
    have t : p^2%3=1 := by
      rw [pow_two,Int.mul_emod]
      have : p%3=1 ∨ p%3=2 := by omega
      rcases this with h|h <;> rw [h] <;> decide
    dsimp [D]
    omega
  have pos : 0 < D := by
    have : 0 ≤ D := by dsimp [D]; positivity
    omega
  refine ⟨g,D,b,p,q,s,⟨by omega,pos,dm,?_,?_⟩,rfl,root_eq _ _ _ _ _ _ d rfl rfl,by rw [eq,mul_comm]⟩
  · rw [h',ep,eq]; dsimp [D]; ring
  · refine ⟨r^2+6*s^2,?_⟩
    dsimp [D,b]
    linear_combination -6*(p*s-q*r+1)*d

lemma scale_dvd {f g p q r s P Q : ℤ} (det : p*s-q*r=1)
    (hp : (f*p)^2=(g*P)^2) (hq : (f*q)^2=(g*Q)^2) : g ∣ f := by
  have aux (a b : ℤ) (h : a^2=(g*b)^2) : g ∣ a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
    · exact ⟨b,e⟩
    · exact ⟨-b,by rw [e]; ring⟩
  obtain ⟨i,hi⟩ := aux _ _ hp
  obtain ⟨j,hj⟩ := aux _ _ hq
  refine ⟨i*s-j*r,?_⟩
  linear_combination s*hi-r*hj-f*det

lemma unique_z (n x y : ℕ) (z Z : ℤ) (p : (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=(n:ℤ))
    (q : (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+Z*(3*Z-1)/2=(n:ℤ)) : z=Z := by
  have e := (complete _ _ _ _).mp p
  have f := (complete _ _ _ _).mp q
  have h : (6*z-1)^2=(6*Z-1)^2 := by linarith only [e,f]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> omega

lemma build (n x : ℕ) (f D b : ℤ) (hit : (fun (u : ℕ × ℤ × ℤ × ℤ) =>
    let (x,f,D,b) := u
    0 < f ∧ 0 < D ∧ D%3=1 ∧ 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D ∧ D ∣ b^2+6) (x,f,D,b)) :
    ∃ (y : ℕ) (z p q r s : ℤ), (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=(n:ℤ) ∧
      p*s-q*r=1 ∧ D=p^2+6*q^2 ∧ b=p*r+6*q*s ∧
      (6*z-1)^2=(f*p)^2 ∧ (2*(y:ℤ))^2=(f*q)^2 := by
  obtain ⟨_,pos,hm,eq,dvd⟩ := hit
  obtain ⟨p,q,r,s,h,e,b'⟩ := principal _ _ pos hm dvd
  obtain ⟨y,z,g,ep,eq⟩ := undo n x (f*p) (f*q) (by rw [eq,e];ring)
  exact ⟨y,z,p,q,r,s,g,h,e,b',ep,eq⟩

theorem solvable (n : ℕ) :
    0 < a n ↔ ∃ u, (fun (u : ℕ × ℤ × ℤ × ℤ) =>
    let (x,f,D,b) := u
    0 < f ∧ 0 < D ∧ D%3=1 ∧ 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D ∧ D ∣ b^2+6) u := by
  rw [a,Set.ncard_pos (bounds n)]
  constructor
  · rintro ⟨⟨x,y,z⟩,h⟩
    obtain ⟨f,D,b,_,_,_,good,_⟩ := extract n x y z h
    exact ⟨(x,f,D,b),good⟩
  · rintro ⟨⟨x,f,D,b⟩,h⟩
    obtain ⟨y,z,_,_,_,_,good,_⟩ := build n x f D b h
    exact ⟨(x,y,z),good⟩

theorem twins (n : ℕ) :
    1 < a n ↔
    let hit := fun (u : ℕ × ℤ × ℤ × ℤ) =>
      let (x,f,D,b) := u
      0 < f ∧ 0 < D ∧ D%3=1 ∧ 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D ∧ D ∣ b^2+6
    let apart := fun (u v : ℕ × ℤ × ℤ × ℤ) =>
      u.1 ≠ v.1 ∨ u.2.1 ≠ v.2.1 ∨
      (¬u.2.2.1 ∣ u.2.2.2-v.2.2.2) ∧ (¬u.2.2.1 ∣ u.2.2.2+v.2.2.2)
    ∃ u v, hit u ∧ hit v ∧ apart u v := by
  rw [a, Set.one_lt_ncard (bounds n)]
  constructor
  · rintro ⟨⟨x,y,z⟩,a,⟨X,Y,Z⟩,A,ne⟩
    obtain ⟨f,D,b,p,q,s,e,d,h,k⟩ := extract n x y z a
    obtain ⟨F,G,B,P,Q,S,E,g,H,K⟩ := extract n X Y Z A
    refine ⟨(x,f,D,b),(X,F,G,B),e,E,?_⟩
    by_cases ex : x=X
    swap; exact Or.inl ex
    subst X
    by_cases ef : f=F
    swap; exact Or.inr (Or.inl ef)
    subst F
    right
    right
    have ee : D=G := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt e.1))
      (e.2.2.2.1.symm.trans E.2.2.2.1)
    rw [← ee] at H g
    have diff : q^2 ≠ Q^2 := by
      intro eq
      have s : (2*(y:ℤ))^2=(2*(Y:ℤ))^2 := by rw [k,K,mul_pow,mul_pow,eq]
      have same : y=Y := by rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with h|h <;> omega
      subst Y
      have same := unique_z n x y z Z a A
      exact ne (by rw [same])
    refine ⟨fun hd => diff (cross _ _ _ _ _ _ _ _ _ e.2.1 d g h H hd),?_⟩
    intro hd
    apply diff
    exact cross D b (-B) p q (-P) Q s (-S) e.2.1 d (by rw [neg_sq,g]) h
      (by linear_combination -H) (by simpa using hd)
  · rintro ⟨⟨x,f,D,b⟩,⟨X,F,G,B⟩,h,H,diff⟩
    obtain ⟨y,z,p,q,r,s,a,d,e,k,u,v⟩ := build n x f D b h
    obtain ⟨Y,Z,P,Q,R,S,A,c,E,K,U,V⟩ := build n X F G B H
    refine ⟨(x,y,z),a,(X,Y,Z),A,?_⟩
    intro eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    have ep := u.symm.trans U
    have eq := v.symm.trans V
    have t : f=F := le_antisymm
      (Int.le_of_dvd H.1 (scale_dvd c ep.symm eq.symm))
      (Int.le_of_dvd h.1 (scale_dvd d ep eq))
    subst F
    rcases diff with ne|ne|⟨l,m⟩
    · exact ne rfl
    · exact ne rfl
    have nz := pow_ne_zero 2 (ne_of_gt h.1)
    rw [mul_pow,mul_pow] at ep eq
    have hh := congruent p q r s P Q R S d c (mul_left_cancel₀ nz ep)
      (mul_left_cancel₀ nz eq)
    rw [← e,← k,← K] at hh
    exact hh.elim l m

lemma modThree {n x : ℕ} {f D : ℤ} (h : 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D) : D%3=1 := by
  have e : (f^2*D)%3=1 := by omega
  rw [Int.mul_emod,pow_two,Int.mul_emod f f] at e
  have l : 0 ≤ f%3 := by omega
  have t : f%3 < 3 := by omega
  interval_cases f%3 <;> norm_num at e <;> omega

lemma factor {D : ℤ} (hp : 0 < D) (hn : ¬ (D=1 ∨ Prime D)) :
    ∃ i j : ℤ, 1 < i ∧ 1 < j ∧ D=i*j := by
  have eq : (D.natAbs:ℤ)=D := by omega
  have lo : 2 ≤ D.natAbs := by
    have : D≠1 := fun e => hn (Or.inl e)
    omega
  have ne : ¬D.natAbs.Prime := fun h => hn (Or.inr (Int.prime_iff_natAbs_prime.mpr h))
  obtain ⟨i,j,hi,hj,he⟩ := (Nat.not_prime_iff_exists_mul_eq lo).mp ne
  have li : 1 < i := by nlinarith
  have lj : 1 < j := by nlinarith
  refine ⟨i,j,by omega,by omega,?_⟩
  rw [←eq,←he,Nat.cast_mul]

lemma noSign {n x : ℕ} {f D b i : ℤ} (e : 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D)
    (h : D ∣ b^2+6) (hi : 1 < i) (d : i ∣ D) : ¬i ∣ 2*b := by
  rintro ⟨r,hr⟩
  obtain ⟨t,ht⟩ := dvd_trans d h
  have small : i ∣ (24:ℤ) := by
    refine ⟨4*t-2*b*r,?_⟩
    linear_combination 4*ht-2*b*hr
  have hit : i ∣ (1:ℤ) := by
    have l := dvd_mul_of_dvd_right d (f^2)
    rw [←e] at l
    obtain ⟨A,a⟩ := l
    obtain ⟨B,b⟩ := small
    refine ⟨A-B*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3),?_⟩
    linear_combination a - ((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)*b
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) hit
  omega

-- A composite residual modulus always gives multiplicity. A repeated
-- factor moves into the scale, otherwise flip just one local sign.
theorem composite (n x : ℕ) (f D b : ℤ) (p : (fun (u : ℕ × ℤ × ℤ × ℤ) =>
    let (x,f,D,b) := u
    0 < f ∧ 0 < D ∧ D%3=1 ∧ 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=f^2*D ∧ D ∣ b^2+6) (x,f,D,b))
    (hn : ¬ (D=1 ∨ Prime D)) : 1 < a n := by
  apply (twins n).mpr
  obtain ⟨i,j,hi,hj,e⟩ := factor p.2.1 hn
  have di : i ∣ D := ⟨j,e⟩
  have dj : j ∣ D := ⟨i,by rw [e,mul_comm]⟩
  obtain ⟨hF,hD,hmod,he,hd⟩ := p
  by_cases c : IsCoprime i j
  · obtain ⟨r,s,h⟩ := c
    let B := b*(s*j-r*i)
    have hb : D ∣ B^2+6 := by
      obtain ⟨t,ht⟩ := hd
      refine ⟨t-4*b^2*r*s,?_⟩
      dsimp [B]
      linear_combination ht + b^2*(s*j+r*i+1)*h + 4*b^2*r*s*e
    have l : i ∣ b-B := by
      refine ⟨2*b*r,?_⟩
      dsimp [B]
      linear_combination -b*h
    have m : j ∣ b+B := by
      refine ⟨2*b*s,?_⟩
      dsimp [B]
      linear_combination -b*h
    refine ⟨(x,f,D,b),(x,f,D,B),⟨hF,hD,hmod,he,hd⟩,⟨hF,hD,hmod,he,hb⟩,
      Or.inr (Or.inr ⟨?_,?_⟩)⟩
    · intro hh
      apply noSign he hd hj dj
      have e : j ∣ (b-B)+(b+B) := dvd_add (dvd_trans dj hh) m
      rwa [show b-B+(b+B)=2*b by ring] at e
    · intro hh
      apply noSign he hd hi di
      have e : i ∣ (b+B)+(b-B) := dvd_add (dvd_trans di hh) l
      rwa [show b+B+(b-B)=2*b by ring] at e
  · let g : ℤ := i.gcd j
    have hg : 1 < g := by
      have h := Int.gcd_pos_of_ne_zero_left j (by omega : i≠0)
      have v := mt Int.isCoprime_iff_gcd_eq_one.mpr c
      dsimp [g];omega
    obtain ⟨u,hu⟩ : g ∣ i := Int.gcd_dvd_left i j
    obtain ⟨v,hv⟩ : g ∣ j := Int.gcd_dvd_right i j
    have t : D=g^2*(u*v) := by rw [e,hu,hv]; ring
    have h : 24*((n:ℤ)-(x:ℤ)^4-(x:ℤ)^3)+1=(f*g)^2*(u*v) := by rw [he,t]; ring
    have pos : 0 < u*v := by
      have : 0 < u := by nlinarith only [hi,hu,hg]
      have : 0 < v := by nlinarith only [hj,hv,hg]
      positivity
    have d : u*v ∣ D := ⟨g^2,by rw [t,mul_comm]⟩
    have ne : f ≠ f*g := by nlinarith only [hF,hg]
    exact ⟨(x,f,D,b),(x,f*g,u*v,b),⟨hF,hD,hmod,he,hd⟩,
      ⟨by positivity,pos,modThree h,h,dvd_trans d hd⟩,Or.inr (Or.inl ne)⟩

lemma single (L : List ℕ) (n : ℕ)
    (h : (L.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0).testBit n) : n ∈ L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have t := h.2
    rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at t
    exact List.mem_cons.mpr (Or.inl (by omega))

-- Two parallel channels count up to saturation at two. A cross term
-- is sound because the leading indices of different shifts are distinct.
lemma mix {α : Type} (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ)
    (R : ℕ → α → Prop) (W : ℕ → ℕ × α → Prop)
    (one : ∀ m, v.1.testBit m → ∃ b, R m b)
    (two : ∀ m, v.2.testBit m → ∃ b c, R m b ∧ R m c ∧ b ≠ c)
    (lift : ∀ i m b, R m b → W (f i + m) (i,b)) (hn : L.Nodup) (n : ℕ) :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    ((M f v L).1.testBit n → ∃ b, W n b ∧ b.1 ∈ L) ∧
    ((M f v L).2.testBit n → ∃ b c, W n b ∧ W n c ∧ b ≠ c) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  change ((M f v L).1.testBit n → _) ∧ ((M f v L).2.testBit n → _)
  induction L with
  | nil => simp [M]
  | cons i L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨left,right⟩ := ih nd
    let t := v.1 <<< f i
    let r := M f v L
    have hit (h : t.testBit n) : ∃ b, W n (i,b) := by
      simp only [t,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨b,g⟩ := one _ h.2
      exact ⟨b,by simpa only [show f i+(n-f i)=n by omega] using lift i _ b g⟩
    constructor
    · intro h
      change (r.1 ||| t).testBit n = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨b,g,j⟩ := left h
        exact ⟨b,g,List.mem_cons_of_mem _ j⟩
      obtain ⟨b,g⟩ := hit h
      exact ⟨(i,b),g,by simp⟩
    · intro h
      change ((r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t)).testBit n = true at h
      simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with (h|h)|⟨a,b⟩
      · exact right h
      · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨b,c,g,G,ne⟩ := two _ h.2
        have e : f i + (n-f i)=n := by omega
        exact ⟨(i,b),(i,c),by simpa only [e] using lift i _ b g,
          by simpa only [e] using lift i _ c G,fun h => ne (congrArg Prod.snd h)⟩
      · obtain ⟨z,g,j⟩ := left a
        obtain ⟨u,k⟩ := hit b
        exact ⟨z,(i,u),g,k,fun e => no (by simpa [e] using j)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma finite_masks :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    let pent := fun (z : ℤ) => (z*(3*z-1)/2).toNat
    let L := (List.range 820).map (fun (j : ℕ) => pent j) ++
      (List.range 820).map (fun (j : ℕ) => pent (- (j:ℤ)))
    let sh := fun (I : List ℕ) => I.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0
    let v := M (fun j => j^2) (sh L,0) (List.range 1001)
    let u := M (fun j => j^4+j^3) v (List.range 32)
    let ex := sh [0,20,22,70,87,167,252,388,562,636,658,873,2598,14979,18892,20824]
    u.1 % 2^1000001 = 2^1000001-1 ∧ (u.2 ||| ex) % 2^1000001 = 2^1000001-1 := by
  decide +kernel

lemma getbit (b n m : ℕ) (h : n < m) (e : b % 2^m = 2^m-1) : b.testBit n := by
  have t := congrArg (fun k : ℕ => k.testBit n) e
  simpa [Nat.testBit_mod_two_pow,h] using t

set_option maxRecDepth 5000 in
theorem finite_range (n : ℕ) (hn : n ≤ 1000000) :
    0 < a n ∧ (a n = 1 → n ∈ ({0,20,22,70,87,167,252,388,562,636,658,873,2598,14979,18892,20824} : Finset ℕ)) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
    L.foldr (fun i (r : ℕ × ℕ) =>
      let t := v.1 <<< f i
      (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  let pent := fun (z : ℤ) => (z*(3*z-1)/2).toNat
  let L := (List.range 820).map (fun (j : ℕ) => pent j) ++
    (List.range 820).map (fun (j : ℕ) => pent (- (j:ℤ)))
  let sh := fun (I : List ℕ) => I.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0
  let v := M (fun j => j^2) (sh L,0) (List.range 1001)
  let u := M (fun j => j^4+j^3) v (List.range 32)
  let ex := sh [0,20,22,70,87,167,252,388,562,636,658,873,2598,14979,18892,20824]
  have masks : u.1 % 2^1000001 = 2^1000001-1 ∧ (u.2 ||| ex) % 2^1000001 = 2^1000001-1 := finite_masks
  have get (b : ℕ) (e : b % 2^1000001 = 2^1000001-1) : b.testBit n := by
    exact getbit b n _ (by omega) e
  let R := fun (j : ℕ) (z : ℤ) => z*(3*z-1)/2=(j:ℤ)
  let W := fun (j : ℕ) (b : ℕ × ℤ) => (b.1:ℤ)^2+b.2*(3*b.2-1)/2=(j:ℤ)
  let Q := fun (n : ℕ) (t : ℕ × ℕ × ℤ) => t ∈ {t : ℕ × ℕ × ℤ | (t.1:ℤ)^4+(t.1:ℤ)^3+(t.2.1:ℤ)^2+t.2.2*(3*t.2.2-1)/2=(n:ℤ)}
  have w (m : ℕ) :
      (v.1.testBit m → ∃ b, W m b ∧ b.1 ∈ List.range 1001) ∧
      (v.2.testBit m → ∃ b c, W m b ∧ W m c ∧ b ≠ c) := by
    refine mix (fun j => j^2) (sh L,0) _ R W ?_ ?_ ?_ List.nodup_range m
    · intro i hi
      dsimp only [sh] at hi
      have h := single L i hi
      have hp (z : ℤ) : R (pent z) z := by
        have t : 0 ≤ z*(3*z-1) := by
          by_cases hz : 0 < z <;> nlinarith only [hz]
        dsimp [R,pent]
        omega
      rcases List.mem_append.mp h with h|h
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        exact ⟨_,hp j⟩
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        exact ⟨_,hp (- (j:ℤ))⟩
    · simp
    · intro i j z h
      dsimp [R] at h
      dsimp [W]
      rw [h]
  have u' : (u.1.testBit n → ∃ b, Q n b ∧ b.1 ∈ List.range 32) ∧
      (u.2.testBit n → ∃ b c, Q n b ∧ Q n c ∧ b ≠ c) := by
    refine mix (fun j => j^4+j^3) v _ W Q ?_ (fun m => (w m).2) ?_ List.nodup_range n
    · intro m h
      obtain ⟨b,h,_⟩ := (w m).1 h
      exact ⟨b,h⟩
    · rintro i j ⟨y,z⟩ h
      change (y:ℤ)^2+z*(3*z-1)/2=(j:ℤ) at h
      change (i:ℤ)^4+(i:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=↑(i^4+i^3+j)
      push_cast
      rw [←h]
      ring
  obtain ⟨b,h,_⟩ := u'.1 (get _ masks.1)
  refine ⟨(Set.ncard_pos (bounds n)).mpr ⟨b,h⟩,?_⟩
  intro eq
  have hh := get _ masks.2
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with h|h
  · obtain ⟨b,c,g,k,ne⟩ := u'.2 h
    have t : 1 < a n := (Set.one_lt_ncard (bounds n)).mpr ⟨b,g,c,k,ne⟩
    omega
  · have t := single [0,20,22,70,87,167,252,388,562,636,658,873,2598,14979,18892,20824] n h
    simpa using t

set_option maxRecDepth 4000 in
lemma audit :
    ∃ L : List (ℕ × ℕ × ℕ), L.map Prod.fst = [0,20,22,70,87,167,252,388,562,636,658,873,2598,14979,18892,20824] ∧
      ∀ t ∈ L, ∀ x : Fin 13, ∀ y : Fin 145,
        let k := x.val^4 + x.val^3 + y.val^2
        let u := 24*(t.1-k)+1
        k ≤ t.1 → u.sqrt^2=u → (x.val,y.val)=t.2 := by
  refine ⟨[(0,0,0),(20,1,4),(22,0,0),(70,0,0),(87,0,6),(167,2,11),(252,3,12),(388,2,18),(562,1,3),(636,1,17),(658,2,17),(873,5,11),(2598,4,4),(14979,1,51),(18892,3,137),(20824,1,115)],rfl,?_⟩
  decide +kernel

theorem listed_singletons (n : ℕ) (hn : n ∈ ({0,20,22,70,87,167,252,388,562,636,658,873,2598,14979,18892,20824} : Finset ℕ)) :
    a n=1 := by
  have hi : n ≤ 20824 := by simp only [Finset.mem_insert,Finset.mem_singleton] at hn;omega
  have pos := (finite_range n (by omega)).1
  obtain ⟨L,e,h⟩ := audit
  have m : n ∈ L.map Prod.fst := by rw [e];simpa using hn
  obtain ⟨⟨i,t⟩,mem,im⟩ := List.mem_map.mp m
  change i=n at im
  subst i
  have same (x y : ℕ) (z : ℤ) (p : (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2+z*(3*z-1)/2=(n:ℤ)) : (x,y)=t := by
    have he := (complete n x y z).mp p
    have le : x^4+x^3+y^2 ≤ n := by
      have h' : (x:ℤ)^4+(x:ℤ)^3+(y:ℤ)^2 ≤ n := by
        nlinarith only [he,sq_nonneg (6*z-1)]
      exact_mod_cast h'
    have lx : x < 13 := by
      by_contra bad
      have := Nat.pow_le_pow_left (by omega : 13 ≤ x) 4
      omega
    have ly : y < 145 := by nlinarith only [show y^2 ≤ n by omega,hi]
    apply h (n,t) mem ⟨x,lx⟩ ⟨y,ly⟩ le
    have id : 24*(n-(x^4+x^3+y^2))+1 = (6*z-1).natAbs^2 := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub le,pow_two (6*z-1).natAbs,Int.natAbs_mul_self]
      push_cast
      linear_combination he
    change (24*(n-(x^4+x^3+y^2))+1).sqrt^2=24*(n-(x^4+x^3+y^2))+1
    rw [id,Nat.sqrt_eq']
  have up : a n ≤ 1 := by
    apply (Set.ncard_le_one (bounds n)).mpr
    rintro ⟨x,y,z⟩ p ⟨X,Y,Z⟩ q
    have eq := (same x y z p).trans (same X Y Z q).symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [unique_z n x y z Z p q]
  omega

lemma fewRoots {D b B : ℤ} (hp : D=1 ∨ Prime D)
    (h : D ∣ b^2+6) (j : D ∣ B^2+6) : D ∣ b-B ∨ D ∣ b+B := by
  rcases hp with rfl|p
  · exact Or.inl (one_dvd _)
  apply p.dvd_mul.mp
  rw [show (b-B)*(b+B)=b^2+6-(B^2+6) by ring]
  exact dvd_sub h j

theorem necessary (sol : type_of% @OMA.S_oeis_a270533.main) : H1 ∧ H2 := by
  constructor
  · intro n _
    obtain ⟨⟨x,f,D,b⟩,p,q,_,r,s⟩ := (solvable n).mp (sol n).1
    exact ⟨x,f,D,b,p,q,r,s⟩
  · intro n x f D b hn hf _ eq _ hp
    have big : 1 < a n := by
      obtain ⟨pos,exc⟩ := sol n
      by_contra h
      have t := exc (by omega)
      simp only [Finset.mem_insert,Finset.mem_singleton] at t
      omega
    obtain ⟨⟨i,g,A,c⟩,⟨j,t,B,d⟩,h,k,ne⟩ := (twins n).mp big
    by_cases m : x ≠ i ∨ f ≠ g
    · exact ⟨i,g,A,c,h.1,h.2.1,h.2.2.2.1,h.2.2.2.2,m⟩
    by_cases l : x ≠ j ∨ f ≠ t
    · exact ⟨j,t,B,d,k.1,k.2.1,k.2.2.2.1,k.2.2.2.2,l⟩
    push Not at m l
    obtain ⟨rfl,rfl⟩ := m
    obtain ⟨rfl,rfl⟩ := l
    have aa : D=A := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hf)) (eq.symm.trans h.2.2.2.1)
    have bb : D=B := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hf)) (eq.symm.trans k.2.2.2.1)
    subst A
    subst B
    rcases ne with e|e|⟨u,v⟩
    · exact (e rfl).elim
    · exact (e rfl).elim
    exact ((fewRoots hp h.2.2.2.2 k.2.2.2.2).elim u v).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270533.main := by
  intro h k n
  by_cases hn : n ≤ 1000000
  · exact finite_range n hn
  obtain ⟨x,f,D,b,hf,hd,eq,dvd⟩ := h n (by omega)
  have big : 1 < a n := by
    by_cases hp : D=1 ∨ Prime D
    · obtain ⟨i,g,A,c,hg,ha,he,hc,dis⟩ := k n x f D b (by omega) hf hd eq dvd hp
      apply (twins n).mpr
      exact ⟨(x,f,D,b),(i,g,A,c),⟨hf,hd,modThree eq,eq,dvd⟩,
        ⟨hg,ha,modThree he,he,hc⟩,dis.imp_right Or.inl⟩
    · exact composite n x f D b ⟨hf,hd,modThree eq,eq,dvd⟩ hp
  exact ⟨by omega,fun e => by omega⟩

end OMA.R_oeis_a270533_R1
