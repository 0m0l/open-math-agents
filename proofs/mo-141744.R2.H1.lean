import OMAReductions.R_mo_141744_R2

namespace CuboidH1Certificate

/- New audit: a uniform factor 17, with an improved factor 16 at p=2.
   Adapted with credit to the full earlier Dot / GPT-6.3 Astra proof in
   science-prince/ai-math-research-2026 PR #156. New bounds are for a
   hypothetical primitive perfect cuboid only, not general numbers. -/

/- Necessary condition for a primitive perfect cuboid, related to MO 141744.
   An exact prime power P in X=a/gcd(2,a) satisfies P^10 < threshold(p) X^6.
   This does not prove that perfect cuboids cannot exist. -/

/- BC -/
namespace Gaps
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
theorem separated {u v : Nat} (lt : v < u) (rat : u^2 < 2*v^2) :
    (2*(u+v))^2 < 17*(u*v) := by
  have uv := Nat.mul_le_mul_right v (show v ≤ u by omega)
  rw [←Nat.pow_two] at uv
  have r : 2*u < 3*v := by
    apply Nat.lt_of_not_ge; intro h
    have s := Nat.pow_le_pow_left h 2
    rw [Nat.mul_pow,Nat.mul_pow 2] at s
    omega
  have sq := Nat.pow_lt_pow_left (show 2*(u-v) < v by omega) (by decide : 2≠0)
  have e : (2*(u+v))^2 = 16*(u*v)+(2*(u-v))^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ u by omega)
    rw [Nat.add_sub_cancel_left];grind
  omega

end Gaps

/- Primes -/
namespace Edge

set_option maxHeartbeats 1400000 in
/-- Euclidean definition of a prime. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b

set_option maxHeartbeats 1400000 in
theorem transfer {q d m : Nat} (hq : Prime q) (hm : ¬ q ∣ m) (e : Nat)
    (hd : q^e ∣ d*m) : q^e ∣ d := by
  induction e generalizing d with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ'] at hd ⊢
    obtain ⟨k,rfl⟩ := (hq.2 _ _ (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)).resolve_right hm
    rw [Nat.mul_assoc] at hd
    have hq1:=hq.1
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q) hd))

set_option maxHeartbeats 1400000 in
theorem primeParts {p n a b : Nat} (hp : Prime p) (eq : p^n=a*b) :
    ∃ j, a=p^j := by
  have p1 := hp.1
  induction n generalizing a b with
  | zero =>
    have : a ∣ 1 := ⟨b,eq⟩
    exact ⟨0, (Nat.dvd_one.mp this).trans (Nat.pow_zero p).symm⟩
  | succ n ih =>
    rw [Nat.pow_succ'] at eq
    rcases hp.2 a b (by rw [←eq];exact Nat.dvd_mul_right _ _) with ⟨c,rfl⟩|⟨c,rfl⟩
    · rw [Nat.mul_assoc] at eq
      obtain ⟨j,e⟩ := ih (Nat.mul_left_cancel (by omega : 0 < p) eq)
      exact ⟨j+1,by rw [Nat.pow_succ',e]⟩
    · rw [Nat.mul_left_comm a p] at eq
      exact ih (Nat.mul_left_cancel (by omega : 0 < p) eq)

set_option maxHeartbeats 1400000 in
theorem split {p j A B : Nat} (hp : Prime p) (lt : B < A) (co : ¬p ∣ B)
    (dv : (p^j)^2 ∣ A^2-B^2) :
    (p^j)^2 ∣ 2*(A+B) ∨ (p^j)^2 ∣ 2*(A-B) := by
  rw [←Nat.pow_mul] at dv ⊢
  rw [show A^2-B^2=(A+B)*(A-B) by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    rw [Nat.add_sub_cancel_left]
    have e : (B+d)^2=B^2+(B+d+B)*d := by grind
    omega] at dv
  by_cases x : p ∣ A-B
  · by_cases y : p ∣ A+B
    · have z := Nat.dvd_sub y x
      rw [show A+B-(A-B)=2*B by omega] at z
      have two := (hp.2 2 B z).resolve_right co
      have p1:=hp.1
      have := Nat.le_of_dvd (by decide : 0 < 2) two
      have pe : p=2 := by omega
      subst p
      by_cases e : 2 ∣ (A-B)/2
      · right
        have nc : ¬ 2 ∣ (A+B)/2 := by omega
        apply transfer hp nc _
        rw [show A+B=2*((A+B)/2) by omega] at dv
        rwa [Nat.mul_right_comm 2] at dv
      · left
        apply transfer hp e _
        rw [show A-B=2*((A-B)/2) by omega,Nat.mul_left_comm,←Nat.mul_assoc] at dv
        exact dv
    · right
      rw [Nat.mul_comm (A+B) (A-B)] at dv
      exact Nat.dvd_mul_left_of_dvd (transfer hp y _ dv) _
  · left
    exact Nat.dvd_mul_left_of_dvd (transfer hp x _ dv) _

set_option maxHeartbeats 1400000 in
theorem nodvd {p Q u : Nat} (hp : Prime p) (cp : p.Coprime Q) (dv : u ∣ Q^2) : ¬p ∣ u := by
  intro h
  have d := Nat.dvd_trans h dv
  have e := (cp.pow_right 2).gcd_eq_one
  rw [Nat.gcd_eq_left d] at e
  have := hp.1;omega

set_option maxHeartbeats 1400000 in
theorem strict {a b n : Nat} (h : a^n < b^n) : a < b := by
  apply Nat.lt_of_not_ge;intro hh
  have := Nat.pow_le_pow_left hh n
  omega

set_option maxHeartbeats 1400000 in
theorem strict2 {a b : Nat} (h : a < b) : a^2 < b^2 :=
  Nat.pow_lt_pow_left h (by decide : 2≠0)

end Edge

/- Symmetry -/
namespace Edge

set_option maxHeartbeats 1200000 in
theorem swapMinus {x y U V L Q : Nat} (co : Nat.Coprime L Q)
    (a : x*U=Q^2) (b : y*V=Q^2)
    (dv : L^2 ∣ x^2-y^2) : L^2 ∣ V^2-U^2 := by
  have e : (x^2-y^2)*(U*V)^2=(Q^2)^2*(V^2-U^2) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    congr 1
    · rw [← a];grind
    · rw [← b];grind
  have t := Nat.dvd_mul_right_of_dvd dv ((U*V)^2)
  rw [e] at t
  exact (((co.pow_left 2).pow_right 2).pow_right 2).dvd_of_dvd_mul_left t

set_option maxHeartbeats 1200000 in
theorem swapPlus {x y U V L Q : Nat} (co : Nat.Coprime L Q)
    (a : x*U=Q^2) (b : y*V=Q^2)
    (dv : L^2 ∣ x^2+y^2) : L^2 ∣ U^2+V^2 := by
  have e : (x^2+y^2)*(U*V)^2=(Q^2)^2*(U^2+V^2) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.add_comm _ ((Q^2)^2*V^2)]
    congr 1
    · rw [← a];grind
    · rw [← b];grind
  have t := Nat.dvd_mul_right_of_dvd dv ((U*V)^2)
  rw [e] at t
  exact (((co.pow_left 2).pow_right 2).pow_right 2).dvd_of_dvd_mul_left t

set_option maxHeartbeats 1200000 in
theorem valuation {i j p P Q H D K : Nat} (pr : Prime p)
    (ep : P=p^i) (eh : H=p^j)
    (dv : H ∣ P^2)
    (eq : K*P^4+H^2*D=2*P^2*Q^2*H^2) :
    ∃ L l, L=p^l ∧ L ∣ H ∧ L^2 ∣ D ∧ ((L=H ∧ P^2 ∣ D ∧ H ∣ P) ∨ P^2=H*L) := by
  have p1:=pr.1
  have pp : 0 < P := ep.symm ▸ (Nat.pow_pos (n:=i) (by omega : 0 < p))
  have hh : 0 < H := eh.symm ▸ (Nat.pow_pos (n:=j) (by omega : 0 < p))
  by_cases s : j ≤ i
  · have hp : H ∣ P := by rw [ep,eh];exact Nat.pow_dvd_pow p s
    have d : P^2 ∣ D := by
      obtain ⟨w,e⟩ := hp
      have t : K*w^2*P^2+D=2*P^2*Q^2 := by
        apply Nat.mul_left_cancel (Nat.pow_pos hh (n:=2))
        rw [e] at eq ⊢;grind
      apply (Nat.dvd_add_right (Nat.dvd_mul_left (P^2) (K*w^2))).mp
      rw [t]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
    exact ⟨H,j,eh,Nat.dvd_refl _,Nat.dvd_trans ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr hp) d,
      Or.inl ⟨rfl,d,hp⟩⟩
  · have ph : P ∣ H := by rw [ep,eh];exact Nat.pow_dvd_pow p (by omega)
    obtain ⟨L,e⟩ := dv
    obtain ⟨l,el⟩ := primeParts (n:=2*i) (a:=L) (b:=H) pr
      (by rw [Nat.mul_comm 2 i, Nat.pow_mul, ←ep, e, Nat.mul_comm])
    have lp : L ∣ P := by
      obtain ⟨k,ek⟩ := ph
      have t : P*P=P*(L*k) := by rw [ek] at e;grind
      exact ⟨k,Nat.mul_left_cancel pp t⟩
    have d : L^2 ∣ D := by
      have t : K*L^2+D=2*P^2*Q^2 := by
        apply Nat.mul_left_cancel (Nat.pow_pos hh (n:=2))
        rw [show P^4=(P^2)^2 by grind,e] at eq;rw [e];grind
      apply (Nat.dvd_add_right (Nat.dvd_mul_left (L^2) K)).mp
      rw [t]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
        ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr lp) _) _
    exact ⟨L,l,el,Nat.dvd_trans lp ph,d,Or.inr e⟩

set_option maxHeartbeats 1200000 in
theorem normalizePair {p Q H u v : Nat} (pr : Prime p) (co : p.Coprime Q)
    (h : ∃ n,H=p^n) (vt : 0 < v) (uv : v < u) (rt : u^2 < 2*v^2)
    (a : u ∣ Q^2) (b : v ∣ Q^2)
    (dd : H^2 ∣ u^2-v^2) :
    ∃ x y : Nat, 0 < y ∧ y < x ∧ x^2 < 2*y^2 ∧ x*y ∣ Q^2 ∧ H^2 ≤ 2*(x+y) ∧ H^2 ∣ x^2-y^2 ∧ x ∣ Q^2 ∧ y ∣ Q^2 := by
  obtain ⟨n,rfl⟩ := h
  let g:=Nat.gcd u v
  let x:=u/g
  let y:=v/g
  have du : g ∣ u := Nat.gcd_dvd_left _ _
  have dv : g ∣ v := Nat.gcd_dvd_right _ _
  have dg : g ∣ Q^2 := Nat.dvd_trans du a
  have g0 : 0 < g := Nat.gcd_pos_of_pos_right u vt
  have ax : g*x=u := Nat.mul_div_cancel' du
  have byy : g*y=v := Nat.mul_div_cancel' dv
  have yp : 0 < y := Nat.div_pos (Nat.le_of_dvd vt dv) g0
  have xy : y < x := (Nat.mul_lt_mul_left g0).mp (by rw [ax,byy];exact uv)
  have dx : x ∣ Q^2 := Nat.dvd_trans (show x ∣ u by rw [← ax];exact Nat.dvd_mul_left _ _) a
  have dy : y ∣ Q^2 := Nat.dvd_trans (show y ∣ v by rw [← byy];exact Nat.dvd_mul_left _ _) b
  have c : Nat.Coprime x y := Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega : 0 < u)
  have cg : p.Coprime g := Nat.Coprime.coprime_dvd_right dg (co.pow_right 2)
  rw [← ax,←byy,Nat.mul_pow,Nat.mul_pow] at dd rt
  rw [←Nat.mul_sub] at dd
  have fd := (((cg.pow_left n).pow_left 2).pow_right 2).dvd_of_dvd_mul_left dd
  have upper : (p^n)^2 ≤ 2*(x+y) := by
    rcases split pr xy (nodvd pr co dy) fd with t|t
    · exact Nat.le_of_dvd (by omega) t
    · have := Nat.le_of_dvd (by omega : 0 < 2*(x-y)) t;omega
  refine ⟨x,y,yp,xy,?_,c.mul_dvd_of_dvd_of_dvd dx dy,upper,fd,dx,dy⟩
  rw [Nat.mul_left_comm 2] at rt
  exact Nat.lt_of_mul_lt_mul_left rt
end Edge

/- Spine -/
namespace Edge

def threshold (p : Nat) := if p = 2 then 16 else 17

theorem threshold_ge (p : Nat) : 16 ≤ threshold p := by
  unfold threshold; split <;> decide

theorem threshold_le (p : Nat) : threshold p ≤ 17 := by
  unfold threshold; split <;> decide

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
/-- b,c,z are the *gaps* d_b,d_c,d_z. B,C,Z are the three complementary
    numerators H Q² divided by those gaps. -/
structure Spine (p P Q b c z H B C Z D K : Nat) : Prop where
  prime : Prime p
  cop : Nat.Coprime p Q
  hp : ∃ n, H=p^n
  pp : 0 < P
  qp : 0 < Q
  hp0 : 1 < H
  zp : 0 < z
  zc : z < c
  cb : c < b
  zrat : c^2 < 2*z^2
  bB : b*B=H*Q^2
  cC : c*C=H*Q^2
  zZ : z*Z=H*Q^2
  d : D+z^2=b^2+c^2
  k : K+Z^2=B^2+C^2
  kp : 0 < K
  kP : K*P^2 < 2*Q^2*H^2
  large : threshold p*Q^6 ≤ P^4
  strong : 16*Q^6 ≤ P^4
  base : 2*Q^2 < P^2
  hbound : P^4 < 4*Q^4*H^4
  edge : ∃ i, P=p^i
  kEq : K*P^4+H^2*D=2*P^2*Q^2*H^2
  vals : ∃ L l, L=p^l ∧ L ∣ H ∧ L^2 ∣ D ∧ ((L=H ∧ P^2 ∣ D ∧ H ∣ P) ∨ P^2=H*L)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem smallComp {H x X Q : Nat} (hp : 0 < H) (e : x*X=H*Q^2) (h : H ≤ x) : X ≤ Q^2 :=
  Nat.le_of_mul_le_mul_left (by rw [←e];exact Nat.mul_le_mul_right X h) hp

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem comp {H x X Q : Nat} (xp : 0 < x) (qp : 0 < Q) (e : x*X=H*Q^2) (h : x ∣ Q^2) :
    ∃ U, x*U=Q^2 ∧ X=H*U ∧ 0 < U ∧ U ∣ Q^2 := by
  obtain ⟨U,eu⟩ := h
  have pos : 0 < U := Nat.pos_of_dvd_of_pos (show U ∣ Q^2 by rw [eu]; exact Nat.dvd_mul_left _ _) (Nat.pow_pos qp)
  refine ⟨U,eu.symm,?_,pos,by rw [eu];exact Nat.dvd_mul_left _ _⟩
  apply Nat.mul_left_cancel xp
  rw [e,eu,Nat.mul_left_comm]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem complt {x y X Y : Nat} (eq : x*X=y*Y) (lt : x < y) (yp : 0 < Y) : Y < X := by
  apply Nat.lt_of_mul_lt_mul_left (a:=x)
  rw [eq]
  exact Nat.mul_lt_mul_of_pos_right lt yp

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem inverseRatio {x y X Y : Nat} (eq : x*X=y*Y) (xp : 0 < x) (yp : 0 < Y)
    (rat : y^2 < 2*x^2) : X^2 < 2*Y^2 := by
  apply (Nat.mul_lt_mul_left (Nat.pow_pos xp (n:=2))).mp
  rw [←Nat.mul_pow,eq,Nat.mul_pow,show x^2*(2*Y^2)=2*x^2*Y^2 by grind]
  exact Nat.mul_lt_mul_of_pos_right rat (Nat.pow_pos yp)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem badBig {P Q : Nat} (q : 0 < Q) (h : 16*Q^6 ≤ P^4) : 2*Q^4 < P^4 := by
  have := Nat.pow_le_pow_right q (by decide : 4 ≤ 6)
  have := Nat.pow_pos (n:=4) q
  omega

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem minusElim {P Q L H Y R S : Nat} (q : 0 < Q) (hh : 0 < H)
    (h : 16*Q^6 ≤ P^4) (sm : Y ≤ Q^2)
    (vd : L^2 ∣ R^2-S^2) (lt : S < R)
    (k : (H*R)^2 < Y^2+(H*S)^2) :
    P^2 ≠ H*L := by
  intro e
  have big := badBig q h
  have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt (strict2 lt)) vd
  have el := Nat.mul_le_mul_left (H^2) ge
  have sy := Nat.pow_le_pow_left sm 2
  rw [←Nat.pow_mul] at sy
  change Y^2 ≤ Q^4 at sy
  rw [Nat.mul_sub,←Nat.mul_pow,←e,←Nat.pow_mul] at el
  change P^4 ≤ H^2*R^2-H^2*S^2 at el
  rw [Nat.mul_pow,Nat.mul_pow H S] at k
  have l := Nat.mul_lt_mul_of_pos_left (strict2 lt) (Nat.pow_pos hh (n:=2))
  omega

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem plusElim {P Q L H Y R S : Nat} (q : 0 < Q) (h : 16*Q^6 ≤ P^4)
    (sm : Y ≤ Q^2) (vd : L^2 ∣ R^2+S^2)
    (s : 0 < S) (u : H*R < Y) (v : H*S < Y) :
    P^2 ≠ H*L := by
  intro e
  have big := badBig q h
  have ge := Nat.le_of_dvd (Nat.lt_of_lt_of_le (Nat.pow_pos s) (Nat.le_add_left (S^2) (R^2))) vd
  have a := Nat.pow_le_pow_left sm 2
  rw [←Nat.pow_mul] at a
  change Y^2 ≤ Q^4 at a
  have g := Nat.mul_le_mul_left (H^2) ge
  rw [←Nat.mul_pow,←e,←Nat.pow_mul,Nat.mul_add,← Nat.mul_pow,← Nat.mul_pow] at g
  change P^4 ≤ (H*R)^2+(H*S)^2 at g
  have := strict2 u
  have := strict2 v
  omega

end Edge

/- Growth -/
namespace Edge
variable {P Q H : Nat}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5500 in
theorem longSquare (s : 16*Q^6 ≤ P^4) : 4*Q^3 ≤ P^2 := by
  apply Nat.le_of_not_gt
  intro h
  have t:=strict2 h
  rw [show (4*Q^3)^2=16*Q^6 by grind,show (P^2)^2=P^4 by grind] at t
  omega

end Edge

/- Delta -/
namespace Edge
variable {P Q b c z H u C Z D T L : Nat}

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
/-- If K > 0 then the gap increment L=c²-z² is small. -/
theorem deltaSmall (zp : 0 < z) (zc : z < c)
    (cC : c*C=H*Q^2) (zZ : z*Z=H*Q^2)
    (k : Z^2 < (H*u)^2+C^2) (s : L+z^2=c^2) : L*Q^4 < u^2*c^4 := by
  have cp : 0 < c := by omega
  have pos : 0 < c^2*z^2 := Nat.mul_pos (Nat.pow_pos cp) (Nat.pow_pos zp)
  have t:=Nat.mul_lt_mul_of_pos_left k pos
  rw [Nat.mul_add, show c^2*z^2*Z^2=c^2*(z*Z)^2 by grind,zZ,
      show c^2*z^2*C^2=z^2*(c*C)^2 by grind,cC,
      show c^2*(H*Q^2)^2=H^2*(c^2*Q^4) by grind,
      show c^2*z^2*(H*u)^2=H^2*(u^2*(c^2*z^2)) by grind,
      show z^2*(H*Q^2)^2=H^2*(z^2*Q^4) by grind,←Nat.mul_add] at t
  have v:=Nat.lt_of_mul_lt_mul_left t
  have w:=Nat.mul_le_mul_left (u^2) (Nat.mul_le_mul_left (c^2) (Nat.le_of_lt (strict2 zc)))
  rw [show c^2*c^2=c^4 by grind] at w
  have e:=congrArg (fun x => x*Q^4) s
  change (L+z^2)*Q^4=c^2*Q^4 at e
  rw [Nat.add_mul] at e
  omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem deltaHeight (hh : 0 < H) (up : 0 < u)
    (h : H ≤ c) (zc : z < c) (s : L+z^2=c^2)
    (a : H^2*c^2 < 2*Q^4) (b : L*Q^4 < u^2*c^4) :
    L*H^4 < 4*u^2*Q^4 ∧ H^4 < 4*u^2*Q^3 := by
  have cp : 0 < c := by omega
  have sc : c ≤ L := by
    have ca:=Nat.mul_le_mul_left c (by omega : z+1 ≤ c)
    have cz:=Nat.mul_le_mul_right z (by omega : z ≤ c)
    rw [Nat.mul_add,Nat.mul_one,←Nat.pow_two] at ca
    rw [←Nat.pow_two] at cz
    omega
  have t:=strict2 a
  rw [show (H^2*c^2)^2=H^4*c^4 by grind,show (2*Q^4)^2=4*(Q^4*Q^4) by grind] at t
  have x:=Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos hh (n:=4))
  have y:=Nat.mul_lt_mul_of_pos_left t (Nat.pow_pos up (n:=2))
  rw [show H^4*(L*Q^4)=L*H^4*Q^4 by grind,Nat.mul_left_comm (H^4) (u^2)] at x
  rw [show u^2*(4*(Q^4*Q^4))=4*u^2*Q^4*Q^4 by grind] at y
  have bound:=Nat.lt_of_mul_lt_mul_right (Nat.lt_trans x y)
  refine ⟨bound,?_⟩
  by_cases e : Q ≤ c
  · apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    rw [show Q*(4*u^2*Q^3)=4*u^2*Q^4 by grind]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans e sc)) bound
  · have l:=Nat.mul_le_mul_right (Q^4) sc
    have sc2 : Q^4 < u^2*c^3 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=c)
      rw [show c*(u^2*c^3)=u^2*c^4 by grind]
      exact Nat.lt_of_le_of_lt l b
    have t:=Nat.pow_le_pow_left (show H ≤ Q by omega) 4
    have w:=Nat.mul_le_mul_left (u^2) (Nat.pow_le_pow_left (show c ≤ Q by omega) 3)
    rw [Nat.mul_assoc 4]
    omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem tScale (up : 0 < u) (cb : c < b) (ef : b*u=Q^2)
    (eq : T*P^2+z^2=b^2+c^2) : T*P^2*u^2 < 2*Q^4 := by
  have t := Nat.mul_lt_mul_of_pos_right (show T*P^2 < 2*b^2 by have:=strict2 cb;omega)
    (Nat.pow_pos up (n:=2))
  rw [show 2*b^2*u^2=2*(b*u)^2 by grind,ef,←Nat.pow_mul] at t
  exact t
end Edge

/- Residue -/
namespace Edge
variable {p P Q H b M T K L u : Nat}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem powerChoice (pr : Prime p) (hp : ∃ n,H=p^n) (pp : ∃ n,P=p^n)
    (eq : P=H*M) : H ∣ M ∨ M^4 ∣ P^2 := by
  obtain ⟨n,en⟩:=hp
  obtain ⟨m,em⟩:=pp
  obtain ⟨k,ek⟩:=primeParts (n:=m) (a:=M) (b:=H) pr (by rw [←em,eq,Nat.mul_comm])
  rw [show M^4=(M^2)^2 by grind,eq,Nat.pow_two M]
  by_cases t : n ≤ k
  · left
    rw [en,ek];exact Nat.pow_dvd_pow p t
  · right
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr
    exact Nat.mul_dvd_mul (by rw [en,ek];exact Nat.pow_dvd_pow p (by omega)) (Nat.dvd_refl _)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem newEq (pp : 0 < P) (hh : 0 < H) (eq : P=H*M)
    (e : K*P^4+H^2*(T*P^2)=2*P^2*Q^2*H^2) :
    K*M^2+T=2*Q^2 := by
  apply Nat.mul_left_cancel (Nat.mul_pos (Nat.pow_pos pp (n:=2)) (Nat.pow_pos hh (n:=2)))
  rw [eq] at e ⊢
  grind

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
/-- The residue after the second square expansion is a positive multiple
of the smaller prime power P² or M⁴. -/
theorem residue (ep : P=H*M) (tp : 0 < T)
    (eq : K*M^2+T=2*Q^2) (e : T*P^2=b^2+L) (f : b*u=Q^2)
    (choice : H ∣ M ∨ M^4 ∣ P^2) :
    (∃ N, M=H*N ∧ K^2*N^2 < 4*T*u^2 ∧ P^2 < 4*L*u^2+4*T*Q^2) ∨ M^4 < 4*L*u^2+4*T*Q^2 := by
  have a : 4*T*u^2*P^2=4*Q^4+4*L*u^2 := by
    rw [show 4*T*u^2*P^2=4*((T*P^2)*u^2) by grind,e,
      show Q^4=(Q^2)^2 by grind,←f]
    grind
  have b0 : K^2*M^4+4*T*Q^2=4*Q^4+T^2 := by
    calc
      _ = (K*M^2)^2 + 2*T*(2*Q^2) := by grind
      _ = (2*Q^2)^2+T^2 := by rw [←eq];grind
      _ = _ := by grind
  have t0 : 0 < T^2 := Nat.pow_pos tp
  have t2 : 2*T^2 ≤ 4*T*Q^2 := by
    have w:= Nat.mul_le_mul_left (2*T) (by omega : T ≤ 2*Q^2)
    rwa [show 2*T*T=2*T^2 by grind,show 2*T*(2*Q^2)=4*T*Q^2 by grind] at w
  have pos : K^2*M^4 < 4*T*u^2*P^2 := by omega
  have gap : 4*T*u^2*P^2-K^2*M^4 < 4*L*u^2+4*T*Q^2 := by omega
  rcases choice with h|h
  · left
    obtain ⟨N,en⟩:=h
    have EM : K^2*M^4=K^2*N^2*P^2 := by rw [ep,en];grind
    rw [EM] at pos gap
    refine ⟨N,en,Nat.lt_of_mul_lt_mul_right pos,?_⟩
    have d:=Nat.dvd_sub (Nat.dvd_mul_left (P^2) (4*T*u^2)) (Nat.dvd_mul_left (P^2) (K^2*N^2))
    exact Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt pos) d) gap
  · right
    have d:=Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h (4*T*u^2)) (Nat.dvd_mul_left (M^4) (K^2))
    exact Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt pos) d) gap
end Edge

/- Squeeze -/
namespace Edge
variable {P Q H M T L u : Nat}

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 6000 in
theorem sizes (tp : 0 < T) (up : 0 < u) (t : T*P^2*u^2 < 2*Q^4) :
    T*P^2 < 2*Q^4 ∧ P^4*u^4 < 4*Q^8 := by
  have y:=Nat.mul_le_mul_left (T*P^2) (show 1 ≤ u^2 from Nat.pow_pos up)
  rw [Nat.mul_one] at y
  have x:=Nat.mul_le_mul_right (P^2*u^2) (show 1 ≤ T by omega)
  rw [Nat.one_mul,←Nat.mul_assoc] at x
  have w:=strict2 (Nat.lt_of_le_of_lt x t)
  rw [show (P^2*u^2)^2=P^4*u^4 by grind,show (2*Q^4)^2=4*Q^8 by grind] at w
  exact ⟨Nat.lt_of_le_of_lt y t,w⟩

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 6000 in
theorem smallResidueM (qp : 0 < Q) (hh : 0 < H) (up : 0 < u) (tp : 0 < T)
    (strong : 16*Q^6 ≤ P^4) (eq : P=H*M)
    (t : T*P^2*u^2 < 2*Q^4) (d : L*H^4 < 4*u^2*Q^4) (h4 : H^4 < 4*u^2*Q^3)
    (u4 : P^4*u^4 < 4*Q^8) (r : M^4 < 4*L*u^2+4*T*Q^2) : False := by
  have a:=Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos hh (n:=4))
  rw [←Nat.mul_pow,←eq,Nat.mul_add,show H^4*(4*L*u^2)=4*u^2*(L*H^4) by grind,
    Nat.mul_comm (H^4) (4*T*Q^2)] at a
  have x:=Nat.mul_lt_mul_of_pos_left d (show 0 < 4*u^2 by have:=Nat.pow_pos up (n:=2);omega)
  have y:=Nat.mul_lt_mul_of_pos_left h4 (Nat.mul_pos (show 0 < 4*T by omega) (Nat.pow_pos qp (n:=2)))
  rw [show 4*u^2*(4*u^2*Q^4)=16*u^4*Q^4 by grind] at x
  rw [show 4*T*Q^2*(4*u^2*Q^3)=16*T*u^2*Q^5 by grind] at y
  have g : 64*u^4*Q^4 < P^4 := by
    have b:=Nat.mul_lt_mul_of_pos_right u4 (show 0 < 64*Q^4 by have:=Nat.pow_pos qp (n:=4);omega)
    have c:=Nat.pow_le_pow_left strong 2
    rw [show P^4*u^4*(64*Q^4)=64*u^4*Q^4*P^4 by grind,
      show 4*Q^8*(64*Q^4)=256*Q^12 by grind] at b
    rw [show (16*Q^6)^2=256*Q^12 by grind,Nat.pow_two (P^4)] at c
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le b c)
  have f : 32*T*u^2*Q^5 < P^4 := by
    have b:=Nat.mul_lt_mul_of_pos_right t (show 0 < 32*Q^5 by have:=Nat.pow_pos qp (n:=5);omega)
    have c:=Nat.mul_le_mul strong (longSquare strong)
    rw [show T*P^2*u^2*(32*Q^5)=32*T*u^2*Q^5*P^2 by grind,
      show 2*Q^4*(32*Q^5)=64*Q^9 by grind] at b
    rw [show 16*Q^6*(4*Q^3)=64*Q^9 by grind] at c
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le b c)
  simp only [Nat.mul_assoc] at a x y g f
  omega
end Edge

/- Second -/
namespace Edge
variable {p P Q H N M L A K T W u g : Nat}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
theorem smallU (qp : 0 < Q) (tp : 0 < T)
    (strong : 16*Q^6 ≤ P^4) (s : P^2 < 2*Q^2*H^2)
    (t : T*P^2*u^2 < 2*Q^4) : 4*u^2 < H^2 := by
  apply Nat.lt_of_not_ge
  intro le
  have a:=Nat.mul_le_mul_left (2*Q^2) le
  rw [show 2*Q^2*(4*u^2)=8*Q^2*u^2 by grind] at a
  have b:=Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le s a) (show 0 < P^2 by
    have := Nat.pow_pos qp (n:=6)
    by_cases x : P=0
    · rw [x] at strong;omega
    · exact Nat.pow_pos (by omega))
  rw [show P^2*P^2=P^4 by grind,show 8*Q^2*u^2*P^2=8*Q^2*(P^2*u^2) by grind] at b
  have y:=Nat.mul_le_mul_right (P^2*u^2) (show 1 ≤ T by omega)
  rw [Nat.one_mul,←Nat.mul_assoc] at y
  have x:=Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt y t)
    (show 0 < 8*Q^2 by have:=Nat.pow_pos qp (n:=2);omega)
  rw [show 8*Q^2*(2*Q^4)=16*Q^6 by grind] at x
  omega

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
theorem nestedPower (pr : Prime p) (h : ∃ n,H=p^n) (pp : ∃ n,P=p^n)
    (eq : P=H*M) (m : M=H*N)
    (kp : 0 < K) (e : K*M^2+T=2*Q^2)
    (strong : 16*Q^6 ≤ P^4) (hb : P^4 < 4*Q^4*H^4) : N ∣ H := by
  have lt : N < H := by
    apply Nat.lt_of_not_ge
    intro ge
    have t:=Nat.mul_le_mul_left H ge
    rw [←m,←Nat.pow_two] at t
    have u:=Nat.pow_le_pow_left t 2
    rw [show (H^2)^2=H^4 by grind] at u
    have v:=Nat.mul_le_mul_right (M^2) (show 1 ≤ K by omega)
    rw [Nat.one_mul] at v
    have y:=Nat.mul_le_mul_left (4*Q^4) (show H^4 ≤ 2*Q^2 by omega)
    rw [show 4*Q^4*(2*Q^2)=8*Q^6 by grind] at y
    omega
  obtain ⟨i,ei⟩:=pp
  obtain ⟨j,ej⟩:=h
  obtain ⟨k,ek⟩:=primeParts (n:=i) (a:=N) (b:=H*H) pr
    (by rw [←ei,eq,m];grind)
  have q : k ≤ j := by
    apply Nat.le_of_not_gt
    intro g
    have v:=Nat.pow_le_pow_right (show 0 < p from Nat.lt_trans Nat.zero_lt_one pr.1) (Nat.le_of_lt g)
    rw [←ej,←ek] at v
    omega
  rw [ek,ej]
  exact Nat.pow_dvd_pow p q

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
theorem quotient (hh : 0 < H) (e : g*W=H*Q^2) (hg : H ∣ g) : W ∣ Q^2 := by
  obtain ⟨m,em⟩:=hg
  rw [em,Nat.mul_assoc] at e
  exact ⟨m,by rw [Nat.mul_comm];exact (Nat.mul_left_cancel hh e).symm⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
theorem wLower (a : 4 ≤ A) (small : K < H^2)
    (k : K+W^2=H^2*A ∨ K+H^2*A=W^2) :
    H^2*A < 2*W^2 := by
  have h:=Nat.mul_le_mul_left (H^2) a
  rcases k with eq|eq <;> omega

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
/-- The small square contribution K²N² is itself a multiple of N². Combined
with W dividing Q² this forces a second independent product divisor. -/
theorem productDivisor
    (h : H^2 ∣ A) (nh : N ∣ H)
    (co : Nat.Coprime H W) (w : W ∣ Q^2)
    (e : K*(H*N)^2+T=2*Q^2)
    (k : K+W^2=H^2*A ∨ K+H^2*A=W^2)
    (j : K^2*N^2 < T*A) : N^2*W < 2*T*A := by
  have nw := ((Nat.Coprime.coprime_dvd_left nh co).pow_left 2)
  have wh := (co.symm.pow_right 2)
  have a:=Nat.dvd_trans ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr nh) h
  have nA:=Nat.dvd_mul_left_of_dvd a T
  have nJ:=Nat.dvd_mul_left (N^2) (K^2)
  have wT :=Nat.dvd_mul_left_of_dvd (show W ∣ W^2 by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) T
  have wQ:=Nat.dvd_mul_left_of_dvd w (2*K)
  have left : 2*K*Q^2=H^2*(K^2*N^2)+T*K := by
    rw [show 2*K*Q^2=K*(2*Q^2) by grind,←e]
    grind
  rcases k with p|p
  · have t : 2*K*Q^2+T*W^2=H^2*(K^2*N^2+T*A) := by
      rw [left,Nat.add_assoc,←Nat.mul_add,p];grind
    have v:=Nat.dvd_add wQ wT
    rw [t] at v
    have div:=nw.mul_dvd_of_dvd_of_dvd (Nat.dvd_add nJ nA) (wh.dvd_of_dvd_mul_left v)
    have le:=Nat.le_of_dvd (show 0 < K^2*N^2+T*A by omega) div
    rw [Nat.mul_assoc 2]
    omega
  · have t : 2*K*Q^2+H^2*(T*A)=H^2*(K^2*N^2)+T*W^2 := by
      rw [left,←p];grind
    have t' : T*W^2-2*K*Q^2=H^2*(T*A-K^2*N^2) := by
      rw [Nat.mul_sub];omega
    have v:=Nat.dvd_sub wT wQ
    rw [t'] at v
    have div:=nw.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub nA nJ) (wh.dvd_of_dvd_mul_left v)
    have le:=Nat.le_of_dvd (Nat.sub_pos_of_lt j) div
    rw [Nat.mul_assoc 2]
    omega
end Edge

/- Forced -/
namespace Edge
variable {P Q H N L A T W u c : Nat}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
theorem force (hh : 0 < H) (ha : H^2 ≤ A)
    (ep : P=H*(H*N))
    (lb : H^2*A < 2*W^2) (ub : N^2*W < 2*T*A) : P^2 < 3*T*A^2 := by
  have h:=Nat.mul_le_mul_left (N^4) (Nat.le_of_lt lb)
  have t:=strict2 ub
  rw [show (N^2*W)^2=N^4*W^2 by grind,show (2*T*A)^2=4*T^2*A^2 by grind] at t
  have e : N^4*H^2 < 8*T^2*A := by
    apply Nat.lt_of_mul_lt_mul_right (a:=A)
    rw [show N^4*H^2*A=N^4*(H^2*A) by grind,
        show 8*T^2*A*A=2*(4*T^2*A^2) by grind]
    rw [Nat.mul_left_comm (N^4) 2] at h
    exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left t (by decide))
  have r:=Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos hh (n:=6))
  have h6:=Nat.pow_le_pow_left ha 3
  rw [show (H^2)^3=H^6 by grind] at h6
  have y:=Nat.mul_le_mul_left (8*T^2*A) h6
  apply strict (n:=2)
  rw [ep,show ( (H*(H*N))^2 )^2=N^4*H^2*H^6 by grind,
      show (3*T*A^2)^2=9*(T^2*A^4) by grind]
  rw [show 8*T^2*A*A^3=8*(T^2*A^4) by grind] at y
  omega

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
theorem boundA (ap : 0 < A) (up : 0 < u)
    (a : A*c^2 < 2*Q^4) (b : L*Q^4 < u^2*c^4) : L*A^2 < 4*u^2*Q^4 := by
  have t:=strict2 a
  rw [show (A*c^2)^2=A^2*c^4 by grind,show (2*Q^4)^2=4*(Q^4*Q^4) by grind] at t
  have x:=Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos ap (n:=2))
  have y:=Nat.mul_lt_mul_of_pos_left t (Nat.pow_pos up (n:=2))
  rw [show A^2*(L*Q^4)=L*A^2*Q^4 by grind,Nat.mul_left_comm (A^2) (u^2)] at x
  rw [show u^2*(4*(Q^4*Q^4))=4*u^2*Q^4*Q^4 by grind] at y
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans x y)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5500 in
theorem pinResidual (qp : 0 < Q) (ap : 0 < A) (up : 0 < u) (tp : 0 < T)
    (strong : 16*Q^6 ≤ P^4)
    (t : T*P^2 < 2*Q^4) (ts : 2*(T*P^2*u^2) < 3*Q^4)
    (d : L*A^2 < 4*u^2*Q^4) (forced : P^2 < 3*T*A^2)
    (r : P^2 < 4*L*u^2+4*T*Q^2) : False := by
  have small : 8*T*Q^2 < P^2 := by
    have h:=Nat.mul_lt_mul_of_pos_right t (show 0 < 8*Q^2 by have:=Nat.pow_pos qp (n:=2);omega)
    rw [show T*P^2*(8*Q^2)=8*T*Q^2*P^2 by grind,show 2*Q^4*(8*Q^2)=16*Q^6 by grind] at h
    have g:=Nat.lt_of_lt_of_le h strong
    rw [show P^4=P^2*P^2 by grind] at g
    exact Nat.lt_of_mul_lt_mul_right g
  have x:=Nat.mul_lt_mul_of_pos_right (show P^2 < 8*L*u^2 by simp only [Nat.mul_assoc] at r small ⊢;omega) (Nat.pow_pos ap (n:=2))
  have y:=Nat.mul_lt_mul_of_pos_left d (show 0 < 8*u^2 by have:=Nat.pow_pos up (n:=2);omega)
  rw [show 8*L*u^2*A^2=8*u^2*(L*A^2) by grind] at x
  rw [show 8*u^2*(4*u^2*Q^4)=32*u^4*Q^4 by grind] at y
  have z:=Nat.mul_lt_mul_of_pos_left (Nat.lt_trans x y) (show 0 < 3*T by omega)
  have pp : 0 < P^2 := by have:=Nat.pow_pos qp (n:=2);omega
  have j:=Nat.mul_lt_mul_of_pos_left forced pp
  rw [show P^2*P^2=P^4 by grind,show P^2*(3*T*A^2)=3*T*(P^2*A^2) by grind] at j
  rw [show 3*T*(32*u^4*Q^4)=96*T*u^4*Q^4 by grind] at z
  have a:=Nat.mul_lt_mul_of_pos_right (Nat.lt_trans j z) (show 0 < P^4 by have:=Nat.pow_pos qp (n:=6);omega)
  have f:=Nat.mul_le_mul_right (P^2*u^2) (show 1 ≤ T by omega)
  rw [Nat.one_mul,←Nat.mul_assoc] at f
  have ts2 : 2*(P^2*u^2) ≤ 3*Q^4 := by
    have hh := Nat.mul_le_mul_left 2 f
    omega
  have g:=Nat.mul_le_mul (Nat.le_of_lt ts) ts2
  have h:=Nat.mul_le_mul_left (96*Q^4) g
  rw [show 96*Q^4*(2*(T*P^2*u^2)*(2*(P^2*u^2)))=4*(96*T*u^4*Q^4*P^4) by grind,
     show 96*Q^4*(3*Q^4*(3*Q^4))=864*Q^12 by grind] at h
  have a2 := Nat.mul_lt_mul_of_pos_left a (show 0 < 4 by decide)
  rw [show 4*(P^4*P^4)=4*P^8 by grind] at a2
  have p:=Nat.mul_le_mul strong strong
  rw [show 16*Q^6*(16*Q^6)=256*Q^12 by grind,
      show P^4*P^4=P^8 by grind] at p
  omega
end Edge

/- Branches -/
namespace Edge
variable {p P Q b c z H B C Z D K : Nat}

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem comparison {u A W : Nat} (r : Spine p P Q b c z H B C Z D K)
    (up : 0 < u) (eB : b*u=Q^2) (eu : B=H*u)
    (hc : H ≤ c) (ha : H^2 ∣ A) (ap : 0 < A) (amax : A*c^2 < 2*Q^4)
    (wq : W ∣ Q^2) (ak : K+W^2=H^2*A ∨ K+H^2*A=W^2)
    (pd : P^2 ∣ D) (hp : H ∣ P) : False := by
  have zp:=r.zp;have zc:=r.zc;have cb:=r.cb
  have hh : 0 < H := Nat.lt_trans Nat.zero_lt_one r.hp0
  obtain ⟨M,e⟩:=hp
  obtain ⟨T,f⟩:=pd
  rw [Nat.mul_comm] at f
  have d:=r.d
  rw [f] at d
  obtain ⟨L,el⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt (strict2 zc))
  have s : L+z^2=c^2 := by omega
  have t : T*P^2=b^2+L := by omega
  have tp : 0 < T := by
    have u0:=Nat.pow_pos (by omega : 0 < b) (n:=2)
    by_cases nn : T=0
    · rw [nn,Nat.zero_mul] at t;omega
    · omega
  have k:=r.k;have kp:=r.kp
  rw [eu] at k
  have ds:=deltaSmall zp zc r.cC r.zZ (by omega : Z^2 < (H*u)^2+C^2) s
  have le:=Nat.le_of_dvd ap ha
  have a:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (c^2) le) amax
  obtain ⟨dh,h4⟩:=deltaHeight hh up hc zc s a ds
  have ts:=tScale up cb eB d
  obtain ⟨y,x⟩:=sizes tp up ts
  have sharp : 2*(T*P^2*u^2) < 3*Q^4 := by
    have cb2 := strict2 cb
    have zrat := r.zrat
    have bnd : 2*(T*P^2) < 3*b^2 := by omega
    have m := Nat.mul_lt_mul_of_pos_right bnd (Nat.pow_pos up (n:=2))
    rw [show 2*(T*P^2)*u^2=2*(T*P^2*u^2) by grind,
        show 3*b^2*u^2=3*(b*u)^2 by grind,eB,←Nat.pow_mul] at m
    exact m
  have zq:=r.kEq
  rw [f] at zq
  have new:=newEq r.pp hh e zq
  have choice:=powerChoice r.prime r.hp r.edge e
  rcases residue e tp new t eB choice with ⟨N,en,j,h⟩|h
  · have nh:=nestedPower r.prime r.hp r.edge e en kp new r.strong r.hbound
    have qh : Nat.Coprime H Q := by obtain ⟨l,el⟩:=r.hp;rw [el];exact r.cop.pow_left _
    have cw:=Nat.Coprime.coprime_dvd_right wq (qh.pow_right 2)
    have l:=Nat.mul_le_mul_right (P^2) (show 1 ≤ K by omega)
    rw [Nat.one_mul] at l
    have su:=smallU r.qp tp r.strong (Nat.lt_of_le_of_lt l r.kP) ts
    have p:=Nat.mul_lt_mul_of_pos_left (show 4*u^2 < A by omega) tp
    rw [show T*(4*u^2)=4*T*u^2 by grind] at p
    rw [en] at new e
    have ub:=productDivisor ha nh cw wq new ak (Nat.lt_trans j p)
    have sm : K < H^2 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=P^2)
      have f:=Nat.mul_lt_mul_of_pos_right r.base (Nat.pow_pos hh (n:=2))
      rw [Nat.mul_comm (H^2)]
      exact Nat.lt_trans r.kP f
    have a4 : 4 ≤ A := by have := Nat.pow_le_pow_left (show 2 ≤ H from r.hp0) 2;omega
    have lb:=wLower a4 sm ak
    have fce:=force hh le e lb ub
    exact pinResidual r.qp ap up tp r.strong y sharp (boundA ap up amax ds) fce h
  · exact smallResidueM r.qp hh up tp r.strong e ts dh h4 x h

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem smallGapSquares {x y : Nat} (lt : y < x) :
    x^2-y^2=(x+y)*(x-y) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  rw [Nat.add_sub_cancel_left]
  have e : (y+d)^2=y^2+(y+d+y)*d := by grind
  omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem oddPairDiff {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : (x*y)%8=3 ∨ (x*y)%8=5) :
    x^2%16=1 ∧ y^2%16=9 ∨ x^2%16=9 ∧ y^2%16=1 := by
  have table : ∀ a b : Fin 16, a.val % 2 = 1 → b.val % 2 = 1 →
      (a.val*b.val)%8=3 ∨ (a.val*b.val)%8=5 →
      a.val^2%16=1 ∧ b.val^2%16=9 ∨ a.val^2%16=9 ∧ b.val^2%16=1 := by decide +kernel
  have e : (x%16*(y%16))%8 = (x*y)%8 := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd x (by decide : 8∣16),
      Nat.mod_mod_of_dvd y (by decide : 8∣16), ←Nat.mul_mod]
  obtain va := table ⟨x%16,Nat.mod_lt _ (by decide)⟩ ⟨y%16,Nat.mod_lt _ (by decide)⟩
    (by change (x%16)%2=1; rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣16)])
    (by change (y%16)%2=1; rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣16)])
    (by change (x%16*(y%16))%8=3 ∨ (x%16*(y%16))%8=5; rwa [e])
  change (x%16)^2%16=1 ∧ (y%16)^2%16=9 ∨ (x%16)^2%16=9 ∧ (y%16)^2%16=1 at va
  simpa only [← Nat.pow_mod] using va

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem modProduct {x y q m : Nat} (oq : q%2=1) (e : q^2=x*y*m)
    (hm : m=1 ∨ m=3 ∨ m=5) : (x*y)%8=m := by
  have qt : q^2%8=1 := by
    rw [Nat.pow_mod]
    have f : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
    rcases f with f|f|f|f <;> rw [f]
  rw [e,Nat.mul_mod] at qt
  have tab : ∀ a : Fin 8, ∀ b : Fin 8, b.val=1 ∨ b.val=3 ∨ b.val=5 →
      (a.val*b.val)%8=1 → a.val=b.val := by decide +kernel
  have hm8 : m < 8 := by rcases hm with rfl|rfl|rfl <;> decide
  rw [Nat.mod_eq_of_lt hm8] at qt
  exact tab ⟨(x*y)%8,Nat.mod_lt _ (by decide)⟩ ⟨m,hm8⟩ hm qt

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem shortTwoGap {P Q H x y : Nat}
    (qp : 0 < Q) (qo : Q%2=1) (xo : x%2=1) (yo : y%2=1) (yp : 0 < y)
    (xy : y < x) (ratio : x^2 < 2*y^2) (prod : x*y∣Q^2)
    (hp : ∃ n,H=2^n) (upper : H^2 ≤ 2*(x+y))
    (diff : H^2∣x^2-y^2) (hbound : P^4 < 4*Q^4*H^4) :
    P^4 < 16*Q^6 := by
  obtain ⟨m,em⟩:=prod
  have xy0 : 0 < x*y := Nat.mul_pos (by omega) yp
  have m0 : 0 < m := by
    by_cases k : m=0
    · rw [k,Nat.mul_zero] at em
      exact False.elim ((Nat.ne_of_gt (Nat.pow_pos qp)) em)
    · omega
  have mo : m%2=1 := by
    have qo2 : Q^2%2=1 := by rw [Nat.pow_mod,qo]
    rw [em,Nat.mul_mod] at qo2
    by_cases h : m%2=0
    · rw [h,Nat.mul_zero] at qo2; contradiction
    · omega
  by_cases ml : 7 ≤ m
  · have u:=Nat.lt_of_le_of_lt (Nat.pow_le_pow_left upper 2) (Gaps.separated xy ratio)
    rw [←Nat.pow_mul] at u
    change H^4 < 17*(x*y) at u
    have ab:=Nat.mul_lt_mul_of_pos_left u (show 0 < 4*Q^4 by exact Nat.mul_pos (by decide) (Nat.pow_pos qp))
    rw [show 4*Q^4*(17*(x*y))=68*(Q^4*(x*y)) by grind] at ab
    have bound:=Nat.mul_le_mul_left (Q^4*(x*y)) ml
    rw [show (Q^4*(x*y))*m=Q^4*(x*y*m) by grind,←em,show Q^4*Q^2=Q^6 by grind] at bound
    have pos : 0 < Q^6 := Nat.pow_pos qp
    omega
  · obtain hm : m=1 ∨ m=3 ∨ m=5 := by omega
    have mm := modProduct qo em hm
    obtain ⟨n,en⟩ := hp
    by_cases h : m=1
    · have eqxy : (x*y)%4=1 := by
        rw [←Nat.mod_mod_of_dvd (x*y) (by decide : 4∣8),mm,h]
      have same : x%4=y%4 := by
        rw [Nat.mul_mod] at eqxy
        have hx : x%4=1 ∨ x%4=3 := by omega
        have hy : y%4=1 ∨ y%4=3 := by omega
        rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at eqxy ⊢ <;> omega
      have nd : ¬2∣(x+y)/2 := by omega
      have dv := diff
      rw [smallGapSquares xy, show x+y=2*((x+y)/2) by omega,Nat.mul_right_comm 2,en,←Nat.pow_mul] at dv
      have two : Prime 2 := by
        refine ⟨by decide,?_⟩
        intro a b d
        rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod] at d
        by_cases ha : a%2=0
        · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
        · have ha1 : a%2=1 := by omega
          rw [ha1,Nat.one_mul,Nat.mod_mod] at d
          exact Or.inr (Nat.dvd_of_mod_eq_zero d)
      have dv' := transfer two nd (n*2) dv
      rw [Nat.pow_mul,←en] at dv'
      have hle := Nat.le_of_dvd (show 0 < 2*(x-y) by omega) dv'
      have rr : 2*x < 3*y := by
        apply Nat.lt_of_not_ge
        intro h
        have v := Nat.pow_le_pow_left h 2
        rw [Nat.mul_pow,Nat.mul_pow 2] at v
        omega
      have be := Nat.pow_le_pow_left hle 2
      rw [←Nat.pow_mul] at be
      change H^4 ≤ (2*(x-y))^2 at be
      have lt := strict2 (show 2*(x-y) < y by omega)
      have mul := Nat.mul_le_mul_right y (show y ≤ x by omega)
      rw [←Nat.pow_two] at mul
      rw [h,Nat.mul_one] at em
      have z := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt be (Nat.lt_of_lt_of_le lt mul))
        (show 0 < 4*Q^4 by exact Nat.mul_pos (by decide) (Nat.pow_pos qp))
      rw [←em, show 4*Q^4*Q^2=4*Q^6 by grind] at z
      omega
    · have mm' : (x*y)%8=3 ∨ (x*y)%8=5 := by omega
      obtain d := oddPairDiff xo yo mm'
      have h4 : H ≤ 2 := by
        by_cases ne : n ≤ 1
        · rw [en]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) ne
        · have p16 : 16 ∣ H^2 := by
            rw [en,←Nat.pow_mul]
            exact Nat.pow_dvd_pow 2 (by omega : 4 ≤ n*2)
          have dv := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans p16 diff)
          have es : x^2-y^2+y^2=x^2 := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_of_lt xy) 2)
          have r := congrArg (fun n : Nat => n%16) es
          change (x^2-y^2+y^2)%16=x^2%16 at r
          rw [Nat.add_mod,dv,Nat.zero_add,Nat.mod_mod] at r
          omega
      have q3 : 3 ≤ Q := by
        have le := Nat.le_of_dvd (Nat.pow_pos qp (n:=2)) (show x*y∣Q^2 from ⟨m,em⟩)
        have tt := Nat.mul_le_mul_left (x*y) m0
        rw [Nat.mul_one,←em] at tt
        by_cases e : Q=1
        · rw [e] at le
          have := Nat.mul_le_mul_left x (show 1 ≤ y by omega)
          omega
        · omega
      have hp4 := Nat.pow_le_pow_left h4 4
      have lm := Nat.mul_le_mul_left (4*Q^4) hp4
      have cm := Nat.pow_le_pow_left q3 2
      have v := Nat.mul_le_mul_left (16*Q^4) cm
      rw [show 16*Q^4*Q^2=16*Q^6 by grind] at v
      omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem exB (r : Spine p P Q b c z H B C Z D K)
    (hb : H ∣ b) (dc : c ∣ Q^2) (dz : z ∣ Q^2) : False := by
  have zc:=r.zc; have zp:=r.zp; have cb:=r.cb; have hh : 0 < H := Nat.lt_trans Nat.zero_lt_one r.hp0
  obtain ⟨L,l,el,lh,ld,alt⟩:=r.vals
  have cl : Nat.Coprime L Q := by rw [el];exact r.cop.pow_left _
  obtain ⟨U,eC,eu,up,du⟩ := comp (by omega : 0 < c) r.qp r.cC dc
  obtain ⟨V,eZ,ev,_,dv⟩ := comp zp r.qp r.zZ dz
  have uv := complt (eZ.trans eC.symm) zc up
  have rat := inverseRatio (eZ.trans eC.symm) zp up r.zrat
  have x := Nat.dvd_sub ld ((Nat.pow_dvd_pow_iff (by decide:2≠0)).mpr (Nat.dvd_trans lh hb))
  rw [show D-b^2=c^2-z^2 by have := r.d; omega] at x
  have dvl := swapMinus cl eC eZ x
  have sm := smallComp hh r.bB (Nat.le_of_dvd (by omega : 0 < b) hb)
  have k := r.k; have kp:=r.kp
  rw [eu,ev] at k
  have ne:=minusElim r.qp hh r.strong sm dvl uv (by omega)
  obtain ⟨lH,_⟩:=alt.resolve_right ne
  rw [lH] at dvl
  obtain ⟨x,y,yp,xy,ratio,prod,upper,diff,dx,dy⟩:=normalizePair r.prime r.cop r.hp up uv rat dv du dvl
  have old := r.large
  by_cases p2 : p=2
  · subst p
    have qo : Q%2=1 := by
      have n := nodvd r.prime r.cop (show Q∣Q^2 by simpa only [Nat.pow_two] using Nat.dvd_mul_right Q Q)
      omega
    have xo : x%2=1 := by have := nodvd r.prime r.cop dx; omega
    have yo : y%2=1 := by have := nodvd r.prime r.cop dy; omega
    have bnd := shortTwoGap r.qp qo xo yo yp xy ratio prod r.hp upper diff r.hbound
    exact (Nat.not_lt_of_ge (by simpa [threshold] using old)) bnd
  · have nd2 : ¬p∣2 := by
      intro d
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      have := r.prime.1
      omega
    obtain ⟨n,en⟩ := r.hp
    have dd := diff
    rw [en] at dd
    have near : H^2 ≤ x+y := by
      have aux {v : Nat} (dv : (p^n)^2 ∣ 2*v) (vp : 0 < v) : H^2 ≤ v := by
        rw [Nat.mul_comm 2 v,←Nat.pow_mul] at dv
        have d := transfer r.prime nd2 (n*2) dv
        rw [Nat.pow_mul,←en] at d
        exact Nat.le_of_dvd vp d
      rcases split r.prime xy (nodvd r.prime r.cop dy) dd with h|h
      · exact aux h (by omega)
      · have := aux h (by omega : 0 < x-y)
        omega
    have sep := Gaps.separated xy ratio
    rw [show (2*(x+y))^2=4*(x+y)^2 by grind] at sep
    have bnd := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left near 2)) sep
    have u := Nat.mul_le_mul_left (Q^4) (Nat.le_of_lt bnd)
    have cm := Nat.mul_le_mul_left (17*Q^4) (Nat.le_of_dvd (Nat.pow_pos r.qp) prod)
    rw [show Q^4*(4*(H^2)^2)=4*Q^4*H^4 by grind,
      show Q^4*(17*(x*y))=17*Q^4*(x*y) by grind] at u
    rw [show 17*Q^4*Q^2=17*Q^6 by grind] at cm
    have l := r.hbound
    simp only [threshold,if_neg p2] at old
    omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem exC (r : Spine p P Q b c z H B C Z D K)
    (db : b ∣ Q^2) (hc : H ∣ c) (dz : z ∣ Q^2) : False := by
  have zc:=r.zc; have zp:=r.zp; have cb:=r.cb; have hh : 0 < H := Nat.lt_trans Nat.zero_lt_one r.hp0
  obtain ⟨L,l,el,lh,ld,alt⟩:=r.vals
  have cl : Nat.Coprime L Q := by rw [el];exact r.cop.pow_left _
  obtain ⟨U,eB,eu,up,du⟩ := comp (by omega : 0 < b) r.qp r.bB db
  obtain ⟨V,eZ,ev,vp,dv⟩ := comp zp r.qp r.zZ dz
  have uv := complt (eZ.trans eB.symm) (by omega : z < b) up
  have x := Nat.dvd_sub ld ((Nat.pow_dvd_pow_iff (by decide:2≠0)).mpr (Nat.dvd_trans lh hc))
  rw [show D-c^2=b^2-z^2 by have := r.d; omega] at x
  have dvl := swapMinus cl eB eZ x
  have ch := Nat.le_of_dvd (by omega : 0 < c) hc
  have sm := smallComp hh r.cC ch
  have k := r.k; have kp:=r.kp
  rw [eu,ev] at k
  have ne:=minusElim r.qp hh r.strong sm dvl uv (by omega)
  obtain ⟨lH,pD,hp⟩:=alt.resolve_right ne
  rw [lH] at dvl
  have gt:=strict2 uv
  have hlt : V^2-U^2 < V^2 := by have := Nat.pow_pos up (n:=2);omega
  have a:=Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega : 0 < c) (n:=2))
  have w:=Nat.mul_lt_mul_of_pos_left r.zrat (Nat.pow_pos vp (n:=2))
  rw [show V^2*(2*z^2)=2*(z*V)^2 by grind,eZ,←Nat.pow_mul] at w
  have ak : K+H^2*(V^2-U^2)=C^2 := by
    rw [Nat.mul_sub,←Nat.mul_pow,←Nat.mul_pow]
    have :=strict2 (Nat.mul_lt_mul_of_pos_left uv hh)
    omega
  exact comparison r up eB eu ch dvl (Nat.sub_pos_of_lt gt) (Nat.lt_trans a w)
    (quotient hh r.cC hc) (Or.inr ak) pD hp

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem exZ (r : Spine p P Q b c z H B C Z D K)
    (db : b ∣ Q^2) (dc : c ∣ Q^2) (hz : H ∣ z) : False := by
  have zc:=r.zc; have zp:=r.zp; have cb:=r.cb; have hh : 0 < H := Nat.lt_trans Nat.zero_lt_one r.hp0
  obtain ⟨L,l,el,lh,ld,alt⟩:=r.vals
  have cl : Nat.Coprime L Q := by rw [el];exact r.cop.pow_left _
  obtain ⟨U,eB,eu,up,_⟩ := comp (by omega : 0 < b) r.qp r.bB db
  obtain ⟨V,eC,ev,vp,_⟩ := comp (by omega : 0 < c) r.qp r.cC dc
  have uv := complt (eC.trans eB.symm) cb up
  have x := Nat.dvd_add ld ((Nat.pow_dvd_pow_iff (by decide:2≠0)).mpr (Nat.dvd_trans lh hz))
  rw [r.d] at x
  have dvl := swapPlus cl eB eC x
  have zh := Nat.le_of_dvd zp hz
  have sm := smallComp hh r.zZ zh
  have hu : H*U < Z := by
    rw [←eu]
    exact complt (r.zZ.trans r.bB.symm) (by omega) (by rw [eu];exact Nat.mul_pos hh up)
  have hv : H*V < Z := by
    rw [←ev]
    exact complt (r.zZ.trans r.cC.symm) zc (by rw [ev];exact Nat.mul_pos hh vp)
  have ne:=plusElim r.qp r.strong sm dvl vp hu hv
  obtain ⟨lH,pD,hp⟩:=alt.resolve_right ne
  rw [lH] at dvl
  have gt:=strict2 uv
  have hlt : U^2+V^2 < 2*V^2 := by omega
  have a:=Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega : 0 < c) (n:=2))
  rw [show 2*V^2*c^2=2*(c*V)^2 by grind,eC,←Nat.pow_mul] at a
  have ak : K+Z^2=H^2*(U^2+V^2) := by
    rw [r.k,eu,ev,Nat.mul_pow,Nat.mul_pow,Nat.mul_add]
  exact comparison r up eB eu (by omega) dvl (by omega) a
    (quotient hh r.zZ hz) (Or.inl ak) pD hp
end Edge

/- Build -/
namespace Edge
variable {p i P Q H b c z u v w B C Z D K : Nat}

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem baseBound (qp : 0 < Q) (large : 16*Q^6 ≤ P^4) :
    2*Q^2 < P^2 := by
  have := longSquare large
  have := Nat.pow_pos qp (n:=2)
  have := Nat.pow_le_pow_right qp (by decide : 2 ≤ 3)
  omega

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem gapSmall (bp : 0 < b) (up : 0 < u) (eb : b*(b+u)=P^2*Q^2) :
    b^2 < P^2*Q^2 := by
  rw [←eb,Nat.pow_two]
  exact Nat.mul_lt_mul_of_pos_left (by omega) bp

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem ordinary (pr : Prime p) (ep : P=p^i) (base : 2*Q^2 < P^2)
    (bp : 0 < b) (up : 0 < u) (eb : b*(b+u)=P^2*Q^2)
    (nd : ¬p ∣ u) : b ∣ Q^2 := by
  have pp : 0 < P^2 := by omega
  have pw : p^(i*2)=P^2 := by rw [Nat.pow_mul,←ep]
  have dv : p^(i*2) ∣ b*(b+u) := by rw [pw,eb];exact Nat.dvd_mul_right _ _
  by_cases h : p ∣ b
  · have n : ¬p ∣ b+u := fun d => nd ((Nat.dvd_add_right h).mp d)
    have t:=transfer pr n _ dv
    rw [pw] at t
    have le:=Nat.le_of_dvd bp t
    have g:=gapSmall bp up eb
    have L:=Nat.pow_le_pow_left le 2
    rw [Nat.pow_two (P^2)] at L
    have R:=Nat.mul_lt_mul_of_pos_left (by omega : Q^2 < P^2) pp
    omega
  · rw [Nat.mul_comm b (b+u)] at dv
    have t:=transfer pr h _ dv
    rw [pw] at t
    obtain ⟨m,e⟩:=t
    exact ⟨m, Nat.mul_left_cancel pp (by rw [←eb,e,Nat.mul_left_comm])⟩

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem pair (pr : Prime p) (pyth : u^2+v^2=w^2) (prim : ¬(p ∣ u ∧ p ∣ v)) :
    ((¬p ∣ v) ∧ (¬p ∣ w)) ∨ ((¬p ∣ u) ∧ (¬p ∣ w)) ∨ ((¬p ∣ u) ∧ (¬p ∣ v)) := by
  have sq : ∀ a : Nat, p ∣ a → p ∣ a^2 := by
    intro a h;rw [Nat.pow_two];exact Nat.dvd_mul_right_of_dvd h _
  have unsq : ∀ a : Nat, p ∣ a^2 → p ∣ a := by
    intro a h;rw [Nat.pow_two] at h;exact (pr.2 _ _ h).elim id id
  by_cases du : p ∣ u
  · refine Or.inl ⟨fun dv => prim ⟨du,dv⟩,?_⟩
    intro dw;have t:=sq w dw;rw [←pyth] at t
    exact prim ⟨du,unsq v ((Nat.dvd_add_right (sq u du)).mp t)⟩
  by_cases dv : p ∣ v
  · refine Or.inr (Or.inl ⟨du,?_⟩)
    intro dw;have t:=sq w dw;rw [←pyth] at t
    exact du (unsq u ((Nat.dvd_add_left (sq v dv)).mp t))
  exact Or.inr (Or.inr ⟨du,dv⟩)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem exceptionPart (pr : Prime p) (ep : P=p^i) (bp : 0 < b) (eb : b*(b+u)=P^2*Q^2) :
    ∃ F j, 0 < F ∧ F=p^j ∧ F ∣ P^2 ∧ F ∣ b ∧ b ∣ F*Q^2 := by
  let F:=Nat.gcd (P^2) b
  have pd : F ∣ P^2 := Nat.gcd_dvd_left _ _
  obtain ⟨k,h⟩:=pd
  obtain ⟨j,t⟩:=primeParts (n:=i*2) (b:=k) (a:=F) pr (by rw [Nat.pow_mul,←ep,h])
  refine ⟨F,j,Nat.gcd_pos_of_pos_right _ bp,t,⟨k,h⟩,Nat.gcd_dvd_right _ _,?_⟩
  dsimp [F]
  rw [←Nat.gcd_mul_right]
  exact Nat.dvd_gcd ⟨b+u,eb.symm⟩ (Nat.dvd_mul_right _ _)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem scaleSq (bp : 0 < b) (eb : b*(b+u)=P^2*Q^2) (eB : b*B=H*Q^2) :
    H^2*b^2+B^2*P^4=2*P^2*Q^2*H^2+H^2*u^2 := by
  have e : (b+u)*H=B*P^2 := by
    apply Nat.mul_left_cancel bp
    rw [←Nat.mul_assoc,eb,←Nat.mul_assoc b B,eB];grind
  calc
    _ = H^2*b^2+(B*P^2)^2 := by grind
    _ = 2*(b*(b+u))*H^2 + H^2*u^2 := by rw [←e];grind
    _ = _ := by rw [eb];grind

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem link (eb : H^2*b^2+B^2*P^4=2*P^2*Q^2*H^2+H^2*u^2)
    (ec : H^2*c^2+C^2*P^4=2*P^2*Q^2*H^2+H^2*v^2)
    (ez : H^2*z^2+Z^2*P^4=2*P^2*Q^2*H^2+H^2*w^2)
    (pyth : u^2+v^2=w^2) (ed : D+z^2=b^2+c^2) :
    (B^2+C^2)*P^4+H^2*D=Z^2*P^4+2*P^2*Q^2*H^2 := by
  have ee:=congrArg (fun x => H^2*x) ed
  have py:=congrArg (fun x => H^2*x) pyth
  change H^2*(D+z^2)=H^2*(b^2+c^2) at ee
  change H^2*(u^2+v^2)=H^2*w^2 at py
  rw [Nat.mul_add,Nat.mul_add] at ee
  rw [Nat.mul_add] at py
  rw [Nat.add_mul]
  omega

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem deriveK (pp : 0 < P) (hh : 0 < H)
    (dp : 0 < D) (ds : D < 2*(P^2*Q^2))
    (eq : (B^2+C^2)*P^4+H^2*D=Z^2*P^4+2*P^2*Q^2*H^2) :
    ∃ k, k+Z^2=B^2+C^2 ∧ 0 < k ∧ k*P^2 < 2*Q^2*H^2 ∧
      k*P^4+H^2*D=2*P^2*Q^2*H^2 := by
  have lt:=Nat.mul_lt_mul_of_pos_left ds (Nat.pow_pos hh (n:=2))
  rw [show H^2*(2*(P^2*Q^2))=2*P^2*Q^2*H^2 by grind] at lt
  have ltZ : Z^2 < B^2+C^2 := Nat.lt_of_mul_lt_mul_right (a:=P^4) (by omega)
  obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt ltZ)
  rw [ek,Nat.add_mul] at eq
  have e : k*P^4+H^2*D=2*P^2*Q^2*H^2 := by omega
  refine ⟨k,by omega,by omega,?_,e⟩
  have := Nat.mul_pos (Nat.pow_pos hh (n:=2)) dp
  apply (Nat.mul_lt_mul_right (Nat.pow_pos pp (n:=2))).mp
  rw [show k*P^2*P^2=k*P^4 by grind,show 2*Q^2*H^2*P^2=2*P^2*Q^2*H^2 by grind]
  omega

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem deriveH (kp : 0 < K) (kP : K*P^2 < 2*Q^2*H^2)
    (base : 2*Q^2 < P^2) : P^4 < 4*Q^4*H^4 ∧ 1 < H := by
  have t:= Nat.mul_le_mul_right (P^2) (show 1 ≤ K by omega)
  rw [Nat.one_mul] at t
  have s:=strict2 (Nat.lt_of_le_of_lt t kP)
  rw [show (P^2)^2=P^4 by grind,show (2*Q^2*H^2)^2=4*Q^4*H^4 by grind] at s
  refine ⟨s,?_⟩
  apply Nat.lt_of_not_ge
  intro h
  have u:=Nat.mul_le_mul_left (2*Q^2) (Nat.pow_le_pow_left h 2)
  rw [Nat.one_pow,Nat.mul_one] at u
  omega

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem makeSpine {j : Nat} (pr : Prime p) (cp : Nat.Coprime p Q) (ep : P=p^i)
    (pp : 0 < P) (qp : 0 < Q) (hh : 0 < H) (eh : H=p^j) (hd : H ∣ P^2)
    (zp : 0 < z) (zc : z < c) (cb : c < b) (rt : c^2 < 2*z^2)
    (up : 0 < u) (eb : b*(b+u)=P^2*Q^2) (ec : c*(c+v)=P^2*Q^2) (ez : z*(z+w)=P^2*Q^2)
    (pyth : u^2+v^2=w^2)
    (db : b ∣ H*Q^2) (dc : c ∣ H*Q^2) (dz : z ∣ H*Q^2)
    (large : threshold p*Q^6 ≤ P^4) (base : 2*Q^2 < P^2) :
    ∃ B C Z D K, Spine p P Q b c z H B C Z D K := by
  obtain ⟨B,eB⟩:=db
  obtain ⟨C,eC⟩:=dc
  obtain ⟨Z,eZ⟩:=dz
  let D:=b^2+c^2-z^2
  have := strict2 zc;have:=strict2 cb
  have bsmall:=gapSmall (by omega) up eb
  have dp : 0 < D := by dsimp [D];omega
  have ed : D+z^2=b^2+c^2 := by dsimp [D];omega
  have ds : D < 2*(P^2*Q^2) := by omega
  have eq := link (scaleSq (by omega) eb eB.symm) (scaleSq (by omega) ec eC.symm)
    (scaleSq zp ez eZ.symm) pyth ed
  obtain ⟨K,ek,kp,kP,t⟩:=deriveK pp hh dp ds eq
  obtain ⟨g,h1⟩:=deriveH kp kP base
  exact ⟨B,C,Z,D,K,pr,cp,⟨j,eh⟩,pp,qp,h1,zp,zc,cb,rt,eB.symm,eC.symm,eZ.symm,
    ed,ek,kp,kP,large,Nat.le_trans (Nat.mul_le_mul_right (Q^6) (threshold_ge p)) large,base,g,⟨i,ep⟩,t,valuation pr ep eh hd t⟩

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
theorem gapTheorem (pr : Prime p) (cp : Nat.Coprime p Q) (ep : P=p^i)
    (pp : 1 < P) (qp : 0 < Q)
    (zp : 0 < z) (zc : z < c) (cb : c < b) (rt : c^2 < 2*z^2)
    (up : 0 < u) (vp : 0 < v) (wp : 0 < w)
    (eb : b*(b+u)=P^2*Q^2) (ec : c*(c+v)=P^2*Q^2) (ez : z*(z+w)=P^2*Q^2)
    (pyth : u^2+v^2=w^2) (prim : ¬(p ∣ u ∧ p ∣ v)) :
    P^4 < threshold p*Q^6 := by
  apply Nat.lt_of_not_ge
  intro large
  have base:=baseBound qp (Nat.le_trans (Nat.mul_le_mul_right (Q^6) (threshold_ge p)) large)
  have op:=ordinary pr ep base (by omega) up eb
  have oq:=ordinary pr ep base (by omega) vp ec
  have ot:=ordinary pr ep base zp wp ez
  rcases pair pr pyth prim with ⟨nx,ny⟩|⟨nx,ny⟩|⟨nx,ny⟩
  · obtain ⟨F,j,fp,ef,fd,fb,fe⟩:=exceptionPart pr ep (by omega) eb
    have dc:=oq nx;have dz:=ot ny
    obtain ⟨_,_,_,_,_,r⟩:=makeSpine pr cp ep (by omega) qp fp ef fd zp zc cb rt up eb ec ez pyth
      fe (Nat.dvd_mul_left_of_dvd dc F) (Nat.dvd_mul_left_of_dvd dz F) large base
    exact exB r fb dc dz
  · obtain ⟨F,j,fp,ef,fd,fc,fe⟩:=exceptionPart pr ep (by omega) ec
    have db:=op nx;have dz:=ot ny
    obtain ⟨_,_,_,_,_,r⟩:=makeSpine pr cp ep (by omega) qp fp ef fd zp zc cb rt up eb ec ez pyth
      (Nat.dvd_mul_left_of_dvd db F) fe (Nat.dvd_mul_left_of_dvd dz F) large base
    exact exC r db fc dz
  · obtain ⟨F,j,fp,ef,fd,fz,fe⟩:=exceptionPart pr ep zp ez
    have db:=op nx;have dc:=oq ny
    obtain ⟨_,_,_,_,_,r⟩:=makeSpine pr cp ep (by omega) qp fp ef fd zp zc cb rt up eb ec ez pyth
      (Nat.dvd_mul_left_of_dvd db F) (Nat.dvd_mul_left_of_dvd dc F) fe large base
    exact exZ r db dc fz
end Edge

/- Geometry -/
namespace Edge
variable {a b c x y z R P Q p i u v w d e t h : Nat}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem sqmod (n : Nat) : n^2%2=n%2 := by
  rw [Nat.pow_mod]
  rcases (show n%2=0 ∨ n%2=1 by omega) with f|f <;> rw [f]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem gapEven (ap : 0 < a) (ax : a=2*(P*Q))
    (eq : a^2+t^2=h^2) : ∃ d, 0 < d ∧ d*(d+t)=P^2*Q^2 := by
  have a2:=Nat.pow_pos ap (n:=2)
  have lt:=strict (by omega : t^2 < h^2)
  have hh : h%2=t%2 := by
    rw [←sqmod h,←sqmod t,←eq,Nat.add_mod,sqmod a]
    omega
  let d:=(h-t)/2
  have pos : 0 < d := by dsimp [d];omega
  have e : h=t+2*d := by dsimp [d];omega
  refine ⟨d,pos,?_⟩
  rw [ax,e] at eq
  have f : t^2+4*(d*(d+t))=t^2+4*(P^2*Q^2) := by
    rw [show t^2+4*(d*(d+t))=(t+2*d)^2 by grind,←eq];grind
  omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem gapOdd (ap : 0 < a) (ax : a=P*Q)
    (eq : a^2+t^2=h^2) : ∃ d, 0 < d ∧ d*(d+2*t)=P^2*Q^2 := by
  have a2:=Nat.pow_pos ap (n:=2)
  have lt:=strict (by omega : t^2 < h^2)
  obtain ⟨d,e⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  refine ⟨d,by omega,?_⟩
  rw [ax,e] at eq
  have f : t^2+d*(d+2*t)=t^2+P^2*Q^2 := by
    rw [show t^2+d*(d+2*t)=(t+d)^2 by grind,←eq];grind
  omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem gapLt (uv : u < v) (dp : 0 < d) (eq : d*(d+u)=e*(e+v)) : e < d := by
  apply Nat.lt_of_not_ge
  intro le
  have a : d*(d+u) < d*(e+v) := Nat.mul_lt_mul_of_pos_left (by omega) dp
  have b:=Nat.mul_le_mul_right (e+v) le
  omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem gapRatio (uv : u < v) (vp : 0 < v) (py : u^2+v^2=w^2)
    (ed : e < d) (eq : d*(d+v)=e*(e+w)) :
    d^2 < 2*e^2 := by
  have ld:=strict2 ed
  rw [Nat.mul_add,Nat.mul_add,←Nat.pow_two,←Nat.pow_two] at eq
  have a:=strict2 (by omega : d*v < e*w)
  rw [Nat.mul_pow,Nat.mul_pow] at a
  have b:=Nat.mul_le_mul_left (e^2) (show w^2 ≤ 2*v^2 by have:=strict2 uv;omega)
  rw [show e^2*(2*v^2)=2*e^2*v^2 by grind] at b
  exact (Nat.mul_lt_mul_right (Nat.pow_pos vp (n:=2))).mp (Nat.lt_of_lt_of_le a b)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem rationalSquare {A X Y : Nat} (hy : 0 < Y) (eq : X^2=Y^2*A) :
    ∃ a, A=a^2 := by
  let d:= Nat.gcd Y X
  let x:=X/d
  let y:=Y/d
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hy
  have dx : d*x=X := Nat.mul_div_cancel' (Nat.gcd_dvd_right Y X)
  have dy : d*y=Y := Nat.mul_div_cancel' (Nat.gcd_dvd_left Y X)
  have cp : Nat.Coprime y x := Nat.gcd_div_gcd_div_gcd_of_pos_left hy
  have e : x^2 = y^2*A := by
    apply Nat.mul_left_cancel (Nat.pow_pos dp (n:=2))
    rw [← Nat.mul_pow,dx,← Nat.mul_assoc,← Nat.mul_pow,dy,eq]
  have dv : y^2 ∣ x^2 := ⟨A,e⟩
  have one := ((cp.pow_left 2).pow_right 2).gcd_eq_one
  rw [Nat.gcd_eq_left dv] at one
  rw [one,Nat.one_mul] at e
  exact ⟨x,e.symm⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem unequal (bp : 0 < b) (py : b^2+c^2=z^2) : b≠c := by
  intro e
  subst c
  obtain ⟨k,hk⟩:=rationalSquare bp (show z^2=b^2*2 by omega)
  have h : k < 2 := strict (n:=2) (by omega)
  rcases (show k=0 ∨ k=1 by omega) with f|f <;> rw [f] at hk <;> omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem scaled (pr : Prime p) (cp : Nat.Coprime p Q) (ep : P=p^i)
    (pp : 1 < P) (qp : 0 < Q)
    (up : 0 < u) (uv : u < v)
    (eb : ∃ b, 0 < b ∧ b*(b+u)=P^2*Q^2)
    (ec : ∃ c, 0 < c ∧ c*(c+v)=P^2*Q^2)
    (ez : ∃ z, 0 < z ∧ z*(z+w)=P^2*Q^2)
    (py : u^2+v^2=w^2) (prim : ¬(p ∣ u ∧ p ∣ v)) : P^4 < threshold p*Q^6 := by
  have u2:=Nat.pow_pos up (n:=2)
  have vw:=strict (show v^2 < w^2 by omega)
  obtain ⟨b,bp,eb⟩:=eb
  obtain ⟨c,cc,ec⟩:=ec
  obtain ⟨z,zp,ez⟩:=ez
  have cb:=gapLt uv bp (eb.trans ec.symm)
  have zc:=gapLt vw cc (ec.trans ez.symm)
  have vp : 0 < v := by omega
  have rt:=gapRatio uv vp py zc (ec.trans ez.symm)
  exact gapTheorem pr cp ep pp qp zp zc cb rt up vp (by omega) eb ec ez py prim

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem ordered (pr : Prime p) (cp : Nat.Coprime p Q) (ep : P=p^i)
    (pp : 1 < P) (qp : 0 < Q) (ap : 0 < a) (bp : 0 < b) (bc : b < c)
    (eb : a^2+b^2=x^2) (ec : a^2+c^2=y^2)
    (py : b^2+c^2=z^2) (er : a^2+z^2=R^2)
    (prim : ¬(p ∣ b ∧ p ∣ c)) (fac : a/(Nat.gcd 2 a)=P*Q) : P^4 < threshold p*Q^6 := by
  rw [Nat.gcd_rec] at fac
  by_cases h : a%2=0
  · rw [h] at fac
    change a/2=P*Q at fac
    have ax : a=2*(P*Q) := by omega
    exact scaled pr cp ep pp qp bp bc (gapEven ap ax eb) (gapEven ap ax ec) (gapEven ap ax er) py prim
  · rw [show a%2=1 by omega] at fac
    change a/1=P*Q at fac
    have ax : a=P*Q := by omega
    have p1:=pr.1
    have pd : p ∣ P := by
      have ii : 1 ≤ i := by
        by_cases q : i=0
        · rw [ep,q,Nat.pow_zero] at pp;omega
        · omega
      rw [ep]
      simpa only [Nat.pow_one] using Nat.pow_dvd_pow p ii
    have notwo : ¬p ∣ 2 := by
      intro dd
      have m:=Nat.le_of_dvd (by decide:0 < 2) dd
      have dp : p ∣ a := by rw [ax];exact Nat.dvd_mul_right_of_dvd pd _
      rw [show p=2 by omega] at dp
      omega
    have prim2 : ¬(p ∣ 2*b ∧ p ∣ 2*c) :=
      fun ⟨db,dc⟩ => prim ⟨(pr.2 _ _ db).resolve_left notwo,(pr.2 _ _ dc).resolve_left notwo⟩
    have py2 : (2*b)^2+(2*c)^2=(2*z)^2 := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add,py]
    exact scaled pr cp ep pp qp (by omega : 0 < 2*b) (by omega : 2*b < 2*c)
      (gapOdd ap ax eb) (gapOdd ap ax ec) (gapOdd ap ax er) py2 prim2
end Edge

/- Cuboid -/
namespace Edge
variable {a b c x y z R p i Q : Nat}

set_option maxHeartbeats 1500000 in
/-- A formulation of primality by divisors alone suffices. -/
theorem primeIntro (h : 1 < p) (hp : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) : Prime p := by
  refine ⟨h,?_⟩
  intro m n dv
  rcases hp (p.gcd m) (Nat.gcd_dvd_left _ _) with one|f
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr one).dvd_of_dvd_mul_left dv)
  · have d:=Nat.gcd_dvd_right p m
    rw [f] at d
    exact Or.inl d

set_option maxHeartbeats 1500000 in
theorem coprimeIntro (pr : Prime p) (nd : ¬p ∣ Q) : Nat.Coprime p Q := by
  let d := Nat.gcd p Q
  have a : d ∣ p := Nat.gcd_dvd_left _ _
  have b : d ∣ Q := Nat.gcd_dvd_right _ _
  obtain ⟨k,e⟩:=a
  have pk:=(pr.2 d k ⟨1,by rw [←e,Nat.mul_one]⟩).resolve_left (fun dp => nd (Nat.dvd_trans dp b))
  have p1:=pr.1
  obtain ⟨m,f⟩:=pk
  rw [f,Nat.mul_left_comm] at e
  have dm:=Nat.mul_left_cancel (by omega : 0 < p) (show p*(d*m)=p*1 by rw [Nat.mul_one];exact e.symm)
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ⟨m,dm.symm⟩)

set_option maxHeartbeats 1500000 in
theorem primeDivEdge (ip : 0 < i) (fac : a/(Nat.gcd 2 a)=p^i*Q) : p ∣ a := by
  have pd : p ∣ p^i := by simpa only [Nat.pow_one] using Nat.pow_dvd_pow p (show 1 ≤ i by omega)
  have t:=Nat.dvd_mul_right_of_dvd pd Q
  rw [←fac] at t
  exact Nat.dvd_trans t ⟨Nat.gcd 2 a,(Nat.div_mul_cancel (Nat.gcd_dvd_right 2 a)).symm⟩

set_option maxHeartbeats 1500000 in
/-- For a primitive perfect cuboid and an exact positive prime power in
    a/gcd(2,a), its complementary factor cannot be too small. -/
theorem cuboid (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ab : a^2+b^2=x^2) (ac : a^2+c^2=y^2) (bc : b^2+c^2=z^2)
    (abc : a^2+b^2+c^2=R^2) (prim : Nat.gcd (Nat.gcd a b) c=1)
    (pr : Prime p) (ip : 0 < i) (fac : a/(Nat.gcd 2 a)=p^i*Q) (nd : ¬p ∣ Q) :
    (p^i)^4 < threshold p*Q^6 ∧ (p^i)^10 < threshold p*(a/(Nat.gcd 2 a))^6 := by
  have pd := primeDivEdge ip fac
  have pn:=pr.1
  have co := coprimeIntro pr nd
  have qp : 0 < Q := by
    by_cases h : Q=0
    · rw [h] at nd; exact False.elim (nd (Nat.dvd_zero _))
    · omega
  have pp : 1 < p^i := Nat.one_lt_pow (by omega) pn
  have pm : ¬(p ∣ b ∧ p ∣ c) := by
    rintro ⟨db,dc⟩
    have d:=Nat.dvd_gcd (Nat.dvd_gcd pd db) dc
    rw [prim] at d
    have := Nat.dvd_one.mp d;omega
  have er : a^2+z^2=R^2 := by rw [←bc,←Nat.add_assoc,abc]
  have lt : (p^i)^4 < threshold p*Q^6 := by
    have ne:=unequal bp bc
    by_cases h : b < c
    · exact ordered pr co rfl pp qp ap bp h ab ac bc er pm fac
    · exact ordered pr co rfl pp qp ap cp (by omega) ac ab (by rw [Nat.add_comm,bc]) er
        (fun ⟨dc,db⟩ => pm ⟨db,dc⟩) fac
  refine ⟨lt,?_⟩
  rw [fac,Nat.mul_pow,show (p^i)^10=(p^i)^6*(p^i)^4 by rw [←Nat.pow_add],
      Nat.mul_left_comm (threshold p)]
  exact Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (by omega : 0 < p^i))

set_option maxHeartbeats 1500000 in
/-- Version with no auxiliary predicates or definitions. -/
theorem perfect_cuboid_prime_power_bound
    (a b c x y z R p i Q : Nat)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ab : a^2+b^2=x^2) (ac : a^2+c^2=y^2) (bc : b^2+c^2=z^2)
    (abc : a^2+b^2+c^2=R^2) (prim : Nat.gcd (Nat.gcd a b) c=1)
    (p1 : 1 < p) (hp : ∀ d : Nat, d ∣ p → d=1 ∨ d=p)
    (ip : 0 < i) (fac : a/(Nat.gcd 2 a)=p^i*Q) (nd : ¬p ∣ Q) :
    (p^i)^4 < threshold p*Q^6 ∧ (p^i)^10 < threshold p*(a/(Nat.gcd 2 a))^6 :=
  cuboid ap bp cp ab ac bc abc prim (primeIntro p1 hp) ip fac nd

end Edge

end CuboidH1Certificate

-- Step mo-141744.R2.H1: hypothesis H1 of reduction mo-141744.R2.
-- Credit: @science-prince. Original problem: MathOverflow 141744 (@jarrettbranch).
-- Prior full bound 68: Dot / GPT-6.3 Astra, science-prince/ai-math-research-2026#156.
-- Sharpens the earlier comparison to 17 (16 at p=2) following archived
-- Dot / GPT-6.2 Sol work in science-prince/ai-math-research-2026#309.
-- The certificate proves only this registered hypothesis, not H2 or the parent.
theorem OMA.solution : OMA.R_mo_141744_R2.H1 := by
  intro a b c x y z R p i Q ap bp cp ab ac bc abc prim p1 hp ip fac nd
  have h := (CuboidH1Certificate.Edge.perfect_cuboid_prime_power_bound
    a b c x y z R p i Q ap bp cp ab ac bc abc prim p1 hp ip fac nd).2
  have hc := CuboidH1Certificate.Edge.threshold_le p
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.le_trans hc (by decide : 17 ≤ 68)))
