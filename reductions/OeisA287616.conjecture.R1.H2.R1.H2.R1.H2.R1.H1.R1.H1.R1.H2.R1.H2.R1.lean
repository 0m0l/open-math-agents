import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

-- Reduction target: https://lefttosolve.com/p/OeisA287616.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2

/-! Eliminate exact diagonal-form reflection windows and split the remaining cone
by the two possible classes of the middle coordinate modulo twelve.
Uses the merged parent reduction (PR #238558). -/
open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1
namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

private lemma w_mod_four_of_reflection {u v w : ℕ}
    (hu : u % 2 = 1) (hwOdd : w % 2 = 1) (hv : v % 6 = 1)
    (hu3 : u % 3 = 0) (hw3 : w % 3 = 1)
    (hs : (2 * (u : ℤ) - v + w) % 12 ≠ 0) : w % 4 = v % 4 := by
  omega

set_option maxHeartbeats 1500000 in
private theorem reflectOneZeroNegThreeExact {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (hcone : 3*w≤5*u) (hm : (5*u-3*w)%14=0)
    (hseven : ¬ (7 ∣ u-(5*u-3*w)/7 ∧ 7 ∣ v ∧
      7 ∣ w+3*((5*u-3*w)/7))) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (5*u-3*w)/7
  have ht : 7*t+3*w=5*u := by dsimp [t]; omega
  have hte : t%2=0 := by
    have h : 7*t=5*u-3*w := by omega
    omega
  have ht10 : t%10=4 := by omega
  let a := u-t
  let c := w+3*t
  have ha : a+t=u := by dsimp [a]; omega
  have hc : c=w+3*t := rfl
  have hao : a%2=1 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 7*(t:ℤ)+3*w=5*u := by exact_mod_cast ht
  have hai : (a:ℤ)=(u:ℤ)-t := by
    have hi : (a:ℤ)+t=u := by exact_mod_cast ha
    omega
  have hci : (c:ℤ)=(w:ℤ)+3*t := by exact_mod_cast hc
  have hQ' : 15*a^2+5*v^2+3*c^2=120*n+23 := by
    have tmp : 15*(a:ℤ)^2+5*(v:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hci]
      linear_combination q + 6*(t:ℤ)*hti
    exact_mod_cast tmp
  refine ⟨a,v,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 7) hg (fun d da db dc => ⟨?_,?_,?_⟩) ?_
    · have Eu : 7*(u:ℤ)=2*a+3*c := by omega
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 2 0 3 (by push_cast; linarith only [Eu]) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 7 0 (by push_cast; ring) da db dc
    · have Ew : 7*(w:ℤ)+2*c=15*a := by omega
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 15 0 (-2) (by push_cast; linarith only [Ew]) da db dc
    · intro d da db dc hd
      rcases (Nat.dvd_prime Nat.prime_seven).mp hd with h|h
      · exact h
      · subst d
        exfalso
        exact hseven ⟨da,db,dc⟩
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show v%2=1 by omega) hco,
        OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hc10,hv,hw,hr]

set_option maxHeartbeats 1500000 in
private theorem reflectOneNegThreeTwo {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwOdd : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0) (huv : v<u)
    (hcpos : 5*(u-v)≤4*w)
    (hm : (5*(u:ℤ)-5*v+2*w)%24=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t : ℤ := (5*(u:ℤ)-5*v+2*w)/12
  have ht : 12*t = 5*(u:ℤ)-5*v+2*w := by dsimp [t]; omega
  have ht0 : 0 ≤ t := by omega
  have hte : t%2=0 := by omega
  let A : ℤ := (u:ℤ)-t
  let B : ℤ := (v:ℤ)+3*t
  let C : ℤ := (w:ℤ)-2*t
  let a := A.natAbs
  let b := B.natAbs
  let c := C.natAbs
  have hb : (b:ℤ)=B := Int.natAbs_of_nonneg (by dsimp [B]; omega)
  have hc : (c:ℤ)=C := Int.natAbs_of_nonneg (by dsimp [C]; omega)
  have hao : a%2=1 := by
    rcases le_total 0 A with ha|ha
    · have h := Int.natAbs_of_nonneg ha
      change ((a:ℤ)=A) at h
      dsimp [A] at h
      omega
    · have h := Int.ofNat_natAbs_of_nonpos ha
      change ((a:ℤ) = -A) at h
      dsimp [A] at h
      omega
  have hb6 : b%6=1 := by dsimp [B] at hb; omega
  have hc10 : c%10=1 := by dsimp [C] at hc; omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have nq : 15*A^2+5*B^2+3*C^2=120*(n:ℤ)+23 := by
    dsimp [A,B,C]
    linear_combination q + 6*t*ht
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have H : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hb,hc]
      change 15*(A.natAbs:ℤ)^2+5*B^2+3*C^2=120*(n:ℤ)+23
      simpa only [Int.natCast_natAbs, sq_abs] using nq
    exact_mod_cast H
  refine ⟨a,b,c,hQ',?_,?_⟩
  · by_contra bad
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd bad
    have pa : (p:ℤ) ∣ A := Int.ofNat_dvd_left.mpr (pd.trans (Nat.gcd_dvd_left _ _))
    have yz := pd.trans (Nat.gcd_dvd_right _ _)
    have pb0 := yz.trans (Nat.gcd_dvd_left _ _)
    have pb : (p:ℤ) ∣ B := Int.ofNat_dvd_left.mpr pb0
    have pc : (p:ℤ) ∣ C := Int.ofNat_dvd_left.mpr (yz.trans (Nat.gcd_dvd_right _ _))
    have hb12 : b%12=1 ∨ b%12=7 := by omega
    have g12 : Nat.gcd 12 b = 1 := by
      rcases hb12 with h|h <;> rw [Nat.gcd_rec,h] <;> decide
    have p12 : ¬ p∣12 := by
      intro hd
      exact hp.not_dvd_one (g12 ▸ Nat.dvd_gcd hd pb0)
    have p12' : ¬ (p:ℤ)∣12 := by exact_mod_cast p12
    have pinv : 5*B-(5*A+2*C)=12*t := by dsimp [A,B,C]; omega
    have p12t : (p:ℤ) ∣ 12*t := by
      rw [← pinv]
      exact dvd_sub (dvd_mul_of_dvd_right pb 5)
        (dvd_add (dvd_mul_of_dvd_right pa 5) (dvd_mul_of_dvd_right pc 2))
    have pt := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp p12t).resolve_left p12'
    have pu : (p:ℤ) ∣ (u:ℤ) := by
      have E : A+t=(u:ℤ) := by dsimp [A]; ring
      rw [← E]
      exact dvd_add pa pt
    have pv : (p:ℤ) ∣ (v:ℤ) := by
      have E : B-3*t=(v:ℤ) := by dsimp [B]; ring
      rw [← E]
      exact dvd_sub pb (dvd_mul_of_dvd_right pt 3)
    have pw : (p:ℤ) ∣ (w:ℤ) := by
      have E : C+2*t=(w:ℤ) := by dsimp [C]; ring
      rw [← E]
      exact dvd_add pc (dvd_mul_of_dvd_right pt 2)
    have original : p ∣ u.gcd (v.gcd w) :=
      Nat.dvd_gcd (by exact_mod_cast pu)
        (Nat.dvd_gcd (by exact_mod_cast pv) (by exact_mod_cast pw))
    exact hp.not_dvd_one (hg ▸ original)
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) (show c%2=1 by omega),
        OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwOdd]
    simp [hc10,hb6,hv,hw,hr]

set_option maxHeartbeats 1500000 in
private theorem reflectOneNegThreeFive {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (huv : v<u) (hcone : 2*w<5*u)
    (h9 : (u+w-v)%9=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := 2*((u+w-v)/9)
  have ht : 9*t+2*v=2*u+2*w := by dsimp [t]; omega
  have ht2 : t%2=0 := by dsimp [t]; omega
  let a := u-t
  let b := v+3*t
  let c := 5*t-w
  have ha : a+t=u := by dsimp [a]; omega
  have hb : b=v+3*t := rfl
  have hc : c+w=5*t := by dsimp [c]; omega
  have hao : a%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 9*(t:ℤ)+2*v=2*u+2*w := by exact_mod_cast ht
  have hai0 : (a:ℤ)+t=u := by exact_mod_cast ha
  have hbi : (b:ℤ)=(v:ℤ)+3*t := by exact_mod_cast hb
  have hci0 : (c:ℤ)+w=5*t := by exact_mod_cast hc
  have hai : (a:ℤ)=(u:ℤ)-t := by omega
  have hci : (c:ℤ)=5*t-w := by omega
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have h : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hbi,hci]
      linear_combination q + 15*(t:ℤ)*hti
    exact_mod_cast h
  have hb9 : b%9=1 ∨ b%9=4 ∨ b%9=7 := by omega
  have g9 : Nat.gcd 9 b = 1 := by
    rcases hb9 with h|h|h <;> rw [Nat.gcd_rec,h] <;> decide
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 9) hg (fun d da db dc => ⟨?_,?_,?_⟩)
      (fun d _ db _ hd => Nat.dvd_one.mp (g9 ▸ Nat.dvd_gcd hd db))
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 7 2 2 (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 6 3 (-6) (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-10) 10 1 (by push_cast; omega) da db dc
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) hco,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hb6,hc10,hv,hw,hr]


set_option maxHeartbeats 1500000 in
private theorem reflectOneNegThreeNegTwoOpposite {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0) (huv : v<u)
    (hlo : 5*u<5*v+2*w) (hhi : v+2*w≤5*u)
    (h24 : (5*v+2*w-5*u)%24=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (5*v+2*w-5*u)/12
  have ht : 12*t+5*u=5*v+2*w := by dsimp [t]; omega
  have ht2 : t%2=0 := by
    have H : 12*t=5*v+2*w-5*u := by omega
    omega
  let a := u+t
  let b := v-3*t
  let c := w-2*t
  have ha : a=u+t := rfl
  have hb : b+3*t=v := by dsimp [b]; omega
  have hc : c+2*t=w := by dsimp [c]; omega
  have hao : a%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 12*(t:ℤ)+5*u=5*v+2*w := by exact_mod_cast ht
  have hai : (a:ℤ)=(u:ℤ)+t := by exact_mod_cast ha
  have hbi0 : (b:ℤ)+3*t=v := by exact_mod_cast hb
  have hci0 : (c:ℤ)+2*t=w := by exact_mod_cast hc
  have hbi : (b:ℤ)=(v:ℤ)-3*t := by omega
  have hci : (c:ℤ)=(w:ℤ)-2*t := by omega
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have h : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hbi,hci]
      linear_combination q + 6*(t:ℤ)*hti
    exact_mod_cast h
  have hb12 : b%12=1 ∨ b%12=7 := by omega
  have g12 : Nat.gcd 12 b = 1 := by
    rcases hb12 with h|h <;> rw [Nat.gcd_rec,h] <;> decide
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 12) hg (fun d da db dc => ⟨?_,?_,?_⟩)
      (fun d _ db _ hd => Nat.dvd_one.mp (g12 ▸ Nat.dvd_gcd hd db))
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 7 5 2 (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 15 (-3) (-6) (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 10 (-10) 8 (by push_cast; omega) da db dc
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) hco,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hb6,hc10,hv,hw,hr]


/- Private A287616 helper for d=(4,−3,5), at the same namespace as the
expanded H1/H2 residual drafts. Credit LTS #975422 for upstream context;
new arithmetic is in the worker's reflection checkpoint. Not Lean checked. -/
set_option maxHeartbeats 1500000 in
private theorem reflectFourNegThreeFive {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (hcone : 2*w<5*u) (hsmall : 5*v<w)
    (hu3 : u%3=0) (hw3 : w%3=1)
    (hw4 : w%4=v%4) (hw8 : w%8≠v%8) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (4*u+w-v)/12
  have hdiv : (4*u+w-v)%24=0 := by omega
  have ht : 12*t+v=4*u+w := by dsimp [t]; omega
  have ht2 : t%2=0 := by
    have H : 12*t=4*u+w-v := by omega
    omega
  let a := 4*t-u
  let b := v+3*t
  let c := 5*t-w
  have ha : a+u=4*t := by dsimp [a]; omega
  have hb : b=v+3*t := rfl
  have hc : c+w=5*t := by dsimp [c]; omega
  have hao : a%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 12*(t:ℤ)+v=4*u+w := by exact_mod_cast ht
  have hai0 : (a:ℤ)+u=4*t := by exact_mod_cast ha
  have hbi : (b:ℤ)=(v:ℤ)+3*t := by exact_mod_cast hb
  have hci0 : (c:ℤ)+w=5*t := by exact_mod_cast hc
  have hai : (a:ℤ)=4*t-u := by omega
  have hci : (c:ℤ)=5*t-w := by omega
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have h : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hbi,hci]
      linear_combination q + 30*(t:ℤ)*hti
    exact_mod_cast h
  have hb12 : b%12=1 ∨ b%12=7 := by omega
  have g12 : Nat.gcd 12 b = 1 := by
    rcases hb12 with h|h <;> rw [Nat.gcd_rec,h] <;> decide
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 12) hg (fun d da db dc => ⟨?_,?_,?_⟩)
      (fun d _ db _ hd => Nat.dvd_one.mp (g12 ▸ Nat.dvd_gcd hd db))
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 4 4 4 (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-12) 9 (-3) (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 20 5 (-7) (by push_cast; omega) da db dc
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) hco,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hb6,hc10,hv,hw,hr]


/- Additional exact reflection windows. -/

set_option maxHeartbeats 1500000 in
private theorem reflectOneNegThreeTen {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (hcone : 2*w<5*u) (huv : v<u) (h24 : (u+2*w-v)%24=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (u+2*w-v)/12
  have ht : 12*t+v=u+2*w := by dsimp [t]; omega
  have ht2 : t%2=0 := by
    have H : 12*t=u+2*w-v := by omega
    omega
  let a := u-t
  let b := v+3*t
  let c := 10*t-w
  have ha : a+t=u := by dsimp [a]; omega
  have hb : b=v+3*t := rfl
  have hc : c+w=10*t := by dsimp [c]; omega
  have hao : a%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 12*(t:ℤ)+v=u+2*w := by exact_mod_cast ht
  have hai0 : (a:ℤ)+t=u := by exact_mod_cast ha
  have hbi : (b:ℤ)=(v:ℤ)+3*t := by exact_mod_cast hb
  have hci0 : (c:ℤ)+w=10*t := by exact_mod_cast hc
  have hai : (a:ℤ)=(u:ℤ)-t := by omega
  have hci : (c:ℤ)=10*t-w := by omega
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have h : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hbi,hci]
      linear_combination q + 30*(t:ℤ)*hti
    exact_mod_cast h
  have hb12 : b%12=1 ∨ b%12=7 := by omega
  have g12 : Nat.gcd 12 b = 1 := by
    rcases hb12 with h|h <;> rw [Nat.gcd_rec,h] <;> decide
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 12) hg (fun d da db dc => ⟨?_,?_,?_⟩)
      (fun d _ db _ hd => Nat.dvd_one.mp (g12 ▸ Nat.dvd_gcd hd db))
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 11 1 2 (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 3 9 (-6) (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-10) 10 8 (by push_cast; omega) da db dc
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) hco,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hb6,hc10,hv,hw,hr]

set_option maxHeartbeats 1500000 in
private theorem reflectOneThreeNegTen {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (hcone : 4*w>5*(u+v)) (h24 : (2*w-u-v)%24=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (2*w-u-v)/12
  have ht : 12*t+u+v=2*w := by dsimp [t]; omega
  have ht2 : t%2=0 := by
    have H : 12*t=2*w-u-v := by omega
    omega
  let a := u+t
  let b := v+3*t
  let c := 10*t-w
  have ha : a=u+t := rfl
  have hb : b=v+3*t := rfl
  have hc : c+w=10*t := by dsimp [c]; omega
  have hao : a%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 12*(t:ℤ)+u+v=2*w := by exact_mod_cast ht
  have hai0 : (a:ℤ)=(u:ℤ)+t := by exact_mod_cast ha
  have hbi : (b:ℤ)=(v:ℤ)+3*t := by exact_mod_cast hb
  have hci0 : (c:ℤ)+w=10*t := by exact_mod_cast hc
  have hai : (a:ℤ)=(u:ℤ)+t := by omega
  have hci : (c:ℤ)=10*t-w := by omega
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have h : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hbi,hci]
      linear_combination q + 30*(t:ℤ)*hti
    exact_mod_cast h
  have hb12 : b%12=1 ∨ b%12=7 := by omega
  have g12 : Nat.gcd 12 b = 1 := by
    rcases hb12 with h|h <;> rw [Nat.gcd_rec,h] <;> decide
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 12) hg (fun d da db dc => ⟨?_,?_,?_⟩)
      (fun d _ db _ hd => Nat.dvd_one.mp (g12 ▸ Nat.dvd_gcd hd db))
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 11 (-1) (-2) (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-3) 9 (-6) (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 10 10 8 (by push_cast; omega) da db dc
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) hco,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hb6,hc10,hv,hw,hr]


/- Private A287616 W7 helper, no Lean check. Uses signed first coordinate
before taking its absolute value; denominator 18 can be handled directly
using gcd(18,b)=1 in either sign case. -/
set_option maxHeartbeats 3000000 in
private theorem reflectTwoNegThreeNegOne {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (hcone : 2*w<5*u) (hsmall : 5*v<w)
    (h36 : (10*(u:ℤ)-5*v-w)%36=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t : ℤ := (10*(u:ℤ)-5*v-w)/18
  have ht : 18*t=10*(u:ℤ)-5*v-w := by dsimp [t]; omega
  have ht0 : 0 ≤ t := by omega
  have ht2 : t%2=0 := by omega
  let A : ℤ := (u:ℤ)-2*t
  let B : ℤ := (v:ℤ)+3*t
  let C : ℤ := (w:ℤ)+t
  let a := A.natAbs
  let b := B.natAbs
  let c := C.natAbs
  have hb : (b:ℤ)=B := Int.natAbs_of_nonneg (by dsimp [B]; omega)
  have hc : (c:ℤ)=C := Int.natAbs_of_nonneg (by dsimp [C]; omega)
  have ha : A=(a:ℤ) ∨ A=-(a:ℤ) := by
    rcases le_total 0 A with hs|hs
    · exact Or.inl (Int.natAbs_of_nonneg hs).symm
    · right
      have hh := Int.ofNat_natAbs_of_nonpos hs
      change ((a:ℤ) = -A) at hh
      omega
  have hao : a%2=1 := by
    rcases ha with hh|hh <;> (dsimp [A] at hh; omega)
  have hb6 : b%6=1 := by dsimp [B] at hb; omega
  have hco : c%2=1 := by dsimp [C] at hc; omega
  have hc10 : c%10=1 := by dsimp [C] at hc; omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have NQ : 15*A^2+5*B^2+3*C^2=120*(n:ℤ)+23 := by
    dsimp [A,B,C]
    linear_combination q + 6*t*ht
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have H : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hb,hc]
      change 15*(A.natAbs:ℤ)^2+5*B^2+3*C^2=120*(n:ℤ)+23
      simpa only [Int.natCast_natAbs, sq_abs] using NQ
    exact_mod_cast H
  have hb18 : b%18=1 ∨ b%18=7 ∨ b%18=13 := by omega
  have g18 : Nat.gcd 18 b = 1 := by
    rcases hb18 with h|h|h <;> rw [Nat.gcd_rec,h] <;> decide
  refine ⟨a,b,c,hQ',?_,?_⟩
  · have eu : 18*(u:ℤ)=(-2)*A+10*B+2*C := by dsimp [A,B,C]; omega
    have ev : 18*(v:ℤ)=30*A+3*B-3*C := by dsimp [A,B,C]; omega
    have ew : 18*(w:ℤ)=10*A-5*B+17*C := by dsimp [A,B,C]; omega
    refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 18) hg (fun d da db dc => ?_)
      (fun d _ db _ hd => Nat.dvd_one.mp (g18 ▸ Nat.dvd_gcd hd db))
    rcases ha with haa|haa
    · refine ⟨?_,?_,?_⟩
      · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-2) 10 2 (by push_cast; omega) da db dc
      · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 30 3 (-3) (by push_cast; omega) da db dc
      · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 10 (-5) 17 (by push_cast; omega) da db dc
    · refine ⟨?_,?_,?_⟩
      · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 2 10 2 (by push_cast; omega) da db dc
      · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-30) 3 (-3) (by push_cast; omega) da db dc
      · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-10) (-5) 17 (by push_cast; omega) da db dc
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    have hbo : b%2=1 := by
      simpa only [hb6] using (Nat.mod_mod_of_dvd b (by decide : 2 ∣ 6)).symm
    have hvo : v%2=1 := by
      simpa only [hv] using (Nat.mod_mod_of_dvd v (by decide : 2 ∣ 6)).symm
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao hbo hco,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hvo hwo]
    simp [hb6,hc10,hv,hw,hr]


/- Private A287616 helpers for d=(1,3,5) and d=(1,-3,1).
Both expected as continuations after #238558; no Lean check. -/

set_option maxHeartbeats 1500000 in
private theorem reflectOneThreeFive {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (huv : v<u) (hcone : 2*w<5*u) (huv4 : u%4=v%4)
    (h9 : (u+v+w)%9=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := 2*((u+v+w)/9)
  have ht : 9*t=2*(u+v+w) := by dsimp [t]; omega
  have ht2 : t%2=0 := by dsimp [t]; omega
  let a := u-t
  let b := 3*t-v
  let c := 5*t-w
  have ha : a+t=u := by dsimp [a]; omega
  have hb : b+v=3*t := by dsimp [b]; omega
  have hc : c+w=5*t := by dsimp [c]; omega
  have hao : a%2=1 := by omega
  have hb6 : b%6=5 := by omega
  have hab4 : a%4≠b%4 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 9*(t:ℤ)=2*((u:ℤ)+v+w) := by exact_mod_cast ht
  have hai0 : (a:ℤ)+t=u := by exact_mod_cast ha
  have hbi0 : (b:ℤ)+v=3*t := by exact_mod_cast hb
  have hci0 : (c:ℤ)+w=5*t := by exact_mod_cast hc
  have hai : (a:ℤ)=(u:ℤ)-t := by omega
  have hbi : (b:ℤ)=3*t-v := by omega
  have hci : (c:ℤ)=5*t-w := by omega
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have h : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hbi,hci]
      linear_combination q + 15*(t:ℤ)*hti
    exact_mod_cast h
  have hb9 : b%9=2 ∨ b%9=5 ∨ b%9=8 := by omega
  have g9 : Nat.gcd 9 b = 1 := by
    rcases hb9 with h|h|h <;> rw [Nat.gcd_rec,h] <;> decide
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 9) hg (fun d da db dc => ⟨?_,?_,?_⟩)
      (fun d _ db _ hd => Nat.dvd_one.mp (g9 ▸ Nat.dvd_gcd hd db))
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 7 2 2 (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-6) (-3) 6 (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-10) 10 1 (by push_cast; omega) da db dc
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) hco,
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hb6,hab4,hc10,hv,hw,hr]

set_option maxHeartbeats 1500000 in
private theorem reflectOneNegThreeOne {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1)
    (hu : u%2=1) (hwo : w%2=1) (hw : w%10=9)
    (hv : v%6=1) (hr : (u+w)%3≠0)
    (huv : v<u) (hcone : 2*w<5*u) (hwpos : 10*(u-v)<19*w)
    (h21 : (5*u+w-5*v)%21=0)
    (h7 : let t := 2*((5*u+w-5*v)/21)
      ¬ (7 ∣ u-t ∧ 7 ∣ v+3*t ∧ 7 ∣ w-t)) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := 2*((5*u+w-5*v)/21)
  have ht : 21*t+10*v=10*u+2*w := by dsimp [t]; omega
  have ht2 : t%2=0 := by dsimp [t]; omega
  let a := u-t
  let b := v+3*t
  let c := w-t
  have ha : a+t=u := by dsimp [a]; omega
  have hb : b=v+3*t := rfl
  have hc : c+t=w := by dsimp [c]; omega
  have hao : a%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hco : c%2=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(w:ℤ)^2=120*(n:ℤ)+23 := by exact_mod_cast hQ
  have hti : 21*(t:ℤ)+10*v=10*u+2*w := by exact_mod_cast ht
  have hai0 : (a:ℤ)+t=u := by exact_mod_cast ha
  have hbi : (b:ℤ)=(v:ℤ)+3*t := by exact_mod_cast hb
  have hci0 : (c:ℤ)+t=w := by exact_mod_cast hc
  have hai : (a:ℤ)=(u:ℤ)-t := by omega
  have hci : (c:ℤ)=(w:ℤ)-t := by omega
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by
    have h : 15*(a:ℤ)^2+5*(b:ℤ)^2+3*(c:ℤ)^2=120*(n:ℤ)+23 := by
      rw [hai,hbi,hci]
      linear_combination q + 3*(t:ℤ)*hti
    exact_mod_cast h
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 21) hg (fun d da db dc => ⟨?_,?_,?_⟩) ?_
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 11 10 (-2) (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 30 (-9) 6 (by push_cast; omega) da db dc
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-10) 10 19 (by push_cast; omega) da db dc
    · intro d da db dc hd
      have hh : ∀ j : Fin 22, (j:ℕ) ∣ 21 → (j:ℕ)=1 ∨ (j:ℕ)=7 ∨ 3 ∣ (j:ℕ) := by
        decide +kernel
      rcases hh ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd with h|h|h
      · exact h
      · change d = 7 at h
        subst d
        exact False.elim (h7 ⟨da,db,dc⟩)
      · have hb3 := h.trans db
        omega
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao (show b%2=1 by omega) hco,
        OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hb6,hc10,hv,hw,hr]


def H1 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) →
    u%3≠w%3 →
    ¬ (u%4=v%4 ∧ (5*u+5*v+2*w)%24=0 ∧ 5*u+5*v≤4*w ∧ 5*v+2*w≤7*u) →
    ¬ (5*v+2*w≤5*u ∧ (5*u-(5*v+2*w))%24=0) →
    ¬ ((15*u+5*v+3*w)%23=0 ∧ 30*u+10*v≤17*w ∧ (120*n+23)%529≠0) →
    w%16≠(13*v+8)%16 →
    (2*(u:ℤ)-v+w)%12≠0 →
    ¬ (w%8=(3*v+4)%8 ∧ u%4≠((3*w-v)/4)%4) →
    u<w →
    ¬ (3*w≤5*u ∧ (5*u-3*w)%14=0 ∧ ¬ (7 ∣ u-(5*u-3*w)/7 ∧ 7 ∣ v ∧ 7 ∣ w+3*((5*u-3*w)/7))) →
    ¬ (5*(u-v)≤4*w ∧ (5*(u:ℤ)-5*v+2*w)%24=0) →
    (u+w-v)%9≠0 →
    ¬ (5*u<5*v+2*w ∧ v+2*w≤5*u ∧ (5*v+2*w-5*u)%24=0) →
    ¬ (u%3=0 ∧ w%3=1) →
    (u+2*w-v)%24≠0 →
    ¬ (4*w>5*(u+v) ∧ (2*w-u-v)%24=0) →
    (10*(u:ℤ)-5*v-w)%36≠0 →
    ¬ (u%4=v%4 ∧ (u+v+w)%9=0) →
    ¬ (10*(u-v)<19*w ∧ (5*u+w-5*v)%21=0 ∧
      (let t := 2*((5*u+w-5*v)/21); ¬ (7 ∣ u-t ∧ 7 ∣ v+3*t ∧ 7 ∣ w-t))) →
    v%12=1 →
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

def H2 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) →
    u%3≠w%3 →
    ¬ (u%4=v%4 ∧ (5*u+5*v+2*w)%24=0 ∧ 5*u+5*v≤4*w ∧ 5*v+2*w≤7*u) →
    ¬ (5*v+2*w≤5*u ∧ (5*u-(5*v+2*w))%24=0) →
    ¬ ((15*u+5*v+3*w)%23=0 ∧ 30*u+10*v≤17*w ∧ (120*n+23)%529≠0) →
    w%16≠(13*v+8)%16 →
    (2*(u:ℤ)-v+w)%12≠0 →
    ¬ (w%8=(3*v+4)%8 ∧ u%4≠((3*w-v)/4)%4) →
    u<w →
    ¬ (3*w≤5*u ∧ (5*u-3*w)%14=0 ∧ ¬ (7 ∣ u-(5*u-3*w)/7 ∧ 7 ∣ v ∧ 7 ∣ w+3*((5*u-3*w)/7))) →
    ¬ (5*(u-v)≤4*w ∧ (5*(u:ℤ)-5*v+2*w)%24=0) →
    (u+w-v)%9≠0 →
    ¬ (5*u<5*v+2*w ∧ v+2*w≤5*u ∧ (5*v+2*w-5*u)%24=0) →
    ¬ (u%3=0 ∧ w%3=1) →
    (u+2*w-v)%24≠0 →
    ¬ (4*w>5*(u+v) ∧ (2*w-u-v)%24=0) →
    (10*(u:ℤ)-5*v-w)%36≠0 →
    ¬ (u%4=v%4 ∧ (u+v+w)%9=0) →
    ¬ (10*(u-v)<19*w ∧ (5*u+w-5*v)%21=0 ∧
      (let t := 2*((5*u+w-5*v)/21); ¬ (7 ∣ u-t ∧ 7 ∣ v+3*t ∧ 7 ∣ w-t))) →
    v%12=7 →
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

section

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hOne hSeven n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8 hs ht sideBound
  change ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
    a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w
  by_cases g7 : 3*w≤5*u ∧ (5*u-3*w)%14=0 ∧ ¬ (7 ∣ u-(5*u-3*w)/7 ∧ 7 ∣ v ∧ 7 ∣ w+3*((5*u-3*w)/7))
  · exact reflectOneZeroNegThreeExact hQ hg hu hwo hw hv hr g7.1 g7.2.1 g7.2.2
  by_cases g12 : 5*(u-v)≤4*w ∧ (5*(u:ℤ)-5*v+2*w)%24=0
  · exact reflectOneNegThreeTwo hQ hg hu hwo hw hv hr cone.1 g12.1 g12.2
  by_cases g9 : (u+w-v)%9=0
  · exact reflectOneNegThreeFive hQ hg hu hwo hw hv hr cone.1 cone.2.2.2.1 g9
  by_cases g24 : 5*u<5*v+2*w ∧ v+2*w≤5*u ∧ (5*v+2*w-5*u)%24=0
  · exact reflectOneNegThreeNegTwoOpposite hQ hg hu hwo hw hv hr cone.1 g24.1 g24.2.1 g24.2.2
  by_cases gW : u%3=0 ∧ w%3=1
  · obtain ⟨hu3, hw3⟩ := gW
    have huv4 : u%4≠v%4 := by
      intro h
      have hh := (r4 h (by omega)).2
      exact hh (by omega)
    have hwv4 : w%4=v%4 := w_mod_four_of_reflection hu hwo hv hu3 hw3 hs
    have hwv8 : w%8≠v%8 := by
      intro h
      have hwle := (r8 h.symm).1
      have hwgt := cone.2.2.2.2.1
      omega
    exact reflectFourNegThreeFive hQ hg hu hwo hw hv hr cone.2.2.2.1
      cone.2.2.2.2.1 hu3 hw3 hwv4 hwv8
  by_cases gW5 : (u+2*w-v)%24=0
  · exact reflectOneNegThreeTen hQ hg hu hwo hw hv hr cone.2.2.2.1 cone.1 gW5
  by_cases gW6 : 4*w>5*(u+v) ∧ (2*w-u-v)%24=0
  · exact reflectOneThreeNegTen hQ hg hu hwo hw hv hr gW6.1 gW6.2
  by_cases gW7 : (10*(u:ℤ)-5*v-w)%36=0
  · exact reflectTwoNegThreeNegOne hQ hg hu hwo hw hv hr cone.2.2.2.1 cone.2.2.2.2.1 gW7
  by_cases gW3 : u%4=v%4 ∧ (u+v+w)%9=0
  · exact reflectOneThreeFive hQ hg hu hwo hw hv hr cone.1 cone.2.2.2.1 gW3.1 gW3.2
  by_cases gW4 : 10*(u-v)<19*w ∧ (5*u+w-5*v)%21=0 ∧
      (let t := 2*((5*u+w-5*v)/21); ¬ (7 ∣ u-t ∧ 7 ∣ v+3*t ∧ 7 ∣ w-t))
  · exact reflectOneNegThreeOne hQ hg hu hwo hw hv hr cone.1 cone.2.2.2.1
      gW4.1 gW4.2.1 gW4.2.2
  have hv12 : v%12=1 ∨ v%12=7 := by omega
  rcases hv12 with hv1|hv7
  · exact hOne n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8 hs ht sideBound g7 g12 g9 g24 gW gW5 gW6 gW7 gW3 gW4 hv1
  · exact hSeven n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8 hs ht sideBound g7 g12 g9 g24 gW gW5 gW6 gW7 gW3 gW4 hv7

end

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
