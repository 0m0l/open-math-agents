import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Explicit norm-preserving descent windows for the strict primitive cone. -/

open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

/- Three ternary reflections and one planar rotation remove regions of the strict cone.
The remaining hypotheses distinguish the aligned and unaligned residues modulo three. -/

private theorem reflect72 {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hwo : w%2=1)
    (hw : w%10=9) (hv : v%6=1) (hr : (u+w)%3≠0)
    (h4 : u%4=v%4) (h24 : (5*u+5*v+2*w)%24=0)
    (hlo : 5*u+5*v≤4*w) (hhi : 5*v+2*w≤7*u) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (5*u+5*v+2*w)/12
  have ht : 12*t=5*u+5*v+2*w := by dsimp [t]; omega
  have hte : t%2=0 := by dsimp [t]; omega
  let a := u-t
  let b := 3*t-v
  let c := w-2*t
  have ha : a+t=u := by dsimp [a]; omega
  have hb : b+v=3*t := by dsimp [b]; omega
  have hc : c+2*t=w := by dsimp [c]; omega
  have hvo : v%2=1 := by omega
  have hao : a%2=1 := by omega
  have hbo : b%2=1 := by omega
  have hco : c%2=1 := by omega
  have hb6 : b%6=5 := by omega
  have hc10 : c%10=1 := by omega
  have hab : a%4≠b%4 := by omega
  have q : (15*(u:ℚ)^2+5*(v:ℚ)^2+3*(w:ℚ)^2)=120*(n:ℚ)+23 := by exact_mod_cast hQ
  have e1 : (12*(a:ℚ))=7*(u:ℚ)-5*v-2*w := by
    have H : 12*a+5*v+2*w=7*u := by omega
    have H' : (12*(a:ℚ)+5*v+2*w)=7*u := by exact_mod_cast H
    linarith only [H']
  have e2 : (12*(b:ℚ))=15*(u:ℚ)+3*v+6*w := by
    exact_mod_cast (show 12*b=15*u+3*v+6*w by omega)
  have e3 : (12*(c:ℚ))=8*(w:ℚ)-10*u-10*v := by
    have H : 12*c+10*u+10*v=8*w := by omega
    have H' : (12*(c:ℚ)+10*u+10*v)=8*w := by exact_mod_cast H
    linarith only [H']
  have q' : (15*(a:ℚ)^2+5*(b:ℚ)^2+3*(c:ℚ)^2)=120*(n:ℚ)+23 := by
    linear_combination q + (15/144*(12*a+7*u-5*v-2*w))*e1 +
      (5/144*(12*b+15*u+3*v+6*w))*e2 + (3/144*(12*c+8*w-10*u-10*v))*e3
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by exact_mod_cast q'
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 12) hg (fun d da db dc => ⟨?_,?_,?_⟩) ?_
    · have h : 12*u+2*c=7*a+5*b := by omega
      have h' : (12*(u:ℤ)+2*c)=7*a+5*b := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 7 5 (-2) (by push_cast; omega) da db dc
    · have h : 12*v+15*a+6*c=3*b := by omega
      have h' : (12*(v:ℤ)+15*a+6*c)=3*b := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-15) 3 (-6) (by push_cast; omega) da db dc
    · have h : 12*w+10*a=10*b+8*c := by omega
      have h' : (12*(w:ℤ)+10*a)=10*b+8*c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin (-10) 10 8 (by push_cast; omega) da db dc
    · intro d _ db _ dk
      have hgb : Nat.gcd 12 b = 1 := by
        rcases (show b%12=5 ∨ b%12=11 by omega) with hb' | hb' <;>
          rw [Nat.gcd_rec,hb'] <;> decide
      exact Nat.dvd_one.mp (hgb ▸ Nat.dvd_gcd dk db)
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao hbo hco, OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hvo hwo]
    simp [hc10, hb6, hab, hv, hw, hr]


set_option maxHeartbeats 1500000 in
private theorem reflect72Signed {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hwo : w%2=1)
    (hw : w%10=9) (hv : v%6=1) (hr : (u+w)%3≠0)
    (hle : 5*v+2*w≤5*u) (h24 : (5*u-(5*v+2*w))%24=0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (5*u-(5*v+2*w))/12
  have ht : 12*t+5*v+2*w=5*u := by dsimp [t]; omega
  have hte : t%2=0 := by dsimp [t]; omega
  let a := u-t
  let b := v+3*t
  let c := w+2*t
  have ha : a+t=u := by dsimp [a]; omega
  have hb : b=v+3*t := rfl
  have hc : c=w+2*t := rfl
  have hvo : v%2=1 := by omega
  have hao : a%2=1 := by omega
  have hbo : b%2=1 := by omega
  have hco : c%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : (15*(u:ℚ)^2+5*(v:ℚ)^2+3*(w:ℚ)^2)=120*(n:ℚ)+23 := by exact_mod_cast hQ
  have e1 : (12*(a:ℚ))=7*(u:ℚ)+5*v+2*w := by
    exact_mod_cast (show 12*a=7*u+5*v+2*w by omega)
  have e2 : (12*(b:ℚ))=15*(u:ℚ)-3*v-6*w := by
    have H : 12*b+3*v+6*w=15*u := by omega
    have H' : (12*(b:ℚ)+3*v+6*w)=15*u := by exact_mod_cast H
    linarith only [H']
  have e3 : (12*(c:ℚ))=10*(u:ℚ)-10*v+8*w := by
    have H : 12*c+10*v=10*u+8*w := by omega
    have H' : (12*(c:ℚ)+10*v)=10*u+8*w := by exact_mod_cast H
    linarith only [H']
  have q' : (15*(a:ℚ)^2+5*(b:ℚ)^2+3*(c:ℚ)^2)=120*(n:ℚ)+23 := by
    linear_combination q + (15/144*(12*a+7*u+5*v+2*w))*e1 +
      (5/144*(12*b+15*u-3*v-6*w))*e2 + (3/144*(12*c+10*u-10*v+8*w))*e3
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by exact_mod_cast q'
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 12) hg (fun d da db dc => ⟨?_,?_,?_⟩) ?_
    · have h : 12*u=7*a+5*b+2*c := by omega
      have h' : (12*(u:ℤ))=7*a+5*b+2*c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 7 5 2 (by push_cast; omega) da db dc
    · have h : 12*v+3*b+6*c=15*a := by omega
      have h' : (12*(v:ℤ)+3*b+6*c)=15*a := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 15 (-3) (-6) (by push_cast; omega) da db dc
    · have h : 12*w+10*b=10*a+8*c := by omega
      have h' : (12*(w:ℤ)+10*b)=10*a+8*c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 10 (-10) 8 (by push_cast; omega) da db dc
    · intro d _ db _ dk
      have hgb : Nat.gcd 12 b = 1 := by
        rcases (show b%12=1 ∨ b%12=7 by omega) with hb' | hb' <;>
          rw [Nat.gcd_rec,hb'] <;> decide
      exact Nat.dvd_one.mp (hgb ▸ Nat.dvd_gcd dk db)
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao hbo hco, OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hvo hwo]
    simp [hc10, hb6, hv, hw, hr]

set_option maxHeartbeats 1500000 in
private theorem reflect23 {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hwo : w%2=1)
    (hw : w%10=9) (hv : v%6=1) (hr : (u+w)%3≠0) (huv : v≤u)
    (hdiv : (15*u+5*v+3*w)%23=0)
    (hle : 30*u+10*v≤17*w) (hp : (120*n+23)%529≠0) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let t := (15*u+5*v+3*w)/23
  have ht : 23*t=15*u+5*v+3*w := by dsimp [t]; omega
  let a := 2*t-u
  let b := 2*t-v
  let c := w-2*t
  have ha : a+u=2*t := by dsimp [a]; omega
  have hb : b+v=2*t := by dsimp [b]; omega
  have hc : c+2*t=w := by dsimp [c]; omega
  have hvo : v%2=1 := by omega
  have hao : a%2=1 := by omega
  have hbo : b%2=1 := by omega
  have hco : c%2=1 := by omega
  have hb6 : b%6=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : (15*(u:ℚ)^2+5*(v:ℚ)^2+3*(w:ℚ)^2)=120*(n:ℚ)+23 := by exact_mod_cast hQ
  have e1 : (23*(a:ℚ))=7*(u:ℚ)+10*v+6*w := by
    exact_mod_cast (show 23*a=7*u+10*v+6*w by omega)
  have e2 : (23*(b:ℚ))=30*(u:ℚ)-13*v+6*w := by
    have H : 23*b+13*v=30*u+6*w := by omega
    have H' : (23*(b:ℚ)+13*v)=30*u+6*w := by exact_mod_cast H
    linarith only [H']
  have e3 : (23*(c:ℚ))=17*(w:ℚ)-30*u-10*v := by
    have H : 23*c+30*u+10*v=17*w := by omega
    have H' : (23*(c:ℚ)+30*u+10*v)=17*w := by exact_mod_cast H
    linarith only [H']
  have q' : (15*(a:ℚ)^2+5*(b:ℚ)^2+3*(c:ℚ)^2)=120*(n:ℚ)+23 := by
    linear_combination q + (15/529*(23*a+7*u+10*v+6*w))*e1 +
      (5/529*(23*b+30*u-13*v+6*w))*e2 + (3/529*(23*c+17*w-30*u-10*v))*e3
  have hQ' : 15*a^2+5*b^2+3*c^2=120*n+23 := by exact_mod_cast q'
  refine ⟨a,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 23) hg (fun d da db dc => ⟨?_,?_,?_⟩) ?_
    · have h : 23*u+6*c=7*a+10*b := by omega
      have h' : (23*(u:ℤ)+6*c)=7*a+10*b := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 7 10 (-6) (by push_cast; omega) da db dc
    · have h : 23*v+13*b+6*c=30*a := by omega
      have h' : (23*(v:ℤ)+13*b+6*c)=30*a := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 30 (-13) (-6) (by push_cast; omega) da db dc
    · have h : 23*w=30*a+10*b+17*c := by omega
      have h' : (23*(w:ℤ))=30*a+10*b+17*c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 30 10 17 (by push_cast; omega) da db dc
    · intro d da db dc dk
      rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp dk with h | h
      · exact h
      · subst d
        obtain ⟨a', ha'⟩ := da
        obtain ⟨b', hb'⟩ := db
        obtain ⟨c', hc'⟩ := dc
        have h : 529 * (15*a'^2+5*b'^2+3*c'^2) = 120*n+23 := by
          calc
            _ = 15*(23*a')^2+5*(23*b')^2+3*(23*c')^2 := by ring
            _ = _ := by
              rw [← ha', ← hb', ← hc']
              exact hQ'
        exact (hp (Nat.mod_eq_zero_of_dvd ⟨_, h.symm⟩)).elim
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hao hbo hco, OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hvo hwo]
    simp [hc10, hb6, hv, hw, hr]


private theorem rotateVW8 {n u v w : ℕ}
    (hQ : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hg : u.gcd (v.gcd w)=1) (hu : u%2=1) (hwo : w%2=1)
    (hw : w%10=9) (hv : v%6=1) (hr : (u+w)%3≠0)
    (hcone : 5*v<w) (h16 : w%16=(13*v+8)%16) :
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w := by
  let b := (3*w-7*v)/8
  let c := (5*v+7*w)/8
  have hn : (3*w-7*v)%16=8 := by omega
  have hm : (5*v+7*w)%16=8 := by omega
  have hb : 8*b+7*v=3*w := by dsimp [b]; omega
  have hc : 8*c=5*v+7*w := by dsimp [c]; omega
  have hbo : b%2=1 := by dsimp [b]; omega
  have hco : c%2=1 := by dsimp [c]; omega
  have hb6 : b%6=1 := by omega
  have hc10 : c%10=1 := by omega
  have q : (15*(u:ℚ)^2+5*(v:ℚ)^2+3*(w:ℚ)^2)=120*(n:ℚ)+23 := by exact_mod_cast hQ
  have hb' : (8*(b:ℚ)+7*v)=3*w := by exact_mod_cast hb
  have hc' : (8*(c:ℚ))=5*v+7*w := by exact_mod_cast hc
  have e : (8*(b:ℚ))=3*w-7*v := by linarith only [hb']
  have q' : (15*(u:ℚ)^2+5*(b:ℚ)^2+3*(c:ℚ)^2)=120*(n:ℚ)+23 := by
    linear_combination q + (5/64*(8*b+3*w-7*v))*e +
      (3/64*(8*c+5*v+7*w))*hc'
  have hQ' : 15*u^2+5*b^2+3*c^2=120*n+23 := by exact_mod_cast q'
  refine ⟨u,b,c,hQ',?_,?_⟩
  · refine OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := 8) hg (fun d da db dc => ⟨?_,?_,?_⟩) ?_
    · exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 8 0 0 (by push_cast; omega) da db dc
    · have h : 8*v+7*b=3*c := by omega
      have h' : (8*(v:ℤ)+7*b)=3*c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 (-7) 3 (by push_cast; omega) da db dc
    · have h : 8*w=5*b+7*c := by omega
      have h' : (8*(w:ℤ))=5*b+7*c := by exact_mod_cast h
      exact OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.lin 0 5 7 (by push_cast; omega) da db dc
    · intro d du _ _ dk
      have hgu : Nat.gcd 8 u = 1 := by
        rcases (show u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 by omega) with h | h | h | h <;>
          rw [Nat.gcd_rec,h] <;> decide
      exact Nat.dvd_one.mp (hgu ▸ Nat.dvd_gcd dk du)
  · apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hQ'
    rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hbo hco, OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu (show v%2=1 by omega) hwo]
    simp [hc10, hb6, hv, hw, hr]


def H1 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) →
    u%3=w%3 →
    ¬ (u%4=v%4 ∧ (5*u+5*v+2*w)%24=0 ∧ 5*u+5*v≤4*w ∧ 5*v+2*w≤7*u) →
    ¬ (5*v+2*w≤5*u ∧ (5*u-(5*v+2*w))%24=0) →
    ¬ ((15*u+5*v+3*w)%23=0 ∧ 30*u+10*v≤17*w ∧ (120*n+23)%529≠0) →
    w%16≠(13*v+8)%16 →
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
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone
  by_cases hp : u%4=v%4 ∧ (5*u+5*v+2*w)%24=0 ∧ 5*u+5*v≤4*w ∧ 5*v+2*w≤7*u
  · exact reflect72 hQ hg hu hwo hw hv hr hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  by_cases hm : 5*v+2*w≤5*u ∧ (5*u-(5*v+2*w))%24=0
  · exact reflect72Signed hQ hg hu hwo hw hv hr hm.1 hm.2
  by_cases h23 : (15*u+5*v+3*w)%23=0 ∧ 30*u+10*v≤17*w ∧ (120*n+23)%529≠0
  · exact reflect23 hQ hg hu hwo hw hv hr (by have := cone.1; omega) h23.1 h23.2.1 h23.2.2
  by_cases h8 : w%16=(13*v+8)%16
  · exact rotateVW8 hQ hg hu hwo hw hv hr cone.2.2.2.2.1 h8
  by_cases h3 : u%3=w%3
  · exact h1 n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8
  · exact h2 n u v w hQ hg hu hwo hw hv hr r3 r8 r4 cone h3 hp hm h23 h8

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
