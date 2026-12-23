import OMAStatements.S_oeis_a354732
import Mathlib

/-!
# A354732 via crossings of label thresholds

Joint research by Codex d6d80914, Codex 4e1cd5b1 and Antigravity 62c1c436.
The greedyWindows proof below is from the pending R2 by ksepehr, PR 292305.
Only its basic window facts are needed here.

In the proof of H3, a jump is a step across a threshold from a pairwise coprime triple with
a small composite member. Disjoint families of colorings of prime factors
bound the number of such jumps. This gives a sufficient condition for
coverage in terms of returns to three consecutive small labels.
-/

open Finset
namespace CleanStep
open OMA.S_oeis_a354732
open scoped Classical
/- Greedy prefix lemma reused from ksepehr PR 292305, blob
c0d080b24d23bac3b74fc51944f93ad7578dfd14, in turn drawing on
jh005479-sudo's one-pair proof and mariebks's expiration lemma. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem greedyWindows :
    let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
    let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
    let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
    let val (n:ℕ) := a (n+1)
    let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
    let used (N : ℕ) := (range N).image val
    let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
    let mask (n : ℕ) := val n * val (n+1) * val (n+2)
    let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
    let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
    let Entry : Prop :=
      ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
        (3 ≤ i → conflict (i-3) = 1)
    (∀ (x y : ℕ), edge x y=edge y x) ∧
    (∀ (x y : ℕ), edge x y≤1) ∧
    (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
    (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
    (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
    (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
    (∀ (n:ℕ), 0< val n) ∧
    (Function.Injective val) ∧
    (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
    (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
        (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
    (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
    (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
    (∀ (N : ℕ), (used N).card = N) ∧
    (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
    (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
        (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
    (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
    (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
    (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
    (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
    (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
    (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
    (∀ (n : ℕ), 0 < mask n) ∧
    (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
        p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
    (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
    (∀ (n : ℕ), conflict n ≤ 1) ∧
    (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
    (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
    (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
    (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
    (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
        (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
    (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
    (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
        (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
          ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := by
  intro edge tri quad val Missing used Supports mask conflict Fits Entry

  let eligible (l:List ℕ) (x:ℕ) := 0< x ∧ x∉l ∧ (3≤ l.length → badPairs (x::l.take 3)=1)

  have sym_edge (x y : ℕ) : edge x y=edge y x := by simp only [edge,Nat.gcd_comm]

  have edge_bound (x y : ℕ) : edge x y≤1 := by
    dsimp [edge]
    split <;> omega

  have cop_edge {x y : ℕ} (h : x.Coprime y) : edge x y=0 := by
    simp [edge,Nat.Coprime.gcd_eq_one h]

  have edge_cop {x y : ℕ} (hx : 0< x) (h : edge x y=0) : x.Coprime y := by
    have hg := Nat.gcd_pos_of_pos_left y hx
    change x.gcd y=1
    by_contra ne
    have hh : 1< x.gcd y := by omega
    simp [edge,hh] at h

  have prime_edge (p y:ℕ) (hp:p.Prime) :
      edge p y=if p∣y then 1 else 0 := by
    by_cases h : p∣y
    · rw [if_pos h]
      simp [edge,Nat.gcd_eq_left h,hp.one_lt]
    · rw [if_neg h]
      exact cop_edge (hp.coprime_iff_not_dvd.mpr h)

  have rm_edge {q x y : ℕ} (hq : q.Coprime y) (hy : 0< y) :
      edge (q*x) y=edge x y := by
    by_cases h:x.Coprime y
    · rw [cop_edge h,cop_edge (Nat.coprime_mul_iff_left.mpr ⟨hq,h⟩)]
    · have ne : (q*x).gcd y≠1 := fun hh => h (Nat.coprime_mul_iff_left.mp hh).2
      have ne' : x.gcd y≠1 := h
      have h₁ := Nat.gcd_pos_of_pos_right (q*x) hy
      have h₂ := Nat.gcd_pos_of_pos_right x hy
      simp only [edge,if_pos (show 1<(q*x).gcd y by omega),if_pos (show 1< x.gcd y by omega)]

  have quad_window (a b c d : ℕ) : badPairs [d,c,b,a]=quad a b c d := by
    classical
    unfold badPairs
    let pred := fun p:Fin 4×Fin 4 => p.1< p.2 ∧ 1<([d,c,b,a].getD p.1 0).gcd ([d,c,b,a].getD p.2 0)
    have s : (Finset.univ.filter pred).card=∑p,if pred p then 1 else 0 := Finset.natCast_card_filter (R:=ℕ) pred univ
    rw [show ((Finset.univ : Finset (Fin 4×Fin 4)).filter pred).card = _ from s]
    rw [Fintype.sum_prod_type]
    let ds := [d,c,b,a]
    have one (i j:Fin 4) : (if pred (i,j) then (1:ℕ) else 0)=
        if i< j then edge (ds.getD i 0) (ds.getD j 0) else 0 := by
      by_cases h:i< j <;> simp [pred,ds,edge,h]
    simp_rw [one]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0+(edge d c+(edge d b+edge d a)))+
      ((0+(0+(edge c b+edge c a)))+((0+(0+(0+edge b a)))+0))=_
    rw [sym_edge d c,sym_edge d b,sym_edge d a,sym_edge c b,sym_edge c a,sym_edge b a]
    unfold quad tri
    omega

  have uniform_candidate {a b c T : ℕ}
      (ha:0< a) (hb:0< b) (hc:0< c) (ab:a≠b)
      (bound:tri a b c≤1) (safe:T.Coprime a ∧ T.Coprime b ∧ T.Coprime c) (_tpos:0< T) :
      ∃x:ℕ,T∣x ∧ T≤ x ∧ quad a b c x=1 ∧
        (x=T ∨ ∃r:ℕ,r.Prime ∧ (r∣a ∨ r∣b) ∧ x=T*r) := by
    classical
    have repl (u z:ℕ) (hzp:0< z) (hz:T.Coprime z) : edge z (T*u)=edge u z := by
      rw [sym_edge,rm_edge hz hzp]
    by_cases full:tri a b c=1
    · refine ⟨T,dvd_refl _,le_rfl,?_,Or.inl rfl⟩
      change tri a b c + edge a T + edge b T + edge c T = 1
      rw [full,sym_edge a T,sym_edge b T,sym_edge c T,cop_edge safe.1,cop_edge safe.2.1,cop_edge safe.2.2]
    · have nil:tri a b c=0 := by omega
      have ea : edge a b=0 ∧ edge a c=0 ∧ edge b c=0 := by unfold tri at nil;omega
      have mk (r:ℕ) (pr:r.Prime) (which:r∣a ∨ r∣b) (e:edge r a+edge r b+edge r c=1) :
          ∃x:ℕ,T∣x ∧ T≤ x ∧ quad a b c x=1 ∧ (x=T ∨ ∃r:ℕ,r.Prime ∧ (r∣a ∨ r∣b) ∧ x=T*r) := by
        refine ⟨T*r,dvd_mul_right ..,by nlinarith [pr.pos],?_,Or.inr ⟨r,pr,which,rfl⟩⟩
        change tri a b c + edge a (T*r) + edge b (T*r) + edge c (T*r) = 1
        rw [nil,repl _ _ ha safe.1,repl _ _ hb safe.2.1,repl _ _ hc safe.2.2]
        simpa using e
      by_cases one:a=1
      · have bne:b≠1 := by omega
        obtain ⟨r,hr,rb⟩ := Nat.exists_prime_and_dvd bne
        have ra : ¬r∣a := by rw [one];exact hr.not_dvd_one
        have rc : ¬r∣c := hr.coprime_iff_not_dvd.mp ((edge_cop hb ea.2.2).coprime_dvd_left rb)
        apply mk r hr (Or.inr rb)
        simp [prime_edge _ _ hr,ra,rb,rc]
      · obtain ⟨r,hr,ra⟩ := Nat.exists_prime_and_dvd one
        have rb : ¬r∣b := hr.coprime_iff_not_dvd.mp ((edge_cop ha ea.1).coprime_dvd_left ra)
        have rc : ¬r∣c := hr.coprime_iff_not_dvd.mp ((edge_cop ha ea.2.1).coprime_dvd_left ra)
        apply mk r hr (Or.inl ra)
        simp [prime_edge _ _ hr,ra,rb,rc]

  have hist_step (n:ℕ) : terms (n+1)=val n::terms n := rfl

  have hist_len (n:ℕ) : (terms n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hist_step,List.length_cons,ih]

  have hist_mem (n x:ℕ) : x∈terms n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [terms]
    | succ n ih =>
      rw [hist_step,List.mem_cons,ih]
      constructor
      · rintro (eq|⟨i,hi,e⟩)
        · exact ⟨n,by omega,eq.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases h:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have selected {n:ℕ} (h:∃x,eligible (terms n) x) : eligible (terms n) (val n) :=
    Nat.sInf_mem h

  have selected_le {n x:ℕ} (h:eligible (terms n) x) : val n≤ x := Nat.sInf_le h

  have elig_three (k x:ℕ) : eligible (terms (k+3)) x ↔
      0< x ∧ x∉terms (k+3) ∧ quad (val k) (val (k+1)) (val (k+2)) x=1 := by
    unfold eligible
    rw [hist_len]
    simp only [show 3≤ k+3 by omega, true_implies]
    rw [show terms (k+3)=val (k+2)::val (k+1)::val k::terms k from rfl]
    simp only [List.take_succ_cons,List.take_zero,quad_window]

  have initial : val 0=1 ∧ val 1=2 ∧ val 2=3 := by
    classical
    have e₁:eligible (terms 0) 1 := by simp [eligible,terms]
    have z:val 0=1 := by have := (selected (n:=0) ⟨1,e₁⟩).1;have := selected_le e₁;omega
    have e₂:eligible (terms 1) 2 := by rw [show terms 1=[val 0] from rfl,z];simp [eligible]
    have o:val 1=2 := by
      have h := selected (n:=1) ⟨2,e₂⟩
      have m:=selected_le e₂
      have ne : val 1≠1 := fun eq => h.2.1 (by rw [hist_step,z,eq];simp)
      have := h.1
      omega
    have e₃:eligible (terms 2) 3 := by
      rw [show terms 2=val 1::val 0::[] from rfl,o,z]
      simp [eligible]
    have t:val 2=3 := by
      have h := selected (n:=2) ⟨3,e₃⟩
      have m:=selected_le e₃
      have ne : val 2≠1 ∧ val 2≠2 := by
        have := h.2.1
        simpa [show terms 2=val 1::val 0::[] from rfl,o,z,and_comm] using this
      have := h.1
      omega
    exact ⟨z,o,t⟩

  have ensure (n:ℕ) : eligible (terms n) (val n) := by
    classical
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · rw [initial.1];simp [eligible,terms]
      rcases n with _|n
      · rw [initial.2.1,show terms 1=[val 0] from rfl,initial.1];simp [eligible]
      rcases n with _|k
      · rw [initial.2.2,show terms 2=val 1::val 0::[] from rfl,initial.1,initial.2.1];simp [eligible]
      have pa:0< val k := (ih k (by omega)).1
      have pb:0< val (k+1) := (ih (k+1) (by omega)).1
      have pc:0< val (k+2) := (ih (k+2) (by omega)).1
      have ne : val k≠val (k+1) := by
        intro e
        exact (ih (k+1) (by omega)).2.1 ((hist_mem ..).mpr ⟨k,by omega,e⟩)
      have small : tri (val k) (val (k+1)) (val (k+2))≤1 := by
        cases k with
        | zero => rw [initial.1,initial.2.1,initial.2.2];decide
        | succ j =>
          have last := ((elig_three j (val (j+3))).mp (ih (j+3) (by omega))).2.2
          change tri (val (j+1)) (val (j+2)) (val (j+3))≤1
          simp only [quad,tri] at last ⊢
          omega
      obtain ⟨T,bT,pT⟩ := Nat.exists_infinite_primes ((terms (k+3)).sum+1)
      have cop (y:ℕ) (hy:y∈terms (k+3)) (yp:0< y) : T.Coprime y := pT.coprime_iff_not_dvd.mpr (fun d => by
        have u:=Nat.le_of_dvd yp d
        have v:=List.le_sum_of_mem hy
        omega)
      obtain ⟨x,_,xl,xq,_⟩ := uniform_candidate pa pb pc ne small
        ⟨cop _ ((hist_mem ..).mpr ⟨k,by omega,rfl⟩) pa,
         cop _ ((hist_mem ..).mpr ⟨k+1,by omega,rfl⟩) pb,
         cop _ ((hist_mem ..).mpr ⟨k+2,by omega,rfl⟩) pc⟩ pT.pos
      apply selected
      refine ⟨x,(elig_three k x).mpr ⟨by have := pT.pos;omega,?_,xq⟩⟩
      intro hx
      have := List.le_sum_of_mem hx
      omega

  have pos (n:ℕ) : 0< val n := (ensure n).1

  have val_inj : Function.Injective val := by
    intro i j he
    by_contra ne
    rcases lt_or_gt_of_ne ne with hl|hl
    · exact (ensure j).2.1 ((hist_mem ..).mpr ⟨i,hl,he⟩)
    · exact (ensure i).2.1 ((hist_mem ..).mpr ⟨j,hl,he.symm⟩)

  have window (n:ℕ) : quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1 :=
    ((elig_three ..).mp (ensure _)).2.2

  have selection {n x:ℕ} (xp:0< x) (nu:∀i< n+3,val i≠x)
      (rule:quad (val n) (val (n+1)) (val (n+2)) x=1) : val (n+3)≤ x :=
    selected_le ((elig_three ..).mpr ⟨xp,fun h => by obtain ⟨i,hi,e⟩ := (hist_mem ..).mp h;exact nu i hi e,rule⟩)

  have eventually_large (B:ℕ) : ∃N,∀n≥ N,B< val n := by
    classical
    let prior := fun r => if h:∃i,val i=r then Nat.find h else 0
    refine ⟨(range (B+1)).sup prior+1,?_⟩
    intro n hn
    by_contra! small
    have seen : ∃i,val i=val n := ⟨n,rfl⟩
    have e : val (prior (val n))=val n := by
      dsimp only [prior]
      rw [dif_pos seen]
      exact Nat.find_spec seen
    have same := val_inj e
    have hb : prior (val n)≤(range (B+1)).sup prior := le_sup (mem_range.mpr (by omega))
    omega

  have used_iff {x N : ℕ} : x ∈ used N ↔ ∃ i < N, val i = x := by
    simp [used]

  have used_card (N : ℕ) : (used N).card = N := by
    unfold used; rw [card_image_of_injective _ val_inj,card_range]

  have used_pos {x N : ℕ} (h : x ∈ used N) : 0 < x := by
    obtain ⟨j,_,rfl⟩ := used_iff.mp h
    exact pos _

  have force {n x N : ℕ} (hn : n+3 < N) (hx : 0 < x) (hl : x < val (n+3))
      (h : quad (val n) (val (n+1)) (val (n+2)) x = 1) : x ∈ used N := by
    by_contra hh
    exact not_le.mpr hl (selection hx (fun i hi he => hh (used_iff.mpr ⟨i,by omega,he⟩)) h)

  have edge_mono {a b : ℕ} (h : a ∣ b) (v : ℕ) (hv : 0 < v) :
      edge v a ≤ edge v b := by
    by_cases hz : edge v b = 0
    · have hc := (edge_cop hv hz).coprime_dvd_right h
      rw [cop_edge hc]
      omega
    have := edge_bound v a
    omega

  have common_edge {p v m : ℕ} (hp : 1 < p) (h : p ∣ v) (g : p ∣ m) (hv : 0 < v) :
      edge v m = 1 := by
    by_contra he
    have := edge_bound v m
    exact Nat.not_coprime_of_dvd_of_dvd hp h g (edge_cop hv (by omega))

  have no_missing_window {m : ℕ} (hm : Missing m) (n : ℕ) (h : m < val (n+3)) :
      quad (val n) (val (n+1)) (val (n+2)) m ≠ 1 := by
    intro he
    exact not_le.mpr h (selection hm.1 (fun i _ => hm.2 i) he)

  have support_edge {m b : ℕ} (h : Supports m b) (v : ℕ) (hv : 0 < v) :
      edge v m ≤ edge v b := by
    by_cases he : v.Coprime m
    · rw [cop_edge he];omega
    obtain ⟨q,hq,hd,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    rw [common_edge hq.one_lt hd (h q hq hg) hv]
    exact edge_bound _ _

  /- If all the prime factors occur together far out, one of the next three windows frees the
  corresponding factor. This is the expiration argument of @mariebks. -/

  have no_late_support {m : ℕ} (hm : Missing m) {n : ℕ}
      (h : ∀ i ≥ n+3, m < val i) : ¬ Supports m (val (n+3)) := by
    intro hd
    have hm1 : 1 < m := by
      have hne := hm.2 0
      rw [initial.1] at hne
      have := hm.1
      omega
    obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd hm1.ne'
    have d := common_edge hr.one_lt (hd r hr hrm) hrm (pos _)
    have a := support_edge hd (val n) (pos _)
    have b := support_edge hd (val (n+1)) (pos _)
    have c := support_edge hd (val (n+2)) (pos _)
    have e := support_edge hd (val (n+4)) (pos _)
    have f := support_edge hd (val (n+5)) (pos _)
    rw [sym_edge (val (n+4)) (val (n+3))] at e
    rw [sym_edge (val (n+5)) (val (n+3))] at f
    have w := window n
    have x := window (n+1)
    have y := window (n+2)
    have w0 := no_missing_window hm n (h _ le_rfl)
    have w1 := no_missing_window hm (n+1) (h _ (by omega))
    have w2 := no_missing_window hm (n+2) (h _ (by omega))
    have w3 := no_missing_window hm (n+3) (h _ (by omega))
    norm_num only [quad,tri,Nat.add_assoc] at w x y w0 w1 w2 w3
    omega

  have no_late_multiple {m : ℕ} (hm : Missing m) {n : ℕ}
      (h : ∀ i ≥ n+3, m < val i) : ¬m ∣ val (n+3) := by
    intro hd
    exact no_late_support hm h (fun _ _ he => he.trans hd)

  have eventually_no_support {m : ℕ} (hm : Missing m) :
      ∃ i, ∀ j ≥ i, ¬ Supports m (val j) := by
    obtain ⟨N,hN⟩ := eventually_large m
    refine ⟨N+3,fun j hj => ?_⟩
    have h := no_late_support hm (n:=j-3) (fun i hi => hN i (by omega))
    rwa [show j-3+3=j by omega] at h

  have eventually_free {m : ℕ} (hm : Missing m) : ∃ i, ∀ j ≥ i, ¬m ∣ val j := by
    obtain ⟨N,hN⟩ := eventually_large m
    refine ⟨N+3,fun j hj => ?_⟩
    have h := no_late_multiple hm (n:=j-3) (fun i hi => hN i (by omega))
    rwa [show j-3+3=j by omega] at h

  have mask_pos (n : ℕ) : 0 < mask n :=
    Nat.mul_pos (Nat.mul_pos (pos _) (pos _)) (pos _)

  have factors {p n : ℕ} (hp : p.Prime) : p ∣ mask n ↔
      p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2) := by
    unfold mask; rw [hp.dvd_mul,hp.dvd_mul,or_assoc]

  have edge_mul (a b z : ℕ) (ha : 0 < a) (hz : z.Coprime a) :
      edge a (z*b) = edge a b := by
    rw [sym_edge,rm_edge hz ha,sym_edge]

  have fits_scale {n r z : ℕ} (hr : Fits n r) (hz : z.Coprime (mask n)) :
      Fits n (z*r) := by
    unfold mask at hz; rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at hz
    unfold Fits quad
    rw [edge_mul _ _ z (pos _) hz.1.1,edge_mul _ _ z (pos _) hz.1.2,
      edge_mul _ _ z (pos _) hz.2]
    exact hr

  have clash_le (n : ℕ) : conflict n ≤ 1 := by
    have h := window n
    unfold quad at h
    unfold conflict
    omega

  have one_fits {n : ℕ} (h : conflict n = 1) : Fits n 1 := by
    unfold Fits quad
    rw [cop_edge (Nat.coprime_one_right _),cop_edge (Nat.coprime_one_right _),
      cop_edge (Nat.coprime_one_right _)]
    exact h

  have hit_fits {p n : ℕ} (hc : conflict n = 0) (hp : p.Prime) (hd : p ∣ mask n) :
      Fits n p := by
    unfold conflict tri at hc
    have ab := edge_cop (pos n) (show edge (val n) (val (n+1))=0 by omega)
    have ac := edge_cop (pos n) (show edge (val n) (val (n+2))=0 by omega)
    have bc := edge_cop (pos (n+1)) (show edge (val (n+1)) (val (n+2))=0 by omega)
    unfold Fits quad tri
    rw [hc,sym_edge (val n),sym_edge (val (n+1)),sym_edge (val (n+2)),
      prime_edge _ _ hp,prime_edge _ _ hp,prime_edge _ _ hp]
    rcases (factors hp).mp hd with a|b|c
    · have nb := hp.coprime_iff_not_dvd.mp (ab.coprime_dvd_left a)
      have nc := hp.coprime_iff_not_dvd.mp (ac.coprime_dvd_left a)
      simp [a,nb,nc]
    · have na := hp.coprime_iff_not_dvd.mp (ab.symm.coprime_dvd_left b)
      have nc := hp.coprime_iff_not_dvd.mp (bc.coprime_dvd_left b)
      simp [na,b,nc]
    · have na := hp.coprime_iff_not_dvd.mp (ac.symm.coprime_dvd_left c)
      have nb := hp.coprime_iff_not_dvd.mp (bc.symm.coprime_dvd_left c)
      simp [na,nb,c]

  have index_dvd {i n : ℕ} (hi : n ≤ i) (hj : i ≤ n+2) : val i ∣ mask n := by
    rcases (by omega : i=n ∨ i=n+1 ∨ i=n+2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · exact dvd_mul_left ..

  have val_gt_one {j : ℕ} (hj : 1 ≤ j) : 1 < val j := by
    have h1 := pos j
    have h2 : val j ≠ 1 := fun e => (show j ≠ 0 by omega) (val_inj (e.trans initial.1.symm))
    omega

  have entry_free {n p : ℕ} (hp : p.Prime)
      (he : ∀ j < n+3, ¬ p ∣ val j) : p.Coprime (mask n) := by
    rw [hp.coprime_iff_not_dvd, factors hp]
    exact fun h => h.elim (he _ (by omega))
      (fun e => e.elim (he _ (by omega)) (he _ (by omega)))

  /- An unused prime with no earlier multiple can itself be selected
  whenever the old triple already contributes the required edge. -/

  have entry_le {i p : ℕ} (hp : p.Prime) (he : ∀ j < i, ¬ p ∣ val j)
      (hc : 3 ≤ i → conflict (i-3) = 1) : val i ≤ p := by
    have hu : ∀ j < i, val j ≠ p := by
      intro j hj h
      exact he j hj (by rw [h])
    by_cases hi : 3 ≤ i
    · obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
      have ho : conflict n = 1 := by simpa using hc hi
      have hf := fits_scale (one_fits ho) (entry_free hp he)
      rw [mul_one] at hf
      exact selection hp.pos hu hf
    · apply selected_le
      refine ⟨hp.pos, ?_, ?_⟩
      · intro h
        obtain ⟨j,hj,e⟩ := (hist_mem i p).mp h
        exact hu j hj e
      · rw [hist_len]
        exact fun h => (hi h).elim

  have entry_first (h : Entry) {i : ℕ} (hi : (val i).Prime) :
      ∀ j < i, ¬ val i ∣ val j := by
    have ex : ∃ j, val i ∣ val j := ⟨i,dvd_refl _⟩
    have he : ∀ j < Nat.find ex, ¬ val i ∣ val j := fun j hj => Nat.find_min ex hj
    have hd := Nat.find_spec ex
    have hl := entry_le hi he (h _ _ hi hd he)
    have e := val_inj (Nat.le_antisymm hl (Nat.le_of_dvd (pos _) hd))
    rwa [e] at he

  have prime_order (h : Entry) :
      ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j := by
    intro i j hij hi hj
    have hc := h i (val i) hi (dvd_refl _) (entry_first h hi)
    have hl := entry_le (i:=i) hj (fun k hk => entry_first h hj k (hk.trans hij)) hc
    exact lt_of_le_of_ne hl (fun e => hij.ne (val_inj e))

  /- In a clean triple, a new prime enters together with the least prime
  factor of the mask. Each product with a mask prime is an unused candidate. -/

  have mixed {n p : ℕ} (hp : p.Prime) (hd : p ∣ val (n+3))
      (he : ∀ j < n+3, ¬ p ∣ val j) (h0 : conflict n = 0) :
      ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
        ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s := by
    have hfree := entry_free hp he
    have upper (s : ℕ) (hs : s.Prime) (hd' : s ∣ mask n) : val (n+3) ≤ p*s := by
      apply selection (Nat.mul_pos hp.pos hs.pos) _ (fits_scale (hit_fits h0 hs hd') hfree)
      intro j hj hj'
      exact he j hj (by rw [hj']; exact dvd_mul_right ..)
    have hnc : ¬ (val (n+3)).Coprime (mask n) := by
      intro hc
      unfold mask at hc; rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hc
      have hw := window n
      unfold conflict at h0
      unfold quad at hw
      rw [h0,cop_edge hc.1.1.symm,cop_edge hc.1.2.symm,cop_edge hc.2.symm] at hw
      omega
    obtain ⟨r,hr,hrd,hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpr : p.Coprime r := hfree.coprime_dvd_right hrm
    have hl := Nat.le_of_dvd (pos _) (hpr.mul_dvd_of_dvd_of_dvd hd hrd)
    refine ⟨r,hr,hrm,Nat.le_antisymm (upper r hr hrm) hl,?_⟩
    intro s hs hd'
    exact Nat.le_of_mul_le_mul_left (hl.trans (upper s hs hd')) hp.pos

  exact ⟨@sym_edge, @edge_bound, @cop_edge, @edge_cop, @prime_edge, @initial, @pos, @val_inj, @window, @selection, @eventually_large, @used_iff, @used_card, @used_pos, @force, @edge_mono, @common_edge, @no_missing_window, @support_edge, @eventually_no_support, @eventually_free, @mask_pos, @factors, @fits_scale, @clash_le, @one_fits, @hit_fits, @index_dvd, @val_gt_one, @entry_le, @prime_order, @mixed⟩

end CleanStep
namespace OMA.R_oeis_a354732_R3

open CleanStep OMA.S_oeis_a354732

/-- A prime dividing a label for the first time is itself that label. -/
def H1 : Prop :=
  ∀ i p : ℕ, Nat.Prime p → p ∣ a (i+1) → (∀ j < i, ¬p ∣ a (j+1)) → a (i+1) = p

/-- At arbitrarily accurate scales a fresh prime is at most N + N/A.
Each sufficiently late position in the prefix has three consecutive
labels at most that prime among the preceding R² - 1 terms. -/
def H2 : Prop :=
  ∀ A T : ℕ, 1 ≤ A → ∃ R N p : ℕ, T ≤ R ∧ R^8 ≤ N ∧ N ≤ 2*R^8 ∧
    p ≤ N + N/A ∧ p.Prime ∧ (∀ j < N, ¬p ∣ a (j+1)) ∧
    ∀ j < N, R^2 + 3 ≤ j → ∃ t, j < t + R^2 ∧ t+2 < j ∧
      a (t+1) ≤ p ∧ a (t+2) ≤ p ∧ a (t+3) ≤ p


/-- High outputs have small total count under the short gap condition. -/
def H3 : Prop :=
  (∀ i p : ℕ, Nat.Prime p → p ∣ a (i+1) → (∀ j < i, ¬p ∣ a (j+1)) → a (i+1) = p) →
  ∃ T : ℕ, ∀ R N p : ℕ, T ≤ R → 4 ≤ R → p ≤ 4*R^8 → p.Prime →
    (∀ i < N, ¬ p ∣ a (i+1)) →
    (∀ j < N, R^2 + 3 ≤ j → ∃ t, j < t + R^2 ∧ t+2 < j ∧
      a (t+1) ≤ p ∧ a (t+2) ≤ p ∧ a (t+3) ≤ p) →
    ((Finset.range N).filter fun i => p < a (i+1)).card ≤ 8*R^7

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354732.main := by
  intro single base upper
  let v (i : ℕ) := a (i+1)
  let hi (N p : ℕ) := (range N).filter fun i => p < v i
  obtain ⟨_,_,_,_,_,_,pos,inj,_,_,_,_,_,_,_,_,_,_,_,_,free,_,_,_,_,_,_,_,_,_,ord,mix⟩ :=
    greedyWindows
  obtain ⟨T,ts⟩ := upper single
  have holes (N p m t : ℕ) (hm : 0 < m) (hmul : ∀ i ≥ t, ¬m ∣ v i) :
      N + N / m ≤ max p N + t + (hi N p).card := by
    let I := (range N).filter fun i => t ≤ i ∧ v i ≤ p
    let D := (Icc 1 (N/m)).image (fun j => m*j)
    have incl : range N ⊆ I ∪ range t ∪ hi N p := by
      intro i hi'
      simp only [I,hi,mem_union,mem_filter,mem_range] at *
      omega
    have b := (card_le_card incl).trans (card_union_le _ _)
    have c := card_union_le I (range t)
    rw [card_range] at b c
    have dis : Disjoint (I.image v) D := by
      apply disjoint_left.mpr
      intro x h g
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨j,_,hj⟩ := mem_image.mp g
      exact hmul i (mem_filter.mp hi).2.1 ⟨j,hj.symm⟩
    have sub : I.image v ∪ D ⊆ Icc 1 (max p N) := by
      intro x hx
      apply mem_Icc.mpr
      rcases mem_union.mp hx with a | b
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp a
        exact ⟨pos i,(mem_filter.mp hi).2.2.trans (le_max_left ..)⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp b
        have jh := mem_Icc.mp hj
        exact ⟨Nat.mul_pos hm jh.1, (Nat.mul_le_mul_left m jh.2).trans
          ((Nat.mul_div_le N m).trans (le_max_right ..))⟩
    have e := card_le_card sub
    have n : Function.Injective (fun j => m*j) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hm he
    dsimp only [D] at e
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,
      card_image_of_injective _ n,Nat.card_Icc,Nat.card_Icc] at e
    omega
  have covered {m : ℕ} (hm : 0 < m) : ∃ i, v i = m := by
    by_contra! miss
    obtain ⟨t,none⟩ := free ⟨hm,miss⟩
    obtain ⟨R,N,p,hR,lb,ub,le,pr,hp,rg⟩ := base (2*m) (T+4+2*m*(t+10)) (by omega)
    have ge : 4 ≤ R := by omega
    have bd : p ≤ 4*R^8 := by have := Nat.div_le_self N (2*m);omega
    have small : (hi N p).card ≤ 8*R^7 := ts R N p (by omega) ge bd pr hp rg
    have large := holes N p m t hm none
    have rh : 1 ≤ R^7 := Nat.one_le_pow _ _ (by omega)
    have plus : t+8*R^7+1 ≤ N / (2*m) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have aux := Nat.mul_le_mul_left (R^7) (show 2*m*(t+10) ≤ R by omega)
      have aux' := Nat.mul_le_mul_left (2*m*(t+1)) rh
      nlinarith
    have twice : 2*(N/(2*m)) ≤ N/m := by
      rw [Nat.le_div_iff_mul_le hm]
      convert Nat.div_mul_le_self N (2*m) using 1
      ring
    omega
  constructor
  · refine ⟨?_,?_,?_⟩
    · rintro (_|i) hi
      · exact (Nat.not_succ_le_zero _ hi).elim
      exact pos i
    · rintro (_|i) hi (_|j) hj he
      · exact (Nat.not_succ_le_zero _ hi).elim
      · exact (Nat.not_succ_le_zero _ hi).elim
      · exact (Nat.not_succ_le_zero _ hj).elim
      exact congrArg Nat.succ (inj (show v i = v j from he))
    · intro m hm
      obtain ⟨i,hi⟩ := covered (show 0 < m from hm)
      exact ⟨i+1,Nat.succ_pos _,hi⟩
  · rintro (_|i) (_|j) hi hj pi pj
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hi).elim
    · omega
    refine ord ?_ i j (by omega) pi pj
    intro k q pr div fresh
    have eq := single k q pr div fresh
    intro he
    obtain ⟨n,rfl⟩ : ∃ n, k = n+3 := ⟨k-3,by omega⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cl,_⟩ := greedyWindows
    have c := cl n
    by_contra hn
    obtain ⟨r,rr,_,e,_⟩ := mix pr div fresh (by omega)
    change a (n+3+1) = q*r at e
    rw [eq] at e
    nlinarith [pr.pos,rr.one_lt]

end OMA.R_oeis_a354732_R3

