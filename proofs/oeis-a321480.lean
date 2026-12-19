import OMAStatements.S_oeis_a321480
open OMA.S_oeis_a321480 (a noz)
private def strip (l:List ℕ):ℕ:=
 Nat.ofDigits 10 (l.filter (fun d=>d ≠ 0))
private lemma zc (l:List ℕ):strip (0::l)=strip l:=by
 unfold strip
 rw [List.filter_cons_of_neg (by decide)]
private lemma nc (d:ℕ) (l:List ℕ) (hd:d ≠ 0):
  strip (d::l)=d+10*strip l:=by
 unfold strip
 rw [List.filter_cons_of_pos (p:=fun e:ℕ=>decide (e ≠ 0)) (decide_eq_true hd),
  Nat.ofDigits_cons]
private lemma sb (l:List ℕ) (h:∀ d ∈ l,d<10):
  strip l=Nat.ofDigits 10 l ∨ 5*strip l+4 ≤ Nat.ofDigits 10 l:=by
 induction l with
 | nil=>exact Or.inl rfl
 | cons d l ih=>
  have hd:=h d (by simp)
  specialize ih (fun e he=>h e (by simp [he]))
  have hl:strip l ≤ Nat.ofDigits 10 l:=by omega
  by_cases hz:d=0
  · subst d
    rw [zc,Nat.ofDigits_cons,Nat.zero_add]
    omega
  · rw [nc d l hz,Nat.ofDigits_cons]
    omega
private lemma nb (m:ℕ):noz m=m ∨ 5*noz m+4 ≤ m:=by
 simpa only [strip,noz,Nat.ofDigits_digits] using
  sb (Nat.digits 10 m) (fun d hd=>Nat.digits_lt_base (by decide) hd)
private lemma nl (m:ℕ):noz m ≤ m:=by
 have:=nb m
 omega
private lemma tz {m:ℕ} (hm:100 ≤ m) (hz:m%100<10):
  noz m < m := by
 have e:m / 10%10=0:=by omega
 have hd:m / 10 ≠ 0:=by omega
 have hp:noz (m / 100) ≤ m / 100:=nl _
 have div:m / 10 / 10=m / 100:=by omega
 change strip (Nat.digits 10 m) < m
 rw [Nat.digits_eq_cons_digits_div (by decide) (by omega:m ≠ 0),
  Nat.digits_eq_cons_digits_div (by decide) hd,e,div]
 by_cases hu:m%10=0
 · rw [hu,zc,zc]
   change noz (m / 100) < m
   omega
 · rw [nc _ _ hu,zc]
   change m%10+10*noz (m / 100) < m
   omega
private def T (k:ℕ):ℕ → ℕ
 | 0=>0
 | t+1=>T k t+(k-t)
private def S (k:ℕ) (x:ℕ):ℕ → ℕ
 | 0=>x
 | t+1=>noz (k-t+S k x t)
private lemma tl (k t:ℕ):T k t ≤ t*k:=by
 induction t with
 | zero=>simp [T]
 | succ t ih=>
  rw [T,Nat.succ_mul]
  omega
private lemma td (k t:ℕ) (ht:t ≤ k):
  2*T k t+t*t=2*k*t+t:=by
 induction t with
 | zero=>simp [T]
 | succ t ih=>
  specialize ih (by omega)
  have hsub:k-t+t=k:=by omega
  rw [T]
  calc
   2*(T k t+(k-t))+(t+1)*(t+1)=
     (2*T k t+t*t)+2*(k-t+t)+1:=by ring
   _ = 2*k*(t+1)+(t+1):=by rw [ih,hsub];ring
private lemma ab (k x t:ℕ):
  S k x t=x+T k t ∨ 5*S k x t ≤ x+5*T k t:=by
 induction t with
 | zero=>exact Or.inl (by simp [S,T])
 | succ t ih=>
  have h:=nb (k-t+S k x t)
  simp only [S,T]
  omega
private lemma sl (k x t:ℕ):S k x t ≤ x+T k t:=by
 have:=ab k x t
 omega
private lemma early (k x s t:ℕ) (hst:s ≤ t)
  (h:S k x t=x+T k t):S k x s=x+T k s:=by
 induction t with
 | zero=>simpa [show s=0 by omega] using h
 | succ t ih=>
  by_cases he:s=t+1
  · simpa [he] using h
  apply ih (by omega)
  have hle:=sl k x t
  have hn:=nl (k-t+S k x t)
  simp only [S,T] at h
  omega
private lemma time (k x:ℕ) (hk:205 ≤ k):
  ∃ t,0<t ∧ t ≤ 205 ∧ (x+T k t)%100<10:=by
 let r:=k%5
 let q:=k / 5
 let j:=10-(x+T k r)%100 / 10
 have hkr:k=r+5*q:=by dsimp [r,q];omega
 have hr:r<5:=by dsimp [r];omega
 have hj:0<j ∧ j ≤ 10:=by dsimp [j];omega
 let t:=r+20*j
 have ht:0<t ∧ t ≤ 205:=by dsimp [t];omega
 refine ⟨t,ht.1,ht.2, ?_⟩
 have hq:2*j ≤ q:=by omega
 obtain ⟨p,hp⟩:=Nat.exists_eq_add_of_le hq
 have H:=td k t (by omega)
 have R:=td k r (by omega)
 have he:2*T k t=2*T k r+20*j+200*(j*p):=by
  have e:2*k*t+t+r*r=
    (2*k*r+r)+t*t+20*j+200*(j*p):=by
   dsimp [t]
   rw [hkr,hp]
   ring
  omega
 have he':T k t=T k r+10*j+100*(j*p):=by omega
 rw [he']
 dsimp [j]
 omega
private lemma block (k x:ℕ) (hk:205 ≤ k) (hx:100 ≤ x):
  5*S k x 205 ≤ x+5*T k 205:=by
 rcases ab k x 205 with he | hb
 · obtain ⟨t,ht0,ht,hz⟩:=time k x hk
   cases t with
   | zero=>omega
   | succ t=>
    have hnext:=early k x (t+1) 205 ht he
    have hprev:=early k x t 205 (by omega) he
    rw [S,hprev,T,show k-t+(x+T k t)=
     x+(T k t+(k-t)) by omega] at hnext
    have hlt:=tz (by omega:100 ≤ x+T k (t+1)) hz
    rw [T] at hlt
    exact False.elim (hlt.ne hnext)
 · exact hb
private def F:ℕ → ℕ → ℕ
 | 0,x=>x
 | k+1,x=>F k (noz (k+1+x))
private lemma splitF (k x t:ℕ) (ht:t ≤ k):
  F k x=F (k-t) (S k x t):=by
 induction t with
 | zero=>simp [S]
 | succ t ih=>
  rw [ih (by omega)]
  have e:k-t=(k-(t+1))+1:=by omega
  conv_lhs => rw [e,F, ← e]
  rfl
private lemma bound (k x:ℕ) (hx:x ≤ 1000*(k+205)):
  F k x ≤ 500000:=by
 induction k using Nat.strong_induction_on generalizing x with
 | h k ih=>
  by_cases hk:k<205
  · rw [splitF k x k le_rfl]
    simp only [Nat.sub_self,F]
    have h:=sl k x k
    have hs:=tl k k
    have hkk:=Nat.mul_le_mul hk.le hk.le
    omega
  · rw [splitF k x 205 (by omega)]
    apply ih (k-205) (by omega)
    have hs:=tl k 205
    by_cases hsmall:x<100
    · have h:=sl k x 205
      omega
    · have h:=block k x (by omega) (by omega)
      omega
private lemma foldS (k x t:ℕ):
  S k x t=
   (List.range t).foldl (fun acc i=>noz (k-i+acc)) x:=by
 induction t with
 | zero=>rfl
 | succ t ih=>rw [S,List.range_succ,List.foldl_append, ← ih];rfl
theorem OMA.solution : type_of% @OMA.S_oeis_a321480.main := by
 refine ⟨500000,fun n=>?_⟩
 by_cases hn:n=0
 · simp [a,hn]
 · rw [a,if_neg hn, ← foldS, ← show F (n-1) n=
    S (n-1) n (n-1) by
     simpa [F] using splitF (n-1) n (n-1) le_rfl]
   exact bound (n-1) n (by omega)
