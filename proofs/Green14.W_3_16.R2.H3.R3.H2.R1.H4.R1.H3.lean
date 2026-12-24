import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1

-- Credit: @vavo

namespace A
def F0 {α} (K v:ℕ) (f:ℕ→α):α:=Nat.rec (f 0) (fun m _=>f (m.succ.div K)) ((v.mul K).add (v.mod K.pred))
lemma F1 {α} K v (f:ℕ→α) (h:1<K):F0 K v f=f v:=by
  have h n:(Nat.rec (f 0) (fun m _=>f (m.succ.div K)) n:α)=f (n/K):=by cases n <;> simp <;> rfl
  rw [F0,h]
  congr 1
  change (v*K+v%(K-1))/K=v
  rw [mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt ((Nat.mod_lt _ (by omega)).trans (by omega)),add_zero]
def F {α}:ℕ→(ℕ→α)→α:=F0 18446744073709551616
def C {α} (b:Bool) (x y:α):α:=Bool.rec y x b
@[simp] lemma F_ {α} v (f:ℕ→α):F v f=f v:=F1 _ v f (by decide)
@[simp] lemma C_ {α} b (x y:α):C b x y=if b then x else y:=by cases b <;> rfl
variable (N k D:ℕ)
def p (i:ℕ):=Nat.pow 2 (i.mul 10)
def o (n:ℕ):=((p n).sub 1).div 1023
def md (d:ℕ):ℕ:=Nat.rec 0 (fun t r=>r.lor (p (t.mul d))) k.succ
def su (f:ℕ→ℕ) (n:ℕ):ℕ:=Nat.rec 0 (fun d r=>r.add (f d)) n
def M1:=su (fun d=>(md k d.succ).mul (p (N.mul d))) D
def M3:=su (fun d=>(o (N.sub (k.mul d.succ))).mul (p ((N.mul d).add (k.mul d.succ)))) D
def le (m q:ℕ):=(((o (N.mul D.succ)).mul (q.add 512)).sub m).land ((M3 N k D).mul 512)
def lg (P r n m:ℕ):=((su (fun i=>i.mul (Nat.pow 2 (((Nat.pow 2 ((i.mul 10).add r)).mod P).mul 16))) n).shiftRight (((m.xor (m.land (m.sub 1))).mod P).mul 16)).mod 65536
abbrev S:=ℕ→ℕ→ℕ→ℕ→ℕ→Bool
def bl (x:ℕ) (s:S):S:=fun T B V W E=>F (T.sub (T.land (p x))) fun T=>F (B.lor (p x)) fun B=>s T B V W E
def ba (x V W E:ℕ):=(((V.shiftLeft (x.mul 20)).shiftRight (N.mul 10)).lor ((W.shiftRight (x.mul 10)).lor (E.shiftLeft (x.mul 5)))).land (o N)
def r1 (s:S) (b x T B V W E:ℕ):=F (T.sub (T.land b)) fun T=>F (B.lor b) fun B=>F (V.lor (p (N.sub x))) fun V=>F (W.lor (p (x.mul 2))) fun W=>F (E.lor (Nat.pow 2 (x.mul 5))) fun E=>s T B V W E
def rd (x:ℕ) (s:S):S:=fun T B V W E=>(((E.shiftRight (x.mul 5)).mod 2).beq 0).and (r1 N s (ba N x V W E) x (T.add ((p x).mul 6)) B V W E)
def pick (T:ℕ):=F (Nat.rec (motive:=fun _=>ℕ) 0 (fun c w=>(w.mul 3).add ((le N k D (T.mul (M1 N k D)) c.succ.succ).div 512)) 5) fun w=>F (su (fun d=>(((w.shiftRight ((N.mul d).mul 10)).mod (p N)).mul (md k d.succ)).shiftRight ((k.mul d.succ).mul 10)) D) fun q=>F (Nat.rec (T.land (o N)) (fun t c=>F c fun c=>F (c.land (q.shiftRight (Nat.sub 9 t))) fun e=>C (e.beq 0) c e) 10) fun c=>lg 479 0 N c
def mi (B q:ℕ):=F (((md k (q.div N).succ).shiftLeft (((q.mod N).sub (k.mul (q.div N).succ)).mul 10))) fun L=>L.xor (L.land B)
def r2 (s:S) (T B V W E x:ℕ):=(x.blt N).and ((rd N x s T B V W E).and (bl x s T B V W E))
def r4 (s:S) (T B V W E m x:ℕ):=(m.beq (p x)).and (rd N x s T B V W E)
def r3 (s:S) (T B V W E q m:ℕ):=((((q.mod N).sub (k.mul (q.div N).succ)).add (k.mul (q.div N).succ)).blt N).and (C (m.beq 0) true (F (lg 479 0 N m) (r4 N s T B V W E m)))
def r5 (s:S) (T B V W E u:ℕ):=C (u.beq 0) (F (pick N k D T) (r2 N s T B V W E)) (F (lg 7159 9 (N.mul D) u) fun q=>F (mi N k B q) (r3 N k s T B V W E q))
def run:ℕ→S:=Nat.rec (fun _ _ _ _ _=>false) fun _ i T B V W E=>r5 N k D i T B V W E (le N k D (T.mul (M1 N k D)) 1)
variable {N k D} {c:ℕ→Bool} {s:S}
def Bl (N:ℕ) (c:ℕ→Bool) (B:ℕ):=∀i<N,B.testBit (i*10)=true→c i=false
def I (N:ℕ) (c:ℕ→Bool) (E:ℕ) (f:ℕ→ℕ) (M:ℕ):=∀i,M.testBit i=true→∃y<N,c y=true∧i=f y∧E.testBit (y*5)=true
def Sd (N:ℕ) (c:ℕ→Bool) (s:S):=∀T B V W E,Bl N c B→I N c E (fun y=>(N-y)*10) V→I N c E (·*2*10) W→I N c E (·*5) E→s T B V W E=false
lemma nn (a b:ℕ):a.add b=a+b∧a.mul b=a*b∧a.sub b=a-b∧a.lor b=a|||b∧a.land b=a&&&b∧a.xor b=a^^^b∧a.shiftLeft b=a<<<b∧a.shiftRight b=a>>>b∧a.pow b=a^b∧a.div b=a/b∧a.mod b=a%b:=by simp only [HShiftLeft.hShiftLeft,HShiftRight.hShiftRight,HXor.hXor];trivial
lemma pt x i:(p x).testBit i=decide (x*10=i):=Nat.testBit_two_pow
lemma I1 {f E M x} (h:I N c E f M) (a:x<N) (b:c x=true) q (e:q=2^f x):I N c (E|||2^(x*5)) f (M|||q):=by
  intro i j
  rw [Nat.testBit_or,Bool.or_eq_true,e,Nat.testBit_two_pow,decide_eq_true_eq] at j
  rcases j with j|rfl
  · obtain ⟨y,k,l,m,n⟩:=h i j
    exact ⟨y,k,l,m,by simp [n]⟩
  · exact ⟨x,a,b,rfl,by simp⟩
lemma Bo {A B} (h:Bl N c A) (g:Bl N c B):Bl N c (A|||B):=by
  intro i j k
  rw [Nat.testBit_or,Bool.or_eq_true] at k
  exact k.elim (h i j) (g i j)
lemma bl_ {x} (h:c x=false) (H:Sd N c s):Sd N c (bl x s):=by
  intro T B V W E b v w e
  simp only [bl,F_]
  refine H _ _ _ _ _ (Bo b fun i _ j=>?_) v w e
  rw [pt,decide_eq_true_eq] at j
  rwa [show i=x by omega]
lemma rd_ (R:∀a d,0<d→a+2*d<N→¬(c a=true∧c (a+d)=true∧c (a+2*d)=true)) {x} (o:x<N) (h:c x=true) (H:Sd N c s):Sd N c (rd N x s):=by
  intro T B V W E b v w e
  simp only [rd,r1,ba,F_,nn]
  rw [Bool.and_eq_false_iff,or_iff_not_imp_left]
  intro g
  rw [Bool.not_eq_false] at g
  refine H _ _ _ _ _ (Bo b fun i j k=>?_) (I1 v o h _ rfl) (I1 w o h _ rfl) (I1 e o h _ rfl)
  have u:∀{y},E.testBit (y*5)=true→y≠x:=by
    rintro y i rfl
    rw [Nat.testBit_eq_decide_div_mod_eq,←Nat.shiftRight_eq_div_pow,Nat.eq_of_beq_eq_true g] at i
    simp at i
  have R:∀{y z m},y<N→z<N→c y=true→c m=true→y+z=2*m→y≠m→c z=false:=by
    intro y z m a b k l e n
    by_contra t
    rw [Bool.not_eq_false] at t
    rcases lt_or_gt_of_ne n with n|n
    · refine R y (m-y) (by omega) (by omega) ⟨k,?_,?_⟩
      · rwa [show y+(m-y)=m by omega]
      · rwa [show y+2*(m-y)=z by omega]
    · refine R z (y-m) (by omega) (by omega) ⟨t,?_,?_⟩
      · rwa [show z+(y-m)=m by omega]
      · rwa [show z+2*(y-m)=y by omega]
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at k
  rcases k.1 with k|k|k
  · obtain ⟨y,a,f,r,q⟩:=v _ k.2
    dsimp only at r
    exact R a j f h (by omega) (u q)
  · obtain ⟨y,a,f,r,q⟩:=w _ k
    dsimp only at r
    exact R o j h f (by omega) (u q).symm
  · obtain ⟨y,a,f,r,q⟩:=e _ k.2
    dsimp only at r
    by_contra t
    rw [Bool.not_eq_false] at t
    have:=R a o f t (by omega) (by have:=u q;omega)
    simp [h] at this
lemma mt {d t n} (h:t<n):(Nat.rec 0 (fun t r=>r.lor (p (t.mul d))) n:ℕ).testBit (t*d*10)=true:=by
  induction n with
  | zero=>omega
  | succ n i=>
    change (_|||p (n*d)).testBit _=true
    rw [Nat.testBit_or,pt,Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h|rfl
    · exact .inl (i h)
    · simp
lemma run_ (R:∀a d,0<d→a+2*d<N→¬(c a=true∧c (a+d)=true∧c (a+2*d)=true)) (Q:∀a d,0<d→a+k*d<N→¬∀t≤k,c (a+t*d)=false) n:Sd N c (run N k D n):=by
  induction n with
  | zero=>intro T B V W E _ _ _ _;rfl
  | succ n i=>
    intro T B V W E b v w e
    change r5 N k D (run N k D n) T B V W E _=false
    generalize run N k D n=s at *
    rw [r5,C_]
    split
    · rw [F_,r2,Bool.and_eq_false_iff,or_iff_not_imp_left,Bool.and_eq_false_iff]
      intro g
      cases h:c (pick N k D T)
      · exact .inr (bl_ h i _ _ _ _ _ b v w e)
      · exact .inl (rd_ R (by simpa using g) h i _ _ _ _ _ b v w e)
    simp only [F_,r3,mi]
    generalize lg _ _ _ _=q
    rw [Bool.and_eq_false_iff,or_iff_not_imp_left]
    have g:=(q.div N).succ_pos
    generalize (q.div N).succ=d at *
    generalize Nat.sub _ _=a
    intro l
    rw [Bool.not_eq_false,Nat.blt_eq] at l
    change a+k*d<N at l
    have q:=Q a d g l
    push Not at q
    obtain ⟨t,o,u⟩:=q
    have r:a+t*d<N:=by have:=Nat.mul_le_mul_right d o;omega
    have M:(((md k d).shiftLeft (a.mul 10)).xor (((md k d).shiftLeft (a.mul 10)).land B)).testBit ((a+t*d)*10)=true:=by
      have z:B.testBit ((a+t*d)*10)=false:=by
        by_contra q
        exact u (b _ r (by simpa using q))
      have:=mt (d:=d) (Nat.lt_succ_of_le o)
      simp only [nn,Nat.testBit_xor,Nat.testBit_and,z,Nat.testBit_shiftLeft]
      rw [show (a+t*d)*10-a*10=t*d*10 by omega,md,this]
      simp
    generalize Nat.xor _ _=m at M
    rw [C_]
    split
    · simp_all
    rw [r4,Bool.and_eq_false_iff,or_iff_not_imp_left,Bool.not_eq_false,Nat.beq_eq]
    generalize lg _ _ _ _=x
    rintro rfl
    rw [pt,decide_eq_true_eq] at M
    exact rd_ R (by omega) (by rw [show x=a+t*d by omega];simpa using u) i _ _ _ _ _ b v w e
def go (N k D:ℕ) (l:List (ℕ×Bool)):Bool:=l.foldr (fun q s=>C q.2 (rd N q.1 s) (bl q.1 s)) (run N k D 99) (o N) 0 0 0 0
lemma go_ {k} (D l) (H:go N k D l=true) (v:∀(b:Bool) a d,0<d→a+(if b then 2 else k)*d<N→¬∀t≤(if b then 2 else k),c (a+t*d)=b) (h:∀q∈l,q.1<N∧c q.1=q.2):False:=by
  have R:∀a d,0<d→a+2*d<N→¬(c a=true∧c (a+d)=true∧c (a+2*d)=true):=fun a d g l⟨i,j,k⟩=>v true a d g l fun t h=>by
    have:t=0∨t=1∨t=2:=by
      change t≤2 at h
      omega
    rcases this with rfl|rfl|rfl <;> simpa
  have e {f}:I N c 0 f 0:=fun i h=>by simp at h
  have:Sd N c (l.foldr (fun q s=>C q.2 (rd N q.1 s) (bl q.1 s)) (run N k D 99)):=by
    clear H
    have z:Sd N c (run N k D 99):=run_ R (v false) _
    generalize run N k D 99=r at *
    induction l with
    | nil=>exact z
    | cons q l i=>
      have i:=i fun q m=>h q (by simp [m])
      obtain ⟨a,b⟩:=h q (by simp)
      rw [List.foldr,C_]
      split
      · exact rd_ R a (by simp_all) i
      · exact bl_ (by simp_all) i
  have K {s:S} (h:Sd N c s) (g:s (o N) 0 0 0 0=true):False:=by
    have z:=h (o N) 0 0 0 0 (fun i _ h=>by simp at h) e e e
    simp [z] at g
  exact K this H
def Z (n w:ℕ):=(110+n,false)::(127-n,false)::(List.range n).flatMap fun j=>[(110+j,w.testBit j),(127-j,!w.testBit j)]
set_option maxHeartbeats 0 in
lemma g {w} (h:w∈[9,11,13,19,37,41,45,51]) b:go 238 15 15 ((99,b)::Z 6 w)=true:=by fin_cases h <;> cases b <;> decide +kernel
end A
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1.H3:=by
  rintro c w o h x y ⟨a,b,e,f⟩ v
  refine A.go_ _ _ (A.g (w:=w) ?_ (c 99)) (c:=c) (fun b a d g l=>v b ⟨a,by omega⟩ ⟨d,by cases b <;> simp at l <;> omega⟩ g l) ?_
  · change w∈[9,11,12,13,18,19,22,25,26,27,36,37,38,41,44,45,50,51,52,54] at h
    simp at h ⊢
    omega
  · simp only [A.Z,List.mem_cons,List.mem_flatMap,List.mem_range]
    rintro q (rfl|rfl|rfl|⟨j,l,rfl|rfl|h⟩)
    · simp
    · simpa
    · simpa
    · exact ⟨by simp;omega,f j l⟩
    · have e:=e j l
      rw [f j l] at e
      exact ⟨by simp;omega,by simpa using Bool.eq_not.2 e.symm⟩
    · cases h
