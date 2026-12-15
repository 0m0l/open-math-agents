import OMAStatements.S_oeis_a225557
namespace OMA.S_oeis_a225557.Work
open Filter
open scoped Classical
abbrev YY:Prop:=
  Filter.Tendsto (fun n:ℕ=>(longestMate n:ℝ) / n)
    Filter.atTop (nhds (11 / 4:ℝ))
def Jt {n:ℕ} (p:Position n) (m:ℕ):Prop:=
  IsLeast {k:ℕ | matesWithin k p} m
lemma WE (n:ℕ):Finite (Position n):=by
  let f:Position n→Square n × Square n × (Fin 2→Option (Square n)):=
    fun p=>(p.whiteKing,p.blackKing,p.bishop)
  apply Finite.of_injective f
  intro p q h
  cases p
  cases q
  simp_all [f]
lemma WF {n:ℕ}{p:Position n}{a b:ℕ}
    (ha:Jt p a) (hb:Jt p b):a=b:=by
  exact le_antisymm (ha.2 hb.1) (hb.2 ha.1)
lemma WG {n a:ℕ}{p:Position n}
    (ha:matesWithin a p):∃ m,Jt p m:=by
  let h:∃ k,matesWithin k p:=⟨a,ha⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hk=>Nat.find_min' h hk⟩
def Initial {n:ℕ} (p:Position n):Prop:=
  p.legal∧¬ p.blackInCheck∧
    ∃ b c,p.bishop 0=some b∧p.bishop 1=some c∧squareColor b≠squareColor c
lemma WH (n:ℕ):
    {m:ℕ | ∃ p:Position n,Initial p∧Jt p m}.Finite:=by
  let _:=WE n
  classical
  let F:Position n→ℕ:=fun p=>
    if h:∃ m,Jt p m then Classical.choose h else 0
  apply Set.Finite.subset (Set.finite_range F)
  rintro m ⟨p,_,hp⟩
  refine ⟨p,?_⟩
  simp only [F,dif_pos (show ∃ k,Jt p k from ⟨m,hp⟩)]
  exact WF (Classical.choose_spec ⟨m,hp⟩) hp
lemma WI {n m:ℕ}{p:Position n}
    (hInit:Initial p) (hOpt:Jt p m):m≤longestMate n:=by
  have hSet:{m:ℕ | ∃ p:Position n,Initial p∧Jt p m} =
      {m:ℕ | ∃ p:Position n,p.legal∧¬ p.blackInCheck∧
        (∃ b c,p.bishop 0=some b∧p.bishop 1=some c∧squareColor b≠squareColor c)∧
        IsLeast {k:ℕ | matesWithin k p} m}:=by
    ext j
    simp [Initial,Jt,and_assoc]
  unfold longestMate
  rw [← hSet]
  exact le_csSup (WH n).bddAbove ⟨p,hInit,hOpt⟩
lemma WJ {c:ℝ} (hc:11 / 4 < c)
    (h:∀ N:ℕ,∃ n:ℕ,N≤n∧c≤(longestMate n:ℝ) / n):
    ¬ YY:=by
  intro ht
  have hEvent:∀ᶠ n:ℕ in atTop,(longestMate n:ℝ) / n < c:=
    ht.eventually (gt_mem_nhds hc)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hEvent
  obtain ⟨n,hn,hLow⟩:=h N
  exact (not_lt_of_ge hLow) (hN n hn)
lemma Jl {n:ℕ}{p q:Square n}{occupied:Square n→Prop}
    (h:bishopStep p q occupied):squareColor p=squareColor q:=by
  have h₁:=h.2.1
  unfold squareColor
  unfold distance at h₁
  simp only [Nat.max_def,Nat.min_def] at h₁
  split_ifs at h₁ <;> omega
def UC {n:ℕ} (p:Position n):Prop:=
  ∀ i j a b,p.bishop i=some a→p.bishop j=some b→squareColor a=squareColor b
lemma VJ {n:ℕ}{p q:Position n} (h:whiteMove p q)
    {j:Fin 2}{b:Square n} (hb:q.bishop j=some b):
    ∃ a,p.bishop j=some a∧squareColor a=squareColor b:=by
  rcases h.2.2 with ⟨-,he⟩ | ⟨-,i,a,c,ha,hc,hrest,hslide⟩
  · exact ⟨b,he ▸ hb,rfl⟩
  · by_cases hji:j=i
    · subst j
      have hbc:b=c:=Option.some.inj (hb.symm.trans hc)
      exact ⟨a,ha,hbc ▸ Jl hslide⟩
    · exact ⟨b,(hrest j hji) ▸ hb,rfl⟩
lemma YZ {n:ℕ}{p q:Position n}
    (hMove:whiteMove p q) (h:UC p):UC q:=by
  intro i j a b ha hb
  obtain ⟨u,hu,huc⟩:=VJ hMove ha
  obtain ⟨v,hv,hvc⟩:=VJ hMove hb
  exact huc.symm.trans ((h i j u v hu hv).trans hvc)
lemma WK {n:ℕ}{p q:Position n}
    (hMove:blackMove p q) (h:UC p):UC q:=by
  intro i j a b ha hb
  have recover:∀ i a,q.bishop i=some a→p.bishop i=some a:=by
    intro u s hs
    rw [hMove.2.2.2.1 u] at hs
    by_cases ht:p.bishop u=some q.blackKing
    · simp [ht] at hs
    · simpa [ht] using hs
  exact h i j a b (recover i a ha) (recover j b hb)
lemma Ka {n:ℕ} (hn:2≤n) (a:Fin n):
    ∃ b:Fin n,distance a b=1∧(a.val+1)%2=b.val%2:=by
  by_cases ha:a.val + 1 < n
  · refine ⟨⟨a.val+1,ha⟩,?_,rfl⟩
    unfold distance
    rw [max_eq_right (by omega:a.val≤a.val + 1),
        min_eq_left (by omega:a.val≤a.val + 1)]
    omega
  · have ha0:1≤a.val:=by omega
    refine ⟨⟨a.val-1,by omega⟩,?_,?_⟩
    · unfold distance
      rw [max_eq_left (by omega:a.val - 1≤a.val),
          min_eq_right (by omega:a.val - 1≤a.val)]
      omega
    · change (a.val+1)%2=(a.val-1)%2
      omega
lemma WL {n:ℕ}{p:Position n} (h:p.legal):
    ∃ d:Square n,kingStep p.blackKing d∧squareColor d≠squareColor p.blackKing∧
      d≠p.whiteKing∧¬ kingStep p.whiteKing d:=by
  have hn:2≤n:=by
    by_contra! hn
    apply h.1
    apply Prod.ext <;> apply Fin.ext
    · have a:=p.whiteKing.1.isLt
      have b:=p.blackKing.1.isLt
      omega
    · have a:=p.whiteKing.2.isLt
      have b:=p.blackKing.2.isLt
      omega
  have hfar:1 < distance p.whiteKing.1 p.blackKing.1∨
      1 < distance p.whiteKing.2 p.blackKing.2:=by
    by_contra! hnear
    exact h.2.1 ⟨h.1,hnear.1,hnear.2⟩
  rcases hfar with hx | hy
  · obtain ⟨b,hb,hpar⟩:=Ka hn p.blackKing.2
    refine ⟨(p.blackKing.1,b),?_,?_,?_,?_⟩
    · refine ⟨?_,?_,by simpa using hb.le⟩
      · intro he
        have he₂:=congrArg Prod.snd he
        change p.blackKing.2=b at he₂
        rw [← he₂,distance,max_self,min_self,Nat.sub_self] at hb
        omega
      · simp [distance]
    · change (p.blackKing.1.val+b.val)%2≠(p.blackKing.1.val+p.blackKing.2.val)%2
      omega
    · intro he
      have he₁:=congrArg Prod.fst he
      change p.blackKing.1=p.whiteKing.1 at he₁
      rw [he₁,distance,max_self,min_self,Nat.sub_self] at hx
      omega
    · intro he
      exact (not_le_of_gt hx) he.2.1
  · obtain ⟨b,hb,hpar⟩:=Ka hn p.blackKing.1
    refine ⟨(b,p.blackKing.2),?_,?_,?_,?_⟩
    · refine ⟨?_,by simpa using hb.le,?_⟩
      · intro he
        have he₁:=congrArg Prod.fst he
        change p.blackKing.1=b at he₁
        rw [← he₁,distance,max_self,min_self,Nat.sub_self] at hb
        omega
      · simp [distance]
    · change (b.val+p.blackKing.2.val)%2≠(p.blackKing.1.val+p.blackKing.2.val)%2
      omega
    · intro he
      have he₂:=congrArg Prod.snd he
      change p.blackKing.2=p.whiteKing.2 at he₂
      rw [he₂,distance,max_self,min_self,Nat.sub_self] at hy
      omega
    · intro he
      exact (not_le_of_gt hy) he.2.2
lemma WM {n:ℕ}{p:Position n}
    (hLeg:p.legal) (hMon:UC p):¬ checkmate p:=by
  rintro ⟨⟨i,b,hi,hcheck⟩,hn⟩
  obtain ⟨d,hd,hcolor,hdKing,nhStep⟩:=WL hLeg
  have hAll:∀ j c,p.bishop j=some c→squareColor c=squareColor p.blackKing:=
    fun j c h=>(hMon j i c b h hi).trans (Jl hcheck)
  have hEmpty:∀ j,p.bishop j≠some d:=fun j h=>hcolor (hAll j d h)
  let q:Position n:=⟨p.whiteKing,d,p.bishop⟩
  apply hn
  refine ⟨q,?_,rfl,hd,?_,?_⟩
  · exact ⟨Ne.symm hdKing,nhStep,fun j c hj=>⟨(hLeg.2.2.1 j c hj).1,
        fun he=>hEmpty j (by simpa only [he] using hj)⟩,hLeg.2.2.2⟩
  · intro j
    exact (if_neg (hEmpty j)).symm
  · rintro ⟨j,c,hj,hAtk⟩
    exact hcolor ((Jl hAtk).symm.trans (hAll j c hj))
lemma WN {n k:ℕ}{p:Position n} (h:UC p):
    ¬ matesWithin k p:=by
  induction k generalizing p with
  | zero=>simp [matesWithin]
  | succ k ih=>
    rintro ⟨q,hq,hMate | ⟨⟨r,hr⟩,hall⟩⟩
    · exact WM hq.1 (YZ hq h) hMate
    · exact ih (WK hr (YZ hq h)) (hall r hr)
lemma Ju {n k:ℕ}{p q:Position n} (h:blackMove p q)
    {i:Fin 2} (hi:p.bishop i=some q.blackKing):¬ matesWithin k q:=by
  have hGone:q.bishop i=none:=by rw [h.2.2.2.1 i,if_pos hi]
  apply WN
  intro j l a b ha hb
  have hj:j≠i:=by intro e;subst j;rw [hGone] at ha;cases ha
  have hl:l≠i:=by intro e;subst l;rw [hGone] at hb;cases hb
  have he:j=l:=by omega
  subst l
  exact congrArg squareColor (Option.some.inj (ha.symm.trans hb))
lemma WO {n m e:ℕ} (hn:0 < n)
    (h:276*n≤100*m+e) (he:2*e≤n):
    (551/200:ℝ)≤(m:ℝ)/n:=by
  have hi:551*n≤200*m:=by omega
  have hR:(551:ℝ)*(n:ℝ)≤(200:ℝ)*(m:ℝ):=by exact_mod_cast hi
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  apply (le_div_iff₀ hnR).2
  linarith
def ZQ (n:ℕ) (hn:8≤n):Position n where
  whiteKing:=(⟨2,by omega⟩,⟨0,by omega⟩)
  blackKing:=(⟨n/2,by omega⟩,⟨n/2+2,by omega⟩)
  bishop:=fun i=>some (⟨1,by omega⟩,⟨i.val,by have h:=i.isLt;omega⟩)
def Ze (cap value:ℤ):ℤ:=max (-cap) (min cap value)
lemma Qe {r x:ℤ} (hl: -r≤x) (hh:x≤r):
    Ze r x=x:=by
  simp [Ze,min_eq_right hh,max_eq_right hl]
lemma QJ {r x:ℤ} (hr:0≤r) (h:x≤-r):
    Ze r x = -r:=by
  have h' : x≤r:=by omega
  simp [Ze,min_eq_right h',max_eq_left h]
lemma QK {r x:ℤ} (hr:0≤r) (h:r≤x):
    Ze r x=r:=by
  rw [Ze,min_eq_left h,max_eq_right (by omega: -r≤r)]
lemma RE {r r' q d:ℤ}
    (hr:0≤r) (hr' : 0≤r') (hCap:r'≤r+1)
    (hd: -2≤d∧d≤2):
    let x:=Ze r q
    ∃ a:ℤ,(if x = -r then -r-4 else x)≤a∧
      a≤(if x=r then r+4 else x)∧
      a % 2=q % 2∧Ze r' (a-d)=Ze r' (q-d):=by
  dsimp only
  by_cases hl:q < -r-4
  · let a:=-r-4 + (q-(-r-4))%2
    have haL: -r-4≤a:=by dsimp [a];omega
    have haU:a≤-r-3:=by dsimp [a];omega
    have haM:a % 2=q % 2:=by dsimp [a];omega
    rw [QJ hr (by omega:q≤-r)]
    refine ⟨a,by simpa using haL,?_,haM,?_⟩
    · split_ifs <;> omega
    · rw [QJ hr' (by omega:a-d≤-r'),
          QJ hr' (by omega:q-d≤-r')]
  · by_cases hh:r+4 < q
    · let a:=r+4 - ((r+4)-q)%2
      have haU:a≤r+4:=by dsimp [a];omega
      have haL:r+3≤a:=by dsimp [a];omega
      have haM:a % 2=q % 2:=by dsimp [a];omega
      rw [QK hr (by omega:r≤q)]
      refine ⟨a,?_,by simpa using haU,haM,?_⟩
      · split_ifs <;> omega
      · rw [QK hr' (by omega:r'≤a-d),
            QK hr' (by omega:r'≤q-d)]
    · refine ⟨q,?_,?_,rfl,rfl⟩
      · by_cases h:q≤-r
        · rw [QJ hr h,if_pos rfl]
          omega
        · by_cases hh' : r≤q
          · rw [QK hr hh']
            split_ifs <;> omega
          · rw [Qe (by omega: -r≤q) (by omega:q≤r)]
            split_ifs <;> omega
      · by_cases h:r≤q
        · rw [QK hr h,if_pos rfl]
          omega
        · by_cases hl' : q≤-r
          · rw [QJ hr hl']
            split_ifs <;> omega
          · rw [Qe (by omega: -r≤q) (by omega:q≤r)]
            split_ifs <;> omega
structure Qf where
  u:Int
  v:Int
  U:Int
  V:Int
def Zw (lo hi step:Int):List Int:=
  (List.range (((hi-lo)/step+1).toNat)).map (fun i:Nat=>lo + Int.ofNat i * step)
def Qk (parity:Int):List Int:=
  Zw (parity-4) (4-parity) 2
def JF:List Qf:=
  (Qk 0).flatMap fun u=>
  (Qk 0).flatMap fun v=>
  (Qk 1).flatMap fun U=>
  (Qk 1).filterMap fun V=>
  if u == 0 && v == 0 then none else some ⟨u,v,U,V⟩
def Zx (p:Qf) (w:Int):Int:=
  if p.U != -1 || p.V.natAbs != 3 then 0
  else if p.u == -2 && p.v == -2 then 30-w
  else if p.u == -2 && (p.v == -4 || p.v == 2 || p.v == 4) then max 0 (60-3*w)
  else if p.u.natAbs == 4 && p.v == 0 then max 0 (90-5*w)
  else 0
def Ug (p:Qf):List Qf:=
  (((Qk 0).map (fun t=>{ p with u:=t })) ++
   ((Qk 0).map (fun t=>{ p with v:=t })) ++
   ((Qk 1).map (fun t=>{ p with U:=t })) ++
   ((Qk 1).map (fun t=>{ p with V:=t }))).filter
     (fun t=>!(t.u == 0 && t.v == 0))
def Jv (p:Qf) (w:Int):Int:=
  (Ug p).foldl (fun g t=>max g (Zx t w)) 0
def UD (c parity d:Int):List Int:=
  let r:=4-parity
  let r':=4-((parity+d)%2)
  (((Zw (-r-4) (r+4) 2).filter (fun z=>Ze r z == c)).map
    (fun z=>Ze r' (z-d))).eraseDups
def Vg (p:Qf) (x y:Int):List Qf:=
  let u:=x+y
  let v:=x-y
  (UD p.u 0 u).flatMap fun a=>
  (UD p.v 0 v).flatMap fun b=>
  (UD p.U 1 u).flatMap fun c=>
  (UD p.V 1 v).map fun d=>
    if u%2 == 0 then ⟨a,b,c,d⟩ else ⟨c,d,a,b⟩
def ZY:List (Int × Int):=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
def Jw (p:Qf) (x y w₀ w₁:Int):Bool:=
  let u:=x+y
  let v:=x-y
  let (a,b):=if u%2 == 0 then (p.u,p.v) else (p.U,p.V)
  if a == u && b == v then true
  else if a == u || b == v then false
  else (Vg p x y).all (fun t=>
    !(t.u == 0 && t.v == 0) &&
    w₀*x+(30-w₀)*y+Jv t w₀≤Zx p w₀ &&
    w₁*x+(30-w₁)*y+Jv t w₁≤Zx p w₁)
def VK (w₀ w₁:Int) (p:Qf):Bool:=
  0≤Zx p w₀ && Zx p w₀≤15 &&
  0≤Zx p w₁ && Zx p w₁≤15 &&
  ZY.any (fun (x,y)=>Jw p x y w₀ w₁)
def Jm (w₀ w₁:Int):Bool:=
  JF.all (VK w₀ w₁)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma Kb:Jm 15 18=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma WP:Jm 18 20=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma WQ:Jm 20 30=true:=by decide +kernel
lemma WR {w₀ w₁:Int}{p:Qf}
    (h:Jm w₀ w₁=true) (hp:p∈JF):
    ∃ d∈ZY,Jw p d.1 d.2 w₀ w₁=true:=by
  have hrow:VK w₀ w₁ p=true:=List.all_eq_true.1 h p hp
  have hExists:(ZY.any (fun (x,y)=>Jw p x y w₀ w₁))=true:=
    (Bool.and_eq_true _ _ |>.mp hrow).2
  simpa using List.any_eq_true.1 hExists
def Zd {n:ℕ} (anchor p:Square n):ℤ:=
  (p.1.val:ℤ) + p.2.val - anchor.1.val - anchor.2.val
def Zf {n:ℕ} (anchor p:Square n):ℤ:=
  (p.1.val:ℤ) - p.2.val - anchor.1.val + anchor.2.val
lemma UE {n:ℕ}{p q:Square n}{occupied:Square n→Prop}
    (anchor:Square n) (h:bishopStep p q occupied):
    Zd anchor p=Zd anchor q∨Zf anchor p=Zf anchor q:=by
  have hh:=h.2.1
  unfold Zd Zf
  unfold distance at hh
  simp only [Nat.min_def,Nat.max_def] at hh
  split_ifs at hh <;> omega
lemma JG {n:ℕ}{anchor p q:Square n}
    (hu:Zd anchor p=Zd anchor q) (hv:Zf anchor p=Zf anchor q):
    p=q:=by
  unfold Zd at hu
  unfold Zf at hv
  apply Prod.ext <;> apply Fin.ext <;> omega
lemma UF {n:ℕ} (a b p:Square n):
    Zd b p=Zd a p - Zd a b:=by unfold Zd;ring
lemma UG {n:ℕ} (a b p:Square n):
    Zf b p=Zf a p - Zf a b:=by unfold Zf;ring
lemma ZN {r x t:ℤ} (hl: -r < t) (hh:t < r)
    (hx:Ze r x=t):x=t:=by
  have hr:0≤r:=by omega
  by_cases h₁:x≤-r
  · rw [QJ hr h₁] at hx
    omega
  · by_cases h₂:r≤x
    · rw [QK hr h₂] at hx
      omega
    · rw [Qe (by omega: -r≤x) (by omega:x≤r)] at hx
      exact hx
lemma UH {r x:ℤ} (hr:0≤r)
    (h:x % 2=r % 2):Ze r x % 2=x % 2:=by
  by_cases hl:x≤-r
  · rw [QJ hr hl]
    omega
  · by_cases hh:r≤x
    · rw [QK hr hh,h]
    · rw [Qe (by omega: -r≤x) (by omega:x≤r)]
lemma RF {n:ℕ}{a b target:Square n}
    {occupied:Square n→Prop}{r:ℤ}
    (hU:Ze r (Zd a b)≠Zd a target)
    (hV:Ze r (Zf a b)≠Zf a target)
    (hu₁: -r≤Zd a target) (hu₂:Zd a target≤r)
    (hv₁: -r≤Zf a target) (hv₂:Zf a target≤r):
    ¬ bishopStep b target occupied:=by
  intro h
  rcases UE a h with h | h
  · apply hU
    rw [h]
    exact Qe hu₁ hu₂
  · apply hV
    rw [h]
    exact Qe hv₁ hv₂
lemma Uh {n:ℕ}{a b:Square n} (hc:squareColor a=squareColor b):
    Zd a b % 2=0:=by
  unfold squareColor at hc
  unfold Zd
  omega
lemma Ui {n:ℕ}{a b:Square n} (hc:squareColor a≠squareColor b):
    Zd a b % 2=1:=by
  unfold squareColor at hc
  unfold Zd
  omega
lemma QW {n:ℕ} (a b:Square n):
    Zd a b % 2=Zf a b % 2:=by
  unfold Zd Zf
  omega
lemma ZO {r:ℤ} (hr:0≤r) (z:ℤ):
    -r≤Ze r z∧Ze r z≤r:=by
  unfold Ze
  exact ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩
lemma WS:Qk 0=[-4,-2,0,2,4]:=by decide
lemma WT:Qk 1=[-3,-1,1,3]:=by decide
lemma VL {m z:ℤ} (hm:m=0∨m=1):
    z∈Qk m↔-(4-m)≤z∧z≤4-m∧z % 2=m:=by
  rcases hm with h | h <;> subst m
  · rw [WS]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · rw [WT]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
def ZG {n:ℕ} (a b c:Square n):Qf:=
  ⟨Ze 4 (Zd a b),Ze 4 (Zf a b),
    Ze 3 (Zd a c),Ze 3 (Zf a c)⟩
lemma Kc {n:ℕ}{a b c:Square n}
    (h₀:squareColor a=squareColor b) (h₁:squareColor a≠squareColor c):
    let s:=ZG a b c
    s.u∈Qk 0∧s.v∈Qk 0∧s.U∈Qk 1∧s.V∈Qk 1:=by
  dsimp [ZG]
  have hb:=Uh h₀
  have hc:=Ui h₁
  have hbV:=(QW a b).symm.trans hb
  have hcV:=(QW a c).symm.trans hc
  refine ⟨?_,?_,?_,?_⟩
  · exact (VL (Or.inl rfl)).2 ⟨(ZO (by decide) _).1,
       (ZO (by decide) _).2,(UH (by decide) hb).trans hb⟩
  · exact (VL (Or.inl rfl)).2 ⟨(ZO (by decide) _).1,
       (ZO (by decide) _).2,(UH (by decide) hbV).trans hbV⟩
  · exact (VL (Or.inr rfl)).2 ⟨(ZO (by decide) _).1,
       (ZO (by decide) _).2,(UH (by decide) hc).trans hc⟩
  · exact (VL (Or.inr rfl)).2 ⟨(ZO (by decide) _).1,
       (ZO (by decide) _).2,(UH (by decide) hcV).trans hcV⟩
lemma Kd {n:ℕ}{a b c:Square n} (hb:b≠a):
    ¬ ((ZG a b c).u=0∧(ZG a b c).v=0):=by
  rintro ⟨hu,hv⟩
  apply hb
  apply JG (anchor:=a)
  · have hx:Zd a b=0:=ZN (by norm_num) (by norm_num) hu
    simp [Zd] at hx ⊢
    omega
  · have hx:Zf a b=0:=ZN (by norm_num) (by norm_num) hv
    simp [Zf] at hx ⊢
    omega
lemma Ke {n:ℕ}{a b c:Square n}
    (h₀:squareColor a=squareColor b) (h₁:squareColor a≠squareColor c)
    (hb:b≠a):ZG a b c∈JF:=by
  let p:=ZG a b c
  obtain ⟨hu,hv,hU,hV⟩:=Kc h₀ h₁
  have hno:¬ (p.u=0∧p.v=0):=Kd (c:=c) hb
  unfold JF
  refine List.mem_flatMap.mpr ⟨p.u,hu,?_⟩
  refine List.mem_flatMap.mpr ⟨p.v,hv,?_⟩
  refine List.mem_flatMap.mpr ⟨p.U,hU,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨p.V,hV,?_⟩
  have hfalse:(p.u == 0 && p.v == 0)=false:=by simpa using hno
  have heq:Qf.mk p.u p.v p.U p.V=p:=by cases p <;> rfl
  change (if (p.u == 0 && p.v == 0)=true then none else some (Qf.mk p.u p.v p.U p.V))=some p
  simp [hfalse,heq]
lemma WU {p q:Qf}
    (hValid:¬ (q.u=0∧q.v=0))
    (hEdit:(∃ u∈Qk 0,q = {p with u:=u})∨
      (∃ v∈Qk 0,q = {p with v:=v})∨
      (∃ U∈Qk 1,q = {p with U:=U})∨
      (∃ V∈Qk 1,q = {p with V:=V})):q∈Ug p:=by
  unfold Ug
  apply List.mem_filter.mpr
  constructor
  · simp only [List.mem_append,List.mem_map]
    rcases hEdit with ⟨u,hu,he⟩ | ⟨v,hv,he⟩ | ⟨U,hU,he⟩ | ⟨V,hV,he⟩
    · exact Or.inl (Or.inl (Or.inl ⟨u,hu,he.symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨v,hv,he.symm⟩))
    · exact Or.inl (Or.inr ⟨U,hU,he.symm⟩)
    · exact Or.inr ⟨V,hV,he.symm⟩
  · simp
    tauto
lemma WV {n:ℕ}{p q:Position n}
    {i j:Fin 2}{b c e f:Square n}
    (h:whiteMove p q) (hij:i≠j)
    (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (he:q.bishop i=some e) (hf:q.bishop j=some f)
    (h₀:squareColor p.blackKing=squareColor b)
    (h₁:squareColor p.blackKing≠squareColor c):
    ZG q.blackKing e f∈Ug (ZG p.blackKing b c):=by
  rw [h.2.1]
  have hE:squareColor b=squareColor e:=by
    obtain ⟨z,hz,hColor⟩:=VJ h he
    rw [hi] at hz
    have heq:=Option.some.inj hz
    exact heq ▸ hColor
  have hF:squareColor c=squareColor f:=by
    obtain ⟨z,hz,hColor⟩:=VJ h hf
    rw [hj] at hz
    have heq:=Option.some.inj hz
    exact heq ▸ hColor
  obtain ⟨hu,hv,hU,hV⟩:=Kc (h₀.trans hE)
    (show squareColor p.blackKing≠squareColor f by simpa [← hF] using h₁)
  have heNot:e≠p.blackKing:=by
    have hn:=(h.1.2.2.1 i e he).2
    simpa only [h.2.1] using hn
  apply WU (Kd heNot)
  rcases h.2.2 with ⟨-,hs⟩ | ⟨-,k,old,new,hOld,hNew,hRest,hRay⟩
  · have hbi:b=e:=Option.some.inj (hi.symm.trans ((congrFun hs i).symm.trans he))
    have hcj:c=f:=Option.some.inj (hj.symm.trans ((congrFun hs j).symm.trans hf))
    rw [hbi,hcj]
    exact Or.inl ⟨(ZG p.blackKing e f).u,hu,rfl⟩
  · rcases eq_or_ne i k with hki | hki
    · subst k
      have heqOld:old=b:=Option.some.inj (hOld.symm.trans hi)
      have heqNew:new=e:=Option.some.inj (hNew.symm.trans he)
      have hcj:c=f:=Option.some.inj (hj.symm.trans ((hRest j hij.symm).symm.trans hf))
      subst old
      subst new
      subst c
      rcases UE p.blackKing hRay with hUeq | hVeq
      · exact Or.inr (Or.inl ⟨(ZG p.blackKing e f).v,hv,
          by simp only [ZG,hUeq]⟩)
      · exact Or.inl ⟨(ZG p.blackKing e f).u,hu,
          by simp only [ZG,hVeq]⟩
    · have hkj:j=k:=by omega
      subst k
      have heqOld:old=c:=Option.some.inj (hOld.symm.trans hj)
      have heqNew:new=f:=Option.some.inj (hNew.symm.trans hf)
      have hbi:b=e:=Option.some.inj (hi.symm.trans ((hRest i hij).symm.trans he))
      subst old
      subst new
      subst b
      rcases UE p.blackKing hRay with hUeq | hVeq
      · exact Or.inr (Or.inr (Or.inr ⟨(ZG p.blackKing e f).V,hV,
          by simp only [ZG,hUeq]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨(ZG p.blackKing e f).U,hU,
          by simp only [ZG,hVeq]⟩))
lemma WW {α:Type} (f:α→ℤ) (l:List α) (z:ℤ):
    z≤l.foldl (fun a t=>max a (f t)) z:=by
  induction l generalizing z with
  | nil=>rfl
  | cons t l ih=>
    rw [List.foldl_cons]
    exact (le_max_left z (f t)).trans (ih _)
lemma WX {α:Type} (f:α→ℤ){l:List α}{t:α} (z:ℤ)
    (ht:t∈l):f t≤l.foldl (fun a x=>max a (f x)) z:=by
  induction l generalizing z with
  | nil=>simp at ht
  | cons u l ih=>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ht with e | h
    · subst u
      exact (le_max_right z (f t)).trans (WW f l _)
    · exact ih _ h
lemma Kf {p q:Qf}{w:ℤ} (hq:q∈Ug p):
    Zx q w≤Jv p w:=
  WX (fun x=>Zx x w) 0 hq
lemma WY {r q a:ℤ} (hr:0 < r)
    (hl:(if Ze r q = -r then -r-4 else Ze r q)≤a)
    (hh:a≤(if Ze r q=r then r+4 else Ze r q)):
    Ze r a=Ze r q:=by
  have hBounds:=ZO hr.le q
  by_cases hL:Ze r q = -r
  · have hNot:Ze r q≠r:=by omega
    have hA:a≤-r:=by
      rw [hL] at hh
      simpa only [if_neg (by omega: -r≠r)] using hh
    exact (QJ hr.le hA).trans hL.symm
  · by_cases hR:Ze r q=r
    · have hA:r≤a:=by
        rw [hR] at hl
        simpa only [if_neg (by omega:r≠-r)] using hl
      exact (QK hr.le hA).trans hR.symm
    · have he:a=Ze r q:=
        le_antisymm (by simpa only [if_neg hR] using hh) (by simpa only [if_neg hL] using hl)
      rw [he]
      exact Qe hBounds.1 hBounds.2
lemma RG {lo hi a:ℤ} (hl:lo≤a) (hh:a≤hi)
    (hp:a % 2=lo % 2):a∈Zw lo hi 2:=by
  unfold Zw
  apply List.mem_map.mpr
  let k:ℕ:=((a-lo)/2).toNat
  have hdiv:(k:ℤ)=(a-lo)/2:=by
    dsimp [k]
    omega
  refine ⟨k,List.mem_range.mpr ?_,?_⟩
  · have hlim:0≤(hi-lo)/2+1:=by omega
    have hcast:(((hi-lo)/2+1).toNat:ℤ)=(hi-lo)/2+1:=by omega
    omega
  · change lo + (k:ℤ)*2=a
    rw [hdiv]
    omega
lemma VM {v parity d:ℤ}
    (hp:parity=0∨parity=1) (hParity:v % 2=parity)
    (hd: -2≤d∧d≤2):
    Ze (4-((parity+d)%2)) (v-d)∈UD (Ze (4-parity) v) parity d:=by
  let r:=4-parity
  let r':=4-((parity+d)%2)
  have hr:0 < r:=by dsimp [r];omega
  have hr' : 0≤r':=by dsimp [r'];omega
  have hSize:r'≤r+1:=by dsimp [r,r'];omega
  obtain ⟨a,hl,hh,haP,haEq⟩:=RE (q:=v) hr.le hr' hSize hd
  have haBoundL: -r-4≤a:=by
    split_ifs at hl <;> have h:=(ZO hr.le v).1 <;> omega
  have haBoundR:a≤r+4:=by
    split_ifs at hh <;> have h:=(ZO hr.le v).2 <;> omega
  have haParity:a % 2=(-r-4) % 2:=by dsimp [r];omega
  have hm:=RG haBoundL haBoundR haParity
  have haClip:=WY hr hl hh
  unfold UD
  rw [List.mem_eraseDups]
  apply List.mem_map.mpr
  exact ⟨a,List.mem_filter.mpr ⟨hm,by simpa using haClip⟩,haEq⟩
def Zb {n:ℕ} (a b:Square n):ℤ:=(b.1.val:ℤ)-a.1.val
def Za {n:ℕ} (a b:Square n):ℤ:=(b.2.val:ℤ)-a.2.val
lemma ZV {n:ℕ} (a b:Square n):Zd a b=Zb a b + Za a b:=by
  unfold Zd Zb Za
  ring
lemma Qa {n:ℕ} (a b:Square n):Zf a b=Zb a b - Za a b:=by
  unfold Zf Zb Za
  ring
lemma WZ {n:ℕ}{a d b c:Square n}
    (h₀:squareColor a=squareColor b) (h₁:squareColor a≠squareColor c)
    (hx: -1≤Zb a d∧Zb a d≤1)
    (hy: -1≤Za a d∧Za a d≤1):
    (if Zd a d % 2=0 then ZG d b c else ZG d c b)∈
      Vg (ZG a b c) (Zb a d) (Za a d):=by
  have hB:=Uh h₀
  have hC:=Ui h₁
  have hBV:=(QW a b).symm.trans hB
  have hCV:=(QW a c).symm.trans hC
  have hu: -2≤Zd a d∧Zd a d≤2:=by rw [ZV];omega
  have hv: -2≤Zf a d∧Zf a d≤2:=by rw [Qa];omega
  have mem1:=VM (Or.inl rfl) hB hu
  have mem2:=VM (Or.inl rfl) hBV hv
  have mem3:=VM (Or.inr rfl) hC hu
  have mem4:=VM (Or.inr rfl) hCV hv
  unfold Vg
  rw [← ZV,← Qa]
  refine List.mem_flatMap.mpr ⟨_,mem1,?_⟩
  refine List.mem_flatMap.mpr ⟨_,mem2,?_⟩
  refine List.mem_flatMap.mpr ⟨_,mem3,?_⟩
  refine List.mem_map.mpr ⟨_,mem4,?_⟩
  have hh:=QW a d
  by_cases he:Zd a d % 2=0
  · have hf:Zf a d % 2=0:=hh.symm.trans he
    have hg:(1+Zd a d)%2=1:=by omega
    have hh' : (1+Zf a d)%2=1:=by omega
    simp [he,hf,hg,hh',ZG,UF a d,UG a d]
  · have he' : Zd a d % 2=1:=by omega
    have hf:Zf a d % 2=1:=hh.symm.trans he'
    have hg:(1+Zd a d)%2=0:=by omega
    have hh' : (1+Zf a d)%2=0:=by omega
    simp [he',hf,hg,hh',ZG,UF a d,UG a d]
lemma Zv {a b:ℕ}:
    distance a b≤1↔-1≤(b:ℤ)-a∧(b:ℤ)-a≤1:=by
  unfold distance
  by_cases h:a≤b
  · rw [max_eq_right h,min_eq_left h]
    omega
  · have h' : b≤a:=by omega
    rw [max_eq_left h',min_eq_right h']
    omega
lemma Vh {x y:ℤ} (h:(x,y)∈ZY):
    (-1≤x∧x≤1)∧(-1≤y∧y≤1)∧(x≠0∨y≠0):=by
  simp [ZY] at h
  rcases h with h | h | h | h | h | h | h | h <;> obtain ⟨rfl,rfl⟩:=h <;> norm_num
def Interior {n:ℕ} (a:Square n):Prop:=
  0 < a.1.val∧a.1.val+1 < n∧0 < a.2.val∧a.2.val+1 < n
lemma Pa {n:ℕ}{a:Square n} (h:Interior a)
    {x y:ℤ} (hδ:(x,y)∈ZY):
    ∃ d:Square n,kingStep a d∧Zb a d=x∧Za a d=y:=by
  obtain ⟨hx,hy,hn⟩:=Vh hδ
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩:=h
  let X:ℤ:=(a.1.val:ℤ)+x
  let Y:ℤ:=(a.2.val:ℤ)+y
  have hX:0≤X∧X < n:=by dsimp [X];omega
  have hY:0≤Y∧Y < n:=by dsimp [Y];omega
  let d:Square n:=(⟨X.toNat,by omega⟩,⟨Y.toNat,by omega⟩)
  have hdx:Zb a d=x:=by unfold Zb;dsimp [d,X];omega
  have hdy:Za a d=y:=by unfold Za;dsimp [d,Y];omega
  refine ⟨d,⟨?_,Zv.mpr ?_,Zv.mpr ?_⟩,hdx,hdy⟩
  · intro he
    have hx0:x=0:=by rw [← hdx,← he];simp [Zb]
    have hy0:y=0:=by rw [← hdy,← he];simp [Za]
    exact hn.elim (fun h=>h hx0) (fun h=>h hy0)
  · change -1≤Zb a d∧Zb a d≤1
    simpa only [hdx] using hx
  · change -1≤Za a d∧Za a d≤1
    simpa only [hdy] using hy
def QD {n:ℕ} (w a:Square n):Prop:=
  3≤distance w.1 a.1∨3≤distance w.2 a.2
lemma Kg {a b:ℕ} (h:3≤distance a b):
    ¬ (-2≤(b:ℤ)-a∧(b:ℤ)-a≤2):=by
  unfold distance at h
  by_cases hh:a≤b
  · rw [max_eq_right hh,min_eq_left hh] at h
    omega
  · have hh' : b≤a:=by omega
    rw [max_eq_left hh',min_eq_right hh'] at h
    omega
lemma Pb {n:ℕ}{w a d:Square n} (h:QD w a) (hd:kingStep a d):
    w≠d∧¬ kingStep w d:=by
  have hx:=Zv.mp hd.2.1
  have hy:=Zv.mp hd.2.2
  have hImpossible:
      ¬ ((-1≤(d.1.val:ℤ)-w.1.val∧(d.1.val:ℤ)-w.1.val≤1)∧
         (-1≤(d.2.val:ℤ)-w.2.val∧(d.2.val:ℤ)-w.2.val≤1)):=by
    rintro ⟨h₁,h₂⟩
    rcases h with h | h
    · exact Kg h (by omega)
    · exact Kg h (by omega)
  constructor
  · intro he
    subst w
    apply hImpossible
    constructor <;> constructor <;> omega
  · intro hwd
    exact hImpossible ⟨Zv.mp hwd.2.1,Zv.mp hwd.2.2⟩
def landed {n:ℕ} (p:Position n) (d:Square n):Position n where
  whiteKing:=p.whiteKing
  blackKing:=d
  bishop:=fun i=>if p.bishop i=some d then none else p.bishop i
lemma JH {n:ℕ}{p:Position n}{d b:Square n}{j:Fin 2}
    (h:(landed p d).bishop j=some b):p.bishop j=some b∧b≠d:=by
  change (if p.bishop j=some d then none else p.bishop j)=some b at h
  by_cases hc:p.bishop j=some d
  · simp [hc] at h
  · rw [if_neg hc] at h
    exact ⟨h,fun e=>hc (e ▸ h)⟩
lemma RH {n:ℕ}{p:Position n}{d b:Square n}{j:Fin 2}
    (h:p.bishop j=some b) (hne:b≠d):(landed p d).bishop j=some b:=by
  simp [landed,h,hne]
lemma RI {n:ℕ}{p:Position n}{d:Square n} (hp:p.legal)
    (hne:p.whiteKing≠d) (hAdj:¬ kingStep p.whiteKing d):
    (landed p d).legal:=by
  refine ⟨hne,hAdj,?_,?_⟩
  · intro i b hi
    obtain ⟨hb,hbd⟩:=JH hi
    exact ⟨(hp.2.2.1 i b hb).1,hbd⟩
  · intro i j b hi hj
    exact hp.2.2.2 i j b (JH hi).1 (JH hj).1
lemma VN {n:ℕ}{p:Position n}{d:Square n}
    (h:∀ i b,p.bishop i=some b→b≠d→
      ¬ bishopStep b d (fun s=>s=p.whiteKing∨∃ j,p.bishop j=some s)):
    ¬ (landed p d).blackInCheck:=by
  rintro ⟨i,b,hb,hCheck⟩
  obtain ⟨hOld,hNot⟩:=JH hb
  apply h i b hOld hNot
  refine ⟨hCheck.1,hCheck.2.1,?_⟩
  intro s hsx hsy hsd hOcc
  apply hCheck.2.2 s hsx hsy hsd
  rcases hOcc with hWK | ⟨k,hK⟩
  · exact Or.inl hWK
  · refine Or.inr ⟨k,RH hK ?_⟩
    intro e
    subst s
    unfold between at hsx
    have hm:=le_max_right (b.1.val) d.1.val
    omega
lemma Kh {n:ℕ}{p:Position n}{d:Square n}
    (hp:p.legal) (hs:kingStep p.blackKing d) (hf:QD p.whiteKing p.blackKing)
    (hSafe:¬ (landed p d).blackInCheck):blackMove p (landed p d):=by
  obtain ⟨hn,hAdj⟩:=Pb hf hs
  exact ⟨RI hp hn hAdj,rfl,hs,fun _=>rfl,hSafe⟩
lemma Pc {n:ℕ}{p:Position n}{d e:Square n}
    {i j:Fin 2} (hij:i≠j) (hi:p.bishop i=some d) (hj:p.bishop j=some e)
    (hColor:squareColor d≠squareColor e) (hp:p.legal)
    (hs:kingStep p.blackKing d) (hf:QD p.whiteKing p.blackKing):
    blackMove p (landed p d):=by
  apply Kh hp hs hf
  apply VN
  intro k b hk hn
  rcases eq_or_ne k i with h | h
  · subst k
    exact False.elim (hn (Option.some.inj (hk.symm.trans hi)))
  · have he:k=j:=by omega
    subst k
    have he:b=e:=Option.some.inj (hk.symm.trans hj)
    subst b
    exact fun h=>hColor (Jl h).symm
lemma Ki {n:ℕ}{p:Position n}{d b c:Square n}{i j:Fin 2}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hb:b≠d) (hc:c≠d):(landed p d).bishop=p.bishop:=by
  funext k
  by_cases hki:k=i
  · subst k
    simp [landed,hi,hb]
  · have hkj:k=j:=by omega
    subst k
    simp [landed,hj,hc]
lemma Kj {n:ℕ}{p:Position n}{d b c:Square n}
    {i j:Fin 2}{r:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hBColor:squareColor b=squareColor d) (hOpp:squareColor b≠squareColor c)
    (hLeg:p.legal) (hStep:kingStep p.blackKing d)
    (hFar:QD p.whiteKing p.blackKing)
    (hu₁: -r < Zd p.blackKing d) (hu₂:Zd p.blackKing d < r)
    (hv₁: -r < Zf p.blackKing d) (hv₂:Zf p.blackKing d < r)
    (hMatch:
       (Ze r (Zd p.blackKing b)=Zd p.blackKing d∧
        Ze r (Zf p.blackKing b)=Zf p.blackKing d)∨
       (Ze r (Zd p.blackKing b)≠Zd p.blackKing d∧
        Ze r (Zf p.blackKing b)≠Zf p.blackKing d)):
    blackMove p (landed p d)∧
      ((∃ k,p.bishop k=some d)∨(landed p d).bishop=p.bishop):=by
  rcases hMatch with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have hbe:b=d:=
      JG (ZN hu₁ hu₂ hu) (ZN hv₁ hv₂ hv)
    subst b
    exact ⟨Pc hij hi hj hOpp hLeg hStep hFar,Or.inl ⟨i,hi⟩⟩
  · have hRays:¬ (landed p d).blackInCheck:=by
      apply VN
      intro k z hz _ hAtk
      by_cases hs:k=i
      · subst k
        have he:z=b:=Option.some.inj (hz.symm.trans hi)
        subst z
        exact RF hu hv hu₁.le hu₂.le hv₁.le hv₂.le hAtk
      · have he:k=j:=by omega
        subst k
        have hd:z=c:=Option.some.inj (hz.symm.trans hj)
        subst z
        exact hOpp (hBColor.trans (Jl hAtk).symm)
    have hbd:b≠d:=by
      intro hEq
      subst b
      exact hu (Qe hu₁.le hu₂.le)
    have hcd:c≠d:=by
      intro hEq
      subst c
      exact hOpp hBColor
    exact ⟨Kh hLeg hStep hFar hRays,Or.inr (Ki hij hi hj hbd hcd)⟩
lemma Kk {s:Qf}{x y w₀ w₁:ℤ}
    (h:Jw s x y w₀ w₁=true):
    let u:=x+y
    let v:=x-y
    let (a,b):=if u%2 == 0 then (s.u,s.v) else (s.U,s.V)
    (a=u∧b=v)∨
      ((a≠u∧b≠v)∧∀ t∈Vg s x y,
        w₀*x+(30-w₀)*y+Jv t w₀≤Zx s w₀∧
        w₁*x+(30-w₁)*y+Jv t w₁≤Zx s w₁):=by
  unfold Jw at h
  dsimp only at h ⊢
  generalize (if (x+y)%2 == 0 then (s.u,s.v) else (s.U,s.V))=ab at h ⊢
  rcases ab with ⟨a,b⟩
  dsimp only at h ⊢
  by_cases ha:a=x+y <;> by_cases hb:b=x-y
  · exact Or.inl ⟨ha,hb⟩
  · simp [ha,hb] at h
  · simp [ha,hb] at h
  · refine Or.inr ⟨⟨ha,hb⟩,?_⟩
    have hAll:(Vg s x y).all (fun t=>
        !(t.u == 0 && t.v == 0) &&
        decide (w₀*x+(30-w₀)*y+Jv t w₀≤Zx s w₀) &&
        decide (w₁*x+(30-w₁)*y+Jv t w₁≤Zx s w₁))=true:=by
      simpa [ha,hb] using h
    intro t ht
    have hh:=List.all_eq_true.mp hAll t ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    exact ⟨hh.1.2,hh.2⟩
lemma Pd {n:ℕ}{p:Position n}{d b c:Square n}
    {i j:Fin 2}{w₀ w₁:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hC₀:squareColor p.blackKing=squareColor b)
    (hC₁:squareColor p.blackKing≠squareColor c)
    (hLeg:p.legal) (hs:kingStep p.blackKing d)
    (hFar:QD p.whiteKing p.blackKing)
    (hReply:Jw (ZG p.blackKing b c) (Zb p.blackKing d)
      (Za p.blackKing d) w₀ w₁=true):
    blackMove p (landed p d)∧
      ((∃ k,p.bishop k=some d)∨(landed p d).bishop=p.bishop):=by
  have hx:=Zv.mp hs.2.1
  have hy:=Zv.mp hs.2.2
  change -1≤Zb p.blackKing d∧Zb p.blackKing d≤1 at hx
  change -1≤Za p.blackKing d∧Za p.blackKing d≤1 at hy
  have hu: -2≤Zd p.blackKing d∧Zd p.blackKing d≤2:=by
    rw [ZV]
    omega
  have hv: -2≤Zf p.blackKing d∧Zf p.blackKing d≤2:=by
    rw [Qa]
    omega
  have hOpp:squareColor b≠squareColor c:=fun he=>hC₁ (hC₀.trans he)
  have hInfo:=Kk hReply
  dsimp only at hInfo
  rw [← ZV,← Qa] at hInfo
  by_cases hEven:Zd p.blackKing d % 2=0
  · have hA:squareColor p.blackKing=squareColor d:=by
      by_contra hh
      have he:=Ui hh
      omega
    apply Kj hij hi hj (hC₀.symm.trans hA) hOpp hLeg hs hFar
      (r:=4) (by omega) (by omega) (by omega) (by omega)
    simp only [hEven,beq_self_eq_true,if_true,ZG] at hInfo
    rcases hInfo with h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
  · have hA:squareColor p.blackKing≠squareColor d:=by
      intro hh
      exact hEven (Uh hh)
    have hA' : squareColor c=squareColor d:=by
      have hr₁:=hC₁
      have hr₂:=hA
      unfold squareColor at hr₁ hr₂ ⊢
      omega
    apply Kj hij.symm hj hi hA' hOpp.symm hLeg hs hFar
      (r:=3) (by omega) (by omega) (by omega) (by omega)
    have hE:(Zd p.blackKing d % 2 == 0)=false:=by simpa using hEven
    simp only [hE,Bool.false_eq_true,if_false,ZG] at hInfo
    rcases hInfo with h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
def Zz {n:ℕ} (p:Position n):Qf:=
  match p.bishop 0,p.bishop 1 with
  | some b,some c=>
    if squareColor p.blackKing=squareColor b then ZG p.blackKing b c
    else ZG p.blackKing c b
  | _,_=>⟨0,0,0,0⟩
lemma JI {n:ℕ}{p:Position n}{i j:Fin 2}{b c:Square n}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hb:squareColor p.blackKing=squareColor b)
    (hc:squareColor p.blackKing≠squareColor c):
    Zz p=ZG p.blackKing b c:=by
  fin_cases i <;> fin_cases j
  · contradiction
  · have h0:p.bishop 0=some b:=hi
    have h1:p.bishop 1=some c:=hj
    simp [Zz,h0,h1,hb]
  · have h0:p.bishop 0=some c:=hj
    have h1:p.bishop 1=some b:=hi
    simp [Zz,h0,h1,hc]
  · contradiction
lemma JJ {n:ℕ}{p q:Position n}
    (h:whiteMove p q){i:Fin 2}{b:Square n} (hb:p.bishop i=some b):
    ∃ c,q.bishop i=some c∧squareColor b=squareColor c:=by
  rcases h.2.2 with ⟨-,he⟩ | ⟨-,j,a,c,ha,hc,hOther,hB⟩
  · exact ⟨b,(congrFun he i).trans hb,rfl⟩
  · by_cases heq:i=j
    · subst j
      have hs:a=b:=Option.some.inj (ha.symm.trans hb)
      subst a
      exact ⟨c,hc,Jl hB⟩
    · exact ⟨b,(hOther i heq).trans hb,rfl⟩
lemma Kl {n:ℕ}{p q:Position n}{i j:Fin 2}{b c:Square n}
    (h:whiteMove p q) (hij:i≠j)
    (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c):
    Zz q∈Ug (Zz p):=by
  obtain ⟨e,he,hec⟩:=JJ h hi
  obtain ⟨f,hf,hfc⟩:=JJ h hj
  have hE:squareColor q.blackKing=squareColor e:=by
    rw [h.2.1]
    exact hB.trans hec
  have hF:squareColor q.blackKing≠squareColor f:=by
    rw [h.2.1,← hfc]
    exact hC
  rw [JI hij hi hj hB hC,JI hij he hf hE hF]
  exact WV h hij hi hj he hf hB hC
lemma Vi {n:ℕ}{a d:Square n} (h:Zd a d % 2=0):
    squareColor a=squareColor d:=by
  by_contra h'
  have h₁:=Ui h'
  omega
lemma Vj {n:ℕ}{a d:Square n} (h:Zd a d % 2≠0):
    squareColor a≠squareColor d:=fun he=>h (Uh he)
lemma QX {n:ℕ}{a b d:Square n}
    (hab:squareColor a≠squareColor b) (had:squareColor a≠squareColor d):
    squareColor b=squareColor d:=by
  unfold squareColor at hab had ⊢
  omega
lemma Pe {n:ℕ}{p:Position n}{d b c:Square n}{w₀ w₁:ℤ}
    {i j:Fin 2}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hStep:kingStep p.blackKing d)
    (hKeep:(landed p d).bishop=p.bishop)
    (hReply:Jw (Zz p) (Zb p.blackKing d)
      (Za p.blackKing d) w₀ w₁=true):
    let x:=Zb p.blackKing d
    let y:=Za p.blackKing d
    (w₀*x+(30-w₀)*y+Jv (Zz (landed p d)) w₀≤
      Zx (Zz p) w₀)∧
    (w₁*x+(30-w₁)*y+Jv (Zz (landed p d)) w₁≤
      Zx (Zz p) w₁):=by
  have hx:=Zv.mp hStep.2.1
  have hy:=Zv.mp hStep.2.2
  change -1≤Zb p.blackKing d∧Zb p.blackKing d≤1 at hx
  change -1≤Za p.blackKing d∧Za p.blackKing d≤1 at hy
  have hu: -2≤Zd p.blackKing d∧Zd p.blackKing d≤2:=by
    rw [ZV]
    omega
  have hv: -2≤Zf p.blackKing d∧Zf p.blackKing d≤2:=by
    rw [Qa]
    omega
  have hbi:(landed p d).bishop i=some b:=(congrFun hKeep i).trans hi
  have hbj:(landed p d).bishop j=some c:=(congrFun hKeep j).trans hj
  have hbne:=(JH hbi).2
  have hcne:=(JH hbj).2
  have hOld:=JI hij hi hj hB hC
  rw [hOld] at hReply
  dsimp only
  rw [hOld]
  have hm:=WZ hB hC (d:=d) hx hy
  have hI:=Kk hReply
  dsimp only at hI
  rw [← ZV,← Qa] at hI
  by_cases hEven:Zd p.blackKing d % 2=0
  · have hEq:=Vi hEven
    have hNew:Zz (landed p d)=ZG d b c:=
      JI hij hbi hbj (hEq.symm.trans hB) (fun e=>hC (hEq.trans e))
    rw [hNew]
    simp only [hEven,if_true] at hm
    simp only [hEven,beq_self_eq_true,if_true,ZG] at hI
    rcases hI with ⟨h₁,h₂⟩ | ⟨_,hr⟩
    · exfalso
      exact hbne (JG
        (ZN (by omega) (by omega) h₁)
        (ZN (by omega) (by omega) h₂))
    · exact hr _ hm
  · have hNe:=Vj hEven
    have hNew:Zz (landed p d)=ZG d c b:=
      JI hij.symm hbj hbi (QX hNe hC)
        (fun e=>hNe (hB.trans e.symm))
    rw [hNew]
    simp only [hEven,if_false] at hm
    have hFalse:(Zd p.blackKing d % 2 == 0)=false:=by simpa using hEven
    simp only [hFalse,Bool.false_eq_true,if_false,ZG] at hI
    rcases hI with ⟨h₁,h₂⟩ | ⟨_,hr⟩
    · exfalso
      exact hcne (JG
        (ZN (by omega) (by omega) h₁)
        (ZN (by omega) (by omega) h₂))
    · exact hr _ hm
def Uj {n:ℕ} (p q:Position n) (w:ℤ):ℤ:=
  w * Zb p.blackKing q.blackKing + (30-w) * Za p.blackKing q.blackKing
def RJ {n:ℕ} (p q:Position n) (w₀ w₁:ℤ):Prop:=
  blackMove p q∧
    ((∀ k,¬ matesWithin k q)∨
      (q.bishop=p.bishop∧∀ r,whiteMove q r→
        Uj p q w₀ + Zx (Zz r) w₀≤Zx (Zz p) w₀∧
        Uj p q w₁ + Zx (Zz r) w₁≤Zx (Zz p) w₁))
set_option maxHeartbeats 1200000 in
lemma Pf {n:ℕ}{p:Position n}{d b c:Square n}{w₀ w₁:ℤ}
    {i j:Fin 2} (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hLeg:p.legal) (hs:kingStep p.blackKing d)
    (hFar:QD p.whiteKing p.blackKing)
    (hReply:Jw (Zz p) (Zb p.blackKing d)
      (Za p.blackKing d) w₀ w₁=true):
    RJ p (landed p d) w₀ w₁:=by
  have hOld:=JI hij hi hj hB hC
  obtain ⟨hMove,hOutcome⟩:=Pd hij hi hj hB hC hLeg hs hFar
    (show Jw (ZG p.blackKing b c) (Zb p.blackKing d) (Za p.blackKing d)
      w₀ w₁=true by rw [← hOld];exact hReply)
  refine ⟨hMove,?_⟩
  rcases hOutcome with ⟨k,hk⟩ | hQuiet
  · exact Or.inl (fun _=>Ju hMove hk)
  · refine Or.inr ⟨hQuiet,?_⟩
    intro r hWhite
    have hQ₀:(landed p d).bishop i=some b:=(congrFun hQuiet i).trans hi
    have hQ₁:(landed p d).bishop j=some c:=(congrFun hQuiet j).trans hj
    have hProjected:Zz r∈Ug (Zz (landed p d)):=by
      by_cases hDb:squareColor d=squareColor b
      · exact Kl hWhite hij hQ₀ hQ₁ hDb
          (fun hDc=>hC (hB.trans (hDb.symm.trans hDc)))
      · have hDc:squareColor d=squareColor c:=
          QX (fun e=>hDb e.symm) (fun e=>hC (hB.trans e))
        exact Kl hWhite hij.symm hQ₁ hQ₀ hDc hDb
    have hRates:=Pe hij hi hj hB hC hs hQuiet hReply
    dsimp only at hRates
    refine ⟨?_,?_⟩
    · change w₀*Zb p.blackKing d+(30-w₀)*Za p.blackKing d+
        Zx (Zz r) w₀≤Zx (Zz p) w₀
      exact (add_le_add (le_refl (w₀*Zb p.blackKing d+(30-w₀)*Za p.blackKing d))
        (Kf (w:=w₀) hProjected)).trans hRates.1
    · change w₁*Zb p.blackKing d+(30-w₁)*Za p.blackKing d+
        Zx (Zz r) w₁≤Zx (Zz p) w₁
      exact (add_le_add (le_refl (w₁*Zb p.blackKing d+(30-w₁)*Za p.blackKing d))
        (Kf (w:=w₁) hProjected)).trans hRates.2
set_option maxHeartbeats 1200000 in
lemma Pg {n:ℕ}{p:Position n}{b c:Square n}{w₀ w₁:ℤ}
    {i j:Fin 2} (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hLeg:p.legal) (hInt:Interior p.blackKing)
    (hFar:QD p.whiteKing p.blackKing) (hCheck:Jm w₀ w₁=true):
    ∃ q,RJ p q w₀ w₁:=by
  have hOld:=JI hij hi hj hB hC
  have hp:Zz p∈JF:=by
    rw [hOld]
    exact Ke hB hC (hLeg.2.2.1 i b hi).2
  obtain ⟨⟨x,y⟩,hDelta,hReply⟩:=WR hCheck hp
  obtain ⟨d,hStep,hdx,hdy⟩:=Pa hInt hDelta
  refine ⟨landed p d,Pf hij hi hj hB hC hLeg hStep hFar ?_⟩
  rw [hdx,hdy]
  exact hReply
def JK (w₀ w₁:ℤ) (lam:ℚ) (s:Qf):ℚ:=
  lam * (Zx s w₀:ℚ) + (1-lam) * (Zx s w₁:ℚ)
def VO {n:ℕ} (p q:Position n) (w:ℚ):ℚ:=
  w * (Zb p.blackKing q.blackKing:ℚ) + (30-w) * (Za p.blackKing q.blackKing:ℚ)
lemma Ph {w₀ w₁:ℤ}{p:Qf} (h:Jm w₀ w₁=true)
    (hp:p∈JF):
    (0≤Zx p w₀∧Zx p w₀≤15)∧
      (0≤Zx p w₁∧Zx p w₁≤15):=by
  have h' : VK w₀ w₁ p=true:=List.all_eq_true.mp h p hp
  simp only [VK,Bool.and_eq_true,decide_eq_true_eq] at h'
  tauto
lemma Km {w₀ w₁:ℤ}{lam:ℚ}{p:Qf}
    (h:Jm w₀ w₁=true) (hp:p∈JF) (hlam₀:0≤lam) (hlam₁:lam≤1):
    0≤JK w₀ w₁ lam p∧JK w₀ w₁ lam p≤15:=by
  obtain ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩:=Ph h hp
  have hz₀:0≤(Zx p w₀:ℚ):=by exact_mod_cast h₀
  have hz₁:(Zx p w₀:ℚ)≤15:=by exact_mod_cast h₁
  have hz₂:0≤(Zx p w₁:ℚ):=by exact_mod_cast h₂
  have hz₃:(Zx p w₁:ℚ)≤15:=by exact_mod_cast h₃
  have hμ:0≤1-lam:=by linarith
  unfold JK
  exact ⟨add_nonneg (mul_nonneg hlam₀ hz₀) (mul_nonneg hμ hz₂),
    (add_le_add (mul_le_mul_of_nonneg_left hz₁ hlam₀)
      (mul_le_mul_of_nonneg_left hz₃ hμ)).trans (by ring_nf;norm_num)⟩
lemma Pj {n:ℕ}{p q r:Position n}{w₀ w₁:ℤ}{lam:ℚ}
    (hlam₀:0≤lam) (hlam₁:lam≤1)
    (h₀:Uj p q w₀ + Zx (Zz r) w₀≤Zx (Zz p) w₀)
    (h₁:Uj p q w₁ + Zx (Zz r) w₁≤Zx (Zz p) w₁):
    VO p q (lam * w₀ + (1-lam) * w₁) +
        JK w₀ w₁ lam (Zz r)≤JK w₀ w₁ lam (Zz p):=by
  have hz₀:(Uj p q w₀:ℚ) + (Zx (Zz r) w₀:ℚ)≤
      (Zx (Zz p) w₀:ℚ):=by exact_mod_cast h₀
  have hz₁:(Uj p q w₁:ℚ) + (Zx (Zz r) w₁:ℚ)≤
      (Zx (Zz p) w₁:ℚ):=by exact_mod_cast h₁
  have hμ:0≤1-lam:=by linarith
  have h:=add_le_add (mul_le_mul_of_nonneg_left hz₀ hlam₀) (mul_le_mul_of_nonneg_left hz₁ hμ)
  unfold Uj at h
  push_cast at h
  unfold VO JK
  linarith only [h]
def Kn (w₀ w₁:ℤ):Prop:=
  (w₀=15∧w₁=18)∨(w₀=18∧w₁=20)∨(w₀=20∧w₁=30)
lemma Pk {w:ℚ} (h₀:15≤w) (h₁:w≤30):
    ∃ w₀ w₁:ℤ,Kn w₀ w₁∧
      ∃ lam:ℚ,0≤lam∧lam≤1∧w=lam*w₀+(1-lam)*w₁:=by
  by_cases h:w≤18
  · refine ⟨15,18,Or.inl ⟨rfl,rfl⟩,(18-w)/3,?_,?_,?_⟩ <;> push_cast <;> linarith
  · by_cases hh:w≤20
    · refine ⟨18,20,Or.inr (Or.inl ⟨rfl,rfl⟩),(20-w)/2,?_,?_,?_⟩ <;> push_cast <;> linarith
    · refine ⟨20,30,Or.inr (Or.inr ⟨rfl,rfl⟩),(30-w)/10,?_,?_,?_⟩ <;> push_cast <;> linarith
def JL {n:ℕ} (p:Position n) (w:ℚ):ℚ:=
  w * (p.blackKing.1.val:ℚ) + (30-w) * (p.blackKing.2.val:ℚ)
lemma Pl {n:ℕ} (p q r:Position n) (w:ℚ) (h:whiteMove q r):
    VO p q w=JL r w - JL p w:=by
  unfold VO JL Zb Za
  rw [h.2.1]
  push_cast
  ring
def ZF (l m r:ℤ):Prop:=(l < m∧m < r)∨(r < m∧m < l)
lemma Ko {c l m r:ℤ} (hc:0≤c) (h:ZF (Ze c l) m r)
    (h₁: -c≤r) (h₂:r≤c):ZF l m r:=by
  unfold ZF at h ⊢
  have hB:=ZO hc l
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine Or.inl ⟨?_,hb⟩
    by_cases hl:l≤-c
    · omega
    · by_cases hr:c≤l
      · rw [QK hc hr] at ha
        omega
      · rw [Qe (by omega: -c≤l) (by omega:l≤c)] at ha
        exact ha
  · refine Or.inr ⟨ha,?_⟩
    by_cases hr:c≤l
    · omega
    · by_cases hl:l≤-c
      · rw [QJ hc hl] at hb
        omega
      · rw [Qe (by omega: -c≤l) (by omega:l≤c)] at hb
        exact hb
lemma VP {l m r:ℤ} (h:(m-l)*(m-r) < 0):
    ZF l m r:=by
  rcases lt_or_ge l m with hl | hl
  · refine Or.inl ⟨hl,?_⟩
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (by omega:0≤ m-l) (by omega:0≤ m-r))) h
  · refine Or.inr ⟨?_,?_⟩
    · by_contra! hn
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
        (by omega:m-l≤0) (by omega:m-r≤0))) h
    · by_contra! hn
      have he:m-l=0:=by omega
      simp [he] at h
lemma Kp {n:ℕ}{a b k d:Square n}
    (hbk:Zd a b=Zd a k) (hkd:Zd a k=Zd a d)
    (h:ZF (Zf a b) (Zf a k) (Zf a d)):
    between b.1 k.1 d.1∧between b.2 k.2 d.2∧distance b.1 k.1=distance b.2 k.2:=by
  unfold ZF Zf at h
  unfold Zd at hbk hkd
  refine ⟨?_,?_,?_⟩
  · unfold between
    simp only [Nat.min_def,Nat.max_def]
    rcases h with h | h <;> split_ifs <;> omega
  · unfold between
    simp only [Nat.min_def,Nat.max_def]
    rcases h with h | h <;> split_ifs <;> omega
  · unfold distance
    simp only [Nat.min_def,Nat.max_def]
    split_ifs <;> omega
lemma Kq {n:ℕ}{a b k d:Square n}
    (hbk:Zf a b=Zf a k) (hkd:Zf a k=Zf a d)
    (h:ZF (Zd a b) (Zd a k) (Zd a d)):
    between b.1 k.1 d.1∧between b.2 k.2 d.2∧distance b.1 k.1=distance b.2 k.2:=by
  unfold ZF Zd at h
  unfold Zf at hbk hkd
  refine ⟨?_,?_,?_⟩
  · unfold between
    simp only [Nat.min_def,Nat.max_def]
    rcases h with h | h <;> split_ifs <;> omega
  · unfold between
    simp only [Nat.min_def,Nat.max_def]
    rcases h with h | h <;> split_ifs <;> omega
  · unfold distance
    simp only [Nat.min_def,Nat.max_def]
    split_ifs <;> omega
lemma Pm {n:ℕ}{a b k d:Square n}{r:ℤ}
    {occupied:Square n→Prop} (hOcc:occupied k)
    (hMatch:Ze r (Zd a b)=Zd a d)
    (hKing:Zd a k=Zd a d)
    (hBetween:(Zf a k-Ze r (Zf a b))*(Zf a k-Zf a d) < 0)
    (hu₁: -r < Zd a d) (hu₂:Zd a d < r)
    (hv₁: -r≤Zf a d) (hv₂:Zf a d≤r):¬ bishopStep b d occupied:=by
  intro h
  have hEq:=ZN hu₁ hu₂ hMatch
  have hBet:=Ko (by omega:0≤r) (VP hBetween) hv₁ hv₂
  have hIn:=Kp (hEq.trans hKing.symm) hKing hBet
  exact (h.2.2 k hIn.1 hIn.2.1 hIn.2.2) hOcc
lemma Pn {n:ℕ}{a b k d:Square n}{r:ℤ}
    {occupied:Square n→Prop} (hOcc:occupied k)
    (hMatch:Ze r (Zf a b)=Zf a d)
    (hKing:Zf a k=Zf a d)
    (hBetween:(Zd a k-Ze r (Zd a b))*(Zd a k-Zd a d) < 0)
    (hv₁: -r < Zf a d) (hv₂:Zf a d < r)
    (hu₁: -r≤Zd a d) (hu₂:Zd a d≤r):¬ bishopStep b d occupied:=by
  intro h
  have hEq:=ZN hv₁ hv₂ hMatch
  have hBet:=Ko (by omega:0≤r) (VP hBetween) hu₁ hu₂
  have hIn:=Kq (hEq.trans hKing.symm) hKing hBet
  exact (h.2.2 k hIn.1 hIn.2.1 hIn.2.2) hOcc
lemma Po {n:ℕ}{a k d:Square n}
    (hStep:kingStep a d)
    (hClear:
      max |Ze 4 (Zb a k)-Zb a d| |Ze 4 (Za a k)-Za a d| > 1):
    k≠d∧¬ kingStep k d:=by
  have hx:=Zv.mp hStep.2.1
  have hy:=Zv.mp hStep.2.2
  change -1≤Zb a d∧Zb a d≤1 at hx
  change -1≤Za a d∧Za a d≤1 at hy
  have hImpossible (h₁: -1≤Zb k d∧Zb k d≤1)
      (h₂: -1≤Za k d∧Za k d≤1):False:=by
    have hex:Zb a k=Zb a d - Zb k d:=by unfold Zb;ring
    have hey:Za a k=Za a d - Za k d:=by unfold Za;ring
    rw [Qe (by omega: -4≤Zb a k) (by omega:Zb a k≤4),
        Qe (by omega: -4≤Za a k) (by omega:Za a k≤4)] at hClear
    have ax:|Zb a k - Zb a d|≤1:=abs_le.mpr (by omega)
    have ay:|Za a k - Za a d|≤1:=abs_le.mpr (by omega)
    exact (not_lt_of_ge (max_le ax ay)) hClear
  constructor
  · intro h
    subst k
    exact hImpossible (by simp [Zb]) (by simp [Za])
  · intro hs
    exact hImpossible (Zv.mp hs.2.1) (Zv.mp hs.2.2)
lemma Pp {n:ℕ}{a d k b:Square n}
    {r kx ky:ℤ}{occ:Square n→Prop}
    (hkx:Ze 4 (Zb a k)=kx) (hky:Ze 4 (Za a k)=ky)
    (hKx₁: -4 < kx) (hKx₂:kx < 4) (hKy₁: -4 < ky) (hKy₂:ky < 4)
    (hOcc:occ k)
    (hMatch:Ze r (Zd a b)=Zd a d)
    (hKu:kx+ky=Zd a d)
    (hBetween:(kx-ky-Ze r (Zf a b))*(kx-ky-Zf a d) < 0)
    (hu₁: -r < Zd a d) (hu₂:Zd a d < r)
    (hv₁: -r≤Zf a d) (hv₂:Zf a d≤r):
    ¬bishopStep b d occ:=by
  have hx:=ZN hKx₁ hKx₂ hkx
  have hy:=ZN hKy₁ hKy₂ hky
  apply Pm hOcc hMatch _ _ hu₁ hu₂ hv₁ hv₂
  · rw [ZV,hx,hy]
    exact hKu
  · rw [Qa a k,hx,hy]
    exact hBetween
lemma Pq {n:ℕ}{a d k b:Square n}
    {r kx ky:ℤ}{occ:Square n→Prop}
    (hkx:Ze 4 (Zb a k)=kx) (hky:Ze 4 (Za a k)=ky)
    (hKx₁: -4 < kx) (hKx₂:kx < 4) (hKy₁: -4 < ky) (hKy₂:ky < 4)
    (hOcc:occ k)
    (hMatch:Ze r (Zf a b)=Zf a d)
    (hKv:kx-ky=Zf a d)
    (hBetween:(kx+ky-Ze r (Zd a b))*(kx+ky-Zd a d) < 0)
    (hv₁: -r < Zf a d) (hv₂:Zf a d < r)
    (hu₁: -r≤Zd a d) (hu₂:Zd a d≤r):
    ¬bishopStep b d occ:=by
  have hx:=ZN hKx₁ hKx₂ hkx
  have hy:=ZN hKy₁ hKy₂ hky
  apply Pn hOcc hMatch _ _ hv₁ hv₂ hu₁ hu₂
  · rw [Qa,hx,hy]
    exact hKv
  · rw [ZV a k,hx,hy]
    exact hBetween
lemma Vk (r:ℤ):Monotone (Ze r):=by
  intro a b h
  unfold Ze
  exact max_le_max le_rfl (min_le_min le_rfl h)
lemma Kr {r a b k:ℤ} (hr:0≤r)
    (h:ZF (Ze r a) k (Ze r b)):ZF a k b:=by
  obtain ⟨haLo,haHi⟩:=ZO hr a
  obtain ⟨hbLo,hbHi⟩:=ZO hr b
  have hk:Ze r k=k:=by
    apply Qe <;> rcases h with h | h <;> omega
  rcases h with h | h
  · refine Or.inl ⟨?_,?_⟩
    · by_contra! he
      have hh:=Vk r he
      rw [hk] at hh
      omega
    · by_contra! he
      have hh:=Vk r he
      rw [hk] at hh
      omega
  · refine Or.inr ⟨?_,?_⟩
    · by_contra! he
      have hh:=Vk r he
      rw [hk] at hh
      omega
    · by_contra! he
      have hh:=Vk r he
      rw [hk] at hh
      omega
lemma Ks {n:ℕ}{a b k d:Square n}{r fixed:ℤ}
    {occupied:Square n→Prop} (hr:0≤r) (hOcc:occupied k)
    (hb:Ze r (Zd a b)=fixed) (hd:Ze r (Zd a d)=fixed)
    (hK:Zd a k=fixed) (hf₁: -r < fixed) (hf₂:fixed < r)
    (hBet:(Zf a k - Ze r (Zf a b))*(Zf a k - Ze r (Zf a d)) < 0):
    ¬bishopStep b d occupied:=by
  intro h
  have hB:=ZN hf₁ hf₂ hb
  have hD:=ZN hf₁ hf₂ hd
  have hBetween:=Kr hr (VP hBet)
  have hIn:=Kp (hB.trans hK.symm) (hK.trans hD.symm) hBetween
  exact (h.2.2 k hIn.1 hIn.2.1 hIn.2.2) hOcc
lemma Kt {n:ℕ}{a b k d:Square n}{r fixed:ℤ}
    {occupied:Square n→Prop} (hr:0≤r) (hOcc:occupied k)
    (hb:Ze r (Zf a b)=fixed) (hd:Ze r (Zf a d)=fixed)
    (hK:Zf a k=fixed) (hf₁: -r < fixed) (hf₂:fixed < r)
    (hBet:(Zd a k - Ze r (Zd a b))*(Zd a k - Ze r (Zd a d)) < 0):
    ¬bishopStep b d occupied:=by
  intro h
  have hB:=ZN hf₁ hf₂ hb
  have hD:=ZN hf₁ hf₂ hd
  have hBetween:=Kr hr (VP hBet)
  have hIn:=Kq (hB.trans hK.symm) (hK.trans hD.symm) hBetween
  exact (h.2.2 k hIn.1 hIn.2.1 hIn.2.2) hOcc
def Jx {n:ℕ} (r:ℤ) (a k b d:Square n):Prop:=
  let kx:=Ze 4 (Zb a k)
  let ky:=Ze 4 (Za a k)
  let bu:=Ze r (Zd a b)
  let bv:=Ze r (Zf a b)
  let du:=Zd a d
  let dv:=Zf a d
  (bu≠du∧bv≠dv)∨
    ((-4 < kx∧kx < 4)∧(-4 < ky∧ky < 4)∧
      ((bu=du∧kx+ky=du∧(kx-ky-bv)*(kx-ky-dv) < 0)∨
       (bv=dv∧kx-ky=dv∧(kx+ky-bu)*(kx+ky-du) < 0)))
lemma Pr {n:ℕ}{r:ℤ}{a k b d:Square n}
    {occupied:Square n→Prop} (hOcc:occupied k)
    (hu: -r < Zd a d∧Zd a d < r)
    (hv: -r < Zf a d∧Zf a d < r)
    (h:Jx r a k b d):¬bishopStep b d occupied:=by
  dsimp only [Jx] at h
  rcases h with ⟨hu',hv'⟩ | ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,h⟩
  · exact RF hu' hv' hu.1.le hu.2.le hv.1.le hv.2.le
  · rcases h with ⟨hM,hK,hBet⟩ | ⟨hM,hK,hBet⟩
    · exact Pp rfl rfl hx₁ hx₂ hy₁ hy₂
        hOcc hM hK hBet hu.1 hu.2 hv.1.le hv.2.le
    · exact Pq rfl rfl hx₁ hx₂ hy₁ hy₂
        hOcc hM hK hBet hv.1 hv.2 hu.1.le hu.2.le
def QY {n:ℕ} (a:Square n):Prop:=
  a.1.val+1 < n∧0 < a.2.val∧a.2.val+1 < n
lemma Ps {n:ℕ}{a:Square n} (h:QY a)
    {x y:ℤ} (hδ:(x,y)∈ZY) (hX:0≤ min 6 (a.1.val:ℤ) + x):
    ∃ d:Square n,kingStep a d∧Zb a d=x∧Za a d=y:=by
  obtain ⟨hx,hy,hn⟩:=Vh hδ
  obtain ⟨ha₁,ha₂,ha₃⟩:=h
  let X:ℤ:=(a.1.val:ℤ)+x
  let Y:ℤ:=(a.2.val:ℤ)+y
  have hLo:min 6 (a.1.val:ℤ)≤(a.1.val:ℤ):=min_le_right _ _
  have hX' : 0≤X∧X < n:=by dsimp [X];omega
  have hY:0≤Y∧Y < n:=by dsimp [Y];omega
  let d:Square n:=(⟨X.toNat,by omega⟩,⟨Y.toNat,by omega⟩)
  have hdx:Zb a d=x:=by unfold Zb;dsimp [d,X];omega
  have hdy:Za a d=y:=by unfold Za;dsimp [d,Y];omega
  refine ⟨d,⟨?_,Zv.mpr ?_,Zv.mpr ?_⟩,hdx,hdy⟩
  · intro he
    have hx0:x=0:=by rw [← hdx,← he];simp [Zb]
    have hy0:y=0:=by rw [← hdy,← he];simp [Za]
    exact hn.elim (fun h=>h hx0) (fun h=>h hy0)
  · change -1≤Zb a d∧Zb a d≤1
    simpa only [hdx] using hx
  · change -1≤Za a d∧Za a d≤1
    simpa only [hdy] using hy
def RK {n:ℕ} (a k d:Square n):Prop:=
  max |Ze 4 (Zb a k)-Zb a d| |Ze 4 (Za a k)-Za a d| > 1
def QA {n:ℕ} (r:ℤ) (a b d:Square n):Prop:=
  Ze r (Zd a b)=Zd a d∧Ze r (Zf a b)=Zf a d
lemma Ku {n:ℕ}{p:Position n}{d b c:Square n}
    {i j:Fin 2}{r:ℤ} (hR:3≤r)
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor b=squareColor d) (hOpp:squareColor b≠squareColor c)
    (hLeg:p.legal) (hStep:kingStep p.blackKing d) (hKing:RK p.blackKing p.whiteKing d)
    (hRay:QA r p.blackKing b d∨Jx r p.blackKing p.whiteKing b d):
    blackMove p (landed p d)∧
      ((∃ k,p.bishop k=some d)∨(landed p d).bishop=p.bishop):=by
  obtain ⟨hNeK,hStepK⟩:=Po hStep hKing
  have hx: -1≤Zb p.blackKing d∧Zb p.blackKing d≤1:=Zv.mp hStep.2.1
  have hy: -1≤Za p.blackKing d∧Za p.blackKing d≤1:=Zv.mp hStep.2.2
  have hu: -r < Zd p.blackKing d∧Zd p.blackKing d < r:=by rw [ZV];omega
  have hv: -r < Zf p.blackKing d∧Zf p.blackKing d < r:=by rw [Qa];omega
  have hCColor:squareColor c≠squareColor d:=fun h=>hOpp (hB.trans h.symm)
  have hCN:c≠d:=fun h=>hCColor (congrArg squareColor h)
  have hLegalB:(landed p d).legal:=RI hLeg hNeK hStepK
  constructor
  · refine ⟨hLegalB,rfl,hStep,fun _=>rfl,?_⟩
    apply VN
    intro k z hk hze
    by_cases hKi:k=i
    · subst k
      have hEq:z=b:=Option.some.inj (hk.symm.trans hi)
      subst z
      rcases hRay with ⟨hRayU,hRayV⟩ | hRay
      · exact False.elim (hze (JG
          (ZN hu.1 hu.2 hRayU) (ZN hv.1 hv.2 hRayV)))
      · exact Pr (Or.inl rfl) hu hv hRay
    · have hKj:k=j:=by omega
      subst k
      have hEq:z=c:=Option.some.inj (hk.symm.trans hj)
      subst z
      exact fun h=>hCColor (Jl h)
  · by_cases hbd:b=d
    · exact Or.inl ⟨i,hbd ▸ hi⟩
    · exact Or.inr (Ki hij hi hj hbd hCN)
lemma Vl {n:ℕ}{p:Position n}{b c:Square n}{i j:Fin 2}
    {dx dy:ℤ} (hδ:(dx,dy)∈ZY)
    (hLeg:p.legal) (hOther:QY p.blackKing)
    (hX:0≤ min 6 (p.blackKing.1.val:ℤ)+dx)
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hKing:max |Ze 4 (Zb p.blackKing p.whiteKing)-dx|
                 |Ze 4 (Za p.blackKing p.whiteKing)-dy| > 1)
    (hRay:∀ d,Zb p.blackKing d=dx→Za p.blackKing d=dy→
      if (dx+dy)%2=0 then
        QA 6 p.blackKing b d∨Jx 6 p.blackKing p.whiteKing b d
      else QA 5 p.blackKing c d∨Jx 5 p.blackKing p.whiteKing c d):
    ∃ q,blackMove p q∧Zb p.blackKing q.blackKing=dx∧Za p.blackKing q.blackKing=dy∧
      ((∃ k,p.bishop k=some q.blackKing)∨q.bishop=p.bishop):=by
  obtain ⟨d,hStep,hx,hy⟩:=Ps hOther hδ hX
  have hK:RK p.blackKing p.whiteKing d:=by
    unfold RK
    rwa [hx,hy]
  have hDiag:Zd p.blackKing d=dx+dy:=by rw [ZV,hx,hy]
  have hC' : squareColor b≠squareColor c:=fun e=>hC (hB.trans e)
  have hR:=hRay d hx hy
  by_cases h:(dx+dy)%2=0
  · have he:squareColor p.blackKing=squareColor d:=by
      apply Vi
      rwa [hDiag]
    rw [if_pos h] at hR
    obtain ⟨hMove,hOutcome⟩:=Ku (by decide:3≤(6:ℤ))
      hij hi hj (hB.symm.trans he) hC' hLeg hStep hK hR
    exact ⟨landed p d,hMove,hx,hy,hOutcome⟩
  · have hn:squareColor p.blackKing≠squareColor d:=by
      apply Vj
      rwa [hDiag]
    rw [if_neg h] at hR
    obtain ⟨hMove,hOutcome⟩:=Ku (by decide:3≤(5:ℤ))
      hij.symm hj hi (QX hC hn) hC'.symm hLeg hStep hK hR
    exact ⟨landed p d,hMove,hx,hy,hOutcome⟩
structure Zc where
  x:ℤ
  k:ℤ
  h:ℤ
  a:ℤ
  v:ℤ
  b:ℤ
  w:ℤ
def ZC {n:ℕ} (a k b c:Square n):Zc:=
  ⟨min 6 (a.1.val:ℤ),Ze 4 (Zb a k),Ze 4 (Za a k),
   Ze 6 (Zd a b),Ze 6 (Zf a b),
   Ze 5 (Zd a c),Ze 5 (Zf a c)⟩
def Vm (kx ky a v r:ℤ):Prop:=
  ¬ (|a| < r∧|v| < r∧a+v=2*kx∧a-v=2*ky)
def Zr (s:Zc):Prop:=
  -s.x≤ s.k∧1 < max |s.k| |s.h|∧
  ¬ (s.a=0∧s.v=0)∧ -2*s.x≤ min (s.a+s.v) (s.b+s.w)∧
  (max |s.k| |s.h| = 4∨(Vm s.k s.h s.a s.v 6∧Vm s.k s.h s.b s.w 5))
lemma QB {r x:ℤ} (h:|Ze r x| < r):
    x=Ze r x:=by
  obtain ⟨h₁,h₂⟩:=abs_lt.mp h
  exact ZN h₁ h₂ rfl
lemma Pt {r m a b:ℤ} (hr:0≤r) (hm:0≤ m) (hs: -m≤a+b):
    -m≤Ze r a + Ze r b:=by
  unfold Ze
  simp only [max_def,min_def]
  split_ifs <;> omega
lemma Pu {n:ℕ} (a b:Square n): -(2*(a.1.val:ℤ))≤Zd a b+Zf a b:=by
  unfold Zd Zf
  omega
lemma Kv {n:ℕ} (a b:Square n){r:ℤ} (hr:0≤r) (hR:r≤6):
    -2*min 6 (a.1.val:ℤ)≤Ze r (Zd a b) + Ze r (Zf a b):=by
  by_cases h:6≤(a.1.val:ℤ)
  · rw [min_eq_left h]
    have h₁:=(ZO hr (Zd a b)).1
    have h₂:=(ZO hr (Zf a b)).1
    omega
  · rw [min_eq_right (by omega:(a.1.val:ℤ)≤6)]
    exact Pt hr (by omega) (Pu a b)
lemma Pv {n:ℕ} (a k:Square n):
    -min 6 (a.1.val:ℤ)≤Ze 4 (Zb a k):=by
  by_cases h:6≤(a.1.val:ℤ)
  · rw [min_eq_left h]
    have:=(ZO (by decide:0≤(4:ℤ)) (Zb a k)).1
    omega
  · rw [min_eq_right (by omega:(a.1.val:ℤ)≤6)]
    by_cases h' : 4≤(a.1.val:ℤ)
    · have:=(ZO (by decide:0≤(4:ℤ)) (Zb a k)).1
      omega
    · have he:Ze 4 (-(a.1.val:ℤ)) = -(a.1.val:ℤ):=
        Qe (by omega) (by omega)
      have hm:=Vk 4 (show -(a.1.val:ℤ)≤Zb a k by unfold Zb;omega)
      rw [he] at hm
      exact hm
lemma Pw {n:ℕ}{a k:Square n}
    (hne:k≠a) (hStep:¬ kingStep k a):
    1 < max |Ze 4 (Zb a k)| |Ze 4 (Za a k)|:=by
  by_contra! h
  have hx:=(max_le_iff.mp h).1
  have hy:=(max_le_iff.mp h).2
  have hx':=QB (lt_of_le_of_lt hx (by norm_num))
  have hy':=QB (lt_of_le_of_lt hy (by norm_num))
  rw [← hx'] at hx
  rw [← hy'] at hy
  have hhx:=abs_le.mp hx
  have hhy:=abs_le.mp hy
  apply hStep
  refine ⟨hne,Zv.mpr ?_,Zv.mpr ?_⟩
  · unfold Zb at hhx
    omega
  · unfold Za at hhy
    omega
lemma Px {n:ℕ}{a b:Square n} (h:b≠a):
    ¬ (Ze 6 (Zd a b)=0∧Ze 6 (Zf a b)=0):=by
  rintro ⟨hu,hv⟩
  have hU:Zd a b=0:=ZN (by norm_num) (by norm_num) hu
  have hV:Zf a b=0:=ZN (by norm_num) (by norm_num) hv
  apply h
  apply JG (anchor:=a)
  · unfold Zd at hU ⊢
    omega
  · unfold Zf at hV ⊢
    omega
lemma Kw {n:ℕ}{a b k:Square n}{r:ℤ}
    (hBK:b≠k) (hx:|Ze 4 (Zb a k)| < 4)
    (hy:|Ze 4 (Za a k)| < 4):
    Vm (Ze 4 (Zb a k)) (Ze 4 (Za a k))
      (Ze r (Zd a b)) (Ze r (Zf a b)) r:=by
  rintro ⟨ha,hv,hU,hV⟩
  simp only [← QB ha,← QB hv,← QB hx,
    ← QB hy] at hU hV
  simp only [Zd,Zf,Zb,Za] at hU hV
  apply hBK
  apply Prod.ext <;> apply Fin.ext <;> omega
lemma JM {n:ℕ}{p:Position n}{i j:Fin 2}{b c:Square n}
    (hLeg:p.legal) (hi:p.bishop i=some b) (hj:p.bishop j=some c):
    Zr (ZC p.blackKing p.whiteKing b c):=by
  have ⟨hbW,hbB⟩:=hLeg.2.2.1 i b hi
  have ⟨hcW,_⟩:=hLeg.2.2.1 j c hj
  unfold Zr ZC
  refine ⟨Pv _ _,Pw hLeg.1 hLeg.2.1,
    Px hbB,le_min (Kv _ _ (by decide) (by decide))
      (Kv _ _ (by decide) (by decide)),?_⟩
  have h₁:=abs_le.mpr (ZO (by decide:0≤(4:ℤ)) (Zb p.blackKing p.whiteKing))
  have h₂:=abs_le.mpr (ZO (by decide:0≤(4:ℤ)) (Za p.blackKing p.whiteKing))
  rcases lt_or_eq_of_le (max_le h₁ h₂) with hlt | heq
  · obtain ⟨hx,hy⟩:=max_lt_iff.mp hlt
    exact Or.inr ⟨Kw hbW hx hy,Kw hcW hx hy⟩
  · exact Or.inl heq
lemma Kx {r a b:ℤ} (hr:0≤r) (h₁: -1≤b-a) (h₂:b-a≤1):
    ∃ z∈([-1,0,1]:List ℤ),Ze r b=Ze r (Ze r a+z):=by
  let z:=Ze r b - Ze r a
  have hBounds: -1≤z∧z≤1:=by
    dsimp [z]
    unfold Ze
    simp only [max_def,min_def]
    split_ifs <;> omega
  refine ⟨z,?_,?_⟩
  · simp
    omega
  · have hn:Ze r a + z=Ze r b:=by dsimp [z];omega
    rw [hn]
    exact (Qe (ZO hr b).1 (ZO hr b).2).symm
def Qo (s:Zc) (fixed l r:ℤ) (alongU:Bool):Prop:=
  (fixed=0∧l*r < 0)∨
    (|s.k| < 4∧|s.h| < 4∧
      (if alongU then s.k+s.h else s.k-s.h)=fixed∧
      ((if alongU then s.k-s.h else s.k+s.h)-l)*
        ((if alongU then s.k-s.h else s.k+s.h)-r) < 0)
lemma Py {n:ℕ}{p:Position n}{b c old new:Square n}{r:ℤ}
    (hr:0≤r) (hRay:bishopStep old new
      (fun s=>s=p.whiteKing∨s=p.blackKing∨∃ j,p.bishop j=some s))
    (hU:Zd p.blackKing old=Zd p.blackKing new)
    (hSmall:|Ze r (Zd p.blackKing old)| < r):
    ¬ Qo (ZC p.blackKing p.whiteKing b c)
      (Ze r (Zd p.blackKing old))
      (Ze r (Zf p.blackKing old)) (Ze r (Zf p.blackKing new)) true:=by
  unfold Qo ZC
  simp only [if_true]
  intro h
  obtain ⟨hLow,hHigh⟩:=abs_lt.mp hSmall
  rcases h with ⟨h0,hProd⟩ | ⟨hKx,hKy,hK,hProd⟩
  · have hk:Zd p.blackKing p.blackKing=Ze r (Zd p.blackKing old):=by
      rw [h0]
      unfold Zd
      ring
    have hProd' :
        (Zf p.blackKing p.blackKing-Ze r (Zf p.blackKing old))*
          (Zf p.blackKing p.blackKing-Ze r (Zf p.blackKing new)) < 0:=by
      have hz:Zf p.blackKing p.blackKing=0:=by unfold Zf;ring
      rw [hz]
      simpa using hProd
    exact Ks hr (Or.inr (Or.inl rfl)) rfl
      (by rw [← hU]) hk hLow hHigh hProd' hRay
  · rw [← QB hKx,← QB hKy] at hK hProd
    have hk:Zd p.blackKing p.whiteKing=Ze r (Zd p.blackKing old):=by
      rw [ZV]
      exact hK
    rw [← Qa] at hProd
    exact Ks hr (Or.inl rfl) rfl
      (by rw [← hU]) hk hLow hHigh hProd hRay
lemma Pz {n:ℕ}{p:Position n}{b c old new:Square n}{r:ℤ}
    (hr:0≤r) (hRay:bishopStep old new
      (fun s=>s=p.whiteKing∨s=p.blackKing∨∃ j,p.bishop j=some s))
    (hV:Zf p.blackKing old=Zf p.blackKing new)
    (hSmall:|Ze r (Zf p.blackKing old)| < r):
    ¬ Qo (ZC p.blackKing p.whiteKing b c)
      (Ze r (Zf p.blackKing old))
      (Ze r (Zd p.blackKing old)) (Ze r (Zd p.blackKing new)) false:=by
  unfold Qo ZC
  simp only [if_false]
  intro h
  obtain ⟨hLow,hHigh⟩:=abs_lt.mp hSmall
  rcases h with ⟨h0,hProd⟩ | ⟨hKx,hKy,hK,hProd⟩
  · have hk:Zf p.blackKing p.blackKing=Ze r (Zf p.blackKing old):=by
      rw [h0]
      unfold Zf
      ring
    have hProd' :
        (Zd p.blackKing p.blackKing-Ze r (Zd p.blackKing old))*
          (Zd p.blackKing p.blackKing-Ze r (Zd p.blackKing new)) < 0:=by
      have hz:Zd p.blackKing p.blackKing=0:=by unfold Zd;ring
      rw [hz]
      simpa using hProd
    exact Kt hr (Or.inr (Or.inl rfl)) rfl
      (by rw [← hV]) hk hLow hHigh hProd' hRay
  · rw [← QB hKx,← QB hKy] at hK hProd
    have hk:Zf p.blackKing p.whiteKing=Ze r (Zf p.blackKing old):=by
      rw [Qa]
      exact hK
    rw [← ZV] at hProd
    exact Kt hr (Or.inl rfl) rfl
      (by rw [← hV]) hk hLow hHigh hProd hRay
lemma Ky {n:ℕ}{p:Position n}{b c o t:Square n}{r:ℤ}
    (hr:0≤r) (h:bishopStep o t
      (fun s=>s=p.whiteKing∨s=p.blackKing∨∃ j,p.bishop j=some s))
    (hV:Zf p.blackKing o=Zf p.blackKing t):
    |Ze r (Zf p.blackKing o)| = r∨
      ¬ Qo (ZC p.blackKing p.whiteKing b c)
        (Ze r (Zf p.blackKing o)) (Ze r (Zd p.blackKing o))
        (Ze r (Zd p.blackKing t)) false:=by
  rcases lt_or_eq_of_le (abs_le.mpr (ZO hr (Zf p.blackKing o))) with hs | heq
  · exact Or.inr (Pz hr h hV hs)
  · exact Or.inl heq
lemma Kz {n:ℕ}{p:Position n}{b c o t:Square n}{r:ℤ}
    (hr:0≤r) (h:bishopStep o t
      (fun s=>s=p.whiteKing∨s=p.blackKing∨∃ j,p.bishop j=some s))
    (hU:Zd p.blackKing o=Zd p.blackKing t):
    |Ze r (Zd p.blackKing o)| = r∨
      ¬ Qo (ZC p.blackKing p.whiteKing b c)
        (Ze r (Zd p.blackKing o)) (Ze r (Zf p.blackKing o))
        (Ze r (Zf p.blackKing t)) true:=by
  rcases lt_or_eq_of_le (abs_le.mpr (ZO hr (Zd p.blackKing o))) with hs | heq
  · exact Or.inr (Py hr h hU hs)
  · exact Or.inl heq
def Zp (r z:ℤ):Prop:=-r≤z∧z≤r∧z % 2=r % 2
def Qg (s t:Zc):Prop:=
  (∃ dx∈([-1,0,1]:List ℤ),∃ dy∈([-1,0,1]:List ℤ),
    t = {s with k:=Ze 4 (s.k+dx),h:=Ze 4 (s.h+dy)})∨
  (∃ a,Zp 6 a∧t = {s with a:=a}∧
    (|s.v| = 6∨¬ Qo s s.v s.a a false))∨
  (∃ v,Zp 6 v∧t = {s with v:=v}∧
    (|s.a| = 6∨¬ Qo s s.a s.v v true))∨
  (∃ b,Zp 5 b∧t = {s with b:=b}∧
    (|s.w| = 5∨¬ Qo s s.w s.b b false))∨
  (∃ w,Zp 5 w∧t = {s with w:=w}∧
    (|s.b| = 5∨¬ Qo s s.b s.w w true))
lemma JN {r z:ℤ} (hr:0≤r) (h:z % 2=r % 2):
    Zp r (Ze r z):=
  ⟨(ZO hr z).1,(ZO hr z).2,(UH hr h).trans h⟩
lemma PA {n:ℕ}{p q:Position n}{i j:Fin 2}
    {b c e f:Square n} (h:whiteMove p q) (hij:i≠j)
    (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (he:q.bishop i=some e) (hf:q.bishop j=some f)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c):
    Qg (ZC p.blackKing p.whiteKing b c) (ZC q.blackKing q.whiteKing e f)∧
      Zr (ZC q.blackKing q.whiteKing e f):=by
  refine ⟨?_,JM h.1 he hf⟩
  rw [h.2.1]
  rcases h.2.2 with ⟨hKing,hSame⟩ | ⟨hKing,k,old,new,hOld,hNew,hOther,hRay⟩
  · have hb:b=e:=Option.some.inj (hi.symm.trans ((congrFun hSame i).symm.trans he))
    have hc:c=f:=Option.some.inj (hj.symm.trans ((congrFun hSame j).symm.trans hf))
    obtain ⟨hx₁,hx₂⟩:=Zv.mp hKing.2.1
    obtain ⟨hy₁,hy₂⟩:=Zv.mp hKing.2.2
    have hx:Zb p.blackKing q.whiteKing - Zb p.blackKing p.whiteKing =
        (q.whiteKing.1.val:ℤ)-p.whiteKing.1.val:=by unfold Zb;ring
    have hy:Za p.blackKing q.whiteKing - Za p.blackKing p.whiteKing =
        (q.whiteKing.2.val:ℤ)-p.whiteKing.2.val:=by unfold Za;ring
    obtain ⟨dx,hxMem,hxEq⟩:=Kx (by decide:0≤(4:ℤ))
      (a:=Zb p.blackKing p.whiteKing) (b:=Zb p.blackKing q.whiteKing) (by rwa [hx]) (by rwa [hx])
    obtain ⟨dy,hyMem,hyEq⟩:=Kx (by decide:0≤(4:ℤ))
      (a:=Za p.blackKing p.whiteKing) (b:=Za p.blackKing q.whiteKing) (by rwa [hy]) (by rwa [hy])
    exact Or.inl ⟨dx,hxMem,dy,hyMem,by simp only [ZC,hxEq,hyEq,hb,hc]⟩
  · by_cases hki:i=k
    · subst k
      have heqOld:old=b:=Option.some.inj (hOld.symm.trans hi)
      have heqNew:new=e:=Option.some.inj (hNew.symm.trans he)
      have hSame:c=f:=Option.some.inj (hj.symm.trans ((hOther j hij.symm).symm.trans hf))
      subst old
      subst new
      subst f
      have hColor:squareColor p.blackKing=squareColor e:=hB.trans (Jl hRay)
      have hUE:=Uh hColor
      have hVE:=(QW p.blackKing e).symm.trans hUE
      rcases UE p.blackKing hRay with hu | hv
      · exact Or.inr (Or.inr (Or.inl ⟨_,JN (by decide) hVE,
          by simp only [ZC,hKing,hu],Kz (by decide) hRay hu⟩))
      · exact Or.inr (Or.inl ⟨_,JN (by decide) hUE,
          by simp only [ZC,hKing,hv],Ky (by decide) hRay hv⟩)
    · have hkj:j=k:=by omega
      subst k
      have heqOld:old=c:=Option.some.inj (hOld.symm.trans hj)
      have heqNew:new=f:=Option.some.inj (hNew.symm.trans hf)
      have hSame:b=e:=Option.some.inj (hi.symm.trans ((hOther i hij).symm.trans he))
      subst old
      subst new
      subst e
      have hColor:squareColor p.blackKing≠squareColor f:=
        fun h'=>hC (h'.trans (Jl hRay).symm)
      have hUF:=Ui hColor
      have hVF:=(QW p.blackKing f).symm.trans hUF
      rcases UE p.blackKing hRay with hu | hv
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,JN (by decide) hVF,
          by simp only [ZC,hKing,hu],Kz (by decide) hRay hu⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,JN (by decide) hUF,
          by simp only [ZC,hKing,hv],Ky (by decide) hRay hv⟩)))
def ZA (x r d r' step:ℤ):List ℤ:=
  let lo:=if x = -r then -r-4 else x
  let hi:=if x=r then r+4 else x
  ((Zw lo hi step).map (fun q=>Ze r' (q-d))).eraseDups
lemma JO {lo hi a:ℤ} (hl:lo≤a) (hh:a≤hi):
    a∈Zw lo hi 1:=by
  unfold Zw
  apply List.mem_map.mpr
  let k:=(a-lo).toNat
  have hk:(k:ℤ)=a-lo:=by dsimp [k];omega
  refine ⟨k,List.mem_range.mpr ?_,?_⟩
  · have hcast:(((hi-lo)/1+1).toNat:ℤ)=(hi-lo)/1+1:=by omega
    omega
  · change lo + (k:ℤ)*1=a
    omega
lemma RL {r r' z d:ℤ}
    (hr:0≤r) (hr' : 0≤r') (hR:r'≤r+1) (hd: -2≤d∧d≤2):
    Ze r' (z-d)∈ZA (Ze r z) r d r' 1:=by
  obtain ⟨a,ha₁,ha₂,_,he⟩:=RE (q:=z) hr hr' hR hd
  unfold ZA
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨a,JO ha₁ ha₂,he⟩
lemma JP {r r' z d:ℤ}
    (hr:0≤r) (hr' : 0≤r') (hR:r'≤r+1) (hd: -2≤d∧d≤2)
    (hp:z % 2=r % 2):
    Ze r' (z-d)∈ZA (Ze r z) r d r' 2:=by
  obtain ⟨a,ha₁,ha₂,haP,he⟩:=RE (q:=z) hr hr' hR hd
  have hP:a % 2=(if Ze r z = -r then -r-4 else Ze r z)%2:=by
    split_ifs
    · omega
    · exact haP.trans (UH hr hp).symm
  unfold ZA
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨a,RG ha₁ ha₂ hP,he⟩
def Jn (z dx:ℤ):List ℤ:=
  if z=6∧dx = -1 then [5,6] else [min (z+dx) 6]
lemma PB {z dx:ℤ}
    (hz:0≤z) (hd: -1≤dx∧dx≤1) (hSafe:0≤z+dx):
    min 6 (z+dx)∈Jn (min 6 z) dx:=by
  unfold Jn
  simp only [min_def]
  split_ifs <;> simp <;> omega
def Qb (s t:Zc) (dx dy:ℤ):Prop:=
  let u:=dx+dy
  let v:=dx-dy
  let par:=u%2
  t.x∈Jn s.x dx∧
  t.k∈ZA s.k 4 dx 4 1∧
  t.h∈ZA s.h 4 dy 4 1∧
    (if par=0 then
      t.a∈ZA s.a 6 u 6 2∧t.v∈ZA s.v 6 v 6 2∧
      t.b∈ZA s.b 5 u 5 2∧t.w∈ZA s.w 5 v 5 2
    else
      t.b∈ZA s.a 6 u 5 2∧t.w∈ZA s.v 6 v 5 2∧
      t.a∈ZA s.b 5 u 6 2∧t.v∈ZA s.w 5 v 6 2)
lemma RM {n:ℕ}{a d k b c:Square n}
    (hB:squareColor a=squareColor b) (hC:squareColor a≠squareColor c)
    (h:kingStep a d):
    Qb (ZC a k b c)
      (if Zd a d%2=0 then ZC d k b c else ZC d k c b)
       (Zb a d) (Za a d):=by
  have hx:=Zv.mp h.2.1
  have hy:=Zv.mp h.2.2
  change -1≤Zb a d∧Zb a d≤1 at hx
  change -1≤Za a d∧Za a d≤1 at hy
  have hU: -2≤Zd a d∧Zd a d≤2:=by rw [ZV];omega
  have hV: -2≤Zf a d∧Zf a d≤2:=by rw [Qa];omega
  have hDepth:min 6 (d.1.val:ℤ)∈Jn (min 6 (a.1.val:ℤ)) (Zb a d):=by
    have he:(a.1.val:ℤ)+Zb a d=(d.1.val:ℤ):=by unfold Zb;ring
    rw [← he]
    exact PB (by omega) hx (by rw [he];omega)
  have hk:Ze 4 (Zb d k)∈ZA (Ze 4 (Zb a k)) 4 (Zb a d) 4 1:=by
    have he:Zb d k=Zb a k-Zb a d:=by unfold Zb;ring
    rw [he]
    exact RL (by decide) (by decide) (by decide) (by omega)
  have hh:Ze 4 (Za d k)∈ZA (Ze 4 (Za a k)) 4 (Za a d) 4 1:=by
    have he:Za d k=Za a k-Za a d:=by unfold Za;ring
    rw [he]
    exact RL (by decide) (by decide) (by decide) (by omega)
  have hP₁:Zd a b % 2=6 % 2:=Uh hB
  have hP₂:Zf a b % 2=6 % 2:=(QW a b).symm.trans hP₁
  have hP₃:Zd a c % 2=5 % 2:=Ui hC
  have hP₄:Zf a c % 2=5 % 2:=(QW a c).symm.trans hP₃
  by_cases he:Zd a d % 2=0
  · rw [if_pos he]
    unfold Qb
    dsimp only [ZC]
    rw [← ZV,← Qa,if_pos he]
    refine ⟨hDepth,hk,hh,?_⟩
    rw [UF a d b,UG a d b,UF a d c,UG a d c]
    exact ⟨JP (by decide) (by decide) (by decide) hU hP₁,
      JP (by decide) (by decide) (by decide) hV hP₂,
      JP (by decide) (by decide) (by decide) hU hP₃,
      JP (by decide) (by decide) (by decide) hV hP₄⟩
  · rw [if_neg he]
    unfold Qb
    dsimp only [ZC]
    rw [← ZV,← Qa,if_neg he]
    refine ⟨hDepth,hk,hh,?_⟩
    rw [UF a d b,UG a d b,UF a d c,UG a d c]
    exact ⟨JP (by decide) (by decide) (by decide) hU hP₁,
      JP (by decide) (by decide) (by decide) hV hP₂,
      JP (by decide) (by decide) (by decide) hU hP₃,
      JP (by decide) (by decide) (by decide) hV hP₄⟩
def Zh {n:ℕ} (p:Position n):Zc:=
  match p.bishop 0,p.bishop 1 with
  | some b,some c=>
    if squareColor p.blackKing=squareColor b then ZC p.blackKing p.whiteKing b c
    else ZC p.blackKing p.whiteKing c b
  | _,_=>⟨0,0,0,0,0,0,0⟩
lemma ZR {n:ℕ}{p:Position n}{i j:Fin 2}{b c:Square n}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hb:squareColor p.blackKing=squareColor b)
    (hc:squareColor p.blackKing≠squareColor c):
    Zh p=ZC p.blackKing p.whiteKing b c:=by
  fin_cases i <;> fin_cases j
  · contradiction
  · have h0:p.bishop 0=some b:=hi
    have h1:p.bishop 1=some c:=hj
    simp [Zh,h0,h1,hb]
  · have h0:p.bishop 0=some c:=hj
    have h1:p.bishop 1=some b:=hi
    simp [Zh,h0,h1,hc]
  · contradiction
lemma UI {n:ℕ}{p q:Position n}{i j:Fin 2}{b c:Square n}
    (h:whiteMove p q) (hij:i≠j)
    (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c):
    Qg (Zh p) (Zh q)∧Zr (Zh q):=by
  obtain ⟨e,he,hec⟩:=JJ h hi
  obtain ⟨f,hf,hfc⟩:=JJ h hj
  have hE:squareColor q.blackKing=squareColor e:=by
    rw [h.2.1]
    exact hB.trans hec
  have hF:squareColor q.blackKing≠squareColor f:=by
    rw [h.2.1,← hfc]
    exact hC
  rw [ZR hij hi hj hB hC,ZR hij he hf hE hF]
  exact PA h hij hi hj he hf hB hC
def Qx (s:Zc) (dx dy:ℤ):Prop:=
  let u:=dx+dy
  let v:=dx-dy
  let (a,b):=if u%2=0 then (s.a,s.v) else (s.b,s.w)
  (a=u∧b=v)∨(a≠u∧b≠v)∨
    ((-4 < s.k∧s.k < 4)∧(-4 < s.h∧s.h < 4)∧
      ((a=u∧s.k+s.h=u∧(s.k-s.h-b)*(s.k-s.h-v) < 0)∨
       (b=v∧s.k-s.h=v∧(s.k+s.h-a)*(s.k+s.h-u) < 0)))
lemma Vn {n:ℕ}{p:Position n}{b c d:Square n}{dx dy:ℤ}
    (hx:Zb p.blackKing d=dx) (hy:Za p.blackKing d=dy)
    (h:Qx (ZC p.blackKing p.whiteKing b c) dx dy):
    if (dx+dy)%2=0 then
      QA 6 p.blackKing b d∨Jx 6 p.blackKing p.whiteKing b d
    else QA 5 p.blackKing c d∨Jx 5 p.blackKing p.whiteKing c d:=by
  have hu:Zd p.blackKing d=dx+dy:=by rw [ZV,hx,hy]
  have hv:Zf p.blackKing d=dx-dy:=by rw [Qa,hx,hy]
  unfold Qx at h
  by_cases hEven:(dx+dy)%2=0
  · rw [if_pos hEven]
    simpa only [ZC,if_pos hEven,QA,Jx,hu,hv] using h
  · rw [if_neg hEven]
    simpa only [ZC,if_neg hEven,QA,Jx,hu,hv] using h
def KA (G:Zc→ℤ) (s:Zc) (dx dy:ℤ):Prop:=
  (dx,dy)∈ZY∧0≤ s.x+dx∧
    1 < max |s.k-dx| |s.h-dy|∧Qx s dx dy∧
    ∀ t r,Zr t→Zr r→Qb s t dx dy→Qg t r→
      100*dy-49+G r≤G s
def RN {n:ℕ} (G:Zc→ℤ) (p q:Position n):Prop:=
  blackMove p q∧
    ((∀ k,¬ matesWithin k q)∨
      (q.bishop=p.bishop∧∀ r,whiteMove q r→
        100*Za p.blackKing q.blackKing-49+G (Zh r)≤G (Zh p)))
lemma PC {n:ℕ}{p q:Position n}{b c:Square n}
    {i j:Fin 2}{G:Zc→ℤ}{dx dy:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hMove:blackMove p q) (hKeep:q.bishop=p.bishop)
    (hx:Zb p.blackKing q.blackKing=dx) (hy:Za p.blackKing q.blackKing=dy)
    (hCert:KA G (Zh p) dx dy):
    ∀ r,whiteMove q r→
      100*Za p.blackKing q.blackKing-49+G (Zh r)≤G (Zh p):=by
  intro r hr
  have hOld:=ZR hij hi hj hB hC
  have hq₀:=(congrFun hKeep i).trans hi
  have hq₁:=(congrFun hKeep j).trans hj
  have hProj:=RM (b:=b) (c:=c) (k:=p.whiteKing)
    hB hC hMove.2.2.1
  have hRebase:Qb (Zh p) (Zh q) dx dy:=by
    rw [hOld]
    rw [hx,hy] at hProj
    by_cases he:Zd p.blackKing q.blackKing%2=0
    · have hc:=Vi he
      rw [ZR hij hq₀ hq₁ (hc.symm.trans hB) (fun e=>hC (hc.trans e)),
          hMove.2.1]
      simpa only [if_pos he] using hProj
    · have hc:=Vj he
      rw [ZR hij.symm hq₁ hq₀ (QX hc hC) (fun e=>hc (hB.trans e.symm)),
          hMove.2.1]
      simpa only [if_neg he] using hProj
  have hOrder:
      (squareColor q.blackKing=squareColor b∧squareColor q.blackKing≠squareColor c)∨
      (squareColor q.blackKing=squareColor c∧squareColor q.blackKing≠squareColor b):=by
    by_cases h:squareColor q.blackKing=squareColor b
    · exact Or.inl ⟨h,fun e=>hC (hB.trans (h.symm.trans e))⟩
    · exact Or.inr ⟨(QX (fun e=>hC (hB.trans e)) (fun e=>h e.symm)).symm,h⟩
  have hValidQ:Zr (Zh q):=by
    rcases hOrder with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rw [ZR hij hq₀ hq₁ h0 h1]
      exact JM hMove.1 hq₀ hq₁
    · rw [ZR hij.symm hq₁ hq₀ h0 h1]
      exact JM hMove.1 hq₁ hq₀
  have hEdit:Qg (Zh q) (Zh r)∧Zr (Zh r):=by
    rcases hOrder with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact UI hr hij hq₀ hq₁ h0 h1
    · exact UI hr hij.symm hq₁ hq₀ h0 h1
  rw [hy]
  exact hCert.2.2.2.2 _ _ hValidQ hEdit.2 hRebase hEdit.1
lemma PD {n:ℕ}{p:Position n}{b c:Square n}
    {i j:Fin 2}{G:Zc→ℤ}{dx dy:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hLeg:p.legal) (hOther:QY p.blackKing)
    (hCert:KA G (Zh p) dx dy):
    ∃ q,RN G p q:=by
  have hOld:=ZR hij hi hj hB hC
  have hKeepCert:=hCert
  obtain ⟨hDelta,hDepth,hClear,hRay,hRates⟩:=hCert
  rw [hOld] at hDepth hClear hRay
  obtain ⟨q,hMove,hx,hy,hOutcome⟩:=Vl hDelta hLeg hOther hDepth
    hij hi hj hB hC hClear (fun _ hx hy=>Vn hx hy hRay)
  refine ⟨q,hMove,?_⟩
  rcases hOutcome with ⟨k,hk⟩ | hKeep
  · exact Or.inl (fun _=>Ju hMove hk)
  · exact Or.inr ⟨hKeep,PC hij hi hj hB hC hMove hKeep hx hy hKeepCert⟩
lemma PE {n:ℕ}{a b d:Square n} (h:Zd a b=Zd a d):
    distance b.1 d.1=distance b.2 d.2:=by
  unfold Zd at h
  unfold distance
  simp only [Nat.max_def,Nat.min_def]
  split_ifs <;> omega
lemma PF {n:ℕ}{a b d:Square n} (h:Zf a b=Zf a d):
    distance b.1 d.1=distance b.2 d.2:=by
  unfold Zf at h
  unfold distance
  simp only [Nat.max_def,Nat.min_def]
  split_ifs <;> omega
lemma PG {n:ℕ}{a b d:Square n} (h:Zd a b=Zd a d):
    squareColor b=squareColor d:=by
  unfold Zd at h
  unfold squareColor
  omega
lemma PH {n:ℕ}{a b d:Square n} (h:Zf a b=Zf a d):
    squareColor b=squareColor d:=by
  unfold Zf at h
  unfold squareColor
  omega
lemma PI {n:ℕ}{a b t d:Square n}
    (h:Zd a b=Zd a d) (hx:between b.1 t.1 d.1)
    (hy:between b.2 t.2 d.2) (hD:distance b.1 t.1=distance b.2 t.2):
    Zd a t=Zd a d∧ZF (Zf a b) (Zf a t) (Zf a d):=by
  unfold Zd Zf ZF
  unfold Zd at h
  unfold between at hx hy
  unfold distance at hD
  simp only [Nat.max_def,Nat.min_def] at hx hy hD
  split_ifs at hx hy hD <;> omega
lemma PJ {n:ℕ}{a b t d:Square n}
    (h:Zf a b=Zf a d) (hx:between b.1 t.1 d.1)
    (hy:between b.2 t.2 d.2) (hD:distance b.1 t.1=distance b.2 t.2):
    Zf a t=Zf a d∧ZF (Zd a b) (Zd a t) (Zd a d):=by
  unfold Zd Zf ZF
  unfold Zf at h
  unfold between at hx hy
  unfold distance at hD
  simp only [Nat.max_def,Nat.min_def] at hx hy hD
  split_ifs at hx hy hD <;> omega
lemma KB {n:ℕ}{p:Position n}{b d c:Square n}{i j:Fin 2}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hCr:squareColor b≠squareColor c) (hBD:b≠d)
    (hRay:Zd p.blackKing b=Zd p.blackKing d)
    (hK:¬ (Zd p.blackKing p.whiteKing=Zd p.blackKing d∧
      ZF (Zf p.blackKing b) (Zf p.blackKing p.whiteKing) (Zf p.blackKing d))):
    (landed p d).blackInCheck:=by
  refine ⟨i,b,RH hi hBD,hBD,PE hRay,?_⟩
  intro t hx hy hDist hOcc
  have hI:=PI hRay hx hy hDist
  rcases hOcc with hWK | ⟨j',hJ⟩
  · subst t
    exact hK hI
  · have hOld:=(JH hJ).1
    by_cases he:j' = i
    · subst j'
      have hT:t=b:=Option.some.inj (hOld.symm.trans hi)
      subst t
      unfold ZF at hI
      omega
    · have he' : j' = j:=by omega
      subst j'
      have hT:t=c:=Option.some.inj (hOld.symm.trans hj)
      subst t
      exact hCr (PG (hRay.trans hI.1.symm))
lemma KC {n:ℕ}{p:Position n}{b d c:Square n}{i j:Fin 2}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hCr:squareColor b≠squareColor c) (hBD:b≠d)
    (hRay:Zf p.blackKing b=Zf p.blackKing d)
    (hK:¬ (Zf p.blackKing p.whiteKing=Zf p.blackKing d∧
      ZF (Zd p.blackKing b) (Zd p.blackKing p.whiteKing) (Zd p.blackKing d))):
    (landed p d).blackInCheck:=by
  refine ⟨i,b,RH hi hBD,hBD,PF hRay,?_⟩
  intro t hx hy hDist hOcc
  have hI:=PJ hRay hx hy hDist
  rcases hOcc with hWK | ⟨j',hJ⟩
  · subst t
    exact hK hI
  · have hOld:=(JH hJ).1
    by_cases he:j' = i
    · subst j'
      have hT:t=b:=Option.some.inj (hOld.symm.trans hi)
      subst t
      unfold ZF at hI
      omega
    · have he' : j' = j:=by omega
      subst j'
      have hT:t=c:=Option.some.inj (hOld.symm.trans hj)
      subst t
      exact hCr (PH (hRay.trans hI.1.symm))
def Jy (r z:ℤ):ℤ:=
  if z=r then 100 else if z = -r then -100 else z
lemma PK {r x t:ℤ}
    (hLo: -100 < t) (hr:0 < r) (hT₂:t≤r):
    x < t→Jy r (Ze r x) < t:=by
  unfold Jy
  by_cases hLeft:x≤-r
  · rw [QJ hr.le hLeft,if_neg (by omega: -r≠r),if_pos rfl]
    omega
  · by_cases hRight:r≤x
    · rw [QK hr.le hRight,if_pos rfl]
      omega
    · rw [Qe (by omega: -r≤x) (by omega:x≤r),
          if_neg (by omega:x≠r),if_neg (by omega:x≠-r)]
      exact id
lemma PL {r x t:ℤ} (hHi:t < 100) (hr:0 < r) (hT: -r≤t):
    t < x→t < Jy r (Ze r x):=by
  unfold Jy
  by_cases hRight:r≤x
  · rw [QK hr.le hRight,if_pos rfl]
    omega
  · by_cases hLeft:x≤-r
    · rw [QJ hr.le hLeft,if_neg (by omega: -r≠r),if_pos rfl]
      omega
    · rw [Qe (by omega: -r≤x) (by omega:x≤r),
          if_neg (by omega:x≠r),if_neg (by omega:x≠-r)]
      exact id
lemma KD {r x k d:ℤ}
    (hr:0 < r) (hk₀: -100 < k) (hk₁:k < 100) (hd₀: -r≤d) (hd₁:d≤r)
    (h:ZF x k d):ZF (Jy r (Ze r x)) k d:=by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨PK hk₀ hr (by omega) h₁,h₂⟩
  · exact Or.inr ⟨h₁,PL hk₁ hr (by omega) h₂⟩
lemma KE {l m r:ℤ} (h:ZF l m r):
    (m-l)*(m-r) < 0:=by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact mul_neg_of_pos_of_neg (by omega) (by omega)
  · exact mul_neg_of_neg_of_pos (by omega) (by omega)
def JQ {n:ℕ} (r:ℤ) (a k b d:Square n):Prop:=
  let kx:=Ze 4 (Zb a k)
  let ky:=Ze 4 (Za a k)
  let bu:=Ze r (Zd a b)
  let bv:=Ze r (Zf a b)
  let du:=Zd a d
  let dv:=Zf a d
  (bu=du∧¬ (kx+ky=du∧(kx-ky-Jy r bv)*(kx-ky-dv) < 0))∨
    (bv=dv∧¬ (kx-ky=dv∧(kx+ky-Jy r bu)*(kx+ky-du) < 0))
lemma KF {n:ℕ}{p:Position n}{b c d:Square n}{i j:Fin 2}
    {r:ℤ} (hr:3≤r)
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hOpp:squareColor b≠squareColor c)
    (hStep:kingStep p.blackKing d)
    (hExactX:|Ze 4 (Zb p.blackKing p.whiteKing)| < 4)
    (hExactY:|Ze 4 (Za p.blackKing p.whiteKing)| < 4)
    (hCapture:¬QA r p.blackKing b d)
    (hAttack:JQ r p.blackKing p.whiteKing b d):
    (landed p d).blackInCheck:=by
  have hx:=Zv.mp hStep.2.1
  have hy:=Zv.mp hStep.2.2
  change -1≤Zb p.blackKing d∧Zb p.blackKing d≤1 at hx
  change -1≤Za p.blackKing d∧Za p.blackKing d≤1 at hy
  have hU: -r < Zd p.blackKing d∧Zd p.blackKing d < r:=by rw [ZV];omega
  have hV: -r < Zf p.blackKing d∧Zf p.blackKing d < r:=by rw [Qa];omega
  have hKx:=abs_lt.mp hExactX
  have hKy:=abs_lt.mp hExactY
  have hRawX:=QB hExactX
  have hRawY:=QB hExactY
  rw [← hRawX] at hKx
  rw [← hRawY] at hKy
  have hNot:b≠d:=by
    intro he
    subst b
    exact hCapture ⟨Qe hU.1.le hU.2.le,Qe hV.1.le hV.2.le⟩
  dsimp only [JQ] at hAttack
  rw [← hRawX,← hRawY,← ZV,← Qa] at hAttack
  rcases hAttack with ⟨hRay,hNo⟩ | ⟨hRay,hNo⟩
  · apply KB hij hi hj hOpp hNot (ZN hU.1 hU.2 hRay)
    rintro ⟨hKu,hBetween⟩
    apply hNo
    refine ⟨hKu,KE (KD (by omega:0 < r) ?_ ?_ hV.1.le hV.2.le hBetween)⟩
    · rw [Qa];omega
    · rw [Qa];omega
  · apply KC hij hi hj hOpp hNot (ZN hV.1 hV.2 hRay)
    rintro ⟨hKv,hBetween⟩
    apply hNo
    refine ⟨hKv,KE (KD (by omega:0 < r) ?_ ?_ hU.1.le hU.2.le hBetween)⟩
    · rw [ZV];omega
    · rw [ZV];omega
lemma RO {n:ℕ}{p q:Position n} (h:blackMove p q):
    q=landed p q.blackKing:=by
  have hk:=h.2.1
  have hb:=funext h.2.2.2.1
  cases q with
  | mk k d b=>
    change k=p.whiteKing at hk
    change b=(landed p d).bishop at hb
    cases hk
    cases hb
    rfl
def KG {n:ℕ} (p:Position n) (b c:Square n):Prop:=
  ∀ d,kingStep p.blackKing d→d≠p.whiteKing→¬kingStep p.whiteKing d→
    if Zd p.blackKing d % 2=0 then
      ¬QA 6 p.blackKing b d∧JQ 6 p.blackKing p.whiteKing b d
    else
      ¬QA 5 p.blackKing c d∧JQ 5 p.blackKing p.whiteKing c d
lemma PM {n:ℕ}{p:Position n}{b c:Square n}{i j:Fin 2}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b) (hC:squareColor p.blackKing≠squareColor c)
    (hExactX:|Ze 4 (Zb p.blackKing p.whiteKing)| < 4)
    (hExactY:|Ze 4 (Za p.blackKing p.whiteKing)| < 4)
    (hNoU:Ze 6 (Zd p.blackKing b)≠0)
    (hNoV:Ze 6 (Zf p.blackKing b)≠0)
    (hAll:KG p b c):
    ¬ p.blackInCheck∧¬ (∃ q,blackMove p q):=by
  have hOpp:squareColor b≠squareColor c:=fun e=>hC (hB.trans e)
  constructor
  · rintro ⟨k,z,hz,hRay⟩
    by_cases hk:k=i
    · subst k
      have he:z=b:=Option.some.inj (hz.symm.trans hi)
      subst z
      have hu:Zd p.blackKing p.blackKing=0:=by unfold Zd;ring
      have hv:Zf p.blackKing p.blackKing=0:=by unfold Zf;ring
      apply (RF (r:=6) (a:=p.blackKing) (b:=b)
        (target:=p.blackKing) (by rwa [hu]) (by rwa [hv])
        (by simp [hu]) (by simp [hu]) (by simp [hv]) (by simp [hv]))
      exact hRay
    · have hk' : k=j:=by omega
      subst k
      have he:z=c:=Option.some.inj (hz.symm.trans hj)
      subst z
      exact hC (Jl hRay).symm
  · rintro ⟨q,hq⟩
    have hLeg':=hq.1
    have hK:=hq.2.1
    have hKn:q.blackKing≠p.whiteKing:=by rw [← hK];exact hLeg'.1.symm
    have hKno:¬kingStep p.whiteKing q.blackKing:=by rw [← hK];exact hLeg'.2.1
    have hs:=hAll q.blackKing hq.2.2.1 hKn hKno
    apply hq.2.2.2.2
    rw [RO hq]
    by_cases hParity:Zd p.blackKing q.blackKing % 2=0
    · rw [if_pos hParity] at hs
      exact KF (by decide:3≤(6:ℤ)) hij hi hj hOpp hq.2.2.1 hExactX hExactY hs.1 hs.2
    · rw [if_neg hParity] at hs
      exact KF (by decide:3≤(5:ℤ)) hij.symm hj hi hOpp.symm hq.2.2.1 hExactX hExactY hs.1 hs.2
def UJ (s:Zc) (dx dy:ℤ):Prop:=
  let u:=dx+dy
  let v:=dx-dy
  let even:=u%2=0
  let (a,b):=if even then (s.a,s.v) else (s.b,s.w)
  let r:ℤ:=if even then 6 else 5
  ¬ (a=u∧b=v)∧
    ((a=u∧¬ (s.k+s.h=u∧(s.k-s.h-Jy r b)*(s.k-s.h-v) < 0))∨
     (b=v∧¬ (s.k-s.h=v∧(s.k+s.h-Jy r a)*(s.k+s.h-u) < 0)))
def KH (s:Zc):Prop:=
  s.a≠0∧s.v≠0∧|s.k| < 4∧|s.h| < 4∧
    ∀ (dx dy:ℤ),(dx,dy)∈ZY→
      s.x+dx < 0∨max |s.k-dx| |s.h-dy|≤1∨UJ s dx dy
lemma PN {n:ℕ}{p:Position n}{b c d:Square n}{dx dy:ℤ}
    (hx:Zb p.blackKing d=dx) (hy:Za p.blackKing d=dy)
    (h:UJ (ZC p.blackKing p.whiteKing b c) dx dy):
    if (dx+dy)%2=0 then
      ¬ QA 6 p.blackKing b d∧JQ 6 p.blackKing p.whiteKing b d
    else ¬ QA 5 p.blackKing c d∧JQ 5 p.blackKing p.whiteKing c d:=by
  have hu:Zd p.blackKing d=dx+dy:=by rw [ZV,hx,hy]
  have hv:Zf p.blackKing d=dx-dy:=by rw [Qa,hx,hy]
  unfold UJ at h
  by_cases hEven:(dx+dy)%2=0
  · rw [if_pos hEven]
    simpa only [ZC,if_pos hEven,QA,JQ,hu,hv] using h
  · rw [if_neg hEven]
    simpa only [ZC,if_neg hEven,QA,JQ,hu,hv] using h
lemma KI {n:ℕ}{a d:Square n} (hs:kingStep a d):
    (Zb a d,Za a d)∈ZY:=by
  have hx: -1≤Zb a d∧Zb a d≤1:=Zv.mp hs.2.1
  have hy: -1≤Za a d∧Za a d≤1:=Zv.mp hs.2.2
  have hNe:¬ (Zb a d=0∧Za a d=0):=by
    rintro ⟨hx₀,hy₀⟩
    apply hs.1
    unfold Zb at hx₀
    unfold Za at hy₀
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hCasesX:Zb a d = -1∨Zb a d=0∨Zb a d=1:=by omega
  have hCasesY:Za a d = -1∨Za a d=0∨Za a d=1:=by omega
  rcases hCasesX with hx' | hx' | hx' <;>
    rcases hCasesY with hy' | hy' | hy' <;> simp_all [ZY]
lemma PO {n:ℕ}{p:Position n}{b c:Square n}{i j:Fin 2}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (h:KH (Zh p)):¬ checkmate p∧¬(∃ q,blackMove p q):=by
  have hOld:=ZR hij hi hj hB hC
  rw [hOld] at h
  obtain ⟨ha,hv,hk,hh,hCover⟩:=h
  have hRawX:Zb p.blackKing p.whiteKing =
      Ze 4 (Zb p.blackKing p.whiteKing):=QB hk
  have hRawY:Za p.blackKing p.whiteKing =
      Ze 4 (Za p.blackKing p.whiteKing):=QB hh
  have hNeighbors:KG p b c:=by
    intro d hd hdWK hdStep
    let dx:=Zb p.blackKing d
    let dy:=Za p.blackKing d
    have hD:(dx,dy)∈ZY:=KI hd
    have hx: -1≤dx∧dx≤1:=Zv.mp hd.2.1
    have hy: -1≤dy∧dy≤1:=Zv.mp hd.2.2
    have hCover':=hCover dx dy hD
    rcases hCover' with hOff | hClose | hAttack
    · change min 6 (p.blackKing.1.val:ℤ)+dx < 0 at hOff
      dsimp [dx,Zb] at hOff hx
      rw [min_def] at hOff
      split_ifs at hOff <;> omega
    · change max |Ze 4 (Zb p.blackKing p.whiteKing)-dx|
        |Ze 4 (Za p.blackKing p.whiteKing)-dy|≤1 at hClose
      rw [← hRawX,← hRawY] at hClose
      obtain ⟨hCloseX,hCloseY⟩:=max_le_iff.mp hClose
      have hCX:=abs_le.mp hCloseX
      have hCY:=abs_le.mp hCloseY
      dsimp [dx,dy,Zb,Za] at hCX hCY
      exact (hdStep ⟨hdWK.symm,Zv.mpr (by omega),Zv.mpr (by omega)⟩).elim
    · have he:=PN rfl rfl hAttack
      have hu:Zd p.blackKing d=dx+dy:=ZV _ _
      simpa only [hu] using he
  obtain ⟨hnc,hNo⟩:=PM hij hi hj hB hC hk hh ha hv hNeighbors
  exact ⟨fun hm=>hnc hm.1,hNo⟩
instance Gr (s:Zc):Decidable (Zr s):=by
  unfold Zr Vm
  infer_instance
instance Gs (s:Zc) (f l r:ℤ) (u:Bool):
    Decidable (Qo s f l r u):=by
  unfold Qo
  infer_instance
lemma QL {r z:ℤ} (h:Zp r z):
    z∈Zw (-r) r 2:=by
  obtain ⟨h₁,h₂,h₃⟩:=h
  exact RG h₁ h₂ (by omega)
def Jo (s:Zc):List Zc:=
  ((((([-1,0,1]:List ℤ).flatMap fun dx=>
       ([-1,0,1]:List ℤ).map fun dy=>
        {s with k:=Ze 4 (s.k+dx),h:=Ze 4 (s.h+dy)}) ++
     ((Zw (-6) 6 2).filterMap fun a=>
      if |s.v| = 6∨¬ Qo s s.v s.a a false then some {s with a:=a} else none)) ++
    ((Zw (-6) 6 2).filterMap fun v=>
      if |s.a| = 6∨¬ Qo s s.a s.v v true then some {s with v:=v} else none)) ++
   ((Zw (-5) 5 2).filterMap fun b=>
      if |s.w| = 5∨¬ Qo s s.w s.b b false then some {s with b:=b} else none)) ++
  ((Zw (-5) 5 2).filterMap fun w=>
      if |s.b| = 5∨¬ Qo s s.b s.w w true then some {s with w:=w} else none)
lemma RP {s t:Zc} (h:Qg s t):
    t∈Jo s:=by
  unfold Jo
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filterMap]
  rcases h with ⟨dx,hdx,dy,hdy,he⟩ | ⟨a,ha,he,hk⟩ | ⟨v,hv,he,hk⟩ |
      ⟨b,hb,he,hk⟩ | ⟨w,hw,he,hk⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨dx,hdx,dy,hdy,he.symm⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a,QL ha,by rw [if_pos hk,he]⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨v,QL hv,by rw [if_pos hk,he]⟩))
  · exact Or.inl (Or.inr ⟨b,QL hb,by rw [if_pos hk,he]⟩)
  · exact Or.inr ⟨w,QL hw,by rw [if_pos hk,he]⟩
def QZ (s:Zc) (dx dy:ℤ):List Zc:=
  let u:=dx+dy
  let v:=dx-dy
  let swap:=u%2
  (Jn s.x dx).flatMap fun x=>
    (ZA s.k 4 dx 4 1).flatMap fun k=>
    (ZA s.h 4 dy 4 1).flatMap fun h=>
    (ZA s.a 6 u (6-swap) 2).flatMap fun a=>
    (ZA s.v 6 v (6-swap) 2).flatMap fun vv=>
    (ZA s.b 5 u (5+swap) 2).flatMap fun b=>
    (ZA s.w 5 v (5+swap) 2).map fun w=>
      if swap=0 then ⟨x,k,h,a,vv,b,w⟩ else ⟨x,k,h,b,w,a,vv⟩
lemma RQ {s t:Zc}{dx dy:ℤ} (h:Qb s t dx dy):
    t∈QZ s dx dy:=by
  obtain ⟨hx,hk,hh,hRest⟩:=h
  unfold QZ
  dsimp only
  refine List.mem_flatMap.mpr ⟨t.x,hx,?_⟩
  refine List.mem_flatMap.mpr ⟨t.k,hk,?_⟩
  refine List.mem_flatMap.mpr ⟨t.h,hh,?_⟩
  by_cases he:(dx+dy)%2=0
  · simp only [he,if_true] at hRest ⊢
    obtain ⟨ha,hv,hb,hw⟩:=hRest
    refine List.mem_flatMap.mpr ⟨t.a,by simpa using ha,?_⟩
    refine List.mem_flatMap.mpr ⟨t.v,by simpa using hv,?_⟩
    refine List.mem_flatMap.mpr ⟨t.b,by simpa using hb,?_⟩
    exact List.mem_map.mpr ⟨t.w,by simpa using hw,by cases t;rfl⟩
  · have he' : (dx+dy)%2=1:=by omega
    simp only [he,if_false] at hRest ⊢
    obtain ⟨hb,hw,ha,hv⟩:=hRest
    refine List.mem_flatMap.mpr ⟨t.b,by simpa [he'] using hb,?_⟩
    refine List.mem_flatMap.mpr ⟨t.w,by simpa [he'] using hw,?_⟩
    refine List.mem_flatMap.mpr ⟨t.a,by simpa [he'] using ha,?_⟩
    exact List.mem_map.mpr ⟨t.v,by simpa [he'] using hv,by cases t;rfl⟩
def RR (G:Zc→ℤ) (s:Zc) (dx dy:ℤ):Bool:=
  (QZ s dx dy).all fun t=>
    if Zr t then (Jo t).all fun r=>
      if Zr r then decide (100*dy-49+G r≤G s) else true
    else true
lemma PP {G:Zc→ℤ}{s t r:Zc}{dx dy:ℤ}
    (h:RR G s dx dy=true)
    (ht:Zr t) (hr:Zr r)
    (hR:Qb s t dx dy) (hW:Qg t r):
    100*dy-49+G r≤G s:=by
  have hb:(if Zr t then (Jo t).all (fun r'=>
      if Zr r' then decide (100*dy-49+G r'≤G s) else true) else true)=true:=
    List.all_eq_true.mp h t (RQ hR)
  rw [if_pos ht] at hb
  have hbr:(if Zr r then decide (100*dy-49+G r≤G s) else true)=true:=
    List.all_eq_true.mp hb r (RP hW)
  simpa [hr] using hbr
lemma PQ {n:ℕ}{p:Position n}{b c:Square n}{i j:Fin 2}
    {G:Zc→ℤ}{dx dy:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b) (hC:squareColor p.blackKing≠squareColor c)
    (hLeg:p.legal) (hOther:QY p.blackKing)
    (hDelta:(dx,dy)∈ZY)
    (hX:0≤(Zh p).x+dx)
    (hKing:1 < max |(Zh p).k-dx| |(Zh p).h-dy|)
    (hRay:Qx (Zh p) dx dy)
    (hCheck:RR G (Zh p) dx dy=true):
    ∃ q,RN G p q:=
  PD hij hi hj hB hC hLeg hOther
    ⟨hDelta,hX,hKing,hRay,fun _ _ ht hr hR hW=>PP hCheck ht hr hR hW⟩
instance Gt (s:Zc) (x y:ℤ):Decidable (UJ s x y):=by
  unfold UJ
  infer_instance
instance Gu (s:Zc) (x y:ℤ):Decidable (Qx s x y):=by
  unfold Qx
  infer_instance
def QE (s:Zc) (dx dy:ℤ):Prop:=
  let u:=dx+dy
  let v:=dx-dy
  let (p,q):=if u%2=0 then (s.a,s.v) else (s.b,s.w)
  p=u∧q=v
instance Gv (s:Zc) (x y:ℤ):Decidable (QE s x y):=by
  unfold QE
  infer_instance
def Vo (s:Zc):Bool:=
  decide (s.a≠0∧s.v≠0∧|s.k| < 4∧|s.h| < 4) &&
    ZY.all (fun (dx,dy)=>
      decide (s.x+dx < 0∨max |s.k-dx| |s.h-dy|≤1∨UJ s dx dy))
lemma PR {s:Zc} (h:Vo s=true):KH s:=by
  unfold Vo at h
  obtain ⟨hBounds,hAll⟩:=(Bool.and_eq_true _ _).mp h
  have hB:s.a≠0∧s.v≠0∧|s.k| < 4∧|s.h| < 4:=of_decide_eq_true hBounds
  refine ⟨hB.1,hB.2.1,hB.2.2.1,hB.2.2.2,?_⟩
  intro dx dy hDelta
  have hn:=List.all_eq_true.mp hAll (dx,dy) hDelta
  exact of_decide_eq_true hn
def PS (G:Zc→ℤ) (s:Zc) (dx dy:ℤ):Bool:=
  decide (0≤ s.x+dx∧1 < max |s.k-dx| |s.h-dy|∧Qx s dx dy) &&
    (decide (QE s dx dy) || RR G s dx dy)
def UK (G:Zc→ℤ) (s:Zc):Bool:=
  Vo s || ZY.any (fun (dx,dy)=>PS G s dx dy)
lemma RS {n:ℕ}{p:Position n}{b c d:Square n}{dx dy:ℤ}
    (hx:Zb p.blackKing d=dx) (hy:Za p.blackKing d=dy)
    (hStep:kingStep p.blackKing d)
    (h:QE (ZC p.blackKing p.whiteKing b c) dx dy):
    b=d∨c=d:=by
  have h₁:=Zv.mp hStep.2.1
  have h₂:=Zv.mp hStep.2.2
  change -1≤Zb p.blackKing d∧Zb p.blackKing d≤1 at h₁
  change -1≤Za p.blackKing d∧Za p.blackKing d≤1 at h₂
  have hu:Zd p.blackKing d=dx+dy:=by rw [ZV,hx,hy]
  have hv:Zf p.blackKing d=dx-dy:=by rw [Qa,hx,hy]
  have hU: -2≤Zd p.blackKing d∧Zd p.blackKing d≤2:=by rw [ZV];omega
  have hV: -2≤Zf p.blackKing d∧Zf p.blackKing d≤2:=by rw [Qa];omega
  unfold QE at h
  simp only [ZC,← hu,← hv] at h
  by_cases he:Zd p.blackKing d % 2=0
  · simp only [he,if_true] at h
    exact Or.inl (JG
      (ZN (by omega: -(6:ℤ) < Zd p.blackKing d) (by omega) h.1)
      (ZN (by omega: -(6:ℤ) < Zf p.blackKing d) (by omega) h.2))
  · simp only [he,if_false] at h
    exact Or.inr (JG
      (ZN (by omega: -(5:ℤ) < Zd p.blackKing d) (by omega) h.1)
      (ZN (by omega: -(5:ℤ) < Zf p.blackKing d) (by omega) h.2))
lemma PT {n:ℕ}{p:Position n}{b c:Square n}
    {i j:Fin 2}{G:Zc→ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b) (hC:squareColor p.blackKing≠squareColor c)
    (hLeg:p.legal) (hOther:QY p.blackKing)
    (h:UK G (Zh p)=true):
    ¬checkmate p∧((¬ ∃ q,blackMove p q)∨∃ q,RN G p q):=by
  unfold UK at h
  rcases (Bool.or_eq_true _ _).mp h with hStale | hAny
  · obtain ⟨hNoMate,hNoMove⟩:=PO hij hi hj hB hC (PR hStale)
    exact ⟨hNoMate,Or.inl hNoMove⟩
  · obtain ⟨⟨dx,dy⟩,hDelta,hCandidate⟩:=List.any_eq_true.mp hAny
    obtain ⟨hPre,hBoth⟩:=(Bool.and_eq_true _ _).mp hCandidate
    have hPre' : 0≤(Zh p).x+dx∧
        1 < max |(Zh p).k-dx| |(Zh p).h-dy|∧
        Qx (Zh p) dx dy:=of_decide_eq_true hPre
    obtain ⟨hX,hK,hRay⟩:=hPre'
    rcases (Bool.or_eq_true _ _).mp hBoth with hCap | hRank
    · have hCap' : QE (Zh p) dx dy:=of_decide_eq_true hCap
      have hP:=ZR hij hi hj hB hC
      rw [hP] at hX hK hRay hCap'
      obtain ⟨q,hq,hx,hy,_⟩:=Vl hDelta hLeg hOther hX hij hi hj hB hC hK
        (fun _ hx' hy'=>Vn hx' hy' hRay)
      have hCaptured:∃ k,p.bishop k=some q.blackKing:=by
        rcases RS hx hy hq.2.2.1 hCap' with hb | hc
        · exact ⟨i,hb ▸ hi⟩
        · exact ⟨j,hc ▸ hj⟩
      obtain ⟨k,hk⟩:=hCaptured
      exact ⟨fun hm=>hm.2 ⟨q,hq⟩,Or.inr ⟨q,hq,Or.inl (fun _=>Ju hq hk)⟩⟩
    · obtain ⟨q,hq⟩:=PQ hij hi hj hB hC hLeg hOther hDelta hX hK hRay hRank
      exact ⟨fun hm=>hm.2 ⟨q,hq.1⟩,Or.inr ⟨q,hq⟩⟩
def QF:List Zc:=
  (Zw 0 6 1).flatMap fun x=>
  (Zw (-4) 4 1).flatMap fun k=>
  (Zw (-4) 4 1).flatMap fun h=>
  (Zw (-6) 6 2).flatMap fun a=>
  (Zw (-6) 6 2).flatMap fun v=>
  (Zw (-5) 5 2).flatMap fun b=>
  (Zw (-5) 5 2).filterMap fun w=>
    let s:Zc:=⟨x,k,h,a,v,b,w⟩
    if Zr s then some s else none
lemma PU {n:ℕ}{p:Position n}{b c:Square n}{i j:Fin 2}
    (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hLeg:p.legal) (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c):
    ZC p.blackKing p.whiteKing b c∈QF:=by
  let s:=ZC p.blackKing p.whiteKing b c
  have hx:s.x∈Zw 0 6 1:=
    JO (le_min (by norm_num) (by positivity)) (min_le_left _ _)
  have hkB:=ZO (by decide:0≤(4:ℤ)) (Zb p.blackKing p.whiteKing)
  have hhB:=ZO (by decide:0≤(4:ℤ)) (Za p.blackKing p.whiteKing)
  have hU₀:=Uh hB
  have hV₀:=(QW p.blackKing b).symm.trans hU₀
  have hU₁:=Ui hC
  have hV₁:=(QW p.blackKing c).symm.trans hU₁
  have ha:=QL (JN (by decide:0≤(6:ℤ)) hU₀)
  have hv:=QL (JN (by decide:0≤(6:ℤ)) hV₀)
  have hb:=QL (JN (by decide:0≤(5:ℤ)) hU₁)
  have hw:=QL (JN (by decide:0≤(5:ℤ)) hV₁)
  have hValid:Zr s:=JM hLeg hi hj
  unfold QF
  refine List.mem_flatMap.mpr ⟨s.x,hx,?_⟩
  refine List.mem_flatMap.mpr ⟨s.k,JO hkB.1 hkB.2,?_⟩
  refine List.mem_flatMap.mpr ⟨s.h,JO hhB.1 hhB.2,?_⟩
  refine List.mem_flatMap.mpr ⟨s.a,ha,?_⟩
  refine List.mem_flatMap.mpr ⟨s.v,hv,?_⟩
  refine List.mem_flatMap.mpr ⟨s.b,hb,?_⟩
  exact List.mem_filterMap.mpr ⟨s.w,hw,by change (if Zr s then some s else none)=some s;simp [hValid]⟩
lemma UL {n:ℕ}{p:Position n}{i j:Fin 2}{b c:Square n}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hLeg:p.legal) (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c):Zh p∈QF:=by
  rw [ZR hij hi hj hB hC]
  exact PU hi hj hLeg hB hC
def Ja (G:Zc→ℤ):Bool:=
  QF.all (fun s=>
    if G s=1000000 then decide (s.x≠1)
    else decide (0≤G s∧G s≤467) && UK G s)
lemma VQ {G:Zc→ℤ}{s:Zc}
    (h:Ja G=true) (hs:s∈QF):
    (G s=1000000∧s.x≠1)∨(0≤G s∧G s≤467∧UK G s=true):=by
  have h' : (if G s=1000000 then decide (s.x≠1)
    else decide (0≤G s∧G s≤467) && UK G s)=true:=List.all_eq_true.mp h s hs
  by_cases he:G s=1000000
  · rw [if_pos he] at h'
    exact Or.inl ⟨he,of_decide_eq_true h'⟩
  · rw [if_neg he] at h'
    obtain ⟨hr,hc⟩:=(Bool.and_eq_true _ _).mp h'
    obtain ⟨hl,hh⟩:0≤G s∧G s≤467:=of_decide_eq_true hr
    exact Or.inr ⟨hl,hh,hc⟩
lemma PV {G:Zc→ℤ}{s:Zc}
    (h:Ja G=true) (hs:s∈QF) (hx:s.x=1):
    0≤G s∧G s≤467:=by
  rcases VQ h hs with ⟨_,hno⟩ | ⟨hl,hh,_⟩
  · exact False.elim (hno hx)
  · exact ⟨hl,hh⟩
lemma PW {n:ℕ}{p q r:Position n}
    {i j:Fin 2}{b c:Square n} (hij:i≠j)
    (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b) (hC:squareColor p.blackKing≠squareColor c)
    (hKeep:q.bishop=p.bishop) (hWhite:whiteMove q r):
    Zh r∈QF:=by
  have hq₀:=(congrFun hKeep i).trans hi
  have hq₁:=(congrFun hKeep j).trans hj
  obtain ⟨old,hOld,hOldC⟩:=JJ hWhite hq₀
  obtain ⟨new,hNew,hNewC⟩:=JJ hWhite hq₁
  by_cases h:squareColor r.blackKing=squareColor old
  · have h' : squareColor r.blackKing≠squareColor new:=
      fun e=>hC (hB.trans (hOldC.trans (h.symm.trans (e.trans hNewC.symm))))
    exact UL hij hOld hNew hWhite.1 h h'
  · have h' : squareColor r.blackKing≠squareColor b:=fun e=>h (e.trans hOldC)
    have hOpp:squareColor b≠squareColor c:=fun e=>hC (hB.trans e)
    have hEq:=(QX hOpp (fun e=>h' e.symm)).symm.trans hNewC
    exact UL hij.symm hNew hOld hWhite.1 hEq h
lemma PX {n:ℕ}{p:Position n}{b c:Square n}{i j:Fin 2}
    {G:Zc→ℤ} (hG:Ja G=true) (hij:i≠j)
    (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hLeg:p.legal) (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hOther:QY p.blackKing) (hLive:G (Zh p)≤467):
    ¬checkmate p∧((¬ ∃ q,blackMove p q)∨∃ q,blackMove p q∧
      ((∀ m,¬ matesWithin m q)∨(q.bishop=p.bishop∧∀ r,whiteMove q r→
        (0≤G (Zh r)∧G (Zh r)≤467)∧
          100*Za p.blackKing q.blackKing-49+G (Zh r)≤G (Zh p)))):=by
  have hDom:=UL hij hi hj hLeg hB hC
  rcases VQ hG hDom with ⟨he,_⟩ | ⟨_,_,hRow⟩
  · omega
  obtain ⟨hMate,hCase⟩:=PT hij hi hj hB hC hLeg hOther hRow
  refine ⟨hMate,?_⟩
  rcases hCase with hs | ⟨q,hMove,hDraw | ⟨hKeep,hBound⟩⟩
  · exact Or.inl hs
  · exact Or.inr ⟨q,hMove,Or.inl hDraw⟩
  · refine Or.inr ⟨q,hMove,Or.inr ⟨hKeep,?_⟩⟩
    intro r hr
    refine ⟨?_,hBound r hr⟩
    rcases VQ hG (PW hij hi hj hB hC hKeep hr) with
      ⟨he,_⟩ | ⟨hl,hh,_⟩
    · have hdy: -1≤Za p.blackKing q.blackKing:=(Zv.mp hMove.2.2.1.2.2).1
      have hb:=hBound r hr
      omega
    · exact ⟨hl,hh⟩
instance Gw {n:ℕ} (p:Position n):Decidable p.legal:=by
  unfold Position.legal kingStep distance
  infer_instance
def RT {n:ℕ} (p:Position n) (s:Square n):Prop:=
  s=p.whiteKing∨∃ j,p.bishop j=some s
def RU {n:ℕ} (p:Position n) (s:Square n):Prop:=
  s=p.whiteKing∨s=p.blackKing∨∃ j,p.bishop j=some s
instance Gx {n:ℕ} (p:Position n):DecidablePred (RT p):=by
  intro s
  unfold RT
  infer_instance
instance Gy {n:ℕ} (p:Position n):DecidablePred (RU p):=by
  intro s
  unfold RU
  infer_instance
instance Gz {n:ℕ} (p q:Square n) (o:Square n→Prop)
    [DecidablePred o]:Decidable (bishopStep p q o):=by
  unfold bishopStep distance between
  infer_instance
instance GB {n:ℕ} (p:Position n):Decidable p.blackInCheck:=by
  change Decidable (∃ i b,p.bishop i=some b∧bishopStep b p.blackKing (RT p))
  infer_instance
instance GC {n:ℕ} (p q:Position n):Decidable (blackMove p q):=by
  unfold blackMove kingStep distance
  infer_instance
instance GD {n:ℕ} (p q:Position n):Decidable (whiteMove p q):=by
  change Decidable (q.legal∧q.blackKing=p.blackKing∧
    ((kingStep p.whiteKing q.whiteKing∧q.bishop=p.bishop)∨
      (q.whiteKing=p.whiteKing∧∃ i b c,
        p.bishop i=some b∧q.bishop i=some c∧
          (∀ j,j≠i→q.bishop j=p.bishop j)∧
          bishopStep b c (RU p))))
  unfold kingStep distance
  infer_instance
def VR {n:ℕ} (a:Square n) (dx dy:ℤ):Option (Square n):=
  let x:=(a.1.val:ℤ)+dx
  let y:=(a.2.val:ℤ)+dy
  if hx:0≤x∧x < n then
    if hy:0≤y∧y < n then some (⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩) else none
  else none
lemma PY {n:ℕ}{a d:Square n}{dx dy:ℤ}
    (hx:Zb a d=dx) (hy:Za a d=dy):
    VR a dx dy=some d:=by
  have hx' : (a.1.val:ℤ)+dx=d.1.val:=by unfold Zb at hx;omega
  have hy' : (a.2.val:ℤ)+dy=d.2.val:=by unfold Za at hy;omega
  unfold VR
  dsimp only
  split_ifs
  · apply congrArg some
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  · have hLt:=d.2.isLt
    omega
  · have hLt:=d.1.isLt
    omega
def VS {n:ℕ} (p:Position n) (dx dy:ℤ):Option (Position n):=
  (VR p.blackKing dx dy).bind fun d=>
    let q:=landed p d
    if blackMove p q then some q else none
def KJ {n:ℕ} (p:Position n):List (Position n):=
  ZY.filterMap (fun (dx,dy)=>VS p dx dy)
lemma KK {n:ℕ}{p q:Position n}:q∈KJ p↔blackMove p q:=by
  constructor
  · intro h
    obtain ⟨⟨dx,dy⟩,_,he⟩:=List.mem_filterMap.mp h
    simp only [VS] at he
    cases hDest:VR p.blackKing dx dy with
    | none=>simp [hDest] at he
    | some d=>
      rw [hDest,Option.bind_some] at he
      by_cases h:blackMove p (landed p d)
      · rw [if_pos h] at he
        exact (Option.some.inj he) ▸ h
      · simp [h] at he
  · intro h
    have hδ:=KI h.2.2.1
    apply List.mem_filterMap.mpr
    refine ⟨(Zb p.blackKing q.blackKing,Za p.blackKing q.blackKing),hδ,?_⟩
    have hQ:=RO h
    change VS p (Zb p.blackKing q.blackKing) (Za p.blackKing q.blackKing)=some q
    unfold VS
    rw [PY rfl rfl,Option.bind_some]
    simp [← hQ,h]
def Wins {n:ℕ} (p:Position n):Prop:=∃ k,matesWithin k p
lemma PZ {n k:ℕ}{p:Position n}
    (h:matesWithin k p):matesWithin (k+1) p:=by
  induction k generalizing p with
  | zero=>cases h
  | succ k ih=>
    obtain ⟨q,hq,hm | ⟨hex,hall⟩⟩:=h
    · exact ⟨q,hq,Or.inl hm⟩
    · exact ⟨q,hq,Or.inr ⟨hex,fun r hr=>ih (hall r hr)⟩⟩
lemma KL {n k l:ℕ}{p:Position n}
    (h:matesWithin k p) (hle:k≤l):matesWithin l p:=by
  induction l,hle using Nat.le_induction with
  | base=>exact h
  | succ _ _ ih=>exact PZ ih
lemma Ta {n:ℕ} (l:List (Position n))
    (h:∀ p∈l,Wins p):∃ k,∀ p∈l,matesWithin k p:=by
  induction l with
  | nil=>exact ⟨0,by simp⟩
  | cons q l ih=>
    obtain ⟨a,ha⟩:=h q (List.mem_cons_self ..)
    obtain ⟨b,hb⟩:=ih (fun p hp=>h p (List.mem_cons_of_mem q hp))
    refine ⟨max a b,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with he | he
    · subst r
      exact KL ha (le_max_left _ _)
    · exact KL (hb r he) (le_max_right _ _)
lemma Tb {n:ℕ}{p q:Position n}
    (hq:whiteMove p q)
    (hAfter:checkmate q∨((∃ r,blackMove q r)∧∀ r,blackMove q r→Wins r)):
    Wins p:=by
  rcases hAfter with hm | ⟨hExists,hWin⟩
  · exact ⟨1,q,hq,Or.inl hm⟩
  · obtain ⟨k,hk⟩:=Ta (KJ q) (fun r hr=>hWin r (KK.mp hr))
    exact ⟨k+1,q,hq,Or.inr ⟨hExists,fun r hr=>hk r (KK.mpr hr)⟩⟩
def KM {n:ℕ} (p:Position n) (k:Square n):Position n:=
  ⟨k,p.blackKing,p.bishop⟩
def Qh {n:ℕ} (a:Square n):ℤ:=(a.1.val:ℤ)+a.2.val
def Qs {n:ℕ} (a:Square n):ℤ:=(a.1.val:ℤ)-a.2.val
lemma KN {n:ℕ} (b:Square n):Qh b%2=Qs b%2:=by
  unfold Qh Qs
  omega
def Jp {n:ℕ} (p:Position n) (i:Fin 2) (d:Square n):Position n:=
  ⟨p.whiteKing,p.blackKing,fun j=>if j=i then some d else p.bishop j⟩
lemma Tc {n:ℕ}{p:Position n}{i:Fin 2}{b d:Square n}
    (hLeg:p.legal) (hB:p.bishop i=some b)
    (hW:d≠p.whiteKing) (hK:d≠p.blackKing)
    (hC:∀ j,j≠i→p.bishop j≠some d)
    (hRay:bishopStep b d (fun s=>s=p.whiteKing∨s=p.blackKing∨
      ∃ j,p.bishop j=some s)):
    whiteMove p (Jp p i d):=by
  refine ⟨?_,rfl,Or.inr ⟨rfl,i,b,d,hB,?_,?_,hRay⟩⟩
  · refine ⟨hLeg.1,hLeg.2.1,?_,?_⟩
    · intro j c hj
      change (if j=i then some d else p.bishop j)=some c at hj
      by_cases h:j=i
      · have he:d=c:=by simpa [h] using hj
        rw [←he]
        exact ⟨hW,hK⟩
      · exact hLeg.2.2.1 j c (by simpa [h] using hj)
    · intro j l c hj hl
      change (if j=i then some d else p.bishop j)=some c at hj
      change (if l=i then some d else p.bishop l)=some c at hl
      by_cases hji:j=i <;> by_cases hli:l=i
      · exact hji.trans hli.symm
      · have he:d=c:=by simpa [hji] using hj
        exact False.elim (hC l hli (by simpa [hli,←he] using hl))
      · have he:d=c:=by simpa [hli] using hl
        exact False.elim (hC j hji (by simpa [hji,←he] using hj))
      · exact hLeg.2.2.2 j l c (by simpa [hji] using hj) (by simpa [hli] using hl)
  · simp [Jp]
  · intro j hj
    simp [Jp,hj]
lemma Td {n:ℕ}{a b:Square n} (h:Qh a%2=Qh b%2):
    squareColor a=squareColor b:=by
  unfold Qh at h
  unfold squareColor
  omega
def Te {n:ℕ} (p:Position n) (b c:Square n):Prop:=
  p.bishop 0=some b∧p.bishop 1=some c∧squareColor b≠squareColor c
lemma Tf (j:Fin 2) (h:j≠0):j=1:=by omega
def Qp {n:ℕ} (p:Position n) (i:Fin 2) (b c:Square n):Prop:=
  p.bishop i=some b∧(∀ j,j≠i→p.bishop j=some c)∧squareColor b≠squareColor c
lemma Tg {n:ℕ}{p:Position n}{b c:Square n}
    (h:Te p b c):Qp p 0 b c:=
  ⟨h.1,fun j hj=>Tf j hj ▸ h.2.1,h.2.2⟩
lemma Th {n:ℕ}{p:Position n}{i:Fin 2}{b c d:Square n}
    (h:Qp p i b c) (hc:squareColor d=squareColor b):
    Qp (Jp p i d) i d c:=
  ⟨by simp [Jp],fun j hj=>by simpa [Jp,hj] using h.2.1 j hj,
   hc ▸ h.2.2⟩
def ZD (x:ℤ):ℤ:=
  if x < 12 then x else 12 + x % 2
lemma KO (x:ℤ):(ZD x)%2=x%2:=by
  unfold ZD
  split_ifs <;> omega
lemma VT {x:ℤ} (h:1≤x):1≤ZD x∧ZD x≤13:=by
  unfold ZD
  split_ifs <;> omega
def Qi (a b c d:ℤ):Prop:=|a-c| + |b-d|≤2
instance (a b c d:ℤ):Decidable (Qi a b c d):=by
  unfold Qi
  infer_instance
def ZI (du dv:ℤ):Prop:=(du,dv)∈
  ([(1,1),(1,-1),(-1,1),(-1,-1),(2,0),(-2,0),(0,2),(0,-2)]:List (ℤ×ℤ))
lemma RV {du dv:ℤ} (h:ZI du dv):
    -2≤du∧du≤2∧ -2≤dv∧dv≤2:=by
  simp only [ZI,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega
lemma Ti {x y:ℤ} (h:|x|≤1∧|y|≤1) (hne:x≠0∨y≠0):
    ZI (x+y) (x-y):=by
  simp only [abs_le] at h
  simp only [ZI,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega
def Vp:List (ℤ×ℤ):=
  [(1,1),(1,-1),(-1,1),(-1,-1),(2,0),(-2,0),(0,2),(0,-2)]
def Qj (t:ℕ) (u v:ℤ):Prop:=
  (u=0∨u= -1)∧(v=0∨v= -1)∧(u-v)%2=t
instance (t:ℕ) (u v:ℤ):Decidable (Qj t u v):=by
  unfold Qj
  infer_instance
def Qq (u v:ℤ):Prop:=
  u≠0∧u≠-1∧v≠0∧v≠-1
instance (u v:ℤ):Decidable (Qq u v):=by
  unfold Qq
  infer_instance
def KP (a b:ℤ):=
  ((nat_lit 0xa850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a8500000002850a850a800000010a850a8500000008850a850a800000040a850a850000000a050a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a8500000002850a850a8000000102850a8500000000810a850a8000000008850a8500000008040a850a800000040a050a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a8500000002850a850a8000000102850a85000000008102850a8000000000810a85000000000008850a8000000008040a8500000008040a050a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a8000000502850a85000000028102850a8000000100810285000000008000810a8000000000000801000000000008040a0000000408040a050000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a8502850a800000050281028500000002810081028000000100000080000000080000000000000000080000040000000200000408000000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a8502850000000a85028102800000050281008100000002810080000000000400800000000000008400000800000005080408000000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a850a800000050a850a850000000a850a8502800000050a8502810000000a85028100800000050a8100800000000081080000000000050a00080000000000000000000000000) >>> (64*(13*(a.toNat-1)+(b.toNat-1)))) % 2^64
def Jb (_:ℕ) (a b c d:ℤ):ℕ:=
  if (KP a b).testBit ((d+2).toNat + 8*(c+2).toNat) then 1 else 0
def RW:Bool:=
  (List.range 13).all (fun i=>(List.range 13).all (fun j=>
    let a:=(i:ℤ)+1
    let b:=(j:ℤ)+1
    if a%2=b%2∧(5≤a∨5≤b) then decide (Jb 0 a b 1 1≠0) else true))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma Tj:RW=true:=by decide
lemma UM {x:ℤ} (h:1≤x∧x≤13):
    ∃ i∈List.range 13,x=(i:ℤ)+1:=by
  refine ⟨(x-1).toNat,List.mem_range.mpr (by omega),by omega⟩
lemma Tk (checked:RW=true){a b:ℤ} (ha:1≤a) (hb:1≤b)
    (hp:a%2=b%2) (hl:5≤a∨5≤b):
    Jb 0 (ZD a) (ZD b) 1 1≠0:=by
  have hp' : ZD a%2=ZD b%2:=by rw [KO,KO,hp]
  have hL:5≤ZD a∨5≤ZD b:=by
    unfold ZD
    split_ifs <;> omega
  obtain ⟨i,hi,hei⟩:=UM (VT ha)
  obtain ⟨j,hj,hej⟩:=UM (VT hb)
  have h:=checked
  unfold RW at h
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj
  rw [←hei,←hej,if_pos ⟨hp',hL⟩] at hh
  exact of_decide_eq_true hh
structure Zg where
  su:ℤ
  sv:ℤ
  u0:ℤ
  v0:ℤ
def Zg.valid (z:Zg):Prop:=
  (z.su=1∨z.su= -1)∧(z.sv=1∨z.sv= -1)
def Zg.u (z:Zg){n:ℕ} (q:Square n):ℤ:=
  z.su*(z.u0-Qh q)
def Zg.v (z:Zg){n:ℕ} (q:Square n):ℤ:=
  z.sv*(z.v0-Qs q)
lemma Vq {n:ℕ}{z:Zg}{a b:Square n}:
    z.u b-z.u a = -z.su*(Zb a b+Za a b)∧
    z.v b-z.v a = -z.sv*(Zb a b-Za a b):=by
  unfold Zg.u Zg.v Qh Qs Zb Za
  constructor <;> ring
lemma Tl {n:ℕ}{z:Zg} (hz:z.valid)
    {a b:Square n} (hu:z.u a=z.u b) (hv:z.v a=z.v b):a=b:=by
  have h:=Vq (z:=z) (a:=a) (b:=b)
  rw [hu,hv,sub_self,sub_self] at h
  obtain ⟨hu',hv'⟩:=hz
  have hxy:Zb a b=0∧Za a b=0:=by
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;>
      rw [hu',hv'] at h <;> simp only [neg_mul,one_mul,neg_neg] at h <;> omega
  obtain ⟨hx,hy⟩:=hxy
  apply Prod.ext
  · apply Fin.ext;unfold Zb at hx;omega
  · apply Fin.ext;unfold Za at hy;omega
lemma VU {n:ℕ}{z:Zg} (hz:z.valid)
    {a b:Square n}:z.u a=z.u b↔Qh a=Qh b:=by
  unfold Zg.u
  rcases hz.1 with he | he <;> rw [he] <;> omega
lemma VV {n:ℕ}{z:Zg} (hz:z.valid)
    {a b:Square n}:z.v a=z.v b↔Qs a=Qs b:=by
  unfold Zg.v
  rcases hz.2 with he | he <;> rw [he] <;> omega
lemma VW {n:ℕ}{z:Zg} (hz:z.valid) (a b:Square n):
    Qi (z.u a) (z.v a) (z.u b) (z.v b)↔
      distance a.1.val b.1.val≤1∧distance a.2.val b.2.val≤1:=by
  rw [Zv,Zv]
  unfold Qi
  have h:=Vq (z:=z) (a:=a) (b:=b)
  have hu:|-z.su|=1:=by rcases hz.1 with hh | hh <;> rw [hh] <;> decide
  have hv:|-z.sv|=1:=by rcases hz.2 with hh | hh <;> rw [hh] <;> decide
  rw [← abs_neg (z.u a-z.u b),neg_sub,← abs_neg (z.v a-z.v b),neg_sub,
    h.1,h.2,abs_mul,abs_mul,hu,hv,one_mul,one_mul]
  simp only [abs_eq_max_neg]
  unfold Zb Za
  omega
set_option maxHeartbeats 1000000 in
lemma Tm {x y su sv:ℤ} (hu:su=1∨su= -1) (hv:sv=1∨sv= -1):
    ZI (-su*x) (-sv*y)↔ZI x y:=by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [ZI,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      neg_mul,one_mul,neg_neg] <;>
    constructor <;> intro h <;>
    rcases h with h | h | h | h | h | h | h | h <;> omega
lemma Tn {n:ℕ}{z:Zg} (hz:z.valid){a b:Square n}
    (h:kingStep a b):ZI (z.u b-z.u a) (z.v b-z.v a):=by
  have hnx:|Zb a b|≤1:=abs_le.mpr (Zv.mp h.2.1)
  have hny:|Za a b|≤1:=abs_le.mpr (Zv.mp h.2.2)
  have hne:Zb a b≠0∨Za a b≠0:=by
    by_contra! he
    apply h.1
    apply Prod.ext
    · apply Fin.ext;have hx:=he.1;unfold Zb at hx;omega
    · apply Fin.ext;have hy:=he.2;unfold Za at hy;omega
  rw [(Vq (z:=z) (a:=a) (b:=b)).1,(Vq (z:=z) (a:=a) (b:=b)).2]
  exact (Tm hz.1 hz.2).mpr (Ti ⟨hnx,hny⟩ hne)
def JR {n:ℕ} (z:Zg) (t:ℕ) (p:Position n):Prop:=
  ∃ i a b,Qp p i a b∧
    z.u a=0∧z.u b= -1∧z.v a= -(t:ℤ)∧z.v b=(t:ℤ)-1
lemma UN {n:ℕ}{p:Position n}{i:Fin 2}{a b:Square n}
    (h:Qp p i a b):
    Qp p (if i=0 then 1 else 0) b a:=by
  refine ⟨h.2.1 _ (by split_ifs <;> omega),?_,h.2.2.symm⟩
  intro j hj
  have he:j=i:=by split_ifs at hj <;> omega
  exact he ▸ h.1
lemma RX {n:ℕ}{z:Zg}{t:ℕ}{p:Position n}
    {i:Fin 2}{a b:Square n}
    (hp:Qp p i a b)
    (hU:z.u a=0∧z.u b= -1) (hV:z.v a= -(t:ℤ)∧z.v b=(t:ℤ)-1) (ht:t≤1):
    ∀ j s,p.bishop j=some s→Qj t (z.u s) (z.v s):=by
  intro j s hs
  by_cases h:j=i
  · subst j
    have e:=Option.some.inj (hs.symm.trans hp.1)
    rw [e]
    unfold Qj
    omega
  · have e:=Option.some.inj (hs.symm.trans (hp.2.1 j h))
    rw [e]
    unfold Qj
    omega
lemma To {n:ℕ}{z:Zg}{t:ℕ}
    {p:Position n}{q:Square n} (hz:z.valid) (ht:t≤1) (hp:JR z t p)
    (hLeg:p.legal) (hQ:kingStep p.blackKing q)
    (hNo:¬Qi (z.u q) (z.v q) (z.u p.whiteKing) (z.v p.whiteKing))
    (hClear:Qq (z.u q) (z.v q)):
    ∃ r,blackMove p r:=by
  have hEq:q≠p.whiteKing:=by
    intro hh
    rw [hh] at hNo
    exact hNo (by simp [Qi])
  have hk:¬kingStep p.whiteKing q:=by
    intro hh
    have hc:=(VW hz q p.whiteKing).mpr
      (by unfold distance;simpa [max_comm,min_comm,distance] using hh.2)
    exact hNo hc
  obtain ⟨i,a,b,hPair,haU,hbU,haV,hbV⟩:=hp
  have allB:=RX hPair ⟨haU,hbU⟩ ⟨haV,hbV⟩ ht
  refine ⟨landed p q,?_⟩
  have hl:=VN (p:=p) (d:=q) ?_
  · exact ⟨RI hLeg hEq.symm hk,rfl,hQ,fun _=>rfl,hl⟩
  · intro j b hbj _ hRay
    have hB:=allB j b hbj
    rcases UE p.blackKing hRay with h | h
    · have he:Qh b=Qh q:=by unfold Zd at h;unfold Qh;omega
      have he':=(VU hz).mpr he
      unfold Qj at hB
      unfold Qq at hClear
      omega
    · have he:Qs b=Qs q:=by unfold Zf at h;unfold Qs;omega
      have he':=(VV hz).mpr he
      unfold Qj at hB
      unfold Qq at hClear
      omega
def KQ {n:ℕ} (x:Square n):Prop:=
  1≤x.1.val∧x.1.val+1<n∧1≤x.2.val∧x.2.val+1<n
lemma Tp {n:ℕ}{z:Zg}{a b:Square n}
    (hz:z.valid)
    (h:(z.u b=z.u a+2∧z.v b=z.v a)∨(z.u b=z.u a∧z.v b=z.v a+2))
    (occ:Square n→Prop):bishopStep a b occ:=by
  have hDiff:=Vq (z:=z) (a:=a) (b:=b)
  have hxy:(Zb a b=1∨Zb a b= -1)∧(Za a b=1∨Za a b= -1):=by
    obtain ⟨hu,hv⟩:=hz
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu,hv] at hDiff <;>
      simp only [one_mul,neg_mul,neg_neg] at hDiff <;> omega
  unfold Zb Za at hxy
  have dx:distance a.1.val b.1.val=1:=by unfold distance;simp only [max_def,min_def];split_ifs <;> omega
  have dy:distance a.2.val b.2.val=1:=by unfold distance;simp only [max_def,min_def];split_ifs <;> omega
  refine ⟨?_,dx.trans dy.symm,?_⟩
  · intro he;rw [he] at dx;simp [distance] at dx
  · intro r h _ _
    unfold between at h
    unfold distance at dx
    omega
lemma KR {n:ℕ}{z:Zg}{p:Position n}{i:Fin 2}
    {b c e:Square n} (hz:z.valid) (hLeg:p.legal) (hP:Qp p i b c)
    (heW:e≠p.whiteKing) (heB:e≠p.blackKing) (heC:e≠c)
    (h:(z.u e=z.u b+2∧z.v e=z.v b)∨(z.u e=z.u b∧z.v e=z.v b+2)):
    whiteMove p (Jp p i e)∧Qp (Jp p i e) i e c:=by
  have hCol:squareColor e=squareColor b:=by
    apply Td
    rcases h with h | h
    · rw [KN e,KN b,(VV hz).mp h.2]
    · rw [(VU hz).mp h.1]
  refine ⟨Tc hLeg hP.1 heW heB ?_ (Tp hz h _),Th hP hCol⟩
  intro j hj he
  exact heC (Option.some.inj (he.symm.trans (hP.2.1 j hj)))
def QC {n:ℕ} (z:Zg) (t:ℕ) (p:Position n):Prop:=
  z.valid∧t≤1∧p.legal∧JR z t p∧
    1≤z.u p.blackKing∧1≤z.v p.blackKing∧
    (1≤z.u p.whiteKing∧z.u p.whiteKing≤5)∧
    (1≤z.v p.whiteKing∧z.v p.whiteKing≤5)∧
    Jb t (ZD (z.u p.blackKing)) (ZD (z.v p.blackKing))
      (z.u p.whiteKing) (z.v p.whiteKing)≠0
def Uk (n:ℕ) (z:Zg):ℤ:=
  if z.su=1 then 0 else 2*((n:ℤ)-1)
def ZJ (n:ℕ) (z:Zg):ℤ:=
  z.su*z.u0+z.sv*z.v0+Uk n z
def ZK (n:ℕ) (z:Zg):ℤ:=
  z.su*z.u0-z.sv*z.v0+Uk n z
def QM {n:ℕ} (z:Zg) (a:Square n):ℤ:=
  if z.su=1 then (if z.sv=1 then a.1.val else a.2.val)
  else (if z.sv=1 then (n:ℤ)-1-a.2.val else (n:ℤ)-1-a.1.val)
def QN {n:ℕ} (z:Zg) (a:Square n):ℤ:=
  if z.su=1 then (if z.sv=1 then a.2.val else a.1.val)
  else (if z.sv=1 then (n:ℤ)-1-a.1.val else (n:ℤ)-1-a.2.val)
lemma KS {n:ℕ} (z:Zg) (a:Square n):
    (0≤QM z a∧QM z a < n)∧
    (0≤QN z a∧QN z a < n)∧
    (KQ a↔
      1≤QM z a∧QM z a+1<n∧
      1≤QN z a∧QN z a+1<n):=by
  have hx:=a.1.isLt
  have hy:=a.2.isLt
  unfold QM QN KQ
  split_ifs <;> omega
lemma UO {n:ℕ}{z:Zg} (hz:z.valid) (a:Square n):
    2*QM z a=ZJ n z-z.u a-z.v a∧
    2*QN z a=ZK n z-z.u a+z.v a:=by
  unfold QM QN ZJ ZK Uk
  unfold Zg.u Zg.v Qh Qs
  obtain ⟨hu,hv⟩:=hz
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu,hv] <;> simp <;> omega
def Jc (n:ℕ) (z:Zg):Prop:=
  16≤ZJ n z∧ZJ n z≤2*(n:ℤ)-50∧
  19≤ZK n z∧ZK n z≤2*(n:ℤ)-21
lemma Vr {n:ℕ}{z:Zg}{t:ℕ}{p:Position n}
    (hs:QC z t p):
    (ZJ n z)%2=t∧(ZK n z)%2=t∧
      (z.u p.blackKing+z.v p.blackKing)%2=t:=by
  obtain ⟨hz,ht,_,hP,_⟩:=hs
  obtain ⟨i,a,d,_,hau,hdu,hav,hdv⟩:=hP
  obtain ⟨hax,hay⟩:=UO hz a
  obtain ⟨hkx,hky⟩:=UO hz p.blackKing
  omega
lemma KT {n:ℕ}{z:Zg}{t:ℕ}{p:Position n}
    (hs:QC z t p) (hX:ZJ n z=16):
    t=0∧z.u p.blackKing+z.v p.blackKing≤16∧
      (z.u p.blackKing+z.v p.blackKing)%2=0∧
      Jb 0 (ZD (z.u p.blackKing)) (ZD (z.v p.blackKing))
        (z.u p.whiteKing) (z.v p.whiteKing)≠0:=by
  have ⟨hXpar,_,hBpar⟩:=Vr hs
  obtain ⟨hz,ht,_,_,_,_,_,_,hm⟩:=hs
  have ht0:t=0:=by omega
  have hk:=(UO hz p.blackKing).1
  have hPos:=(KS z p.blackKing).1.1
  subst t
  exact ⟨rfl,by omega,by omega,hm⟩
def ZB {n:ℕ} (f:Bool) (a:Fin n):Fin n:=
  if f then ⟨n-1-a.val,by have:=a.isLt;omega⟩ else a
lemma KU {n:ℕ} (f:Bool) (a:Fin n):ZB f (ZB f a)=a:=by
  cases f
  · rfl
  · apply Fin.ext
    have:=a.isLt
    simp [ZB]
    omega
lemma UP {n:ℕ} (f:Bool) (a b:Fin n):
    distance (ZB f a).val (ZB f b).val=distance a.val b.val:=by
  cases f
  · rfl
  · have:=a.isLt
    have:=b.isLt
    simp only [ZB,if_true]
    unfold distance
    omega
lemma KV {n:ℕ} (f:Bool) (a b c:Fin n):
    between (ZB f a).val (ZB f b).val (ZB f c).val↔between a.val b.val c.val:=by
  cases f
  · rfl
  · have:=a.isLt
    have:=b.isLt
    have:=c.isLt
    simp only [ZB,if_true]
    unfold between
    omega
def Zm (n:ℕ) (s x y:Bool):Square n ≃ Square n where
  toFun p:=if s then (ZB x p.2,ZB y p.1) else (ZB x p.1,ZB y p.2)
  invFun p:=if s then (ZB y p.2,ZB x p.1) else (ZB x p.1,ZB y p.2)
  left_inv p:=by cases s <;> simp [KU]
  right_inv p:=by cases s <;> simp [KU]
lemma RY {n:ℕ} (s x y:Bool) (a b:Square n):
    kingStep (Zm n s x y a) (Zm n s x y b)↔kingStep a b:=by
  have he:=(Zm n s x y).injective.eq_iff (a:=a) (b:=b)
  unfold kingStep
  rw [ne_eq,he]
  cases s <;> simp [Zm,UP,and_comm]
lemma Tq {n:ℕ} (s x y:Bool) (a b:Square n) (O:Square n→Prop):
    bishopStep (Zm n s x y a) (Zm n s x y b)
      (fun r=>O ((Zm n s x y).symm r))↔bishopStep a b O:=by
  let e:=Zm n s x y
  change bishopStep (e a) (e b) (fun r=>O (e.symm r))↔_
  unfold bishopStep
  rw [ne_eq,e.injective.eq_iff]
  constructor
  · rintro ⟨hne,hd,hOcc⟩
    refine ⟨hne,?_,?_⟩
    · cases s <;> simpa [e,Zm,UP,eq_comm] using hd
    · intro r hx hy he
      have h:=hOcc (e r)
      simp only [e.symm_apply_apply] at h
      cases s <;> simp only [e,Zm,Equiv.coe_fn_mk,if_true,Bool.false_eq_true,if_false,
        KV,UP] at h
      · exact h hx hy he
      · exact h hy hx he.symm
  · rintro ⟨hne,hd,hOcc⟩
    refine ⟨hne,?_,?_⟩
    · cases s <;> simpa [e,Zm,UP,eq_comm] using hd
    · intro r
      obtain ⟨d,rfl⟩:=e.surjective r
      simp only [e.symm_apply_apply]
      cases s <;> simp only [e,Zm,Equiv.coe_fn_mk,if_true,Bool.false_eq_true,if_false,
        KV,UP]
      · exact hOcc d
      · exact fun hx hy he=>hOcc d hy hx he.symm
def Zj {n:ℕ} (s x y:Bool) (p:Position n):Position n where
  whiteKing:=Zm n s x y p.whiteKing
  blackKing:=Zm n s x y p.blackKing
  bishop:=fun i=>(p.bishop i).map (Zm n s x y)
lemma ZZ {n:ℕ} (s x y:Bool) (p:Position n) (i:Fin 2) (b:Square n):
    (Zj s x y p).bishop i=some (Zm n s x y b)↔p.bishop i=some b:=by
  cases h:p.bishop i <;> simp [Zj,h,(Zm n s x y).injective.eq_iff]
lemma Jd {n:ℕ} (s x y:Bool) (p:Position n):
    (Zj s x y p).legal↔p.legal:=by
  let e:=Zm n s x y
  have hi:=e.injective
  unfold Position.legal
  change (_∧¬kingStep (e p.whiteKing) (e p.blackKing)∧_∧_)↔_
  rw [RY]
  constructor
  · rintro ⟨hne,hking,hb,hbi⟩
    refine ⟨fun hh=>hne (congrArg e hh),hking,?_,?_⟩
    · intro i b h
      obtain ⟨h₀,h₁⟩:=hb i (e b) ((ZZ s x y p i b).mpr h)
      exact ⟨fun eq=>h₀ (congrArg e eq),fun eq=>h₁ (congrArg e eq)⟩
    · intro i j b h₀ h₁
      exact hbi i j (e b) ((ZZ s x y p i b).mpr h₀)
        ((ZZ s x y p j b).mpr h₁)
  · rintro ⟨hne,hking,hb,hbi⟩
    refine ⟨fun h=>hne (hi h),hking,?_,?_⟩
    · intro i b h
      obtain ⟨a,rfl⟩:=e.surjective b
      obtain ⟨h₀,h₁⟩:=hb i a ((ZZ s x y p i a).mp h)
      exact ⟨fun eq=>h₀ (hi eq),fun eq=>h₁ (hi eq)⟩
    · intro i j b h₀ h₁
      obtain ⟨a,rfl⟩:=e.surjective b
      exact hbi i j a ((ZZ s x y p i a).mp h₀) ((ZZ s x y p j a).mp h₁)
lemma Tr {n:ℕ} (s x y:Bool) (p:Position n) (k:Bool) (a:Square n):
    (Zm n s x y a=(Zj s x y p).whiteKing∨
     (k=true∧Zm n s x y a=(Zj s x y p).blackKing)∨
       ∃ j,(Zj s x y p).bishop j=some (Zm n s x y a))↔
    (a=p.whiteKing∨(k=true∧a=p.blackKing)∨∃ j,p.bishop j=some a):=by
  change (_=Zm n s x y p.whiteKing∨
    (k=true∧_=Zm n s x y p.blackKing)∨_)↔_
  simp only [(Zm n s x y).injective.eq_iff,ZZ]
lemma VX {n:ℕ} (s x y:Bool) (p:Position n) (k:Bool)
    (a b:Square n):
    bishopStep (Zm n s x y a) (Zm n s x y b)
        (fun d=>d=(Zj s x y p).whiteKing∨
          (k=true∧d=(Zj s x y p).blackKing)∨
          ∃ j,(Zj s x y p).bishop j=some d)↔
      bishopStep a b (fun d=>d=p.whiteKing∨(k=true∧d=p.blackKing)∨
          ∃ j,p.bishop j=some d):=by
  refine Iff.trans ?_ (Tq s x y a b _)
  apply Eq.to_iff
  congr 1
  funext r
  obtain ⟨d,rfl⟩:=(Zm n s x y).surjective r
  simp only [Equiv.symm_apply_apply]
  exact propext (Tr s x y p k d)
lemma RZ {n:ℕ} (s x y:Bool) (p:Position n):
    (Zj s x y p).blackInCheck↔p.blackInCheck:=by
  constructor
  · rintro ⟨i,b,hb,hr⟩
    obtain ⟨a,rfl⟩:=(Zm n s x y).surjective b
    refine ⟨i,a,(ZZ s x y p i a).mp hb,?_⟩
    change bishopStep (Zm n s x y a) (Zm n s x y p.blackKing) _ at hr
    simpa using (VX s x y p false a p.blackKing).mp (by simpa using hr)
  · rintro ⟨i,a,hb,hr⟩
    refine ⟨i,_,(ZZ s x y p i a).mpr hb,?_⟩
    change bishopStep (Zm n s x y a) (Zm n s x y p.blackKing) _
    simpa using (VX s x y p false a p.blackKing).mpr (by simpa using hr)
lemma Vs {n:ℕ} (s x y:Bool) (p q:Position n) (i:Fin 2):
    (Zj s x y p).bishop i=(Zj s x y q).bishop i↔p.bishop i=q.bishop i:=by
  cases hp:p.bishop i <;> cases hq:q.bishop i <;>
    simp [Zj,hp,hq,(Zm n s x y).injective.eq_iff]
lemma KW {n:ℕ} (s x y:Bool) (p q:Position n):
    whiteMove (Zj s x y p) (Zj s x y q)↔whiteMove p q:=by
  let e:=Zm n s x y
  unfold whiteMove
  change (_∧e q.blackKing=e p.blackKing∧
      ((kingStep (e p.whiteKing) (e q.whiteKing)∧_)∨(e q.whiteKing=e p.whiteKing∧_)))↔_
  rw [Jd,e.injective.eq_iff,e.injective.eq_iff,RY]
  have hb:(Zj s x y q).bishop=(Zj s x y p).bishop↔q.bishop=p.bishop:=
    ⟨fun h=>funext fun i=>(Vs s x y q p i).mp (congrFun h i),
      fun h=>funext fun i=>(Vs s x y q p i).mpr (congrFun h i)⟩
  rw [hb]
  constructor
  · rintro ⟨hl,he,h | ⟨hw,i,b,c,hb,hc,hother,hr⟩⟩
    · exact ⟨hl,he,Or.inl h⟩
    obtain ⟨b',rfl⟩:=e.surjective b
    obtain ⟨c',rfl⟩:=e.surjective c
    refine ⟨hl,he,Or.inr ⟨hw,i,b',c',(ZZ s x y p i b').mp hb,
      (ZZ s x y q i c').mp hc,fun j hj=>(Vs s x y q p j).mp (hother j hj),?_⟩⟩
    simpa using (VX s x y p true b' c').mp (by simpa using hr)
  · rintro ⟨hl,he,h | ⟨hw,i,b,c,hb,hc,hother,hr⟩⟩
    · exact ⟨hl,he,Or.inl h⟩
    refine ⟨hl,he,Or.inr ⟨hw,i,e b,e c,(ZZ s x y p i b).mpr hb,
      (ZZ s x y q i c).mpr hc,fun j hj=>(Vs s x y q p j).mpr (hother j hj),?_⟩⟩
    simpa using (VX s x y p true b c).mpr (by simpa using hr)
lemma JS {n:ℕ} (s x y:Bool) (p q:Position n):
    blackMove (Zj s x y p) (Zj s x y q)↔blackMove p q:=by
  let e:=Zm n s x y
  unfold blackMove
  change (_∧e q.whiteKing=e p.whiteKing∧kingStep (e p.blackKing) (e q.blackKing)∧_)↔_
  rw [Jd,e.injective.eq_iff,RY,RZ]
  have hh (i:Fin 2):
      ((Zj s x y q).bishop i =
        if (Zj s x y p).bishop i=some (e q.blackKing) then none
        else (Zj s x y p).bishop i)↔
      (q.bishop i=if p.bishop i=some q.blackKing then none else p.bishop i):=by
    by_cases ht:p.bishop i=some q.blackKing
    · rw [if_pos ht,if_pos ((ZZ s x y p i q.blackKing).mpr ht)]
      cases h:q.bishop i <;> simp [Zj,h]
    · rw [if_neg ht,if_neg (fun h=>ht ((ZZ s x y p i q.blackKing).mp h))]
      exact Vs s x y q p i
  exact ⟨fun ⟨hl,hw,hk,hb,hc⟩=>⟨hl,hw,hk,fun i=>(hh i).mp (hb i),hc⟩,
    fun ⟨hl,hw,hk,hb,hc⟩=>⟨hl,hw,hk,fun i=>(hh i).mpr (hb i),hc⟩⟩
lemma JT {n:ℕ} (s x y:Bool):Function.Surjective (@Zj n s x y):=by
  intro p
  let e:=Zm n s x y
  refine ⟨⟨e.symm p.whiteKing,e.symm p.blackKing,fun i=>(p.bishop i).map e.symm⟩,?_⟩
  cases p with
  | mk w b bs=>
    change Position.mk (e (e.symm w)) (e (e.symm b)) (fun i=>((bs i).map e.symm).map e)=Position.mk w b bs
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    congr 1
    funext i
    cases h:bs i <;> simp
lemma Ya {n:ℕ} (s x y:Bool) (k:ℕ) (p:Position n):
    matesWithin k (Zj s x y p)↔matesWithin k p:=by
  induction k generalizing p with
  | zero=>rfl
  | succ k ih=>
    have hB (q:Position n):(∃ r,blackMove (Zj s x y q) r)↔∃ r,blackMove q r:=by
      exact ⟨fun ⟨r,hr⟩=>by
        obtain ⟨t,rfl⟩:=JT s x y r
        exact ⟨t,(JS s x y q t).mp hr⟩,
        fun ⟨t,ht⟩=>⟨_,(JS s x y q t).mpr ht⟩⟩
    have hC (q:Position n):checkmate (Zj s x y q)↔checkmate q:=by
      simp only [checkmate,RZ,hB]
    simp only [matesWithin]
    constructor
    · rintro ⟨r,hr,hm⟩
      obtain ⟨q,rfl⟩:=JT s x y r
      refine ⟨q,(KW s x y p q).mp hr,?_⟩
      rcases hm with hm | ⟨he,ha⟩
      · exact Or.inl ((hC q).mp hm)
      · exact Or.inr ⟨(hB q).mp he,fun t ht=>(ih t).mp (ha _ ((JS s x y q t).mpr ht))⟩
    · rintro ⟨q,hq,hm⟩
      refine ⟨_,(KW s x y p q).mpr hq,?_⟩
      rcases hm with hm | ⟨he,ha⟩
      · exact Or.inl ((hC q).mpr hm)
      · refine Or.inr ⟨(hB q).mpr he,?_⟩
        intro r hr
        obtain ⟨t,rfl⟩:=JT s x y r
        exact (ih t).mpr (ha t ((JS s x y q t).mp hr))
def Zu {n:ℕ} (p:Position n):Prop:=
  ∃ b c,p.bishop 0=some b∧p.bishop 1=some c∧squareColor b≠squareColor c
def ZE {n:ℕ} (k:ℕ) (p:Position n):Prop:=
  checkmate p∨(∃ q,blackMove p q)∧∀ q,blackMove p q→matesWithin k q
def Je {n:ℕ} (p:Position n):Prop:=
  Interior p.blackKing∧QD p.whiteKing p.blackKing
lemma Jq {n:ℕ}{p:Position n} (h:Zu p):
    ∃ (i j:Fin 2) (b c:Square n),i≠j∧p.bishop i=some b∧p.bishop j=some c∧
      squareColor p.blackKing=squareColor b∧squareColor p.blackKing≠squareColor c:=by
  obtain ⟨b,c,hb,hc,ho⟩:=h
  by_cases he:squareColor p.blackKing=squareColor b
  · exact ⟨0,1,b,c,by decide,hb,hc,he,fun hh=>ho (he.symm.trans hh)⟩
  · exact ⟨1,0,c,b,by decide,hc,hb,(QX (Ne.symm he) ho),he⟩
lemma KX {n:ℕ}{p:Position n} (h:Zu p) (hl:p.legal):
    Zz p∈JF:=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq h
  rw [JI hij hb hc he hn]
  exact Ke he hn (hl.2.2.1 i b hb).2
lemma Vt {n:ℕ}{p q r:Position n} (hp:Zu p)
    (hKeep:q.bishop=p.bishop) (hW:whiteMove q r):Zu r:=by
  obtain ⟨b,c,hb,hc,ho⟩:=hp
  obtain ⟨b',hb',hB⟩:=JJ hW (show q.bishop 0=some b by rwa [hKeep])
  obtain ⟨c',hc',hC⟩:=JJ hW (show q.bishop 1=some c by rwa [hKeep])
  exact ⟨b',c',hb',hc',by rwa [←hB,←hC]⟩
lemma VY {n:ℕ}{q r:Position n} (h:whiteMove q r):
    |Zb q.whiteKing r.whiteKing|≤1∧|Za q.whiteKing r.whiteKing|≤1:=by
  rcases h.2.2 with ⟨hK,_⟩ | ⟨hK,_⟩
  · rw [abs_le,abs_le]
    exact ⟨Zv.mp hK.2.1,Zv.mp hK.2.2⟩
  · simp [hK,Zb,Za]
lemma Ul {n:ℕ}{p q r:Position n} (hB:blackMove p q) (hW:whiteMove q r):
    |Zb p.blackKing r.blackKing|≤1∧|Za p.blackKing r.blackKing|≤1:=by
  rw [hW.2.1,abs_le,abs_le]
  exact ⟨Zv.mp hB.2.2.1.2.1,Zv.mp hB.2.2.1.2.2⟩
def ZW {n:ℕ} (p r:Position n) (d:ℕ):Prop:=
    |Zb p.blackKing r.blackKing|≤(d:ℤ)∧
    |Za p.blackKing r.blackKing|≤(d:ℤ)∧
    |Zb p.whiteKing r.whiteKing|≤(d:ℤ)∧
    |Za p.whiteKing r.whiteKing|≤(d:ℤ)
lemma Um {n:ℕ} (p:Position n):ZW p p 0:=by
  simp [ZW,Zb,Za]
lemma VZ {n a b:ℕ}{p q r:Position n}
    (h₀:ZW p q a) (h₁:ZW q r b):ZW p r (a+b):=by
  rcases h₀ with ⟨hx,hy,hw,hv⟩
  rcases h₁ with ⟨hx',hy',hw',hv'⟩
  rw [abs_le] at hx hy hw hv hx' hy' hw' hv'
  unfold ZW
  simp only [abs_le]
  unfold Zb Za at *
  omega
lemma KY {n:ℕ}{p:Position n}{w₀ w₁:ℤ} (hL:p.legal)
    (hPair:Zu p) (hA:Je p) (hCheck:Jm w₀ w₁=true):
    ∃ q,RJ p q w₀ w₁:=by
  obtain ⟨i,j,b,c,hij,hb,hc,hEq,hNe⟩:=Jq hPair
  exact Pg hij hb hc hEq hNe hL hA.1 hA.2 hCheck
lemma Ts {n:ℕ}{w₀ w₁:ℤ} (hCheck:Jm w₀ w₁=true)
    (w lam:ℚ) (h₀:0≤lam) (h₁:lam≤1) (hw:w=lam*w₀+(1-lam)*w₁):
    ∀ (b k:ℕ) (p:Position n),p.legal→Zu p→ZE k p→
    ∃ (m:ℕ) (r:Position n),m≤b∧m≤k∧(m=b∨¬Je r)∧r.legal∧
      Zu r∧ZE (k-m) r∧ZW p r m∧
      JL r w-JL p w+
        JK w₀ w₁ lam (Zz r)≤JK w₀ w₁ lam (Zz p):=by
  intro b
  induction b with
  | zero=>
    intro k p hl hp hk
    exact ⟨0,p,by omega,by omega,Or.inl rfl,hl,hp,by simpa using hk,Um p,by simp⟩
  | succ b ih=>
    intro k p hl hp hk
    by_cases ha:Je p
    · obtain ⟨q,hqr⟩:=KY hl hp ha hCheck
      have hm:matesWithin k q:=by
        rcases hk with hc | ⟨_,hf⟩
        · exact (hc.2 ⟨q,hqr.1⟩).elim
        · exact hf q hqr.1
      rcases hqr.2 with hDraw | ⟨hKeep,hRate⟩
      · exact (hDraw k hm).elim
      cases k with
      | zero=>exact hm.elim
      | succ k=>
        obtain ⟨r,hW,hr⟩:=hm
        have hs:ZW p r 1:=
          ⟨(Ul hqr.1 hW).1,(Ul hqr.1 hW).2,
            by rw [←hqr.1.2.1];exact VY hW⟩
        obtain ⟨d,t,hd,hdk,hs',htl,htp,htk,hSeg,hPot⟩:=ih k r hW.1 (Vt hp hKeep hW) hr
        have hc:=Pj h₀ h₁ (hRate r hW).1 (hRate r hW).2
        rw [←hw,Pl _ _ _ _ hW] at hc
        refine ⟨1+d,t,by omega,by omega,?_,htl,htp,?_,VZ hs hSeg,by linarith only [hPot,hc]⟩
        · rcases hs' with e | hh
          · exact Or.inl (by omega)
          · exact Or.inr hh
        · simpa only [show k+1-(1+d)=k-d by omega] using htk
    · exact ⟨0,p,by omega,by omega,Or.inr ha,hl,hp,by simpa using hk,Um p,by simp⟩
lemma Tt {n:ℕ}{p:Position n} (hl:p.legal) (hp:Zu p)
    (ha:Je p) (h:ZE 0 p):False:=by
  obtain ⟨q,hq⟩:=KY hl hp ha Kb
  rcases h with h | ⟨_,h⟩
  · exact h.2 ⟨q,hq.1⟩
  · exact h q hq.1
lemma Tu {n:ℕ} (f:Bool) (a b:Fin n):
    ((ZB f b).val:ℤ)-(ZB f a).val=if f then -((b.val:ℤ)-a.val) else (b.val:ℤ)-a.val:=by
  cases f
  · rfl
  · have:=a.isLt
    have:=b.isLt
    simp only [ZB,if_true]
    omega
lemma Jf {n:ℕ} (s x y:Bool) (a b:Square n):
    Zb (Zm n s x y a) (Zm n s x y b) =
      (if x then -(if s then Za a b else Zb a b) else (if s then Za a b else Zb a b))∧
    Za (Zm n s x y a) (Zm n s x y b) =
      (if y then -(if s then Zb a b else Za a b) else (if s then Zb a b else Za a b)):=by
  cases s <;> constructor <;> simp [Zm,Zb,Za,Tu]
lemma KZ {n:ℕ} (f:Bool) (a:Fin n):
    (0 < (ZB f a).val∧(ZB f a).val+1<n)↔(0<a.val∧a.val+1<n):=by
  cases f
  · rfl
  · have:=a.isLt
    simp only [ZB,if_true]
    omega
lemma Tv {n:ℕ} (s x y:Bool) (p:Position n):
    Je (Zj s x y p)↔Je p:=by
  cases s <;> simp [Je,Interior,QD,Zj,Zm,KZ,UP,
    and_comm,and_left_comm,or_comm] <;> tauto
lemma Vu {n:ℕ} (s x y:Bool) (a b:Square n):
    squareColor (Zm n s x y a)=squareColor (Zm n s x y b)↔
    squareColor a=squareColor b:=by
  have:=a.1.isLt
  have:=a.2.isLt
  have:=b.1.isLt
  have:=b.2.isLt
  cases s <;> cases x <;> cases y <;> simp [Zm,ZB,squareColor] <;> omega
lemma JU {n:ℕ} (s x y:Bool) (p:Position n):
    Zu (Zj s x y p)↔Zu p:=by
  constructor
  · rintro ⟨b,c,hb,hc,ho⟩
    obtain ⟨a,rfl⟩:=(Zm n s x y).surjective b
    obtain ⟨d,rfl⟩:=(Zm n s x y).surjective c
    exact ⟨a,d,(ZZ s x y p 0 a).mp hb,(ZZ s x y p 1 d).mp hc,
      fun hh=>ho ((Vu s x y a d).mpr hh)⟩
  · rintro ⟨a,d,hb,hc,ho⟩
    exact ⟨_,_,(ZZ s x y p 0 a).mpr hb,(ZZ s x y p 1 d).mpr hc,
      fun hh=>ho ((Vu s x y a d).mp hh)⟩
lemma JV {n:ℕ} (s x y:Bool) (k:ℕ) (p:Position n):
    ZE k (Zj s x y p)↔ZE k p:=by
  have hb:(∃ q,blackMove (Zj s x y p) q)↔∃ q,blackMove p q:=by
    constructor
    · rintro ⟨q,hq⟩
      obtain ⟨r,rfl⟩:=JT s x y q
      exact ⟨r,(JS s x y p r).mp hq⟩
    · rintro ⟨r,hr⟩
      exact ⟨_,(JS s x y p r).mpr hr⟩
  simp only [ZE,checkmate,RZ,hb]
  constructor
  · rintro (h | ⟨he,ha⟩)
    · exact Or.inl h
    · exact Or.inr ⟨he,fun q hq=>(Ya s x y k q).mp (ha _ ((JS s x y p q).mpr hq))⟩
  · rintro (h | ⟨he,ha⟩)
    · exact Or.inl h
    · refine Or.inr ⟨he,?_⟩
      intro q hq
      obtain ⟨r,rfl⟩:=JT s x y q
      exact (Ya s x y k r).mpr (ha r ((JS s x y p r).mp hq))
lemma Xa {n d:ℕ} (s x y:Bool) (p q:Position n):
    ZW (Zj s x y p) (Zj s x y q) d↔ZW p q d:=by
  unfold ZW
  simp only [Zj]
  rw [(Jf s x y p.blackKing q.blackKing).1,(Jf s x y p.blackKing q.blackKing).2,
    (Jf s x y p.whiteKing q.whiteKing).1,(Jf s x y p.whiteKing q.whiteKing).2]
  cases s <;> cases x <;> cases y <;> simp [and_comm] <;> tauto
lemma Tw {w₀ w₁:ℤ} (h:Kn w₀ w₁):
    Jm w₀ w₁=true:=by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Kb
  · exact WP
  · exact WQ
lemma Tx {n b k:ℕ}{p:Position n} (w:ℚ)
    (hw₀:15≤w) (hw₁:w≤30) (hl:p.legal) (hp:Zu p) (hk:ZE k p):
    ∃ (m:ℕ) (r:Position n),m≤b∧m≤k∧(m=b∨¬Je r)∧
      r.legal∧Zu r∧ZE (k-m) r∧ZW p r m∧
      JL r w-JL p w≤15:=by
  obtain ⟨w₀,w₁,hi,lam,h₀,h₁,hw⟩:=Pk hw₀ hw₁
  have h:=Tw hi
  obtain ⟨m,r,hm,hk,ha,hr,hpair,hpend,hseg,hpot⟩:=Ts h w lam h₀ h₁ hw b k p hl hp hk
  have hi:=(Km h (KX hp hl) h₀ h₁).2
  have hf:=(Km h (KX hpair hr) h₀ h₁).1
  exact ⟨m,r,hm,hk,ha,hr,hpair,hpend,hseg,by linarith only [hi,hf,hpot]⟩
def UQ {n:ℕ} (a b:ℤ) (p r:Square n):ℤ:=
  a*Zb p r+b*Za p r
lemma Ty {n B k:ℕ}{p:Position n} (a b:ℤ)
    (hl:p.legal) (hp:Zu p) (hk:ZE k p):
    ∃ (m:ℕ) (r:Position n),m≤B∧m≤k∧(m=B∨¬Je r)∧r.legal∧
      Zu r∧ZE (k-m) r∧ZW p r m∧
      2*UQ a b p.blackKing r.blackKing≤|a|+|b|:=by
  let s:=decide (|a| < |b|)
  let x:=decide ((if s then b else a)<0)
  let y:=decide ((if s then a else b)<0)
  let A:=if s then |b| else |a|
  let C:=if s then |a| else |b|
  let D:=A+C
  have hC:0≤C:=by dsimp [C];split <;> apply abs_nonneg
  have hA:C≤A:=by
    dsimp [C,A,s]
    split_ifs with h
    · exact le_of_lt (of_decide_eq_true h)
    · exact le_of_not_gt (fun e=>h (decide_eq_true e))
  have hD:D=|a|+|b|:=by dsimp [D,A,C];split_ifs <;> omega
  let w:ℚ:=if D=0 then 15 else 30*(A:ℚ)/D
  have hb₀:15≤w:=by
    unfold w
    split_ifs with h
    · rfl
    · have hd:(0:ℚ)<D:=by exact_mod_cast (show 0<D by dsimp [D];omega)
      apply (le_div_iff₀ hd).2
      have ha:(C:ℚ)≤A:=by exact_mod_cast hA
      push_cast [D]
      linarith
  have hb₁:w≤30:=by
    unfold w
    split_ifs with h
    · norm_num
    · have hd:(0:ℚ)<D:=by exact_mod_cast (show 0<D by dsimp [D];omega)
      apply (div_le_iff₀ hd).2
      have ha:(0:ℚ)≤C:=by exact_mod_cast hC
      push_cast [D]
      linarith
  obtain ⟨m,q,hm,hk',hs,hL,hP,hK,hSeg,hV⟩:=
    @Tx n B k (Zj s x y p) w hb₀ hb₁
      ((Jd s x y p).mpr hl) ((JU s x y p).mpr hp)
      ((JV s x y k p).mpr hk)
  obtain ⟨r,rfl⟩:=JT s x y q
  refine ⟨m,r,hm,hk',hs.imp id (fun h hh=>h ((Tv s x y r).mpr hh)),
    (Jd s x y r).mp hL,(JU s x y r).mp hP,
    (JV s x y _ r).mp hK,(Xa s x y p r).mp hSeg,?_⟩
  by_cases hd:D=0
  · have hsum:|a|+|b|=0:=hD.symm.trans hd
    have ha:a=0:=abs_eq_zero.mp (by have:=abs_nonneg a;have:=abs_nonneg b;omega)
    have hb:b=0:=abs_eq_zero.mp (by have:=abs_nonneg a;have:=abs_nonneg b;omega)
    simp [ha,hb,UQ]
  have hPos:(0:ℚ)<D:=by exact_mod_cast (show 0<D by dsimp [D];omega)
  have hwd:w*(D:ℚ)=30*(A:ℚ):=by simp [w,hd,div_mul_cancel₀ _ hPos.ne']
  have hcd:(30-w)*(D:ℚ)=30*(C:ℚ):=by
    rw [sub_mul,hwd]
    push_cast [D]
    ring
  have hV':=mul_le_mul_of_nonneg_right hV hPos.le
  unfold JL at hV'
  let p':=Zj s x y p
  let r':=Zj s x y r
  change ((w*(r'.blackKing.1.val:ℚ)+(30-w)*(r'.blackKing.2.val:ℚ))-
    (w*(p'.blackKing.1.val:ℚ)+(30-w)*(p'.blackKing.2.val:ℚ)))*(D:ℚ)≤15*(D:ℚ) at hV'
  have hId:((w*(r'.blackKing.1.val:ℚ)+(30-w)*(r'.blackKing.2.val:ℚ))-
    (w*(p'.blackKing.1.val:ℚ)+(30-w)*(p'.blackKing.2.val:ℚ)))*(D:ℚ) =
    (w*(D:ℚ))*(Zb p'.blackKing r'.blackKing:ℚ) +
    ((30-w)*(D:ℚ))*(Za p'.blackKing r'.blackKing:ℚ):=by
    unfold Zb Za
    push_cast
    ring
  rw [hId,hwd,hcd] at hV'
  have hInt:30*A*Zb p'.blackKing r'.blackKing+30*C*Za p'.blackKing r'.blackKing≤15*D:=by
    exact_mod_cast hV'
  have hx:=(Jf s x y p.blackKing r.blackKing).1
  have hy:=(Jf s x y p.blackKing r.blackKing).2
  change Zb p'.blackKing r'.blackKing=_ at hx
  change Za p'.blackKing r'.blackKing=_ at hy
  rw [hx,hy] at hInt
  unfold UQ
  rw [←hD]
  by_cases hs:|a| < |b|
  · have he:s=true:=decide_eq_true hs
    simp only [A,C,x,y,he,if_true,decide_eq_true_eq] at hInt
    by_cases ha:a < 0 <;> by_cases hb:b < 0 <;>
      simp [ha,hb,abs_of_neg,abs_of_nonneg,le_of_not_gt] at hInt <;>
      nlinarith only [hInt]
  · have he:s=false:=decide_eq_false hs
    simp only [A,C,x,y,he,Bool.false_eq_true,if_false,decide_eq_true_eq] at hInt
    by_cases ha:a < 0 <;> by_cases hb:b < 0 <;>
      simp [ha,hb,abs_of_neg,abs_of_nonneg,le_of_not_gt] at hInt <;>
      nlinarith only [hInt]
def Qy {n:ℕ} (o p:Square n):ℤ:=(Zb o p)^2+(Za o p)^2
lemma Xb {n:ℕ}{o p:Square n}{R:ℤ}
    (hR:0≤R) (hE:Qy o p≤R^2):|Zb o p|≤R∧|Za o p|≤R:=by
  unfold Qy at hE
  constructor
  · by_contra! h
    have h':=mul_pos (show 0 < |Zb o p|-R by omega) (show 0 < |Zb o p|+R by omega)
    have hs:|Zb o p|^2=(Zb o p)^2:=sq_abs _
    nlinarith only [hE,h',hs,sq_nonneg (Za o p)]
  · by_contra! h
    have h':=mul_pos (show 0 < |Za o p|-R by omega) (show 0 < |Za o p|+R by omega)
    have hs:|Za o p|^2=(Za o p)^2:=sq_abs _
    nlinarith only [hE,h',hs,sq_nonneg (Zb o p)]
lemma Xc {x d:ℤ} (h:|x|≤d):x^2≤d^2:=by
  have h':=(abs_le.mp h)
  have hmul:=mul_nonneg (show 0≤d-x by omega) (show 0≤d+x by omega)
  nlinarith only [hmul]
lemma Tz {n B m:ℕ}{o:Square n}{p r:Position n}{R:ℤ}
    (hR:0≤R) (hB:m≤B) (hE:Qy o p.blackKing≤R^2)
    (hSeg:ZW p r m)
    (hDot:2*UQ (Zb o p.blackKing) (Za o p.blackKing) p.blackKing r.blackKing≤
      |Zb o p.blackKing|+|Za o p.blackKing|):
    Qy o r.blackKing≤Qy o p.blackKing+2*R+2*(B:ℤ)^2:=by
  have hBox:=Xb hR hE
  have hd:(m:ℤ)≤B:=by exact_mod_cast hB
  have hx:=Xc (hSeg.1.trans hd)
  have hy:=Xc (hSeg.2.1.trans hd)
  have he:Qy o r.blackKing =
      Qy o p.blackKing +
      2*UQ (Zb o p.blackKing) (Za o p.blackKing) p.blackKing r.blackKing+
      (Zb p.blackKing r.blackKing)^2+(Za p.blackKing r.blackKing)^2:=by
    unfold Qy UQ Zb Za
    ring
  rw [he]
  linarith only [hx,hy,hDot,hBox.1,hBox.2]
lemma TA {n B:ℕ}{R:ℤ} (hR:0≤R) (o:Square n):
    ∀ (J k:ℕ) (p:Position n),k≤J*B→p.legal→Zu p→ZE k p→
    Qy o p.blackKing+(J:ℤ)*(2*R+2*(B:ℤ)^2)≤R^2→
    ∃ (m:ℕ) (r:Position n),m≤k∧¬Je r∧r.legal∧
      Zu r∧ZE (k-m) r∧ZW p r m∧Qy o r.blackKing≤R^2:=by
  intro J
  induction J with
  | zero=>
    intro k p hk hl hp hm hE
    have ht:k=0:=by simpa using hk
    subst k
    exact ⟨0,p,by omega,fun ha=>Tt hl hp ha hm,hl,hp,hm,Um p,by simpa using hE⟩
  | succ J ih=>
    intro k p hk hl hp hm hE
    let D:ℤ:=2*R+2*(B:ℤ)^2
    have hd:0≤D:=by dsimp [D];positivity
    have hJ:(0:ℤ)≤J:=by positivity
    have hBig:0≤(J:ℤ)*D:=mul_nonneg hJ hd
    have hInit:Qy o p.blackKing≤R^2:=by
      change _+((J+1:ℕ):ℤ)*D≤_ at hE
      push_cast at hE
      rw [add_mul,one_mul] at hE
      linarith only [hE,hd,hBig]
    obtain ⟨m,r,hmb,hmk,hA,hr,hP,hK,hSeg,hDot⟩:=
      @Ty n B k p (Zb o p.blackKing) (Za o p.blackKing) hl hp hm
    have hNew:=Tz hR hmb hInit hSeg hDot
    rw [show Qy o p.blackKing+2*R+2*(B:ℤ)^2=Qy o p.blackKing+D by dsimp [D];ring] at hNew
    have hBudget:Qy o r.blackKing+(J:ℤ)*D≤R^2:=by
      change _+((J+1:ℕ):ℤ)*D≤_ at hE
      push_cast at hE
      rw [add_mul,one_mul] at hE
      linarith only [hE,hNew]
    by_cases ha:Je r
    · have hfull:=hA.resolve_right (not_not_intro ha)
      subst m
      have hK' : k-B≤J*B:=by rw [Nat.succ_mul] at hk;omega
      obtain ⟨d,t,hdk,hta,ht,hTp,hTk,hTd,hTe⟩:=ih (k-B) r hK' hr hP hK hBudget
      exact ⟨B+d,t,by omega,hta,ht,hTp,by simpa only [show k-(B+d)=k-B-d by omega] using hTk,
        VZ hSeg hTd,hTe⟩
    · exact ⟨m,r,hmk,ha,hr,hP,hK,hSeg,by linarith only [hBudget,hBig]⟩
lemma TB {n:ℕ} (hn:8≤n){R:ℤ}{s:Square n}
    (hN:2*R+8≤(n:ℤ))
    (hx:|Zb (ZQ n hn).blackKing s|≤R)
    (hy:|Za (ZQ n hn).blackKing s|≤R):Interior s:=by
  rw [abs_le] at hx hy
  unfold Zb at hx
  unfold Za at hy
  change -R≤(s.1.val:ℤ)-((n/2:ℕ):ℤ)∧(s.1.val:ℤ)-((n/2:ℕ):ℤ)≤R at hx
  change -R≤(s.2.val:ℤ)-((n/2+2:ℕ):ℤ)∧(s.2.val:ℤ)-((n/2+2:ℕ):ℤ)≤R at hy
  unfold Interior
  omega
def Opening {n:ℕ} (hn:8≤n) (q:Position n):Prop:=
  Zu q∧q.blackKing=(ZQ n hn).blackKing∧q.whiteKing.2.val≤26
lemma TC {n B J k:ℕ} (hn:8≤n){R:ℤ}
    (hR:0≤R) (hN:2*R+8≤(n:ℤ)) (hk:k≤J*B)
    (hJ:(J:ℤ)*(2*R+2*(B:ℤ)^2)≤R^2)
    {q:Position n} (hq:Opening hn q) (hm:matesWithin (k+1) q):
    ∃ (t:ℕ) (r:Position n),1≤t∧t≤k+1∧r.legal∧Zu r∧
      ZE (k+1-t) r∧Interior r.blackKing∧¬QD r.whiteKing r.blackKing∧
      |Zb (ZQ n hn).blackKing r.blackKing|≤R∧
      |Za (ZQ n hn).blackKing r.blackKing|≤R∧
      (n:ℤ)≤2*(t:ℤ)+2*R+53:=by
  obtain ⟨p,hp,hpend⟩:=hm
  let start:=ZQ n hn
  have hp' : p.blackKing=start.blackKing:=hp.2.1.trans hq.2.1
  have hPair:Zu p:=Vt (q:=q) hq.1 rfl hp
  have hE:Qy start.blackKing p.blackKing+(J:ℤ)*(2*R+2*(B:ℤ)^2)≤R^2:=by
    rw [hp']
    simpa [Qy,Zb,Za] using hJ
  obtain ⟨m,r,hmk,ha,hr,hPair',hm',hSeg,hEnd⟩:=
    TA hR start.blackKing J k p hk hp.1 hPair hpend hE
  obtain ⟨hx,hy⟩:=Xb hR hEnd
  have hi:=TB hn hN hx hy
  have hClose:¬QD r.whiteKing r.blackKing:=fun h=>ha ⟨hi,h⟩
  refine ⟨m+1,r,by omega,by omega,hr,hPair',by simpa only [show k+1-(m+1)=k-m by omega] using hm',
    hi,hClose,hx,hy,?_⟩
  have hw₀:=(abs_le.mp (VY hp).2).2
  have hw₁:=(abs_le.mp hSeg.2.2.2).2
  have hb:=(abs_le.mp hy).1
  have:=hq.2.2
  unfold Za at hw₀
  unfold Za at hw₁ hb
  change -R≤(r.blackKing.2.val:ℤ)-((n/2+2:ℕ):ℤ) at hb
  have hdy:distance r.whiteKing.2.val r.blackKing.2.val≤2:=by
    unfold QD at hClose
    omega
  unfold distance at hdy
  omega
lemma Ql {B:ℕ} (hB:100≤B):8≤B^3:=
  Nat.pow_le_pow_left (show 2≤B by omega) 3
lemma TD {B k:ℕ} (hB:100≤B) (hk:k≤3*B^3)
    {q:Position (B^3)} (hq:Opening (Ql hB) q) (hm:matesWithin (k+1) q):
    ∃ (t:ℕ) (r:Position (B^3)),1≤t∧t≤k+1∧r.legal∧Zu r∧
      ZE (k+1-t) r∧Interior r.blackKing∧¬QD r.whiteKing r.blackKing∧
      |Zb (ZQ (B^3) (Ql hB)).blackKing r.blackKing|≤16*(B:ℤ)^2∧
      |Za (ZQ (B^3) (Ql hB)).blackKing r.blackKing|≤16*(B:ℤ)^2∧
      (B:ℤ)^3≤2*(t:ℤ)+32*(B:ℤ)^2+53:=by
  have hn:8≤B^3:=Ql hB
  have hb:(100:ℤ)≤B:=by exact_mod_cast hB
  have hs:(10000:ℤ)≤(B:ℤ)^2:=by nlinarith only [hb,mul_nonneg (show 0≤(B:ℤ)-100 by omega) (show 0≤(B:ℤ)+100 by omega)]
  have hmarg:2*(16*(B:ℤ)^2)+8≤((B^3:ℕ):ℤ):=by
    push_cast
    have h:=mul_nonneg (show 0≤(B:ℤ)-100 by omega) (sq_nonneg (B:ℤ))
    nlinarith only [h,hs]
  have hbudget:
      ((3*B^2:ℕ):ℤ)*(2*(16*(B:ℤ)^2)+2*(B:ℤ)^2)≤(16*(B:ℤ)^2)^2:=by
    push_cast
    have h:=sq_nonneg ((B:ℤ)^2)
    nlinarith only [h]
  have hk' : k≤(3*B^2)*B:=by rwa [show 3*B^2*B=3*B^3 by ring]
  simpa only [Nat.cast_pow,show 2*(16*(B:ℤ)^2)=32*(B:ℤ)^2 by ring] using
    TC hn (by positivity) hmarg hk' hbudget hq hm
def ZH (h x:ℚ):ℚ:=max 0 (min 1 ((x+h)/(2*h)))
def Jz (h x:ℚ):ℚ:=
  let s:=ZH h x
  s*x+h*s*(1-s)
def ZT (h x y:ℚ):ℚ:=y+Jz h (x-y)
lemma UR (h x:ℚ):
    0≤ZH h x∧ZH h x≤1:=by
  unfold ZH
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
lemma TE {h x s:ℚ} (hh:0 < h) (hs:0≤ s∧s≤1):
    (s-ZH h x)*(x+h-2*h*ZH h x)≤0:=by
  have hp:0 < 2*h:=by positivity
  have he:(x+h)/(2*h)*(2*h)=x+h:=div_mul_cancel₀ _ hp.ne'
  unfold ZH
  by_cases h₀:(x+h)/(2*h)≤0
  · rw [min_eq_right (by linarith),max_eq_left h₀]
    have hz:x+h≤0:=by
      have hn:=mul_nonpos_of_nonpos_of_nonneg h₀ hp.le
      linarith only [hn,he]
    simpa using mul_nonpos_of_nonneg_of_nonpos hs.1 hz
  by_cases h₁:1≤(x+h)/(2*h)
  · rw [min_eq_left h₁,max_eq_right (by norm_num:(0:ℚ)≤1)]
    have hz:0≤x+h-2*h*1:=by
      have hn:=mul_le_mul_of_nonneg_right h₁ hp.le
      linarith only [hn,he]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hz
  · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    rw [mul_comm (2*h),he]
    simp
lemma Vv {h x s:ℚ} (hh:0 < h) (hs:0≤ s∧s≤1):
    s*x+h*s*(1-s)+h*(s-ZH h x)^2≤Jz h x:=by
  have ho:=TE (x:=x) hh hs
  unfold Jz
  dsimp only
  linarith only [ho]
lemma TF {h x:ℚ} (hh:0 < h):
    max 0 x≤Jz h x∧Jz h x≤ max 0 x+h:=by
  have hs:=UR h x
  have h₀:=Vv (x:=x) hh (show (0:ℚ)≤0∧(0:ℚ)≤1 by norm_num)
  have h₁:=Vv (x:=x) hh (show (0:ℚ)≤1∧(1:ℚ)≤1 by norm_num)
  have ha:=mul_nonneg hh.le (sq_nonneg (0-ZH h x))
  have hb:=mul_nonneg hh.le (sq_nonneg (1-ZH h x))
  constructor
  · exact max_le (by linarith only [h₀,ha]) (by linarith only [h₁,hb])
  · let s:=ZH h x
    have ht:s*x≤ max 0 x:=by
      by_cases hx:0≤x
      · rw [max_eq_right hx]
        simpa using mul_le_mul_of_nonneg_right hs.2 hx
      · rw [max_eq_left (by linarith)]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith)
    have hu:h*s*(1-s)≤h:=by
      calc
        _≤h*s*1:=mul_le_mul_of_nonneg_left (by linarith [hs.1]) (mul_nonneg hh.le hs.1)
        _≤h:=by simpa using mul_le_mul_of_nonneg_left hs.2 hh.le
    exact add_le_add ht hu
lemma TG {h x d:ℚ} (hh:0 < h):
    Jz h (x+d)≤Jz h x+ZH h x*d+d^2/(4*h):=by
  let s:=ZH h x
  let t:=ZH h (x+d)
  have ht:=Vv (x:=x) hh (UR h (x+d))
  change t*x+h*t*(1-t)+h*(t-s)^2≤_ at ht
  have hq:0≤h*(t-s-d/(2*h))^2:=mul_nonneg hh.le (sq_nonneg _)
  have hsq:h*(t-s-d/(2*h))^2=h*(t-s)^2-(t-s)*d+d^2/(4*h):=by
    field_simp [hh.ne']
 <;> ring
  rw [hsq] at hq
  change t*(x+d)+h*t*(1-t)≤_
  linarith only [ht,hq]
lemma TH {h x y dx dy:ℚ} (hh:0 < h):
    ZT h (x+dx) (y+dy)≤ZT h x y +
      ZH h (x-y)*dx+(1-ZH h (x-y))*dy+(dx-dy)^2/(4*h):=by
  have h:=TG (x:=x-y) (d:=dx-dy) hh
  have e:x+dx-(y+dy)=x-y+(dx-dy):=by ring
  unfold ZT
  rw [e]
  linarith only [h]
lemma TI {h x y a b:ℚ} (hh:0 < h) (hx:x≤a) (hy:y≤b):
    ZT h x y≤ZT h a b:=by
  let s:=ZH h (x-y)
  have hs:=UR h (x-y)
  have ho:=Vv (x:=a-b) hh hs
  have hp:=mul_nonneg hh.le (sq_nonneg (s-ZH h (a-b)))
  have hx':=mul_le_mul_of_nonneg_left hx hs.1
  have hy':=mul_le_mul_of_nonneg_left hy (show 0≤1-s by linarith [hs.2])
  change s*(a-b)+h*s*(1-s)+h*(s-ZH h (a-b))^2≤_ at ho
  change s*x≤ s*a at hx'
  unfold ZT
  change y+(s*(x-y)+h*s*(1-s))≤_
  linarith only [hp,hx',hy',ho]
lemma TJ (h x y d:ℚ):ZT h (x+d) (y+d)=ZT h x y+d:=by
  unfold ZT
  rw [show x+d-(y+d)=x-y by ring]
  ring
lemma Vw {h x y:ℚ} (hh:0 < h):
    max x y≤ZT h x y∧ZT h x y≤ max x y+h:=by
  have h:=TF (x:=x-y) hh
  have he:y+max 0 (x-y)=max x y:=by
    by_cases hx:y≤x
    · rw [max_eq_right (by linarith),max_eq_left hx];ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
  unfold ZT
  rw [←he]
  constructor <;> linarith only [h.1,h.2]
lemma Yb {h x y:ℚ} (hh:0 < h) (hxy:y+h≤x):
    ZT h x y=x:=by
  have he:1≤(x-y+h)/(2*h):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  unfold ZT Jz ZH
  rw [min_eq_left he,max_eq_right (by norm_num:(0:ℚ)≤1)]
  ring
lemma TK {h x y:ℚ} (hh:0 < h):
    ZT h x y=ZT h y x:=by
  have bound (a b:ℚ):ZT h a b≤ZT h b a:=by
    let s:=ZH h (a-b)
    have hs:=UR h (a-b)
    have ho:=Vv (x:=b-a) hh
      (show 0≤1-s∧1-s≤1 by change 0≤1-ZH h (a-b)∧_;constructor <;> linarith [hs.1,hs.2])
    have hn:0≤h*(1-s-ZH h (b-a))^2:=mul_nonneg hh.le (sq_nonneg _)
    unfold ZT
    change b+(s*(a-b)+h*s*(1-s))≤a+Jz h (b-a)
    linarith only [ho,hn]
  exact le_antisymm (bound x y) (bound y x)
def Qm (a b:ℚ):Prop:=
  0≤a∧0≤b∧a+b≤113/25∧91*a≤51*(a+b)∧91*b≤51*(a+b)
lemma Xd {s a b c d:ℚ} (hs:0≤ s∧s≤1)
    (h₀:Qm a b) (h₁:Qm c d):
    Qm (s*a+(1-s)*c) (s*b+(1-s)*d):=by
  obtain ⟨ha,hb,hSum,hA,hB⟩:=h₀
  obtain ⟨hc,hd,hSum',hC,hD⟩:=h₁
  have hμ:0≤1-s:=by linarith [hs.2]
  exact ⟨add_nonneg (mul_nonneg hs.1 ha) (mul_nonneg hμ hc),
    add_nonneg (mul_nonneg hs.1 hb) (mul_nonneg hμ hd),
    by have:=mul_le_mul_of_nonneg_left hSum hs.1
       have:=mul_le_mul_of_nonneg_left hSum' hμ
       linarith,
    by have:=mul_le_mul_of_nonneg_left hA hs.1
       have:=mul_le_mul_of_nonneg_left hC hμ
       linarith,
    by have:=mul_le_mul_of_nonneg_left hB hs.1
       have:=mul_le_mul_of_nonneg_left hD hμ
       linarith⟩
lemma Ra {a b dx dy B:ℚ} (h:Qm a b)
    (hx:|dx|≤B) (hy:|dy|≤B):|a*dx+b*dy|≤5*B:=by
  obtain ⟨ha,hb,hSum,_,_⟩:=h
  have hB:0≤B:=(abs_nonneg dx).trans hx
  calc
    _≤|a*dx|+|b*dy|:=abs_add_le _ _
    _=a*|dx|+b*|dy|:=by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _≤a*B+b*B:=add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _≤5*B:=by
      have h:=mul_le_mul_of_nonneg_right (show a+b≤5 by linarith) hB
      linarith only [h]
lemma Xe {h B x y dx dy:ℚ} (hh:0 < h)
    (hx:|dx|≤5*B) (hy:|dy|≤5*B):
    ZT h (x+dx) (y+dy)≤ZT h x y +
      (ZH h (x-y)*dx+(1-ZH h (x-y))*dy)+25*B^2/h:=by
  have hd:|dx-dy|≤10*B:=by
    rw [abs_le] at *
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hs:(dx-dy)^2≤(10*B)^2:=by
    rw [abs_le] at hd
    have hp:=mul_nonneg (show 0≤10*B-(dx-dy) by linarith [hd.2])
      (show 0≤10*B+(dx-dy) by linarith [hd.1])
    nlinarith only [hp]
  have he:(dx-dy)^2/(4*h)≤25*B^2/h:=by
    calc
      _≤(10*B)^2/(4*h):=div_le_div_of_nonneg_right hs (by positivity)
      _=_:=by ring
  have hr:=TH (x:=x) (y:=y) (dx:=dx) (dy:=dy) hh
  linarith only [he,hr]
def Qc (h:ℚ) (a b x y:ℚ):ℚ:=
  ZT h (a*x+b*y) (b*x+a*y)
def JA (h a b x y:ℚ):ℚ × ℚ:=
  let s:=ZH h ((a*x+b*y)-(b*x+a*y))
  (s*a+(1-s)*b,s*b+(1-s)*a)
lemma Rb {h a b x y:ℚ} (hs:Qm a b):
    Qm (JA h a b x y).1 (JA h a b x y).2:=by
  exact Xd (UR _ _) hs
    ⟨hs.2.1,hs.1,by linarith [hs.2.2.1],by linarith [hs.2.2.2.2],by linarith [hs.2.2.2.1]⟩
lemma Xf {h B a b x y dx dy:ℚ} (hh:0 < h)
    (hs:Qm a b) (hx:|dx|≤B) (hy:|dy|≤B):
    Qc h a b (x+dx) (y+dy)≤Qc h a b x y +
      ((JA h a b x y).1*dx+(JA h a b x y).2*dy)+25*B^2/h:=by
  have ht:Qm b a:=
    ⟨hs.2.1,hs.1,by linarith [hs.2.2.1],by linarith [hs.2.2.2.2],by linarith [hs.2.2.2.1]⟩
  have hm:=Xe (x:=a*x+b*y) (y:=b*x+a*y) hh
    (Ra hs hx hy) (Ra ht hx hy)
  unfold Qc
  rw [show a*(x+dx)+b*(y+dy)=(a*x+b*y)+(a*dx+b*dy) by ring,
    show b*(x+dx)+a*(y+dy)=(b*x+a*y)+(b*dx+a*dy) by ring]
  unfold JA
  dsimp only
  linarith only [hm]
def Qt (h C x y:ℚ):ℚ:=
  ZT h (Qc h (5/2) 2 x y) (Qc h (5/2) (101/50) x y-C)
def US (h C x y:ℚ):ℚ × ℚ:=
  let p:=JA h (5/2) 2 x y
  let q:=JA h (5/2) (101/50) x y
  let s:=ZH h (Qc h (5/2) 2 x y-(Qc h (5/2) (101/50) x y-C))
  (s*p.1+(1-s)*q.1,s*p.2+(1-s)*q.2)
lemma Yc:Qm (5/2) 2:=by norm_num [Qm]
lemma Yd:Qm (5/2) (101/50):=by norm_num [Qm]
lemma TL (h C x y:ℚ):
    Qm (US h C x y).1 (US h C x y).2:=
  Xd (UR _ _) (Rb Yc)
    (Rb Yd)
lemma TM {h C B x y dx dy:ℚ} (hh:0 < h)
    (hx:|dx|≤B) (hy:|dy|≤B):
    Qt h C (x+dx) (y+dy)≤Qt h C x y +
      (US h C x y).1*dx+(US h C x y).2*dy+50*B^2/h:=by
  let p:=JA h (5/2) 2 x y
  let q:=JA h (5/2) (101/50) x y
  let a:=Qc h (5/2) 2 x y
  let b:=Qc h (5/2) (101/50) x y-C
  let da:=p.1*dx+p.2*dy
  let db:=q.1*dx+q.2*dy
  let E:=25*B^2/h
  have ha:=Xf (x:=x) (y:=y) hh Yc hx hy
  have hb:=Xf (x:=x) (y:=y) hh Yd hx hy
  have ha' : Qc h (5/2) 2 (x+dx) (y+dy)≤a+da+E:=ha
  have hb' : Qc h (5/2) (101/50) (x+dx) (y+dy)-C≤b+db+E:=by
    change _≤_+_+25*B^2/h at hb
    dsimp [b,db,q,E]
    linarith only [hb]
  have hm:=TI hh ha' hb'
  rw [TJ] at hm
  have ht:=Xe (x:=a) (y:=b) hh
    (Ra (Rb (x:=x) (y:=y) (h:=h) Yc) hx hy)
    (Ra (Rb (x:=x) (y:=y) (h:=h) Yd) hx hy)
  change ZT h (a+da) (b+db)≤ZT h a b +
    (ZH h (a-b)*da+(1-ZH h (a-b))*db)+E at ht
  change Qt h C (x+dx) (y+dy)≤ZT h a b+_+_+_
  change Qt h C (x+dx) (y+dy)≤_ at hm
  unfold US
  change _≤_+(ZH h (a-b)*p.1+(1-ZH h (a-b))*q.1)*dx+
      (ZH h (a-b)*p.2+(1-ZH h (a-b))*q.2)*dy+50*B^2/h
  have he:50*B^2/h=E+E:=by dsimp [E];ring
  rw [he]
  dsimp only [da,db] at ht
  linarith only [hm,ht]
lemma Xg {h a b x y:ℚ} (hh:0 < h):
    Qc h a b x y=Qc h a b y x:=by
  unfold Qc
  rw [TK hh (x:=a*x+b*y)]
  rw [show b*x+a*y=a*y+b*x by ring,show a*x+b*y=b*y+a*x by ring]
lemma Ye {h C x y:ℚ} (hh:0 < h):
    Qt h C x y=Qt h C y x:=by
  unfold Qt
  rw [Xg (a:=(5/2:ℚ)) (b:=2) hh,
    Xg (a:=(5/2:ℚ)) (b:=101/50) hh]
lemma Rc {h C x y:ℚ} (hh:0 < h)
    (hx:3*h≤x-y) (hy:h+y/50≤C):
    Qt h C x y=(5/2)*x+2*y:=by
  have h₀:2*x+(5/2)*y+h≤(5/2)*x+2*y:=by linarith
  have h₁:(101/50)*x+(5/2)*y+h≤(5/2)*x+(101/50)*y:=by linarith
  have h₂:(5/2)*x+(101/50)*y-C+h≤(5/2)*x+2*y:=by linarith
  unfold Qt Qc
  rw [Yb hh h₀,Yb hh h₁,Yb hh h₂]
lemma Xh {h C x y:ℚ} (hh:0 < h):
    (5/2)*x+(101/50)*y-C≤Qt h C x y:=by
  unfold Qt Qc
  have hm:=(Vw (x:=(5/2)*x) (y:=y) hh).1
  exact le_trans (sub_le_sub_right ((le_max_left _ _).trans (Vw hh).1) C)
    ((le_max_right _ _).trans (Vw hh).1)
lemma Rd {h C x y R:ℚ} (hh:0 < h)
    (hC:0≤C) (hR:0≤R) (hx:x≤R) (hy:y≤R):
    Qt h C x y≤5*R+2*h:=by
  have hc (a b:ℚ) (ha:0≤a) (hb:0≤b) (hs:a+b≤5):
      Qc h a b x y≤5*R+h:=by
    have h₀:=add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have h₁:=add_le_add (mul_le_mul_of_nonneg_left hx hb) (mul_le_mul_of_nonneg_left hy ha)
    have h₂:=mul_le_mul_of_nonneg_right hs hR
    have hm:max (a*x+b*y) (b*x+a*y)≤5*R:=max_le
      (by linarith only [h₀,h₂]) (by linarith only [h₁,h₂])
    exact (Vw hh).2.trans (by linarith only [hm])
  have h₀:=hc (5/2) 2 (by norm_num) (by norm_num) (by norm_num)
  have h₁:=hc (5/2) (101/50) (by norm_num) (by norm_num) (by norm_num)
  unfold Qt
  have hm:max (Qc h (5/2) 2 x y) (Qc h (5/2) (101/50) x y-C)≤5*R+h:=
    max_le h₀ (by linarith)
  have ht:=(Vw (x:=Qc h (5/2) 2 x y) (y:=Qc h (5/2) (101/50) x y-C) hh).2
  linarith only [ht,hm]
def Qu {n:ℕ} (p:Position n):Prop:=
  1 < p.blackKing.1.val∧p.blackKing.1.val+2 < n∧
  1 < p.blackKing.2.val∧p.blackKing.2.val+2 < n
def QG {n F k m:ℕ} (p r:Position n):Prop:=
  m≤F∧m≤k∧(m=F∨¬Qu r)∧r.legal∧
  Zu r∧ZE (k-m) r∧Interior r.blackKing∧ZW p r m
def Zq {n:ℕ} (o:Square n) (p:Position n):ℚ:=|(Zb o p.blackKing:ℚ)|
def Zk {n:ℕ} (o:Square n) (p:Position n):ℚ:=|(Za o p.blackKing:ℚ)|
def QO {n:ℕ} (o:Square n) (H C:ℚ) (p:Position n):ℚ:=
  Qt H C (Zq o p) (Zk o p)
def Re {n:ℕ} (o:Square n) (B:ℕ) (K:ℚ):Prop:=
  ∀ (k:ℕ) (p:Position n) (a b:ℚ),p.legal→Zu p→ZE k p→
    Interior p.blackKing→Qm a b→
    (B:ℚ) < Zq o p→(B:ℚ) < Zk o p→
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      a*(Zq o r-Zq o p)+b*(Zk o r-Zk o p)
        ≤ (m:ℚ)+K
def Rf {n:ℕ} (o:Square n) (B:ℕ) (K:ℚ):Prop:=
  ∀ (k:ℕ) (p:Position n) (xDominant:Bool),p.legal→Zu p→ZE k p→
    Interior p.blackKing→
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      ((B:ℚ) < (if xDominant then Zq o p else Zk o p)→
      (if xDominant then
        (5/2)*(Zq o r-Zq o p)+2*(Zk o r-Zk o p)
       else (5/2)*(Zk o r-Zk o p)+2*(Zq o r-Zq o p))
        ≤ (m:ℚ)+K)
lemma Xi {x y:ℚ}:abs (|x| - |y|)≤|x-y|:=by
  have h₀:|x|≤|x-y|+|y|:=by simpa only [sub_add_cancel] using (abs_add_le (x-y) y)
  have h₁:|y|≤|x-y|+|x|:=by simpa only [sub_add_cancel,abs_sub_comm y x] using (abs_add_le (y-x) x)
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁]
lemma Vx {n m:ℕ}{p r:Position n} (o:Square n)
    (h:ZW p r m):
    |Zq o r-Zq o p|≤(m:ℚ)∧|Zk o r-Zk o p|≤(m:ℚ):=by
  unfold Zq Zk
  have hx:(Zb o r.blackKing:ℚ)-(Zb o p.blackKing:ℚ) =
      (Zb p.blackKing r.blackKing:ℚ):=by unfold Zb;push_cast;ring
  have hy:(Za o r.blackKing:ℚ)-(Za o p.blackKing:ℚ) =
      (Za p.blackKing r.blackKing:ℚ):=by unfold Za;push_cast;ring
  constructor
  · exact Xi.trans (by rw [hx];exact_mod_cast h.1)
  · exact Xi.trans (by rw [hy];exact_mod_cast h.2.1)
lemma TN {n:ℕ}{p r:Position n} (o:Square n) (H C:ℚ)
    (h:ZW p r 0):QO o H C r=QO o H C p:=by
  obtain ⟨hx,hy⟩:=Vx o h
  rw [abs_le] at hx hy
  have ex:Zq o r=Zq o p:=by push_cast at hx;linarith [hx.1,hx.2]
  have ey:Zk o r=Zk o p:=by push_cast at hy;linarith [hy.1,hy.2]
  simp only [QO,ex,ey]
set_option maxHeartbeats 1400000 in
lemma TO {n B k:ℕ}{K H:ℚ} (o:Square n)
    (hB:0 < B) (hH:0 < H) (hK:0≤K)
    (hSector:Re o B K) (hAxis:Rf o B K)
    {p:Position n} (hl:p.legal) (hp:Zu p) (hk:ZE k p) (hi:Interior p.blackKing):
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      QO o H (H+B) r≤ max (QO o H (H+B) p) (17*H+25*B) +
        (m:ℚ)+(K+50*(B:ℚ)^2/H):=by
  let x:=Zq o p
  let y:=Zk o p
  let S:=QO o H (H+B)
  let D:ℚ:=17*H+25*B
  have hE:0≤50*(B:ℚ)^2/H:=by positivity
  have hpmax:=le_max_left (S p) D
  by_cases hx:(B:ℚ) < x <;> by_cases hy:(B:ℚ) < y
  · let w:=US H (H+B) x y
    obtain ⟨m,r,hr,hRate⟩:=hSector k p w.1 w.2 hl hp hk hi (TL _ _ _ _) hx hy
    have hb:(m:ℚ)≤B:=by exact_mod_cast hr.1
    obtain ⟨hx',hy'⟩:=Vx o hr.2.2.2.2.2.2.2
    have ht:=TM (C:=H+B) (x:=x) (y:=y) hH (hx'.trans hb) (hy'.trans hb)
    have ex:x+(Zq o r-Zq o p)=Zq o r:=by dsimp [x];ring
    have ey:y+(Zk o r-Zk o p)=Zk o r:=by dsimp [y];ring
    rw [ex,ey] at ht
    change S r≤S p+w.1*(Zq o r-x)+w.2*(Zk o r-y)+_ at ht
    change w.1*(Zq o r-x)+w.2*(Zk o r-y)≤_ at hRate
    refine ⟨m,r,hr,?_⟩
    change S r≤ max (S p) D+(m:ℚ)+(K+_)
    linarith only [ht,hRate,hpmax]
  · obtain ⟨m,r,hr,hRate⟩:=hAxis k p true hl hp hk hi
    refine ⟨m,r,hr,?_⟩
    change S r≤ max (S p) D+(m:ℚ)+(K+_)
    have hb:(m:ℚ)≤B:=by exact_mod_cast hr.1
    obtain ⟨hx',hy'⟩:=Vx o hr.2.2.2.2.2.2.2
    rw [abs_le] at hx' hy'
    change -(m:ℚ)≤Zq o r-x∧_ at hx'
    change -(m:ℚ)≤Zk o r-y∧_ at hy'
    by_cases ht:3*H+4*B≤x
    · have he:S p=(5/2)*x+2*y:=Rc hH (by linarith) (by linarith)
      have he' : S r=(5/2)*Zq o r+2*Zk o r:=
        Rc hH (by linarith [hx'.1,hy'.2]) (by linarith [hy'.2])
      simp only [if_true] at hRate
      specialize hRate hx
      change (5/2)*(Zq o r-x)+2*(Zk o r-y)≤_ at hRate
      linarith only [hRate,he,he',hpmax,hE]
    · have hbox:S r≤D:=by
        have h:=Rd (h:=H) (C:=H+B) (R:=3*H+5*B) (x:=Zq o r) (y:=Zk o r) hH
          (by positivity) (by positivity) (by linarith [hx'.2]) (by linarith [hy'.2])
        change S r≤_ at h
        linarith only [h]
      have hM:=le_max_right (S p) D
      have hm:(0:ℚ)≤ m:=by positivity
      linarith only [hbox,hM,hm,hK,hE]
  · obtain ⟨m,r,hr,hRate⟩:=hAxis k p false hl hp hk hi
    refine ⟨m,r,hr,?_⟩
    change S r≤ max (S p) D+(m:ℚ)+(K+_)
    have hb:(m:ℚ)≤B:=by exact_mod_cast hr.1
    obtain ⟨hx',hy'⟩:=Vx o hr.2.2.2.2.2.2.2
    rw [abs_le] at hx' hy'
    change -(m:ℚ)≤Zq o r-x∧_ at hx'
    change -(m:ℚ)≤Zk o r-y∧_ at hy'
    by_cases ht:3*H+4*B≤y
    · have he:S p=(5/2)*y+2*x:=(Ye hH).trans (Rc hH (by linarith) (by linarith))
      have he' : S r=(5/2)*Zk o r+2*Zq o r:=
        (Ye hH).trans (Rc hH (by linarith [hy'.1,hx'.2]) (by linarith [hx'.2]))
      simp only [Bool.false_eq_true,if_false] at hRate
      specialize hRate hy
      change (5/2)*(Zk o r-y)+2*(Zq o r-x)≤_ at hRate
      linarith only [hRate,he,he',hpmax,hE]
    · have hbox:S r≤D:=by
        have h:=Rd (h:=H) (C:=H+B) (R:=3*H+5*B) (x:=Zq o r) (y:=Zk o r) hH
          (by positivity) (by positivity) (by linarith [hx'.2]) (by linarith [hy'.2])
        change S r≤_ at h
        linarith only [h]
      have hM:=le_max_right (S p) D
      have hm:(0:ℚ)≤ m:=by positivity
      linarith only [hbox,hM,hm,hK,hE]
  · obtain ⟨m,r,hr,_⟩:=hAxis k p true hl hp hk hi
    refine ⟨m,r,hr,?_⟩
    change S r≤ max (S p) D+(m:ℚ)+(K+_)
    have hb:(m:ℚ)≤B:=by exact_mod_cast hr.1
    obtain ⟨hx',hy'⟩:=Vx o hr.2.2.2.2.2.2.2
    rw [abs_le] at hx' hy'
    change -(m:ℚ)≤Zq o r-x∧_ at hx'
    change -(m:ℚ)≤Zk o r-y∧_ at hy'
    have hbox:S r≤D:=by
      have h:=Rd (h:=H) (C:=H+B) (R:=3*H+5*B) (x:=Zq o r) (y:=Zk o r) hH
        (by positivity) (by positivity) (by linarith [hx'.2]) (by linarith [hy'.2])
      change S r≤_ at h
      linarith only [h]
    have hM:=le_max_right (S p) D
    have hm:(0:ℚ)≤ m:=by positivity
    linarith only [hbox,hM,hm,hK,hE]
lemma TP {n B:ℕ}{K H:ℚ} (o:Square n)
    (hB:0 < B) (hH:0 < H) (hK:0≤K)
    (hSector:Re o B K) (hAxis:Rf o B K):
    ∀ (J k:ℕ) (p:Position n),k≤J*B→p.legal→Zu p→ZE k p→
      Interior p.blackKing→
      ∃ (m:ℕ) (r:Position n),m≤k∧¬Qu r∧r.legal∧
        Zu r∧ZE (k-m) r∧Interior r.blackKing∧
        QO o H (H+B) r≤ max (QO o H (H+B) p) (17*H+25*B) +
        (m:ℚ)+(J:ℚ)*(K+50*(B:ℚ)^2/H):=by
  let S:=QO o H (H+B)
  let D:ℚ:=17*H+25*B
  let E:ℚ:=K+50*(B:ℚ)^2/H
  have he:0≤E:=by dsimp [E];positivity
  intro J
  induction J with
  | zero=>
    intro k p hK' hl hp hk hi
    have e:k=0:=by simpa using hK'
    subst k
    obtain ⟨m,r,hr,_⟩:=hAxis 0 p true hl hp hk hi
    have e' : m=0:=Nat.eq_zero_of_le_zero hr.2.1
    subst m
    obtain ⟨_,_,hx,hl',hp',hk',hi',hSeg⟩:=hr
    have hT:=hx.resolve_left (by omega)
    refine ⟨0,r,by omega,hT,hl',hp',hk',hi',?_⟩
    change S r≤ max (S p) D+(0:ℕ)+((0:ℕ):ℚ)*E
    rw [show S r=S p from TN o H (H+B) hSeg]
    simpa using le_max_left (S p) D
  | succ J ih=>
    intro k p hJ hl hp hk hi
    obtain ⟨m,r,hr,ht⟩:=TO o hB hH hK hSector hAxis hl hp hk hi
    obtain ⟨hm,hk',hStop,hrl,hrp,hrk,hri,_⟩:=hr
    change S r≤ max (S p) D+(m:ℚ)+E at ht
    by_cases hc:Qu r
    · have hf:=hStop.resolve_right (not_not_intro hc)
      subst m
      have hN:k-B≤J*B:=by rw [Nat.succ_mul] at hJ;omega
      obtain ⟨d,t,hdk,hEnd,htl,htp,htk,hti,ht'⟩:=ih (k-B) r hN hrl hrp hrk hri
      have hb:(0:ℚ)≤B:=by positivity
      have hmax:max (S r) D≤ max (S p) D+(B:ℚ)+E:=
        max_le ht (by have:=le_max_right (S p) D;linarith)
      refine ⟨B+d,t,by omega,hEnd,htl,htp,by simpa only [show k-(B+d)=k-B-d by omega] using htk,hti,?_⟩
      change S t≤ max (S r) D+(d:ℚ)+(J:ℚ)*E at ht'
      change S t≤ max (S p) D+((B+d:ℕ):ℚ)+((J+1:ℕ):ℚ)*E
      push_cast
      linarith only [ht',hmax]
    · refine ⟨m,r,hk',hc,hrl,hrp,hrk,hri,?_⟩
      change S r≤ max (S p) D+(m:ℚ)+((J+1:ℕ):ℚ)*E
      have he' : 0≤(J:ℚ)*E:=by positivity
      push_cast
      linarith only [ht,he']
lemma TQ {n:ℕ} (hn:8≤n){p:Position n}
    (hi:Interior p.blackKing) (hc:¬Qu p):
    (n:ℚ)/2-4≤ max (Zq (ZQ n hn).blackKing p) (Zk (ZQ n hn).blackKing p):=by
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩:=hi
  unfold Qu at hc
  let x:=p.blackKing.1.val
  let y:=p.blackKing.2.val
  change ¬(1 < x∧x+2 < n∧1 < y∧y+2 < n) at hc
  have hCases:x≤1∨n≤x+2∨y≤1∨n≤y+2:=by omega
  have hxL:=neg_le_abs ((x:ℤ)-((n/2:ℕ):ℤ))
  have hxR:=le_abs_self ((x:ℤ)-((n/2:ℕ):ℤ))
  have hyL:=neg_le_abs ((y:ℤ)-((n/2+2:ℕ):ℤ))
  have hyR:=le_abs_self ((y:ℤ)-((n/2+2:ℕ):ℤ))
  have X (h:(n:ℤ)-8≤2*|(x:ℤ)-((n/2:ℕ):ℤ)|):
      (n:ℚ)/2-4≤Zq (ZQ n hn).blackKing p:=by
    have h' : (n:ℚ)-8≤2*|((x:ℤ)-((n/2:ℕ):ℤ):ℚ)|:=by exact_mod_cast h
    change _≤|((show ℤ from (x:ℤ)-((n/2:ℕ):ℤ)):ℚ)|
    simp only [Int.cast_sub,Int.cast_natCast] at h' ⊢
    linarith only [h']
  have Y (h:(n:ℤ)-8≤2*|(y:ℤ)-((n/2+2:ℕ):ℤ)|):
      (n:ℚ)/2-4≤Zk (ZQ n hn).blackKing p:=by
    have h' : (n:ℚ)-8≤2*|((y:ℤ)-((n/2+2:ℕ):ℤ):ℚ)|:=by exact_mod_cast h
    change _≤|((show ℤ from (y:ℤ)-((n/2+2:ℕ):ℤ)):ℚ)|
    simp only [Int.cast_sub,Int.cast_natCast] at h' ⊢
    linarith only [h']
  rcases hCases with h | h | h | h
  · exact (X (by omega)).trans (le_max_left _ _)
  · exact (X (by omega)).trans (le_max_left _ _)
  · exact (Y (by omega)).trans (le_max_right _ _)
  · exact (Y (by omega)).trans (le_max_right _ _)
lemma TR {H C x y:ℚ} (hH:0 < H):
    (5/2)*max x y+(101/50)*min x y-C≤Qt H C x y:=by
  by_cases hx:y≤x
  · rw [max_eq_left hx,min_eq_right hx]
    exact Xh hH
  · have hy:x≤y:=le_of_not_ge hx
    rw [max_eq_right hy,min_eq_left hy,Ye hH]
    exact Xh hH
lemma TS {B k:ℕ} (hB:100≤B){K:ℚ} (hK:0≤K)
    (hk:k≤3*B^3)
    (hSector:Re (ZQ (B^3) (Ql hB)).blackKing B K)
    (hAxis:Rf (ZQ (B^3) (Ql hB)).blackKing B K)
    {p:Position (B^3)} (hl:p.legal) (hp:Zu p) (hm:ZE k p)
    (hi:Interior p.blackKing)
    (hx:Zq (ZQ (B^3) (Ql hB)).blackKing p≤16*(B:ℚ)^2)
    (hy:Zk (ZQ (B^3) (Ql hB)).blackKing p≤16*(B:ℚ)^2):
    ∃ (m:ℕ) (r:Position (B^3)),m≤k∧¬Qu r∧r.legal∧Zu r∧
      ZE (k-m) r∧Interior r.blackKing∧
      let o:=(ZQ (B^3) (Ql hB)).blackKing
      (5/4)*(B:ℚ)^3+(101/50)*min (Zq o r) (Zk o r)
        ≤ (m:ℚ)+(233+3*K)*(B:ℚ)^2+(B:ℚ)+10:=by
  let o:=(ZQ (B^3) (Ql hB)).blackKing
  let H:=(B:ℚ)^2
  have hBN:0 < B:=by omega
  have hBQ:(1:ℚ)≤B:=by exact_mod_cast (show 1≤B by omega)
  have hH:0 < H:=by dsimp [H];exact sq_pos_of_pos (by linarith)
  have hBH:(B:ℚ)≤H:=by
    dsimp [H]
    nlinarith only [mul_nonneg (show (0:ℚ)≤B by positivity) (show 0≤(B:ℚ)-1 by linarith)]
  have hJ:k≤(3*B^2)*B:=by rwa [show 3*B^2*B=3*B^3 by ring]
  obtain ⟨m,r,hmk,hrc,hrl,hrp,hrk,hri,hScore⟩:=
    TP o hBN hH hK hSector hAxis (3*B^2) k p hJ hl hp hm hi
  refine ⟨m,r,hmk,hrc,hrl,hrp,hrk,hri,?_⟩
  dsimp only
  have hStart:=Rd (h:=H) (C:=H+B) (R:=16*H)
    hH (by positivity) (by positivity) hx hy
  have hMax:max (QO o H (H+B) p) (17*H+25*B)≤82*H:=
    max_le (by unfold QO;linarith only [hStart]) (by linarith only [hBH,hH])
  have hFace:=TQ (Ql hB) hri hrc
  have hLower:=TR (C:=H+B) (x:=Zq o r) (y:=Zk o r) hH
  have hP:50*(B:ℚ)^2/H=50:=by change 50*H/H=50;field_simp [hH.ne']
  rw [hP] at hScore
  push_cast at hScore hFace
  unfold QO at hScore
  change _≤_+(233+3*K)*H+(B:ℚ)+10
  change _+_-(H+B)≤Qt H (H+B) (Zq o r) (Zk o r) at hLower
  change max (Qt H (H+B) (Zq o p) (Zk o p)) _≤_ at hMax
  dsimp only [H,o] at *
  linarith only [hFace,hLower,hScore,hMax]
def Xj (cost:ℤ→ℤ→ℤ) (G:Zc→ℤ) (s:Zc) (dx dy:ℤ):Prop:=
  (dx,dy)∈ZY∧0≤ s.x+dx∧
    1 < max |s.k-dx| |s.h-dy|∧Qx s dx dy∧
    ∀ t r,Zr t→Zr r→Qb s t dx dy→Qg t r→
      cost dx dy+G r≤G s
def Xk {n:ℕ} (cost:ℤ→ℤ→ℤ) (G:Zc→ℤ) (p q:Position n):Prop:=
  blackMove p q∧
    ((∀ k,¬ matesWithin k q)∨
      (q.bishop=p.bishop∧∀ r,whiteMove q r→
        cost (Zb p.blackKing q.blackKing) (Za p.blackKing q.blackKing)+G (Zh r)≤G (Zh p)))
lemma TT {n:ℕ}{p q:Position n}{b c:Square n}
    {i j:Fin 2}{cost:ℤ→ℤ→ℤ}{G:Zc→ℤ}{dx dy:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hMove:blackMove p q) (hKeep:q.bishop=p.bishop)
    (hx:Zb p.blackKing q.blackKing=dx) (hy:Za p.blackKing q.blackKing=dy)
    (hCert:Xj cost G (Zh p) dx dy):
    ∀ r,whiteMove q r→
      cost (Zb p.blackKing q.blackKing) (Za p.blackKing q.blackKing)+G (Zh r)≤G (Zh p):=by
  intro r hr
  have hOld:=ZR hij hi hj hB hC
  have hq₀:=(congrFun hKeep i).trans hi
  have hq₁:=(congrFun hKeep j).trans hj
  have hProj:=RM (b:=b) (c:=c) (k:=p.whiteKing)
    hB hC hMove.2.2.1
  have hRebase:Qb (Zh p) (Zh q) dx dy:=by
    rw [hOld]
    rw [hx,hy] at hProj
    by_cases he:Zd p.blackKing q.blackKing%2=0
    · have hc:=Vi he
      rw [ZR hij hq₀ hq₁ (hc.symm.trans hB) (fun e=>hC (hc.trans e)),
          hMove.2.1]
      simpa only [if_pos he] using hProj
    · have hc:=Vj he
      rw [ZR hij.symm hq₁ hq₀ (QX hc hC) (fun e=>hc (hB.trans e.symm)),
          hMove.2.1]
      simpa only [if_neg he] using hProj
  have hOrder:
      (squareColor q.blackKing=squareColor b∧squareColor q.blackKing≠squareColor c)∨
      (squareColor q.blackKing=squareColor c∧squareColor q.blackKing≠squareColor b):=by
    by_cases h:squareColor q.blackKing=squareColor b
    · exact Or.inl ⟨h,fun e=>hC (hB.trans (h.symm.trans e))⟩
    · exact Or.inr ⟨(QX (fun e=>hC (hB.trans e)) (fun e=>h e.symm)).symm,h⟩
  have hValidQ:Zr (Zh q):=by
    rcases hOrder with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rw [ZR hij hq₀ hq₁ h0 h1]
      exact JM hMove.1 hq₀ hq₁
    · rw [ZR hij.symm hq₁ hq₀ h0 h1]
      exact JM hMove.1 hq₁ hq₀
  have hEdit:Qg (Zh q) (Zh r)∧Zr (Zh r):=by
    rcases hOrder with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact UI hr hij hq₀ hq₁ h0 h1
    · exact UI hr hij.symm hq₁ hq₀ h0 h1
  rw [hx,hy]
  exact hCert.2.2.2.2 _ _ hValidQ hEdit.2 hRebase hEdit.1
lemma TU {n:ℕ}{p:Position n}{b c:Square n}
    {i j:Fin 2}{cost:ℤ→ℤ→ℤ}{G:Zc→ℤ}{dx dy:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hLeg:p.legal) (hOther:QY p.blackKing)
    (hCert:Xj cost G (Zh p) dx dy):
    ∃ q,Xk cost G p q:=by
  have hOld:=ZR hij hi hj hB hC
  have hKeepCert:=hCert
  obtain ⟨hDelta,hDepth,hClear,hRay,hRates⟩:=hCert
  rw [hOld] at hDepth hClear hRay
  obtain ⟨q,hMove,hx,hy,hOutcome⟩:=Vl hDelta hLeg hOther hDepth
    hij hi hj hB hC hClear (fun _ hx hy=>Vn hx hy hRay)
  refine ⟨q,hMove,?_⟩
  rcases hOutcome with ⟨k,hk⟩ | hKeep
  · exact Or.inl (fun _=>Ju hMove hk)
  · exact Or.inr ⟨hKeep,TT hij hi hj hB hC hMove hKeep hx hy hKeepCert⟩
def ZS (s:Zc):Zc:={s with x:=6}
lemma Vy {s:Zc} (hx:s.x≤6) (hs:Zr s):
    Zr (ZS s):=by
  obtain ⟨hK,hDist,hNe,hRange,hOverlap⟩:=hs
  exact ⟨by change -(6:ℤ)≤ s.k;omega,hDist,hNe,
    by change -(2*6:ℤ)≤ min (s.a+s.v) (s.b+s.w);omega,hOverlap⟩
lemma Xl {s t:Zc} (h:Qg s t):
    Qg (ZS s) (ZS t):=by
  rcases h with ⟨dx,hdx,dy,hdy,rfl⟩ | ⟨a,ha,rfl,hk⟩ | ⟨v,hv,rfl,hk⟩ |
    ⟨b,hb,rfl,hk⟩ | ⟨w,hw,rfl,hk⟩
  · exact Or.inl ⟨dx,hdx,dy,hdy,rfl⟩
  · exact Or.inr (Or.inl ⟨a,ha,rfl,hk⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v,hv,rfl,hk⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,hb,rfl,hk⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w,hw,rfl,hk⟩)))
lemma Xm {s t:Zc}{dx dy:ℤ} (hd: -1≤dx∧dx≤1)
    (h:Qb s t dx dy):
    Qb (ZS s) (ZS t) dx dy:=by
  refine ⟨?_,h.2⟩
  change 6∈Jn 6 dx
  have he:dx = -1∨dx=0∨dx=1:=by omega
  rcases he with rfl | rfl | rfl <;> decide
lemma Yf {n:ℕ}{p:Position n} (hp:Zu p):
    (Zh p).x=min 6 (p.blackKing.1.val:ℤ):=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq hp
  rw [ZR hij hb hc he hn]
  rfl
lemma Xn {s t:Zc}{dx dy:ℤ}
    (h:Qb s t dx dy):t.x≤6:=by
  have ht:=h.1
  unfold Jn at ht
  split_ifs at ht
  · simp at ht
    omega
  · simp only [List.mem_singleton] at ht
    rw [ht]
    exact min_le_right _ _
lemma Xo {s t:Zc} (h:Qg s t):t.x=s.x:=by
  rcases h with ⟨_,_,_,_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> rfl
def Xp (cost:ℤ→ℤ→ℤ) (G:Zc→ℤ) (s:Zc) (dx dy:ℤ):Bool:=
  ((QZ s dx dy).filter fun t=>t.x == 6).all fun t=>
    if Zr t then (Jo t).all fun r=>
      if Zr r then decide (cost dx dy+G r≤G s) else true
    else true
lemma TV {cost:ℤ→ℤ→ℤ}{G:Zc→ℤ}{s t r:Zc}{dx dy:ℤ}
    (h:Xp cost G (ZS s) dx dy=true)
    (hd: -1≤dx∧dx≤1) (ht:Zr t) (hr:Zr r)
    (hR:Qb s t dx dy) (hW:Qg t r):
    cost dx dy+G (ZS r)≤G (ZS s):=by
  have htX:=Xn hR
  have hrX:r.x≤6:=(Xo hW).trans_le htX
  have hmem:ZS t∈(QZ (ZS s) dx dy).filter (fun t=>t.x == 6):=
    List.mem_filter.mpr ⟨RQ (Xm hd hR),rfl⟩
  have hA:=List.all_eq_true.mp h (ZS t) hmem
  rw [if_pos (Vy htX ht)] at hA
  have hB:=List.all_eq_true.mp hA (ZS r) (RP (Xl hW))
  rw [if_pos (Vy hrX hr)] at hB
  exact of_decide_eq_true hB
def Jg:List Zc:=
  (Zw (-4) 4 1).flatMap fun k=>
  (Zw (-4) 4 1).flatMap fun h=>
  (Zw (-6) 6 2).flatMap fun a=>
  (Zw (-6) 6 2).flatMap fun v=>
  (Zw (-5) 5 2).flatMap fun b=>
  (Zw (-5) 5 2).filterMap fun w=>
    let s:Zc:=⟨6,k,h,a,v,b,w⟩
    if Zr s then some s else none
lemma Xq {s:Zc} (h:s∈QF):
    ZS s∈Jg:=by
  unfold QF at h
  obtain ⟨x,hx,h⟩:=List.mem_flatMap.mp h
  obtain ⟨k,hk,h⟩:=List.mem_flatMap.mp h
  obtain ⟨l,hl,h⟩:=List.mem_flatMap.mp h
  obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
  obtain ⟨v,hv,h⟩:=List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h
  obtain ⟨w,hw,h⟩:=List.mem_filterMap.mp h
  dsimp only at h
  split_ifs at h with hV
  · cases h
    have hxB:x≤6:=by
      unfold Zw at hx
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
      have hi':=List.mem_range.mp hi
      norm_num at hi'
      simp only [zero_add,mul_one]
      change (i:ℤ)≤6
      omega
    unfold Jg
    refine List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr ⟨l,hl,List.mem_flatMap.mpr ⟨a,ha,
      List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr ⟨b,hb,List.mem_filterMap.mpr ⟨w,hw,?_⟩⟩⟩⟩⟩⟩
    have hF:=Vy hxB hV
    exact if_pos hF
def Rg (cost:ℤ→ℤ→ℤ) (G:Zc→ℤ) (s:Zc):Bool:=
  ZY.any (fun (dx,dy)=>
    decide (1 < max |s.k-dx| |s.h-dy|∧Qx s dx dy) &&
      (decide (QE s dx dy) || Xp cost G s dx dy))
def QH (cost:ℤ→ℤ→ℤ) (G:Zc→ℤ) (M:ℤ):Bool:=
  Jg.all fun s=>decide (0≤G s∧G s≤M) && Rg cost G s
lemma Yg {cost:ℤ→ℤ→ℤ}{G:Zc→ℤ}{M:ℤ}{n:ℕ}{p:Position n}
    (h:QH cost G M=true) (hp:Zu p) (hl:p.legal):
    (0≤G (ZS (Zh p))∧G (ZS (Zh p))≤M)∧
      Rg cost G (ZS (Zh p))=true:=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq hp
  have hs:=Xq (UL hij hb hc hl he hn)
  have hh:=List.all_eq_true.mp h _ hs
  exact ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp hh).1,((Bool.and_eq_true _ _).mp hh).2⟩
lemma TW {n:ℕ}{p:Position n}{cost:ℤ→ℤ→ℤ}{G:Zc→ℤ}
    (hl:p.legal) (hp:Zu p) (hi:Interior p.blackKing)
    (h:Rg cost G (ZS (Zh p))=true):
    ∃ q,Xk cost (G ∘ ZS) p q:=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq hp
  obtain ⟨⟨dx,dy⟩,hDelta,hCand⟩:=List.any_eq_true.mp h
  obtain ⟨hPre,hChoice⟩:=(Bool.and_eq_true _ _).mp hCand
  obtain ⟨hClear,hRay⟩:1 < max |(Zh p).k-dx| |(Zh p).h-dy|∧
      Qx (Zh p) dx dy:=of_decide_eq_true hPre
  have hDx:=(Vh hDelta).1
  have hX:0≤(Zh p).x+dx:=by
    rw [Yf hp]
    have:=hi.1
    omega
  have hOther:QY p.blackKing:=hi.2
  rcases (Bool.or_eq_true _ _).mp hChoice with hCap | hRank
  · have hCap' : QE (Zh p) dx dy:=of_decide_eq_true hCap
    have hP:=ZR hij hb hc he hn
    rw [hP] at hX hClear hRay hCap'
    obtain ⟨q,hq,hx,hy,_⟩:=Vl hDelta hl hOther hX hij hb hc he hn hClear
      (fun _ hx' hy'=>Vn hx' hy' hRay)
    refine ⟨q,hq,Or.inl ?_⟩
    intro k
    rcases RS hx hy hq.2.2.1 hCap' with e | e
    · exact Ju hq (e ▸ hb)
    · exact Ju hq (e ▸ hc)
  · exact TU hij hb hc he hn hl hOther
      ⟨hDelta,hX,hClear,hRay,fun _ _ ht hr hR hW=>TV hRank hDx ht hr hR hW⟩
lemma Xr {n:ℕ}{p q r:Position n} (hp:Qu p)
    (hb:blackMove p q) (hw:whiteMove q r):Interior r.blackKing:=by
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩:=hp
  obtain ⟨hx,hy⟩:=hb.2.2.1.2
  have hx':=Zv.mp hx
  have hy':=Zv.mp hy
  rw [hw.2.1]
  unfold Interior
  omega
def JB {n:ℕ} (G:Zc→ℤ) (p:Position n):ℚ:=
  G (ZS (Zh p))
lemma TX {n:ℕ} (cost:ℤ→ℤ→ℤ) (G:Zc→ℤ){M:ℤ}
    (hCheck:QH cost G M=true)
    (rank:Square n→ℚ) (scale:ℚ)
    (hRate:∀ (a d:Square n),kingStep a d→
      scale*(rank d-rank a-1)≤(cost (Zb a d) (Za a d):ℚ)):
    ∀ (B k:ℕ) (p:Position n),p.legal→Zu p→ZE k p→Interior p.blackKing→
      ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
        scale*(rank r.blackKing-rank p.blackKing-(m:ℚ))+JB G r
          ≤ JB G p:=by
  intro B
  induction B with
  | zero=>
    intro k p hl hp hk hi
    exact ⟨0,p,⟨by omega,by omega,Or.inl rfl,hl,hp,by simpa using hk,hi,Um p⟩,by simp⟩
  | succ B ih=>
    intro k p hl hp hk hi
    by_cases hc:Qu p
    · have hr:=(Yg hCheck hp hl).2
      obtain ⟨q,hq⟩:=TW hl hp hi hr
      have hm:matesWithin k q:=by
        rcases hk with hM | ⟨_,hf⟩
        · exact (hM.2 ⟨q,hq.1⟩).elim
        · exact hf q hq.1
      rcases hq.2 with hDraw | ⟨hKeep,hG⟩
      · exact (hDraw k hm).elim
      cases k with
      | zero=>exact hm.elim
      | succ k=>
        obtain ⟨r,hw,hPend⟩:=hm
        have hP:=Vt hp hKeep hw
        have hI:=Xr hc hq.1 hw
        obtain ⟨d,t,ht,hPot⟩:=ih k r hw.1 hP hPend hI
        obtain ⟨hB,hd,hA,htl,htp,htm,hti,hSeg⟩:=ht
        have hSeg₁:ZW p r 1:=
          ⟨(Ul hq.1 hw).1,(Ul hq.1 hw).2,by rw [←hq.1.2.1];exact VY hw⟩
        have hStep:=hRate p.blackKing q.blackKing hq.1.2.2.1
        rw [←hw.2.1] at hStep
        have hGr:
            (cost (Zb p.blackKing q.blackKing) (Za p.blackKing q.blackKing):ℚ)+
            JB G r≤JB G p:=by
          unfold JB
          exact_mod_cast hG r hw
        rw [←hw.2.1] at hGr
        refine ⟨1+d,t,⟨by omega,by omega,?_,htl,htp,?_,hti,VZ hSeg₁ hSeg⟩,?_⟩
        · exact hA.imp (by omega) id
        · simpa only [show k+1-(1+d)=k-d by omega] using htm
        · push_cast
          linarith only [hStep,hGr,hPot]
    · exact ⟨0,p,⟨by omega,by omega,Or.inr hc,hl,hp,by simpa using hk,hi,Um p⟩,by simp⟩
lemma TY {n B k:ℕ}{p:Position n}
    {cost:ℤ→ℤ→ℤ}{G:Zc→ℤ}{M:ℤ} (hCheck:QH cost G M=true)
    (rank:Square n→ℚ){scale:ℚ} (hS:0 < scale)
    (hRate:∀ (a d:Square n),kingStep a d→
      scale*(rank d-rank a-1)≤(cost (Zb a d) (Za a d):ℚ))
    (hl:p.legal) (hp:Zu p) (hk:ZE k p) (hi:Interior p.blackKing):
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      rank r.blackKing-rank p.blackKing≤(m:ℚ)+(M:ℚ)/scale:=by
  obtain ⟨m,r,hr,hP⟩:=TX cost G hCheck rank scale hRate B k p hl hp hk hi
  have hrl:=hr.2.2.2.1
  have hrp:=hr.2.2.2.2.1
  have hUpper:JB G p≤(M:ℚ):=by
    unfold JB
    exact_mod_cast (Yg hCheck hp hl).1.2
  have hLower:0≤JB G r:=by
    unfold JB
    exact_mod_cast (Yg hCheck hrp hrl).1.1
  refine ⟨m,r,hr,?_⟩
  have hDiv:=(le_div_iff₀ hS).mpr
    (show (rank r.blackKing-rank p.blackKing-(m:ℚ))*scale≤(M:ℚ) by linarith only [hP,hUpper,hLower])
  linarith only [hDiv]
def Zy (a b dx dy:ℤ):ℤ:=
  max (a*dx+(182-a)*dy-40) (b*dx+(182-b)*dy-40)
lemma TZ {a b dx dy:ℤ}{w:ℚ} (hm:(a:ℚ)≤w) (hn:w≤(b:ℚ)):
    w*(dx:ℚ)+(182-w)*(dy:ℚ)-40≤(Zy a b dx dy:ℚ):=by
  have hA:=le_max_left (a*dx+(182-a)*dy-40) (b*dx+(182-b)*dy-40)
  have hB:=le_max_right (a*dx+(182-a)*dy-40) (b*dx+(182-b)*dy-40)
  change _≤Zy a b dx dy at hA hB
  have hA' : (a:ℚ)*(dx:ℚ)+(182-(a:ℚ))*(dy:ℚ)-40≤(Zy a b dx dy:ℚ):=by exact_mod_cast hA
  have hB' : (b:ℚ)*(dx:ℚ)+(182-(b:ℚ))*(dy:ℚ)-40≤(Zy a b dx dy:ℚ):=by exact_mod_cast hB
  by_cases h:(dx:ℚ)≤(dy:ℚ)
  · have:=mul_nonpos_of_nonneg_of_nonpos (show 0≤w-a by linarith) (show (dx:ℚ)-dy≤0 by linarith)
    linarith only [this,hA']
  · have:=mul_nonneg (show 0≤b-w by linarith) (show 0≤(dx:ℚ)-dy by linarith)
    linarith only [this,hB']
lemma Xs {n B k:ℕ}{p:Position n}{a b M:ℤ}
    {G:Zc→ℤ} (hCheck:QH (Zy a b) G M=true)
    {u v:ℚ} (hs:Qm u v) (hD:0 < u+v)
    (huv:(a:ℚ)*(u+v)≤182*u∧182*u≤(b:ℚ)*(u+v))
    (hl:p.legal) (hp:Zu p) (hk:ZE k p) (hi:Interior p.blackKing):
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      u*(Zb p.blackKing r.blackKing:ℚ)+v*(Za p.blackKing r.blackKing:ℚ)
        ≤ (m:ℚ)+(M:ℚ)*(u+v)/182:=by
  let D:=u+v
  change 0 < D at hD
  let rank (x:Square n):ℚ:=u*(x.1.val:ℚ)+v*(x.2.val:ℚ)
  let w:=182*u/D
  have hw:w*D=182*u:=div_mul_cancel₀ _ hD.ne'
  have hw' : (182-w)*D=182*v:=by rw [sub_mul,hw];dsimp [D];ring
  have hRate (x y:Square n) (_:kingStep x y):
      (182/D)*(rank y-rank x-1)≤(Zy a b (Zb x y) (Za x y):ℚ):=by
    have hlw:(a:ℚ)≤w:=(le_div_iff₀ hD).mpr huv.1
    have hhw:w≤(b:ℚ):=(div_le_iff₀ hD).mpr huv.2
    have hC:=TZ (dx:=Zb x y) (dy:=Za x y) hlw hhw
    have hM:=mul_le_mul_of_nonneg_right hC hD.le
    have hE:(182/D)*(rank y-rank x-1)*D=182*(rank y-rank x-1):=by
      field_simp [hD.ne']
    apply le_of_mul_le_mul_right ?_ hD
    rw [hE]
    have hm:(w*(Zb x y:ℚ)+(182-w)*(Za x y:ℚ)-40)*D=
        182*(rank y-rank x)-40*D:=by
      calc
        (w*(Zb x y:ℚ)+(182-w)*(Za x y:ℚ)-40)*D =
          (w*D)*(Zb x y:ℚ)+((182-w)*D)*(Za x y:ℚ)-40*D:=by ring
        _=182*(rank y-rank x)-40*D:=by rw [hw,hw'];unfold rank Zb Za;push_cast;ring
    rw [hm] at hM
    have hSum:D≤113/25:=hs.2.2.1
    linarith only [hM,hSum]
  obtain ⟨m,r,hr,hbound⟩:=@TY n B k p _ G M hCheck rank (182/D) (by positivity) hRate hl hp hk hi
  refine ⟨m,r,hr,?_⟩
  have he:(M:ℚ)/(182/D)=(M:ℚ)*D/182:=by field_simp [hD.ne']
  rw [he] at hbound
  have hZ:rank r.blackKing-rank p.blackKing =
      u*(Zb p.blackKing r.blackKing:ℚ)+v*(Za p.blackKing r.blackKing:ℚ):=by
    unfold rank Zb Za
    push_cast
    ring
  rw [hZ] at hbound
  exact hbound
lemma La {n:ℕ}{p q:Position n}{b c:Square n}
    {i j:Fin 2}{cost now:ℤ}{G:Zc→ℤ}{dx dy:ℤ}
    (hij:i≠j) (hi:p.bishop i=some b) (hj:p.bishop j=some c)
    (hB:squareColor p.blackKing=squareColor b)
    (hC:squareColor p.blackKing≠squareColor c)
    (hMove:blackMove p q) (hKeep:q.bishop=p.bishop)
    (hx:Zb p.blackKing q.blackKing=dx) (hy:Za p.blackKing q.blackKing=dy)
    (hCert:∀ t r,Zr t→Zr r→Qb (Zh p) t dx dy→Qg t r→
      cost+G r≤now):
    ∀ r,whiteMove q r→
      cost+G (Zh r)≤now:=by
  intro r hr
  have hOld:=ZR hij hi hj hB hC
  have hq₀:=(congrFun hKeep i).trans hi
  have hq₁:=(congrFun hKeep j).trans hj
  have hProj:=RM (b:=b) (c:=c) (k:=p.whiteKing)
    hB hC hMove.2.2.1
  have hRebase:Qb (Zh p) (Zh q) dx dy:=by
    rw [hOld]
    rw [hx,hy] at hProj
    by_cases he:Zd p.blackKing q.blackKing%2=0
    · have hc:=Vi he
      rw [ZR hij hq₀ hq₁ (hc.symm.trans hB) (fun e=>hC (hc.trans e)),
          hMove.2.1]
      simpa only [if_pos he] using hProj
    · have hc:=Vj he
      rw [ZR hij.symm hq₁ hq₀ (QX hc hC) (fun e=>hc (hB.trans e.symm)),
          hMove.2.1]
      simpa only [if_neg he] using hProj
  have hOrder:
      (squareColor q.blackKing=squareColor b∧squareColor q.blackKing≠squareColor c)∨
      (squareColor q.blackKing=squareColor c∧squareColor q.blackKing≠squareColor b):=by
    by_cases h:squareColor q.blackKing=squareColor b
    · exact Or.inl ⟨h,fun e=>hC (hB.trans (h.symm.trans e))⟩
    · exact Or.inr ⟨(QX (fun e=>hC (hB.trans e)) (fun e=>h e.symm)).symm,h⟩
  have hValidQ:Zr (Zh q):=by
    rcases hOrder with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rw [ZR hij hq₀ hq₁ h0 h1]
      exact JM hMove.1 hq₀ hq₁
    · rw [ZR hij.symm hq₁ hq₀ h0 h1]
      exact JM hMove.1 hq₁ hq₀
  have hEdit:Qg (Zh q) (Zh r)∧Zr (Zh r):=by
    rcases hOrder with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact UI hr hij hq₀ hq₁ h0 h1
    · exact UI hr hij.symm hq₁ hq₀ h0 h1
  exact hCert _ _ hValidQ hEdit.2 hRebase hEdit.1
lemma Lb {L t dy:ℤ} (hL:1≤L) (hd: -1≤dy∧dy≤1):
    |t+dy| - |t|=|Ze L t+dy| - |Ze L t|:=by
  by_cases h:t≤-L
  · rw [QJ (by omega) h,abs_of_nonpos (show t+dy≤0 by omega),
      abs_of_nonpos (show t≤0 by omega),abs_of_nonpos (show -L+dy≤0 by omega),
      abs_of_nonpos (show -L≤0 by omega)]
    ring
  by_cases h' : L≤t
  · rw [QK (by omega) h',abs_of_nonneg (show 0≤t+dy by omega),
      abs_of_nonneg (show 0≤t by omega),abs_of_nonneg (show 0≤L+dy by omega),
      abs_of_nonneg (show 0≤L by omega)]
    ring
  · rw [Qe (by omega: -L≤t) (by omega:t≤L)]
def Rh (l dx dy:ℤ):ℤ:=50*dx+40*(|l+dy| - |l|)-20
def Xt (L:ℤ) (G:ℤ→Zc→ℤ)
    (l:ℤ) (s:Zc) (dx dy:ℤ):Bool:=
  (ZA l L (-dy) L 1).all fun l'=>
    ((QZ s dx dy).filter fun t=>t.x == 6).all fun t=>
      if Zr t then (Jo t).all fun r=>
        if Zr r then decide (Rh l dx dy+G l' r≤G l s) else true
      else true
def Yh (L:ℤ) (G:ℤ→Zc→ℤ) (l:ℤ) (s:Zc):Bool:=
  ZY.any (fun (dx,dy)=>
    decide (1 < max |s.k-dx| |s.h-dy|∧Qx s dx dy) &&
      (decide (QE s dx dy) || Xt L G l s dx dy))
def QP (L M:ℤ) (G:ℤ→Zc→ℤ):Bool:=
  (Zw (-L) L 1).all fun l=>Jg.all fun s=>
    decide (0≤G l s∧G l s≤M) && Yh L G l s
lemma Lc {L level:ℤ}{G:ℤ→Zc→ℤ}{s t r:Zc}{dx dy:ℤ}
    (hL:1≤L) (h:Xt L G (Ze L level) (ZS s) dx dy=true)
    (hdx: -1≤dx∧dx≤1) (hdy: -1≤dy∧dy≤1) (ht:Zr t) (hr:Zr r)
    (hR:Qb s t dx dy) (hW:Qg t r):
    Rh level dx dy + G (Ze L (level+dy)) (ZS r)≤
      G (Ze L level) (ZS s):=by
  have hMem:Ze L (level+dy)∈ZA (Ze L level) L (-dy) L 1:=by
    rw [show level+dy=level-(-dy) by ring]
    exact RL (by omega) (by omega) (by omega) (by omega)
  have htX:=Xn hR
  have hrX:r.x≤6:=(Xo hW).trans_le htX
  have htm:ZS t∈(QZ (ZS s) dx dy).filter (fun t=>t.x == 6):=
    List.mem_filter.mpr ⟨RQ (Xm hdx hR),rfl⟩
  have ha:=List.all_eq_true.mp h _ hMem
  have hb:=List.all_eq_true.mp ha _ htm
  rw [if_pos (Vy htX ht)] at hb
  have hc:=List.all_eq_true.mp hb _ (RP (Xl hW))
  rw [if_pos (Vy hrX hr)] at hc
  unfold Rh at hc ⊢
  rw [Lb hL hdy]
  exact of_decide_eq_true hc
def Un {n:ℕ} (L:ℤ) (G:ℤ→Zc→ℤ) (o:Square n)
    (p:Position n):ℤ:=
  G (Ze L (Za o p.blackKing)) (ZS (Zh p))
lemma Yi {n:ℕ}{L M:ℤ}{G:ℤ→Zc→ℤ} (o:Square n)
    {p:Position n} (hL:1≤L) (h:QP L M G=true)
    (hl:p.legal) (hp:Zu p):
    (0≤Un L G o p∧Un L G o p≤M)∧
    Yh L G (Ze L (Za o p.blackKing)) (ZS (Zh p))=true:=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq hp
  have hs:=Xq (UL hij hb hc hl he hn)
  have hZ:=ZO (show 0≤L by omega) (Za o p.blackKing)
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp h _ (JO hZ.1 hZ.2)) _ hs
  exact ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp hh).1,((Bool.and_eq_true _ _).mp hh).2⟩
lemma Ld {n:ℕ}{L M:ℤ}{G:ℤ→Zc→ℤ} (o:Square n)
    {p:Position n} (hL:1≤L) (h:QP L M G=true)
    (hl:p.legal) (hp:Zu p) (hi:Interior p.blackKing):
    ∃ q,blackMove p q∧
      ((∀ k,¬matesWithin k q)∨
        (q.bishop=p.bishop∧∀ r,whiteMove q r→
          50*Zb p.blackKing r.blackKing+
            40*(|Za o r.blackKing| - |Za o p.blackKing|)-20+
            Un L G o r≤Un L G o p)):=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq hp
  have hRow:=(Yi o hL h hl hp).2
  obtain ⟨⟨dx,dy⟩,hd,hCand⟩:=List.any_eq_true.mp hRow
  obtain ⟨hPre,hChoice⟩:=(Bool.and_eq_true _ _).mp hCand
  obtain ⟨hClear,hRay⟩:1 < max |(Zh p).k-dx| |(Zh p).h-dy|∧
      Qx (Zh p) dx dy:=of_decide_eq_true hPre
  obtain ⟨hDx,hDy,_⟩:=Vh hd
  have hX:0≤(Zh p).x+dx:=by
    rw [Yf hp]
    have:=hi.1
    omega
  have hOther:QY p.blackKing:=hi.2
  have hP:=ZR hij hb hc he hn
  have hClear':=hClear
  rw [hP] at hX hClear' hRay
  obtain ⟨q,hq,hx,hy,hOutcome⟩:=Vl hd hl hOther hX hij hb hc he hn hClear'
    (fun _ hx' hy'=>Vn hx' hy' hRay)
  refine ⟨q,hq,?_⟩
  rcases (Bool.or_eq_true _ _).mp hChoice with hCap | hRank
  · have hCap' : QE (Zh p) dx dy:=of_decide_eq_true hCap
    rw [hP] at hCap'
    exact Or.inl (fun k=>by
      rcases RS hx hy hq.2.2.1 hCap' with e | e
      · exact Ju hq (e ▸ hb)
      · exact Ju hq (e ▸ hc))
  rcases hOutcome with ⟨i,hit⟩ | hKeep
  · exact Or.inl (fun _=>Ju hq hit)
  · refine Or.inr ⟨hKeep,?_⟩
    intro r hr
    have hf:Za o r.blackKing=Za o p.blackKing+dy:=by
      rw [hr.2.1,←hy]
      unfold Za
      ring
    have hQuiet:=La (G:=fun t=>
      G (Ze L (Za o p.blackKing+dy)) (ZS t))
      hij hb hc he hn hq hKeep hx hy
      (fun _ _ ht hr hR hW=>Lc hL hRank hDx hDy ht hr hR hW) r hr
    unfold Un
    rw [hf,hr.2.1,hx]
    exact hQuiet
def Uo (s:Zc):Prop:=
  s.x=6∧(-4≤ s.k∧s.k≤4)∧(-4≤ s.h∧s.h≤4)∧
  Zp 6 s.a∧Zp 6 s.v∧Zp 5 s.b∧Zp 5 s.w
lemma Ri (r z:ℤ) (hr:0≤r):
    -r≤Ze r z∧Ze r z≤r:=by
  unfold Ze
  omega
lemma Le {r z:ℤ} (hr:0≤r) (hp:z%2=r%2):
    Zp r (Ze r z):=by
  have hb:=Ri r z hr
  refine ⟨hb.1,hb.2,?_⟩
  unfold Ze
  omega
lemma Rj {x r d r' st z:ℤ} (hr:0≤r')
    (h:z∈ZA x r d r' st): -r'≤z∧z≤r':=by
  unfold ZA at h
  rw [List.mem_eraseDups] at h
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp h
  exact Ri _ _ hr
lemma JW {x r d r' z:ℤ} (hx:x%2=r%2) (hr:0≤r')
    (hp:(r-d)%2=r'%2) (h:z∈ZA x r d r' 2):Zp r' z:=by
  unfold ZA at h
  rw [List.mem_eraseDups] at h
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp h
  unfold Zw at hq
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hq
  apply Le hr
  split_ifs <;> omega
lemma Rk {s t:Zc}{dx dy:ℤ}
    (hs:Uo s) (ht:t.x=6) (h:Qb s t dx dy):Uo t:=by
  obtain ⟨_,_,_,ha,hv,hb,hw⟩:=hs
  obtain ⟨_,hk,hh,hr⟩:=h
  refine ⟨ht,Rj (by decide) hk,Rj (by decide) hh,?_⟩
  by_cases he:(dx+dy)%2=0
  · rw [if_pos he] at hr
    exact ⟨JW ha.2.2 (by decide) (by omega) hr.1,
      JW hv.2.2 (by decide) (by omega) hr.2.1,
      JW hb.2.2 (by decide) (by omega) hr.2.2.1,
      JW hw.2.2 (by decide) (by omega) hr.2.2.2⟩
  · rw [if_neg he] at hr
    exact ⟨JW hb.2.2 (by decide) (by omega) hr.2.2.1,
      JW hw.2.2 (by decide) (by omega) hr.2.2.2,
      JW ha.2.2 (by decide) (by omega) hr.1,
      JW hv.2.2 (by decide) (by omega) hr.2.1⟩
lemma Rl {t r:Zc} (ht:Uo t) (h:Qg t r):
    Uo r:=by
  obtain ⟨hx,hk,hh,ha,hv,hb,hw⟩:=ht
  rcases h with ⟨dx,_,dy,_,rfl⟩ | ⟨a,haa,rfl,_⟩ | ⟨v,hvv,rfl,_⟩ |
    ⟨b,hbb,rfl,_⟩ | ⟨w,hww,rfl,_⟩
  · exact ⟨hx,Ri _ _ (by decide),Ri _ _ (by decide),ha,hv,hb,hw⟩
  · exact ⟨hx,hk,hh,haa,hv,hb,hw⟩
  · exact ⟨hx,hk,hh,ha,hvv,hb,hw⟩
  · exact ⟨hx,hk,hh,ha,hv,hbb,hw⟩
  · exact ⟨hx,hk,hh,ha,hv,hb,hww⟩
lemma QQ {r z:ℤ} (h:z∈Zw (-r) r 2):Zp r z:=by
  unfold Zw at h
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
  have hi':=List.mem_range.mp hi
  change Zp r (-r+(i:ℤ)*2)
  unfold Zp
  omega
lemma Rm {r z:ℤ} (h:z∈Zw (-r) r 1): -r≤z∧z≤r:=by
  unfold Zw at h
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
  have hi':=List.mem_range.mp hi
  change -r≤-r+(i:ℤ)*1∧ -r+(i:ℤ)*1≤r
  omega
lemma Yj {s:Zc} (hs:s∈Jg):Uo s:=by
  unfold Jg at hs
  obtain ⟨k,hk,hs⟩:=List.mem_flatMap.mp hs
  obtain ⟨h,hh,hs⟩:=List.mem_flatMap.mp hs
  obtain ⟨a,ha,hs⟩:=List.mem_flatMap.mp hs
  obtain ⟨v,hv,hs⟩:=List.mem_flatMap.mp hs
  obtain ⟨b,hb,hs⟩:=List.mem_flatMap.mp hs
  obtain ⟨w,hw,hs⟩:=List.mem_filterMap.mp hs
  dsimp only at hs
  split_ifs at hs
  cases hs
  exact ⟨rfl,Rm hk,Rm hh,QQ ha,
    QQ hv,QQ hb,QQ hw⟩
lemma Vz {t r:Zc} (h:r∈Jo t):Qg t r:=by
  unfold Jo at h
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filterMap] at h
  rcases h with ((((⟨dx,hdx,dy,hdy,he⟩ | ⟨a,ha,he⟩) | ⟨v,hv,he⟩) | ⟨b,hb,he⟩) | ⟨w,hw,he⟩)
  · exact Or.inl ⟨dx,hdx,dy,hdy,he.symm⟩
  · split_ifs at he with hB
    exact Or.inr (Or.inl ⟨a,QQ ha,(Option.some.inj he).symm,hB⟩)
  · split_ifs at he with hB
    exact Or.inr (Or.inr (Or.inl ⟨v,QQ hv,(Option.some.inj he).symm,hB⟩))
  · split_ifs at he with hB
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,QQ hb,(Option.some.inj he).symm,hB⟩)))
  · split_ifs at he with hB
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w,QQ hw,(Option.some.inj he).symm,hB⟩)))
lemma VA {s t:Zc}{dx dy:ℤ}
    (h:t∈QZ s dx dy):Qb s t dx dy:=by
  unfold QZ at h
  dsimp only at h
  obtain ⟨x,hx,h⟩:=List.mem_flatMap.mp h
  obtain ⟨k,hk,h⟩:=List.mem_flatMap.mp h
  obtain ⟨hh,hH,h⟩:=List.mem_flatMap.mp h
  obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
  obtain ⟨v,hv,h⟩:=List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h
  obtain ⟨w,hw,he⟩:=List.mem_map.mp h
  by_cases hp:(dx+dy)%2=0
  · simp only [hp,if_true] at he ha hv hb hw
    subst t
    exact ⟨hx,hk,hH,by simpa [hp] using ⟨ha,hv,hb,hw⟩⟩
  · have hp' : (dx+dy)%2=1:=by omega
    simp only [hp',one_ne_zero,if_false] at he ha hv hb hw
    subst t
    exact ⟨hx,hk,hH,by simpa [hp'] using ⟨ha,hv,hb,hw⟩⟩
def VB {n:ℕ} (o a:Square n):ℤ:=
  50*Zb o a+40*|Za o a|
lemma Xu {n:ℕ} (o a b:Square n):
    VB o b-VB o a =
      50*Zb a b+40*(|Za o b|-|Za o a|):=by
  unfold VB Zb
  ring
lemma Lf {n:ℕ}{L M:ℤ}{G:ℤ→Zc→ℤ} (o:Square n)
    (hL:1≤L) (hCheck:QP L M G=true):
    ∀ (B k:ℕ) (p:Position n),p.legal→Zu p→ZE k p→Interior p.blackKing→
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      VB o r.blackKing-VB o p.blackKing-20*(m:ℤ)+
        Un L G o r≤Un L G o p:=by
  intro B
  induction B with
  | zero=>
    intro k p hl hp hk hi
    exact ⟨0,p,⟨by omega,by omega,Or.inl rfl,hl,hp,by simpa using hk,hi,Um p⟩,by simp⟩
  | succ B ih=>
    intro k p hl hp hk hi
    by_cases hc:Qu p
    · obtain ⟨q,hMove,hq⟩:=Ld o hL hCheck hl hp hi
      have hm:matesWithin k q:=by
        rcases hk with hM | ⟨_,hf⟩
        · exact (hM.2 ⟨q,hMove⟩).elim
        · exact hf q hMove
      rcases hq with hDraw | ⟨hKeep,hG⟩
      · exact (hDraw k hm).elim
      cases k with
      | zero=>exact hm.elim
      | succ k=>
        obtain ⟨r,hw,hPend⟩:=hm
        obtain ⟨d,t,ht,hPot⟩:=ih k r hw.1 (Vt hp hKeep hw) hPend (Xr hc hMove hw)
        obtain ⟨hB,hd,hA,htl,htp,htm,hti,hSeg⟩:=ht
        have hSeg₁:ZW p r 1:=
          ⟨(Ul hMove hw).1,(Ul hMove hw).2,by rw [←hMove.2.1];exact VY hw⟩
        have hStep:=hG r hw
        rw [←Xu o] at hStep
        refine ⟨1+d,t,⟨by omega,by omega,hA.imp (by omega) id,htl,htp,?_,hti,VZ hSeg₁ hSeg⟩,?_⟩
        · simpa only [show k+1-(1+d)=k-d by omega] using htm
        · push_cast
          omega
    · exact ⟨0,p,⟨by omega,by omega,Or.inr hc,hl,hp,by simpa using hk,hi,Um p⟩,by simp⟩
lemma Lg {n B k:ℕ}{L M:ℤ}{G:ℤ→Zc→ℤ} (o:Square n)
    {p:Position n} (hL:1≤L) (hCheck:QP L M G=true)
    (hl:p.legal) (hp:Zu p) (hk:ZE k p) (hi:Interior p.blackKing):
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      (5/2)*(Zb p.blackKing r.blackKing:ℚ)+2*(Zk o r-Zk o p)≤(m:ℚ)+(M:ℚ)/20:=by
  obtain ⟨m,r,hr,hRank⟩:=Lf o hL hCheck B k p hl hp hk hi
  have hUpper:=(Yi o hL hCheck hl hp).1.2
  have hLower:=(Yi o hL hCheck hr.2.2.2.1 hr.2.2.2.2.1).1.1
  rw [Xu] at hRank
  have hI:50*Zb p.blackKing r.blackKing+
      40*(|Za o r.blackKing|-|Za o p.blackKing|)≤20*(m:ℤ)+M:=by omega
  have hR:50*(Zb p.blackKing r.blackKing:ℚ)+
      40*(Zk o r-Zk o p)≤20*(m:ℚ)+M:=by
    unfold Zk
    exact_mod_cast hI
  exact ⟨m,r,hr,by linarith only [hR]⟩
lemma Lh {n:ℕ} (f:Bool) (a:Fin n):
    (1 < (ZB f a).val∧(ZB f a).val+2 < n)↔1 < a.val∧a.val+2 < n:=by
  cases f
  · rfl
  · have:=a.isLt
    simp only [ZB,if_true]
    omega
lemma Li {n:ℕ} (s x y:Bool) (p:Position n):
    Qu (Zj s x y p)↔Qu p:=by
  cases s <;> simp [Qu,Zj,Zm,Lh,and_comm,and_left_comm] <;> tauto
lemma Yk {n:ℕ} (s x y:Bool) (p:Position n):
    Interior (Zj s x y p).blackKing↔Interior p.blackKing:=by
  cases s <;> simp [Interior,Zj,Zm,KZ,and_comm,and_left_comm] <;> tauto
lemma Xv {n B k m:ℕ} (s x y:Bool) (p r:Position n):
    QG (F:=B) (k:=k) (m:=m) (Zj s x y p) (Zj s x y r)↔
    QG (F:=B) (k:=k) (m:=m) p r:=by
  simp only [QG,Li,Jd,JU,JV,
    Yk,Xa]
lemma Xw {c d:ℤ}{B:ℕ}
    (hB:(B:ℚ) < |(c:ℚ)|) (hd:|d|≤(B:ℤ)):
    |((c+d:ℤ):ℚ)|-|(c:ℚ)| = ((if decide (c < 0) then -d else d:ℤ):ℚ):=by
  have hB' : (B:ℤ) < |c|:=by exact_mod_cast hB
  obtain ⟨hL,hR⟩:=abs_le.mp hd
  by_cases hc:c < 0
  · rw [abs_of_neg hc] at hB'
    have hn:c+d < 0:=by omega
    have hc' : (c:ℚ) < 0:=by exact_mod_cast hc
    have hn' : (c:ℚ)+(d:ℚ) < 0:=by exact_mod_cast hn
    simp only [if_pos (decide_eq_true hc),abs_of_neg hc',abs_of_neg hn',Int.cast_add,Int.cast_neg]
    ring
  · rw [abs_of_nonneg (by omega:0≤c)] at hB'
    have hn:0≤c+d:=by omega
    have hc' : 0≤(c:ℚ):=by exact_mod_cast (show 0≤c by omega)
    have hn' : 0≤(c:ℚ)+(d:ℚ):=by exact_mod_cast hn
    simp only [decide_eq_false hc,Bool.false_eq_true,if_false,abs_of_nonneg hc',abs_of_nonneg hn',Int.cast_add]
    ring
lemma Xx {n B:ℕ} (o:Square n) (p r:Position n)
    (h0:(B:ℚ) < Zq o p) (hSeg:ZW p r B):
    Zq o r-Zq o p =
      ((if decide (Zb o p.blackKing < 0) then -Zb p.blackKing r.blackKing
        else Zb p.blackKing r.blackKing:ℤ):ℚ):=by
  have he:Zb o r.blackKing=Zb o p.blackKing+Zb p.blackKing r.blackKing:=by unfold Zb;ring
  unfold Zq
  rw [he]
  exact Xw h0 hSeg.1
lemma Xy {n B:ℕ} (o:Square n) (p r:Position n)
    (h0:(B:ℚ) < Zk o p) (hSeg:ZW p r B):
    Zk o r-Zk o p =
      ((if decide (Za o p.blackKing < 0) then -Za p.blackKing r.blackKing
        else Za p.blackKing r.blackKing:ℤ):ℚ):=by
  have he:Za o r.blackKing=Za o p.blackKing+Za p.blackKing r.blackKing:=by unfold Za;ring
  unfold Zk
  rw [he]
  exact Xw h0 hSeg.2.1
lemma Xz {n B d:ℕ}{p r:Position n} (hd:d≤B)
    (h:ZW p r d):ZW p r B:=by
  have hb:(d:ℤ)≤B:=by exact_mod_cast hd
  exact ⟨h.1.trans hb,h.2.1.trans hb,h.2.2.1.trans hb,h.2.2.2.trans hb⟩
lemma Lj {n B:ℕ}{G:ℤ→Zc→ℤ} (o:Square n)
    {L:ℤ} (hL:1≤L) (h:QP L 200 G=true):
    Rf o B 10:=by
  intro k p direction hl hp hk hi
  let swap:=!direction
  let reflect:=decide ((if swap then Za o p.blackKing else Zb o p.blackKing) < 0)
  let e:=Zm n swap reflect false
  let p':=Zj swap reflect false p
  obtain ⟨m,r',hr,hrate⟩:=
    @Lg n B k L 200 G (e o) p' hL h
      ((Jd swap reflect false p).mpr hl) ((JU swap reflect false p).mpr hp)
      ((JV swap reflect false k p).mpr hk) ((Yk swap reflect false p).mpr hi)
  obtain ⟨r,rfl⟩:=JT swap reflect false r'
  have hr0:=(Xv swap reflect false p r).mp hr
  refine ⟨m,r,hr0,?_⟩
  intro hn
  have hSeg:=Xz hr0.1 hr0.2.2.2.2.2.2.2
  have hΔX:=(Jf swap reflect false p.blackKing r.blackKing).1
  have ho:=(Jf swap reflect false o p.blackKing).2
  have ht:=(Jf swap reflect false o r.blackKing).2
  change Za (e o) p'.blackKing=_ at ho
  change Za (e o) (Zj swap reflect false r).blackKing=_ at ht
  change Zb p'.blackKing (Zj swap reflect false r).blackKing=_ at hΔX
  unfold Zk at hrate
  rw [hΔX,ho,ht] at hrate
  cases direction
  · have hΔ:=Xy o p r (by simpa using hn) hSeg
    simp only [swap,Bool.not_false,if_true,if_false,Bool.false_eq_true,reflect] at hrate
    rw [←hΔ] at hrate
    change (5/2)*(Zk o r-Zk o p)+2*(Zq o r-Zq o p)≤_
    norm_num at hrate
    exact hrate
  · have hΔ:=Xx o p r (by simpa using hn) hSeg
    simp only [swap,Bool.not_true,Bool.false_eq_true,if_false,reflect] at hrate
    rw [←hΔ] at hrate
    change (5/2)*(Zq o r-Zq o p)+2*(Zk o r-Zk o p)≤_
    norm_num at hrate
    exact hrate
def Up (G₀ G₁ G₂:Zc→ℤ):Prop:=
  QH (Zy 91 96) G₀ 222=true∧
  QH (Zy 96 99) G₁ 222=true∧
  QH (Zy 99 102) G₂ 222=true
lemma Lk {n B k:ℕ}{p:Position n}{G₀ G₁ G₂:Zc→ℤ}
    (h:Up G₀ G₁ G₂){a b:ℚ} (hAB:Qm a b) (hle:b≤a)
    (hl:p.legal) (hp:Zu p) (hk:ZE k p) (hi:Interior p.blackKing):
    ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
      a*(Zb p.blackKing r.blackKing:ℚ)+b*(Za p.blackKing r.blackKing:ℚ)≤(m:ℚ)+10:=by
  by_cases hD:0 < a+b
  · have hlo:91*(a+b)≤182*a:=by linarith
    have hhi:182*a≤102*(a+b):=by linarith only [hAB.2.2.2.1]
    have solve {l r:ℤ}{G:Zc→ℤ}
        (ht:QH (Zy l r) G 222=true)
        (hb:(l:ℚ)*(a+b)≤182*a∧182*a≤(r:ℚ)*(a+b)):
        ∃ (m:ℕ) (r:Position n),QG (F:=B) (k:=k) (m:=m) p r∧
          a*(Zb p.blackKing r.blackKing:ℚ)+b*(Za p.blackKing r.blackKing:ℚ)≤(m:ℚ)+10:=by
      obtain ⟨m,r,hr,hrate⟩:=@Xs n B k p l r 222 G ht a b hAB hD hb hl hp hk hi
      have hsum:=hAB.2.2.1
      exact ⟨m,r,hr,by linarith only [hrate,hsum]⟩
    by_cases h1:182*a≤96*(a+b)
    · exact solve h.1 ⟨by simpa using hlo,by simpa using h1⟩
    · by_cases h2:182*a≤99*(a+b)
      · exact solve h.2.1 ⟨by exact_mod_cast (le_of_not_ge h1),by simpa using h2⟩
      · exact solve h.2.2 ⟨by exact_mod_cast (le_of_not_ge h2),by simpa using hhi⟩
  · have ha:a=0:=by linarith [hAB.1,hAB.2.1]
    have hb:b=0:=by linarith [hAB.1,hAB.2.1]
    have hs:Qm 1 1:=by norm_num [Qm]
    obtain ⟨m,r,hr,_⟩:=@Xs n B k p 91 96 222 G₀ h.1 1 1 hs
      (by norm_num) (by norm_num) hl hp hk hi
    exact ⟨m,r,hr,by simpa [ha,hb] using (show (0:ℚ)≤(m:ℚ)+10 by positivity)⟩
lemma Ll {n B:ℕ}{G₀ G₁ G₂:Zc→ℤ}
    (o:Square n) (h:Up G₀ G₁ G₂):Re o B 10:=by
  intro k p a b hl hp hk hi hAB hx hy
  let swap:=decide (a < b)
  let x:=decide ((if swap then Za o p.blackKing else Zb o p.blackKing) < 0)
  let y:=decide ((if swap then Zb o p.blackKing else Za o p.blackKing) < 0)
  let p':=Zj swap x y p
  let A:=if swap then b else a
  let C:=if swap then a else b
  have hs:Qm A C:=by
    by_cases ht:a < b
    · have he:swap=true:=decide_eq_true ht
      simp only [A,C,he,if_true]
      obtain ⟨ha,hb,hs,hu,hv⟩:=hAB
      exact ⟨hb,ha,by linarith,by linarith,by linarith⟩
    · have he:swap=false:=decide_eq_false ht
      simpa only [A,C,he,Bool.false_eq_true,if_false] using hAB
  have hle:C≤A:=by
    by_cases ht:a < b
    · have he:swap=true:=decide_eq_true ht
      simpa only [A,C,he,if_true] using le_of_lt ht
    · have he:swap=false:=decide_eq_false ht
      simpa only [A,C,he,Bool.false_eq_true,if_false] using le_of_not_gt ht
  obtain ⟨m,r',hr,hrate⟩:=@Lk n B k p' G₀ G₁ G₂ h A C hs hle
    ((Jd swap x y p).mpr hl) ((JU swap x y p).mpr hp)
    ((JV swap x y k p).mpr hk) ((Yk swap x y p).mpr hi)
  obtain ⟨r,rfl⟩:=JT swap x y r'
  have hR:=(Xv swap x y p r).mp hr
  refine ⟨m,r,hR,?_⟩
  have hSeg:=Xz hR.1 hR.2.2.2.2.2.2.2
  have hΔX:=Xx o p r hx hSeg
  have hΔY:=Xy o p r hy hSeg
  have hTx:=(Jf swap x y p.blackKing r.blackKing).1
  have hTy:=(Jf swap x y p.blackKing r.blackKing).2
  change Zb p'.blackKing (Zj swap x y r).blackKing=_ at hTx
  change Za p'.blackKing (Zj swap x y r).blackKing=_ at hTy
  rw [hTx,hTy] at hrate
  by_cases ht:a < b
  · have he:swap=true:=decide_eq_true ht
    simp only [A,C,x,y,he,if_true] at hrate
    rw [←hΔX,←hΔY] at hrate
    linarith only [hrate]
  · have he:swap=false:=decide_eq_false ht
    simp only [A,C,x,y,he,Bool.false_eq_true,if_false] at hrate
    rwa [←hΔX,←hΔY] at hrate
lemma Lm {B k:ℕ} (hB:100≤B) (hk:k≤3*B^3)
    {G₀ G₁ G₂:Zc→ℤ}{GA:ℤ→Zc→ℤ}
    {L:ℤ} (hL:1≤L)
    (hSector:Up G₀ G₁ G₂) (hAxis:QP L 200 GA=true)
    {p:Position (B^3)} (hl:p.legal) (hp:Zu p) (hm:ZE k p)
    (hi:Interior p.blackKing)
    (hx:Zq (ZQ (B^3) (Ql hB)).blackKing p≤16*(B:ℚ)^2)
    (hy:Zk (ZQ (B^3) (Ql hB)).blackKing p≤16*(B:ℚ)^2):
    ∃ (m:ℕ) (r:Position (B^3)),m≤k∧¬Qu r∧r.legal∧Zu r∧
      ZE (k-m) r∧Interior r.blackKing∧
      let o:=(ZQ (B^3) (Ql hB)).blackKing
      (5/4)*(B:ℚ)^3+(101/50)*min (Zq o r) (Zk o r)
        ≤ (m:ℚ)+263*(B:ℚ)^2+(B:ℚ)+10:=by
  have hh:=TS hB (show (0:ℚ)≤10 by norm_num) hk
    (Ll _ hSector) (Lj _ hL hAxis)
    hl hp hm hi hx hy
  obtain ⟨m,r,hmk,hc,hrl,hrp,hrk,hri,hrate⟩:=hh
  exact ⟨m,r,hmk,hc,hrl,hrp,hrk,hri,by norm_num at hrate ⊢;exact hrate⟩
lemma Ln {B k:ℕ} (hB:100≤B) (hk:k≤3*B^3)
    {G₀ G₁ G₂:Zc→ℤ}{GA:ℤ→Zc→ℤ}
    {L:ℤ} (hL:1≤L)
    (hSector:Up G₀ G₁ G₂) (hAxis:QP L 200 GA=true)
    {q:Position (B^3)} (hq:Opening (Ql hB) q) (hm:matesWithin (k+1) q):
    ∃ (t m:ℕ) (r:Position (B^3)),1≤t∧t+m≤k+1∧¬Qu r∧
      r.legal∧Zu r∧ZE (k+1-(t+m)) r∧Interior r.blackKing∧
      let o:=(ZQ (B^3) (Ql hB)).blackKing
      (7/4)*(B:ℚ)^3+(101/50)*min (Zq o r) (Zk o r)
        ≤ ((t+m:ℕ):ℚ)+279*(B:ℚ)^2+(B:ℚ)+37:=by
  let o:=(ZQ (B^3) (Ql hB)).blackKing
  obtain ⟨t,p,ht,htk,hl,hp,hPend,hi,_,hx,hy,hTime⟩:=TD hB hk hq hm
  have hk' : k+1-t≤3*B^3:=by omega
  have hx' : Zq o p≤16*(B:ℚ)^2:=by
    unfold Zq o
    exact_mod_cast hx
  have hy' : Zk o p≤16*(B:ℚ)^2:=by
    unfold Zk o
    exact_mod_cast hy
  obtain ⟨m,r,hmt,hc,hrl,hrp,hkr,hri,hI⟩:=
    Lm hB hk' hL hSector hAxis hl hp hPend hi hx' hy'
  have htR:(B:ℚ)^3≤2*(t:ℚ)+32*(B:ℚ)^2+53:=by exact_mod_cast hTime
  refine ⟨t,m,r,ht,by omega,hc,hrl,hrp,?_,hri,?_⟩
  · simpa only [show k+1-(t+m)=k+1-t-m by omega] using hkr
  · push_cast
    dsimp only at hI
    linarith only [hI,htR]
def QR (s:Zc):Zc:=⟨s.x,s.k,-s.h,s.v,s.a,s.w,s.b⟩
def UT (G:Zc→ℤ):Bool:=
  QF.all fun s=>decide (G s≤467→G (QR s)≤467)
def QS (G:Zc→ℤ) (s:Zc):ℤ:=
  if G s≤467 then G s else if G (QR s)≤467 then 0 else 1000000
lemma Lo (G:Zc→ℤ):
    UT (QS G)=true:=by
  apply List.all_eq_true.mpr
  intro s _
  apply decide_eq_true
  have h:QR (QR s)=s:=by cases s;simp [QR]
  unfold QS
  rw [h]
  split_ifs <;> omega
lemma Lp {n:ℕ}{p:Position n} (hp:Zu p):
    Zh (Zj false false true p)=QR (Zh p):=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq hp
  rw [ZR hij ((ZZ false false true p i b).mpr hb)
    ((ZZ false false true p j c).mpr hc)
    ((Vu false false true _ _).mpr he)
    (mt (Vu false false true _ _).mp hn),
    ZR hij hb hc he hn]
  have hy:=p.blackKing.2.isLt
  have hk:=p.whiteKing.2.isLt
  have h₁:=b.2.isLt
  have h₂:=c.2.isLt
  simp [Zj,Zm,ZB,ZC,QR,Zb,Za,Zd,Zf]
  all_goals unfold Ze
  all_goals repeat' first | constructor | omega
lemma Yl {n:ℕ}{p:Position n} (hl:p.legal) (hp:Zu p):
    Zh p∈QF:=by
  obtain ⟨i,j,b,c,hij,hb,hc,he,hn⟩:=Jq hp
  exact UL hij hb hc hl he hn
lemma XA {n:ℕ}{p:Position n}{G:Zc→ℤ}
    (hG:Ja G=true) (hl:p.legal) (hp:Zu p)
    (hx:p.blackKing.1.val=1):G (Zh p)≤467:=
  (PV hG (Yl hl hp) (by rw [Yf hp,hx];decide)).2
def JX {n:ℕ} (G:Zc→ℤ) (p:Position n):ℤ:=
  min (500*(n:ℤ)-8000) (1000*((n:ℤ)-1-p.blackKing.2.val)-10*G (Zh p))
    - p.blackKing.1.val
def Ym {n:ℕ} (G:Zc→ℤ) (k:ℕ) (p:Position n):Prop:=
  p.legal→Zu p→ZE k p→G (Zh p)≤467→
  p.blackKing.1.val+2 < n→n≤2*p.blackKing.2.val+1→
  JX G p≤491*(k:ℤ)
lemma XB {n k:ℕ}{G:Zc→ℤ} (hm:UT G=true)
    (ih:∀ p:Position n,Ym G k p)
    (p:Position n) (hl:p.legal) (hp:Zu p) (hk:ZE k p)
    (hg:G (Zh p)≤467) (hx:p.blackKing.1.val+2 < n)
    (hy:n≤2*p.blackKing.2.val+3):JX G p≤491*(k:ℤ):=by
  by_cases h:n≤2*p.blackKing.2.val+1
  · exact ih p hl hp hk hg hx h
  let r:=Zj false false true p
  have hx' : r.blackKing.1.val=p.blackKing.1.val:=rfl
  have hy' : r.blackKing.2.val=n-1-p.blackKing.2.val:=rfl
  have hg' : G (Zh r)≤467:=by
    rw [show Zh r=_ from Lp hp]
    exact of_decide_eq_true (List.all_eq_true.mp hm _ (Yl hl hp)) hg
  have hb:=ih r ((Jd _ _ _ _).mpr hl) ((JU _ _ _ _).mpr hp)
    ((JV _ _ _ _ _).mpr hk) hg' (by omega) (by omega)
  unfold JX at *
  omega
lemma Lq {n k:ℕ}{G:Zc→ℤ} (hn:5000≤n)
    (hG:Ja G=true) (hm:UT G=true)
    (ih:∀ p:Position n,Ym G k p)
    (p:Position n) (hl:p.legal) (hp:Zu p) (hk:ZE k p)
    (hg:0≤G (Zh p)∧G (Zh p)≤467)
    (hx:p.blackKing.1.val+1 < n) (hy:n≤2*p.blackKing.2.val+3):
    JX G p≤491*(k:ℤ):=by
  by_cases h:p.blackKing.1.val+2 < n
  · exact XB hm ih p hl hp hk hg.2 h hy
  let r:=Zj false true false p
  have hx' : r.blackKing.1.val=n-1-p.blackKing.1.val:=rfl
  have hy' : r.blackKing.2.val=p.blackKing.2.val:=rfl
  have hl' : r.legal:=(Jd _ _ _ _).mpr hl
  have hp' : Zu r:=(JU _ _ _ _).mpr hp
  have hg':=XA hG hl' hp' (by omega)
  have hb:=XB hm ih r hl' hp' ((JV _ _ _ _ _).mpr hk)
    hg' (by omega) (by omega)
  unfold JX at *
  omega
lemma Lr {n:ℕ}{G:Zc→ℤ} (hn:5000≤n)
    (hG:Ja G=true) (hm:UT G=true):
    ∀ k,∀ p:Position n,Ym G k p:=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih=>
    intro p hl hp hk hg hx hy
    obtain ⟨i,j,b,c,hij,hb,hc,he,hne⟩:=Jq hp
    by_cases ho:QY p.blackKing
    · obtain ⟨hno,hs⟩:=PX hG hij hb hc hl he hne ho hg
      obtain ⟨hex,hall⟩:=hk.resolve_left hno
      obtain ⟨q,hq,hdraw | ⟨hkeep,hbound⟩⟩:=hs.resolve_left (fun h=>h hex)
      · exact (hdraw k (hall q hq)).elim
      have hwin:=hall q hq
      cases k with
      | zero=>exact hwin.elim
      | succ k=>
        obtain ⟨r,hw,hr⟩:=hwin
        obtain ⟨hgr,hd⟩:=hbound r hw
        rw [← hw.2.1] at hd
        obtain ⟨hu,hv⟩:=Ul hq hw
        simp only [abs_le,Zb,Za] at hu hv hd
        have hrec:=Lq hn hG hm (ih k (by omega)) r hw.1
          (Vt hp hkeep hw) hr hgr (by omega) (by omega)
        unfold JX at *
        omega
    · have hnonneg:0≤G (Zh p):=by
        rcases VQ hG (Yl hl hp) with h | h <;> omega
      unfold QY at ho
      unfold JX
      omega
lemma XC {n:ℕ} (a:Fin n):
    ∃ f,n≤2*(ZB f a).val+1∧
      ((ZB f a).val=a.val∨(ZB f a).val=n-1-a.val):=by
  by_cases h:n≤2*a.val+1
  · exact ⟨false,h,Or.inl rfl⟩
  · refine ⟨true,?_,Or.inr rfl⟩
    change n≤2*(n-1-a.val)+1
    omega
lemma Ls {n:ℕ} (hn:8≤n) (p:Position n)
    (hi:Interior p.blackKing) (hc:¬Qu p):
    ∃ s x y,let r:=Zj s x y p
             let o:=(ZQ n hn).blackKing
             r.blackKing.1.val=1∧n≤2*r.blackKing.2.val+1∧
             2*(r.blackKing.2.val:ℤ)≤n + 2*min |Zb o p.blackKing| |Za o p.blackKing| + 6:=by
  unfold Interior at hi
  unfold Qu at hc
  by_cases h:p.blackKing.1.val=1∨p.blackKing.1.val+2=n
  · obtain ⟨y,hy,he⟩:=XC p.blackKing.2
    obtain ⟨x,hx⟩:∃ x,(ZB x p.blackKing.1).val=1:=by
      rcases h with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,show n-1-p.blackKing.1.val=1 by omega⟩
    refine ⟨false,x,y,hx,hy,?_⟩
    simp only [Zj,Zm,Equiv.coe_fn_mk,Bool.false_eq_true,↓reduceIte,
      Zb,Za,ZQ,abs_eq_max_neg]
    omega
  · obtain ⟨y,hy,he⟩:=XC p.blackKing.1
    obtain ⟨x,hx⟩:∃ x,(ZB x p.blackKing.2).val=1:=by
      by_cases hh:p.blackKing.2.val=1
      · exact ⟨false,hh⟩
      · exact ⟨true,show n-1-p.blackKing.2.val=1 by omega⟩
    refine ⟨true,x,y,hx,hy,?_⟩
    simp only [Zj,Zm,Equiv.coe_fn_mk,↓reduceIte,
      Zb,Za,ZQ,abs_eq_max_neg]
    omega
lemma Lt {n k:ℕ}{G:Zc→ℤ} (hn:5000≤n)
    (hG:Ja G=true) (hm:UT G=true)
    (p:Position n) (hl:p.legal) (hp:Zu p) (hk:ZE k p)
    (hi:Interior p.blackKing) (hc:¬Qu p):
    let o:=(ZQ n (by omega)).blackKing
    (101/100)*(n:ℚ)≤k+(101/50)*min (Zq o p) (Zk o p)+20:=by
  obtain ⟨s,x,y,hx,hy,hd⟩:=Ls (by omega) p hi hc
  let r:=Zj s x y p
  let o:=(ZQ n (by omega)).blackKing
  change r.blackKing.1.val=1 at hx
  change 2*(r.blackKing.2.val:ℤ)≤n + 2*min |Zb o p.blackKing| |Za o p.blackKing| + 6 at hd
  have hl' : r.legal:=(Jd _ _ _ _).mpr hl
  have hp' : Zu r:=(JU _ _ _ _).mpr hp
  have hg:=XA hG hl' hp' hx
  have hb:=Lr hn hG hm k r hl' hp' ((JV _ _ _ _ _).mpr hk)
    hg (by omega) hy
  have h:500*(n:ℤ)≤491*k+1000*min |Zb o p.blackKing| |Za o p.blackKing|+9000:=by
    unfold JX at hb
    have ha:0≤ min |Zb o p.blackKing| |Za o p.blackKing|:=
      le_min (abs_nonneg _) (abs_nonneg _)
    omega
  have hr:500*(n:ℚ)≤491*k+1000*min (Zq o p) (Zk o p)+9000:=by
    unfold Zq Zk
    exact_mod_cast h
  dsimp only
  change (101/100)*(n:ℚ)≤k+(101/50)*min (Zq o p) (Zk o p)+20
  linarith only [hr,Nat.cast_nonneg (α:=ℚ) k]
set_option maxHeartbeats 800000 in
lemma Lu {B m:ℕ} (hB:100≤B)
    {G₀ G₁ G₂ G:Zc→ℤ}{GA:ℤ→Zc→ℤ}
    {L:ℤ} (hL:1≤L)
    (hs:Up G₀ G₁ G₂) (ha:QP L 200 GA=true)
    (hg:Ja G=true) (hr:UT G=true)
    {q:Position (B^3)} (hq:Opening (Ql hB) q) (hw:matesWithin m q):
    276*B^3≤100*m + 30000*B^2:=by
  cases m with
  | zero=>exact hw.elim
  | succ k=>
    by_cases hk:k≤3*B^3
    · have hn:5000≤B^3:=le_trans (by decide:5000≤100^3) (Nat.pow_le_pow_left hB 3)
      obtain ⟨t,u,p,_,htu,hc,hl,hp,hm,hi,hI⟩:=Ln hB hk hL hs ha hq hw
      have hE:=Lt hn hg hr p hl hp hm hi hc
      dsimp only at hI hE
      have hsum:((t+u:ℕ):ℚ)+↑(k+1-(t+u):ℕ) = ↑(k+1:ℕ):=by
        exact_mod_cast Nat.add_sub_of_le htu
      have hb:(100:ℚ)≤B:=by exact_mod_cast hB
      have he:(B:ℚ)+57≤21*(B:ℚ)^2:=by linarith only [hb,sq_nonneg ((B:ℚ)-1)]
      have h:276*(B:ℚ)^3≤100*↑(k+1:ℕ) + 30000*(B:ℚ)^2:=by
        push_cast at hI hE
        push_cast at hsum ⊢
        linarith only [hI,hE,hsum,he]
      exact_mod_cast h
    · omega
end OMA.S_oeis_a225557.Work
namespace OMA.S_oeis_a225557.Work.Parallel
def tile (width count word:ℕ):ℕ:=
  ((2^(width*count)-1)/(2^width-1))*word
lemma Lv {w:ℕ} (hw:0 < w) (n a:ℕ):
    tile w (n+1) a=2^w * tile w n a + a:=by
  have hp:1 < 2^w:=Nat.one_lt_two_pow hw.ne'
  have hq (k:ℕ):(2^w-1)*((2^(w*k)-1)/(2^w-1))=2^(w*k)-1:=by
    rw [pow_mul]
    exact Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow (2^w) 1 k)
  have h:(2^(w*(n+1))-1)/(2^w-1)=2^w*((2^(w*n)-1)/(2^w-1))+1:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^w-1 by omega)
    rw [hq,Nat.mul_add (2^w-1),Nat.mul_one,mul_left_comm (2^w-1),hq,Nat.mul_succ,pow_add,mul_comm (2^(w*n)),Nat.mul_sub,Nat.mul_one]
    have hn:1≤2^(w*n):=Nat.one_le_pow _ _ (by decide)
    have:=Nat.mul_le_mul_left (2^w) hn
    omega
  unfold tile
  rw [h]
  ring
lemma Rn {w a n i:ℕ} (hw:0 < w) (ha:a < 2^w) (hi:i < w*n):
    (tile w n a).testBit i=a.testBit (i%w):=by
  induction n generalizing i with
  | zero=>simp at hi
  | succ n ih=>
    rw [Lv hw,Nat.testBit_two_pow_mul_add _ ha]
    split
    · next h=>rw [Nat.mod_eq_of_lt h]
    · next h=>
      rw [Nat.mul_succ] at hi
      rw [ih (i:=i-w) (by omega),Nat.mod_eq_sub_mod (show w≤ i by omega)]
def size:ℕ:=194481
def stripe (stride radix digit:ℕ):ℕ:=
  tile (stride*radix) (size/(stride*radix)) ((2^stride-1) <<< (stride*digit))
lemma Ro {u r d i:ℕ} (hu:0 < u) (hr:0 < r)
    (hd:d < r) (hi:i < u*r*(size/(u*r))):
    (stripe u r d).testBit i=true↔i/u%r=d:=by
  have hw:(2^u-1) <<< (u*d) < 2^(u*r):=by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide:0 < 2)
      (Nat.mul_le_mul_left u (show d+1≤r by omega)))
    rw [Nat.mul_succ,pow_add,Nat.shiftLeft_eq,mul_comm (2^u-1)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  unfold stripe
  rw [Rn (by positivity) hw hi,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  have he:i%(u*r)/u=i/u%r:=by
    rw [Nat.mod_mul_right_div_self]
  rw [← he,eq_comm (a:=_ / u),le_antisymm_iff,
    Nat.le_div_iff_mul_le hu,Nat.div_le_iff_le_mul_add_pred hu]
  rw [mul_comm d u]
  omega
def index (s:Zc):ℕ:=
  21609*(s.k+4).toNat + 2401*(s.h+4).toNat +
  343*((s.a+6).toNat/2) + 49*((s.v+6).toNat/2) +
  7*((s.b+5).toNat/2) + (s.w+5).toNat/2
def Box (s:Zc):Prop:=
  (-4≤ s.k∧s.k≤4)∧(-4≤ s.h∧s.h≤4)∧
  Zp 6 s.a∧Zp 6 s.v∧Zp 5 s.b∧Zp 5 s.w
lemma Uq {s:Zc} (hs:Box s):index s < size:=by
  unfold Box Zp at hs
  unfold index size
  omega
def hit (s:Zc) (m:ℕ):=m.testBit (index s)=true
lemma UU {u r i d p:ℕ} (hu:0 < u) (hr:0 < r)
    (hs:u*r*(size/(u*r))=size) (hi:i < size) (hd:d < r)
    (hl:u*p≤ i) (hh:i < u*(p+1)):
    (stripe u r d).testBit i=true↔p % r=d:=by
  rw [Ro hu hr hd (by rwa [hs]),Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [mul_comm])]
lemma Lw {s:Zc} (hs:Box s){d:ℕ} (hd:d < 9):
    hit s (stripe 21609 9 d)↔s.k=1*(d:ℤ)-4:=by
  have hi:=Uq hs
  unfold Box Zp at hs
  unfold hit
  rw [UU (p:=(s.k+4).toNat) (by decide) (by decide) (by decide) hi hd
    (by unfold index;omega) (by unfold index;omega)]
  omega
lemma Lx {s:Zc} (hs:Box s){d:ℕ} (hd:d < 9):
    hit s (stripe 2401 9 d)↔s.h=1*(d:ℤ)-4:=by
  have hi:=Uq hs
  unfold Box Zp at hs
  unfold hit
  rw [UU (p:=9*((s.k+4).toNat)+(s.h+4).toNat) (by decide) (by decide) (by decide) hi hd
    (by unfold index;omega) (by unfold index;omega)]
  omega
lemma Ly {s:Zc} (hs:Box s){d:ℕ} (hd:d < 7):
    hit s (stripe 343 7 d)↔s.a=2*(d:ℤ)-6:=by
  have hi:=Uq hs
  unfold Box Zp at hs
  unfold hit
  rw [UU (p:=7*(9*((s.k+4).toNat)+(s.h+4).toNat)+((s.a+6).toNat/2)) (by decide) (by decide) (by decide) hi hd
    (by unfold index;omega) (by unfold index;omega)]
  omega
lemma Lz {s:Zc} (hs:Box s){d:ℕ} (hd:d < 7):
    hit s (stripe 49 7 d)↔s.v=2*(d:ℤ)-6:=by
  have hi:=Uq hs
  unfold Box Zp at hs
  unfold hit
  rw [UU (p:=7*(7*(9*((s.k+4).toNat)+(s.h+4).toNat)+((s.a+6).toNat/2))+((s.v+6).toNat/2)) (by decide) (by decide) (by decide) hi hd
    (by unfold index;omega) (by unfold index;omega)]
  omega
lemma XD {s:Zc} (hs:Box s){d:ℕ} (hd:d < 7):
    hit s (stripe 7 7 d)↔s.b=2*(d:ℤ)-5:=by
  have hi:=Uq hs
  unfold Box Zp at hs
  unfold hit
  rw [UU (p:=7*(7*(7*(9*((s.k+4).toNat)+(s.h+4).toNat)+((s.a+6).toNat/2))+((s.v+6).toNat/2))+((s.b+5).toNat/2)) (by decide) (by decide) (by decide) hi hd
    (by unfold index;omega) (by unfold index;omega)]
  omega
lemma XE {s:Zc} (hs:Box s){d:ℕ} (hd:d < 7):
    hit s (stripe 1 7 d)↔s.w=2*(d:ℤ)-5:=by
  have hi:=Uq hs
  unfold Box Zp at hs
  unfold hit
  rw [UU (p:=7*(7*(7*(7*(9*((s.k+4).toNat)+(s.h+4).toNat)+((s.a+6).toNat/2))+((s.v+6).toNat/2))+((s.b+5).toNat/2))+((s.w+5).toNat/2)) (by decide) (by decide) (by decide) hi hd
    (by unfold index;omega) (by unfold index;omega)]
  omega
def full:ℕ:=2^size-1
lemma Rp {s:Zc} (hs:Box s):hit s full:=by
  simpa only [hit,full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using Uq hs
lemma Qd {s:Zc}{a b:ℕ}:hit s (a ||| b)↔hit s a∨hit s b:=by
  simp [hit]
lemma ZP {s:Zc}{a b:ℕ}:hit s (a &&& b)↔hit s a∧hit s b:=by
  simp [hit]
lemma QT {s:Zc} (hs:Box s){a:ℕ}:hit s (full ^^^ a)↔¬ hit s a:=by
  have hf:=Rp hs
  unfold hit at *
  simp [hf]
def JY (u r c p:ℕ) (x:ℤ):ℕ:=
  let d:=(x+c).toNat/p
  if d < r∧x=(p:ℤ)*d-c then stripe u r d else 0
lemma UV {u r c p:ℕ}{s:Zc}{z:ℤ}
    (hp:0 < p) (h:∀ d < r,hit s (stripe u r d)↔z=(p:ℤ)*d-c)
    (hz:∃ d:ℕ,d < r∧z=(p:ℤ)*d-c) (x:ℤ):
    hit s (JY u r c p x)↔z=x:=by
  unfold JY
  dsimp only
  split
  · next he=>rw [h _ he.1];exact ⟨fun t=>t.trans he.2.symm,fun t=>t.trans he.2⟩
  · next he=>
    suffices z≠x by simp [hit,this]
    rintro rfl
    obtain ⟨d,hd,hz⟩:=hz
    apply he
    have hq:(z+c).toNat=p*d:=by omega
    rw [hq,Nat.mul_div_cancel_left _ hp]
    exact ⟨hd,hz⟩
def JC:=JY 21609 9 4 1
lemma UW {s:Zc} (hs:Box s) (x:ℤ):hit s (JC x)↔s.k=x:=by
  refine UV (by decide) (fun d hd=>Lw hs hd) ⟨(s.k+4).toNat/1,?_⟩ x
  unfold Box Zp at hs
  norm_num <;> omega
def Jr:=JY 2401 9 4 1
lemma VC {s:Zc} (hs:Box s) (x:ℤ):hit s (Jr x)↔s.h=x:=by
  refine UV (by decide) (fun d hd=>Lx hs hd) ⟨(s.h+4).toNat/1,?_⟩ x
  unfold Box Zp at hs
  norm_num <;> omega
def JZ:=JY 343 7 6 2
lemma Jh {s:Zc} (hs:Box s) (x:ℤ):hit s (JZ x)↔s.a=x:=by
  refine UV (by decide) (fun d hd=>Ly hs hd) ⟨(s.a+6).toNat/2,?_⟩ x
  unfold Box Zp at hs
  norm_num <;> omega
def Ua:=JY 49 7 6 2
lemma Ji {s:Zc} (hs:Box s) (x:ℤ):hit s (Ua x)↔s.v=x:=by
  refine UV (by decide) (fun d hd=>Lz hs hd) ⟨(s.v+6).toNat/2,?_⟩ x
  unfold Box Zp at hs
  norm_num <;> omega
def Ur:=JY 7 7 5 2
lemma Ub {s:Zc} (hs:Box s) (x:ℤ):hit s (Ur x)↔s.b=x:=by
  refine UV (by decide) (fun d hd=>XD hs hd) ⟨(s.b+5).toNat/2,?_⟩ x
  unfold Box Zp at hs
  norm_num <;> omega
def Us:=JY 1 7 5 2
lemma Uc {s:Zc} (hs:Box s) (x:ℤ):hit s (Us x)↔s.w=x:=by
  refine UV (by decide) (fun d hd=>XE hs hd) ⟨(s.w+5).toNat/2,?_⟩ x
  unfold Box Zp at hs
  norm_num <;> omega
def select (c:ℤ→ℕ) (u:ℤ) (f:ℤ→ℕ):ℕ:=
  ((Zw (-u) u 1).map fun v=>c v &&& f v).foldr Nat.lor 0
lemma XF (s:Zc) (l:List ℕ):
    hit s (l.foldr Nat.lor 0)↔∃ a∈l,hit s a:=by
  induction l with
  | nil=>simp [hit]
  | cons a l ih=>
    change hit s (a ||| l.foldr Nat.lor 0)↔_
    rw [Qd,ih]
    simp
lemma JD {s:Zc}{c:ℤ→ℕ}{u z:ℤ}
    (hc:∀ i,hit s (c i)↔z=i) (hz: -u≤z∧z≤u) (f:ℤ→ℕ):
    hit s (select c u f)↔hit s (f z):=by
  unfold select
  rw [XF]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hi,hf⟩:=ZP.mp h
    rwa [(hc i).mp hi]
  · intro h
    exact ⟨_,List.mem_map.mpr ⟨z,JO hz.1 hz.2,rfl⟩,
      ZP.mpr ⟨(hc z).mpr rfl,h⟩⟩
def Rq (f:ℤ→ℤ→ℕ):ℕ:=
  select JC 4 fun k=>select Jr 4 (f k)
lemma XG {s:Zc} (hs:Box s) (f:ℤ→ℤ→ℕ):
    hit s (Rq f)↔hit s (f s.k s.h):=by
  unfold Rq
  rw [JD (UW hs) hs.1,JD (VC hs) hs.2.1]
def flag (p:Prop) [Decidable p]:ℕ:=if p then full else 0
lemma XH {s:Zc} (hs:Box s) (p:Prop) [Decidable p]:
    hit s (flag p)↔p:=by
  by_cases h:p
  · simp [flag,h,Rp hs]
  · simp [flag,h,hit]
def Rr (a b:ℤ→ℕ) (r:ℤ):ℕ:=
  Rq fun k h=>
    if max |k| |h| < 4∧|k+h| < r∧|k-h| < r then a (k+h) &&& b (k-h)
    else 0
lemma UX {s:Zc} (hs:Box s){a b:ℤ→ℕ}{u v:ℤ}
    (ha:∀ i,hit s (a i)↔u=i) (hb:∀ i,hit s (b i)↔v=i) (r:ℤ):
    hit s (Rr a b r)↔
      max |s.k| |s.h| < 4∧|u| < r∧|v| < r∧u=s.k+s.h∧v=s.k-s.h:=by
  unfold Rr
  rw [XG hs]
  split
  · rw [ZP,ha,hb]
    constructor
    · rintro ⟨rfl,rfl⟩;exact ⟨by tauto,by tauto,by tauto,rfl,rfl⟩
    · tauto
  · simp only [hit,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨h,h₁,h₂,rfl,rfl⟩
    tauto
def Ut:=(JZ 0 &&& Ua 0) ||| Rr JZ Ua 6
def Uu:=Rr Ur Us 5
def Rs (x y:ℤ):ℕ:=
  (JC (x-1) ||| JC x ||| JC (x+1)) &&&
  (Jr (y-1) ||| Jr y ||| Jr (y+1))
lemma XI {s:Zc} (hs:Box s) (x y:ℤ):
    hit s (Rs x y)↔max |s.k-x| |s.h-y|≤1:=by
  simp only [Rs,ZP,Qd,UW hs,VC hs,abs_eq_max_neg]
  omega
def Rt:ℕ:=full ^^^ (Rs 0 0 ||| Ut ||| Uu)
lemma LA {s:Zc} (hs:Box s) (hx:s.x=6):
    hit s Rt↔Zr s:=by
  simp only [Rt,QT hs,Qd,Ut,Uu,ZP,
    XI hs,sub_zero,Jh hs,Ji hs,UX hs (Jh hs) (Ji hs),
    UX hs (Ub hs) (Uc hs)]
  unfold Box Zp at hs
  have hmax:max |s.k| |s.h|≤4:=by simp only [abs_eq_max_neg];omega
  unfold Zr Vm
  omega
def padded:ℕ:=stripe 7 7 6 ||| stripe 1 7 6
lemma LB {s:Zc} (hs:Box s):¬hit s padded:=by
  rw [padded,Qd,XD hs (by decide),XE hs (by decide)]
  unfold Box Zp at hs
  omega
def active:=Rt &&& (full ^^^ padded)
lemma Ru {s:Zc} (hs:Box s) (hx:s.x=6):
    hit s active↔Zr s:=by
  rw [active,ZP,QT hs,LA hs hx,and_iff_left (LB hs)]
def UY (stride lo hi m:ℕ):ℕ:=
  ((full ^^^ lo) &&& (m <<< stride)) ||| ((full ^^^ hi) &&& (m >>> stride))
lemma Rv {s t:Zc}{d l h m:ℕ} (hs:Box s)
    (step:(index t+d=index s∧¬hit s l)∨(index s+d=index t∧¬hit s h))
    (hm:hit t m):hit s (UY d l h m):=by
  rw [UY,Qd,ZP,ZP,QT hs,QT hs]
  unfold hit at *
  rcases step with ⟨he,hb⟩|⟨he,hb⟩
  · left
    refine ⟨hb,?_⟩
    rwa [Nat.testBit_shiftLeft,←he,Nat.add_sub_cancel,decide_eq_true (by omega:index t+d≥d),
      Bool.true_and]
  · right
    exact ⟨hb,by rwa [Nat.testBit_shiftRight,add_comm,he]⟩
def spread (stride lo hi stop seed:ℕ):ℕ→ℕ
  | 0=>seed
  | n+1=>seed ||| ((full ^^^ stop) &&& UY stride lo hi (spread stride lo hi stop seed n))
def Qv (a b z:ℤ):Prop:=
  (a≤z∧z≤b∨b≤z∧z≤a)∧z%2=a%2
lemma LC {p:ℤ→Zc}{a b:ℤ}{d l h stop seed:ℕ}
    (hb:b%2=a%2)
    (hbox:∀ z,Qv a b z→Box (p z))
    (hstep:∀ z w,Qv a b z→Qv a b w→w=z+2→
      index (p z)+d=index (p w)∧¬hit (p z) h∧¬hit (p w) l)
    (hstop:∀ z,Qv a b z→z≠b→¬hit (p z) stop)
    (hm:hit (p b) seed) (n:ℕ):
    ∀ z,Qv a b z→-2*(n:ℤ)≤b-z→b-z≤2*(n:ℤ)→
      hit (p z) (spread d l h stop seed n):=by
  induction n with
  | zero=>
    intro z _ hl hu
    rwa [show z=b by omega,spread]
  | succ n ih=>
    intro z hz hl hu
    rw [spread,Qd,ZP,QT (hbox z hz)]
    by_cases he:z=b
    · exact Or.inl (he.symm ▸ hm)
    refine Or.inr ⟨hstop z hz he,?_⟩
    by_cases hd:z < b
    · have hw:Qv a b (z+2):=by unfold Qv at *;omega
      have h:=hstep z (z+2) hz hw rfl
      exact Rv (hbox z hz) (Or.inr ⟨h.1,h.2.1⟩)
        (ih (z+2) hw (by unfold Qv at *;omega) (by omega))
    · have hw:Qv a b (z-2):=by unfold Qv at *;omega
      have h:=hstep (z-2) z hw hz (by omega)
      exact Rv (hbox z hz) (Or.inl ⟨h.1,h.2.2⟩)
        (ih (z-2) hw (by omega) (by unfold Qv at *;omega))
lemma Yn {r a b z:ℤ} (ha:Zp r a) (hb:Zp r b) (hz:Qv a b z):
    Zp r z:=by
  unfold Zp at ha hb ⊢;unfold Qv at hz
  omega
lemma LD {s:Zc}{r a b f z:ℤ}{uv:Bool}
    (h:|f| = r∨¬Qo s f a b uv) (hz:Qv a b z)
    (ha:z≠a) (hb:z≠b) (hf:|f| < r)
    (block:(f=0∧z=0)∨(max |s.k| |s.h| < 4∧
      (if uv then s.k+s.h else s.k-s.h)=f∧
      (if uv then s.k-s.h else s.k+s.h)=z)):False:=by
  apply h.resolve_left (ne_of_lt hf)
  have hneg:(z-a)*(z-b) < 0:=by
    unfold Qv at hz
    rcases hz.1 with h|h
    · exact mul_neg_of_pos_of_neg (by omega) (by omega)
    · exact mul_neg_of_neg_of_pos (by omega) (by omega)
  rcases block with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩
  · exact Or.inl ⟨h₁,by simpa [h₂] using hneg⟩
  · exact Or.inr ⟨by omega,by omega,h₂,by rwa [h₃]⟩
lemma LF {s:Zc} (hs:Box s) (hv:hit s active):
    ¬hit s Ut∧¬hit s Uu:=by
  rw [active,ZP,Rt,QT hs,Qd,Qd] at hv
  exact ⟨fun h=>hv.1 (Or.inl (Or.inr h)),fun h=>hv.1 (Or.inr h)⟩
def slide (stride:ℕ) (mask:ℤ→ℕ) (r:ℤ) (stop m:ℕ):ℕ:=
  spread stride (mask (-r)) (mask r) stop m 6
lemma Rw {s:Zc}{p:ℤ→Zc}{a b f r:ℤ}{uv:Bool}
    {stride stop m:ℕ}{mask:ℤ→ℕ}
    (hr:0 < r∧r≤6) (ha:Zp r a) (hb:Zp r b)
    (h:|f| = r∨¬Qo s f a b uv)
    (hbox:∀ z,Zp r z→Box (p z))
    (hbit:∀ z,Box (p z)→∀ i,hit (p z) (mask i)↔z=i)
    (hinc:∀ z,Zp r z→index (p z)+stride=index (p (z+2)))
    (hstart:¬ hit (p a) stop)
    (hstop:∀ z,Box (p z)→hit (p z) stop→
      |f| < r∧((f=0∧z=0)∨(max |s.k| |s.h| < 4∧
      (if uv then s.k+s.h else s.k-s.h)=f∧
      (if uv then s.k-s.h else s.k+s.h)=z)))
    (hm:hit (p b) m):hit (p a) (slide stride mask r stop m):=by
  have hbox' : ∀ z,Qv a b z→Box (p z):=
    fun z hz=>hbox z (Yn ha hb hz)
  unfold slide
  refine LC (a:=a) (hb.2.2.trans ha.2.2.symm) hbox' ?_ ?_ hm 6 a
    (by unfold Qv;omega) (by unfold Zp at ha hb;omega)
    (by unfold Zp at ha hb;omega)
  · rintro z w hz hw rfl
    have ht:=Yn ha hb hz
    have hu:=Yn ha hb hw
    rw [hbit _ (hbox' _ hz),hbit _ (hbox' _ hw)]
    exact ⟨hinc z ht,by unfold Zp at ht hu;omega,by unfold Zp at ht hu;omega⟩
  · intro z hz hne hocc
    by_cases he:z=a
    · subst z;exact hstart hocc
    obtain ⟨hf,hblock⟩:=hstop z (hbox' z hz) hocc
    exact LD h hz he hne hf hblock
def window (m:ℕ):ℕ:=
  let h:=m ||| UY 2401 (Jr (-4)) (Jr 4) m
  h ||| UY 21609 (JC (-4)) (JC 4) h
lemma LG {s:Zc}{m:ℕ}{x y:ℤ}
    (hs:Box s) (hx: -4≤x∧x≤4) (hy: -4≤y∧y≤4)
    (hdx:s.k-1≤x∧x≤ s.k+1) (hdy:s.h-1≤y∧y≤ s.h+1)
    (hm:hit {s with k:=x,h:=y} m):hit s (window m):=by
  let t:={s with k:=x}
  have ht:Box t:=⟨hx,hs.2⟩
  have hb:hit t (m ||| UY 2401 (Jr (-4)) (Jr 4) m):=by
    apply Qd.mpr
    by_cases he:y=s.h
    · subst y;exact Or.inl hm
    refine Or.inr (Rv ht ?_ hm)
    rw [VC ht,VC ht]
    dsimp [t,index]
    have h:=hs.2.1
    omega
  unfold window
  apply Qd.mpr
  by_cases he:x=s.k
  · subst x;exact Or.inl hb
  refine Or.inr (Rv hs ?_ hb)
  rw [UW hs,UW hs]
  dsimp [t,index]
  have h:=hs.1
  omega
def white (m:ℕ):ℕ:=
  window m ||| slide 343 JZ 6 Ut m ||| slide 49 Ua 6 Ut m |||
    slide 7 Ur 5 Uu m ||| slide 1 Us 5 Uu m
set_option maxHeartbeats 800000 in
lemma XJ {s t:Zc}{m:ℕ} (hs:Box s) (hv:hit s active)
    (he:Qg s t) (hm:hit t m):hit s (white m):=by
  obtain ⟨hEven,hOdd⟩:=LF hs hv
  obtain ⟨hk,hh,ha,ht,hb,hw⟩:=hs
  have hs:Box s:=⟨hk,hh,ha,ht,hb,hw⟩
  simp only [white,Qd]
  rcases he with ⟨dx,hdx,dy,hdy,rfl⟩ | ⟨z,hz,rfl,h⟩ | ⟨z,hz,rfl,h⟩ |
    ⟨z,hz,rfl,h⟩ | ⟨z,hz,rfl,h⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdx hdy
    left;left;left;left
    exact LG hs (by unfold Ze;omega) (by unfold Ze;omega)
      (by unfold Ze;omega) (by unfold Ze;omega) hm
  · left;left;left;right
    refine Rw (s:=s) (p:=fun c=>{s with a:=c}) (f:=s.v)
      (uv:=false) (by decide) ha hz h
      (fun c hc=>⟨hk,hh,hc,ht,hb,hw⟩) (fun c hc i=>Jh hc i)
      ?_ hEven ?_ hm
    · intro c hc
      dsimp [index]
      unfold Zp at hc
      omega
    · intro c hc ho
      rw [Ut,Qd,ZP,Jh hc,Ji hc,UX hc (Jh hc) (Ji hc)] at ho
      rcases ho with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃,h₄,h₅⟩
      · dsimp only at h₁ h₂ ⊢
        exact ⟨by simp [h₂],Or.inl ⟨by assumption,by assumption⟩⟩
      · exact ⟨h₃,Or.inr ⟨h₁,h₅.symm,h₄.symm⟩⟩
  · left;left;right
    refine Rw (s:=s) (p:=fun c=>{s with v:=c}) (f:=s.a)
      (uv:=true) (by decide) ht hz h
      (fun c hc=>⟨hk,hh,ha,hc,hb,hw⟩) (fun c hc i=>Ji hc i)
      ?_ hEven ?_ hm
    · intro c hc
      dsimp [index]
      unfold Zp at hc
      omega
    · intro c hc ho
      rw [Ut,Qd,ZP,Jh hc,Ji hc,UX hc (Jh hc) (Ji hc)] at ho
      rcases ho with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃,h₄,h₅⟩
      · dsimp only at h₁ h₂ ⊢
        exact ⟨by simp [h₁],Or.inl ⟨by assumption,by assumption⟩⟩
      · exact ⟨h₂,Or.inr ⟨h₁,h₄.symm,h₅.symm⟩⟩
  · left;right
    refine Rw (s:=s) (p:=fun c=>{s with b:=c}) (f:=s.w)
      (uv:=false) (by decide) hb hz h
      (fun c hc=>⟨hk,hh,ha,ht,hc,hw⟩) (fun c hc i=>Ub hc i)
      ?_ hOdd ?_ hm
    · intro c hc
      dsimp [index]
      unfold Zp at hc
      omega
    · intro c hc ho
      rw [Uu,UX hc (Ub hc) (Uc hc)] at ho
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=ho
      exact ⟨h₃,Or.inr ⟨h₁,h₅.symm,h₄.symm⟩⟩
  · right
    refine Rw (s:=s) (p:=fun c=>{s with w:=c}) (f:=s.b)
      (uv:=true) (by decide) hw hz h
      (fun c hc=>⟨hk,hh,ha,ht,hb,hc⟩) (fun c hc i=>Uc hc i)
      ?_ hOdd ?_ hm
    · intro c hc
      dsimp [index]
      unfold Zp at hc
      omega
    · intro c hc ho
      rw [Uu,UX hc (Ub hc) (Uc hc)] at ho
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=ho
      exact ⟨h₂,Or.inr ⟨h₁,h₄.symm,h₅.symm⟩⟩
def Rx (a b m:ℕ):=(m >>> (b-a)) <<< (a-b)
lemma XK {i j a b m:ℕ} (he:i+b=j+a) (h:m.testBit j):
    (Rx a b m).testBit i:=by
  rw [Rx,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,
    decide_eq_true_eq,show b-a+(i-(a-b))=j by omega]
  exact ⟨by omega,h⟩
def QI {α:Type} (l:List α) (f:α→ℕ):ℕ:=(l.map f).foldr Nat.lor 0
lemma Ry {α:Type}{l:List α}{f:α→ℕ}{i:ℕ}{x:α}
    (hx:x∈l) (h:(f x).testBit i):(QI l f).testBit i:=by
  induction l with
  | nil=>cases hx
  | cons a l ih=>
    change (f a ||| QI l f).testBit i
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Or.inl h
    · exact Or.inr (ih hx)
def digit (r:ℤ) (step:ℕ) (v:ℤ):=(v+r).toNat / step
def pull (u n step:ℕ) (r d r' : ℤ) (m:ℕ):ℕ:=
  QI (Zw (-r) r step) fun v=>
    let a:=digit r step v
    stripe u n a &&& QI (ZA v r d r' step) fun w=>
      Rx (u*a) (u*digit r' step w) m
lemma UZ {u n step m i j:ℕ} {r d r' v w:ℤ}
    (hu:0 < u) (hn:0 < n) (hs:u*n*(size/(u*n))=size)
    (hi:i < size) (hv:v∈Zw (-r) r step)
    (hw:w∈ZA v r d r' step)
    (hd:i/u%n=digit r step v)
    (he:i+u*digit r' step w=j+u*digit r step v)
    (hm:m.testBit j):(pull u n step r d r' m).testBit i:=by
  apply Ry hv
  dsimp only
  rw [Nat.testBit_and,Bool.and_eq_true]
  have hb:digit r step v < n:=hd ▸ Nat.mod_lt _ hn
  exact ⟨(Ro hu hn hb (by rwa [hs])).mpr hd,
    Ry hw (XK he hm)⟩
def Yo (u v m:ℕ):ℕ:=
  QI (List.range 7) fun a=>
    stripe u 7 a &&& QI (List.range 7) fun b=>
      stripe v 7 b &&& Rx (u*a+v*b) (u*b+v*a) m
lemma XL {i j u v m a b:ℕ} (hu:0 < u) (hv:0 < v)
    (hs:u*7*(size/(u*7))=size) (ht:v*7*(size/(v*7))=size)
    (hi:i<size) (ha:i/u%7=a) (hb:i/v%7=b)
    (he:i+(u*b+v*a)=j+(u*a+v*b))
    (hm:m.testBit j):(Yo u v m).testBit i:=by
  have hl:a < 7:=ha ▸ Nat.mod_lt _ (by decide)
  have hr:b < 7:=hb ▸ Nat.mod_lt _ (by decide)
  apply Ry (List.mem_range.mpr hl)
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine ⟨(Ro hu (by decide) hl (by rwa [hs])).mpr ha,?_⟩
  apply Ry (List.mem_range.mpr hr)
  rw [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨(Ro hv (by decide) hr (by rwa [ht])).mpr hb,XK he hm⟩
def slot (k h a v b w:ℕ):=21609*k+2401*h+343*a+49*v+7*b+w
def swap (m:ℕ):=Yo 343 7 (Yo 49 1 m)
lemma LH {k h a v b w m:ℕ}
    (hk:k<9) (hh:h<9) (ha:a<7) (hv:v<7) (hb:b<7) (hw:w<7)
    (hm:m.testBit (slot k h b w a v)):(swap m).testBit (slot k h a v b w):=by
  unfold swap
  refine XL (j:=slot k h b v a w) (a:=a) (b:=b) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · unfold slot size;omega
  · unfold slot;omega
  · unfold slot;omega
  · unfold slot;omega
  refine XL (a:=v) (b:=w) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_ hm
  · unfold slot size;omega
  all_goals unfold slot;omega
def Rz (x y e o:ℤ) (m:ℕ):ℕ:=
  pull 21609 9 1 4 x 4 (pull 2401 9 1 4 y 4
    (pull 343 7 2 6 (x+y) e (pull 49 7 2 6 (x-y) e
    (pull 7 7 2 5 (x+y) o (pull 1 7 2 5 (x-y) o m)))))
def rebase (x y:ℤ) (m:ℕ):ℕ:=
  if (x+y)%2=0 then Rz x y 6 5 m else Rz x y 5 6 (swap m)
def Fits (r z:ℤ):=digit r 2 z < 7
lemma Ud {r z:ℤ} (hr:r≤6) (h:Zp r z):Fits r z:=by
  unfold Fits digit
  unfold Zp at h
  omega
set_option maxHeartbeats 800000 in
lemma XM {s:Zc}{x y e o k h a v b w:ℤ}{m:ℕ}
    (hs:Box s)
    (hk:k∈ZA s.k 4 x 4 1) (hh:h∈ZA s.h 4 y 4 1)
    (ha:a∈ZA s.a 6 (x+y) e 2) (hv:v∈ZA s.v 6 (x-y) e 2)
    (hb:b∈ZA s.b 5 (x+y) o 2) (hw:w∈ZA s.w 5 (x-y) o 2)
    (ka:Fits e a) (kv:Fits e v) (kb:Fits o b)
    (hm:m.testBit (slot (digit 4 1 k) (digit 4 1 h) (digit e 2 a) (digit e 2 v)
      (digit o 2 b) (digit o 2 w))):hit s (Rz x y e o m):=by
  obtain ⟨hK,hH,hA,hV,hB,hW⟩:=hs
  have kk:digit 4 1 k < 9:=by
    have:=Rj (by decide) hk
    unfold digit
    omega
  have kh:digit 4 1 h < 9:=by
    have:=Rj (by decide) hh
    unfold digit
    omega
  have sk:digit 4 1 s.k < 9:=by unfold digit;omega
  have sh:digit 4 1 s.h < 9:=by unfold digit;omega
  have sa:=Ud (by decide) hA
  have sv:=Ud (by decide) hV
  have sb:=Ud (by decide) hB
  have sw:=Ud (by decide) hW
  unfold Fits at sa sv sb sw ka kv kb
  have hkm:=JO hK.1 hK.2
  have hhm:=JO hH.1 hH.2
  rw [hit,Rz]
  have he:index s=slot (digit 4 1 s.k) (digit 4 1 s.h) (digit 6 2 s.a)
      (digit 6 2 s.v) (digit 5 2 s.b) (digit 5 2 s.w):=by simp [index,slot,digit]
  rw [he]
  refine UZ (j:=slot (digit 4 1 k) (digit 4 1 s.h) (digit 6 2 s.a) (digit 6 2 s.v) (digit 5 2 s.b) (digit 5 2 s.w)) (by decide) (by decide) (by decide)
    ?_ hkm hk ?_ ?_ ?_
  · unfold slot size;omega
  · unfold slot;omega
  · unfold slot;omega
  refine UZ (j:=slot (digit 4 1 k) (digit 4 1 h) (digit 6 2 s.a) (digit 6 2 s.v) (digit 5 2 s.b) (digit 5 2 s.w)) (by decide) (by decide) (by decide)
    ?_ hhm hh ?_ ?_ ?_
  · unfold slot size;omega
  · unfold slot;omega
  · unfold slot;omega
  refine UZ (j:=slot (digit 4 1 k) (digit 4 1 h) (digit e 2 a) (digit 6 2 s.v) (digit 5 2 s.b) (digit 5 2 s.w)) (by decide) (by decide) (by decide)
    ?_ (QL hA) ha ?_ ?_ ?_
  · unfold slot size;omega
  · unfold slot;omega
  · unfold slot;omega
  refine UZ (j:=slot (digit 4 1 k) (digit 4 1 h) (digit e 2 a) (digit e 2 v) (digit 5 2 s.b) (digit 5 2 s.w)) (by decide) (by decide) (by decide)
    ?_ (QL hV) hv ?_ ?_ ?_
  · unfold slot size;omega
  · unfold slot;omega
  · unfold slot;omega
  refine UZ (j:=slot (digit 4 1 k) (digit 4 1 h) (digit e 2 a) (digit e 2 v) (digit o 2 b) (digit 5 2 s.w)) (by decide) (by decide) (by decide)
    ?_ (QL hB) hb ?_ ?_ ?_
  · unfold slot size;omega
  · unfold slot;omega
  · unfold slot;omega
  refine UZ (by decide) (by decide) (by decide)
    ?_ (QL hW) hw ?_ ?_ hm
  · unfold slot size;omega
  · unfold slot;omega
  · unfold slot;omega
lemma XN {s t:Zc}{x y:ℤ}{m:ℕ}
    (hs:Box s) (ht:Box t) (he:Qb s t x y)
    (hm:hit t m):hit s (rebase x y m):=by
  obtain ⟨_,hk,hh,h⟩:=he
  obtain ⟨hK,hH,hA,hV,hB,hW⟩:=ht
  have ha:=Ud (by decide) hA
  have hv:=Ud (by decide) hV
  have hb:=Ud (by decide) hB
  have hw:=Ud (by decide) hW
  change m.testBit (slot (t.k+4).toNat (t.h+4).toNat (digit 6 2 t.a)
    (digit 6 2 t.v) (digit 5 2 t.b) (digit 5 2 t.w)) at hm
  have hk' : (t.k+4).toNat < 9:=by omega
  have hh' : (t.h+4).toNat < 9:=by omega
  unfold rebase
  split
  · next e=>
    rw [if_pos e] at h
    apply XM hs hk hh h.1 h.2.1 h.2.2.1 h.2.2.2 ha hv hb
    simpa only [digit,Nat.div_one] using hm
  · next e=>
    rw [if_neg e] at h
    apply XM hs hk hh h.1 h.2.1 h.2.2.1 h.2.2.2 hb hw ha
    simpa only [digit,Nat.div_one] using LH hk' hh' hb hw ha hv hm
def ray (a b:ℤ→ℕ) (u v:ℤ):ℕ:=
  (a u &&& b v) ||| (full ^^^ (a u ||| b v)) |||
  Rq fun k h=>
    if (-4 < k∧k < 4)∧(-4 < h∧h < 4) then
      (if k+h=u then
        a u &&& select b 6 (fun j=>flag ((k-h-j)*(k-h-v)<0))
       else 0) |||
      (if k-h=v then
        b v &&& select a 6 (fun j=>flag ((k+h-j)*(k+h-u)<0))
       else 0)
    else 0
lemma Yp {s:Zc}{p:Prop} [Decidable p] {m:ℕ}:
    hit s (if p then m else 0)↔p∧hit s m:=by
  split
  · next h=>simp only [h,true_and]
  · next h=>simp [h,hit]
lemma XO {s:Zc} (hs:Box s){a b:ℤ→ℕ}{z t:ℤ}
    (ha:∀ i,hit s (a i)↔z=i) (hb:∀ i,hit s (b i)↔t=i)
    (hz: -6≤z∧z≤6) (ht: -6≤t∧t≤6) (u v:ℤ):
    hit s (ray a b u v)↔
    (z=u∧t=v)∨(z≠u∧t≠v)∨
    ((-4 < s.k∧s.k < 4)∧(-4 < s.h∧s.h < 4)∧
      ((z=u∧s.k+s.h=u∧(s.k-s.h-t)*(s.k-s.h-v) < 0)∨
       (t=v∧s.k-s.h=v∧(s.k+s.h-z)*(s.k+s.h-u) < 0))):=by
  simp only [ray,Qd,ZP,QT hs,XG hs,Yp,ha,hb,
    JD ha hz,JD hb ht,XH hs]
  tauto
def safe (x y:ℤ):ℕ:=
  (full ^^^ Rs x y) &&&
    if (x+y)%2=0 then ray JZ Ua (x+y) (x-y)
    else ray Ur Us (x+y) (x-y)
def capture (x y:ℤ):ℕ:=
  if (x+y)%2=0 then JZ (x+y) &&& Ua (x-y)
  else Ur (x+y) &&& Us (x-y)
lemma XP {s:Zc} (hs:Box s) (x y:ℤ):
    hit s (safe x y)↔1 < max |s.k-x| |s.h-y|∧Qx s x y:=by
  rw [safe,ZP,QT hs,XI hs,not_le]
  apply and_congr_right'
  have hb: -6≤ s.b∧s.b≤6:=by unfold Box Zp at hs;omega
  have hw: -6≤ s.w∧s.w≤6:=by unfold Box Zp at hs;omega
  unfold Qx
  dsimp only
  split
  · exact XO hs (Jh hs) (Ji hs)
      ⟨hs.2.2.1.1,hs.2.2.1.2.1⟩ ⟨hs.2.2.2.1.1,hs.2.2.2.1.2.1⟩ _ _
  · exact XO hs (Ub hs) (Uc hs) hb hw _ _
lemma XQ {s:Zc} (hs:Box s) (x y:ℤ):
    hit s (capture x y)↔QE s x y:=by
  unfold QE capture
  dsimp only
  split <;> simp only [ZP,Jh hs,Ji hs,Ub hs,Uc hs]
lemma VD {α:Type} (s:Zc) (l:List α) (f:α→ℕ):
    hit s (QI l f)↔∃ x∈l,hit s (f x):=by
  unfold QI
  rw [XF]
  simp
def Yq (x y:ℤ) (m:ℕ):ℕ:=
  rebase x y (active &&& white (active &&& m))
def replies (bad:ℤ→ℤ→ℕ):ℕ:=
  QI ZY fun (x,y)=>
    safe x y &&& (capture x y ||| (full ^^^ Yq x y (bad x y)))
def Yr (above:ℕ) (bad:ℤ→ℤ→ℕ):Bool:=
  active &&& (full ^^^ (above ||| replies bad)) == 0
lemma Ys {s:Zc} (h:s∈Jg):Zr s:=by
  unfold Jg at h
  simp only [List.mem_flatMap,List.mem_filterMap] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩:=h
  split at h
  · cases h;assumption
  · cases h
lemma XR {s t r:Zc}{x y:ℤ}{m:ℕ}
    (hs:Uo s) (ht:t∈QZ s x y) (hx:t.x=6)
    (hv:Zr t) (hr:r∈Jo t) (hw:Zr r)
    (hm:hit r m):hit s (Yq x y m):=by
  have he:=VA ht
  have hb:=Rk hs hx he
  have hed:=Vz hr
  have hbr:=Rl hb hed
  have ht':=(Ru hb.2 hx).mpr hv
  exact XN hs.2 hb.2 he (ZP.mpr ⟨ht',
    XJ hb.2 ht' hed (ZP.mpr ⟨(Ru hbr.2 hbr.1).mpr hw,hm⟩)⟩)
lemma XS {s:Zc}{above:ℕ}{bad:ℤ→ℤ→ℕ}
    (hs:s∈Jg) (hl:¬hit s above)
    (hc:Yr above bad=true):
    ∃ d∈ZY,(1 < max |s.k-d.1| |s.h-d.2|∧Qx s d.1 d.2)∧
      (QE s d.1 d.2∨¬hit s (Yq d.1 d.2 (bad d.1 d.2))):=by
  have hb:=Yj hs
  have ha:=(Ru hb.2 hb.1).mpr (Ys hs)
  have h:hit s (replies bad):=by
    by_contra hno
    have hh:hit s (active &&& (full ^^^ (above ||| replies bad))):=
      ZP.mpr ⟨ha,(QT hb.2).mpr (fun e=>(Qd.mp e).elim hl hno)⟩
    rw [eq_of_beq hc] at hh
    simp [hit] at hh
  obtain ⟨⟨x,y⟩,hd,hm⟩:=(VD _ _ _).mp h
  exact ⟨(x,y),hd,by simpa only [ZP,Qd,QT hb.2,XP hb.2,XQ hb.2] using hm⟩
def Yt (L:ℤ) (F:ℤ→ℤ→ℕ) (l c:ℤ):Bool:=
  Yr (F l c) fun x y=>
    QI (ZA l L (-y) L 1) fun j=>F j (c-Rh l x y)
def VE (F:ℤ→ℕ) (G:Zc→ℤ):Prop:=
  ∀ s,Uo s→Zr s→∀ c,hit s (F c)↔c < G s
lemma LI {L l:ℤ}{F:ℤ→ℤ→ℕ}{G:ℤ→Zc→ℤ}
    (hf:∀ j,VE (F j) (G j)){s:Zc} (hs:s∈Jg)
    (hc:Yt L F l (G l s)=true):Yh L G l s=true:=by
  have hb:=Yj hs
  have hn:=mt (hf l s hb (Ys hs) (G l s)).mp (lt_irrefl _)
  obtain ⟨⟨x,y⟩,hd,hsafe,h⟩:=XS hs hn hc
  refine List.any_eq_true.mpr ⟨(x,y),hd,(Bool.and_eq_true _ _).mpr
    ⟨decide_eq_true hsafe,(Bool.or_eq_true _ _).mpr ?_⟩⟩
  rcases h with h|h
  · exact Or.inl (decide_eq_true h)
  right
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨ht,hx⟩:=List.mem_filter.mp ht
  have hx' : t.x=6:=eq_of_beq hx
  split
  · next hv=>
    apply List.all_eq_true.mpr
    intro r hr
    split
    · next hw=>
      apply decide_eq_true
      by_contra hbad
      have hbr:=Rl (Rk hb hx' (VA ht)) (Vz hr)
      apply h
      apply XR hb ht hx' hv hr hw
      exact (VD _ _ _).mpr ⟨j,hj,(hf j r hbr hw _).mpr (by dsimp only at *;omega)⟩
    · rfl
  · rfl
def ZM (cost:ℤ→ℤ→ℤ) (F:ℤ→ℕ) (c:ℤ):Bool:=
  Yr (F c) fun x y=>F (c-cost x y)
lemma LJ {cost:ℤ→ℤ→ℤ}{F:ℤ→ℕ}{G:Zc→ℤ}
    (hf:VE F G){s:Zc} (hs:s∈Jg)
    (hc:ZM cost F (G s)=true):Rg cost G s=true:=by
  have hb:=Yj hs
  have hn:=mt (hf s hb (Ys hs) (G s)).mp (lt_irrefl _)
  obtain ⟨⟨x,y⟩,hd,hsafe,h⟩:=XS hs hn hc
  refine List.any_eq_true.mpr ⟨(x,y),hd,(Bool.and_eq_true _ _).mpr
    ⟨decide_eq_true hsafe,(Bool.or_eq_true _ _).mpr ?_⟩⟩
  rcases h with h|h
  · exact Or.inl (decide_eq_true h)
  right
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨ht,hx⟩:=List.mem_filter.mp ht
  have hx' : t.x=6:=eq_of_beq hx
  split
  · next hv=>
    apply List.all_eq_true.mpr
    intro r hr
    split
    · next hw=>
      apply decide_eq_true
      by_contra hbad
      have hbr:=Rl (Rk hb hx' (VA ht)) (Vz hr)
      apply h
      apply XR hb ht hx' hv hr hw
      exact (hf r hbr hw _).mpr (by dsimp only at *;omega)
    · rfl
  · rfl
lemma LK {L M:ℤ}{F:ℤ→ℤ→ℕ}{G:ℤ→Zc→ℤ}
    {values:List ℤ} (hf:∀ j,VE (F j) (G j))
    (hg:∀ l s,0≤G l s∧G l s≤M∧G l s∈values)
    (hc:(Zw (-L) L 1).all (fun l=>values.all (Yt L F l))=true):
    QP L M G=true:=by
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨hn,hm,hv⟩:=hg l s
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨hn,hm⟩,LI hf hs
    (List.all_eq_true.mp (List.all_eq_true.mp hc l hl) _ hv)⟩
lemma LL {cost:ℤ→ℤ→ℤ}{M:ℤ}{F:ℤ→ℕ}{G:Zc→ℤ}
    {values:List ℤ} (hf:VE F G)
    (hg:∀ s,0≤G s∧G s≤M∧G s∈values)
    (hc:values.all (ZM cost F)=true):QH cost G M=true:=by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨hn,hm,hv⟩:=hg s
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨hn,hm⟩,LJ hf hs
    (List.all_eq_true.mp hc _ hv)⟩
def read:List ℕ→Zc→ℕ
  | [],_=>0
  | m::ms,s=>(if m.testBit (index s) then 2^ms.length else 0) + read ms s
def Uv:List ℕ→ℕ→ℕ
  | [],_=>0
  | m::ms,t=>if t < 2^ms.length then m ||| Uv ms t
    else m &&& Uv ms (t-2^ms.length)
lemma LM (s:Zc) (ms:List ℕ):read ms s < 2^ms.length:=by
  induction ms with
  | nil=>simp [read]
  | cons m ms ih=>
    rw [read,List.length_cons,pow_succ]
    split <;> omega
lemma Yu (s:Zc) (ms:List ℕ) (c:ℕ):
    hit s (Uv ms c)↔c < read ms s:=by
  induction ms generalizing c with
  | nil=>simp [hit,Uv,read]
  | cons m ms ih=>
    have h:=LM s ms
    rw [Uv,read]
    by_cases hc:c < 2^ms.length
    · rw [if_pos hc,Qd,ih]
      unfold hit
      by_cases he:m.testBit (index s)=true
      · rw [if_pos he,or_iff_left_of_imp (fun _=>he)]
        exact iff_of_true he (by omega)
      · rw [if_neg he,or_iff_right he,zero_add]
    · rw [if_neg hc,ZP,ih]
      unfold hit
      by_cases he:m.testBit (index s)=true
      · rw [if_pos he,and_iff_right he]
        omega
      · rw [if_neg he,zero_add]
        exact iff_of_false (fun t=>he t.1) (by omega)
def Ue (scale cap:ℕ) (ms:List ℕ) (s:Zc):ℤ:=
  ((min cap (read ms s)*scale:ℕ):ℤ)
def Yv (scale cap:ℕ) (ms:List ℕ) (c:ℤ):ℕ:=
  if c < 0 then full else if c.toNat/scale < cap then Uv ms (c.toNat/scale) else 0
lemma LN {scale:ℕ} (hp:0 < scale) (cap:ℕ) (ms:List ℕ):
    VE (Yv scale cap ms) (Ue scale cap ms):=by
  intro s hs _ c
  unfold Yv Ue
  split
  · next h=>exact iff_of_true (Rp hs.2) (by omega)
  · next h=>
    have he:c < ((min cap (read ms s)*scale:ℕ):ℤ)↔
        c.toNat/scale < min cap (read ms s):=by
      rw [Nat.div_lt_iff_lt_mul hp]
      omega
    rw [he,lt_min_iff]
    split
    · next hc=>rw [Yu,and_iff_right hc]
    · next hc=>simp [hc,hit]
def levels (scale cap:ℕ):=(List.range (cap+1)).map (fun i=>((i*scale:ℕ):ℤ))
lemma LO (scale cap:ℕ) (ms:List ℕ) (s:Zc):
    0≤Ue scale cap ms s∧Ue scale cap ms s≤((cap*scale:ℕ):ℤ)∧
    Ue scale cap ms s∈levels scale cap:=by
  unfold Ue
  refine ⟨by positivity,?_,List.mem_map.mpr ⟨min cap (read ms s),
    List.mem_range.mpr (by omega),rfl⟩⟩
  exact_mod_cast Nat.mul_le_mul_right scale (min_le_left cap (read ms s))
def Zs (P:ℤ→List ℕ) (l:ℤ) (c:ℤ):Bool:=
  Yt 8 (fun j=>Yv 10 20 (P j)) l c
lemma LP {P:ℤ→List ℕ}
    (h:(Zw (-8) 8 1).all (fun l=>(levels 10 20).all (Zs P l))=true):
    QP 8 200 (fun l=>Ue 10 20 (P l))=true:=
  LK (values:=levels 10 20) (fun j=>LN (by decide:0 < 10) 20 (P j))
    (fun l=>LO 10 20 (P l)) h
def decode:List ℤ→ℕ→ℤ
  | [],_=>0
  | _::_,0=>0
  | x::xs,i+1=>max x (decode xs i)
def VF (ms:List ℕ) (c:ℤ):List ℤ→ℕ→ℕ
  | [],_=>0
  | x::xs,i=>if c < x then Uv ms i else VF ms c xs (i+1)
lemma XT (xs:List ℤ):decode xs 0=0:=by cases xs <;> rfl
lemma LQ (ms:List ℕ){c:ℤ} (hc:0≤c) (s:Zc)
    (xs:List ℤ) (i:ℕ):
    hit s (VF ms c xs i)↔c < decode xs (read ms s - i):=by
  induction xs generalizing i with
  | nil=>simp [VF,decode,hit,hc.not_gt]
  | cons x xs ih=>
    rw [VF]
    by_cases hi:i < read ms s
    · rw [show read ms s - i=read ms s - (i+1) + 1 by omega,decode,lt_max_iff]
      split
      · next h=>exact iff_of_true ((Yu ..).mpr hi) (.inl h)
      · next h=>rw [ih,or_iff_right h]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hi),XT]
      split
      · rw [Yu];exact iff_of_false hi hc.not_gt
      · rw [ih,show read ms s - (i+1)=0 by omega,XT]
lemma LR (xs:List ℤ) (i:ℕ):decode xs i∈(0::xs):=by
  induction xs generalizing i with
  | nil=>simp [decode]
  | cons x xs ih=>
    cases i with
    | zero=>simp [decode]
    | succ i=>
      rw [decode]
      rcases max_choice x (decode xs i) with h|h
      · simp [h]
      · rw [h]
        rcases List.mem_cons.mp (ih i) with he|he
        · simp [he]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
def palette (xs:List ℤ) (ms:List ℕ) (s:Zc):ℤ:=decode xs (read ms s)
def ZL (xs:List ℤ) (ms:List ℕ) (c:ℤ):ℕ:=
  if c < 0 then full else VF ms c xs 0
lemma Yw {xs:List ℤ}{M:ℤ} (ms:List ℕ)
    (h:(0::xs).all (fun x=>decide (0≤x∧x≤M))=true) (s:Zc):
    0≤palette xs ms s∧palette xs ms s≤M∧palette xs ms s∈0::xs:=by
  have hm:palette xs ms s∈0::xs:=LR ..
  obtain ⟨ha,hb⟩:=of_decide_eq_true (List.all_eq_true.mp h _ hm)
  exact ⟨ha,hb,hm⟩
lemma LS (xs:List ℤ) (i:ℕ):0≤decode xs i:=by
  induction xs generalizing i with
  | nil=>simp [decode]
  | cons x xs ih=>
    cases i with
    | zero=>simp [decode]
    | succ i=>exact le_trans (ih i) (le_max_right _ _)
lemma Yx (xs:List ℤ) (ms:List ℕ)
    {s:Zc} (hs:Box s) (c:ℤ):
    hit s (ZL xs ms c)↔c < palette xs ms s:=by
  unfold ZL
  split
  · next hc=>exact iff_of_true (Rp hs) (lt_of_lt_of_le hc (LS xs (read ms s)))
  · next hc=>simpa only [Nat.sub_zero,palette] using LQ ms (le_of_not_gt hc) s xs 0
lemma Yy {cost:ℤ→ℤ→ℤ}{xs:List ℤ}{ms:List ℕ}{M:ℤ}
    (h:(0::xs).all (fun x=>decide (0≤x∧x≤M))=true)
    (hc:(0::xs).all (ZM cost (ZL xs ms))=true):
    QH cost (palette xs ms) M=true:=
  LL (fun _ hs _=>Yx xs ms hs.2) (Yw ms h) hc
def legal (z:ℤ):ℕ:=
  active &&& select JC 4 (fun k=>flag (-z≤k)) &&&
  select JZ 6 (fun a=>select Ua 6 (fun v=>flag (-2*z≤a+v))) &&&
  select Ur 5 (fun b=>select Us 5 (fun w=>flag (-2*z≤b+w)))
lemma Yz {s:Zc} (hs:Box s):hit s (legal s.x)↔Zr s:=by
  have ha:hit s active↔Zr {s with x:=6}:=
    Ru (s:={s with x:=6}) hs rfl
  obtain ⟨hk,_,⟨a,b,_⟩,⟨v,w,_⟩,⟨c,d,_⟩,⟨p,q,_⟩⟩:=id hs
  simp only [legal,ZP,ha,JD (UW hs) hk,
    JD (Jh hs) ⟨a,b⟩,JD (Ji hs) ⟨v,w⟩,
    JD (Ub hs) ⟨c,d⟩,JD (Uc hs) ⟨p,q⟩,XH hs,
    Zr,le_min_iff]
  have h₁: -(6:ℤ)≤ s.k:=by omega
  have h₂: -(2:ℤ)*6≤ s.a+s.v:=by omega
  have h₃: -(2:ℤ)*6≤ s.b+s.w:=by omega
  tauto
lemma LU {s:Zc} (h:s∈QF):
    s.x∈Zw 0 6 1∧Box s∧Zr s:=by
  unfold QF at h
  simp only [List.mem_flatMap,List.mem_filterMap] at h
  obtain ⟨x,hx,k,hk,y,hy,a,ha,v,hv,b,hb,w,hw,h⟩:=h
  split at h
  · cases h
    exact ⟨hx,⟨Rm hk,Rm hy,QQ ha,
      QQ hv,QQ hb,QQ hw⟩,by assumption⟩
  · cases h
lemma XU {s t:Zc}{x y:ℤ} (hs:Box s) (hx: -1≤x) (h:Qb s t x y):Box t:=by
  have h' : Qb {s with x:=6} {t with x:=6} x y:=by
    refine ⟨?_,h.2⟩
    change (6:ℤ)∈Jn 6 x
    unfold Jn
    split
    · simp
    · simp;omega
  exact (Rk (s:={s with x:=6}) (t:={t with x:=6}) ⟨rfl,hs⟩ rfl h').2
lemma XV {t r:Zc} (ht:Box t) (he:Qg t r):r.x=t.x∧Box r:=by
  have he' : Qg {t with x:=6} {r with x:=6}∧r.x=t.x:=by
    rcases he with ⟨x,hx,y,hy,rfl⟩|⟨a,ha,rfl,h⟩|⟨v,hv,rfl,h⟩|⟨b,hb,rfl,h⟩|⟨w,hw,rfl,h⟩
    · exact ⟨.inl ⟨x,hx,y,hy,rfl⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨a,ha,rfl,h⟩),rfl⟩
    · exact ⟨.inr (.inr (.inl ⟨v,hv,rfl,h⟩)),rfl⟩
    · exact ⟨.inr (.inr (.inr (.inl ⟨b,hb,rfl,h⟩))),rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr ⟨w,hw,rfl,h⟩))),rfl⟩
  exact ⟨he'.2,(Rl (t:={t with x:=6}) (r:={r with x:=6}) ⟨rfl,ht⟩ he'.1).2⟩
def points (xs:List Zc) (z:ℤ):=
  QI xs fun t=>if z=t.x then
    JC t.k &&& Jr t.h &&& JZ t.a &&& Ua t.v &&& Ur t.b &&& Us t.w
  else 0
lemma YA {s:Zc} (hs:Box s) (xs:List Zc):
    hit s (points xs s.x)↔s∈xs:=by
  simp only [points,VD,Yp,ZP,UW hs,VC hs,Jh hs,Ji hs,Ub hs,Uc hs]
  constructor
  · rintro ⟨t,ht,hx,⟨⟨⟨⟨hk,hh⟩,ha⟩,hv⟩,hb⟩,hw⟩
    have:s=t:=by cases s;cases t;congr
    rwa [this]
  · intro h
    exact ⟨s,h,rfl,⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
def XW (F:ℤ→ℤ→ℕ) (z c x y:ℤ):=
  rebase x y (QI (Jn z x) fun j=>
    legal j &&& white (legal j &&& F j (c-100*y+49)))
def YB (F:ℤ→ℤ→ℕ) (z c:ℤ):=
  QI ZY fun (x,y)=>
    if 0≤z+x then safe x y &&& (capture x y ||| (full ^^^ XW F z c x y))
    else 0
def Zn (stale:List Zc) (F:ℤ→ℤ→ℕ) (z c:ℤ):=
  legal z &&& (full ^^^ (points stale z ||| F z c ||| YB F z c)) == 0
lemma LV {F:ℤ→ℤ→ℕ}{s t r:Zc}{c x y:ℤ}
    (hs:Box s) (hx: -1≤x) (ht:t∈QZ s x y) (hv:Zr t)
    (hr:r∈Jo t) (hw:Zr r) (hm:hit r (F r.x (c-100*y+49))):
    hit s (XW F s.x c x y):=by
  have he:=VA ht
  have hb:=XU hs hx he
  have hed:=Vz hr
  obtain ⟨hxr,hbr⟩:=XV hb hed
  have ht':=(Yz hb).mpr hv
  apply XN hs hb he
  refine (VD _ _ _).mpr ⟨t.x,he.1,ZP.mpr ⟨ht',?_⟩⟩
  have ha:hit t active:=(ZP.mp (ZP.mp (ZP.mp ht').1).1).1
  apply XJ hb ha hed
  rw [← hxr]
  exact ZP.mpr ⟨(Yz hbr).mpr hw,hm⟩
lemma LW {stale:List Zc}{F:ℤ→ℤ→ℕ}{G:Zc→ℤ}
    (hf:∀ r,Box r→∀ c,c < G r→hit r (F r.x c))
    (ha:stale.all Vo=true)
    {s:Zc} (hs:Box s) (hv:Zr s) (hl:¬hit s (F s.x (G s)))
    (hc:Zn stale F s.x (G s)=true):UK G s=true:=by
  apply (Bool.or_eq_true _ _).mpr
  by_cases hst:s∈stale
  · exact .inl (List.all_eq_true.mp ha _ hst)
  right
  have hm:hit s (YB F s.x (G s)):=by
    by_contra h
    have hn:¬ hit s (points stale s.x ||| F s.x (G s) ||| YB F s.x (G s)):=by
      simp only [Qd,YA hs,hst,hl,h,or_self,not_false_eq_true]
    have hh:=ZP.mpr ⟨(Yz hs).mpr hv,(QT hs).mpr hn⟩
    rw [eq_of_beq hc] at hh
    simp [hit] at hh
  obtain ⟨⟨x,y⟩,hd,hm⟩:=(VD _ _ _).mp hm
  simp only [Yp,ZP,XP hs,Qd,XQ hs,QT hs] at hm
  obtain ⟨hx,hSafe,hm⟩:=hm
  apply List.any_eq_true.mpr
  refine ⟨(x,y),hd,(Bool.and_eq_true _ _).mpr
    ⟨decide_eq_true ⟨hx,hSafe⟩,(Bool.or_eq_true _ _).mpr ?_⟩⟩
  rcases hm with h|h
  · exact .inl (decide_eq_true h)
  right
  apply List.all_eq_true.mpr
  intro t ht
  split
  · next hv'=>
    apply List.all_eq_true.mpr
    intro r hr
    split
    · next hw=>
      apply decide_eq_true
      by_contra hbad
      have hx':=(Vh hd).1.1
      have hbr:=(XV (XU hs hx' (VA ht)) (Vz hr)).2
      exact h (LV hs hx' ht hv' hr hw (hf r hbr _ (by omega)))
    · rfl
  · rfl
open scoped Classical
def pairs (xs:List Zc):=xs ++ xs.map QR
lemma LX {xs:List Zc}{s:Zc} (h:s∈pairs xs):QR s∈pairs xs:=by
  rcases List.mem_append.mp h with hs|hs
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨s,hs,rfl⟩))
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
    have he:QR (QR t)=t:=by cases t;simp [QR]
    exact List.mem_append.mpr (.inl (he.symm ▸ ht))
noncomputable def edgeValue (xs:List Zc) (V:ℤ→List ℤ) (P:ℤ→List ℕ)
    (s:Zc):ℤ:=
  if s∈pairs xs then 1000000 else min 467 (palette (V s.x) (P s.x) s)
def Zl (xs:List Zc) (V:ℤ→List ℤ) (P:ℤ→List ℕ) (z c:ℤ):=
  points (pairs xs) z ||| ZL (V z) (P z) c
lemma LY {xs:List Zc}{s:Zc} (h:s∈pairs xs)
    (V:ℤ→List ℤ) (P:ℤ→List ℕ):
    QS (edgeValue xs V P) s=1000000:=by
  simp [QS,edgeValue,h,LX h]
lemma LZ (xs:List Zc) (V:ℤ→List ℤ) (P:ℤ→List ℕ)
    (s:Zc) (hs:Box s) (c:ℤ) (h:c < QS (edgeValue xs V P) s):
    hit s (Zl xs V P s.x c):=by
  rw [Zl,Qd,YA hs,Yx _ _ hs]
  by_cases hp:s∈pairs xs
  · exact .inl hp
  right
  have hm:=min_le_left (467:ℤ) (palette (V s.x) (P s.x) s)
  simp only [QS,edgeValue,if_neg hp,if_pos hm] at h
  exact (lt_min_iff.mp h).2
lemma Ha {xs stale:List Zc}{V:ℤ→List ℤ}{P:ℤ→List ℕ}
    (hh:(pairs xs).all (fun s=>decide (s.x≠1))=true)
    (ha:stale.all Vo=true)
    (hb:(Zw 0 6 1).all (fun z=>
        (0::V z).all (fun x=>decide (0≤x∧x≤467)))=true)
    (hc:(Zw 0 6 1).all (fun z=>
        (0::V z).all (Zn stale (Zl xs V P) z))=true):
    Ja (QS (edgeValue xs V P))=true:=by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨hz,hs,hv⟩:=LU hs
  by_cases hp:s∈pairs xs
  · rw [LY hp,if_pos rfl]
    exact List.all_eq_true.mp hh _ hp
  have he:QS (edgeValue xs V P) s=palette (V s.x) (P s.x) s:=by
    have h:=(Yw (P s.x) (List.all_eq_true.mp hb s.x hz) s).2.1
    simp only [QS,edgeValue,if_neg hp,min_eq_right h,if_pos h]
  obtain ⟨hl,hu,hm⟩:=Yw (P s.x) (List.all_eq_true.mp hb s.x hz) s
  rw [← he] at hl hu hm
  rw [if_neg (by omega:QS (edgeValue xs V P) s≠1000000)]
  refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨hl,hu⟩,?_⟩
  apply LW (LZ xs V P) ha hs hv
  · rw [Zl,Qd,YA hs,Yx _ _ hs,he]
    exact not_or.mpr ⟨hp,lt_irrefl _⟩
  · exact List.all_eq_true.mp (List.all_eq_true.mp hc _ hz) _ hm
end OMA.S_oeis_a225557.Work.Parallel
namespace OMA.S_oeis_a225557.Work.Finish
def reflect (n:ℕ) (z:Zg):Zg:=
  ⟨z.sv,z.su,z.v0+(n:ℤ)-1,z.u0-(n:ℤ)+1⟩
lemma XX {n:ℕ}{z:Zg} (hz:z.valid):
    ZJ n (reflect n z)=ZJ n z∧
    ZK n (reflect n z)=2*(n:ℤ)-2-ZK n z:=by
  unfold ZJ ZK Uk reflect
  obtain ⟨hu,hv⟩:=hz
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> simp [hu,hv] <;> omega
lemma Va {n:ℕ} (z:Zg) (a:Square n):
    (reflect n z).u (Zm n false false true a)=z.v a∧
    (reflect n z).v (Zm n false false true a)=z.u a:=by
  have h:=a.2.isLt
  simp only [reflect,Zg.u,Zg.v,Qh,Qs,Zm,
    Equiv.coe_fn_mk,ZB,if_false,if_true,Bool.false_eq_true]
  constructor <;> congr 1 <;> omega
lemma Hb {n:ℕ}{z:Zg}{t:ℕ}{p:Position n}
    (hp:JR z t p) (ht:t≤1):
    JR (reflect n z) t (Zj false false true p):=by
  obtain ⟨i,a,b,h,ha,hb,hv,hw⟩:=hp
  let e:=Zm n false false true
  have h' : Qp (Zj false false true p) i (e a) (e b):=
    ⟨(ZZ _ _ _ _ _ _).mpr h.1,
      fun j hj=>(ZZ _ _ _ _ _ _).mpr (h.2.1 j hj),
      mt (Vu _ _ _ _ _).mp h.2.2⟩
  have hua:(reflect n z).u (e a)=z.v a:=(Va z a).1
  have hub:(reflect n z).u (e b)=z.v b:=(Va z b).1
  have hva:(reflect n z).v (e a)=z.u a:=(Va z a).2
  have hvb:(reflect n z).v (e b)=z.u b:=(Va z b).2
  interval_cases t
  · exact ⟨i,e a,e b,h',by omega,by omega,by omega,by omega⟩
  · exact ⟨_,e b,e a,UN h',by omega,by omega,by omega,by omega⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma Hc:
    ((List.range 5).all fun i=>
      (List.range 5).all fun j=>
        (List.range 13).all fun a=>
          (List.range 13).all fun b=>
            decide (Jb 0 ((a:ℤ)+1) ((b:ℤ)+1) ((i:ℤ)+1) ((j:ℤ)+1)≠0↔
              Jb 0 ((b:ℤ)+1) ((a:ℤ)+1) ((j:ℤ)+1) ((i:ℤ)+1)≠0))=true:=
  by decide +kernel
lemma Hd {t:ℕ} (ht:t≤1){a b c d:ℤ} (ha:1≤a) (hb:1≤b)
    (hc:1≤c∧c≤5) (hd:1≤d∧d≤5):
    Jb t (ZD a) (ZD b) c d≠0↔
      Jb t (ZD b) (ZD a) d c≠0:=by
  obtain ⟨i,_,he⟩:=UM (x:=c) ⟨hc.1,by omega⟩
  obtain ⟨j,_,hf⟩:=UM (x:=d) ⟨hd.1,by omega⟩
  obtain ⟨p,hp,hg⟩:=UM (VT ha)
  obtain ⟨q,hq,hh⟩:=UM (VT hb)
  have hi:i∈List.range 5:=List.mem_range.mpr (by omega)
  have hj:j∈List.range 5:=List.mem_range.mpr (by omega)
  have h:=List.all_eq_true.mp (List.all_eq_true.mp Hc i hi) j hj
  rw [he,hf,hg,hh]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq)
lemma XY {n:ℕ}{z:Zg}{t:ℕ}{p:Position n}
    (hs:QC z t p):
    QC (reflect n z) t (Zj false false true p):=by
  obtain ⟨hz,ht,hl,hp,ha,hb,hc,hd,hm⟩:=hs
  refine ⟨⟨hz.2,hz.1⟩,ht,(Jd _ _ _ _).mpr hl,Hb hp ht,?_⟩
  simp only [Zj,(Va z _).1,(Va z _).2]
  exact ⟨hb,ha,hd,hc,(Hd ht ha hb hc hd).mp hm⟩
lemma XZ {n:ℕ}{p:Position n} (h:Wins (Zj false false true p)):
    Wins p:=by
  obtain ⟨k,hk⟩:=h
  exact ⟨k,(Ya _ _ _ _ _).mp hk⟩
def turn (z:Zg):Zg:=⟨z.su,-z.sv,z.u0,z.v0+z.sv⟩
lemma He {z:Zg} (hz:z.valid):(turn z).valid:=
  ⟨hz.1,by change -z.sv=1∨-z.sv= -1;have:=hz.2;omega⟩
lemma YC {n:ℕ}{z:Zg} (hz:z.valid) (a:Square n):
    (turn z).v a = -1-z.v a:=by
  rcases hz.2 with h|h <;> simp [turn,Zg.v,h] <;> omega
lemma Hf {n:ℕ}{z:Zg} (hz:z.valid):
    ZJ n (turn z)=ZK n z - 1∧
    ZK n (turn z)=ZJ n z + 1:=by
  unfold ZJ ZK Uk turn
  rcases hz.2 with h|h <;> simp [h] <;> omega
lemma Hg {n:ℕ}{z:Zg}{p:Position n} (hz:z.valid)
    (hp:JR z 1 p):JR (turn z) 0 p:=by
  obtain ⟨i,a,b,h,ha,hb,hv,hw⟩:=hp
  refine ⟨i,a,b,h,ha,hb,?_,?_⟩ <;> rw [YC hz] <;> omega
def Straight (n:ℕ):Prop:=
  ∀ z p,QC (n:=n) z 0 p→ZJ n z=16→
    16≤ZK n z→ZK n z≤(n:ℤ)-1→Wins p
def Earlier (n:ℕ) (X:ℤ):Prop:=
  ∀ z t p,QC (n:=n) z t p→Jc n z→
    ZJ n z < X→Wins p
lemma Wa {n:ℕ} (h:Straight n){z:Zg}{t:ℕ}{p:Position n}
    (hs:QC z t p) (hx:ZJ n z=16)
    (hy:16≤ZK n z∧ZK n z≤2*(n:ℤ)-18):Wins p:=by
  obtain rfl:=(KT hs hx).1
  by_cases hn:ZK n z≤(n:ℤ)-1
  · exact h _ _ hs hx hy.1 hn
  obtain ⟨hX,hY⟩:=XX (n:=n) hs.1
  exact XZ (h _ _ (XY hs) (hX.trans hx) (by omega) (by omega))
structure View where
  X:ℤ
  Y:ℤ
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
def View.par (s:View):=(s.X%2).toNat
lemma View.parLe (s:View):s.par≤1:=by unfold par;omega
structure Realizes {n:ℕ} (z:Zg) (p:Position n) (s:View):Prop where
  frame:z.valid
  legal:p.legal
  pair:JR z s.par p
  file:ZJ n z=s.X
  rank:ZK n z=s.Y
  bu:z.u p.blackKing=s.a
  bv:z.v p.blackKing=s.b
  wu:z.u p.whiteKing=s.c
  wv:z.v p.whiteKing=s.d
def view {n:ℕ} (z:Zg) (p:Position n):View:=
  ⟨ZJ n z,ZK n z,z.u p.blackKing,z.v p.blackKing,
    z.u p.whiteKing,z.v p.whiteKing⟩
lemma Wb {n:ℕ}{z:Zg}{t:ℕ}{p:Position n}
    (hs:QC z t p):Realizes z p (view z p):=by
  have he:(view z p).par=t:=by
    unfold View.par view
    dsimp only
    rw [(Vr hs).1]
    simp
  refine ⟨hs.1,hs.2.2.1,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [he]
  exact hs.2.2.2.1
def Vb (s:View):Prop:=
  1≤ s.a∧1≤ s.b∧(1≤ s.c∧s.c≤5)∧(1≤ s.d∧s.d≤5)∧
  Jb s.par (ZD s.a) (ZD s.b) s.c s.d≠0
lemma Wc {n:ℕ}{z:Zg}{p:Position n}{s:View}
    (h:Realizes z p s) (hs:Vb s):QC z s.par p:=by
  refine ⟨h.frame,s.parLe,h.legal,h.pair,?_⟩
  rwa [h.bu,h.bv,h.wu,h.wv]
def Inside (n:ℕ) (x y a b:ℤ):Prop:=
  0≤x-a-b∧x-a-b < 2*(n:ℤ)∧0≤y-a+b∧y-a+b < 2*(n:ℤ)∧
  (x-a-b)%2=0∧(y-a+b)%2=0
lemma VG {n:ℕ}{z:Zg} (hz:z.valid) (p:Square n):
    Inside n (ZJ n z) (ZK n z) (z.u p) (z.v p):=by
  obtain ⟨hx,hy⟩:=UO hz p
  obtain ⟨ha,hb,_⟩:=KS z p
  unfold Inside
  omega
lemma Hh {n:ℕ} (z:Zg) (x y:Fin n):
    ∃ p:Square n,QM z p=x.val∧QN z p=y.val:=by
  let f:Fin n→Fin n:=ZB true
  have hf (a:Fin n):(n:ℤ)-1-(f a).val=a.val:=by
    have:=a.isLt
    simp [f,ZB]
    omega
  by_cases hu:z.su=1 <;> by_cases hv:z.sv=1
  · exact ⟨(x,y),by simp [QM,QN,hu,hv]⟩
  · exact ⟨(y,x),by simp [QM,QN,hu,hv]⟩
  · exact ⟨(f y,f x),by simp [QM,QN,hu,hv,hf]⟩
  · exact ⟨(f x,f y),by simp [QM,QN,hu,hv,hf]⟩
lemma RA {n:ℕ}{z:Zg} (hz:z.valid){a b:ℤ}
    (h:Inside n (ZJ n z) (ZK n z) a b):
    ∃ p:Square n,z.u p=a∧z.v p=b:=by
  unfold Inside at h
  let x:Fin n:=⟨((ZJ n z-a-b)/2).toNat,by omega⟩
  let y:Fin n:=⟨((ZK n z-a+b)/2).toNat,by omega⟩
  obtain ⟨p,hx,hy⟩:=Hh z x y
  obtain ⟨hu,hv⟩:=UO hz p
  refine ⟨p,?_⟩
  dsimp only [x,y] at hx hy
  omega
lemma Wd {n:ℕ}{z:Zg} (hz:z.valid){p q:Square n}
    (h:ZI (z.u q-z.u p) (z.v q-z.v p)):kingStep p q:=by
  have h' : p≠q:=by
    rintro rfl
    simp [ZI] at h
  refine ⟨h',(VW hz p q).mp ?_⟩
  simp only [ZI,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  simp only [Qi,abs_eq_max_neg]
  omega
lemma Hi {n:ℕ}{z:Zg} (hz:z.valid){p q:Square n}
    (h:¬Qi (z.u q) (z.v q) (z.u p) (z.v p)):
    p≠q∧¬kingStep p q:=by
  refine ⟨?_,?_⟩
  · rintro rfl
    simp [Qi] at h
  · exact fun hk=>h ((VW hz q p).mpr
      (by unfold distance;simpa [max_comm,min_comm,distance] using hk.2))
def Shot (a b c d e f:ℤ):Prop:=
  (a=e∧¬(c=e∧ZF f d b))∨(b=f∧¬(d=f∧ZF e c a))
def Attacked (t:ℕ) (a b c d:ℤ):Prop:=
  Shot a b c d 0 (-(t:ℤ))∨Shot a b c d (-1) ((t:ℤ)-1)
instance (t:ℕ) (a b c d:ℤ):Decidable (Attacked t a b c d):=by
  unfold Attacked Shot ZF
  infer_instance
lemma Hj {n:ℕ}{z:Zg} (hz:z.valid)
    {o a b c:Square n} (h:ZF (Zd o a) (Zd o b) (Zd o c)):
    ZF (z.u a) (z.u b) (z.u c):=by
  unfold ZF Zd at h
  unfold ZF Zg.u Qh
  rcases hz.1 with he|he <;> rw [he] <;> omega
lemma Hk {n:ℕ}{z:Zg} (hz:z.valid)
    {o a b c:Square n} (h:ZF (Zf o a) (Zf o b) (Zf o c)):
    ZF (z.v a) (z.v b) (z.v c):=by
  unfold ZF Zf at h
  unfold ZF Zg.v Qs
  rcases hz.2 with he|he <;> rw [he] <;> omega
lemma We {n:ℕ}{z:Zg}{p:Position n}{i:Fin 2}
    {b c q:Square n} (hz:z.valid) (hp:Qp p i b c) (hn:b≠q)
    (h:Shot (z.u q) (z.v q) (z.u p.whiteKing) (z.v p.whiteKing) (z.u b) (z.v b)):
    (landed p q).blackInCheck:=by
  have hne:i≠(if i=0 then 1 else 0):=by split <;> omega
  have hc:=hp.2.1 _ (Ne.symm hne)
  rcases h with ⟨he,h⟩|⟨he,h⟩
  · have hu:=(VU hz).mp he
    unfold Qh at hu
    refine KB hne hp.1 hc hp.2.2 hn (by unfold Zd;omega) ?_
    rintro ⟨he',hb⟩
    exact h ⟨(VU hz).mpr (by unfold Qh;unfold Zd at he';omega),
      Hk hz hb⟩
  · have hv:=(VV hz).mp he
    unfold Qs at hv
    refine KC hne hp.1 hc hp.2.2 hn (by unfold Zf;omega) ?_
    rintro ⟨he',hb⟩
    exact h ⟨(VV hz).mpr (by unfold Qs;unfold Zf at he';omega),
      Hj hz hb⟩
lemma Wf {n:ℕ}{z:Zg}{p:Position n}{t:ℕ}
    (hz:z.valid) (hp:JR z t p) (q:Square n)
    (hn:∀ i,p.bishop i≠some q)
    (h:Attacked t (z.u q) (z.v q) (z.u p.whiteKing) (z.v p.whiteKing)):
    (landed p q).blackInCheck:=by
  obtain ⟨i,a,b,hp,ha,hb,hc,hd⟩:=hp
  rcases h with h|h
  · apply We hz hp (fun e=>hn i (hp.1.trans (congrArg some e)))
    rwa [ha,hc]
  · have hp':=UN hp
    apply We hz hp' (fun e=>hn _ (hp'.1.trans (congrArg some e)))
    rwa [hb,hd]
lemma kept {n:ℕ}{p:Position n}{q:Square n} (hn:∀ i,p.bishop i≠some q):
    (landed p q).bishop=p.bishop:=by
  funext i
  simp [landed,hn]
lemma Hl {n:ℕ}{z:Zg}{p:Position n}{s:View}
    (h:Realizes z p s) (ha:Attacked s.par s.a s.b s.c s.d):p.blackInCheck:=by
  have hn:∀ i,p.bishop i≠some p.blackKing:=fun i hi=>(h.legal.2.2.1 i _ hi).2 rfl
  have he:landed p p.blackKing=p:=by
    have he:=kept hn
    cases p
    simp only [landed] at he ⊢
    rw [he]
  have hm:=Wf h.frame h.pair p.blackKing hn
  rw [h.bu,h.bv,h.wu,h.wv,he] at hm
  exact hm ha
def View.land (s:View) (u v:ℤ):View:={s with a:=s.a+u,b:=s.b+v}
def Vc (n:ℕ) (s:View):Prop:=
  Inside n s.X s.Y s.a s.b∧¬Qi s.a s.b s.c s.d
def Live (n:ℕ) (s:View):Prop:=
  Attacked s.par s.a s.b s.c s.d∨
    ∃ u v:ℤ,ZI u v∧Vc n (s.land u v)∧
      Qq (s.a+u) (s.b+v)
lemma Hm {n:ℕ}{z:Zg}{p:Position n}{s:View} (h:Realizes z p s)
    (hl:Live n s):p.blackInCheck∨∃ r,blackMove p r:=by
  rcases hl with hc|⟨u,v,hd,⟨hi,hn⟩,ht⟩
  · exact .inl (Hl h hc)
  right
  simp only [View.land] at hi hn
  rw [← h.file,← h.rank] at hi
  obtain ⟨q,hu,hv⟩:=RA h.frame hi
  refine To h.frame s.parLe h.pair h.legal (q:=q) ?_ ?_ ?_
  · apply Wd h.frame
    rwa [hu,hv,h.bu,h.bv,add_sub_cancel_left,add_sub_cancel_left]
  · rwa [hu,hv,h.wu,h.wv]
  · rwa [hu,hv]
lemma Hn {n:ℕ}{z:Zg}{p r:Position n}{s:View}
    (h:Realizes z p s) (hb:blackMove p r):
    ∃ u v:ℤ,ZI u v∧Vc n (s.land u v)∧
      (¬Qj s.par (s.a+u) (s.b+v)→
        ¬Attacked s.par (s.a+u) (s.b+v) s.c s.d∧Realizes z r (s.land u v)):=by
  let u:=z.u r.blackKing-z.u p.blackKing
  let v:=z.v r.blackKing-z.v p.blackKing
  have hu:s.a+u=z.u r.blackKing:=by unfold u;rw [h.bu];omega
  have hv:s.b+v=z.v r.blackKing:=by unfold v;rw [h.bv];omega
  have hw:=hb.2.1
  refine ⟨u,v,Tn h.frame hb.2.2.1,?_,?_⟩
  · simp only [Vc,View.land,hu,hv,← h.file,← h.rank,← h.wu,← h.wv,← hw]
    refine ⟨VG h.frame _,?_⟩
    intro hc
    apply hb.1.2.1
    exact ⟨hb.1.1,by unfold distance;simpa [distance,max_comm,min_comm] using
      (VW h.frame _ _).mp hc⟩
  intro hsafe
  have hn:∀ i,p.bishop i≠some r.blackKing:=by
    intro i hi
    obtain ⟨j,a,b,hp,ha,hb,hc,hd⟩:=h.pair
    rw [hu,hv] at hsafe
    exact hsafe (RX hp ⟨ha,hb⟩ ⟨hc,hd⟩ s.parLe i _ hi)
  have hl:=RO hb
  have he:r.bishop=p.bishop:=(congrArg Position.bishop hl).trans (kept hn)
  constructor
  · intro hit
    rw [hu,hv,← h.wu,← h.wv] at hit
    exact hb.2.2.2.2 (hl.symm ▸ Wf h.frame h.pair _ hn hit)
  · refine ⟨h.frame,hb.1,?_,h.file,h.rank,hu.symm,hv.symm,
      by rw [hw,h.wu];rfl,by rw [hw,h.wv];rfl⟩
    obtain ⟨j,a,b,hp,ha,hb,hc,hd⟩:=h.pair
    refine ⟨j,a,b,?_,ha,hb,hc,hd⟩
    unfold Qp
    rw [he]
    exact hp
def Won (n:ℕ) (s:View):Prop:=
  ∀ z (p:Position n),Realizes z p s→Wins p
lemma Ho {n:ℕ}{z:Zg}{p q:Position n}{s:View}
    (hw:whiteMove p q) (h:Realizes z q s) (hl:Live n s)
    (hall:∀ u v:ℤ,ZI u v→Vc n (s.land u v)→
      ¬Qj s.par (s.a+u) (s.b+v)∧
      (Attacked s.par (s.a+u) (s.b+v) s.c s.d∨Won n (s.land u v))):
    Wins p:=by
  apply Tb hw
  by_cases hex:∃ r,blackMove q r
  · refine .inr ⟨hex,?_⟩
    intro r hr
    obtain ⟨u,v,hd,ha,hh⟩:=Hn h hr
    obtain ⟨hn,hw'⟩:=hall u v hd ha
    obtain ⟨hno,hv⟩:=hh hn
    exact (hw'.resolve_left hno) z r hv
  · exact .inl ⟨(Hm h hl).resolve_right hex,hex⟩
def Free (s:View):Prop:=
  ¬Qi s.a s.b s.c s.d∧
  ¬Qj s.par s.a s.b∧¬Qj s.par s.c s.d
def Fits (n:ℕ) (s:View):Prop:=
  Inside n s.X s.Y s.c s.d∧Inside n s.X s.Y 0 (-(s.par:ℤ))∧
    Inside n s.X s.Y (-1) ((s.par:ℤ)-1)
def Playable {n:ℕ} (p:Position n) (s:View):=
  ∃ z q,whiteMove p q∧Realizes z q s
def View.walk (s:View) (u v:ℤ):={s with c:=s.c+u,d:=s.d+v}
lemma Hp {n:ℕ}{z:Zg}{p:Position n}{s:View}
    (h:Realizes z p s){u v:ℤ} (hd:ZI u v)
    (hf:Free (s.walk u v)) (hi:Fits n (s.walk u v)):Playable p (s.walk u v):=by
  obtain ⟨hn,_,hs⟩:=hf
  have hw:=hi.1
  simp only [View.walk,← h.file,← h.rank] at hw
  obtain ⟨q,hq,hr⟩:=RA h.frame hw
  have step:kingStep p.whiteKing q:=by
    apply Wd h.frame
    rwa [hq,hr,h.wu,h.wv,add_sub_cancel_left,add_sub_cancel_left]
  have hqk:=Hi (z:=z) (p:=q) (q:=p.blackKing) h.frame (by
    rw [h.bu,h.bv,hq,hr]
    exact hn)
  have hl:(KM p q).legal:=by
    refine ⟨hqk.1,hqk.2,?_,h.legal.2.2.2⟩
    intro j b hb
    refine ⟨?_,(h.legal.2.2.1 j b hb).2⟩
    change b≠q
    intro heq;subst b
    obtain ⟨i,a,d,hp,ha,hd,hv,hw⟩:=h.pair
    have he:=RX hp ⟨ha,hd⟩ ⟨hv,hw⟩ s.parLe j q hb
    rw [hq,hr] at he
    exact hs he
  refine ⟨z,KM p q,⟨hl,rfl,.inl ⟨step,rfl⟩⟩,h.frame,hl,?_,h.file,h.rank,h.bu,h.bv,hq,hr⟩
  obtain ⟨i,a,b,hp,ha,hb,hv,hw⟩:=h.pair
  exact ⟨i,a,b,⟨hp.1,hp.2⟩,ha,hb,hv,hw⟩
def Uw (z:Zg) (u v:ℤ):Zg:=
  ⟨z.su,z.sv,z.u0-z.su*u,z.v0-z.sv*v⟩
lemma Wg {n:ℕ}{z:Zg} (hz:z.valid) (u v:ℤ) (q:Square n):
    (Uw z u v).u q=z.u q - u∧(Uw z u v).v q=z.v q - v:=by
  obtain ⟨hu,hv⟩:=hz
  rcases hu with hu|hu <;> rcases hv with hv|hv <;>
    simp [Uw,Zg.u,Zg.v,hu,hv] <;> omega
lemma Wh {n:ℕ}{z:Zg} (hz:z.valid) (u v:ℤ):
    ZJ n (Uw z u v)=ZJ n z-u-v∧
    ZK n (Uw z u v)=ZK n z-u+v:=by
  obtain ⟨hu,hv⟩:=hz
  rcases hu with hu|hu <;> rcases hv with hv|hv <;>
    simp [Uw,ZJ,ZK,Uk,hu,hv] <;> omega
def View.cut (s:View) (u v:ℤ):View:=
  ⟨s.X-u-v,s.Y-u+v,s.a-u,s.b-v,s.c-u,s.d-v⟩
def JE (u v:ℤ):=((u=1∨u= -1)∧v=0)∨(u=0∧(v=1∨v= -1))
def Across {n:ℕ} (z:Zg) (b e:Square n):Prop:=
  ((z.u e=z.u b+2∧z.v e=z.v b)∨(z.u e=z.u b∧z.v e=z.v b+2))∨
  ((z.u e=z.u b-2∧z.v e=z.v b)∨(z.u e=z.u b∧z.v e=z.v b-2))
lemma Hq {n:ℕ}{z:Zg}{p:Position n}{i:Fin 2}
    {b c e:Square n} (hz:z.valid) (hLeg:p.legal) (hP:Qp p i b c)
    (heW:e≠p.whiteKing) (heB:e≠p.blackKing) (heC:e≠c)
    (h:Across z b e):
    whiteMove p (Jp p i e)∧Qp (Jp p i e) i e c:=by
  rcases h with h|h
  · exact KR hz hLeg hP heW heB heC h
  let z' : Zg:=⟨-z.su,-z.sv,z.u0,z.v0⟩
  have hz' : z'.valid:=by
    obtain ⟨hu,hv⟩:=hz
    unfold Zg.valid
    dsimp only [z']
    omega
  apply KR hz' hLeg hP heW heB heC
  have hu (q:Square n):z'.u q = -z.u q:=by simp [z',Zg.u]
  have hv (q:Square n):z'.v q = -z.v q:=by simp [z',Zg.v]
  rw [hu,hu,hv,hv]
  omega
lemma Hr {n:ℕ}{z:Zg}{p:Position n}{i:Fin 2}
    {a b e f:Square n} (hz:z.valid) (hl:p.legal) (hp:Qp p i a b)
    (hE:e≠p.whiteKing∧e≠p.blackKing) (hF:f≠p.whiteKing∧f≠p.blackKing)
    (hne:e≠f) (h:(Across z a e∧b=f)∨(Across z b e∧a=f)∨
      (Across z a f∧b=e)∨(Across z b f∧a=e)):
    ∃ q j,whiteMove p q∧q.whiteKing=p.whiteKing∧Qp q j e f:=by
  have one {a b e:Square n}{k:Fin 2} (hp:Qp p k a b)
      (hs:e≠p.whiteKing∧e≠p.blackKing) (hne:e≠b) (h:Across z a e):
      ∃ q j,whiteMove p q∧q.whiteKing=p.whiteKing∧Qp q j e b:=by
    obtain ⟨hm,hq⟩:=Hq hz hl hp hs.1 hs.2 hne h
    exact ⟨_,_,hm,rfl,hq⟩
  rcases h with ⟨ha,rfl⟩|⟨hb,rfl⟩|⟨ha,rfl⟩|⟨hb,rfl⟩
  · exact one hp hE hne ha
  · exact one (UN hp) hE hne hb
  · obtain ⟨q,j,hm,hw,hq⟩:=one hp hF (Ne.symm hne) ha
    exact ⟨q,_,hm,hw,UN hq⟩
  · obtain ⟨q,j,hm,hw,hq⟩:=one (UN hp) hF (Ne.symm hne) hb
    exact ⟨q,_,hm,hw,UN hq⟩
lemma Hs {n:ℕ}{z:Zg}{a b e f:Square n}
    {t t' : ℕ}{u v:ℤ} (hz:z.valid) (hm:JE u v) (ht:t+t'=1)
    (ha:z.u a=0-u) (hb:z.u b = -1-u)
    (hc:z.v a = -(t:ℤ)-v) (hd:z.v b=(t:ℤ)-1-v)
    (he:z.u e=0) (hf:z.u f = -1)
    (hg:z.v e = -(t':ℤ)) (hh:z.v f=(t':ℤ)-1):
    (Across z a e∧b=f)∨(Across z b e∧a=f)∨
      (Across z a f∧b=e)∨(Across z b f∧a=e):=by
  have eq (p q:Square n):p=q↔z.u p=z.u q∧z.v p=z.v q:=
    ⟨by rintro rfl;exact ⟨rfl,rfl⟩,fun h=>Tl hz h.1 h.2⟩
  rw [eq b f,eq a f,eq b e,eq a e]
  simp only [Across,ha,hb,hc,hd,he,hf,hg,hh]
  have ht' : (t=0∧t' = 1)∨(t=1∧t' = 0):=by omega
  rcases hm with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    rcases ht' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
lemma Ht {n:ℕ}{z:Zg}{p:Position n}{s:View}
    (h:Realizes z p s){u v:ℤ} (hm:JE u v)
    (hf:Free (s.cut u v)) (hi:Fits n (s.cut u v)):Playable p (s.cut u v):=by
  let t:=s.cut u v
  let z':=Uw z u v
  have hz:z'.valid:=h.frame
  have ht:s.par + t.par=1:=by
    unfold t View.par View.cut
    dsimp only
    unfold JE at hm
    omega
  have hX:ZJ n z' = t.X:=by
    rw [Wh h.frame u v |>.1,h.file]
    rfl
  have hY:ZK n z' = t.Y:=by
    rw [Wh h.frame u v |>.2,h.rank]
    rfl
  have hu (q:Square n):z'.u q=z.u q-u:=(Wg h.frame u v q).1
  have hv (q:Square n):z'.v q=z.v q-v:=(Wg h.frame u v q).2
  have hbu:z'.u p.blackKing=t.a:=by rw [hu,h.bu];rfl
  have hbv:z'.v p.blackKing=t.b:=by rw [hv,h.bv];rfl
  have hwu:z'.u p.whiteKing=t.c:=by rw [hu,h.wu];rfl
  have hwv:z'.v p.whiteKing=t.d:=by rw [hv,h.wv];rfl
  change Fits n t at hi
  obtain ⟨_,he,hf'⟩:=hi
  rw [← hX,← hY] at he hf'
  obtain ⟨e,heu,hev⟩:=RA hz he
  obtain ⟨f,hfu,hfv⟩:=RA hz hf'
  have free (q:Square n) (hq:Qj t.par (z'.u q) (z'.v q)):
      q≠p.whiteKing∧q≠p.blackKing:=by
    constructor
    · rintro rfl
      rw [hwu,hwv] at hq
      exact hf.2.2 hq
    · rintro rfl
      rw [hbu,hbv] at hq
      exact hf.2.1 hq
  have he':=free e (by
    unfold Qj
    have:=t.parLe
    omega)
  have hf'':=free f (by
    unfold Qj
    have:=t.parLe
    omega)
  obtain ⟨i,a,b,hp,ha,hb,hc,hd⟩:=h.pair
  have hshift:=Hs (a:=a) (b:=b) hz hm ht
    (by rw [hu,ha]) (by rw [hu,hb]) (by rw [hv,hc]) (by rw [hv,hd]) heu hfu hev hfv
  have hne:e≠f:=fun he=>by subst e;omega
  obtain ⟨q,j,hw,hk,hq⟩:=Hr hz h.legal hp he' hf'' hne hshift
  exact ⟨z',q,hw,hz,hw.1,⟨j,e,f,hq,heu,hfu,hev,hfv⟩,hX,hY,
    hw.2.1.symm ▸ hbu,hw.2.1.symm ▸ hbv,hk.symm ▸ hwu,hk.symm ▸ hwv⟩
def View.transposed (s:View):View:=
  ⟨s.Y-1,s.X+1,s.a,-1-s.b,s.c,-1-s.d⟩
lemma Wi {n:ℕ}{z:Zg}{p:Position n}{s:View}
    (h:Realizes z p s) (hy:s.Y=17):Realizes (turn z) p s.transposed:=by
  have he:s.par=1:=by
    obtain ⟨i,a,b,hp,ha,hb,hc,hd⟩:=h.pair
    have ht:=s.parLe
    have hr:=(UO h.frame a).2
    rw [h.rank,hy,ha,hc] at hr
    omega
  have he' : s.transposed.par=0:=by
    simp [View.transposed,View.par,hy]
  obtain ⟨hx,hy⟩:=Hf (n:=n) h.frame
  refine ⟨He h.frame,h.legal,?_,?_,?_,h.bu,?_,h.wu,?_⟩
  · rw [he']
    exact Hg h.frame (he ▸ h.pair)
  · rw [hx,h.rank];rfl
  · rw [hy,h.file];rfl
  · rw [YC h.frame,h.bv];rfl
  · rw [YC h.frame,h.wv];rfl
lemma Wj {n:ℕ}{s:View} (h:Straight n) (ha:Vb s)
    (hx:s.X=16) (hy:16≤ s.Y∧s.Y≤2*(n:ℤ)-18):Won n s:=by
  intro z p hp
  exact Wa h (Wc hp ha) (hp.file.trans hx) (hp.rank.symm ▸ hy)
lemma Hu {n:ℕ}{s:View} (h:Straight n) (ha:Vb s.transposed)
    (hx:15≤ s.X∧s.X≤2*(n:ℤ)-19) (hy:s.Y=17):Won n s:=by
  intro z p hp
  exact Wj h ha (by simp [View.transposed,hy])
    (by simp only [View.transposed];omega) _ _ (Wi hp hy)
lemma Hv {n:ℕ}{s:View}{X:ℤ} (he:Earlier n X)
    (ha:Vb s) (hx:16≤ s.X∧s.X < X∧X≤2*(n:ℤ)-50)
    (hy:19≤ s.Y∧s.Y≤2*(n:ℤ)-21):Won n s:=by
  intro z p hp
  apply he z s.par p (Wc hp ha)
  · unfold Jc
    rw [hp.file,hp.rank]
    omega
  · rw [hp.file];exact hx.2.1
structure Window where
  x:Bool
  y:Bool
structure Room (n:ℕ) (w:Window) (x y:ℤ):Prop where
  xlo:0≤x
  xhi:x+64 < 2*(n:ℤ)
  ylo:0≤y
  yhi:y+64 < 2*(n:ℤ)
  xe:x%2=0
  ye:y%2=0
  xf:w.x=false→x=0
  yf:w.y=false→y=0
def View.shift (s:View) (x y:ℤ):View:={s with X:=s.X+x,Y:=s.Y+y}
lemma RB {n:ℕ}{w:Window}{x y:ℤ} (h:Room n w x y) (s:View):
    (s.shift x y).par=s.par:=by
  simp only [View.shift,View.par]
  have:=h.xe
  omega
def Within (X Y a b:ℤ):Prop:=Inside 33 X Y a b∧X-a-b≤64∧Y-a+b≤64
def Pieces (s:View):Prop:=
  Within s.X s.Y s.c s.d∧Within s.X s.Y 0 (-(s.par:ℤ))∧
    Within s.X s.Y (-1) ((s.par:ℤ)-1)
lemma YD {n:ℕ}{w:Window}{x y X Y a b:ℤ}
    (hr:Room n w x y) (hi:Within X Y a b):Inside n (X+x) (Y+y) a b:=by
  obtain ⟨_,_,_,_,_,_,_,_⟩:=hr
  unfold Within Inside at hi
  unfold Inside
  omega
lemma Hw {n:ℕ}{w:Window}{x y:ℤ}{s:View}
    (hr:Room n w x y) (hi:Pieces s):Fits n (s.shift x y):=by
  rw [Fits,RB hr]
  exact ⟨YD hr hi.1,YD hr hi.2.1,YD hr hi.2.2⟩
def Witness (s:View) (u v:ℤ):Prop:=
  let a:=s.a+u
  let b:=s.b+v
  min 0 (s.X-s.a-s.b)≤ s.X-a-b∧s.X-a-b≤64∧
  min 0 (s.Y-s.a+s.b)≤ s.Y-a+b∧s.Y-a+b≤64∧
  ¬Qi a b s.c s.d∧Qq a b
instance (s:View) (u v:ℤ):Decidable (Witness s u v):=by
  unfold Witness;dsimp only;infer_instance
def Wk (s:View):=
  Vp.any fun (u,v)=>decide (Witness s u v)
lemma Hx {n:ℕ}{w:Window}{x y:ℤ}{s:View}{p:Position n}{z:Zg}
    (hr:Room n w x y) (hs:Realizes z p (s.shift x y)) (h:Wk s=true):
    Live n (s.shift x y):=by
  obtain ⟨⟨u,v⟩,hd,hw⟩:=List.any_eq_true.mp h
  have hm:Witness s u v:=of_decide_eq_true hw
  obtain ⟨hl,hx,hl',hy,hk,hf⟩:=hm
  have hi:=VG hs.frame p.blackKing
  rw [hs.file,hs.rank,hs.bu,hs.bv] at hi
  refine .inr ⟨u,v,hd,⟨?_,hk⟩,hf⟩
  simp only [Inside,View.shift,View.land] at hi ⊢
  have he:(u-v)%2=0:=by
    simp only [Vp,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hd
    omega
  obtain ⟨_,_,_,_,_,_,_,_⟩:=hr
  omega
def command:ℕ→Bool × ℤ × ℤ
  | 0=>(false,1,1)
  | 1=>(false,1,-1)
  | 2=>(false,-1,1)
  | 3=>(false,-1,-1)
  | 4=>(false,2,0)
  | 5=>(false,-2,0)
  | 6=>(false,0,2)
  | 7=>(false,0,-2)
  | 8=>(true,1,0)
  | 9=>(true,0,1)
  | 10=>(true,-1,0)
  | _=>(true,0,-1)
def run (m:Bool × ℤ × ℤ) (s:View):View:=
  if m.1 then s.cut m.2.1 m.2.2 else s.walk m.2.1 m.2.2
lemma YE (i:ℕ):
    let m:=command i
    if m.1 then JE m.2.1 m.2.2 else ZI m.2.1 m.2.2:=by
  by_cases h:i≤10
  · interval_cases i <;> simp [command,ZI,JE]
  · have hh:command i=(true,0,-1):=by unfold command;split <;> first | rfl | omega
    rw [hh]
    simp [JE]
lemma Hy {n:ℕ}{z:Zg}{p:Position n}{s:View}
    {w:Window}{x y:ℤ} (h:Realizes z p (s.shift x y)) (hr:Room n w x y)
    (i:ℕ) (hf:Free (run (command i) s)) (hi:Pieces (run (command i) s)):
    Playable p ((run (command i) s).shift x y):=by
  have hc:=YE i
  have hi':=Hw hr hi
  have hf' : Free ((run (command i) s).shift x y):=by
    unfold Free
    rw [RB hr]
    exact hf
  generalize command i=m at hc hi' hf' ⊢
  unfold run at hi' hf' ⊢
  cases m with
  | mk b r=>
    rcases r with ⟨u,v⟩
    cases b
    · exact Hp h hc hf' hi'
    · have he:(s.cut u v).shift x y=(s.shift x y).cut u v:=by
        simp [View.shift,View.cut,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
      change Playable p ((s.cut u v).shift x y)
      rw [he]
      apply Ht h hc
      · rw [← he];exact hf'
      · rw [← he];exact hi'
def placed (n:ℕ) (h:100≤n):Position n where
  whiteKing:=(⟨n/2,by omega⟩,⟨26,by omega⟩)
  blackKing:=(⟨n/2,by omega⟩,⟨n/2+2,by omega⟩)
  bishop:=fun i=>some (⟨n/2,by omega⟩,⟨25-i.val,by omega⟩)
lemma Wl {n:ℕ} (h:100≤n):Initial (placed n h):=by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,_,_,rfl,rfl,?_⟩
  · simp [placed,Prod.ext_iff,Fin.ext_iff];omega
  · intro hk
    have hy:=hk.2.2
    simp only [placed,distance] at hy
    omega
  · intro i b hi
    simp only [placed,Option.some.injEq] at hi
    subst b
    simp [placed,Prod.ext_iff,Fin.ext_iff]
    omega
  · intro i j b hi hj
    have he:=hi.trans hj.symm
    simp only [placed,Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq] at he
    omega
  · rintro ⟨i,b,hb,_,hd,_⟩
    simp only [placed,Option.some.injEq] at hb
    subst b
    simp only [distance,placed] at hd
    omega
  · change (n/2+25)%2≠(n/2+24)%2
    omega
lemma Hz {n:ℕ} (h:100≤n)
    (whole:∀ z t (q:Position n),QC z t q→Jc n z→Wins q):
    Wins (placed n h):=by
  let z:Zg:=⟨-1,1,(↑(n/2:ℕ):ℤ)+25,(↑(n/2:ℕ):ℤ)-25⟩
  have hs:QC z 0 (placed n h):=by
    have hi:=Wl h
    refine ⟨⟨Or.inr rfl,Or.inl rfl⟩,by decide,hi.1,?_,?_⟩
    · obtain ⟨a,b,ha,hb,hc⟩:=hi.2.2
      refine ⟨0,a,b,Tg ⟨ha,hb,hc⟩,?_⟩
      simp only [placed,Option.some.injEq] at ha hb
      subst a;subst b
      simp [Zg.u,Zg.v,z,Qh,Qs]
    · have hu:z.u (placed n h).whiteKing=1:=by
        simp [Zg.u,z,placed,Qh]
      have hv:z.v (placed n h).whiteKing=1:=by
        simp [Zg.v,z,placed,Qs]
      rw [hu,hv]
      refine ⟨?_,?_,by decide,by decide,Tk Tj ?_ ?_ ?_ ?_⟩
      all_goals simp [Zg.u,Zg.v,z,placed,Qh,Qs];omega
  have hb:Jc n z:=by
    simp [Jc,ZJ,ZK,Uk,z]
    omega
  exact whole z 0 _ hs hb
lemma HA {G₀ G₁ G₂ G:Zc→ℤ}{GA:ℤ→Zc→ℤ}
    {L:ℤ} (hL:1≤L)
    (hs:Up G₀ G₁ G₂) (ha:QP L 200 GA=true)
    (hg:Ja (QS G)=true)
    (hw:∀ n:ℕ,∀ h:100≤n,Wins (placed n h)):¬ YY:=by
  apply WJ (c:=551/200) (by norm_num)
  intro N
  let B:=max N 60000
  have hb:60000≤B:=le_max_right _ _
  have hn:B≤B^3:=le_self_pow₀ (by omega) (by decide)
  have hB:100≤B:=by omega
  have h:100≤B^3:=by omega
  have hi:=Wl h
  obtain ⟨a,hw⟩:=hw _ h
  obtain ⟨m,hm⟩:=WG hw
  have hle:=WI hi hm
  have ho:Opening (Ql hB) (placed _ h):=⟨hi.2.2,rfl,le_rfl⟩
  have hd:=Lu hB hL hs ha hg (Lo G) ho hm.1
  refine ⟨B^3,(le_max_left N 60000).trans hn,
    WO (e:=30000*B^2) (by omega) (by omega) ?_⟩
  rw [← mul_assoc,show B^3=B*B^2 by ring]
  exact Nat.mul_le_mul_right _ hb
end OMA.S_oeis_a225557.Work.Finish
namespace OMA.S_oeis_a225557.Work.Sweep
def On (i m:ℕ):=m.testBit i=true
lemma bor {i m n:ℕ}:On i (m ||| n)↔On i m∨On i n:=by
  simp [On]
lemma band {i m n:ℕ}:On i (m &&& n)↔On i m∧On i n:=by
  simp [On]
lemma inv {i f m:ℕ} (hf:On i f):On i (f ^^^ m)↔¬On i m:=by
  unfold On at *
  simp [hf]
def digit (i m:ℕ):ℤ:=if m.testBit i then 1 else 0
inductive Binary where
  | sign (m:ℕ)
  | bit (m:ℕ) (rest:Binary)
namespace Binary
def eval (i:ℕ):Binary→ℤ
  | sign m=>-digit i m
  | bit m r=>digit i m + 2*eval i r
def top:Binary→ℕ
  | sign m=>m
  | bit _ r=>top r
lemma negative (i:ℕ) (x:Binary):On i x.top↔eval i x < 0:=by
  induction x with
  | sign m=>simp [On,top,eval,digit];split <;> simp_all
  | bit m r ih=>
    rw [top,ih,eval]
    unfold digit
    split <;> omega
def flip (f:ℕ):Binary→Binary
  | sign m=>sign (f ^^^ m)
  | bit m r=>bit (f ^^^ m) (flip f r)
lemma flipped {i f:ℕ} (hf:On i f) (x:Binary):
    eval i (flip f x) = -1-eval i x:=by
  have hd (m):digit i (f ^^^ m)=1-digit i m:=by
    unfold On at hf
    simp [digit,hf]
    cases m.testBit i <;> decide
  induction x with
  | sign m=>rw [flip,eval,hd,eval];omega
  | bit m r ih=>rw [flip,eval,hd,ih,eval];omega
def carry (x y c:ℕ):=(x &&& y) ||| ((x ||| y) &&& c)
def VH (f x:ℕ):Binary→ℕ→Binary
  | sign y,c=>bit (x ^^^ y ^^^ c) (sign (carry x y (f ^^^ c)))
  | bit y r,c=>bit (x ^^^ y ^^^ c) (VH f x r (carry x y c))
def head:Binary→ℕ
  | sign y | bit y _=>y
def tail:Binary→Binary
  | sign y=>sign y
  | bit _ r=>r
def add (f:ℕ):Binary→Binary→ℕ→Binary
  | sign x,y,c=>VH f x y c
  | bit x r,y,c=>bit (x ^^^ y.head ^^^ c) (add f r y.tail (carry x y.head c))
lemma Wm (i x y c:ℕ):
    digit i (x ^^^ y ^^^ c) + 2*digit i (carry x y c) =
    digit i x + digit i y + digit i c:=by
  simp only [digit,carry,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> decide
lemma HB {i f:ℕ} (hf:On i f) (x:ℕ) (y:Binary) (c:ℕ):
    eval i (VH f x y c) = -digit i x + eval i y + digit i c:=by
  induction y generalizing c with
  | sign y=>
    unfold On at hf
    simp only [VH,eval,digit,carry,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,hf]
    cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> decide
  | bit y r ih=>
    rw [VH,eval,ih,eval]
    have:=Wm i x y c
    omega
lemma addition {i f:ℕ} (hf:On i f) (x y:Binary) (c:ℕ):
    eval i (add f x y c)=eval i x + eval i y + digit i c:=by
  induction x generalizing y c with
  | sign x=>exact HB hf x y c
  | bit x r ih=>
    have hy:eval i y=digit i y.head + 2*eval i y.tail:=by
      cases y <;> simp only [head,tail,eval];omega
    rw [add,eval,ih,eval]
    have:=Wm i x y.head c
    omega
def sub (f:ℕ) (x y:Binary):=add f x (flip f y) f
lemma YF {i f:ℕ} (hf:On i f) (x y:Binary):
    eval i (sub f x y)=eval i x - eval i y:=by
  rw [sub,addition hf,flipped hf]
  have h:digit i f=1:=if_pos hf
  omega
def lt (f:ℕ) (x y:Binary):=(sub f x y).top
lemma less {i f:ℕ} (hf:On i f) (x y:Binary):
    On i (lt f x y)↔eval i x < eval i y:=by
  rw [lt,negative,YF hf,sub_neg]
end Binary
open Parallel (tile Rn)
def pulse (w r:ℕ):=tile (w*2) r ((2^w-1) <<< w)
lemma HC {w r i:ℕ} (hw:0 < w) (hi:i < w*2*r):
    (pulse w r).testBit i=true↔i/w%2=1:=by
  have h:(2^w-1) <<< w < 2^(w*2):=by
    rw [Nat.shiftLeft_eq,mul_two,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  rw [pulse,Rn (by positivity) h hi,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,← Nat.mod_mul_right_div_self]
  rw [eq_comm (a:=_ / w),le_antisymm_iff,Nat.le_div_iff_mul_le hw,Nat.div_le_iff_le_mul_add_pred hw]
  omega
def column (N u r j:ℕ):=
  tile (u*r) (N/(u*r)) (pulse (u*2^j) (u*r/(u*2^j*2)+1) % 2^(u*r))
lemma HD {N u r i:ℕ} (hu:0 < u) (hr:0 < r)
    (hi:i < u*r*(N/(u*r))) (j:ℕ):
    (column N u r j).testBit i=(i/u%r).testBit j:=by
  have h:=Nat.mod_lt i (show 0 < u*r by positivity)
  apply Bool.eq_iff_iff.mpr
  rw [column,Rn (by positivity) (Nat.mod_lt _ (by positivity)) hi,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq,and_iff_right h,HC (by positivity),
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,← Nat.div_div_eq_div_mul]
  · rw [Nat.mod_mul_right_div_self]
  · exact h.trans (Nat.lt_mul_div_succ _ (by positivity))
def encode:ℕ→(ℕ→ℕ)→Binary
  | 0,_=>.sign 0
  | n+1,F=>.bit (F 0) (encode n fun j=>F (j+1))
lemma encoded {n x i:ℕ}{F:ℕ→ℕ} (hx:x < 2^n)
    (h:∀ j,(F j).testBit i=x.testBit j):
    Binary.eval i (encode n F)=x:=by
  induction n generalizing x F with
  | zero=>
    have:x=0:=by simpa using hx
    simp [encode,Binary.eval,digit,this]
  | succ n ih=>
    rw [pow_succ] at hx
    rw [encode,Binary.eval,ih (x:=x/2) (by omega) (fun j=>(h (j+1)).trans (Nat.testBit_succ x j))]
    simp only [digit,h,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq]
    split <;> omega
def coord (N u r:ℕ):=encode 5 (column N u r)
lemma HE {N u r i:ℕ} (hu:0 < u) (hr:0 < r)
    (hr' : r≤32) (hi:i < u*r*(N/(u*r))):
    Binary.eval i (coord N u r) = ↑(i/u%r):=
  encoded ((Nat.mod_lt _ hr).trans_le hr') (HD hu hr hi)
def lit (f n:ℕ):=encode 5 fun j=>if n.testBit j then f else 0
lemma literal {f i n:ℕ} (hf:On i f) (hn:n < 32):
    Binary.eval i (lit f n)=n:=by
  apply encoded hn
  intro j
  unfold On at hf
  split <;> simp_all
open Finish
structure Fields where
  f:ℕ
  X:Binary
  Y:Binary
  a:Binary
  b:Binary
  c:Binary
  d:Binary
namespace Fields
open Binary
def Js (g:Fields) (i:ℕ):View:=
  ⟨eval i g.X,eval i g.Y,eval i g.a,eval i g.b,eval i g.c,eval i g.d⟩
def zero:=sign 0
def one (g:Fields):=bit g.f zero
def Ux (g:Fields):=sign g.f
def par (g:Fields):=bit g.X.head zero
def plus (g:Fields) (x y:Binary):=add g.f x y 0
def minus (g:Fields) (x y:Binary):=sub g.f x y
def le (g:Fields) (x y:Binary):=g.f ^^^ lt g.f y x
def eq (g:Fields) (x y:Binary):=g.le x y &&& g.le y x
variable {i:ℕ}{g:Fields}
lemma QU (i:ℕ):eval i zero=0:=by simp [zero,eval,digit]
lemma Wn (h:On i g.f):eval i g.one=1:=by
  unfold On at h
  simp [one,eval,digit,h,QU]
lemma YG (h:On i g.f):eval i g.Ux = -1:=by
  unfold On at h
  simp [Ux,eval,digit,h]
lemma HF (g:Fields) (i:ℕ):eval i g.par = ↑(g.Js i).par:=by
  change digit i g.X.head + 2 * eval i zero=((eval i g.X % 2).toNat:ℤ)
  rw [QU,mul_zero,add_zero]
  have h:∀ m,digit i m=0∨digit i m=1:=by
    intro m;unfold digit;split <;> simp
  cases g.X with
  | sign m=>
    rw [head,eval]
    rcases h m with hh|hh <;> rw [hh] <;> decide
  | bit m r=>
    rw [head,eval]
    rcases h m with hh|hh <;> rw [hh] <;> omega
lemma YH (h:On i g.f) (x y):
    eval i (g.plus x y)=eval i x + eval i y:=by
  simp [plus,addition h,digit]
lemma Qn (h:On i g.f) (x y):
    eval i (g.minus x y)=eval i x - eval i y:=YF h x y
lemma Qz (h:On i g.f) (x y):On i (g.le x y)↔eval i x≤eval i y:=by
  rw [le,inv h,less h,not_lt]
lemma Uy (h:On i g.f) (x y):On i (g.eq x y)↔eval i x=eval i y:=by
  rw [eq,band,Qz h,Qz h,le_antisymm_iff]
def between (g:Fields) (x y z:Binary):=
  (lt g.f x y &&& lt g.f y z) ||| (lt g.f z y &&& lt g.f y x)
def aim (g:Fields) (x y:Binary):=
  (g.eq g.a x &&& (g.f ^^^ (g.eq g.c x &&& g.between y g.d g.b))) |||
  (g.eq g.b y &&& (g.f ^^^ (g.eq g.d y &&& g.between x g.c g.a)))
def attack (g:Fields):=
  g.aim zero (g.minus zero g.par) ||| g.aim g.Ux (g.minus g.par g.one)
lemma Wo (h:On i g.f):
    On i g.attack↔let s:=g.Js i;Attacked s.par s.a s.b s.c s.d:=by
  simp only [attack,aim,between,bor,band,inv h,Uy h,less h,Qn h,Wn h,YG h,
    QU,HF,zero_sub,Attacked,Shot,ZF]
  rfl
def contact (g:Fields):=
  let L:=g.minus g.a g.c
  let R:=g.minus g.b g.d
  let t:=g.plus g.one g.one
  g.le (g.plus L R) t &&& g.le (g.minus L R) t &&&
    g.le (g.minus R L) t &&& g.le (g.minus zero (g.plus L R)) t
lemma YI (h:On i g.f):
    On i g.contact↔let s:=g.Js i;Qi s.a s.b s.c s.d:=by
  simp only [contact,band,Qz h,YH h,Qn h,QU,Wn h,Js,Qi,
    abs_eq_max_neg]
  omega
def occupied (g:Fields) (x y:Binary):=
  (g.eq x zero ||| g.eq x g.Ux) &&& (g.eq y zero ||| g.eq y g.Ux)
lemma YJ (h:On i g.f) (x y:Binary) (e:¬On i (g.occupied x y)):
    ¬Qj (g.Js i).par (eval i x) (eval i y):=by
  simp only [occupied,band,bor,Uy h,QU,YG h] at e
  exact fun t=>e ⟨t.1,t.2.1⟩
def clear (g:Fields):=
  g.f ^^^ (g.eq g.a zero ||| g.eq g.a g.Ux ||| g.eq g.b zero ||| g.eq g.b g.Ux)
lemma HG (h:On i g.f):
    On i g.clear↔Qq (g.Js i).a (g.Js i).b:=by
  simp only [clear,inv h,bor,Uy h,QU,YG h,Js,Qq]
  tauto
end Fields
open Finish
lemma HH {n:ℕ}{s:View} (hs:Inside n s.X s.Y s.a s.b)
    (hx:s.X≤2*(n:ℤ)-20) (hy:17≤ s.Y∧s.Y≤2*(n:ℤ)-20)
    (ha:0≤ s.a) (hb: -4≤ s.b) (hc:s.c≤5) (hd:s.d≤5)
    (h:10≤ s.a∨10≤ s.b):Live n s:=by
  right
  unfold Inside at hs
  have ok {u v:ℤ} (d:ZI u v)
      (hi:Inside n s.X s.Y (s.a+u) (s.b+v))
      (ho:Qq (s.a+u) (s.b+v)):
      ∃ u v,ZI u v∧Vc n (s.land u v)∧
        Qq (s.a+u) (s.b+v):=by
    refine ⟨u,v,d,⟨hi,?_⟩,ho⟩
    have:=RV d
    simp only [View.land,Qi,abs_eq_max_neg]
    omega
  rcases h with h|h
  · by_cases h0:s.b=0
    · apply ok (u:=-1) (v:=1) (by unfold ZI;decide)
      all_goals simp only [Inside,Qq];omega
    by_cases h1:s.b=1
    · apply ok (u:=-2) (v:=0) (by unfold ZI;decide)
      all_goals simp only [Inside,Qq];omega
    apply ok (u:=-1) (v:=-1) (by unfold ZI;decide)
    all_goals simp only [Inside,Qq];omega
  · by_cases h0:s.a=0
    · apply ok (u:=1) (v:=-1) (by unfold ZI;decide)
      all_goals simp only [Inside,Qq];omega
    by_cases h1:10≤ s.a
    · apply ok (u:=-1) (v:=-1) (by unfold ZI;decide)
      all_goals simp only [Inside,Qq];omega
    apply ok (u:=0) (v:=-2) (by unfold ZI;decide)
    all_goals simp only [Inside,Qq];omega
open Finish Binary
def limit (strip:Bool):ℕ:=if strip then 794880 else 1935360
def inside (strip:Bool) (s:View):=
  (-2≤ s.c∧s.c≤5)∧(-2≤ s.d∧s.d≤5)∧
  if strip then
    (15≤ s.X∧s.X≤19)∧(17≤ s.Y∧s.Y≤20)∧
    (-2≤ s.a∧s.a≤20)∧(-6≤ s.b∧s.b≤20)
  else
    (3≤ s.X∧s.X≤16)∧(-4≤ s.Y-s.X∧s.Y-s.X≤18)∧
    (-2≤ s.a∧s.a≤17)∧(-2≤ s.X-s.a-s.b∧s.X-s.a-s.b≤14)∧
    (s.Y-s.X)%2=0∧(s.X-s.a-s.b)%2=0
def address (strip:Bool) (s:View):ℤ:=
  s.d+2+8*(s.c+2)+64*
  (if strip then s.b+6+27*(s.a+2+23*(s.Y-17+4*(s.X-15)))
   else (s.X-s.a-s.b)/2+1+9*(s.a+2+20*((s.Y-s.X)/2+2+12*(s.X-3))))
def index (strip:Bool) (s:View):=(address strip s).toNat
def Hit (strip:Bool) (s:View) (M:ℕ):=On (index strip s) M
def whole (strip:Bool):=2^limit strip - 1
lemma bounded {p:Bool}{s:View} (h:inside p s):
    0≤address p s∧address p s < (limit p:ℤ):=by
  cases p <;> simp only [inside,address,limit,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
lemma Qr {p:Bool}{s:View} (h:inside p s):Hit p s (whole p):=by
  have:=bounded h
  simp only [Hit,On,whole,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,index]
  omega
def grid (strip:Bool):Fields:=
  let f:=whole strip
  let col:=coord (limit strip)
  let c:=sub f (col 8 8) (lit f 2)
  let d:=sub f (col 1 8) (lit f 2)
  if strip then
    ⟨f,add f (col 158976 5) (lit f 15) 0,add f (col 39744 4) (lit f 17) 0,
      sub f (col 1728 23) (lit f 2),sub f (col 64 27) (lit f 6),c,d⟩
  else
    let X:=add f (col 138240 14) (lit f 3) 0
    let L:=sub f (col 11520 12) (lit f 2)
    let a:=sub f (col 576 20) (lit f 2)
    let r:=sub f (col 64 9) (lit f 1)
    ⟨f,X,add f X (bit 0 L) 0,a,sub f (sub f X a) (bit 0 r),c,d⟩
lemma HI (i:ℕ):digit i 0=0:=by simp [digit]
lemma Jj (p:Bool):(grid p).f=whole p:=by cases p <;> rfl
set_option maxHeartbeats 2000000 in
lemma ZU {p:Bool}{s:View} (h:inside p s):
    (grid p).Js (index p s)=s:=by
  have hi:index p s < limit p:=by have:=bounded h;unfold index;omega
  have he:(index p s:ℤ)=address p s:=Int.toNat_of_nonneg (bounded h).1
  have hf:On (index p s) (whole p):=Qr h
  have val (u r:ℕ) (hu:0 < u) (hr:0 < r) (hr' : r≤32)
      (e:limit p=u*r*(limit p/(u*r))):
      eval (index p s) (coord (limit p) u r) = ↑(index p s/u%r):=
    HE hu hr hr' (hi.trans_eq e)
  have numeral (n:ℕ) (hn:n < 32):=literal hf hn
  suffices ∀ v:View,v=s↔v.X=s.X∧v.Y=s.Y∧v.a=s.a∧v.b=s.b∧v.c=s.c∧v.d=s.d by
    apply (this _).mpr
    cases p <;>
      simp only [Fields.Js,grid,Bool.false_eq_true,ite_true,ite_false,YF hf,addition hf,
        numeral 1 (by decide),numeral 2 (by decide),numeral 3 (by decide),numeral 6 (by decide),
        numeral 15 (by decide),numeral 17 (by decide),eval,HI]
    · simp only [val 1 8 (by decide) (by decide) (by decide) (by decide),
        val 8 8 (by decide) (by decide) (by decide) (by decide),
        val 64 9 (by decide) (by decide) (by decide) (by decide),
        val 576 20 (by decide) (by decide) (by decide) (by decide),
        val 11520 12 (by decide) (by decide) (by decide) (by decide),
        val 138240 14 (by decide) (by decide) (by decide) (by decide)]
      simp only [inside,address,Bool.false_eq_true,ite_false] at h he
      change index false s < 1935360 at hi
      rw [Nat.mod_eq_of_lt (show index false s/138240 < 14 by omega)]
      have hx:(↑(index false s / 138240):ℤ)=s.X-3:=by omega
      have e₁:(↑(index false s / 11520):ℤ) =
          12*(s.X-3)+(s.Y-s.X)/2+2:=by omega
      have e₂:(↑(index false s / 576):ℤ) =
          20*↑(index false s / 11520)+s.a+2:=by omega
      have e₃:(↑(index false s / 64):ℤ) =
          9*↑(index false s / 576)+(s.X-s.a-s.b)/2+1:=by omega
      have e₄:(↑(index false s / 8):ℤ) =
          8*↑(index false s / 64)+s.c+2:=by omega
      simp only [Nat.mod_eq_sub_mul_div,Nat.div_div_eq_div_mul,show 11520*12=138240 by decide,
        show 576*20=11520 by decide,show 64*9=576 by decide,show 8*8=64 by decide,
        Nat.div_one]
      omega
    · simp only [val 1 8 (by decide) (by decide) (by decide) (by decide),
        val 8 8 (by decide) (by decide) (by decide) (by decide),
        val 64 27 (by decide) (by decide) (by decide) (by decide),
        val 1728 23 (by decide) (by decide) (by decide) (by decide),
        val 39744 4 (by decide) (by decide) (by decide) (by decide),
        val 158976 5 (by decide) (by decide) (by decide) (by decide)]
      simp only [inside,address,ite_true] at h he
      omega
  intro v;cases v;cases s;simp only [View.mk.injEq]
open Finish
def pull (d:ℤ) (m:ℕ):=
  if 0≤d then m >>> d.toNat else m <<< (-d).toNat
lemma pulled {p:Bool}{s t:View} (hs:inside p s) (ht:inside p t)
    {d:ℤ} (hd:address p t=address p s+d) (M:ℕ):
    Hit p s (pull d M)↔Hit p t M:=by
  have:=(bounded hs).1
  have:=(bounded ht).1
  unfold Hit On pull
  split
  · rw [Nat.testBit_shiftRight,show d.toNat+index p s=index p t by unfold index;omega]
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      and_iff_right (by unfold index;omega),
      show index p s-(-d).toNat=index p t by unfold index;omega]
def offset (p:Bool) (x y a b c d:ℤ):=
  d+8*c+64*(if p then b+27*(a+23*(y+4*x)) else
    (x-a-b)/2+9*(a+20*((y-x)/2+12*x)))
def jump (p:Bool) (u v:ℤ):=offset p 0 0 u v 0 0
lemma jumped {p:Bool}{s:View} (hs:inside p s){u v:ℤ}
    (ht:inside p (s.land u v)) (m:ℕ):
    Hit p s (pull (jump p u v) m)↔Hit p (s.land u v) m:=by
  apply pulled hs ht
  cases p <;> simp only [jump,offset,address,View.land,inside,
    Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;> omega
def stride (p:Bool) (m:Bool × ℤ × ℤ):=
  let u:=m.2.1
  let v:=m.2.2
  if m.1 then offset p (-u-v) (-u+v) (-u) (-v) (-u) (-v)
  else offset p 0 0 0 0 u v
lemma stepped {p:Bool}{s:View} (hs:inside p s){m:Bool × ℤ × ℤ}
    (ht:inside p (run m s)) (M:ℕ):
    Hit p s (pull (stride p m) M)↔Hit p (run m s) M:=by
  apply pulled hs ht
  rcases m with ⟨b,u,v⟩
  cases p <;> cases b <;> simp only [stride,run,offset,address,View.cut,View.walk,
    Bool.false_eq_true,ite_false,ite_true] <;> omega
def Uz {α:Type} (f:α→ℕ):List α→ℕ
  | []=>0
  | a::l=>f a ||| Uz f l
lemma YK {α:Type} (i:ℕ) (f:α→ℕ) (l:List α):
    On i (Uz f l)↔∃ a∈l,On i (f a):=by
  induction l with
  | nil=>simp [On,Uz]
  | cons a l ih=>simp [Uz,bor,ih]
open Finish Binary
namespace Fields
def file (g:Fields):=g.minus (g.minus g.X g.a) g.b
def rank (g:Fields):=g.plus (g.minus g.Y g.a) g.b
def YL (g:Fields):=g.le zero g.file &&& g.le zero g.rank
def YM (g:Fields) (p:Bool) (W:ℕ):=
  g.contact ||| (if p then 0 else g.f ^^^ g.YL) |||
    ((g.f ^^^ g.occupied g.a g.b) &&& (g.attack ||| W))
def possible (g:Fields):=g.clear &&& (g.f ^^^ g.contact)
end Fields
def YN (p:Bool) (s:View):=
  (p=true∨0≤ s.X-s.a-s.b∧0≤ s.Y-s.a+s.b)∧¬Qi s.a s.b s.c s.d
lemma HJ {p:Bool}{s:View} (hs:inside p s){W:ℕ}
    (h:Hit p s ((grid p).YM p W)) (hl:YN p s):
    ¬Qj s.par s.a s.b∧(Attacked s.par s.a s.b s.c s.d∨Hit p s W):=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  have he:=ZU hs
  simp only [Hit,Fields.YM,bor,band,Fields.YI hf,Fields.Wo hf,inv hf,he] at h
  rcases h with (h|h)|⟨hn,ha⟩
  · exact (hl.2 h).elim
  · split at h
    · simp [On] at h
    · next hp=>
      have hk:=hl.1.resolve_left hp
      simp only [inv hf,Fields.YL,band,Fields.Qz hf,Fields.QU,Fields.file,
        Fields.rank,Fields.YH hf,Fields.Qn hf] at h
      rw [← he] at hk
      exact (h hk).elim
  · refine ⟨?_,ha⟩
    rw [← he]
    exact Fields.YJ hf _ _ hn
lemma HK {p:Bool}{s:View} (hs:inside p s)
    (h:Hit p s (grid p).possible):
    Qq s.a s.b∧¬Qi s.a s.b s.c s.d:=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  simpa only [Hit,Fields.possible,band,Fields.HG hf,inv hf,Fields.YI hf,ZU hs] using h
def Jk (p:Bool) (s:View):=
  if p then (0≤ s.a∧s.a≤18)∧(-4≤ s.b∧s.b≤18)
  else (0≤ s.a∧s.a≤15)∧(0≤ s.X-s.a-s.b∧s.X-s.a-s.b≤12)
lemma YO {p:Bool}{s:View} (hs:inside p s) (h:Jk p s)
    {u v:ℤ} (hd:ZI u v):inside p (s.land u v):=by
  simp only [ZI,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hd
  cases p <;> simp only [inside,Jk,View.land,Bool.false_eq_true,ite_true,ite_false] at * <;> omega
def answers (p:Bool) (W:ℕ):=
  let F:=whole p
  let bad:=F ^^^ (grid p).YM p W
  F ^^^ Uz (fun d=>pull (jump p d.1 d.2) bad) Vp
lemma HL {p:Bool}{s:View} (hs:inside p s) (h:Jk p s)
    {W:ℕ} (ha:Hit p s (answers p W)){u v:ℤ} (hd:ZI u v)
    (hl:YN p (s.land u v)):
    ¬Qj s.par (s.a+u) (s.b+v)∧
    (Attacked s.par (s.a+u) (s.b+v) s.c s.d∨Hit p (s.land u v) W):=by
  have ht:=YO hs h hd
  apply HJ ht _ hl
  by_contra hn
  have hf:On (index p s) (whole p):=Qr hs
  rw [answers,Hit,inv hf,YK] at ha
  exact ha ⟨(u,v),hd,(jumped hs ht _).mpr ((inv (Qr ht)).mpr hn)⟩
open Finish Binary
def Vd (p:Bool) (s:View):=p=true∧(10≤ s.a∨10≤ s.b)
def leave (p:Bool) (g:Fields):=
  if p then g.le (lit g.f 10) g.a ||| g.le (lit g.f 10) g.b else 0
lemma HM {p:Bool}{s:View} (hs:inside p s):
    Hit p s (leave p (grid p))↔Vd p s:=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  unfold Hit leave Vd
  split
  · next h=>
    subst p
    simp only [bor,Fields.Qz hf,literal hf (by decide:10 < 32),true_and]
    conv=>rhs;rw [← ZU hs]
    rfl
  · next h=>simp [h,On]
def Wp (p:Bool) (g:Fields) (d:ℤ × ℤ):=
  pull (jump p d.1 d.2) g.possible &&&
    (if d.1+d.2≤0 then g.f else g.le (lit g.f 2) g.file) &&&
    (if d.1-d.2≤0 then g.f else g.le (lit g.f 2) g.rank)
def escape (p:Bool) (g:Fields):=
  leave p g ||| g.attack ||| Uz (Wp p g) Vp
lemma HN {p:Bool}{s:View} (hs:inside p s) (hb:Jk p s)
    (hm:0≤ s.Y∧(p=true∨0≤ s.b∧s.b≤15))
    (h:Hit p s (escape p (grid p))):
    Vd p s∨Attacked s.par s.a s.b s.c s.d∨Wk s=true:=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  rw [Hit,escape,bor,bor,Fields.Wo hf,ZU hs,YK] at h
  rcases h with (h|h)|⟨⟨u,v⟩,hd,h⟩
  · exact Or.inl ((HM hs).mp h)
  · exact .inr (.inl h)
  right;right
  refine List.any_eq_true.mpr ⟨(u,v),hd,decide_eq_true ?_⟩
  have hland:=YO hs hb hd
  rw [Wp,band,band] at h
  obtain ⟨⟨h,hx⟩,hy⟩:=h
  obtain ⟨ht,hc⟩:=HK hland ((jumped hs hland _).mp h)
  have hx' : u+v≤0∨2≤ s.X-s.a-s.b:=by
    split at hx
    · left;assumption
    · right
      rw [Fields.Qz hf,literal hf (by decide:2 < 32),Fields.file,
        Fields.Qn hf,Fields.Qn hf] at hx
      rw [← ZU hs];exact hx
  have hy' : u-v≤0∨2≤ s.Y-s.a+s.b:=by
    split at hy
    · left;assumption
    · right
      rw [Fields.Qz hf,literal hf (by decide:2 < 32),Fields.rank,
        Fields.YH hf,Fields.Qn hf] at hy
      rw [← ZU hs];exact hy
  have hh: -2≤u+v∧u+v≤2∧ -2≤u-v∧u-v≤2:=by
    simp only [Vp,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hd
    omega
  refine ⟨?_,?_,?_,?_,hc,ht⟩
  all_goals cases p <;>
    simp only [inside,Jk,Bool.false_eq_true,ite_false,ite_true] at hs hb hm <;> omega
namespace Fields
def even (g:Fields) (x:Binary):=g.f ^^^ x.head
lemma Wq {i:ℕ}{g:Fields} (h:On i g.f) (x:Binary):
    On i (g.even x)↔eval i x % 2=0:=by
  rw [even,inv h]
  cases x with
  | sign m=>simp only [On,head,eval,digit];cases m.testBit i <;> decide
  | bit m r=>
    simp only [On,head,eval,digit]
    cases m.testBit i <;> simp
def RC (g:Fields):=
  let u:=g.minus g.X g.c
  g.le g.d u &&& g.le (g.minus g.c g.d) g.Y &&& g.le zero g.Y &&&
  g.even (g.minus u g.d) &&& g.even (g.minus g.Y g.X)
def free (g:Fields):=
  g.f ^^^ (g.occupied g.a g.b ||| g.occupied g.c g.d ||| g.contact)
end Fields
lemma HO {p:Bool}{s:View} (hs:inside p s)
    (h:Hit p s (grid p).free):Free s:=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  simp only [Hit,Fields.free,inv hf,bor,Fields.YI hf] at h
  rw [← ZU hs]
  exact ⟨fun hn=>h (.inr hn),Fields.YJ hf _ _ (fun hn=>h (.inl (.inl hn))),
    Fields.YJ hf _ _ (fun hn=>h (.inl (.inr hn)))⟩
lemma HP {p:Bool}{s:View} (hs:inside p s)
    (h:Hit p s (grid p).RC):Pieces s∧0≤ s.Y:=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  simp only [Hit,Fields.RC,band,Fields.Wq hf,Fields.Qz hf,Fields.Qn hf,Fields.QU] at h
  have ht:((s.d≤ s.X-s.c∧s.c-s.d≤ s.Y)∧0≤ s.Y)∧(s.X-s.c-s.d)%2=0:=by
    rw [← ZU hs];exact h.1
  have hy:(s.Y-s.X)%2=0:=by rw [← ZU hs];exact h.2
  refine ⟨?_,ht.1.2⟩
  simp only [Pieces,Within,Inside,View.par]
  cases p <;> simp only [inside,Bool.false_eq_true,ite_false,ite_true] at hs <;> omega
open Finish Binary
namespace Fields
def bounds (g:Fields) (x:Binary) (l u:Binary):=g.le l x &&& g.le x u
def interval (g:Fields) (x:Binary) (l u:ℕ):=g.bounds x (lit g.f l) (lit g.f u)
def YP (g:Fields) (p:Bool):=
  if p then g.interval g.a 0 18 &&& g.bounds g.b (g.minus zero (lit g.f 4)) (lit g.f 18)
  else g.interval g.a 0 15 &&& g.interval g.b 0 15 &&& g.interval g.file 0 12
def YQ (g:Fields) (p:Bool):=
  if p then g.interval g.a 1 17 &&& g.bounds g.b (g.minus zero (lit g.f 4)) (lit g.f 17)
  else g.interval g.a 1 15 &&& g.interval g.b 1 15 &&& g.interval g.file 0 12 &&&
    g.YL &&& g.free &&& g.RC
def guard (g:Fields) (x:Binary) (l h d:ℤ):=
  if d=0 then g.f
  else if d < 0 then
    if 0≤l-d then g.le (lit g.f (l-d).toNat) x
    else g.le (g.minus zero (lit g.f (d-l).toNat)) x
  else g.le x (lit g.f (h-d).toNat)
def allowed (g:Fields) (p:Bool) (m:Bool × ℤ × ℤ):=
  let u:=m.2.1
  let v:=m.2.2
  if m.1 then
    g.guard g.c (-2) 5 (-u) &&& g.guard g.d (-2) 5 (-v) &&&
      (if p then g.guard g.X 15 19 (-u-v) &&& g.guard g.Y 17 20 (-u+v)
       else g.guard g.X 3 16 (-u-v) &&& g.guard (g.minus g.Y g.X) (-4) 18 (2*v))
  else g.guard g.c (-2) 5 u &&& g.guard g.d (-2) 5 v
variable {i:ℕ}{g:Fields}
lemma YR (hf:On i g.f) (x l h):
    On i (g.bounds x l h)↔eval i l≤eval i x∧eval i x≤eval i h:=by
  rw [bounds,band,Qz hf,Qz hf]
lemma QV (hf:On i g.f) (x){l h:ℕ} (hl:l < 32) (hh:h < 32):
    On i (g.interval x l h)↔↑l≤eval i x∧eval i x≤↑h:=by
  rw [interval,YR hf,literal hf hl,literal hf hh]
lemma kept (hf:On i g.f){x:Binary}{l h d:ℤ} (hl: -4≤l∧l≤17)
    (hh:5≤h∧h≤20) (hd: -2≤d∧d≤2)
    (hx:l≤eval i x∧eval i x≤h) (hc:On i (g.guard x l h d)):
    l≤eval i x+d∧eval i x+d≤h:=by
  unfold guard at hc
  split at hc
  · omega
  split at hc
  · split at hc
    · rw [Qz hf,literal hf (by omega:(l-d).toNat < 32)] at hc
      omega
    · rw [Qz hf,Qn hf,QU,literal hf (by omega:(d-l).toNat < 32)] at hc
      omega
  · rw [Qz hf,literal hf (by omega:(h-d).toNat < 32)] at hc
    omega
end Fields
def before (p:Bool) (s:View):=
  if p then (1≤ s.a∧s.a≤17)∧(-4≤ s.b∧s.b≤17)
  else (1≤ s.a∧s.a≤15)∧(0≤ s.X-s.a-s.b∧s.X-s.a-s.b≤12)
lemma HQ {p:Bool}{s:View} (hs:inside p s)
    (h:Hit p s ((grid p).YQ p)):before p s:=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  rw [← ZU hs]
  unfold Hit Fields.YQ at h
  cases p
  · simp only [Bool.false_eq_true,ite_false,band] at h
    have h':=h.1.1.1
    rw [Fields.QV hf _ (by decide) (by decide),Fields.QV hf _ (by decide) (by decide),
      Fields.QV hf _ (by decide) (by decide),Fields.file,Fields.Qn hf,Fields.Qn hf] at h'
    exact ⟨h'.1.1,h'.2⟩
  · rw [if_pos rfl,band,Fields.QV hf _ (by decide) (by decide),Fields.YR hf,
      Fields.Qn hf,Fields.QU,literal hf (by decide:4 < 32),literal hf (by decide:17 < 32)] at h
    exact h
lemma HR {p:Bool}{s:View} (hs:inside p s)
    (h:Hit p s ((grid p).YP p)):
    Jk p s∧(p=true∨0≤ s.b∧s.b≤15):=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  rw [← ZU hs]
  unfold Hit Fields.YP at h
  cases p
  · rw [if_neg (by decide),band,band,Fields.QV hf _ (by decide) (by decide),
      Fields.QV hf _ (by decide) (by decide),Fields.QV hf _ (by decide) (by decide),
      Fields.file,Fields.Qn hf,Fields.Qn hf] at h
    exact ⟨⟨h.1.1,h.2⟩,.inr h.1.2⟩
  · rw [if_pos rfl,band,Fields.QV hf _ (by decide) (by decide),Fields.YR hf,
      Fields.Qn hf,Fields.QU,literal hf (by decide:4 < 32),literal hf (by decide:18 < 32)] at h
    exact ⟨h,.inl rfl⟩
def allow (s:View) (p:Bool) (m:Bool × ℤ × ℤ):=
  Hit p s ((grid p).allowed p m)
lemma HS {p:Bool}{s:View}{m:Bool × ℤ × ℤ}
    (hs:inside p s) (hb:before p s)
    (hd:if m.1 then JE m.2.1 m.2.2 else ZI m.2.1 m.2.2)
    (h:allow s p m):inside p (run m s):=by
  have hf:On (index p s) (grid p).f:=by rw [Jj];exact Qr hs
  have rule:=@Fields.kept _ _ hf
  have eX:eval (index p s) (grid p).X=s.X:=congrArg View.X (ZU hs)
  have eY:eval (index p s) (grid p).Y=s.Y:=congrArg View.Y (ZU hs)
  have ec:eval (index p s) (grid p).c=s.c:=congrArg View.c (ZU hs)
  have ed:eval (index p s) (grid p).d=s.d:=congrArg View.d (ZU hs)
  have hc:=hs.1
  have hd':=hs.2.1
  rcases m with ⟨b,u,v⟩
  cases b <;> simp only [allow,Hit,Fields.allowed,Bool.false_eq_true,ite_false,ite_true,band] at h hd
  · have:=RV hd
    have h₁:=rule (by decide) (by decide) (by omega) (by omega) h.1
    have h₂:=rule (by decide) (by decide) (by omega) (by omega) h.2
    exact ⟨by simp [run,View.walk];omega,by simp [run,View.walk];omega,hs.2.2⟩
  · unfold JE at hd
    have h₁:=rule (by decide) (by decide) (by omega) (by omega) h.1.1
    have h₂:=rule (by decide) (by decide) (by omega) (by omega) h.1.2
    cases p <;> simp only [inside,before,run,View.cut,Bool.false_eq_true,ite_false,ite_true,band] at hs h hb ⊢
    · have h₃:=rule (by decide) (by decide) (by omega) (by omega) h.2.1
      have h₄:=rule (by decide) (by decide) (by omega) (by rw [Fields.Qn hf];omega) h.2.2
      rw [Fields.Qn hf] at h₄
      omega
    · have h₃:=rule (by decide) (by decide) (by omega) (by omega) h.2.1
      have h₄:=rule (by decide) (by decide) (by omega) (by omega) h.2.2
      omega
def choices (p:Bool) (M:ℕ):=
  (grid p).YQ p &&& Uz (fun i=>
    (grid p).allowed p (command i) &&& pull (stride p (command i)) M) (List.range 12)
lemma pick {p:Bool}{s:View} (hs:inside p s){M:ℕ} (h:Hit p s (choices p M)):
    ∃ i,inside p (run (command i) s)∧Hit p (run (command i) s) M:=by
  rw [Hit,choices,band,YK] at h
  obtain ⟨hb,i,_,hi⟩:=h
  have ht:=HS hs (HQ hs hb) (YE i) (band.mp hi).1
  exact ⟨i,ht,(stepped hs ht M).mp (band.mp hi).2⟩
open Finish Binary
def Related (p:Bool) (k a b:ℤ):=
  a=b∨(p=true∧k≤a∧a≤b∧a%2=b%2)
structure Extends (p:Bool) (k:ℤ) (s t:View):Prop where
  X:s.X=t.X
  Y:s.Y=t.Y
  a:Related p k s.a t.a
  b:Related p k s.b t.b
  c:s.c=t.c
  d:s.d=t.d
lemma Extends.par {p k s t} (h:Extends p k s t):s.par=t.par:=by
  simp [View.par,h.X]
lemma Extends.eq {p k s t} (h:Extends p k s t)
    (h' : p=false∨(s.a < k∧s.b < k)):s=t:=by
  obtain ⟨hx,hy,ha,hb,hc,hd⟩:=h
  unfold Related at ha hb
  have ha' : s.a=t.a:=ha.resolve_right fun h=>
    h'.elim (fun e=>Bool.noConfusion (e.symm.trans h.1)) (fun e=>(not_lt.mpr h.2.1) e.1)
  have hb' : s.b=t.b:=hb.resolve_right fun h=>
    h'.elim (fun e=>Bool.noConfusion (e.symm.trans h.1)) (fun e=>(not_lt.mpr h.2.1) e.2)
  cases s;cases t;rw [View.mk.injEq];exact ⟨hx,hy,ha',hb',hc,hd⟩
lemma Extends.moved {p s t} (h:Extends p 16 s t) (i:ℕ):
    Extends p 15 (run (command i) s) (run (command i) t):=by
  have hd:=YE i
  obtain ⟨hx,hy,ha,hb,hc,hd'⟩:=h
  generalize command i=m at *
  rcases m with ⟨z,u,v⟩
  unfold Related at ha hb
  cases p <;> cases z <;> simp only [run,View.walk,View.cut,Bool.false_eq_true,ite_false,ite_true,JE] at hd ⊢
  all_goals constructor <;> simp only [Related,Bool.false_eq_true,false_and,or_false,true_and] at ha hb ⊢ <;> omega
lemma Extends.replied {p s t} (h:Extends p 15 s t){u v:ℤ} (hd:ZI u v):
    Extends p 13 (s.land u v) (t.land u v):=by
  obtain ⟨hx,hy,ha,hb,hc,hd'⟩:=h
  have:=RV hd
  unfold Related at ha hb
  refine ⟨hx,hy,?_,?_,hc,hd'⟩
  all_goals cases p <;> simp only [View.land,Related,Bool.false_eq_true,false_and,or_false,true_and] at ha hb ⊢ <;> omega
lemma Ve {p:Bool}{k a b:ℤ} (ha:Related p k a b) (hk:13≤k)
    {c:ℤ} (hc:c≤5):(a=c↔b=c)∧(c<a↔c<b)∧(a<c↔b<c):=by
  unfold Related at ha
  omega
lemma Extends.contact {p k s t} (h:Extends p k s t) (hk:13≤k)
    (hc:s.c≤5) (hd:s.d≤5):
    Qi s.a s.b s.c s.d↔Qi t.a t.b t.c t.d:=by
  obtain ⟨_,_,ha,hb,hc',hd'⟩:=h
  unfold Related at ha hb
  simp only [Qi,abs_eq_max_neg]
  omega
lemma Extends.bishop {p k s t} (h:Extends p k s t) (hk:13≤k):
    Qj s.par s.a s.b↔Qj t.par t.a t.b:=by
  rw [h.par]
  obtain ⟨_,_,ha,hb,_,_⟩:=h
  unfold Related at ha hb
  unfold Qj
  omega
lemma Extends.attack {p k s t} (h:Extends p k s t) (hk:13≤k)
    (hc:s.c≤5) (hd:s.d≤5):
    Attacked s.par s.a s.b s.c s.d↔Attacked t.par t.a t.b t.c t.d:=by
  have hp:=s.parLe
  have eq (x y:ℤ) (hx:x≤5) (hy:y≤5):
      Shot s.a s.b s.c s.d x y↔Shot t.a t.b t.c t.d x y:=by
    simp only [Shot,ZF,← h.c,← h.d,(Ve h.a hk hx).1,(Ve h.b hk hy).1,
      (Ve h.b hk hd).2.1,(Ve h.b hk hd).2.2,(Ve h.a hk hc).2.1,
      (Ve h.a hk hc).2.2]
  rw [Attacked,Attacked,← h.par,eq _ _ (by omega) (by omega),eq _ _ (by omega) (by omega)]
lemma Extends.play {p s t} (h:Extends p 15 s t) (hc:s.c≤5) (hd:s.d≤5)
    (hf:Free s) (hi:Pieces s):Free t∧Pieces t:=by
  constructor
  · unfold Free at hf ⊢
    rw [← h.contact (by decide) hc hd,← h.bishop (by decide),← h.c,← h.d,← h.par]
    exact hf
  · unfold Pieces
    rw [← h.par,← h.X,← h.Y,← h.c,← h.d]
    exact hi
def Uf (p:Bool) (n:ℕ) (x y:ℤ):=Room n ⟨p,true⟩ x y
lemma Wr {p:Bool}{n:ℕ}{s t:View}{x y:ℤ} (h:Extends p 15 s t)
    (hr:Uf p n x y) (hs:inside p s) (hb:Jk p s) (hf:Vd p s)
    {z:Zg}{q:Position n} (hq:Realizes z q (t.shift x y)):Live n (t.shift x y):=by
  have hi:=VG hq.frame q.blackKing
  rw [hq.file,hq.rank,hq.bu,hq.bv] at hi
  obtain ⟨rfl,hf⟩:=hf
  have hx:=hr.xhi
  have hy:=hr.yhi
  have hy':=hr.ylo
  obtain ⟨hX,hY,ha,hb',hc,hd⟩:=h
  simp only [inside,Jk,Related,ite_true] at hs hb ha hb'
  apply HH hi <;> simp only [View.shift] <;> omega
lemma HT {p:Bool}{n:ℕ}{s t:View}{x y:ℤ} (h:Extends p 15 s t)
    (hr:Uf p n x y) (hs:inside p s) (hb:Jk p s)
    (hc:p=true∨y=0∨(16≤ s.Y∧0≤ s.b))
    {u v:ℤ} (hd:ZI u v) (ha:Vc n ((t.shift x y).land u v)):
    YN p (s.land u v):=by
  refine ⟨?_,fun hc=>ha.2 (((h.replied hd).contact (by decide) hs.1.2 hs.2.1.2).mp hc)⟩
  cases p
  · have hx:=hr.xf rfl
    obtain rfl:=h.eq (.inl rfl)
    have hi:=ha.1
    have hv:u-v≤2:=by
      simp only [ZI,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hd
      omega
    simp only [inside,Jk,Bool.false_eq_true,ite_false,View.land,View.shift,Inside] at hi hs hb hc ⊢
    right
    constructor
    · omega
    rcases hc with hf|h0|⟨hY,hb'⟩
    · contradiction
    · omega
    · omega
  · exact .inl rfl
open Finish Binary
def ready (p high:Bool):=
  let g:=grid p
  g.YP p &&& g.RC &&& g.free &&& escape p g &&&
    (if high then g.le (lit g.f 16) g.Y else g.f)
def Covers (p:Bool) (n:ℕ) (x y k:ℤ) (M:ℕ):Prop:=
  ∀ s:View,inside p s→Hit p s M→
    ∀ t:View,Extends p k s t→Won n (t.shift x y)
lemma HU {p:Bool}{n:ℕ}{s t:View}{x y:ℤ}
    (hr:Uf p n x y) (hs:inside p s) (h:Extends p 15 s t)
    (hb:Jk p s) (hm:0≤ s.Y∧(p=true∨0≤ s.b∧s.b≤15))
    (he:Hit p s (escape p (grid p)))
    {z:Zg}{q:Position n} (hq:Realizes z q (t.shift x y)):Live n (t.shift x y):=by
  rcases HN hs hb hm he with hf|he'
  · exact Wr h hr hs hb hf hq
  by_cases hf:Vd p s
  · exact Wr h hr hs hb hf hq
  unfold Vd at hf
  have hst:=h.eq (by cases p <;> simp_all only [Bool.false_eq_true,not_false_eq_true,
    true_and,false_and,true_or,false_or];omega)
  subst t
  rcases he' with h'|h'
  · left
    rw [RB hr]
    exact h'
  · exact Hx hr hq h'
def advance (p high:Bool) (W:ℕ):=choices p (ready p high &&& answers p W)
lemma HV {p high:Bool}{n:ℕ}{x y:ℤ}{W:ℕ}
    (hr:Uf p n x y) (hy:p=true∨y=0∨high=true)
    (hw:Covers p n x y 13 W):Covers p n x y 16 (advance p high W):=by
  intro s hs hc r h z q hq
  obtain ⟨i,ht,hg⟩:=pick hs hc
  have hm:=h.moved i
  generalize run (command i) s=t at ht hg hm
  rw [Hit,band,ready,band,band,band,band] at hg
  obtain ⟨⟨⟨⟨⟨hb,hf⟩,hl⟩,he⟩,hy'⟩,ha⟩:=hg
  obtain ⟨hb,hb'⟩:=HR ht hb
  obtain ⟨hi,hlo⟩:=HP ht hf
  obtain ⟨hF,hI⟩:=hm.play ht.1.2 ht.2.1.2 (HO ht hl) hi
  obtain ⟨z',q',hmove,hq'⟩:=Hy hq hr i hF hI
  apply Ho hmove hq' (HU hr ht hm hb ⟨hlo,hb'⟩ he hq')
  intro u v hd hav
  have hbound:p=true∨y=0∨16≤t.Y∧0≤t.b:=by
    by_cases hp:p=true
    · exact .inl hp
    right
    rcases hy.resolve_left hp with h0|hh
    · exact .inl h0
    have hf:On (index p t) (grid p).f:=by rw [Jj];exact Qr ht
    rw [if_pos hh,Fields.Qz hf,literal hf (by decide:16 < 32)] at hy'
    right
    refine ⟨?_,(hb'.resolve_left hp).1⟩
    rw [← ZU ht]
    exact hy'
  have he':=HT hm hr ht hb hbound hd hav
  obtain ⟨hno,hnext⟩:=HL ht hb ha hd he'
  have hext:=hm.replied hd
  rw [RB hr]
  refine ⟨fun e=>hno ((hext.bishop (by decide)).mpr e),?_⟩
  rcases hnext with h'|h'
  · exact Or.inl ((hext.attack (by decide) ht.1.2 ht.2.1.2).mp h')
  · exact Or.inr (hw _ (YO ht hb hd) h' _ hext)
open Finish Binary
def ZX (z:ℤ):=if z < 16 then z else 16+z%2
lemma YS (z:ℤ):Related true 16 (ZX z) z:=by
  simp only [ZX,Related,true_and]
  split <;> omega
def widen (g:Fields) (x:Binary) (r:ℕ) (M:ℕ):=
  ((g.le x (lit g.f 17) &&& M) |||
    (g.interval x 18 19 &&& (M <<< (2*r))) |||
    (g.eq x (lit g.f 20) &&& (M <<< (4*r)))) &&&
  ((g.f ^^^ g.interval x 13 15) ||| (M >>> (2*r))) &&&
  ((g.f ^^^ g.eq x (lit g.f 13)) ||| (M >>> (4*r)))
lemma Ws {g:Fields}{x:Binary}{i r j M:ℕ} (hf:On i g.f)
    {a b:ℤ} (hx:eval i x=a) (h:Related true 13 a b) (hu:a≤20)
    (hj:(j:ℤ)=i+(ZX b-a)*r)
    (hm:On i (widen g x r M)):On j M:=by
  simp only [widen,band,bor,inv hf,Fields.QV hf _ (by decide:13 < 32) (by decide:15 < 32),
    Fields.QV hf _ (by decide:18 < 32) (by decide:19 < 32),
    Fields.Uy hf,Fields.Qz hf,literal hf (by decide:17 < 32),
    literal hf (by decide:20 < 32),literal hf (by decide:13 < 32),hx] at hm
  have hs:(ZX b-a=0∧a≤17)∨
      (ZX b-a= -2∧18≤a∧a≤19)∨
      (ZX b-a= -4∧a=20)∨
      (ZX b-a=2∧13≤a∧a≤15)∨
      (ZX b-a=4∧a=13):=by
    unfold Related ZX at *
    split <;> omega
  simp only [On,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq] at hm
  rcases hs with ⟨e,h'⟩|⟨e,h'⟩|⟨e,h'⟩|⟨e,h'⟩|⟨e,h'⟩ <;> rw [e] at hj
  · rw [show j=i by omega]
    exact hm.1.1.resolve_right (by omega) |>.resolve_right (by omega) |>.2
  · rw [show j=i-2*r by omega]
    exact (hm.1.1.resolve_right (by omega) |>.resolve_left (by omega)).2.2
  · rw [show j=i-4*r by omega]
    exact (hm.1.1.resolve_left (by omega)).2.2
  · rw [show j=2*r+i by omega]
    exact hm.1.2.resolve_left (by omega)
  · rw [show j=4*r+i by omega]
    exact hm.2.resolve_left (by omega)
def expand (p:Bool) (M:ℕ):=
  if p then
    let g:=grid true
    widen g g.a 1728 (widen g g.b 64 M)
  else M
lemma HW {p:Bool}{n:ℕ}{x y:ℤ}{M:ℕ}
    (h:Covers p n x y 16 M):Covers p n x y 13 (expand p M):=by
  intro s hs hm t ht
  cases p
  · obtain rfl:=ht.eq (.inl rfl)
    exact h s hs hm s ⟨rfl,rfl,.inl rfl,.inl rfl,rfl,rfl⟩
  let u:={s with a:=ZX t.a}
  let v:={u with b:=ZX t.b}
  have hu:inside true u:=by
    have ha:=ht.a
    simp only [u,inside,ite_true,ZX,Related] at hs ha ⊢
    split <;> omega
  have hv:inside true v:=by
    have hb:=ht.b
    simp only [v,inside,ite_true,ZX,Related,u] at hu hb ⊢
    split_ifs <;> omega
  apply h v hv _ t ⟨ht.X,ht.Y,YS _,YS _,ht.c,ht.d⟩
  have all {q:View} (hq:inside true q):On (index true q) (grid true).f:=
    Qr hq
  have he (q:View) (hq:inside true q):(index true q:ℤ)=address true q:=
    Int.toNat_of_nonneg (bounded hq).1
  refine Ws (r:=64) (M:=M) (all hu) (congrArg View.b (ZU hu)) ht.b hs.2.2.2.2.2.2 ?_ ?_
  · rw [he _ hu,he _ hv]
    simp only [address,ite_true,u,v]
    omega
  refine Ws (r:=1728) (all hs) (congrArg View.a (ZU hs)) ht.a hs.2.2.2.2.1.2 ?_ hm
  rw [he _ hu,he _ hs]
  simp only [address,ite_true,u]
  omega
open Finish Binary
def collect (p high:Bool) (M:ℕ):=M ||| expand p (advance p high M)
def search (p high:Bool) (M:ℕ):ℕ→ℕ
  | 0=>M
  | k+1=>collect p high (search p high M k)
lemma YT {p high:Bool}{n:ℕ}{x y:ℤ}{W:ℕ}
    (hr:Uf p n x y) (hy:p=true∨y=0∨high=true)
    (hw:Covers p n x y 13 W) (k:ℕ):
    Covers p n x y 13 (search p high W k):=by
  induction k with
  | zero=>exact hw
  | succ k ih=>
    intro s hs hm
    rw [search,collect,Hit,bor] at hm
    exact hm.elim (ih s hs) (HW (HV hr hy ih) s hs)
def included (p:Bool) (x y:ℕ):=x &&& (whole p ^^^ y) == 0
lemma YU {p:Bool}{x y:ℕ} (h:included p x y=true)
    {s:View} (hs:inside p s) (hx:Hit p s x):Hit p s y:=by
  by_contra hy
  have hf:On (index p s) (whole p):=Qr hs
  have hm:=band.mpr ⟨hx,(inv hf).mpr hy⟩
  rw [eq_of_beq h] at hm
  simp [On] at hm
def HX:=search false false 0 74
def layer:=(grid false).eq (grid false).Y (lit (whole false) 16)
def entry:=HX &&& layer
def uphill:=search false true entry 34
def repeats:=included false entry (pull 11520 uphill)
lemma HY {s:View} (hs:inside false s):Hit false s layer↔s.Y=16:=by
  have hf:On (index false s) (grid false).f:=Qr hs
  have hv:eval (index false s) (grid false).Y=s.Y:=congrArg View.Y (ZU hs)
  rw [Hit,layer,Fields.Uy hf,hv,← Jj,literal hf (by decide:16 < 32)]
  rfl
lemma HZ {s:View} (hs:inside false s) (hy:s.Y=16):
    inside false (s.shift 0 2)∧address false (s.shift 0 2)=address false s + 11520:=by
  simp only [inside,View.shift,address,Bool.false_eq_true,ite_false] at hs ⊢
  omega
lemma climb {n:ℕ} (hn:100≤n) (hc:repeats=true)
    (k:ℕ) (hk:2*(k:ℤ)≤n):Covers false n 0 (2*k) 13 entry:=by
  induction k with
  | zero=>
    have hr:Uf false n 0 0:=
      ⟨by decide,by omega,by decide,by omega,rfl,rfl,fun _=>rfl,by simp⟩
    have h0:Covers false n 0 0 13 0:=by
      intro s hs h;simp [Hit,On] at h
    intro s hs hm
    simpa using YT (high:=false) hr (.inr (.inl rfl)) h0 74 s hs (band.mp hm).1
  | succ k ih=>
    have hr:Uf false n 0 (2*k):=
      ⟨by decide,by omega,by omega,by omega,rfl,by omega,fun _=>rfl,by simp⟩
    have hW:Covers false n 0 (2*k) 13 uphill:=
      YT (high:=true) hr (.inr (.inr rfl)) (ih (by omega)) 34
    intro s hs hm t ht
    have hy:=(HY hs).mp (band.mp hm).2
    obtain ⟨hs',he⟩:=HZ hs hy
    have hw:=(pulled hs hs' he uphill).mp (YU hc hs hm)
    obtain rfl:=ht.eq (.inl rfl)
    have hp:=hW _ hs' hw _ ⟨rfl,rfl,.inl rfl,.inl rfl,rfl,rfl⟩
    simpa [View.shift,mul_add,add_assoc,add_comm,add_left_comm] using hp
lemma Fa {n:ℕ} (hn:100≤n) (hc:repeats=true){s:View}
    (hs:inside false {s with Y:=16}) (he:Hit false {s with Y:=16} entry)
    (hy:16≤ s.Y∧s.Y≤(n:ℤ)-1) (hp:s.Y%2=0):Won n s:=by
  let k:=((s.Y-16)/2).toNat
  have h₁:2*(k:ℤ)≤n:=by dsimp [k];omega
  have h₂:({s with Y:=16}:View).shift 0 (2*k)=s:=by
    simp only [View.shift,add_zero]
    have:16+2*(k:ℤ)=s.Y:=by dsimp [k];omega
    rw [this]
  have h:=climb hn hc k h₁ _ hs he _ ⟨rfl,rfl,.inl rfl,.inl rfl,rfl,rfl⟩
  rwa [h₂] at h
open Finish Binary
def blocks (w:ℕ):ℕ→(ℕ→ℕ)→ℕ
  | 0,_=>0
  | n+1,f=>f 0 % 2^w ||| (blocks w n (fun j=>f (j+1)) <<< w)
lemma UA {w n i j:ℕ} (hi:i < w) (hj:j < n) (f:ℕ→ℕ):
    On (i+w*j) (blocks w n f)↔On i (f j):=by
  induction n generalizing j f with
  | zero=>omega
  | succ n ih=>
    rw [blocks,bor]
    cases j with
    | zero=>
      simp only [Nat.mul_zero,Nat.add_zero,On,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq]
      simp [hi,not_le.mpr hi]
    | succ j=>
      have he:w≤ i+w*(j+1):=by rw [Nat.mul_succ];omega
      simp only [On,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        not_lt.mpr he,false_and,false_or,he,true_and]
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_sub_cancel]
      exact ih (by omega) (fun j=>f (j+1))
def Active (a b c d:ℤ):Prop:=
  1≤a∧1≤b∧(1≤c∧c≤5)∧(1≤d∧d≤5)∧
    Jb ((a+b)%2).toNat (ZD a) (ZD b) c d≠0
instance (a b c d:ℤ):Decidable (Active a b c d):=by unfold Active;infer_instance
def RD (f:ℤ→ℤ→ℕ):=
  blocks 8 8 fun i=>blocks 1 8 fun j=>f (i-2:ℤ) (j-2:ℤ)
lemma Wt {c d:ℤ} (hc: -2≤c∧c≤5) (hd: -2≤d∧d≤5)
    (f:ℤ→ℤ→ℕ):On ((d+2).toNat + 8*(c+2).toNat) (RD f)↔On 0 (f c d):=by
  rw [RD,UA (by omega) (by omega)]
  have h':=UA (w:=1) (n:=8) (i:=0) (j:=(d+2).toNat) (by decide) (by omega)
    (fun j=>f (↑(c+2).toNat-2) (j-2:ℤ))
  simpa only [one_mul,zero_add,show (↑(c+2).toNat:ℤ)-2=c by omega,
    show (↑(d+2).toNat:ℤ)-2=d by omega] using h'
def Wu:=RD (fun c d=>if (1≤c∧c≤5)∧(1≤d∧d≤5) then 1 else 0)
def Vf (a b:ℤ):=
  if 1≤a∧1≤b then
    KP (ZD a) (ZD b) &&& Wu
  else 0
lemma YV (a b:ℤ){c d:ℤ} (hc: -2≤c∧c≤5) (hd: -2≤d∧d≤5):
    On ((d+2).toNat + 8*(c+2).toNat) (Vf a b)↔Active a b c d:=by
  unfold Vf Active
  split
  · rw [band,Wu,Wt hc hd]
    simp only [On,Jb]
    split_ifs <;> simp_all
  · simp [On]
    tauto
def chart (f:ℤ→ℤ→ℕ):=
  blocks 39744 20 fun _=>blocks 1728 23 fun i=>blocks 64 27 fun j=>
    f (i-2:ℤ) (j-6:ℤ)
lemma Wv {s:View} (hs:inside true s) (f:ℤ→ℤ→ℕ):
    Hit true s (chart f)↔On ((s.d+2).toNat + 8*(s.c+2).toNat) (f s.a s.b):=by
  have e:index true s =
      (s.d+2).toNat+8*(s.c+2).toNat+64*(s.b+6).toNat+1728*(s.a+2).toNat+
      39744*(s.Y-17+4*(s.X-15)).toNat:=by
    simp only [inside,ite_true,index,address] at hs ⊢
    omega
  rw [Hit,e,chart]
  simp only [inside,ite_true] at hs
  rw [UA (by omega) (by omega),UA (by omega) (by omega),
    UA (by omega) (by omega),
    show (↑(s.a+2).toNat:ℤ)-2=s.a by omega,show (↑(s.b+6).toNat:ℤ)-6=s.b by omega]
def ordinary:=chart Vf
def Ww:=RD (fun _ d=>if d = -2 then 1 else 0)
def turned:=chart (fun a b=>(Vf a (-1-b) >>> 3) &&& Ww)
lemma Wx {s:View} (hs:inside true s):
    Hit true s ordinary↔Active s.a s.b s.c s.d:=by
  rw [ordinary,Wv hs,YV _ _ hs.1 hs.2.1]
lemma Fb {s:View} (hs:inside true s):
    Hit true s turned↔Active s.a (-1-s.b) s.c (-1-s.d):=by
  rw [turned,Wv hs,band,Ww,Wt hs.1 hs.2.1]
  by_cases hd:s.d = -2
  · have h: -1-s.d=1:=by omega
    rw [if_pos hd,and_iff_left (by rfl:On 0 1),h,On,Nat.testBit_shiftRight,
      show 3+((s.d+2).toNat+8*(s.c+2).toNat)=(1+2:ℤ).toNat+8*(s.c+2).toNat by omega]
    exact YV _ _ hs.1 (by decide:(-2:ℤ)≤1∧(1:ℤ)≤5)
  · have:=hs.2.1
    rw [if_neg hd]
    simp [On,Active,show ¬1≤-1-s.d by omega]
lemma Wy {n:ℕ}{z:Zg}{q:Position n}{s:View} (hr:Realizes z q s)
    (h:Active s.a s.b s.c s.d):Vb s:=by
  have he:=VG hr.frame q.blackKing
  rw [hr.file,hr.bu,hr.bv] at he
  unfold Inside at he
  unfold Vb View.par
  rw [show s.X%2=(s.a+s.b)%2 by omega]
  exact h
lemma Wz {p s t} (h:Extends p 13 s t) (ha:Active s.a s.b s.c s.d):
    Active t.a t.b t.c t.d:=by
  obtain ⟨_,_,h₁,h₂,hc,hd⟩:=h
  unfold Related at h₁ h₂
  have ea:ZD t.a=ZD s.a:=by unfold ZD;split_ifs <;> omega
  have eb:ZD t.b=ZD s.b:=by unfold ZD;split_ifs <;> omega
  unfold Active at ha ⊢
  rw [← hc,← hd,ea,eb,show (t.a+t.b)%2=(s.a+s.b)%2 by omega]
  exact ⟨by omega,by omega,ha.2.2⟩
open Finish Binary
lemma Fc {i j M:ℕ}:On (i+j) (M <<< j)↔On i M:=by
  simp [On,Nat.testBit_shiftLeft]
def VI (i j:ℕ):ℕ:=
    let a:=(i:ℤ)-2
    let b:=16-a-2*((j:ℤ)-1)
    if 1≤j∧j≤8 then Vf a b else 0
def WA:=(blocks 576 20 fun i=>blocks 64 9 (VI i)) <<< (138240*13+11520*2)
def YW:=included false WA entry
lemma Fd {s:View} (hx:s.X=16) (hy:s.Y=16)
    (hb:s.a+s.b≤16) (hh:(s.a+s.b)%2=0)
    (ha:Active s.a s.b s.c s.d):inside false s∧Hit false s WA:=by
  have hp:=ha
  obtain ⟨h₁,h₂,h₃,h₄,_⟩:=hp
  constructor
  · simp only [inside,Bool.false_eq_true,ite_false]
    omega
  let j:=((16-s.a-s.b)/2+1).toNat
  have hj:1≤j∧j≤8:=by dsimp [j];omega
  have e:index false s =
      (s.d+2).toNat+8*(s.c+2).toNat+64*j+576*(s.a+2).toNat+(138240*13+11520*2):=by
    simp only [index,address,Bool.false_eq_true,ite_false,j]
    omega
  have g:VI (s.a+2).toNat j=Vf s.a s.b:=by
    unfold VI
    dsimp only
    rw [if_pos hj,show (↑(s.a+2).toNat:ℤ)-2=s.a by omega,
      show 16-s.a-2*((j:ℤ)-1)=s.b by dsimp [j];omega]
  have hs':=(YV s.a s.b (c:=s.c) (d:=s.d) (by omega) (by omega)).mpr ha
  rw [← g] at hs'
  have hu:=(UA (w:=64) (n:=9) (i:=(s.d+2).toNat+8*(s.c+2).toNat)
    (j:=j) (by omega) (by omega) (VI (s.a+2).toNat)).mpr hs'
  have hv:=(UA (w:=576) (n:=20) (i:=(s.d+2).toNat+8*(s.c+2).toNat+64*j)
    (j:=(s.a+2).toNat) (by omega) (by omega) (fun i=>blocks 64 9 (VI i))).mpr hu
  rw [Hit,e]
  exact (Fc (j:=138240*13+11520*2)).mpr hv
lemma Fe {n:ℕ} (hn:100≤n)
    (hr:repeats=true) (hc:YW=true):Straight n:=by
  intro z q hs hx hy hb
  have hv:=Wb hs
  have he:=(KT hs hx).2
  have ht:=(Vr hs).2.1
  have h₀:=hs.2.2.2.2
  let s:=view z q
  have ha:Active s.a s.b s.c s.d:=by
    refine ⟨h₀.1,h₀.2.1,h₀.2.2.1,h₀.2.2.2.1,?_⟩
    simp only [s,view,he.2.1,Int.toNat_zero]
    exact he.2.2
  obtain ⟨hi,hl⟩:=Fd (s:={s with Y:=16}) hx rfl he.1 he.2.1 ha
  exact Fa hn hr (s:=s) hi (YU hc hi hl) ⟨hy,hb⟩ ht z q hv
open Finish Binary
def seeds (side:Bool) (X:ℕ):=
  let g:=grid true
  let atWall:=ordinary &&& g.interval g.X 16 (X-1)
  if side then
    let reset:=if X=17 then atWall else atWall &&& g.eq g.Y (lit g.f 20)
    reset ||| (turned &&& g.eq g.Y (lit g.f 17))
  else atWall
def WB (side:Bool) (X:ℕ) (s:View):=
  (Active s.a s.b s.c s.d∧16≤ s.X∧s.X < X∧(side=false∨X=17∨s.Y=20))∨
  (side=true∧s.Y=17∧Active s.a (-1-s.b) s.c (-1-s.d))
lemma Ff {s:View} (hs:inside true s){X:ℕ} (hx:17≤X∧X≤19)
    {side:Bool} (hm:Hit true s (seeds side X)):WB side X s:=by
  have hf:On (index true s) (grid true).f:=Qr hs
  have he:eval (index true s) (grid true).X=s.X:=congrArg View.X (ZU hs)
  have hy:eval (index true s) (grid true).Y=s.Y:=congrArg View.Y (ZU hs)
  have h₁:On (index true s) ordinary↔Active s.a s.b s.c s.d:=Wx hs
  have h₂:On (index true s) turned↔Active s.a (-1-s.b) s.c (-1-s.d):=Fb hs
  unfold Hit seeds at hm
  unfold WB
  split_ifs at hm <;>
    simp only [band,bor,h₁,h₂,Fields.QV hf _ (by decide:16 < 32) (by omega:X-1 < 32),
      Fields.Uy hf,literal hf (by decide:20 < 32),literal hf (by decide:17 < 32),he,hy] at hm
  · rcases hm with ⟨ha,hl,hu⟩|⟨ha,hy⟩
    · exact .inl ⟨ha,hl,by omega,.inr (.inl (by assumption))⟩
    · exact .inr ⟨by assumption,hy,ha⟩
  · rcases hm with ⟨⟨ha,hl,hu⟩,hy⟩|⟨ha,hy⟩
    · exact .inl ⟨ha,hl,by omega,.inr (.inr hy)⟩
    · exact .inr ⟨by assumption,hy,ha⟩
  · exact .inl ⟨hm.1,hm.2.1,by omega,.inl (by cases side <;> first | rfl | contradiction)⟩
def Placed (side:Bool) (X Y:ℕ) (x y:ℤ) (n:ℕ):=
  Uf true n x y∧17≤X∧X≤19∧(X:ℤ)+x≤2*(n:ℤ)-50∧
    18≤Y∧Y≤19∧
    (if side then y=0∧Y=19∧(X=17→x=0) else 2≤y∧y≤(n:ℤ)-1)
lemma Fg {n X Y:ℕ}{x y:ℤ}{side:Bool} (hn:100≤n)
    (h:Placed side X Y x y n) (st:Straight n) (prev:Earlier n (X+x)):
    Covers true n x y 13 (seeds side X):=by
  intro s hs hm t ht z q hq
  obtain ⟨hr,hlo,hhi,hb,_,_,hp⟩:=h
  have hx:=hr.xlo
  have hs':=Ff hs ⟨hlo,hhi⟩ hm
  have hX:=ht.X
  have hY:=ht.Y
  simp only [inside,ite_true] at hs
  rcases hs' with ⟨ha,hx₀,hx₁,hcase⟩|⟨rfl,hy,ha⟩
  · have ha':=Wz ht ha
    have hw:=Wy hq ha'
    by_cases he:t.X+x=16
    · apply Wj st hw (by simp [View.shift,he]) _ z q hq
      simp only [View.shift]
      split at hp <;> omega
    apply Hv prev hw _ _ z q hq
    · simp only [View.shift];omega
    simp only [View.shift]
    cases side
    · simp only [Bool.false_eq_true,ite_false] at hp
      omega
    · rw [if_pos rfl] at hp
      rcases hcase with h0|h17|h20
      · contradiction
      · have:=hp.2.2 h17;omega
      · omega
  · rw [if_pos rfl] at hp
    have ht' : (t.shift x y).Y=17:=by simp [View.shift,← hY,hy,hp.1]
    have hr':=Wi hq ht'
    have hb' : s.b≤-2:=by have:=ha.2.1;omega
    have he:s.b=t.b:=ht.b.resolve_right (by omega)
    have hh:Extends true 13 s.transposed t.transposed:=
      ⟨by simp [View.transposed,hY],by simp [View.transposed,hX],ht.a,
        .inl (by simp [View.transposed,he]),ht.c,by simp [View.transposed,ht.d]⟩
    have ha':=Wz (s:=s.transposed) (t:=t.transposed) hh ha
    apply Hu st (Wy hr' ha') _ ht' z q hq
    simp only [View.shift];omega
open Finish Binary
def inputs (side:Bool) (X Y:ℕ):=
  let g:=grid true
  ordinary &&& g.eq g.X (lit g.f X) &&& g.eq g.Y (lit g.f Y) &&&
    g.interval g.a 1 17 &&& g.interval g.b 1 17 &&& g.even g.file &&&
    (if side=true∧X=17 then g.le Fields.zero g.file else g.f)
def test (side:Bool) (X Y depth:ℕ):=
  included true (inputs side X Y) (search true false (seeds side X) depth)
lemma Fh {s:View} (hs:inside true s){side:Bool}{X Y:ℕ}
    (hx:s.X=X) (hy:s.Y=Y) (ha:1≤ s.a∧s.a≤17) (hb:1≤ s.b∧s.b≤17)
    (he:(s.X-s.a-s.b)%2=0) (hl:side=true∧X=17→s.a+s.b≤ s.X)
    (hw:Active s.a s.b s.c s.d):Hit true s (inputs side X Y):=by
  have hf:On (index true s) (grid true).f:=Qr hs
  have hX:X < 32:=by simp only [inside,ite_true] at hs;omega
  have hY:Y < 32:=by simp only [inside,ite_true] at hs;omega
  have x:eval (index true s) (grid true).X=s.X:=congrArg View.X (ZU hs)
  have y:eval (index true s) (grid true).Y=s.Y:=congrArg View.Y (ZU hs)
  have a:eval (index true s) (grid true).a=s.a:=congrArg View.a (ZU hs)
  have b:eval (index true s) (grid true).b=s.b:=congrArg View.b (ZU hs)
  simp only [Hit,inputs,band,Fields.Uy hf,Fields.Wq hf,Fields.file,Fields.Qn hf,
    Fields.QV hf _ (by decide:1 < 32) (by decide:17 < 32),literal hf hX,literal hf hY,x,y,a,b]
  refine ⟨⟨⟨⟨⟨⟨(Wx hs).mpr hw,hx⟩,hy⟩,ha⟩,hb⟩,he⟩,?_⟩
  split
  · next h=>
    rw [Fields.Qz hf,Fields.QU,Fields.Qn hf,Fields.Qn hf,x,a,b]
    have:=hl h
    omega
  · exact hf
lemma WC {a:ℤ} (ha:1≤a):
    1≤ZX a∧ZX a≤17∧ZX a≤a∧
    ZX a % 2=a%2∧ZD (ZX a)=ZD a:=by
  unfold ZD ZX
  split_ifs <;> omega
lemma Fi {n X Y depth:ℕ}{x y:ℤ}{side:Bool} (hn:100≤n)
    (h:Placed side X Y x y n) (st:Straight n) (prev:Earlier n (X+x))
    (ht:test side X Y depth=true){z:Zg}{t:ℕ}{q:Position n}
    (hs:QC z t q)
    (hx:ZJ n z=X+x) (hy:ZK n z=Y+y):Wins q:=by
  have hv:=Wb hs
  have hi:=VG hs.1 q.blackKing
  have hp:=(Vr hs).2.2
  have hw:=hs.2.2.2.2
  let r:View:=⟨X,Y,z.u q.blackKing,z.v q.blackKing,z.u q.whiteKing,z.v q.whiteKing⟩
  let s:View:={r with a:=ZX r.a,b:=ZX r.b}
  have hr:=h.1
  have hseed:=Fg hn h st prev
  obtain ⟨_,hX,hX',_,hY,hY',hk⟩:=h
  obtain ⟨ha,hb,hc,hd,hm⟩:=hw
  have ua:=WC ha
  have ub:=WC hb
  have hi' : inside true s:=by
    simp only [s,r,inside,ite_true]
    omega
  have hg:Hit true s (inputs side X Y):=by
    apply Fh hi' rfl rfl ⟨ua.1,ua.2.1⟩ ⟨ub.1,ub.2.1⟩
    · have:=hr.xe
      unfold Inside at hi
      simp only [s,r]
      omega
    · rintro ⟨rfl,e⟩
      rw [if_pos rfl] at hk
      have:=hk.2.2 e
      unfold Inside at hi
      simp only [s,r]
      omega
    · refine ⟨ua.1,ub.1,hc,hd,?_⟩
      simp only [s,r,ua.2.2.2.2,ub.2.2.2.2]
      rw [show ((ZX (z.u q.blackKing)+ZX (z.v q.blackKing))%2).toNat=t by omega]
      exact hm
  have he:Extends true 13 s r:=by
    have hb' (j:ℤ):Related true 13 (ZX j) j:=by
      have:=YS j
      simp only [Related,true_and] at *
      omega
    exact ⟨rfl,rfl,hb' _,hb' _,rfl,rfl⟩
  have hwin:=YT (high:=false) hr (.inl rfl) hseed depth s hi' (YU ht hi' hg) r he
  apply hwin z q
  unfold view at hv
  rwa [hx,hy] at hv
open Finish
structure Regions:Prop where
  start:YW=true
  repeatStep:repeats=true
  odd:test false 17 19 6=true
  even:test false 18 18 4=true
  bottom:test true 19 19 18=true
  narrow:test true 17 19 6=true
lemma oriented {n:ℕ} (hn:100≤n) (h:Regions) (st:Straight n)
    {z:Zg}{t:ℕ}{q:Position n} (hs:QC z t q)
    (hb:Jc n z) (hy:ZK n z≤(n:ℤ)-1)
    (prev:Earlier n (ZJ n z)):Wins q:=by
  unfold Jc at hb
  obtain ⟨hp,hp',_⟩:=Vr hs
  by_cases h16:ZJ n z=16
  · exact Wa st hs h16 (by omega)
  let u:=ZJ n z
  let v:=ZK n z
  have use {side X Y k} (test:test side X Y k=true)
      (place:Placed side X Y (u-X) (v-Y) n):Wins q:=by
    have hx:ZJ n z=X+(u-X):=by dsimp [u];omega
    have hy' : ZK n z=Y+(v-Y):=by dsimp [v];omega
    exact Fi hn place st (by rw [← hx];exact prev) test hs hx hy'
  by_cases h19:ZK n z=19
  · by_cases h17:ZJ n z=17
    · apply use h.narrow
      refine ⟨⟨?_,?_,?_,?_,?_,?_,by simp,by simp⟩,by decide,by decide,?_,by decide,by decide,?_⟩
      all_goals simp [u,v,h19] <;> omega
    apply use h.bottom
    refine ⟨⟨?_,?_,?_,?_,?_,?_,by simp,by simp⟩,by decide,by decide,?_,by decide,by decide,?_⟩
    all_goals simp [u,v,h19] <;> omega
  by_cases ht:t=1
  · apply use h.odd
    refine ⟨⟨?_,?_,?_,?_,?_,?_,by simp,by simp⟩,by decide,by decide,?_,by decide,by decide,?_⟩
    all_goals simp only [u,v,Bool.false_eq_true,ite_false];omega
  apply use h.even
  have:=hs.2.1
  refine ⟨⟨?_,?_,?_,?_,?_,?_,by simp,by simp⟩,by decide,by decide,?_,by decide,by decide,?_⟩
  all_goals simp only [u,v,Bool.false_eq_true,ite_false];omega
lemma Fj {n:ℕ} (hn:100≤n) (h:Regions):
    ∀ z t (q:Position n),QC z t q→Jc n z→Wins q:=by
  have st:=Fe hn h.repeatStep h.start
  suffices Earlier n (2*n) by
    intro z t q hs hb
    exact this z t q hs hb (by unfold Jc at hb;omega)
  have go (k:ℕ):Earlier n k:=by
    induction k with
    | zero=>
      intro z t q hs hb hx
      unfold Jc at hb;omega
    | succ k ih=>
      intro z t q hs hb hx
      have prev:Earlier n (ZJ n z):=by
        intro z' t' q' hs' hb' hd
        exact ih z' t' q' hs' hb' (by omega)
      by_cases hy:ZK n z≤(n:ℤ)-1
      · exact oriented hn h st hs hb hy prev
      obtain ⟨hX,hY⟩:=XX (n:=n) hs.1
      apply XZ
      apply oriented hn h st (XY hs)
      · unfold Jc at *;omega
      · omega
      · rwa [hX]
  simpa using go (2*n)
end OMA.S_oeis_a225557.Work.Sweep
namespace OMA.S_oeis_a225557.Work.Parallel
def spr (w n:Nat):Nat→Nat→Nat
  | 0,x=>x
  | k+1,x=>
    let d:=2^k
    spr w n k ((x ||| x <<< ((w-1)*d)) &&& tile (w*d) ((n-1)/d+1) (2^d-1))
def pfx (w:Nat):Nat→Nat→Nat
  | 0,x=>x
  | k+1,x=>
    let z:=pfx w k x
    z ^^^ (z <<< (w*2^k))
def restore (w k f:Nat):Nat→Nat→Nat→Nat→Nat→Nat
  | 0,_,_,_,v=>v
  | j+1,r,m,h,v=>
    let p:=pfx w k h &&& f
    let a:=m &&& p
    let b:=m ^^^ a
    let z:=restore w k f j (2*r) (b ||| a >>> r) (h &&& (f ^^^ p)) v
    (z &&& b) ||| ((z <<< r) &&& a)
def inflate (w n k x v:Nat):=
  let f:=2^(w*n)-1
  let m:=spr w n k x*(2^w-1)
  restore w k f k w m (((f ^^^ m) <<< w) &&& f) v
def WD (w:Nat):Nat→Nat→Nat
 | 0,x=>x &&& tile w 194481 1
 | k+1,x=>
    let y:=WD w k x
    let b:=2^k
    (y ||| (y >>> ((w-1)*b))) &&& tile (2*b*w) (194480/(2*b)+1) (2^(2*b)-1)
def plane (w j x:Nat):=WD w 18 (x >>> j)
def Fk:=nat_lit 0x1c33b4d59596ec6c36615da2facd17d564b6a335d4d62ca4b95d15eae8264f3d4279cb95cd5ea6631572d72b96a13cb549e52a4b294a594a51ca5ea64b1552172a90c14c8509e4284f1d4258e8d2474e863223f1501f8ab53445ca21a03f0d2a18491041427e02b44fcd1d7cb943d509de9c36f53a17870dbb407dd1e3ce909c7270db93c79c0e2ae101f6e84e36386db1f34d8e1b6a60cb42861a2138ccc196670db2286191430c4a186038aaf1c3979d34b85115a70dac286160812b0c965654a2b1c3951430a4a165240aa91c5548e1ca440952144a93e694182c9ca164e5ca272a513952498b944a104a5365d2020a8ca13443872126410020a7c88d3c1839e284ce911a743073a3461c1830d851268209320c2990414c840464b0f30507982434b952458a122c306160a24b0f10583072c101160000b0d185468b2a344150c1ca80005458a2800013183090c164828924104921a18900004818222041901e2078d103c2881e0828e1e2068404340001a0000c020c580002c202140000a121048c0c202861000008000038606183810c00006000028300101800600002000008d0c00603000c000
def sc0 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    (Fk >>> (21*i+7*l))%128
def Fl:=inflate 8 1062 11 (nat_lit 0x33cf3cfbefbcfbef7df7df3ef7df7de3ef3cf3cf1cf32f3cf3cf3ecbcf3c7bcf38fbcf3cf7df7ef3d73cf3aebaf3cf30c3cc1063cf9a7fcf3cf70638e38c19e7d659738f39e78e1e718410f3cf3c71c79e69e7fc7197f9e79e5041cf38e79e5942186086182084104104104d04104d04124208208608208208c10430c30820820820820820) (nat_lit 0x9b9ba29b9b9ba09b97a19797979e97978f8f8f9c8f868686948e7c7c7c878d5f5f668d8686869086867d8690868995838383839982828280927f7f7f80927f7a7f5f5f597e7c7c7c987c77967575758891757575799274747478917474743672716e6e6e876e67678c6d2828276962626a684141416628286668686565575765645f815f5f5f815f5d705d5d84495d5d76495d5d62625d5c1e1e1e1e591e1e591e1e1e591e1e16591e1e595757578157403f7257350a72573572575757576c5757575f5735355f5735295f5757705d575757635d5757575c5d5757575757575756565a563b3b3b55616f5354546f4554525b5151574e4f4e574e4e4e1616164c0b09414b1e091e46474743434142094104040441413e243d3d4937373a131313391313383434348b34346b163333501633334a1233334d2c3332322e242b2b022b2b232a2a012929273c242424312424243b1522243b222430222449042121492121491212212f2020202c1f1f1f2d1f1f251f1313131e13131e131e1e1b1b4545191953600819454508196060195860192525191313131613051316131316131305161414148b34141313133712131a0e0f0d0d7a0d0d0d150d0d0d130d0d0d150d0c0d130c0d090737040404160404041803030601010101010101060101010101448b348a34348b148a1414109f9d93928b8a7b5d735d5d483f4d123329101c039a9287850d7a7a5e571d083737260d0c0c08083704371f1e17161211080504)
def sc1 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Fl >>> (48*i))%281474976710656
    let c:=sc0 l
    (c ((u >>> 0)%256) <<< 0) |||
    (c ((u >>> 8)%256) <<< 7) |||
    (c ((u >>> 16)%256) <<< 14) |||
    (c ((u >>> 24)%256) <<< 21) |||
    (c ((u >>> 32)%256) <<< 28) |||
    (c ((u >>> 40)%256) <<< 35)
def Fm:=inflate 8 882 10 (nat_lit 0x3fff7df7df7df7df7df7df7df7df7dffff7df7df7dc6186186186186186186186186186104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104) (nat_lit 0x302f2e8569302d2c2b7e432d29289429292726ad27272726ac27272726a927272726a8272726269c262625248930252424ab24242424a224242323b0232321219c212120209323201a1a221a1a1919a419191818a718181818a618181818a5181817179e171716160e803f1616160e7f3f1615158116151515a115151515a015151414ae141413139f131312129214128e318d316b2e522ba32a8c2ab1239b1f931d841c831c821caf147b117a11650f1e0f5e0e5d0eaa9d9a999897969591908f8c8b8a888786827d7c797877767574737271706f6e6d6c6a68676664636261605f5c5b5a595857565554535251504f4e4d4c4b4a4948474645444241403e3d3c3b3a39383736353433321b100d0c0b0a090807060504030201)
def sc2 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Fm >>> (48*i))%281474976710656
    let c:=sc1 l
    (c ((u >>> 0)%256) <<< 0) |||
    (c ((u >>> 8)%256) <<< 49) |||
    (c ((u >>> 16)%256) <<< 98) |||
    (c ((u >>> 24)%256) <<< 147) |||
    (c ((u >>> 32)%256) <<< 196) |||
    (c ((u >>> 40)%256) <<< 245)
def Fn:=inflate 8 455 9 (nat_lit 0x73c79f1f7c7dfbf7efdfbf71fdfbf7efffff7efdfbf7efdfbf7efdc3060c183060c183060c183060813a04f023870e1c1830e0c183060c0810) (nat_lit 0x8e8d8e908f8c87898a83828481817b7c79805f5f5f716462615a5d5e575757887358454546634948454546544948464646706047464646554c47415c6b353535405b7a3434342e8b772e2b2b2b91762b2b2b2b86722b2b2b2b6f592b2b2b2b564b2b222323204f4d211d3851191c1b1a16436a0a0a0a0b0e250a09093939390a0a083e46461506063939390606060f6785050505143f78050505073369050505071e280504040b0e260a03030b0e250a0303937592744f426e2d522d442c3b2c6d2b6c2b532b3d2b3c2b4e213a172a0a181846010132687d310113667f12657e1137511036513050304a181846052905272f24041f020d0d0c)
def sc3 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Fn >>> (56*i))%72057594037927936
    let c:=sc2 l
    (c ((u >>> 0)%256) <<< 0) |||
    (c ((u >>> 8)%256) <<< 343) |||
    (c ((u >>> 16)%256) <<< 686) |||
    (c ((u >>> 24)%256) <<< 1029) |||
    (c ((u >>> 32)%256) <<< 1372) |||
    (c ((u >>> 40)%256) <<< 1715) |||
    (c ((u >>> 48)%256) <<< 2058)
def Fo:=inflate 7 364 9 (nat_lit 0xffffbfffe1020408102040810204081020408102040810204081020408102040810204081020408102040810208) (nat_lit 0x2244860b444890202d017a0403c78f6c3c78e1c35f901c3860c16f970c18f5dba72e1bb566c98b05ab15aa52a13a64a9119f3c74e1b3464c172a5099222284880e1828406080bc)
def sc4 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Fo >>> (49*i))%562949953421312
    let c:=sc3 l
    (c ((u >>> 0)%128) <<< 0) |||
    (c ((u >>> 7)%128) <<< 2401) |||
    (c ((u >>> 14)%128) <<< 4802) |||
    (c ((u >>> 21)%128) <<< 7203) |||
    (c ((u >>> 28)%128) <<< 9604) |||
    (c ((u >>> 35)%128) <<< 12005) |||
    (c ((u >>> 42)%128) <<< 14406)
def Fp:=nat_lit 0xe3a200002865630c821bee9d548000c36dae6511000009b2a95345a6f20000346108e4a40000cd73dc75e7f1c010001c720b2860000020c5103000000
def sc5 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Fp >>> (54*i))%18014398509481984
    let c:=sc4 l
    (c ((u >>> 0)%64) <<< 0) |||
    (c ((u >>> 6)%64) <<< 16807) |||
    (c ((u >>> 12)%64) <<< 33614) |||
    (c ((u >>> 18)%64) <<< 50421) |||
    (c ((u >>> 24)%64) <<< 67228) |||
    (c ((u >>> 30)%64) <<< 84035) |||
    (c ((u >>> 36)%64) <<< 100842) |||
    (c ((u >>> 42)%64) <<< 117649) |||
    (c ((u >>> 48)%64) <<< 134456)
def Fq:=nat_lit 0x678954321
def sc6 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Fq >>> (36*i))%68719476736
    let c:=sc5 l
    (c ((u >>> 0)%16) <<< 0) |||
    (c ((u >>> 4)%16) <<< 151263) |||
    (c ((u >>> 8)%16) <<< 302526) |||
    (c ((u >>> 12)%16) <<< 453789) |||
    (c ((u >>> 16)%16) <<< 605052) |||
    (c ((u >>> 20)%16) <<< 756315) |||
    (c ((u >>> 24)%16) <<< 907578) |||
    (c ((u >>> 28)%16) <<< 1058841) |||
    (c ((u >>> 32)%16) <<< 1210104)
def YX (l:ℕ):=[6,5,4,3,2,1,0].map (fun k=>plane 7 k (sc6 l 1))
def codes91:=YX 0
def costs91:List ℤ:=[1,2,3,4,5,6,7,8,9,10,11,12,15,16,17,19,20,21,22,24,25,26,28,30,31,32,33,34,35,36,38,39,40,41,42,44,45,46,47,50,51,52,55,56,59,60,61,62,63,64,65,66,67,71,72,75,76,77,78,80,82,83,84,85,88,90,94,95,98,101,102,103,105,106,107,111,112,113,115,120,133,134,135,141,142,150,159,170,190,210]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fr:([0,1,2,3,4,5,6,7]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fs:([8,9,10,11,12,15,16,17]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ft:([19,20,21,22,24,25,26,28]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fu:([30,31,32,33,34,35,36,38]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fv:([39,40,41,42,44,45,46,47]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fw:([50,51,52,55,56,59,60,61]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fx:([62,63,64,65,66,67,71,72]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fy:([75,76,77,78,80,82,83,84]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Fz:([85,88,90,94,95,98,101,102]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FA:([103,105,106,107,111,112,113,115]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FB:([120,133,134,135,141,142,150,159]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FC:([170,190,210]:List ℤ).all (ZM (Zy 91 96) (ZL costs91 codes91))=true:=by decide +kernel
lemma check91:QH (Zy 91 96) (palette costs91 codes91) 222=true:=by
  refine Yy ?_ ?_
  · decide +kernel
  rw [show (0::costs91)=[0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,15,16,17] ++ [19,20,21,22,24,25,26,28] ++ [30,31,32,33,34,35,36,38] ++ [39,40,41,42,44,45,46,47] ++ [50,51,52,55,56,59,60,61] ++ [62,63,64,65,66,67,71,72] ++ [75,76,77,78,80,82,83,84] ++ [85,88,90,94,95,98,101,102] ++ [103,105,106,107,111,112,113,115] ++ [120,133,134,135,141,142,150,159] ++ [170,190,210] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,Fr,Fs,Ft,Fu,Fv,Fw,Fx,Fy,Fz,FA,FB,FC]
  rfl
def codes96:=YX 1
def costs96:List ℤ:=[2,4,6,8,9,11,13,17,18,19,20,22,26,28,30,32,33,35,39,41,42,44,45,46,50,54,59,63,64,65,68,77,78,85,87,88,90,91,92,94,100,103,105,110,127,131,142,162,168,169,208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FD:([0,2,4,6,8,9,11,13]:List ℤ).all (ZM (Zy 96 99) (ZL costs96 codes96))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FE:([17,18,19,20,22,26,28,30]:List ℤ).all (ZM (Zy 96 99) (ZL costs96 codes96))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FF:([32,33,35,39,41,42,44,45]:List ℤ).all (ZM (Zy 96 99) (ZL costs96 codes96))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FG:([46,50,54,59,63,64,65,68]:List ℤ).all (ZM (Zy 96 99) (ZL costs96 codes96))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FH:([77,78,85,87,88,90,91,92]:List ℤ).all (ZM (Zy 96 99) (ZL costs96 codes96))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FI:([94,100,103,105,110,127,131,142]:List ℤ).all (ZM (Zy 96 99) (ZL costs96 codes96))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FJ:([162,168,169,208]:List ℤ).all (ZM (Zy 96 99) (ZL costs96 codes96))=true:=by decide +kernel
lemma check96:QH (Zy 96 99) (palette costs96 codes96) 222=true:=by
  refine Yy ?_ ?_
  · decide +kernel
  rw [show (0::costs96)=[0,2,4,6,8,9,11,13] ++ [17,18,19,20,22,26,28,30] ++ [32,33,35,39,41,42,44,45] ++ [46,50,54,59,63,64,65,68] ++ [77,78,85,87,88,90,91,92] ++ [94,100,103,105,110,127,131,142] ++ [162,168,169,208] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,FD,FE,FF,FG,FH,FI,FJ]
  rfl
def codes99:=YX 2
def costs99:List ℤ:=[3,6,7,10,12,13,14,16,20,21,22,25,26,28,29,30,32,35,38,43,44,45,47,50,51,55,57,62,63,65,66,68,69,72,73,74,81,83,84,86,87,94,97,98,100,105,106,109,112,131,140,142,160,174,177,217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FK:([0,3,6,7,10,12,13,14]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FL:([16,20,21,22,25,26,28,29]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FM:([30,32,35,38,43,44,45,47]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FN:([50,51,55,57,62,63,65,66]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FO:([68,69,72,73,74,81,83,84]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FP:([86,87,94,97,98,100,105,106]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FQ:([109,112,131,140,142,160,174,177]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma FR:([217]:List ℤ).all (ZM (Zy 99 102) (ZL costs99 codes99))=true:=by decide +kernel
lemma check99:QH (Zy 99 102) (palette costs99 codes99) 222=true:=by
  refine Yy ?_ ?_
  · decide +kernel
  rw [show (0::costs99)=[0,3,6,7,10,12,13,14] ++ [16,20,21,22,25,26,28,29] ++ [30,32,35,38,43,44,45,47] ++ [50,51,55,57,62,63,65,66] ++ [68,69,72,73,74,81,83,84] ++ [86,87,94,97,98,100,105,106] ++ [109,112,131,140,142,160,174,177] ++ [217] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,FK,FL,FM,FN,FO,FP,FQ,FR]
  rfl
lemma FS:Up (palette costs91 codes91)
    (palette costs96 codes96) (palette costs99 codes99):=⟨check91,check96,check99⟩
def FT:=inflate 5 8064 13 (nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3f7f9fc7eff3f8fc3e3f0f8fc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdffffffffdffff7ffffffff1f8fc7e0f0387c1e07fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffbfffefffffffffff3fffffe3f0f9fc7eff3f8fc7e3f0f87c1e0f0381c3e3f1f87c1e3f0f83c1e070f83ffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfdfe7f7ffffffffffffdfe3f7f8fc3fff7f87c7e1f0787c1e0f0381c1e0f0380c1e070380ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfe7fffffffeff3fbfdfe7f1ffffffffffbfdfeff7fbfcfeff7f9fc7e1f0f83c0fffffbfffe7f7f9fcfe3f0f87c1e0f0781dfe7f0f83c1e070380c1e070380c1e070380ffffffffffffffffffffffffffffffffff9ffffffffbfdfe7ffffffffffffffffffffffffffffffffffeff7f9fc7e1fffffdfffffffffffffff9fdfe3f0f8fc3fffffbfffffffffffffff7f8fc3e7fffffdfe7fff8fc3e1f0783c1e0f0380ffeff7fbfcfe3f0f83c1e0f0381c06ff7f8fc3e0f0783c0e070187c1e070380c0e03fffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeff3fbfcfe7f1fffffe7fffffcffff1f87c3e0f0783c0ffffffffffff7ffffffffffffffffffffffffffffffdfe7f1fffc7e1fffbffffff7ffffffff7fbfcffff3f8fc3e3f0f9fc7e3f0f83c1e1f0781c1e070387ffeff7f87c7e1f0781cfe7f1f87c1e070781c0e03ffbfdfe3f0f83c1e070f83c0e0701bfcfe0f0781c0e030380c07ffffffdffffffffffffffffffffffffffffeff3ffffffffffbfffffffffffffffff9fcfe1f0f83ffe7fff8fc3e0f0381c1e07ffffcffffffffdfe7ffffffffffffbffffff7fffcffff3f8fc3e1f0f83cfeff1f87c3e0f0383c0e0701bfc3e1f7fbfffe7f1f8fc3e1f0787c1e070380c3e0f0381c061f0380c06010f8fdfe7ffffffffff3f87fffff7f8ffffff7ffffffffffbffffff3f8fc3e1f0f83dfe3f0f83c0e03ff9fc3fff7fffdfe7f1f87fffff1f87c1e0f03ffffe7f0f87c1e070380dfe3f0f83c0e070187c1e070380c0601fffffffff1fffdffffffffcfe1f0fffffe3f1f87c1e1f0781c3e3f0781c0e030fffcfe7f3f87c3e0f0383c0e037fbfffe7f1f8fc7e0f0380c060107ffcfe3f0fffcfe7f0fffc3e0f0383c0e030f9fc3e0f0383c0e0301807fe3f0f83c0e1f0781c061f0781c0601ffffdfeff3f87c1e0f0380c0e030081c0601) (nat_lit 0x12a5b1ae7c68a5b18d73e14631ae73e119254b635cf848c74212a5ba474252a5b1b24212a5b1af88864298e95c54a5b18d73e063a12a5b1d039ce84a98e814c74254c741084a94b636074252a5b1b0421095296d814c74254b6c08531d095b6073a10952d9031d084a96c81085318e9640a531ce84ae0110c853215008843214ca818e84a96c6bca63a12a5b5e4298e84adaf39ce74254b78864298e95bc64214c7429e2190a63a14f08864298ea78442190a653c2210c85325e94a54b5b1ae4212a52d8d714c74254b6b9084212a5b1c739d0952d8e318e84a96c714c74254b6388531d095b1c531ce84a98e294c74254c718c74212a5b8a531d0952dc4298e84a96e298c74212b70c8531d095b8a531ce84a9c4298c74254e10c84298ea70843210a75382210c85329c5298e73a12e08843214c970444325c1088642a5c1088654b8221912e088432150e08443221c110c88704444382110d0e088687044321dc110cee421094a96c698e84a54b634a63a12a5b1a5318e84a98d294c74254c690a639d0a63464298e8531a531d0952d6d298e84a94b698e74212a5b4c639d0952da5318e84a96d294c74254b694a531d0a5b464298e852da3190a64296d318e73a12b694c739d095b4a631ce84ada5294c74256d210a63a12b68c64299095b485318e84a9a3214a63a54d10c8531d0a684432190a68443214c753422190a75342219085329a3214a63a12d08864298e968443214e96842218c854b42210c854b443210a63a1a110c842990d08843214c8684432a1a110c886844431da111da13b422219a2219a2334a63a12a5b18531d0952d6c31d084a94b61ce74212a5b0c63a10952d86318e84a96c298c74254b614a63a12a5b0e739d094ad85298e74256c294a63a12b6108531d095b064298e84ad82190a63a56c0886429d2b614c74212a530a639d094a98631ce84254c318c74212a614c739d095308531ce84a985298c74254c294a63a12a610a531d0953084298e84a983214c74254c10c8531d2a614c631d08530a5298e742983214c73a14c298c631d0a61085298e853043214c74298318c853214c108642990a60443214c853022190a753085298e742584214a63a12c21085318e961084214c74b042190a63a58110c8531d2c10c63214e960843190a74b022190a74b02110c642a581088642a583214a639d0c18c84298e860864214c743022190a63a18110ca743043190853218110c642990c0886543022221810844343022218ec08843214ec0844329d8110ca76044321d8108887604443b02219d8119d8111d823b0276046533022190cc084443302221982219810886660443330233302233026604432b0222b108421095296739d084a94b298e84254a598c63a10952cc631ce84a962190a63a54b298c63a109594a631d084ac64298e842564294c73a12b210a631d0958c85298e84ac63214c742562190a63a12b210a5318e959085294c74ac84214a63a563210a531d2b21084298e958c64214c74ac63190a63a56210c8531d2b08864298e958c63210c74ac22190a74ac43214a63a16110c8531d0b0886429d0b088642990b0886432161108642a16110c85298eb10c84214c758843210a63ac4218c8531d6110c64298eb08843218eb088863ac2210c853ac22194eb088875844210c8532c2210c8532c232996110c865844432c4432c2219961199611196232c265846558445584ab2ac2222c445848b22cc739ce84a546318c74212a298c63a109514a639ce84a8a5298e742544214c73a12a294a631d0951085318e84a864298c742545294a63a12a190a531d0951084298e84a863214c742542190a63a12a0886429d0950443214c74a8a5294c73a143190a639d0a10c8531ce851085298c742884214c63a143210a631d0a10c85298e851084214c742864210a63a1431908531d0a10c84298e850c63214c742843190a63a14210c8531d0a08864298e850842190a742822190a742822194e851084214a64284210c8532141088642990a088642990a088653214110c6432141088643214110c86428221950a10864214c750c63190a63a84218c8531d4110c64298ea08864298ea08863218ea08864214ea08863214ea08843214ea0886429d410884329d410844329d41088653a822194ea10ca7504443a8223a8475084210c85328211086429941108642994108443194ca08864219410884321941108643282110c865044321942190ca08886508865046650446504ca08843190aa084432154110caa08caa088aa115412a8aa0888a111412288a0886a10d411a86a318c63a108494c631d08424a5298c73a125294a639d092108531ce848864298e742484214c63a123190a631d0910c85318e8494a5294c742463214a63a1221908531d0918c64298e848843214c742422190a63a12110ca7424a5294a632123210852990908843214c848443214c848422190c84844321909214c6318e748842190a73a442190a631d2110c85318e910c84294c748c63214a63a422190a531d2219084298e910c64214c748843210a63a4221908531d2318c64298e910863214c748842190a63a42210c8531d2110c8531d2110c8431d2110c863a422218e9110c748843190a53a44218c8429d2110c8429d2210c63214e910843190a74842218c853a4421086429d2110843214e908422190a748443214e908422194e9088653a42329d2111087484443a463214a52992318c85294c908864214c910c63190a64884318c853244210c642992210843214c908842190a64842210c853242210c8532422194c908ca648443210c90884218c864842110c643242110c643242218c86484210886432422190c908c864844432444324243242332422324464992110c63190a908863190a908842190a908422190a9084432152110c65484432a4432a4232a4222a445484a92a4221084322421108432242110c89088644886448464484444888909124484221a4221a443484691a4224892210c8531d0808864298e8414a5298e73a043214a639d0210c8531ce80886429ce8294a5318c741084298c63a063210a631d0219085318e810864298c740443214c63a084214a531d0421085298e819084294c740864214a63a063190a531d0218c85298e810864294c740443214a63a0842108531d0319084298e818c64214c740843210a63a0221908531d0210c64298e808843214c740443214c740443298e808863218e80886431d01108863a022218e810863214a740842190a53a022194a74084318c853a0221086429d0110c853a0210844329d0110ca7408653a02329d0229d0119d0111d023a043214c63190421084294c818c64214a640443210a53204218c852990110c852990319084214c818c64210a640843210853206318c842990210c64214c810843210a640442190853206318c642990210c63214c810843190a64042218c8532042108642990108443214c808443214c80886429901110a6404210886532022194c808ca640843210843202210c843204210c632190110843190c808443190c81084210c86404421086432021108432190110843219010884321901108643202108443219010886432022190c810c864042321901190c80884221901108864042221901110c8110c8090c8088664046640cc8088c811901320232950210842190a808842190a808442190a808c854042221501110a8110a82150110c632a02110c65404421950110ca808ca819501115022a025415010884218c880884210c880844210c88084432202219102191011910322021111011110222024411011084210d01088421a0421a0221a043404681a02240901414a639ce739ca5294c739ce4294a639ce708864298e710864214c638443210a631ca5294a5298e4294a5294c710c85294a638863214a531c22190a5298e421084294c718c64214a638c63190a531c4318c85298e210c64294c708864294c708865298e421084214c718c64210a6388432108531c4210c84298e110c84298e218c63214c710863190a63844318c8531c4210c64298e108863214c708442190a63842110c8531c22190a638422214c7110a63846531c4531c6318c63218e11086431c2108443218e110c863844431c4431c8638cc7088c7098e210c63214a708842190a538443214a710842190853844210c8429c2110864214e110864214e110c8429c6318c63214e210c63190a70886318c853884210c6429c2110863214e108863214e110842190a70844210c853844210c85384211086429c2210c85384210886429c2110c8538443214e2190a708c853844429c4429c2110c65384421086538442194e110ca7084653846538ca7088a7114e129ca70844318c8710c643846321c221084321c211084321c2108442190e10884321c2210c870844321c22190e108c8708c87084443844438887090e43842219c2219c433846719c22108e111c4709ce2218c60886531822190a529822194a530843190852984318c64294c210c63214a608842190a530422214a608ca53084210c842982110864214c110864214c11108530c6318c642982218c63214c110c63214c210843190a60884218c853042210c642982108863214c108863214c108442190a60842110c8530422190a60886429843214c1190a60888530485304210886530422194c110ca608ca6114c530442108642182210c84304442186318c63190c110c63190c10844218c860842218c8608443190c110c64304632182108842190c10842210c860844321822190c2190c1190c32182210842110c1088421088608442110c110886084443044430886090c430422108633042110cc1088660886610cc119866088423044230846088c2304c618c64210842842110c642144210843210a10842219085088642146318c63190a110c63190a10844318c850842210c6428421088632142110c642886321423190a21084210c85084221086428442190a108864284432144321421190a1190a321422110a1084442844428885090a428443194210884210ca11084219421108432842110865088432842219422194432842328465194221084211421108421142108442108a108842114221084508442114210884508845088a2284a5088840842110c632042218c64084431902218c8108442108640884210c81084421902210c8108421088640844320443208640846408c83204421102108442204221102211042204222044411024204421084210c221084308442184421884308422184221844310c21084610846108c23188421084210822108421084110842108410884210841088421084210842108411084110842084411082108421)
def ax0 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    (FT >>> (45*i+5*(8-l+(l-8))))%32
def FU:=inflate 10 14610 14 (nat_lit 0x33cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf7df3cf3cf3cf3cf3cf3df3ff3df3cf3cf3cf32f3cf3cf3cf3cf3cfbcf7dfbcf3cf7df7cf7cffff3cf3cf3cf3cf3cfffffff7fffffffffffffffff7dfffffffffffffffffdf7cf7cfbef3cf3cf3ef3df3cf3cf3ff3cf3cf3cf7df3cf3cf3cf3cf1c7fcf7ffbefbffffffef3ffffffcfffffcf5dffff3fffffffffcffffffffff3cf7ef7dfb2f7df7df7df3cf3df7ff7df7df7cf7df7cffcf7cf7dfbff3df3cf1c71ffffffffffffd75ff3cf3fffcf3cf7cfbcf7df3cf3cf3cf7fffffffffeffffbffffffffffffefbfffefffffffbcfffffcf3cffefffffffffffcf3ff7dfbdf7df7df7cf3cf3df3df3cfffffcf3ffffffcf5cf3cf3cf3cf3cf7cf1c71cf1c7fffffffff3cffff3cf3cf3effffffffffffffffffffcf3d75d7dffffffff3fffcffff3ffffffff7ff3fffffffffcffffffffffffffcf3fffcf7cffffbffffffffffffffffffff3fffffffffffffffff3cf7ccfffffffff3ff3df3cfffffcf3d75d7fffffffff3ff3cf3cf3cf3cffff7cf3cf3efbefbfffef7df3cf7cfbcf3ccb2ffcf3ef3ff3cffdf3dffff7ff7fffff3ffffff1c3cffffffffcf3ffffffffffffff3ffffffffbfffffffffcf3d7ffffdffcf5fffff3fffff3cfbfffffffffcffffffffffffffffffffff3cf3ff3d7fff3ff3ffffffffffffffffffcf7dc3fffffffffff3cf3cffcfffffff3d7dd71fffcffffffffffffffcffffffffffffffcf3cf3ffffffffffffcf3fffff3fffff3ff1c7bff3df5d75df3cf3df5d73cf3cf3cf1fffcf3efbef3cf3ffffffff3fffcf3c710f3f43ff3ffff73cffcf3ffdefffc3fffffffffffffffffffffcf3cffffffffcfffffff3ff30fffffff3fffcffffffffcf3ffffffcf3ffffffff3ffffffff3cf3cffffff7dd71c47fc30c30c3fffffffc30ffff3ffffffffffffcf3fc3cffffffcffcffffcffcffffffffcfffffffffffcffcf3cf3cf3cf1c7fcf3c73cf3cfbef3cf3ef3cf3cf3cf3cffff3cffff3cf3cfffffcf1c71c71c73fffffffffff3f7f3fffffff3cffff7ffffffcfffffff3ff3ff30fdf79effdf7cffff5fffcfffffcffffffffffffffdffdf3fffff3cf3f75c71fffd71cf3cc3fc3cc3fffcffffffc3cffdf7cf1fffcf3fffcffdffcffffffffffffffdfffffffffffff3cfffffff7ffffffffffffff3cf3cf3cf3d75c7fff3cf3efbfffcfdc71ff3c73fffffffffff3cf3cfffc30c3ffffffffffffdf7cf3cfdf7dc71fff0c3ffffc3ff3fc3fffff3fffffffffffffffffffffffffffff3cffffffffff3cfffffcffcf30f3c71c41ffffffffffffffffffffffffffffffff7ff3cf3ff3cf7fc3fffcffffffffcfffffffffffdf3cf3df3fffff7fffcf3d75c71c71c41fffcfffffcfffffffffffffffffff7df7df3cffffffffff3ffffffcf3ff3fffffffffff3cf3ffffffff3cf3cfdcffff1c7ffc71c30ff0ff0fffff0ff0ff0ff0ff0c3ffffff0fffc3ffffc3ffffffffbcfbffffffffb0ffcf3e71c71c71c7107ffc3ffffffffffc3fffcfdc71c71071c470fffc7cc3fffffffffecbff7fffcf31fffc7ff7ff7cc3dffffffffdf3cffffffffff3ffffffff3fffff7dffff3cfffffff7dffcf3cfffffffbcc3ff3ffffffdf3cf3cc3f41fffcfffffcffcfffffff3cf30ffffffffff30ffffffffcfffffffffffff7ff7df7cffdfffffdfbcf3ffffffffffffffffffcf3cc3fffffffffffffffffbcf3cf30ffcffffffffffffffffffffffffffffbcf3fffffffffdffcf3cc3cf3cf3d75f75d71c41fc7dfffffffffffffffff0c31c7fc71c70c3fcfcc31c3fc30f30c31ffcc3ffffffff7df31f7fc30ffff7cc3fc3df7cf3ff30f7cf3c71c41ffffc71c7ffffffffffffffffff0ffcc3ffffffff7dffcfffffffffffcffcff1f7cc3fffdfb0c7ffffffff7fffdffff7cf30ff0c3fffffffffffffffffffffffffffff7fffff7fff1ffdf3cf30fffffef3cffffffc7fffdffff7dfffffdf7ef3cc30c3ff31f71c7ffffffffffffdffffffffff7dffdffffffffffffffff79c7ffffffdf7ef3cf3cc3ff7ffffffdf7df7ff7de7df71f7df3cf38c3d45d75d7517dd7dd75d75f7df75f75945f75d75e71c718410c11c30c30c3ffffffce3cc70c71c71c30c30ffcfffc71c31c30c3ffffc3ff7cc70c30c3ffffffff30ff0c31c7fffcc3ffffffdf7ffffef1ff9f7df71ffdffdc7ef3cc30c3fffcc3ffffe7fe71e7ff71c7ff71ffdc7cc3fff9ffde71ffdc71ffff79c7ff71f3ce30fdd7dd45d75d45d75945c6104618218618608608618218608218618618608218618618608618218608618218618618618218618618618618618618218618618618218218218218218618618608618618218618618618618618618608608618618618218618618618218608618618618618618618218618218618218618618618618618618618618618618608218608618618618618618618618618618618618e1821861861861861861861861861861a6186882104104104104104104104104104104104104104104104104104104104104134104104134120) (nat_lit 0xe0371e0380df771df77ddf759df77dddf59ddf77ddb59dd775dd374dd374dc75cdc771da736da769da735da769da22cda368da0b9da368d6b599fb5fd7b5edfb5ed7b5ede35ed7757da35dda2f0da35dd6759d6759d66f8d6759d6759cef59d6759a0359d675699759be26b99759d67592bb59d66ef2bb59d66e82bb59da308d5f57d5af0d5b56d4b52dcb52d4531d4751d44b9d4751c2efeda30ccf2bdaf768c1f3ccb32ada33bcef3bcef3bceeeecef3bceee8ab33bcef3a8673bcef398673bceeee8673bceeb18673bcef394873bcef3a1ab3bceeef1ab3bd6f33da307cd33bac6b2ccb25c8b25d6325c971e92716c5a81a06fdc330ec42b19db0ac3eb19db0ac26e7cc709c1ae7cc707c02b1d6701be27d9cb00be2656c2fdbef6ebeefaac619beaf8ac729be2f89db05be2f8bc2f8be2f8996f8be2f7aa304bdef0992f0bc2f097af0bc2f0aa275bc2f0aa219bc2dfb7edfd56dfb5232b56d489a26deb07afa2589b68c1ebcaeabaaeb3daea752ef03ae6752e703ae6752e6f6ae61e2e779a7ab9879c8d9609ae61e6d765826b9ae2b6cd6b887cbacdef7acab2aae65acab1a9ab1c9725ac6b17c5dcc96b1ac6b186265ac6f09925fac6b186203ac6b186108ac6afabf2dabeaeab72babaa9aa731aaaaa9ae19aa6aa99e19aa6aa9ac6aaa6a8a8b02bb6a8aa2a87cdf3bb6a8aa2737cdf3bb6a8aa26484e18bb673aa2a32e762b76a4a8ad9c92eca8aa2a8a58a9aa6a8aa2a89f176e5d976a2a89f176e13976a2a89f176e1384ea2a89db76e1284ea2a729ca737bc829ca729ca7373ace9c845fe452d65c2997c5fd452d35ba979223a646d07ba96a5227d8adda54bd2f760c72948ea2f62ac676290761d44131255e90761d4412c655e90761c82bec655e90751d3413115468c8ba2e9da2ea1a86721bc412854ca85721bc2be854ca856f1bc87685a0e83a0e839fa84a0e83a0e839de84a0e836b9aebf6f8a09ad6b6fdbe2819fa7e2ba816b5adbf27ba021a868aea027c9f27cc367e69da769e7c9fa7e9f9a49fa7b9eda49f98360d7e9f984611199fa7e9f8309fa7c9f27cc367c9ee7bc327b888bacde159ea75992659d675862659d675992199d675862199d675861f49d67397674bb6739ce737ce649ce7363a649ce7363a189cd816057b9c9816041c9ca6f9beff9bded473689ae6e7b51bcbe6a9b666992b19b2699a6fb9a59e99ef99a65695aea9a66697a6699a657f2659966564d8e99665648e3996654c665994b99966497664bb6739926463a73991ec4633867e6084df157ce36665d95e5795f4f95e5795e57c9e5795e5795eeb95e5378df1a86a294e5d90a61a8a5b94a4e1d4751d64e93a4e508d93664a92a4590e45c9e4591644b7e458fa3c8ff47a623e904c6318c68f63d784c6318c68f63d774c6318c68f63d8e93f8ea3a8ea275b63189e3a8e929646c67623a55d296463a7623a8e9290123a9d627c0e3a2f4bdd82a08d9ca314c5316338ce331d4751d6338ce304a6328c1334cda04ce2e8b9314c59e4ce2d8b22a8aa768ca2a8a92c4b1a08ca2a8aa288a19f8a22a8a92a4a91a4a92c8aa316d6298a52a4a99e8ca298a1294a59e4a62789e2789d8a89db789e2789d6d89db789d294a56d89db789d294a46c3012a89d1344e2088e20882bb881852e7658261e8761d876ba876055f32ea761c8157ccba078710b42d0b42e1c42509872042e763a7a1b80cb9c8e9e86e044cb258261b810bac960986e0349ee68261b80cb9b9a0986d2148265865b46cdaa866198609f866624ab23b7618988bac8edd862148498fbb6a8862132eb21a921884d28c6aa4862132eb1aa92187ccbab6aa4862012eb21a7e18481079921880528c6a0a862012eb1a82a185c4bab6a06861b3639a9861825c982bb59c862186389f8611e477675fe1083a0eade0e844b9c8ea4835f92e7258260c288a2288e782dd22a0a9bb59c82a0781eb481df62e71f81e07866187ce0380e0238e0398cbb80e632e60383cb980e017c9dc976a2806017c5db976a280601551db76e5d806017c5db57e01806017c55f38e01806015555f38e01806017c5db974c680601551db76cba806017c65d80601551db805d1290a8a8997801fb7eeb07edf97e6af7e5f87e2ae7e0b72e0b5b4d6e7c5db76ddcb8ea27adea796687a9e8796687a9e5796687a9e779326bc1e779de4bc1e779de479eb579dcf73a5579de471b23b75e6791b7c8edd799e471add799e46f2dd799e46dedd799e475e94791e475694791de75694791de6df1fa91e077dde77ddfa95df7654257a938edd9765c8314c5765d93f8d941693561d9739ce73a35a6dce7408d2aaa22adcd4b47102e3d72dc94f948729ca728d7354fd729427292c1c00a8edc87193d51dc7719c6350d43f1c74f5c6715c570761a51c5715c570361a51c5715c571760a51c5711c571360a51c5711c57034ca51c5715c57171da51c561d86469cc70a4791810731c26fd31521ca729c0318c43f5ca509c04b07002a3b6f8961ecafa15326f9bd6f5b8c4e8a6f5bd6f5b7d0a886f5bd6f5b7c4e886f588620676e9bb720b96e5b9721b7411b94adb9721b72bdb94adb9258742bdb94adb96e0be8c9b872127729b86e0ba725b86e06dcc1326e1b84c53119db96d5b56d61d6f9b56d5b56d67e6d9b56d5b56d6776d9b56d5b56d6246d9b56d5b56d5a86d9b56d5b56d61d6d5b56d5b56d51f315b56d4b32c57d6c4b22c8196c1154551bb8dfa6bd7c5f32881dac5ecb9c96096ada0681a09f1a729ca729c30698a7254a605da529c7429817694a71d0a6019a529c74298056950a4290a429a4290a4291a42b8ae0c1a4290a40c1a4290a4015a45d8b9c7e0868d9064265688660e723a91a16759d9ed9d866186399b45506453497bd9445506453167bd942d8b02d7162ad94630bb7dd8d630b97dd8d9756e85aa17c58c9756eb72116318c9756eb72115b58c9756e972115718c9755f0118cd66f0cdd8c23c8f23d832288a2297e2b8ae0c17e2288a0157e224890717b224890057b5f56697d7a5f56597d7a5e96597d7a40891a9de95e1775ca665dd744c5745d0bb5d1742e5744350c5c573420ba5cd082e5735c55f57eed7cd715c4db585db7cd715c4db57ddb7cd715c4db36ddb7cd715c4751d4757cd715c475088227cd715c4db7cd7141d075c5715c4db36d5838d7141cdb38ce338d7141d0721d715b8b97dd6f5b16697d6a59d6697d6a5a130a91694bd2e03e9a581605796255a985816057962b52945817157ce356df357d6857e17a85db57d6b57e61845db57d6b57e17845db57d5f57d5d8455f57d6b57e618454b57d6b57e178454b57d6857e17a853857d6b57d988449d57d6b57d987fc9d57d6857d149648757d6b57c0457d6857c0457ef49c36857ef59d73757ef29d73757e5d57d5d9655f56558876a25615a52887242a25615a32cca3aea15615a32cca34ea15615a2208728ea15615a565585615a52887199222495a328c738a93561585354c95d4e50d387c1d950d4350cc85515850d4350cc850d4350d387c1d94994336cc8384e036d43508c0314c550942508750882250942508750101f50942508750114250a3450142b1e324f9394e2444f13a4ed3ab8a434ed344d21d765384e0c731ce2765384e0c731cd2765384e07f1fc9e765384e1341fc8b765384e13431d384e1404ad57759424d8d730103759424d9404acfd759424d9334a27e729424d9334a277729424d9334a0fd729424d8c62f0fd729424d9334c4df509424d8c6310fd365424d9332f1424d9362fd364d8c63149c729334d87e1f49c729334d933315334d9331bc114cd334cc6f4cd3350076626384b13335c76626384b1334b07002a3b4c8c530c9e721324c9324c5374ce8a4c5314c529b62884c5314c129b0a884c5314c127b3a844c5314c127b0a844c5324c537b0a334c5314c536b0a324c5314c533b0a324c5314a9358ca324c5314a9364ce324c5314c129b0a304c5314c127b0a2c4c5314c1bd4c5304c1418adbc4c0c330d418adbc4c051144578adbc4c0c330c986f9304c07b1ec986f9304c13030d536f5304c0c330cfb6f5304c0c330cd86f5304c0c330c9b6f1304c0c330c9b4c1304c07b1ec9b4c1304c12a49d2c4b12a1b92c4b1321b8044c92b4c86e4c92b4ab488d12a4a92a4c6328c92a4a8bf312328c92a4a92a4d9338c92a4a8bf320c68c92a4c92a4de327292a50d335012a50cc650a914cd2a4a9264ad2a4ac6e0112a4a92b1b92a4a8c01b8bf4a9294a529c56304a5294996d4a5264a5294994f4a5264a5292e4b94a5290e4394a67549b034a6752e7034a6212e7034a52749d3e6ddb549cbb2ed3e6ddb549c3b0ec526d5b549d2749b306d52749d2749d9e6d5274992749c6c2e9274992749927499261b891498ba498ae2b83046464190054644f138a44604f134a4460330c8a4460631881745c4f1308f45911446204481705c17d63254401705c1798aa243c1705e62a890f0dc379950e0dc366850c1705c1710b1705b1710b1705c1701f42c5c1705c05d0b1705c1700442c5c1705c0050b308c2308c29510a308c2308c19510a0b82e0ba544290a3510a4290a428be4290a4290140501428e338d01428ad1d0ad3cd0a0b82d36d0a0b82e0b8704285c16c5c4245b16c5b4243416c5b4245b05d0916c0142475088040124e41cf83dd7141c5c1245c4002d0b42d8ecfe0dc375d4f83c8e338ce3590f21a4695c4f13b8e6674ef1e0781e0785e4ec0b8290b8ca3b0ea391e53a42d0b4c1738e7390e4390e4870e405c1705e62a88e305c1798aa238c1705c1796aa238c1705e5aa88e31d42201004938e33d8e338d627cce33c4e338d627cce3865f57cce338cd9394e376ce338ce338ee357ce327c9f21c7e57ce321c8721c7e57ce31f95f38d5f38ce31750138ce338ce338cff38ce336ce338cff38ce3364e338cff38ce338cc638cff38ce3318e3364ff38ce3364ff38ce3318ff38c9f27c9f974e338ce3364e338ce338c9f2609f27ce338c9f25c9f27ce338ce3364db364c638ce325c98364c638c9f27c2194c8738c9f27c219408738c9f25c210485438c9f25c5438ce0358c5315d9380e01d475b64e0380e01d446118e0380dc370db375f3378db3218bb2a9636c2d0b02d8d0db36cc93855850cdb36cda36cdb50cdb260852749836cdb2607c25c7e36cdb50cca411d91b8db2607c08412150db2607c150db50cc9010dbbce64cbcdb1d422010048ccd9364c0625d6508d9364bf2ed2a364d936475010d9364d91d4202ec1f364d91d41f364d91d4bb364c1304c13063235c771dc771de3235c771dc771ddc935c17058c135cd62f846119c8358750ec04011c8358ca328f0a4d6d344ce335e4340cc32de43402d0b02d8d0ca318c63c1e2548ca1f87e2a9e2548ca318c02a9e24ccca1f8762a9e24b0ca1f87619d044b0ca31c7f22dd9328ca318c0304ca31c7f180fe21cca320c45228a700c821475521ca700c821475218d9700c81f87d16cd94ccc8304c02a9d54b0c61dc762a9d54b0c60f03c0f07035cc6318c65c5bf318c6318c6451bf318c6318bb2ecbf318c63183b2ecbf318c61dc762a9d5304c61dc7619cfa304c6304c0304c612448304c61f86f1f8c61f83b044bb07cc61f83b07cc61f86f2ecc61f46f279c84acc51f46f184d64acc5314bb300c5310c32fa8971cc4310bb71cc4310c32ee8d6f4c4310c32ee896f4c430cbe51e2c6f0c31ec51329be30cc31ec7b261be30cc330cc3505bd30cc330cc33edbd30cc330cc3361bd30cc330cc33613130cc31ec7b26d3030cc330cc33ecc430cc314451321301ecc3304c1790c1304c11b5ce304c13041f738c1738c11dc771dc776e8c1304c1304c1500c11dc775c632304c11dc7745232304c11c07041d2a304c11c070450bf304c10f03c0f070304c105c16304c105c12304c14c86e314c01f46e1f4c014c3b169321d4c02fcbe6f4bf50d3350a3b500bf1d43a1bcbb1d4bf1d43a07cbb1d4bf1d43a0446d07cbf1d43a07cbf1f46e1b4bf1d43a0441f2fc7d1b81f2fc750e8bf1d074505b84a4be1d074210bf4a4be2f8ba4a4be2ecbb2ef7bc80bb2ecbb2ef73accbb2ecbb2ef46a34bb2ecbb2ef15a1cbb2ecbb2ef15718bb2ecbb2eecd718bb1b46d1b6c26f0bb2ecbb2ee8c6dcbb2ecbb2ee2b6dcbb2ecbb6dcbb1bc6f541b62ecbb1bc6f3e5b62ecbb1bc6f355b62ecbb1bc6f3e5282ecbb1bc6f355282ecbb1bc6f311282ecbb1bc6f164c52ecbb1bc6f3e4bc2ecbb1bc6f160bb2ecbb2ecba2ecbb2ecb92ecbb2ec6f2ecbb2ec6e2ecbb1bc3b261be1bcbb0ec3b261be1bcbb0ec3b16dbe1bcbb0ec3b165321bcbb0ec3b164c51bcbb2e8ba2eb156dcba2e8ba2ea876dcba2e8ba2ea2b6dcba2e8ba6dcba2e8ba498ba2e8ba2eb152ecba2e46ecc0b92e8ba2e46e9e4b92e8ba2e46d2e8ba2e4b92e62b6d4b92e4b92e7142ecb92e4b92e6cb2ecb90cc31228b41fc7f1fc1277cae2b87c2b8ae1b4ae0b82e0b8702b418060180488e2b0330c8a429c2f0bc2f014a70bc2f0bca70bc290bca70bc210bca703807c8e952982e0a46e2942e0b82e2942e0a41f2942e0b82e014a505c1705ca505c1605ca50b82e0b8a40b82d0b8a40b82e06ca40b82e014a40b82e008a40b82e004a40b82e29049124490f0cb288491243c0f0cb2882d0b4c12882d0b4492882d0b42d0e8a20b42d0b4172882d0b42d004a23d4f4994a13d0f1990a13c4f15c4a027c97284d957c9f27c9727c9f38c9f27c970845438c9f27c981244938c9f27c970844938c9f27c9738c9f27c97084121509f27c7e084121509f27c971509f27c7e1509f27c6e27c9f1b49f5609c0b4221249a1244905c1226543260981f0971f8db260981f0db2615f21497844db25cd91d4752fc9725cd91d475314970942506c8f08c230088f2308c2308e6008c0942506c8a088220048a0f03c0f03c32c881284a118272202d0b02d8d08721c8721c7e57c871f8542a9e25488750c8721c541595836c8721c491249c36c8716c491249c36c8721c461587e36c8721c491245b36c8716c491245b36c8716c46089db1248721c460855f1248721c460f07e1248716c46088531248716c460882c1248716c46088241248721c46088221248721c46084121248721c461248716c461248720c81594821f87e1f87e5947e1f87e1f87e58c7e21c541255836c7e21c54150fe36c7e21c54124fe36c7e21c5436c7e124482a9d53047e1f87e25cfe1f87e1f87e1f8fe1f87e1f846088221f87e1f87e1f87e1f445088223587d1e4775307a50c781dc771dc776e8771dc771dc774b0771cc721cac74ac771c0701c0703047705c12304771f849124541dc7715049124541dc77088221dc7708822088221d0771503c08853124771503c08824124771f84608822124771f83c08412124771f83c124771503c124771d8741b9b7314761d42008020938751d47501318764751c8701cac24ac751dc6f4ac754a86e2fc751d47508a911f4751d420080be1d4751d446080201d4751d475084121d47504812048121d4751d4751d4751d475088220f0751d470088220f0751d475012390ec751d4200806e088751d4200441f088751d446088751d420088751d47507c751d46e07c751d46e01239010751d420010be010751d4200106e010751d4200441f1d4750800407c751d42007c751d4751d4751b8751de431c0701c0701c2431c1571c1491c1401c1381c1331c0721c0728c92b1c06e1b86e1b9291c03c0f03cd50c11c022088226c8701c03b0ec674c83c1c13f1bd321bc6f1bc6f8c5291bc6f1bc6f8ad291bc6f0e8bb1bc6f1b61d49c6f1bc3b0ec9b49c6f1bc3b0ec5849c6f1bc6f1bd312f86f1bc6f1bcc42f86f1bc6f1b51f2ec6f1bc3b0ec582ec6f1bc3b0ec522ec6f1bc6f1b46f1bc6f0e46f1bc3b0ec5849c3b1be301b86e1b9b71b86e1b86e8c12c1b86e1b86e49d2c1b86e1b86e2e92c1b86e1b86e8ad2a1b86e89d2a1b86d1b86e49d2a1b86e1b52a1b86e1b86e6dd291b86e1b86ea1d271b86e1b5261b8750e86e2f06e1b86d0e46e1b86d1b46dc55bc1b46d1b46db09bc1b46d1b46da35bc1b46d1b46da35301b46d1b46d8ad271b46d1b5271b46d1b46da1d261b46d1b46dc54bb1b46d1b46dc50bb1b46d1b46db34bb1b46d1b46db2cbb1b46d1b46da2cbb1b46d1b46d8acbb1b46d1b4bb1b46d1b46d8ac6d1b4390e46d1b46d07c1f1b4390e4111b46d07c111b41f07c111b42e0b8021ac2e0b8011ac1b05c6a06c111a8491183b364c61a02e0b8021942308c021902e0b8640741d994630741d6846306419004630741d5c46204010042df17c100341095c5f088220045e39cba7dc5d39cb97dc5d014050159a1742d0856e1742d0816e1742d07d6e1741705d011742d084dc1742d080dc1742d07cdc1741705c171745c1705c1721c1705c1705c1721b170180456e1702307cdc1703c0f03c0e8c11702208822080771701705c3c170170581f1701705c171701705c011704b1244b16cdb16c770b0677687e16c22088220807716c1705c0516c5b0e85b16c3916c1705c5b05c1616c170485b0481216c170481715449120aa754c115049120673e8c1150481202a0905314c0802009b0a321481204812b8d5f12c16058160487e12c12048120487e12c120487e12c12048120484b1284a1284a3b44a1244939049014050140539049124491244938c49140491249c36c4912c491245b36c491404936c4912c4936c490f03c0f070304490f03c0e86e3044901405014c1124010040194c87124490f01304c7e124490f0120487e12401004010047e124010047e124491244915077124490f04914c77124220882208877124220882008077124490f077124220882008075124220846e12401004010045412401004541245412417048010844900401004011240100401124090200a76448120450ec3b3144812045044c512048114013144812046314481203a048121d8481204507c6e07c48120451b848118461185b36c470a82a0a83036c471184636c4711846118531f84711846118541dc470a82a0a82d1dc47118461dc470200802409500461183a0e83b1d8461183a0e8be1d446118210587014c46118210842214c461183a0e8bb11846118200483c11846118200443a118461182004812118461182004446118460800401046118460800111846118201184611846084120f0460a82a010120ec4604812010120ec4604812048460800400446048040044611820012391184608239118460e84608004118450e8040103b114450e8041b804114450e81f114450e845108413a0441003f340440f83d33c434cc3c0f03c0f0493283c3283c0ec3b3143c1dc3c0842119cc51c03c08020080241203c0e83a0f03c0842119c7d0883c0ec3b0ecbb7643b0ec3b0ed277243b0ec3b0ec6f7203b4c83b0ec3b4a43b0ec3b0ec3b3143b0ec3b044c50ec3b0ec013143b01c072ec3b058110ec3a0e83a499c90e83a0e83a6f1270e83a0e5270e83a0e5260e83a0e83a498c10e83a0e83a0e8c10e83a0e8be0e8390e4390e4bc0e83a07e2b2e83a0f03a0e9b62e83a0481107c3a0e4390e74889c390e4390e7482ec390e4390e7152ec390e4390e62b2ec390e4390e5b72ec390e4390e5b52ec390e4390e62b2e8390e41f0e62b2e8390e4390122b2e8390e8398acba0e4390e4396f0ba0e4390e4396dcba0e4390e4396d4ba0e4390e4394c0ba0e43907c394c0ba0e4390e41149cba0e4390e4392e8ba0e4390e4390e4ba0e4390e4ba0e43907cba0e4390e4396d4b90e4390e41149cb90e43a0e40449cb90e4390e4048ac6e0e43a0e62b1b8390e4390e62b1b4390e4390e5bc1b4390e4390e5301b43904411045be0ec390e4390e5d90e4390e4390e5be0e4390e4048586d0e4390e439244390e4390e43919c390e4390e4390e4390e4110e439044110e439010040e4390e4110443904411044390e411010391d4208b0391d4204c439044110e4300b42d8ec7e0e0800b42d5607e0e0e72e5f70d418044dc0d41705c170c4050140577c3001405015de0c005014050159a0c00501405014940c005014050c0200802001430014050c0050103008020080201dc2e014050142e014050b817048c10b42d0b42d270770b42008020080770b401004010046e0b41204812048460b42d0b42d2702c0b41805c180b8230b40100401004200b405014200b422088170b412048120b405014010b40501405014db0ac0501405014770ad960a9950a95f0a822088220b8760a846080122f0460a82205812048460a822088220b8450a846080122f02a0a846080202e82a0a846080120482a0a875080010442a0a875080010a82a118200042a0a8750802a0a8460802a0a82a0a8010a8220801f0682a07c1f07c050a801004010142a0a82a0a8210842a0a0250963b1d82508c2308c2323023638225882208822088702b02208822088222202201405014011f8221dc2207c1f07c1f1c022044111c02207c1f07c391bc221b82205c17048531242205c17048481242205c17048121242205c171242204812048241202205c16048fe1182208821088531182208816088531182208822088261182208816084211182205c16048211182205c12048211182205c12048161182205c11004011182208821015be0e8220882205c220a82205c12048210a82205c12048160a822088200446e08822088220882208822088200802008822088200101f088220882204812088220882208822088200882201004010040802205c11004010582205c16048fe0482208822084120482205c12048120482205c16048050482205c160482205c120482208822084120142208820080120142208822014050142205c120142205c110040101022088120102205c1201022010220040100422088220882208022088110882208421084211fc2108421084211f8211c0211c9321b82108816058531182111821014481182104411044120f021088220882d0ec2108421058210a82104812048150a8211c0211c9320a4211c0211c87d0a4210842105821088210842101c2108821088110102105821084110100405821058160101204821084120100404821084110103a04421084120100401421084120103a0102108411010110102108412044040842104404010040842104804084220440408421044040841f07c1f0a9ba0802007d260802007cba0802007d301b820088220882d1b8201b82008816080211182008816048211182008816118201d420080bb0e82004811044120e82004811004010e82008821095320a420088210947d0a4201d4210a4200801f0446f084200882109532080200802007c6e08020080120101f08020048120481408020010040101208020080120100408020080120102008075084200802004820080200101f080200441105820080040582008020011be0102004411010be01020048120107001020010040e40408004010040a804080120440100404080200800408020010040802008011080200800408021084200802008020044200800408012010200801f07c1f0b1b807c1f07c1f0a9b807c1f07db707c1f07c1f0b12a07c1f07c1f07d2907c1f07c1fa1d2707c1f07cba07c1f07c1fa2c7407c1f07c1f8dc7407c1f07c1f07c7407c1f07c1f3e46f07c1f07c1f0e86f07c1f07c1f07c6f07c2007c1f6dc6e07c1f07c1f49c6e07c1f07c1149c6e07c1f07c1f1b46e07c1f07c011b46e07c1107c011b46e07c1f07c1f1b81f07c1f0446e07c1107c111b81f07c1f0106e07c1f07c6e07c110446e07c1f07c1f6dc6d07c1f07c1f6d46d07c1f07c1f49c6d07c1f07c204986d07c2007c1f2e86d07c1f07c1f07c6d07c1f07c6d07c11044110483b07c1f07c1f4983907c1f044201b43907c11044110443907c1f07c3907c1f0443907c12044110e42007c1f07c2007c1f07c202e81f07c1f044112e81f07c1f044111b81f07c1f0442007c1f07c11010040481f07c04010040481f07c11044040101f07c1f0441f07c750801107c1f07c1107c11044041b80407c11010041b80407c04010041b80407c04010040840407c04010040800407c1f0440407c040100407c1f0040407c1f0040107c75080114a01f038077981e00401004012381c00401004012301c00401070010041900401004011f81800401004010801898aa205f7077c175581754817004010040150c1750c1705c1705c17500175001700401004014fc1700401004014e01705c1705c174b0174b01700401004014ac1736c1700401004013281731c17004010040130417304170040100401300172f01724c1700401006e323017004010040121c1701806018061f81700401004011f8171f81701806018061dc1700401004011dc171dc1700401004011d817010040101f1c01700401004011c0171c01705c1705c171701701405014011701700401004011701701405014011281701004010050f017004010043c05c010043c05c01004010e81705c1705c170a817004010040108c1705c1705c170881705c170201708817010040100408817004010042005c2005c080200805c1705c040100405c010040105c010040105c1705c1705c1605c17048170481205c17044170481105c010041705c01004010053d058010040100529058c005801004010047c05801004010047b05801004010047605801004010047505801004010047405805014050144605812048050583b05820058120480505816058040100101416058120481605801004010141605c12058160481605811058120441605806018130180504c7e57c1257c12004010065321c1201405014221f8120887e048050147e0487e048120481204875048050140501475048050140400475048010040100475048120481212449048120481205c4904801004011241200449048120481208446048120441111812048110040511812004010040511812048121181204811118122e83b04812048110ec3b04811044110ec3b048390ec1204812044120ec12048120443b04804010040103b04812048010ec12048120ec120ec120480449c3a04805010051143a04805010050583a04811044110483a04805010050483a04812044010143a04812044040e812048110e812004010e812014050140508812048120483b08412048110443a084120481204421084120481101012084120040100401084120481108412048110443a080120481104439080120100401012080120481101011080120040100405080120481108012048110443a05812048110102005812048110041605812048040581604812044110581200401004050581200401004010581204811058120480405812048110443a048120480400411048120100400405048120040100405048120481101012048120100404812010040040104812048110481204804048120440404812048110043a044120481100439044120100401005044120040100405044120040100411048040101104811048050140401005048120440504801004010140404805014040040404811010040040404812044010440104801004010041204c110041204811004120140500412004010041200412004010040504812044110477bc8011044110474bc801104411c8011044110474bb80110441104773acc110441104748a3c11044117381104411047486dc11044114a411044110468749c11044110473e2ec1104411046cc2ec1104411045bc2ec11044112ec11010042ec11044112e8111c01104411045261bc11044110446e1bc1104411044391bc1104411045b71b81101004010041b81100401004011b811044111b8111b81104411046301b41104411045b71b41104411045b51b41104411045261b411010040101f1b411044111b411044110441212411044110443a0f01104411044110f011044110446e0ec11044110446d0ec11044110443b0ec1104411044390ec11044110441f0ec110441107c3b04411044110443b04411044110ec11044110103b04411044010ec11044110ec11044110441f0e8110441107c3a04411044110483a04404010050483a04411044110443a04411044040e811004010043a044110443a044040103a044110441189c3904411044116dc3904412044116d43904411044116d439044110441149c3904411044114983904411044112ec3904411044112e83904411044111b83904411044111b43904411044041b4390441104411044390442004439044110443904411010390443904412044112e820044110440401020044110441149c1f04411044111b81f04411044111b41f044040100407c1f04404010040481f04411044110441f04411010040441f04404010040441f04404010040101f044010040107c110481107c110441107c110100407c110040107c1107c110040100405048110440404811044040452604411048110106f04411044110446e04411044040106e04411044110106d04411044110443a04411044040103a0441104404010390441107c010043904411044010043904411044040102004411044110481f04411044040101f04411010040101f04411004010041f0441104811044120441104804010120441100401004010441100401004110441104411044010041104404010052e80404404010041b804044040100408804044040100408004044040100507c04044110100404404044110101101011044040100401011044110101101004010110040101011010110481100411044110041104804004110040100411048114a011020054a011044040446d044110106d0441104404044110101100401044110300c03373a700cd2a94024090241f73809020080236071408020080234c7140802008022e27100802008022325000801c0701f737380701c0701ec76f40701c0701ec24a40701c0701e322f80701c0701f152ec0701c0701ec22ec070040100405058071dc061c006def200176ba5005014050142d9e0050b6780142d90c05d99ce015ce015c30140501405a25b7014051b52a0140501126014e40175432c053040501004012892ec051f8051c00501405170051700512805d9849014050140504849014050144901449014120480508446014120480408446014120480108446014120480105846014040100100446014050146e0ec050140507c3b014050143b017540e8050140449c3a01404010010042a014200141f0140100401004160140401005058120140501401048050140504805048050040100401044050440504804044050141201001014050481201405048040140500401004160100501404010050100501405004010140501401014010040101412048050140401404010050140401004dcdce0100401004d41ce0100401004125ce0133f6e8046dcc5010ba3140401004010042fc0401004010042f00401004012892ec0401004012872ec04010040122d2ec04010040122b2ec0401004011b72e80401004011b52e80401004011272e80401004010392e80401004012c11d40400401004011d4041d40401004013661c004010041c0041c00401004012301bc0401004012cc1b80401004012881b804010040122b1b80401004012271b804010040446e01004010041b80400401004011b804010041b80401004013441b40401004012871b404010040122b1b40401004012271b40401004011bc1b40401004011b71b404010040101f1b404010041b404048120042111804048121180401004010110f004b0c3b01004010040ec04010040ec040ec0401004011b70e80401004011290e804010040103a01001004010e8040e804b04390100401004a243901004010048bc3901004010046dc3901004010044a439010040100449c3901004011270e40401004010ba0e404010040106d0e404010040843901004010040103901001004010043901001004010e404010040e404010010e4040e40400401004010a804088040840404804044ba08004010040100408004010040128b07c04010040128307c04010040123707c04010040122b07c04010040122707c0401004011b707c04010040112707c04010040112607c0401004010f907c0401004010c307c0401004010be07c0401004010bb07c0401004010ba07c0401004010b907c04010040106d07c04010040103907c04010010103907c04010040841f010040100407c1f01004010040441f01001004040441f010040101107c04010040100407c04004010040407c040101f01001004010041f010040100107c040100407c040100107c040040107c0407c0401004004050580404804010390480400401004050480400401004120101201012010010041201004010046dc1101004010046d411010040100449c1101004010042ec1101039044040480400421044040040100421044040100108411010040100407c11010040040107c110100401012044040100404411010040100101011010010040101011010010040100411010040100104404004010041101001004010440401004044040040104404044040200401c040480401011014040480401404a380401004011b5010042f804010ba01004010040106d01004010040103a01004010043943901004010040ec39010040100405c3901004010040483901004004010043901004010040101f010040100107c04010040100104804010040105604404010040103b0440401004010120440401004004040440401004010010440401004010110100401001044040100100401014040100401005010040100485804010040100447c0401004010041580401004010040ec04010040100408404010040100405c040100401004048040100401004010040100401001004040100400401004040100401004010040100101004010040100400401004020100401004004010100401001004010100400401004010100401004004040100400401010040040100404010120100401004010040100400404010010040401004010040100111401010040104500404004010042200404004010042000404004010101f00404004010041f004040100407c01010040041f004040100405801010040101200404004010101100404010010440101001004110040400411004040100401001010040040400404010010100100403004040040100401010040100101004004010100100401010010040400404bc671ce004a3804048114c8040481149c04010042ec04010041b4040e40404811010210101201021010120441105c040480405c0401004044040100104404004010440401405014050101101004014040040100405010040100501004010e5010040100401004004040100401001004010040401004004040100100404004010040400401004040100401004004040040101001010040800200b7f738014ac014a4014a00131c012f80100401007482ec0100401007402ec0100401007152ec0100401006e12ec01004012ec01004bb00401004ba004232300123001db888006e91f801b8c7e004221f8011f8011d4011d0011c00100401006cf1b801004011b80100401007441b40100401006d71b401df05c0076e1700117001db44a004490043c0043b00401004016d43a00401004010443a00401004010043a0043a00401004010443900401004050e401004010e40194c230042300422004210042000401004018c01f004010040149c1f00401004012e81f00401004010101f00401004010041f004010041f0041f004010040105c1700417004160043a048010441200401004010141200401004010101200401004120041200401004018c01100401004016dc11004010040149c1100401004014981100411004bb04401004012ec1100401004012e81100401004111b41100401004011b4110040100439044010e411004010040107c110040107c110040100416044010040104411004010040504401014110040100401010110040100404044010040100401044010040100411004010440100401004110040400411004010041100411004080040700401004010e40500401004010440500401004050040500401004011b80400401004010e80400401004010e404004010e404004010040107c040040107c040041f0100100412010010040100411010010040104404004110100101404004010040101004004010040401001010040040100401004040040100401010010040400401004040040400401004010e80100401004010e401004010e401004010040407c01004010041f004010041f0040107c0100401004010440100401004110040104401004050040101001004040040100401004040040100401010010040101001004040040100401004010040100401004010040100401010010040100401004010040100401004010041107c010040107c0100401044110040100411004110041101005004010040500401004040040400404010010040100401004010040100401004010040100401def20d2f20c836aa5348a3f46a374a791e431dde77b4873849739ced21ccd05c971dc6d852cd192ccfd2cd152ab452ab09294a4e4b00c0decbbd0cbbc54bbb48bbb34bb2eed22eac42e8bab08b90847e1fb641debf1d074d9870d5070d4c70c6c709fc704907048c701c2321be2d1bd271bc1f1bf3e1bb191bb171bacf1bac41ba341ba301b9291b9271b86eb486db206db106db086dafc6d8c86d8c06d1b4171705c0484a12812124490443c0f2270edb70ed260ecba0ec6d0ec390ec3bd503ad4c3a89c3a0443a0eb450e6c90e6c20e6c10e6bf0e6890e6320e6310e6300e62d0e6270e5b50e41f0e4040e4390102308f1b08ae508ade08a9408a4d0880408822b902194421940219302192c215142101021087190800408020a501f8c01f4a41f49c1f4981f2e41f1b41f0e41f07c1f0441f0101f0041f07edb05e4f05c0105c1704812044120041204b7f0477b0476c0474504719046c90462f046270453d0452704526044bb044ba044b90446e0446d0443a044390441f04411044040440104411020040140101405d9804b8c04974048c0048bc048b00489c0476c046dc044a40449c0449804350042f8042ec042e8041b4040e40407c04044040140401004004010100101004db801d3c01d3801d3401c6401b8c01b2401b1401a5001a4801944014a40149c012e8011b4010e40107c0104401014010040400404004010040100401dff6fdbb66d3f4ed36e3a52929765193a4c92e439022c7cddb709bd57d4651143509314a527494fe364c62f8bb1f86d14c3a0e4010041f07c1204405010010040100401)
def ax1 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(FU >>> (60*i))%1152921504606846976
    let c:=ax0 l
    let t:=if l<8 then 35 else 5
    (c ((u >>> 0)%1024) <<< (0*t)) |||
    (c ((u >>> 10)%1024) <<< (1*t)) |||
    (c ((u >>> 20)%1024) <<< (2*t)) |||
    (c ((u >>> 30)%1024) <<< (3*t)) |||
    (c ((u >>> 40)%1024) <<< (4*t)) |||
    (c ((u >>> 50)%1024) <<< (5*t))
def FV:=inflate 12 6918 13 (nat_lit 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdf7dfbffbfffffbff3cfbffffffffffffffbcf3cc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffdf3df3cfffffffffffffffffdfffffffffffefbefffffff3cfffffffffffcfffffffffffffffffff30fffffff7df7fffffffffff7df7df7df7fffffffff0f3fc3cc30ff0c7ffffffffffffffffffffffffffffffefbfffffffffff3ffffffffffffffffffff7df7ffffffffffffffffffff7df3ffbefbffffffffffc3dfffffff7ff7df3fffcf7df7df7df7dc30c1dffff7df7df7df70c3cc30f3fff0ff0c3fefffffe79fffffffffffffffffffffffdf5ffffffffffffffffffdfffffffffffdf5ffffffff3df3ffffffff7df7ffffffffffffffffffdf7df7df3df3cf5d75d75c71c41fffff7df7ffffffdf7df7df7ffffffffffffffffffff1ffbefbfffff3ffffffdf7df7df7df71f3cc3c41ffffffff7dffff7dffff7df7df3cf7cf3cf3dfbcf3cf3dfbff7c73c7befbcfbcfbc7fff3ff7df7dc70f7df7df7df7df7df7df7df7df7df7df7df7df7dc30f7df7fffdf3d75d75171c41df7df73f7df7ccbcf3cffcf3cf3cf3cf3cf3cf3cf3cffcf3cc1fc3fff0f7df7df7df7cf7df7df7df7dc3df7df70f70f7df7df7df30f5d65171841df7df7df7df7df7df7df7df7dffdf7df7df7df7ff7df7df7df3df1df7df7df3cf5d71cf3cf3cf1cf3cf3cf3c77df7df7df7df7cf30f70f7df30c3cc30c3cc30c10c30c30c30c30c30c3dc30c30c30c30460820861860820820860820820860821820860821861861861860820861860860820820821820860861861869a6186084104104104120) (nat_lit 0x8d18d18ce8cd9189159139128d293891a91490f90e8c29379199118c68c47a795485b91085185085293991990f8498436ba93f7ee90d8488466b99647d090c8478456b99657cf90b8c58c37a790a85c8c88c18bc79b9098538c778b78a78990784a8c07967967947928d08bf7967967937918d08be7967957937908cf8bd88888888697c93388d88888888697b93388d88788788597492188c85a7cc7ca8a686d8678597cb7ca8a186b8666f36f06bc8a57d38646f26ee6bc8a07d286386085d8718d891686286085d8728d891686186085d8718d891686185f7da8708798cc85e84f84f8528b988085760860360093e7d984482d82b95589b84082c82682582482392782780f80f80b94f92580f80e80e80b94a92680e80e80e80b94a92580e8d680094087b8028017f87f57f37f28e37fe7fa7f77f47f18f67fd7f97f67f47f09247fc7ed7e87e98ef8967ed7e272e72b72a8db7e57e47e47e39468dc7e47137117d48ee8847d57c770d7c68b17ec7c86fd6fc6fb8af7e77c07ba79e84d8768687bf7b56fa6f98758547bd7bc6f76dc8738567bc7b46f87b38748557bb7b97b78c98778657b67b46f87b38037be7b478f6055ff9237c37b278e6045ff8997c27b178d6015f08306dd7b06f46bf6bc8b07ec7af6b86b45ff8b37ea7af6b76b45ff83e7ea7ae6c56c26098a77d37ad6c46be6098a37d27ac6c46be60989f7d27ac6c36c16098a47d17ab6ef6bd6bb8ae7d87aa6076025ff8b27d67a96076025ff8327d67a87b87a284e9178587a07b87a184e86f7c179f7dc6db79d9307ef79c6ad6ac6ab95884b78c51b51a5198e186978877e77e77d98195677e77475d76c83777277375875875798195675875675675597f92275674c74c74b97191f74c74774774496291e74774574574396191d74568368367f95388a73f68368367f95288a73f73a73a73995e74973a73a73a73995c74973a67467467394388972f72d72d72c94274872d7257257247238d97277206e26e177076272272170a71f7717337226e859b6e077071972264559b64176d6687227157147128b671c71670f70e7c98aa7347107057047038b671870c64d5ab7028b771770c5ac5ab70283f66670b6e66e47a69358a87096e56e37a68fc89d7087007006ff6fe8d57077007006ff6fe8d47077007006ff6fe8d37066d26d16d08a97286f66b66b55ff8987eb6f56c46c26098a07cd6f26c36c06098a57ce6f16065fe5ff8947d76ed64459b4ff75c6466e76d86d86d76d68cb6da6d56d56d36d47e06d936a3693688df91c6cf3663673688dd91b6ce10c1031015fc7976cd6cc6cb6b06c66b36cc6cc6ca6b06c66b36cc5ee5ed5ea5e26b16c95ee5ec5ea5e26b16c95e85e845635d5306ae5e75e445635d5306a95e75e445635d52f6a95e55e445635d52f6a868e68e68c89775a68d68268067f95788b68267e67e67c95f74967e67d67d67b95d74967d65b6596558fb80865b65b65a6558f780865b6576576568f97406576576576568f874065765065064e9317ff65064c64c6499457fb64c64259163e76f67663d63c63b6378f47e163c6396396388f373063958058057f58273863663361263275b64363361e61e61c62b8da62f62662662462580d62756456456396773762161d61d61c6238da62061d61d61c6228ca61f6184d84d376b6196186184d828676b2d06186184d82866a32d06186114d244469b48861161060f2868fe2c86105545515528195b660e47f47f42c42c6705f15ef5ed45a5446b25ef5355354565285385eb53552e4565285385eb5355314565285365eb5f35455296af6aa5e95e85e845635d5305e85e85e645635d5305e85e152243d34c52f5e35e152143d34c52f5e35e152043d34c52f5e35bd5bc5bb77a66a5bd5a45a45a59708e05a659f59f59d8fa75359f59e59e59c8fb75259e58858759496d76059558858759496c76059559259258f8f573259259a58e58d76e5b559058c58c58b95b74958c58a58a58a95a74658a58a58a58a95974658a57e57d57c8ed73557e57a5795788e273157a5a92de84c69c58657757057056b56b7365754e94e94e34e467157255e55e55e56271e55f54153f26868a2cd54136336336235d5f753b1a41a41a019f5f553a1a41a11a019f5f553a1a21a219e1a052b5390f50f50ef0f252a5390f50f30ef0f252a5395355355295436c75385355315295f26aa53853553152954360a5385345345285286c853553452d52852860b5351fd1fc1e81cc82851c50850750683c5ca5084fd4fb4f769a5024fd4fe4f94f68426694fa4fc41a3e77824f84f84ee49a4dd77c5054eb4da4053de6a04f14da4d94053de6a04f04d93fb3ec2b07782d24d44d04cf4cd92f8094d04c64c64b182e6634c64c64c64b18146624c64c54c44b08ac6604c54c54c44a98ad65f4c54c54c44a98a263f4c54c04bf4b089e6404c04bb4bb4b84b980c4be4bb4bb4b84b87df4be4b34b34ac8ab6584b34b34b34ac89c63a4b34b24b24b18ab6584b248447546277b50549c48e48e48948a64a49148d48d48b4aa64848f4824814807516514813023012ee31858947e49947c47a80450f47c49847b47a80550e47b39239238a38a5744794a04784716544dc47847647647047062e4773a539637a5c64b747446c46c46693c63046c46946946946f63546b3102281e93184e146a2271f01b13184e04684634634614a662a4644634634614a562a46445d45d45d4a662a45d45d45d45d4a562945d45845031669945c45845845331669945b45845845031669945945836135e35b5435374574544522378ba28a4554533422345ba2944530dd0dd0870870c345043e43e0873160b745032d32d32743753344334e32f32743752c44332d32d32743752444334e32f32743744d44334f33131731732a44334f33031731732a44334f33131723732b44234f33132743d52644132d32d32743d52644143a43a4375df42144044f33232848753d43f43e32923753c35543e2102101e81c77de43b43942e2fe5e043c4392162162153774ea43643143142d42551243443143142d4255114341371371241244e74330080080087dd43231d31c2365dd1c543023e23e2354231c442f30d30521b5dd1c342a2242081e74231c24292242081e74231c24282271f01b13184e04273041ed1ae5dc1bd4262251ed1ae5dc1bd4264194194199819564194174003de6a04ef4164104033e469f6164154133ff3e483a6784134134023e483b67541340f3ff3e383a66541340f3ff3e283966541340e2d63de83841441240d3d83e469e61741140d3d83ce69d6174114113da3e369e6154114104033e469f6144104104033e369f61441040d3d73e169e61340d40d3d73e069e55940d4104033e269f55740b40a40a3de9086a640a3fe3fa3e56975554094083fd3de69840c4083fc3fa3e46965554073fc3fa3e26964d54073f92d51ad3e62c43f93f33f33df6895993f23f13eb3df5c23f43f13ef3ef3e79066a23ef4d11ac1125d13ea3ea3dd3d93cd69e60d3dd3dc3d63cc69e60c3dc3dc3d63cb69e54d3dc3d23d23d082a5aa3d44831ac1125d13ea3d336b36b3c69739203c73c43c43c294b74e3c43c33c33c196f74e3c33b83b83b489364f3b83af3af3a93aa5853b233a33a3358295533a633a33a3358295533a433a33a3358064cc3a439d39b3993b357b39e39139138a46d57339c38c39a36e9065a739a3973953933a15763983a539638074a4ec39638838838138157138937337337037159737f37337337037059637f37337337037058137e38d2af29c5c93cf37d37c2aa29c5c836c37c37c2aa29b5c736c37637c2aa29b5bf36c3762a12a12a04e262d37537237236e56662c37411111010f8df91c36a10d1041025fd7a33650dc0dc0d34455f836028328227c4455f435f35a2851ad1ad28535a2ea2ea2e72e97c53591211211141207c43583032202191542893573522581ad3df2343520cc0cc0cb0686eb35116b16b15415444b3513563333274865273502ea2ea2e72e97a534e27527523415427d34d0c60c40c377a55834b11f11f11411e70134833d32331643549d33d16b16b15415444a33433032e23731751f33024c24723731751e33024c24723731751d33014814800904b58432c1211211141207a432b1211211141206df32b32932932651845132932932915451435432932931a2fd51733b32925423222f3824ed32422b22a21b31751d3220080080087dd32111f11f11411e6de32031f31b08723508731f1da1da1ce4231b331e31921c1ad42b37b3193251761125d13ea3143142343df23431400d00d00d79a31100800800872630f13713712438e30e14414413a04b56e30c1371311243b730b1e01e01cf1e72ec30b1351351241e72ec30b1341341241e71ca30b1371311243a230a1301301241e71c930a0060064e63090060064e530813413412446e3071f71f71b17611be30606c06a0680682883032ff21c1af5153372ff2ff21c1af5133372ff2ff21c1af5de2ff2ff2f82f82f44242eb2fc1dd1dd1d04231c22fb1e21d31b12f04df2fa2251ed1ad5dc1bc2f900200200262b2f70020026252f70020024b92f60020024b82f662b2f511211211245f3c02f11b51b51b14a44bd2e82e12df6ec5ce2e32e029a2993645cf2e42dd2db2da54c4202dc2db2d92d85405482cc2d929229252935c28f2c62bf2bf2be92e6812bf2bd2bd29b7775a12bd2bc2ba2a676459f2bc2bb2b929e68759e2bb2bb2b929e6865932bb2b825729c5d34f32b82b62b62b53aa5852b72b225729c5d24f22b22b12ab29b5062b12b12ae2a429c75f4c82ae2ad2ad2ac8924ce2ad2a92a229b50b4a82a21061060f98b575929829529529555686c2960e109f04b7762d12930e10b704b7762ce29329228435335c28e29229128f35b35c28d2910e80e404b93d2cf28728126b43827428c28127926332727426028019119019219f2cb27b27a27725a32752b27a28126c3272ca28f27835633318248652727627327327289364f2732712710b768b5412710b10ae0b70f228b26607807604b0680c326524e24804b21b0b726426226232751629026205205205204b54a26032d32d25943d52526032d32d25943753225f32d32d25943752325f25d23c04b42418625d0a90a904b04b0c325d25d25d04b2f30b725d25024a04b8bb26725225024a04b7800b325224f24904b7800b325122d22c06815432d24d24624623725a26224b24616617725a26224b24616617723725f24b16616604b15406824b2422422363173a824524616615425a26124420320313a13a53e24320320313a13a4852432602461395181882430060062a824024023c06806823424024023f08731508724023c1591391e821a23c23c15904b2f206823c23c21f13a23730023b23a15704b04b04b23a21f21d1242ef21a23923423411208723423423408723423415336b04b23400600631222900600616e22912d12d1251d049522104b04b04b04b2c322012c1281231e725e22012c1281231e72412202201ed1142fe2262201591591231e725b21f21f21f1242fe21d21f21c1ea1af51023021c21c1e61af5b021c21c21c21c1af51021c21c21c1e61af51021c21c06804b5473792191531531125132192191cb1cb1cb97a6342141c81c81b193b4c22131c61c61c62347652121c61c61c62347542121c61c61c62347292111c61c61c61ad71d21113113112438b20f13113112438a20f13113112338a20f1ba1ba1b996a88e20e1fa1fa1e896075020d1f81f81f397d87f20c1f71f71e88315b720b00a00638520a00400447220914413111423638f2071fb1fb1e89498102061fa1fa1e89347412051f71f71e892973e2041f71f71e892a73d2041311311131144b62021311311141243902020020022a520012c1271141243b61ff14013c1142363b51ff1f91f91e88e76611f91f81f81e88e86641f81f71f71e88e665c1f71f61f61e880a4ca1f61f51f51e780a4c91f51f51f51e78074c71f51f51f51b068549f1f51d51d51b01b04941f512c1271141243a31f414013c1142363941f40040041d91f21d01f11b61b21e696b6841ed1b11b11b145f4ba1e81e51e51e59285d71e51391391121ad3ac1e52191393df2a21e513903321b1cd1e504b0331ad1cd1e51e31dc1d15cc49e1e416013b11242311c1e114613b11242211b1e11321261124231181e11321261124231181df1321151124221161df1d61d61d11d156d1de1301302fe15f1d80390391e715f1d71290352fe15d1d40330335473791cd1221222fe0331cd0330331e70331cd1220331ad0331cd1c81c81b193b4c21c81c81c81b193a4c21c81b91b91b11b15601c11b51b51b14a44bd1c11b51b51b14604bc1c11b41b41b01b04921c048a1c00060061301bf1bb1bb1b18915691bb1241b800400212b1b74b91b54b81b51b31b31af8134931b34b91b11b048c1b01ad1ad1ad8e55681ad1ad1ad1ad1b15601ad1a91963de69e40e1a91a51953ca69e3db1a81a61a61128ff50a1a61a61a61128ff5091a60d90d70d34455f81a319d19d19c94e66d19d19819819796e74d19819819819794d6671981a71943de69f4061940d90d70d34455fb1930d90d70d34455f619318a18a1126882c718a0b80950685b934918718517d1125b818a1851801801128f141f18017e17e1128204d617e17e17e1127874d617e17317e11284141b17e06006004b6ea17c06006004b2e217c05305304b03344917b05305304b03344917a1841791545c225317908906904b5012531791591591231d025c17815915903312204b17815715703303304b17817615304b1761741741128343f71741741741127673f61741741741126923f617417117116d38156f17216d16d1128353f516d03f03f03303344816c03f03f03303327f16c03c03c03303344716a03c03c03303327f16a03c03c03303323d16a05305304b03334316905305304b03333c16903303303b03334116600800800879916500800800879816500800800863116503a03a03303334016405104e04b0330d316314214213a13a2b316205105104b04b0d316103a0360330330d316105104e04b04b08716104b04b04b04b0b715b0350350331e715815904c04b0331cf1531591561561145af2691561561561145ae26915615615611451026915604c04b0331e61581531531532e50331531531531ad03315315315303315314f14f14e2a54e815000800800858314c1311311243b314b1311311243a114a03a03a0331e71681490510510331e716714903a03a0331e71671490390390331e716714713e13e1391e747314612c1271241244c314012c12712412447d1401d013e04d04d5d03d513d1391391128ff5091391391391128f141e13913913911284140113913913911281e3ef13904b0331ad1cd1391531391123e713913913903329b12213906804b3df04b13900600656c13803a03a0331e71671360390390331e71671330020022a71310060061e714512f15c0355c52d712e12e0355c523312e12e0355c423112e1290355c323112e12903550c23112e1290355c317012e12903550c17012e1d012a12412a12a0350350343871291291261121243861291151151121133831290360351e718312903603512415d1290360022fe1411290350351e715812600200212415712612203329b1221220330331ad03312237111e37011e0020022a511d37011a1241190040020371191141141141144ab1171121121121144ab11448a1141121121121144671143711143701141121121124de3bf1121121125613be11211211211245f3bd1121121121121ad3ac11211211211245f39f11211229b1121120331e703311210e10b10a8de2d310e10810810897886e1091071071056e986a1070ff0fc0fa87a2970fe07d07c0689412d40f70f60f40ef8d70fd0f60d20d10cb7e60f10f40d00d00878780da0f00cf0cd0877db0d80ee0ed0ed0ec9006530ed0ed0ed0ec9016520ed0fb0e00e971b0f80ea0e70e304b9042b40e70e70e304b83d0bb0e70e60e204b83d0ba0e60e10e13e629b0e10e10e11120e10d40d40d355c0df0de0d50d50d34455fa0d60d50d50d34455f90d60b40af08771a0b20ce0cd0ad0876470b00cd0ca0ca0c99025c10ca0ca0ca0c98b45c10ca0ca0ca0c99025c00ca0ca0ca0c98365c00ca0c80c80c79035a30c80c60c60c577a5a20c60c60c60c577a5a00c60c50c57752c90c50c20c20bc33e54f0c20bc0bc0bf33e5500c10be0be0bc33e54e0c000a00a0bc3aa5850bf0bd0bd0bc33e54b0bf0b90b90b73365460b90b90b90b73365420b90b70a83e629b0b70b70a81120b707b07b0688ea1000b604404303387c0db0b50aa0aa08721b0a80aa0aa0aa0870680a80aa0a90a904b1e80a80a90680680680a808704b1120330a806804b0330a80a70a70a68f24db0a70a00a009f8364d70a00980980978364a20980980980978224a10980980980978214a109809709781f2c50970970977862c509709407f50009409409109108723744e09208d08d08723744c09007507506855b0ac09007507506855a07709008d08d08723744c08f08c08c06823724408e08b08b04b23724408d08b08a08721a06808b08b08a08721a04b08b08b08b04b04b04b08b08906904b1e604b08906906903303304b08808704b3e62a20870870683df1e508708706850009408708706811204b08708704b11204b08708704b04b0870870871120330870870870330870330330330870870872e60870870871af0870870681ad08708708711208708704b11208708708708708706808706804b0870870840840838363f80840840840837683f80840840840836953f80840830838332c208308308376618d08308308368f18d08308208207f7793bc08208208207f76a3bc08208208107f7633bc08208008007f7693bb08007f07f5b93ba07f07f0685b93ba07f07f07f5b93b907f07f07f8332c107f07f07f5b818b07f03203194c1aa07e0460460338ec0eb07a04404403387d0db07906f06f06815434707406d06d0683aa3b107206d06d0683aa3b007206d06d06833e34607206d06d06815434507206c06d06815434507206c06c06815424407106c06c0683aa3b107006c06c06815434406f06c06c04b15424406f05105104b15422506f00d00d06f06b06b0683813ae06e0390390333ad06d0060060333ad06d03903903334106d05405404b5180ab06d0510510331e707306d03a03a0331e707306d0390393ad06c05405404b5180ab06c06b06b06867734a06b06b06a0685ad33906b04e04e04b04b04b06a0680684f53a006806804b3e82190680680685b818a0680680684f418506806806851015306806804b51015306806804b3df06806804b04b11203306811203306804b04b03306803303303306803306804b04b0680680660660647854c106606606606478449b0660650650647833f00650650650647833ee0650650650646a13ed06502f0149052c006302f0148b802f06302b02b02b98277f06202802802898093206105f05706807f05f05f05706806805f01701701796662805e02102102197927005e01f01f96981105c05d05621b06805b05b05621b06805b05a05a04b04b05a00d00d44605900d00d27e05905905504b04b05900d00d34005800d00d33805800d00d26f05800d00d26a05805405415403305800a00a00a54905400a00a44605400a00a27e05400800823d05300800820105305305304b04b05303903903322205205205203303304b05203b03b03303305200600605203903922205100400405100200200261b05000200200261a05000200200255d05000200248b0500020020024650500040043840500020020021ad05000200205004e04e04b78149704e04e04e04b6a749604e04e04c04b04e04c04c04b6953e904c04b04b81f2c504b04b04b7862c504b04b04b8332c204b04b04b8332c104b3e629b04b26804b04b04b69325604b04b04b69325504b04b04b66f25504b04b04b66c25504b04b04b5b923004b04b04b4f522e04b04b04b69321804b04b04b69321704b04b04b66f21704b04b04b66c21704b04b04b68f18d04b04b04b81d18004b04b04b69117f04b04b04b69117e04b04b04b66e17e04b04b04b66b17e04b04b04b5b816d04b04b04b4f415304b04b04b5db15204b04b04b5db15104b04b04b5d515104b04b04b5cd15104b04b04b5db14d04b04b04b5d614d04b04b04b5d513904b04b04b5cd13904b11204b0b704b06804b3df04b04b04b03329f04b04b04b03329b04b04b04c04b03303304b04b04c03303303304b04b04b04b1ad03304b04b04b03304b04b04b2e604b04b04b1af04b04b0331ad04b04b04b11204b11204b04b04b04b04b03304b04b03003097618e04a02e02e8fd19b04902d02d97718f04802c02c97e18c04702b98341804502a02a8eb0e504202902987e09604102702796819a04000d00d23803e00a33f03d00800833e03c00800826e03c00800823803c03a03a03315416103c00800815e03c00800815a03c00800815803c00800814303c00800813f03c0060063ab03b00600638203b00600638103b00600633f03b00600621e03b0080081ec03b00600615a03b00800813c03b0040043ab03a00400421e03a0360360331e716f03a00400415a03a00400413f03a00400415a03903903603503350115b0360b70360350350336951750350350350336941750351ad0330330336931740330330336921740330330336911740330330336901740330330335b41740330330335011740330330335b416d03304b0331550330330333e81530330330336931520330330336921520330330335db1520330330335da1520330330335011520330330335db14d0330330335da14d0330b703303303368f0830330330335b10830330330335000830330330335b107f03307f0330330333df0680330680330330335d40670330330335000670330330335d406403303303350004b0330330331ad0330330330331120330330330330330330330330330331ad03303303311203303311203311203303303303303303303302a02a8fd0a502a02a02a82f0a502a02602697274f0260260269755a802602602696340402601b0269361990260250258f00a402502402492d09e0240230238fd0a30230220228fd08602202002095173c0200200209515980200200209503c502002002092b18102001e01e82f0a201e01e01e81809301e01e01e75e09301e01d01d01d9791cb01d01c01c94874201c01c01c94773b01c01a01a92c09d01a01a01a89a09c01a01901982f0850190180188950a101801801888309b01801801888209a01801701701796662801701601004b04b01601500f04b04b01501301394567201301201288109901201101194465e01100e00e8e965d00e00800815400d00d00d04b03300d00d00d00d00c00c81c64b00c00c00c81b4cb00c00c00c81a4b500c00b0075cb3a700b00b00750d3a700b00600615400a00800813a00a03b03b03300a00a00a03300a00600600a00400447000800400415400800400413a0080040040360080040040330080040040080020024a60060020024a50060020023810060020022a50060020021b10060020021540060020020060050025c43d100500500589022300500500588f2230050040044a656a0040040044a556a0040040041b15600040020024a44b40040020024a44af0040020024604ae0040020024a60040020024a50044a40040020021b04900044600040040025c33130040040025be3130040020021eb0041e70041d10040020021b10041b000412400411400400200203500403400403300400461b00261a00256600255d0024e20024a60024a500248b00246500245f00236f00236d0020020028121db0021b10021ad0021240021140021130021120020340020024a656a5675654e24a64ad4a54ad1144ab4a74a64a54a44a311446746546045e3c93c81b137836f36d6a536b36b2ed1b02a329d26d8e42238171fe8161fe67a1fe5b31ef0011ef0011ee5b31d21d11b11b05d91ad5041ad41d1ad1ad1ad1891891531241221141133de11211206881504f04b67903850103350003329f03329b0330331ad0330331120335b20035b20020016a45d850341d41c29b1ab112033)
def ax2 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(FV >>> (72*i))%4722366482869645213696
    let c:=ax1 l
    let t:=if l<8 then 5 else 35
    (c ((u >>> 0)%4096) <<< (0*t)) |||
    (c ((u >>> 12)%4096) <<< (1*t)) |||
    (c ((u >>> 24)%4096) <<< (2*t)) |||
    (c ((u >>> 36)%4096) <<< (3*t)) |||
    (c ((u >>> 48)%4096) <<< (4*t)) |||
    (c ((u >>> 60)%4096) <<< (5*t))
def FW:=inflate 11 2758 12 (nat_lit 0x33e3efffff7efffff7efdfbf7f7ffbf7efffbf7efffbf7efdfff7ffffffffffffffffffff7effffffefdffffffffbf7cf8fdfffffffe3ffffff7ffff7f7efdfbe3ffdffffffd7be3fffffffffffffffffffffffffff7cbdfbf7efdfbf7fffffe3efdf1f7c7ffbffffffbe3ef8ffffffdf7ffeffffffffffffffffffffffffffffe5fbf7c78fbf7fffffffffcf1e3c7fffffffdfbf7efdfbf7efdfbf7efdfff7efdfbffefdfbffefffff7efdfbf7efdfbf7efdffffffffbffffffffffffffe3c78f1e3c78f9ffc78fffffffffffe64f1ffef9f1e3c78ffffefffbe7ff8f1e3c7ffffffffffffefffaffef8fff7c7fffffffeffffefffbe3c7ffff71e3c38f1e3c7f7efdfbf71c3870e1c3870e0c3830e0c3830e0c183061c1830e1c3870e0c38706143870e1c1830e1c3870e0c1870e1c38204183060c081020c083020408306041830604183060418306041830604183020c083020c0830604) (nat_lit 0x11f233c418f51ee3c4778fd1e63947156257239c738b316216c808591c237c4e88f0ae3fc238dd1b63245b55455e31c628c1171e74658bd17e26c468551f628c4b89513222c298d11422444987b0f15795d7070fe1d4395602ca1dc3a86f0d1548a281f0e20740d54e2a9b143686b0cd540a16c70d62ec5a88119a144278490760e4818650961342283efde27c2084303202aa112af1605c0a808a7c4a307812ff9febdb7ff00e00bfe7cef994a8b16c8fa9f43e554025e043e97c4f85498a94d0f8de43c7704dc630c3e79af25dcb1c885019e5b6a6cacae013e4794f09dfa9d11ebb9e23c1780a7848361786ef9debb775cf76003be778eed4e08e5faee9ae3596aed99ee35b764eadc33156a6fd9dabac754ea53f278602d3dd53a874e9bd3836069cea1c2b84628d49cab8b712a3546a8c6a2e3dc538851aa354635071ce29c3b7b6f4e05b9457862e01bcb696f0dc229c306fedd9b43776e111217b7e6ead9dba36f8870b9bea6e4da999ef41e6f89b135a251fc7c1b9b49692d25a4c6c7f8db931a634c698cf8c106da98530a614c27b9f5b6c4c0981120b04d2dad2ea5d4462a133b5a6aad514428e760ee1ab348682ca63b392690d21a3b3748b1d5c634768ed1d9ba448e8e31a3b4768ecd921b3068ed1c8390720f155fcb4567ccbd9433e67cce998b3b672af15e2843e6cf5962cc598b316645474cca9662cc598b2e2b3a5654b31662cc599149d232a64ac8556b5f71ac7593b22640c9191a3746e8dd1cbd066ac691ba3746e8e1e7b35632af95f2bd57eb01c8b18516a2944b1765ac5988b10278ae5933126229f53e27b4e693d4a30d030060ea1ed5f6c1982303536ecddb3053766ecd61e6798bfd8130044ced1ac2fe522a450f3b175ebf1702df744b8529a534a694df8b935945b8b716d5d2ccd5dab756cad55d2fa75aae11822f1dcd798fac95688c1178ee6bac7d64ab47c0f7d574075668c1178ed63cb215923045e83d592a25308350c3321a8aad14a284181e51929a54ca8d4ca0e42ee4163aa551ea3d10a1f728b3d4828550a8250b2d9586a1d05a0b4148556bac550c82d05a0a428b5962286502a0502a065ceb05418bf17e2f9032e6584a085f8bf17c81972ac25049d93b1ff426b514ba790c819030a13548a593b8640c8185092a452c9dd3aa740aea010e8514ea9d53a0574fe87428a754ea9d02ba1d0a29d53aa7443a9c8de9bd2662bcf3a5f3786f0990fb3d0978cc999262400eda52332664989023b2948cc198330634ed25132e65c919013b0940c798f2603fceba4e4668cd19a337a6cd11aa334668cd19bd26688d519a334668cde8b344688b115a2e4584889112214e70911111222444f02584408710da2d438821042074808ed0ca104208450820340219c46aac4f48102784f09680913a003fa7ec1482a4549c4ff1f93f2098468863f87e8fc9f904c230431fc3f47e4fc82610c7f0fd1f93f27f0fd00e01c0356c2363e4790f1bf83ca784f09e13c31adfd9e23c2784f09e18d4fecf11e13c2784f0c697f4788e59cb396c31ed1cc1782f0e241968c70cd49a93526a9a6bc635c6acd59ab614e84d69a734e69cd43f568069cd11a234468a0b39f34a688d11a2345055cf9a5344688d11a2826720d21a2344688d1412390690d11a234468a089c834867ccf99f33efc9971a333e67ccf99f7e8b48d199f33e67ccfbf35a468ccf99f33e67df69b334667ccf99f33efb8d91a333e67ccf99f7d86c8d19a0340680d1418740680d01a034068a0bba0340680d01a0345050e39a033c678cf19e746b4ccf18e318754c91702e05c0f633f322638c718e394758c817a2ecb54bd1782f05e4bc16f2de5bcf5aed2e45b0b616c3ba988b89692d25a4b5b4a47e5a4b39672ce5a9a5a412ce598b3166344fc0d89662cc598b31a27de6c4b31652ca594d0b4c636594af15e2bcbd4af95a2b4bacad9562aaba8ab14c298b68a613f27c4f4acb386264fc9c9392725617413b27240c8190320d06d7c92f20640c81906834be49790320640d85af825e4849092115c70496920240480569c025847c8f91f1406fc9591e23c4784f9be2544748e91d3166589491d23a474e49952524748e91d3d46509491c238470f497525046c8d91713a5909391a2344584e16324c4648c9151364dc929182304504b13624840c8190320c7bd6311321e43c879b84ae4408590b216bc17210c20e41c83b085c44288390720ebd8e310920841082104684b44841042084117a2d0210410821045e66c08410520a41584ae320a4148290520abc51e90520a41482af72e64148210420841177ace20840c8190320c9951e1031b23646c8ab33836c650ca1942d0ce0da1b03606c0ac338368648c91923f4cd8d7190320640b3334358638c718e3f0c98d518a314629dc2e834c680d019a278b10d219e33c660a62c2344618c3182298b00d1184308600a62683385e8bd17a2f5cf25617e2f45e8bd17ae712b0bf16e2dc5b8b772cb345d8b716e2dc5bb974aa2e85b0b616cb751d0b916e2dc5b8b773a9505b8b716e2dc5bb9b4a82dc5b8b716e2ddcd1af16e2dc5b8b716ee64d78b716e2dc5b8b77306bc5b8b716e2dc822de26a2dc5a8b516a2e13523e16a2d45a8b51709906f8b5132264aa099130260a8898124248a3092122244bf891112224a2089110220a188810e21ca1087102204409401022003f87c0f05dc230800f41e89c07a0f41e83d07a0ec1d43a02c3067e03b0720e21b41597e3e81cc3806f0cc054a08360e01b8360650a44e81d06e0dc1b0328131c40c0370640c813435a1a0ca18c2f85f0be17c2f85f0be17c2f85f0be17c2f05d0b626918b0f0bc1782e85b462c3c2f05e0ba8c58785e0b21602e0590b21602d0590b21602a0590b2160298590b2160288781ce1182c8590b01443b8e708c1642c8580a239c230590b2160288151cc0d82c8590b0144730360b21402814b0ac1400d01a0140303482409c12825055094128250500941282504c0941282504a0941142203705a624fb84907c0f8198343a0c382404307a0a0138e506210c1f03e04008cc41f60841042002505c5f4238410720e01281528a0d4208390700940a8eb06a1041c83804a3ac1a8410821001282e1de06c208410800947784107e0ec120520fc0e81f83f0760903f03a07e0fc1d83a07e0fc1d8240261ec1803f07e0ec1207b0600fc1f83b0600fc10020040084e79f506405c0b81700a61c0f832040080100223a4a4810020040080518e10780801002004028c1e0200380700c86b0fa0900d01c0380643507d0480680e01c0321f41201a0340680500c0d00900d01a034028340240340700e0240340680d0240340680d00a0161880d01a0340680500b0c00680d01a0340283001a034010e712e02e010e691202e7786581700874c178170087440f0170046180e8170086140e817022044088a51bc048088110222906e81201e03c079b71c004000801002b708700100200400adb21a004013d938a009eb1a6004f60ce8027ae674013d533a009ea19d004d0cb40026785a179165004d1081aec2060092e1034b640c0124d2069308180748c370ef8c63743112d0b54b22d40124b16a9285aa4916a011240b500891c5a8044842d40497c066024778331de0cc0317b04001c7c8201d8080030200105140b80528a05c040eb02e014758171d605cdc8160046d80b0033140580118202c0087a8160046d40a1b50286d00a00330805001981028008c00140043d40a1532a4010a800429e010a700429a534a5149004520a400228e51c7d0f80083dc010f61ec00c7a0031e600c790f20063c4018f00043a8750041d2008748031d03a0010e400438c018931260104580211622c0188a114008428850042104200210600841082)
def ax3 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(FW >>> (77*i))%151115727451828646838272
    let c:=ax2 l
    let t:=if l<8 then 1715 else 245
    (c ((u >>> 0)%2048) <<< (0*t)) |||
    (c ((u >>> 11)%2048) <<< (1*t)) |||
    (c ((u >>> 22)%2048) <<< (2*t)) |||
    (c ((u >>> 33)%2048) <<< (3*t)) |||
    (c ((u >>> 44)%2048) <<< (4*t)) |||
    (c ((u >>> 55)%2048) <<< (5*t)) |||
    (c ((u >>> 66)%2048) <<< (6*t))
def FX:=nat_lit 0xc1e0af58abe61f0d67b35269b72b5da2c762b0e26e765b2562af56aa612f759a8d3e1141aed56a13d9e4ea733bb653a994b9fd4ee352a54ae552994616dd4899cca331da1ce2693097c4235429acc65b2c8b4628b36974823cd47a512811f8a44e2511bad6a2f0d8642e1f5eafc3a0d0569ba5e5078340e04d25836de104803fda0e878be202fd7e33d5ec366bf9f6fa673a9ed0a7dbb9dacc58b71def94ea75389bc45ddce783c1dd23819f399cae471bae8d0972af97aba79c6da2bc5cae0c4ad6ab2d76b75b18558635a2d52c954a266ff6a54a4d26924c5f54ca440a05007fbcd1d467e3f1f4f97852a88ec753a1c6df37509cce672385c22a9041a0d049ac05a50e8542a112f7e45a18dc6e369c2da8937978ba58573d5d8602e16cacab6eaccbe532994950f765168984c25a9dbcb22c954aa545548dac5721108848eb01e4a22e170b53cc6281384e271327e446a268844221463109e4a160b0549e909a4922b158a5412536120562b14282486b24080401f00498d04722914888fbb2288c40201051d5c3d90c7a3d1da36e8881f8f0783b46d6cf43e0f0783a8c638e44a1d0e87518c81d0903a1d0ea318a3a120743a1d4619474240b0582a8c608d446150a85518c01a0882a150aa317e34110542a154619066220d068328c648e0381a0d06518e21c06c1c0e06801c2380d848241146308641809048228c6d0c82e090482000d91885c180c050024e660a02c160a00470ce130381c0c00700dc20050281000d81803c040200801be360180804010035c5e03
def ax4 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(FX >>> (63*i))%9223372036854775808
    let c:=ax3 l
    let t:=if l<8 then 245 else 1715
    (c ((u >>> 0)%512) <<< (0*t)) |||
    (c ((u >>> 9)%512) <<< (1*t)) |||
    (c ((u >>> 18)%512) <<< (2*t)) |||
    (c ((u >>> 27)%512) <<< (3*t)) |||
    (c ((u >>> 36)%512) <<< (4*t)) |||
    (c ((u >>> 45)%512) <<< (5*t)) |||
    (c ((u >>> 54)%512) <<< (6*t))
def FY:=nat_lit 0x2d5d062c88d11d3956b1e438f09eb86e9d434000003b6cd532954fa03f62c179630cc00000c92a42a5d00000010a34414319386cd1e3e74104142c6142648881061c409203c70d
def ax5 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(FY >>> (63*i))%9223372036854775808
    let c:=ax4 l
    (c ((u >>> 0)%128) <<< (if l<8 then 96040 else 0)) |||
    (c ((u >>> 7)%128) <<< (if l<8 then 84035 else 12005)) |||
    (c ((u >>> 14)%128) <<< (if l<8 then 72030 else 24010)) |||
    (c ((u >>> 21)%128) <<< (if l<8 then 60025 else 36015)) |||
    (c ((u >>> 28)%128) <<< (if l<8 then 48020 else 48020)) |||
    (c ((u >>> 35)%128) <<< (if l<8 then 36015 else 60025)) |||
    (c ((u >>> 42)%128) <<< (if l<8 then 24010 else 72030)) |||
    (c ((u >>> 49)%128) <<< (if l<8 then 12005 else 84035)) |||
    (c ((u >>> 56)%128) <<< (if l<8 then 0 else 96040))
def FZ:=nat_lit 0x123457986
def ax6 (l:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(FZ >>> (36*i))%68719476736
    let c:=ax5 l
    (c ((u >>> 0)%16) <<< 0) |||
    (c ((u >>> 4)%16) <<< 108045) |||
    (c ((u >>> 8)%16) <<< 216090) |||
    (c ((u >>> 12)%16) <<< 324135) |||
    (c ((u >>> 16)%16) <<< 432180) |||
    (c ((u >>> 20)%16) <<< 540225) |||
    (c ((u >>> 24)%16) <<< 648270) |||
    (c ((u >>> 28)%16) <<< 756315) |||
    (c ((u >>> 32)%16) <<< 864360)
def Qw (l:ℕ):=[4,3,2,1,0].map (fun k=>plane 5 k (ax6 l 1))
def Ga:ℕ→List ℕ
  | 0=>Qw 0
  | 1=>Qw 1
  | 2=>Qw 2
  | 3=>Qw 3
  | 4=>Qw 4
  | 5=>Qw 5
  | 6=>Qw 6
  | 7=>Qw 7
  | 8=>Qw 8
  | 9=>Qw 9
  | 10=>Qw 10
  | 11=>Qw 11
  | 12=>Qw 12
  | 13=>Qw 13
  | 14=>Qw 14
  | 15=>Qw 15
  | 16=>Qw 16
  | _=>[]
def Zt (l:ℤ):=Ga (l+8).toNat
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take0:((levels 10 20).take 11).all (Zs Zt (-8))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop0:((levels 10 20).drop 11).all (Zs Zt (-8))=true:=
  by decide +kernel
lemma layer0:(levels 10 20).all (Zs Zt (-8))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take0,drop0]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take1:((levels 10 20).take 11).all (Zs Zt (-7))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop1:((levels 10 20).drop 11).all (Zs Zt (-7))=true:=
  by decide +kernel
lemma layer1:(levels 10 20).all (Zs Zt (-7))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take1,drop1]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take2:((levels 10 20).take 11).all (Zs Zt (-6))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop2:((levels 10 20).drop 11).all (Zs Zt (-6))=true:=
  by decide +kernel
lemma layer2:(levels 10 20).all (Zs Zt (-6))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take2,drop2]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take3:((levels 10 20).take 11).all (Zs Zt (-5))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop3:((levels 10 20).drop 11).all (Zs Zt (-5))=true:=
  by decide +kernel
lemma layer3:(levels 10 20).all (Zs Zt (-5))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take3,drop3]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take4:((levels 10 20).take 11).all (Zs Zt (-4))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop4:((levels 10 20).drop 11).all (Zs Zt (-4))=true:=
  by decide +kernel
lemma layer4:(levels 10 20).all (Zs Zt (-4))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take4,drop4]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take5:((levels 10 20).take 11).all (Zs Zt (-3))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop5:((levels 10 20).drop 11).all (Zs Zt (-3))=true:=
  by decide +kernel
lemma layer5:(levels 10 20).all (Zs Zt (-3))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take5,drop5]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take6:((levels 10 20).take 11).all (Zs Zt (-2))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop6:((levels 10 20).drop 11).all (Zs Zt (-2))=true:=
  by decide +kernel
lemma layer6:(levels 10 20).all (Zs Zt (-2))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take6,drop6]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take7:((levels 10 20).take 11).all (Zs Zt (-1))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop7:((levels 10 20).drop 11).all (Zs Zt (-1))=true:=
  by decide +kernel
lemma layer7:(levels 10 20).all (Zs Zt (-1))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take7,drop7]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take8:((levels 10 20).take 11).all (Zs Zt (0))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8:((levels 10 20).drop 11).all (Zs Zt (0))=true:=
  by decide +kernel
lemma layer8:(levels 10 20).all (Zs Zt (0))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take8,drop8]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take9:((levels 10 20).take 11).all (Zs Zt (1))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop9:((levels 10 20).drop 11).all (Zs Zt (1))=true:=
  by decide +kernel
lemma layer9:(levels 10 20).all (Zs Zt (1))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take9,drop9]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take10:((levels 10 20).take 11).all (Zs Zt (2))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop10:((levels 10 20).drop 11).all (Zs Zt (2))=true:=
  by decide +kernel
lemma layer10:(levels 10 20).all (Zs Zt (2))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take10,drop10]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take11:((levels 10 20).take 11).all (Zs Zt (3))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop11:((levels 10 20).drop 11).all (Zs Zt (3))=true:=
  by decide +kernel
lemma layer11:(levels 10 20).all (Zs Zt (3))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take11,drop11]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take12:((levels 10 20).take 11).all (Zs Zt (4))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop12:((levels 10 20).drop 11).all (Zs Zt (4))=true:=
  by decide +kernel
lemma layer12:(levels 10 20).all (Zs Zt (4))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take12,drop12]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take13:((levels 10 20).take 11).all (Zs Zt (5))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop13:((levels 10 20).drop 11).all (Zs Zt (5))=true:=
  by decide +kernel
lemma layer13:(levels 10 20).all (Zs Zt (5))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take13,drop13]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take14:((levels 10 20).take 11).all (Zs Zt (6))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop14:((levels 10 20).drop 11).all (Zs Zt (6))=true:=
  by decide +kernel
lemma layer14:(levels 10 20).all (Zs Zt (6))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take14,drop14]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take15:((levels 10 20).take 11).all (Zs Zt (7))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop15:((levels 10 20).drop 11).all (Zs Zt (7))=true:=
  by decide +kernel
lemma layer15:(levels 10 20).all (Zs Zt (7))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take15,drop15]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma take16:((levels 10 20).take 11).all (Zs Zt (8))=true:=
  by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop16:((levels 10 20).drop 11).all (Zs Zt (8))=true:=
  by decide +kernel
lemma layer16:(levels 10 20).all (Zs Zt (8))=true:=by
  rw [← List.take_append_drop 11 (levels 10 20),List.all_append,take16,drop16]
  rfl
lemma Gb:QP 8 200 (fun l=>Ue 10 20 (Zt l))=true:=by
  apply LP
  rw [show Zw (-8) 8 1=[-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8] by decide]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨layer0,layer1,layer2,layer3,layer4,layer5,layer6,layer7,layer8,layer9,layer10,layer11,layer12,layer13,layer14,layer15,layer16,True.intro⟩
def Gc:=inflate 7 14676 14 (nat_lit 0xfffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffcf3cfffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffcf3cf3cffffffffcffffffffcffffffffffffffdf3fffffffffffffffcffffffffffffefffffffffffffffffffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf3cf3cfffffaf3cf3cf3cffffffffffffffcfffffffffcb2f3cfffffffffffffffffff3fffffffffffffffffffffcffcfffffffffffffffffffffffffffffffffffffffffdf7ff3cf3cf3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3cffffffffffffffffffffcf3fffcf3cf3cf3cf3cf3cf3fff2f3cf3cf3fffffffffff3cf3cffcf3cf3cfffffff3ffffffcf3fffffffffffffffffffffffffffacbcfffffcf3cf3fffffffffffffffffffffff3cfffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffcf3cf3fffffffffffffffffffffffffffffffffffffffffffffff7df7dfffffef3cffffffffffffffffffffffffffdfffffcf3cffffffffffffffffffffffffffffffffffffffffffffff7df3cf3cf3cf3cfffffffffffffffffffffffffffffffffffffffffcf3cffdf7df7cf3cf3cf3cf3fffffffffff38fffffff3ffffffffffffffffffffffffffffffffffffffffff1fbefbecb2fb2fb2f3cf3cf3cf3ce3c71fbefbefbefbebbefbebbefbefaacb2cbecbebbefb2fbefbefbefbedbefaaaaaab2fbefbefbefbefbefbefbefbefbefbefbefaacb2cb2cbefbafaafbefbefb2fbefbefbefbefbefbefbefbefbefbefbefb2cb2fbefbefbecb2cb2cbefb2fbefbefb2cb2cbefbacb2fb6db6eaaab2cb2cb2fbedbefbefbefbefbefb6db6db6fbefbefbaeb2cb2cb2cb2cb2cb2fbefb6fbeaaaeaaaaacb2cb2cb2cb2cb2cb2fbefbefbefbecb2cbefb2fbefb2fb2cb2cb2cb2cb2cb2cb2cbe2b2cb2f8a2b2cbefbeeb2fbefbefbefbaeaaebaeb2fbefbefbefbefbefbefbefbe7befbeebaebacb2cb2c920befaefbefbefbefbefbeebaebac92cb2cb2cb24b2fbeeb2cbefbefbefb24befbeabefb2cbeeb2cb2c92cb2fbefaaaaaeaaeaae8a2bacb2cb24b2cb2cb2882d34d3cd3cf3cf3cf3cf3cd34f34f3cf0c73cf3cb3cf3cf0cf3cf3cf3cf3cf34f3cf3cf3cf3cf3cd3cf3cf3cf3cf3cf3cf3cb0cf0c304618638618618638638618618618618618618a28218e18618a08e38e18628218238618e18618218618618618638638618618a28a28238e18638e18a28e18e38a38638e18608608e18a08638e18618628a28a38e38e38638e38e18e38618618618608e38e38638618618628a28a08e38e38e38618618618638618a08e38e18e38618638618638a08638618618618e18608e38618e18618608e38618618a38618218638238e38e38e38e38618618e18a08e18e38e18e38e18e18e38e38618e18618618618a28a28a28a28238638638e38e18e38e18e18638618a28238e18e38e38e18e18618e18e28238638e38e38638e18618628218618618218618238638e38638618638628a28218638618618e18618608e18e18618618638618238e38638e38638618e18618238e38618638e18618628a08e38e38e38e38638638e18e18e18638638638e28a28238e38e38e38e18618e18618238e38e38e18618618618238e38e38e18e38618618618618618a28238638e18e38e38e18e38618618638628238e38638608e08618618218218618618e18e18608638e38638618e38608638e38638618618618218e18e18e18618238618638618618618608e38e38618618618618608618618618618238e38618618618218618618218218608618618618608618618608e38638618618618618618618618218608618618218618218638608e38618608e38e38e38e18238e38608e38638e38e18618238238218218218230c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c30c30c30c30c10c30c30c30c30430c30c30c30c30c30c30c10c30430c30c30c30c30c30c30c10c30c30c30c30c30c10c30c30c30c30430c30c30c30c30c30c30c30430c30c30c30c30c10c30c30c30c30c30c30c30430c30c30c30430c30c30430c30c30c30c30430c30c30c30430c30c30c30c30c10c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c10c30c30c30c30c30c30c10c30c30430430c30c30c30c30c10c30c30430c30c30c30c30c30430c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c30430c30c30c30c30c10c30c30c30c30c10c30410c10c30c10c30430c30430c30c30430c30c30430c30c30c10c30c30c30c30c30c30430c30c10c30c10c10410c10c30420820820820820820820820820820820820820820820820820820820820820) (nat_lit 0x4993264c9931e3cf8f1e3c1831e14183064d783060c1875e0c183060c783060c0935204081020548102040934604081020518102040813e04081020c9810204081220408102041810203f7f1dfbf7ef9f4f7cf9f3e7d1df3e7d264bc78f1e3a7505d3a74e60d572e5cb98345cb972e5cc072e5cb992e5cb9730dcb972e1c3e72e1c388145c3870e1cd170e1c388125c3870e1cc970e1c38731dc3870e1c4070e1c3870f97b870dde516eddbb77f1dbb76eddbc76eddbb76f05bb76eddbc06eddbb76ef9bb76ed9b476cd9b366cf9b366cc993f64c993179458b162c58af62a54a962a142562c58b944898b0774583060be0d15ebd7af5ef97af5eba0d55cb972e834572e5cb9cd15cb972e732972e5cb97ca5cb972e5ce572e5cb97385cb972e72b972e5ab6bad5ab56c0a8b56ad5ab6a2d5ab56c0a2b56ad5b0282d5ab56ada0b56ad5b027ad5ab56ad90b56ad5ae23ad5ab56ad7cb56ad5ab5d2d5ab56ad70b56ad5ab5bad5ab56b85ab56ad5ab56ad5ab5638a2b162c58e23ac58b163780b162c58ddfac58b16367eb162c58d5f2c58b162c6cb162c56d5f2b56ad5b656ad5ab54da7aa54a953680a952a54d9f2a54a972e64652aa52d5f2952a542836a142832a14282ea142820a13a74e9d631a2993264c99aa64c9932662993264c9989a4c993265044d264e9c8a64a957a54a952309c9122448b5e24489122b6c912244891724489122444911ab6eb11a346ba8a3468d1b09c8d1a346e6523468d1ad768d1a346b5aa3468d1ac6a8d1a3468daa3468d1ae468d1a346e51a3468d1a146896af5a891225b3d12244897c7448912244e51224489634448912244bd12244895ab44891225a9912244897a244891225a89122448911144857c942850a15f1d0a142857c642850a15f150a142856c542850a15b090a142857c142850a15f010a1428202142850af7e850a142bdf2142850af74850a14289d2142850af72850a142b5ca142850ac72850a142a5ca142850a272850a142b5c2142850ac70850a14285c214284bb842850a158dd0a142856b6428509668850a142b592142850a260850a142b57a142850a25a850a142e10a142850b642850a142b50a142850ad5e810a142b1b1f4285036808102040b1d204081022748102040b1c20408102b708102040a9ba0408102b568102040ad02040810225e790203ea9f1f3e7cfaa787cf9f3ea9d1f3e7cfa9747cf9f3e81b9f3e7cfac6c7cf9f3eadb1f3e7cfa96c7cf9f3eb0f9f3e7cfaa3e7cf9f3cda79e3c78f2c8a78f1e3c8629e3c78f357c78f1e3cb1c9e3c78f2c7078f1e3cb1b9e3c78f2c6c78f1e3c85b1e3c78f2c5c78f1e3cb169e3c78f1f3e78f1e3aadb1d3a74eab3a74e9d3870e1c3870c1c3a7481c3a7471c2c5871c346979a3468d1a5068d1a349911a34684273468d1a3268d1a2e68d1a2068d1a1e68d1a1c68d1a1468c994c90c9932960993264ca57464c99328d8193264c995e64c9932653993264c994c64c9932653983264c994c60c993264c9930ba7183060c2e9460c1830918183060c184e60c1830bcc183060c215a54c184e60c263060c253060c243060c22705cb9830858172e60c215c5cb9830816972e60c21585cb98307d6172e60c181c38b9830816942c60c216054a98307d6932860c181c28a183061d882860c181a60ba3825cb972e8de172e5cba1645cb972e5d8172e5cba45e5cb972e857972e5cba15c5cb972e916972e5cb9f585cb972eb4b972e5cba32e5cb972e849122e5cba11c38b972e5c70e2e5cb97285cb971c3879720407172c7d6a02c58b2dae58b162c8ab962c58b2d9e58b162c8a7962c58b2d9058b162c8a4162c58b228258b162c89e162c58b227658b162c89d162c58b217258b162c89c162c58b236a58b162c898962c58b226058b162c818162c58b215e58b162c8d7162c58b245a58b162c8d6962c58b224458b162c88b962c58b2d2c58b162cacb162c58b222c58b162c58b162c58b2d2c58b164458b162c857152c58b2d2c58b242c58b222c58b182c58b162c58aaa8e54a952ab20152a54aa37854a952ab1d152a54aa17454a952a59d152a54aa17254a952a85c152a54a967054a952aadb952a54aa16e54a952a55b152a54a956454a952a8d8152a54aa25e54a952a857952a54a955e54a952a8d7152a54a9f5c54a952a8d6952a54aa25a54a952a816952a54a9f5a54a952a653152a54aa24854a952a84f952a54aa12c54a952adca952a54aac2a54a952aaca952a54aaa2a54a952a84a952a54a9f2a54a952a85f932a54a9f7e4ca952a7d6932a54a9f2448a952a8470e2a54a9f1c38a952a61d882854a981c20a1528824142850a367c50a14287dc942850a2b7050a142865b942850a206c50a1428799142850a196050a1428598142850a205e50a14287d7942850a1e5e50a1428597942850a1e5c50a1428896942850a205a50a14287d6942850a1f2a50a1428aca142850a222850a142880a142850a1f2850a14287d6932850a164448a141c5980e2850a165a38a1426aa393264c9aa804c9932685e13264c9aa744c99326a9b93264c99f6c4c993267d813264c9a05e4c993267d693264c99e5a4c9932679613264c9a0544c993267d413264c993504c993267ca93264c99f264c9932482392244892c8a489122482012244892a78489122481d1224489206e4891224adb12244892a6c48912247db12244891e6448912247d712244891e5a48912244d692244891f504891224a891224489212448912247c912244891e2448912244861224485922269791224489a4e448912274911224489d2244891226528e22448965234891225880d22448984a2c891225928b2244897482c891225920a22448966c1c8912258807224481722448912244816485c8102059207204081920408182040817204081620408122040811204081020408101e408101c408101a4068d1a4068d12407962c3c78f1e6470a1e3cf0f1e3c78f1e4080e1e3c78e1e3c80d1e3c78d1e38aa32e3870e329870e1c38b231c3870e2a8450e1c38a1f143870e2a8440e1c38a210e3870e2a3870e203870e1e3870e1c3870e1c4068d1c3870d1c3878c1c3870c1c3870a1c387081c346a91a3468d1a9468d1a346991a3468d1a4068d1a3468d1a30cba183060c445860c1830b16183060c2a5458b183060b183060a182cb3a162c58b30d858b162d22f162c58b30a458b162cba7162c58b329858b162cb26162c58b309458b162c5a5162c58b2e9058b162cb24162c58b166058b162d00b162c58b3e2c58b162c90b162c58b169050b163061a142c58b169c10b162d28b166858b162c58b183080d142c595602850b1651086102c58b0e2c58b0c2c58b042c50a1828523822850a148a08a1428522762850a145dd0a1428516742850a145d28a142850a4a2850a142908a142850a322850a2e8cb8a14285222c2850a145cb0a14285162c2850a148450a142851a142850a142850a142848a145d208102850a620440a1428b81102850a200440a142808a1224d0b1224496aa24489125a58912244969424489128a40912244969024489125a189122448c86244891259e0912244a27624489125dd09122449674244891229d09122449670244891259a0912244946824489125988912244966024489122d809122448a6024489125978912244945e24489125968912244955a244891259389122448a4c24489126128912244964a244891259209122448a48244891251189122449346244891229189122448946244891289109122449444244891288b8912244a22c24489125cb0912244962824489125848912244a1122448912c0089122449802244892e40089122459002244892c244892024489122448912044885b44408102d6cf10204085f144081020ac010204085ee84081020cba10204082ae44081020aaf10204082ab440810209ad10204083eb0408102042c10204082aa44081020aa710204082e984081020aa610204082e90408102042310204082a884081020aa11020408105c4081020a8e102040810284081055688102040a5a20408102108810204083e204081020b8810204082c204081020a88102040810204081021688102042210204084020408107840810204990220408105c088102041002204082a90408102840810204080e5dc870e1c39f5e1c3870e5d7870e1c3965a1c3870e556870e1c3945a1c3870e592870e1c396481c3870e552070e1c394441c3870e510870e1c3971c1c3870e684870e1c8940e1c3870e503870e1c3930e1c3870e483870e1c3930e1c38726b43070e1c9a10c1c3870e580870e1cb070e1c8070e1c3860e189a2141830646f03060c20ab60c183082abc3060c1912d0c1830626b43060c18fac0c183062ab03060c18aab0c1830626a03060c18aa40c183060e903060c189a30c1830626883060c189a10c1830612843060c189a00c18306267c3060c18b100c1830826383060c1898e0c18306241c3060c191060c183063e183060c18b060c183062a183060c18a060c1830626183060c189060c1830610183060c18b060c183130c1830640183062c183062a183062418306221830620183061c183060c183053cf82850a14f320a1428528c82850a14f2f0a1428528b82850a14f2d0a1428526b02850a149a40a1428526842850a149a00a1428524802850a1499f0a1428524742850a1429d0a142852e382850a14a0e0a1428528182850a149050a142842ab420408108a108102042480204081091d08102113e102040810f04081020426102040810904081020422102040810f040810a840810884080c496060c183360c1830658183060c983060c185060c183360c183260c183220c1831a0c183180c183100c183080c183060c18212c0102040881d04081020a70102040810f0408102042c10204081060408102240810204081020408102040c503020810a3004082040ca81020810328040820408082020420202040810608081022dd01020408a74040810225d0102040956a04081022d601020409556040810205401020408d4c04081025520102040884804081022d181020408a46040810225181020408e40040810208e01020408d32040810228c01020408a2e040810204b8102040812c040810214a0102040811e040810238481020408c12040810228481020408104040810204081125c0810220b8102043940204081200408f0204701020408c020458102040870204301020478102047010204581020440102043010204201020418102040810204081020c08102060c9a7060c1874e0c1810243e80f204a74e9cc19ae5cb97305cb971267b870e1ccf70e1c4f70e1c4996e1c38732dc3870e243870e243870e1cc270e1c3980e1c367301b3870e602d70b5fb874e9c376ec993264c5e5162c593262e1cbb58c1bc85ebd7af80bd7af5ee97af62c57ae734572e5ce672e5cb9cca5cb973992b972e731572e5ce61ae5ce1cc15cb9c3976b972e72b972e6d055ae5ce62a35c89cae4ae172170b8b385c8572e5ab6b2d5ab56d05ab56ba9eb56ad5b3d6ad5aea5ad5ab56cb5ab56ba94b56ad71256ad5ae242d5ab5bc25ab56b284b56ad6cf95ad56d9f2b5a996c048b52ad70916a45ae122d46b5c245a916b648b56ae808d6a35cdd1ad46b5ba25a896c940b562d7cad59970a5d3a52a54a964c943060a1428508969f3e9912d1c393265ef53225a387252abd2ac631522448be12448996c0489122474912255ae122462c52235d091a358b6123468d723468d1ab6e811a34704b23468c993468d18e1c8cc225e9112244b522244b67a244895b6448912d4c891225a8912244b1ba144895c9408912b6e81122568902244b4f9f446113a3089123825d1225658b22448ca95448918e1c897af44897a2448912158e10a142b50a142855b740850ab428109746b4ba12e8969642c992142b909744850a1425d0a13085596405d0ab2881122407d59f3e7cf2b3c78f1c4454a9c3888a14387110e1c71932387149c64c8d9b366ce222448d1c443871a3295e992064c8f3264c243060c185e60c185a60c185060c184ac0c0b4a6052530bd7981e64c18306079530205182eb4b972e5d1972e5cba32e5cb225e60b142cb4c162cb6b962c596cf2c58b2d9a58b164500b1628890962c596962c590222c58b164458b162cbcb162c94b162c90b162c8cb162c88b162c80a142c4cf962658b201c38b1640385962c5870b2c5933d2c5913d2c597962c98b164a58b242c591162c84b154258b1f2c58c962c5cb162c58aac2a54a954654a952a84a952a550952a550372854aa05a50a958a54ac02a557bd2a55c152ac8a956254aa22a550952a80a953e5499f2a54f152a5ca902e547972a54b151e58a8f2854a206e50a1440b4a141488a1428510942850a202850a0a4050a1428ac914285101224504962824a941250a13404c993267c40e262099324849122449012244891f244890814445941c1c8103240891203cd8f1e6478f2e3c7961e3ca8f14547892a3c7161c38a8e1c50708263870f1c24d0d1a3500d1aa468d4a346961a30c94183100c363061b183068c168a40b162d18b162c5a0162c58b16285892c2c522902850a462850a146050a142900e1228523102050a2a3838a145c30614290c11428b38145180a146530a148470a142470a14285092c54589145a4091224b48122449680244892aac4891258b891224b16122448f2c2448918584891228b091224b0e122448c1c24489442448912604891224b891224496122449612244892a244891250489122448912244994e244984c244994a244891c244991224c0912584892a24493122848910b688810216cb10205c8102041564204082aac408104d4081020aa3102041544204082e2040810584081020a0e0e20414101c4082a1830810be1881065d081029c08102050810584161020a0810484081c2040d1020508102040810202080e504870e1ca070e1c398501c3890e1c4070c4c7060c189870c1889f0c183062e183060c503060c189860c183080c2030526782850c483050a149060a142a80a455c908108ab1c102043a10213080c18f060c18d400c416061cb030e2c183060c502041010204080892a04081023008102045010205b0102bc08150040994a040a502046a00205001020cd813204c010220b8102400811a0410a0204501140408902043810410082040408102040818325cb978e5cb972b9cc25c99ca6366d39b4c9931932653193095e183095b18308da9830958182e917972e5d3972c88b1632589a0524c628182cd27162c827162c5a7165c58b182c517742850a6e2850a4c283261464ca51428524142851a142851914405092cc0489309c4893298489309848930944892c8c4892c584892c384892e244892c244174c2041748204154620413462041644204154420398501c396481c3170c183150c1821e080c6a0060453002040b00204c2602043a602040a602046a0020452002040a0020419b0204c19020451902044990204c8132040892e0470114040c1ae8abc1a6220517945cd163457d15d468ada2e67885b3dcce733514d732974a4528bca152844a71257491125f4955264ae91396c84520bc82d204489021f4744be394591d147111d2c78eba34610ea2b18aba2ad5b156c533144458a8a226868a199862a1ae845e13882897c15f04b22828a097825a08882e60b782da0ae83048b680216c05b011c00e8600741004402d0054058d9fad7e0cfbf0649faa7eb56be5af8c207c1903e16f853e7c29ebd3095e247899e3c5cecfac765163b44eccbb2ceca3b5ced33b4aed23b46e5d2362e97af74897ba2cbdd2f74952ba3295d2046e8ba3748dd1644e90217465d167431d0b7429d097421d3a42b5ca058e432c720d63942e43a07259c947229c88721dca57279c8a7205cb95ab5c205ae10a970852b8408dc2042e10b82ee0b382ae05b814e04b81021c087019c2570e16ad6e816370aadbab6e1553708a9baa6e7db986e04a3726dc5b714dc0866e95bb75ad832b6cadb256c89b1f6c65b166c20ab614d84366c8d6b5308daa36a61a8c2ed4bb52cd4ab514d5a9746d0517685da16682da096871a224acd0332ecd995642d90810c991342c43a16261031288189340c43a062190312c598812cc4b3116c453112c4408622189662c4ba3608d81644c052260590b042c0a20601d030287d81f6030cb02ec0b166028b3010598012cc0b302ac0314604d80e602d80a602580860198226071816604d812602d80a601d8305ab57a45e5d1af44bd0215e550af288579640bd02f285d7812ebca165e597882abca2f14bc0895e257885e5d7965ebd2245c5d22e46b90a15c510ae408171440b89a05c7970c32b8b2e2ab84ae02217085c040ae10b971648b512d408169840b4a205a2902d267d69e5a58b2d12596955a4d6885a196925ab4aac40acaab28ac42b568150b542152a2681496523caa9105148728a4a290c4d493522148752043290ca47a90aa40a9526d418501cba82ea09a81ca05a8102940a5021406501542818653984e28ba7269c6a7189c5a7149c4a710213884e193a732653093298c184c6130a2e985964c28b262c9840a4c293094c2042610983a60c9931830944984a04ba52e94b252a943934a189a512944250e9432514944a54a5cba4185d2082e900974828b2412592072c9011648592082a90aa41e512082890a24104d213482852414904a4022120848043a40e9008648040a42e907a402912142e8c517460cba3025d1942c8c5164624a231051193464918d4604523148c4a30c8d19c3888c184458b22105910e288841444511134425108441d10644151221e5508b2a845944220a210e510812884a210e4d08626849a1248462114844a110843a10c841a102845a102850872880a200e4d005268092006350011a8008c4020520022500940204200221008401d006401500440040a002805a0403ca1f0e50f86267c99f0224f883e7c2933c7839d0a7419d0474e8a3870d1b1a6c59b146c49b1020d88360419b046c09b3630d0b166850b342059a166850a3428d09342041a0220d0734688191a34c8a14640893224c8110644190e643190a642190264c8e302c59814600893024c0110604180e60318305d697285c517125c0882e20b872e18b852e0cb822e04b972cb4b164858b222c04516145849610583960c5829608581160258b0a2a20a872a18a852a10a822a04a953080a0728501142820a072818a052810a0228503930c4c293084c11326089120444091225880e203480a202080420048100a3c20f063c10f023c784423819f1c5c7052c38b0e283860e163850e123840e0e3830e0a3820e063810e023870c1a0868d143020c043008c1818582160458b0e2810a020450114284a21224b092c2410902244ad5a2042d1095288428440830204171020b0802204072c1c7940e1ca07021c3862c183150c5430f28185940c149060c203060c083010c182070a1431d0810083060410202040d4a94e9d2a5468cc99264c393064bc92e64b793263c78d1a2c589121c3730dbc37509cc25f0a1c183057418101e407101fbf72f9ebd64f5e3c72f1c3c6ef18bc5ef1e3b76c1dba74c1d2f7499d24748dd3972e1cb772bdcae72b5cac7299ca5728dc98722dc8872e5c386ee17b85ce16b84ce0cb828e1c3e6eddbad6eb1bac6cadb2a6c85ab468b5a2666c9924648d9326ec563162c182e60b582c6095824608d821606d819605d816605580860c1baf5ebd62f4cbd2af48bd1af44bcc2f2cbc42f5eb972c5c8d7215c617175c5970c5cba62d70b5bad5cb56ad54b52ad48b51ad44b50ad32b4b2d2ab442d5ad962e58b162a5895623588561f587960a58b162b56ad2ab48ad1ab42ad02b3eaccab2aaca2b10ac3ab0cad5aa548d51f5421529527d4ae509d6a64498c262c984264cb92a64a952a24a652974a592944a212a55a912243090ba42c907a4109122546891a14665198465d196465518c462d1a348890a24088e222c88aa228886a2128842244dd0a542910a3428509f427909d4271099426109742590954251092423d08c4229088421908542050a14080f203880ca03080ba02c80aa028809a024805a010803a00c802a04064f983e58f943e4cf923e44f8c3e2cf8a3e20f873e18f9f307899e247831e3c10e9b5a650992e64b19286469918644991064399325cc16302cc0930611172e5cb172a5ca17165c517125c4170c5c0972e88b192c5cb162c54b142c4cb122c3cb0c2c2cb0a2c24b082c1cb062c0cb012c5961544550953854c953054b952a54a1524547951c54615165451512544150c5429508541152a84a182858a14283ca0b2828a092820a072818a052808a012850793144c493104c3930c4c293084c113024c9962448908241c9062414904240c90124482110644890123c7891c087011c3878d0e346941828609183058b142c40b0c2c10b16285091420502140450a2c2450912243890424089125c414103c40b10284091020407101840510084011020787141c487081c38a0c143010c184050a101810408b8102040cc92f9d3970ddb2e5ab1525488d121407cf19305cb15284c911182c509101c305080c101)
def ed0:ℕ→ℕ
  | 0=>0
  | i+1=>
    (Gc >>> (42*i))%4398046511104
def Gd:=inflate 12 10902 14 (nat_lit 0x3fffffffffffffff7df7df7dfffffff7ff7fffffffffff7dffdfffffffffffffffffffffffdf3ff7ffffffff7dffffffffffffffdf7df3ffffffffffffff33f7ff3ef3ffffffeffdf7ccbffffffffffffcfffffffffffffffffffffffffffffef7ff7fffff3cffefbef1c7fff7df7cfffffffffffffffffffffffffffffcf3df3df3fffffffffdf7cf3cf3ffbfffff7fffffbcf3ef9e79e79df7dfffffcf3cf3cf3cf3fffc71c7ffffffffffdffcfffffffffffefbfffffbffffffffffffeffff7cf3cf3cffcffd79e71c71c7ffffffffffeffefffffdffefffffcffff7dfbcf3cf3cf3cf1c71ffffffffffffffffffdffdf3cf7cf3d75d71ffffffff7cfffffdf1ff7ff7cf7cf3cf7cf3cf3cffff7df7ccbcf3e7ffffdffffffffffffffff7dfbef3cf3cf3cf3cf3d77df7df7ff7df7df7df3fffff7df7df7df7cf3cf3cf3cf1c7ffffcf3cf3cffdf7df3cf3cf3cf3cf3cf3cf3ff3cf3cf3df7df9271c71c71c71c71c71c71c7107fffdf77ffffffcf3cf3cf3cf3cf3cfdd79e71c71cf3cf3cf3cf3df3cf3cf3cf3cf7cf3cf3cf3df7e71c71c7fffffffdf3cf3cf3cf3cf3cf7df7df3cf3cf3cf38f3cf3cf3fffc71c71c71c71ff5cf3cf3df7df3cf3cf3cf1ff7df7cf3cf3c73df73f3df7df7df7cf3c61cf1c71df7cf7df7df7cf7df7df7ce3dffff7df7cf38e3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc7dfffffff3ffffffce3dfbcffffffffffffffffffffff3ffdfffffffffffffffdfffffdfffffffffffaf3cf3ce30fdf7fffffffffffffdffcffcf3f75fffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffdffffffffffffffffffffffffffffffffffffffdffdffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffdffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffc6186186186fbefbefbefbefbefbe1befbefbaebafbef861861861861860b6d861861b2086186186cb2cb2c86c82186186186186186186186186182186186f861860861be1861861860befbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbedbefbefbefbefbefbefbefbedbefb6fbefbefbefbefbefbefbefbefb6fbefbefbedbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbedb2cb2cb2fbefbefbefbaebefbefbefbefbeebafbefbefbefbefbefbefbefbefbefbeeb2fbefbefae1b2cbefbefbefbefbefbefbefbefbedb6fb2ca2fbefbefbefbeeb2cb2cb2cb2ca28a20bafbefbefbaebae82fbefbefbefbeeb2fbefbedbefb6fbeebaebacbe0a69a2ca6fbee8410410410410410410410410410413cf3c93cf04f04d24134d24134d04104104f34d34f3cf34d34d34d34d34d34d34d34d34d24f3cf3cf3cf3cd34d34904f3cd34904d34104904d24124104138e38a38e38e30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30820820820820820820820) (nat_lit 0x6ee6c90776d42ba5336a76a57c969c6a05208207146fd73d3714f881c7116fc6ff3234e381b70d7d77385544dc81a6ad6f96fe31a4db81c7116fc6ff2f84da80a6eb6fa6fb5554d981b70d7d77380954d57716d77d669f5224c44f34c369a5214c24c14c169b6a14c14c14c16986a14c14c14c16966a14c14c14c16994c14c14c14c16974c14c146f3fe1325ff50046246643641d67642f42146542f41d67746341d46542f41d67443f41d4633b44f741140d4613fd0c65fd4ff40645f3f75fd40940692388086f5fe4004003fe3fa0c65f24fe3ff3fa3fa0a70c63fd3fd8687f896451f4f03fc71c4059644144143fb3ee35d09173e5583eb46441040d64440d3e93e83e85954673e83e83e864542f3e842f40d3ec67441d3e83e83e85943ea3e842340303c51140d3da41d3e83e864341d3d741d3e83d76423e83d741f3d79633d73d73d740c3a70a75e63b23b292073286c5e43b13b17c176696251e4d23a33f93d99343bf3bf3a24023b49633b43b439e9328798ac63d50239d9218798ad5fc4fd39c92287b86e5e539c39c3fe39386b0c639b39b3f83dc03c50b3b43906b779493451e4d138e3b424306938c38c3b424338c38c91885686d5d94fc38b3d72fc4d437c37c3de35b05673c5573744244240560564f63743ea34e0560564f63744243c10560494e73743c33669283773693733d735573c37b3723e83e80563503726b636291d32932937283370b7f153e4d835f71924a7f136036035e35d35c06a72455635d71435703303c35835d8577fd7f15304ef35a8577fd7f151d4ef35a8577f77f151d4ef35a35735703303c35835735535558f3e835535535558e3e83553553555143723553553482af3553dc3dc05005034e3503dc3dc0500502af35034d34d0500502a034e3d73d705005034e34d3d73d70500502af34d3dc2ae0500502af34d3db2ad0500502af34d34834805005029f34c34d2a03296064f434b40139e3b434834864636234834834860836234834834834861636134834834834e34839e3553552b134834834829f3489318027375a733f3479319308c65f533c34793192f8c65f533c3478bc7dd7f25664e63468bb8b88ae28e3453512b80376d633a33a34833858f3e833838f24306933833838c2433383383552b133892d7fc7f15fa4ed3378597957f15654e533685972e7ef5614e43367c07647f251c4d03353d53709373533443343b03330a75623343337152487ee32f33d32f3792487ed32f33d32f2fc2fc21e3299297f97f15fa5013289297fa7f05fb4fb3289297b373754433f3288577f37625614ee32785d7fe8b651b4ec3278577f37625604d732785672e7205614de32287a72e7205614dd32238a3327200a73343203752fd0336ff31e31e8bf7ff7f65fa4eb3188bf7fb7f05fa4ea3188537f373751131731871425a0330373143147157ca7ee51b4cf3136b57ca7ed51b4ce3103562fc8ce30c30c30c37630c8c430c2ee30c37630c89030c28430c3032fd0332fc2fe2fc2ee6922fc2fc3722fc8c52fc2fc2fc3292690a72fc2fc3622ee8c530c2ee2fc6b42fc8cd2d82ee2fc3293292848ca2842fc3293292842fc3292fc2842fc35d2f06f603c2f42f435d2f00332f22f335d2f00332f22f235725603325a2f03573572ee35725a2ee7142c86f66f62ca2e532e2b602f6d52de2dc3292b46d52de2d82fd2db6922d82d82fc22a03c2d82d82fc22a2d82d874f7cd93552a4d32d26b37cd93551a4cd2d16b37cc93551a4cd2d08b97cd7c95962992cf7bf7ca7c95194cc2ce3402497ec2cd2cd2cd31e2467ec2cd2cd2cd7522487ec2ca2cd2cd7522487e92ca2cd2cd8b97cd7c95962992cc8b97cc7c35912992cc7be7ca7c45194cc2cb7be7397605194c82cb2ef2b70376d32c72c76b27927ec5194cb2c53692487ec2c42c42c43492447ec2c42c42c43692487e92c42c42c42d82b97ec2c228e2c23553552b02bb2b72b52b42b72b42b402f2b42b43483482a22b43482b25143622b23482432b22b27512487e92ca2cd2ad7502497ec2ad2ad2ad3402497ec2ad2ad2ad7f47cb7c35902982ac6b16ab9385184ca2aa34a2487e92c42c42a83482a75133622a72a72a705c3552a73482a72af2a73482a72a72a73482432a72a73483482a22a78c98c88af55d29b2a58ba7ba03c28e2a58b98b97e455d28e2a43dc3dc34d0500502a30500502b30502a02a22ae2ae0502a02a28037b105051029b2a13482a70500502a02a034d2a003c51234829e33e2a003c29b29e33e33829b29e33e29b29b29e33e33e33805029e33e33e33829e33e2e133829e33e24703c29e33e24703c29d31724703c29d29b29b6da38c29b29b29b7f533829b29b29b6d929b29b34834834805029b29b34834805005029b29b34830c05005029b29b3482a729b29b2b42a729b29b2a72a729b29b34829b29b29b2a729b29b29b29b29b29b29b2b224329b29b29b24329b29b39e3552a70500d629b39e34829b52505b29b29b29b29b34824329b29b24329b8b98b77af55c28e2988b97ba03c55c28e2988b97b203c55c28e2987bd7d37e85172972957bd7ad7ae51729729572f29604905029629433924303304929229226926969228e28e2b42697ec27728e28e33824328e28e32928428488e28428e35334f34f60750328d8b27b77b05a44f528c7bb7637e751c4c928a72d79376150f4c728a72d79376150f4c628a7bb76504950f4c528a7bb76504928628a7bb76503c28428a72d27e71f0492962897bb73b0495114c528872d79373750e29328831728103c28e2887bc7ca7965162732886e12307d42872872872d32307d42872872876ea27003c06728728731e29304903c28628731e2930370492942867a06c079727758a28431e29304904928e2843292b92b228b28427727721e88e2842843292ee8902842842842842270602842842a72a72842842a029b28428429b29b2842842a728428428429b28428428428e2777ae27721e28421e21e21e28428e2607cf2432192842b222a27728433e33e33828433e2e133828433e33828433e3292842ff28428421e21e2842822317972712812816ed69d7d569e51527f7b873a03c50f4c527f7b973a03c50f27e27f7b872103c50e26f27f71331203704929427e71331203704929327e31729303c28427e6ed25b6f703c27e27e71331203726f27e31e31203704929427d71227d03703729327d31227d03703728627d2be26b06727d27d6e025203003727d27d71227d03726f27d71331203704929427c71227d03703729327c6e825306703127b27b2b724d27727a29022c02d06327927931727d03c50a2772772d822a03c2772772b223d02f2772773032fd0332772772b223d2772772d822a2772772b726926927727727722a2772b42601fa2772b424b1fa2772b423d1fa2772b42b42772b42602772b424b2779218798ad5fc1352752f52317d127126827272b26f03704927227130226e03304927e2706eb25a03303c2702702e427c8c02ab2672706ec25a03303c26026f2dd26903303326926e6c82798c02a926226b6ac2788c02a826126a6ac2618c026a26126a79f6be79725654b26926926969429b26929122a7d423d26926926926002f26926926d26926926926925621e2696aa6a822a21b2696a925a2192692b42501fa26928e22a23d26928427722a26928426022a2692fc2562692e326403303327026772b2660370492672676ec2596f603326726771026e03303326526770f26e03303325a2662b726202f2642642b72512502646eb25903303325425c6eb25a03303325c25a2c825603303325a25a26925602f25625625622a25626b22c02d05625125126922a05625125026322b02d03124f24f24e24e6d024e24e24e22a24e24e2601fa02f23d24e34824324b24b29b24324b24b29b29b29b24325623d02a24324329b29b24324329b24324324328424324324325623d24324328e21924324325822e03005624124125923e03002a23e23e23d23d02f24e23d2601fa02f23d23d23d1fa02f23d23d25323d23d23d2b222623d2b92b922223d25023d1fa23d29b29b29b23d27122d7d423e22b22b27122d7a723e22b22b27122d7d422b22b22b22a22a02a35522a25722a8c022a22a22a29122a7d022a22a22a28f22a7d022a22a22a22b22a7d022a22a22a22a22a7d022a22a22a27b22a79722a22a22a27822a79722a22a22a27722a79722a22a22a22f22a79122a22a22a22b22a79122a22a22a22a20a03c22a22a26922a02a22a22a6a622a03322a22a25922a03322a22a26922a22a22a22a22a22a22a3382a722222a2a725622222a2a724322222a28424322222a24324322222a29b29b21e22a6a622a21922a23d22a22a22a2a72a752c2b222729b29b5242b222729b2565142b222729b2435142b222722722702a2b22272772772277ea29b22724324350d24322724324303024322724324302a24322722722702a2432272272276cf22722722722702a22722722722722722724121f03003122522522821502d03322422427727721e7e228e22222222269028e22229b24352322722224324350c22722224521e05622422224521e05622222223d21e02f22222222221e02a22222223d21e22222222a21e22222222221e22222229421922222229221922222228e21922222229b29b21e22226926922221e21e22222021502d03322022022021402d0312202207904e928e5a44f221e34a2432c221e3482432c221e29b28428421e28424324321e27727722a21e28e28e28e60922921e29b24350c22221e24324350c22221e21e21303322021e29b29b21e21e24329b21e21e27727721e21e29b24321e21e28424321e21e24324321e21e22a22a21e21e22222221e21e29b21e21e21e24321e21e21e29421921e21e28e21921e21e21e1fa21e21e28e2697a827721921e28e28e21921e28e28421921e28424321921e21e21e21921e28422221321e74a6bf21920a21e27922a21920a21e27722a21920a21e29b29b29b21e29b21e29b29b21e27727721e26926921e26926021e29b25621e29b24321e24b24321e24324321e26923d21e27722a21e22a22a21e22222221e21e21e21e21921921e2561fa21e21e29a2427a827d21a21d25923e7a823e21a21a23e23e7c924421a23e23e7c923e21a22a22a22a22221979e72103c50921921928e28e7a823d21921928e2697a823d21921923d23d7a823d21921931729c21921928e28421921931227721921929b24321921928424321921928e21e21921928421e21921926e21321921926d21321921926921321921927121320a21927727775f23d21922a22a22a21929b29b28e21928e28e28421929b24321928e24321922222221929621321e21328021321e21328928421921328528421921328927721921328527721921328926921921329321321921326c21902d21321328427721321325925621321328424321321325622a21321325920a21321325620a2132132582052132132561fa21321325a20a02d20a21328528420a21326d21920a21326721320a21325920a20a21325620a20521326020a1fa21321921924b1f02132192192221f021328428428421326926021326021321325620a2132191fa2138b37767f257e0ce20e85974e7f15650c720e89a74e7f25640c720d89774e7f25640ad20c21f20679124c1f120b20a20a06724e20a27e20a21e20a27720a21920a26f20a21920a24320a21920a25925621320a25622a21320a26621921320a25920a21320a25220521320a23d20521320a20a20a6cd20a20a7486c120a20a20a22d1fa02d20a20a21f1fa02a20a20a28628420a20a28428420a20a28424320a20a26621320a20a21e20a20a20a21920a20a20a2271f820a20a21e20a20a22a21320520a26f20a20520a25920a20520a25a2131fa20a22a1f81f220a21e2057912431f020a21e20579123d1f020a22a22a20a22a22720a22a21e20a27721920a21920520a20a1fa20a22a1f820a21e1f820a82e6e50820820ab20923e21f24420625b21321320525625620a20525622a20a20525b21920a2052051fa0332052052191fa02f2052052051fa02a2052052052052052052191fa2052052051fa2052052522051fa2052502051fa20523d2051fa2052502052057071fd0330334d620420a1fa0331fc1fa2051fa0331fc1fa2051fa0311fc1fa2051fa1fa1fa1fa1fa1fa1fa22a1fa1f61fa21e1fa1f61fa1fa1fa1fa1f81f81f81f81f61f66d22b21f61f61f67f524e1f61f692e24b1f61f61f61f61f61f41f46d12501f41f41f47c92271f41f41f40562271f41f41f46ce2221f41f41f473620a1f41f41f403320a1f41f81f41f41f420a1f01f41f42052051f41f81f41f21f21f21f21f61f61f21f61f21f21f21f21f21f01f069523d1f01f01f068f23d1f01f01f023d1f01f01f06d822a1f01f01f069422a1f01f01f006322a1f01f01f069321e1f01f01f068f21e1f01f01f020a1f01f01f06911fa1f01f01f068f1fa1f01f01f06951f61f01f01f06931f41f01f01f06911f41f01f01f01f41f01f81f41f021e21e23d1f21f02131f06bd2221f01f01f01f068e2051f01f02131f002d1f01f01f01f002d1f01f01f21f002a1f01f01f81f01f01f01f21f01f01f01f81f01f01f01f01f075c75a54e1d645117e75c75a54e1d645117d97996f67918746b16f9418e161543e41b15b93f8d261542d15b15b91418163f1874531408b118063f18745213f8be8bd60318744d13797696166318742e13196994966218741c12991a49d5e718148511a89e89e5e718145011a89e89d5db18145011a7a689e5e712844f11a91090b5c81871bb11890e90b5c81871bb11887411a5dd17f3ef11711411448c1e347611496693a64714542c10f9678f061315c41c10d90a8ed5d611c4471069068ab5d611a4291069078e75d511a3af1068838815dc17f42b1029678f065f43241c0fa90a9095da0fb44b0f38fe8705d73ae3990f39498a85c20f53890f38ec8325c43870f20f29408a65c10e83890e78d78a25c33ad3960e68d682b5c33970e60e694a8b05c30e939a0dc8d08075c33e73e30db8d381d5bf3870db0db8d58475c10e83880da8cf80152d1f70da0da81646e6784754680d981123b5c33e63e10d943b3cd61f3d13ab0d841939560f3ab0d80d895e94b66116f3b30d495e91c66017f3b30d29088ff5c718742e0d183d83a57f0d22100d183d83a57f0d21390d18864835e30d244c0ce49044648a1d644e0cb75975954d0d213d0cb4464464460d213c0cb7071fd0330330c60c60330c60c69068fc5d80c442a0c19058f95da0c33b10c17a37a35da0c93f50bf88387e4fa1763d60bf7a387f5da1233d60bf8868865e30d244a0be8868855d70d23f60be83689b5f93263260bd73589b61f3a93a90bb73389b5f93253250bb8ff8a45a00b63890b591190d5ca1e24920b490f90c5c91d146b0b490587d5c30b63ac0b490a8fa5c717f2120b49048f85c611a2100b490a8fa5c717f16f0b49048f85c611a1390b49048f65c511a1300b49038f15c511a1300b48fd8585c10e83980b27a28214fa1223d20ae8867c85d70b64480ad8847c85d70b64480ad7a57a35d70b64480ad7877a35d70b64480ad8844f15d70b64480ad7a44f15d70b64480ad7a37a15d20b63d40ad7a377f5d20b63d40ad78677f5d20af3d30ad78477f5d20ae3c90ad4af4a30a71c648b0a74ae4a20a71c148b0a749b49b5e717d4840a74874870a71c54820a748d48d5db17d4490a74824825e711f4490a778577f4df0c23cc0a77420ac0a70b72740a739b3339363530a70a79578a96143a039a0a18d88a35d40e838809e8da8485c10e846909d8d48475c10e838809d8d48465be0e825f09d8d48445be0e825f09d8d48445bb0e825f09d8987e55c43862ed09c8987db59e0b12ec09888283554a0b63ac0968668395930b63aa09686683554a0b63a809685c8555bb0b638309685b82854a0b63820968638295930b630b0968637dc54a04c30709687c82a5490b62f909685272e6fb55f4dd0954454454fa11f3cb09143a3c60a70c33c50914283930a70b639209186286258010a12b0917457420910470910917457420910430910917457420910410910910fc0a70910100910910fc0a70910090910910fc0a70910070910918db84967847246908f8d58935c33d83e508f8d58925c33d83e508f8d58455c33d83e508f94a8b05c339f39a08f9498a96143a038908f9408a76123a038908f8d88aa61e3ba38808f83872a59c31f31c08885f85a38d0ea20f08871b71a38d0ea20f0884383b45930b63ac08786577f5930b63aa08782281f5c01053850878346e659c2ea08708783b6e759a36e36d08580e8425bd07c25e0856f48425bc07925d0846f48425ba07925d0846f28425ba07925d0846f08425b907925d0846f58435c107841308342f41d0a70ca42708273423a59c31e31b0828967da59e08c2c10808377ac56007d20007d80e6e75a536d36b07c81e7d959b0882e907c81e70f59b0882e607c81f72b5480872e507c8967da59d0812c107c81870207a07a07c07c81d6e759a33133007b8066e407007007b07b6f545866f4374120776f423a5a236c36a0776f223a5a236c36a0776f023759f31b3190778d58475c110737d07580d7ab59d0b12eb07181e7d959a07c2e907181e7d959b0782e907180c7235ab0882d707180c7235ab0862c007180c7235ab07c2c00718066dd5470872070718066dd5470770820718016dc0700700710718016e407006c0710710d706d00407007081e7d959b0882d906e3843035b00822e706d3843035b00772d606d80b7225990772d506d80b7225990772d406d80b7225990772bf06d6de07754108208206d6de07754107708206d8006dc06c06c1ff06c7c277f5d70ae3e006678577f5a30ae3e006577a7d854604a2e806478577f5d30ae3e00637857745a10ae3ca0637857745a10a73ca06389988f5a030e31d06286277f5930b630b0614434455da0c63f40607837805930b639406077f7805930b635406044277f5930ad30a0603177755930ad30a0603c07755930a93090603c07755930a83080609008f75c50b620f05f9008f75c50b610f05f9009005c50b60b605f9008f55c50b60b605f78577f5600b63cc05c7854e85600b63cc05c42642642610a12b05c77e6b05600ae3420567827815930b630a05677c77b5930b630a0567823f25930b630a0563f23f25930a73010566ba7775d70ae3df0516b97775a30ae3df0514804800a717a4810504594590a712f4270504593de0a712f3ed0506b97735d30ae3df0506b97705a10ae3c70507807785600af35205078077c5600ae34305077d6af5600ae34105077d6af5600ae3240503176af5930a73060507722717d627105005076d2717d62710500504804800a71914820494804590a719145b0494804590a718e45a0494454445d10a74450494454425d10a74450494424425d10a73f30494593de0a712f3ed0494593de0a71253ed0494803c60a71243ed0494593c60a71243ed0494593c20a70d33ed0496b87735a10a73c70494424415d10a73c60497573160600ab3050497572fe0600ab30504977c77254508d3040493bf76f59305630004972d27e6f80492890490490490490492170497410960490490a704904904903c03c0a70490490490a704974208206303d0820490a70820600090820490a70820820010820490a708206300108204974f2467ec29f04904991789b5f730f2fa04889c89159f36536f04689688f59f32b2c10468987db59e09c2da04489688f59f32a2c10434043a638d05920f04275470a53508120804071770953508120104085e7495430b136f03f80e8a560236436b03f85e7495350b136f03e73071d63731531503d83174d58907808b03d83f7ac56007808b03d8377ac56007808b03d4253dd0600c93c103c4253a20600c33a403c3c52fe03c0b62fe03c7572f303c0ab2f603c3922e403c09c2e703c3922e003c09c2e003c3813035ae0772d603c75470c53507d2c103c75671853507c2c003c75570e5350492bd03c3812e004904927103c74c27103c04927103c72c23154303c26703c74b26754203c26703c75b75b54c05917e03c75875854c05913d03c42542542305912b03c7400424400d20a703c74107703c03c08203c20304904903308203c20204903c03308203c09107708203c0c405503c03c03c00a05003c74303c03c03c04903c74203c03c03c04903c20304903c03304903c20204903c03304903c0ba03304903c71670903c07e04503c75323203305904203c6ed25b7d427e03c03c6e323203c07903c03c03c03303c03c06d03c03c09103704903703c70403703303703c09103703703c89688f59f32b2c103b8967da59e08a2c303a89688f59f32a2c10398016dc0700720040384223db0600c93c10373a23160600ab3050373802f455e0822e403772e28703c04928703771327e03704928703731e27d03704928703770503303303303c0376f122f59c2df0370376e50330330330370376e50330330310370370820330370376e92537e027d0310376e503303303303746d42f67643441f0336f323a5983693680336ef23a59832d32c03333229303305028703370c26653403c25b03370c26603303325503370c25b0330332550337080370370370370336e403c0310370370336c403c02d03703703306d03c0370370337080370370330370337020370330330370336e50330330330370330770370330370332e42658c12ab03303370003c0330330330337020330330330330337000330330330330331fd0330330330330336e40310310310330336dc0300300300330331fd03303303307a03303303303c03303303303303303303306d0300330330330330330330337260370370370336e403103103703380c7235ab0882d503180b70f5990772d50312e32dd53d03c26f0312e32650330332660312e32dd53d03325b0316dc0300300370370316e403c0310330370316dc0300300330370316c403c02d03303703106d03c0330370316e403c03103103703106d03c0370316e403103103303103107003103103106a0310310312d323003c03303106d0300330316e223154303c2660306db03103003003303006b0300330306db0310300300310306f48a560136336702e6f28a55f836336702e6f08a15f630d31102e6ca6ae5600a732102d91989b61d3a02fb02c91789b5f730f2fa02c6f58a066f43040f02b88d7de5f730d2f702b4434415d10a73c602a4414415d10a73c602a26e21c7d223f02a02a26e21c7c923f02a02a25923e7df23e02a02a23e23d7c923e02a02a26d22a7d422b02a02a2141f16bd22002a02a1f11f168e1fc02a02a4b74a41641eb17302998e1ea1ea1ef1ea02898e1ea1ea1ed1ea02897d1ea1ea1eb1ea02898d6884a81d31a90279846871d51df1c60269781e65081ea1e602598b68a1e81ea1e60259771de5081e91de02598a6891e81e91de02598267c47e1b21720249886841e51ea1e50239866811e51ea1dd02396e6721ce1d31cc0239876830231e31be0239856800231d91be0239886821e61d31be02398467f1d21d31b102398367e1c01c019a02398c67d0231a818802397e67b47c1a816302297a6861e61dc1d00219656751ce1cf1cb0219606861e61dc1c70219566665061e61bc02197b66e1c01e61bc02195f66c1c01db1bc02196c67102119e19602196c67102119e17002198968547d1a816202198166847b17c14302197c66745717c13b02196c6700211971410209756571c01d31ae01f9736561c01c01ae01f97466b1c01d31a601f96d6551bc1a81a601f9806651a81a81a501f94663c1ba1cf19901f93363c1ba1cf19901f97266a1c01c419401f9456351ba1a818601f9726541a81af17b01f97164c1a817c17b01f97e6531a71a81a301e97e6531a41a81a301e94d6481a41a816e01e97f67a4a71c816001e97e6531a746c14901e96b67345517c11201d96765045616f11201d94e6514601a116c01c94e63a4601a116c01c97064f16c16d16c01c97064f16c41e11e01c96764d16c40e11101c94c63845416f11101c95a66a1c01c419d01b95b6641c01c419c01b92c66a1c01c219201b95a5051bf1c418301b95b66c1bd1c017a01b95b6691bd1c017a01b95b6691bc1c017a01b95963b1bc1bd17a01b96a64b16b15f14801b96a64b15415f14801b96a64a16b43311001b16f01a13a16f13801a9586393bc0b901a9686521a74701a201995465c1951ea19501995165a1951e119501994464f16216115d01994361c15e16115d01993c63315415f11d0199165e915615811c0188e95e915615311c01896762c15516115101793d62815715f14701793b62715415f14701793b62515415f14701793b62215415f14701793d64949910e01793b64116b45510e01793b64016b45510e01793b63e16b45510e01793c64e43310e01793b62715315f01701793960d16945d14401694262916941b15201593b61a15215f14701592b60c11b3f00f801592b60a11b3f00b801592a60b1093bb0b801592a60a1093bb0a201592a61110910b0f701492a6111090f901401494f6581951e11950139481ae18c1ae19301291f63413512813701294862a1ac17116601193e62615015614f0118f360e14f1121470117470111370d511a01190362412711a1060118ee62113010f0f401192a5e010b10b0f401192a5e20f910b0f40118e55ad0f411b0e600f8e061010810b0e600f8de5cf0f30ea0e600f8e46311303b90b300f8dc52f49c10400e8d952e16945c10400e90162e3d210400e8eb5b51073e40f300e8dd5b10f51040e600e8dd5b10f10e50e600e8e35aa12d3d00e500e8df5a80f43ce0e500e8df6050f63b80b200e8dd5a90e81060e600d8d15390e40e600d00d8fb5f112710b10600c9526581951eb19500b94f6581951df19500b75d5591681d416900b94e5ec1681a111d00b8e858b0f00f90f300b86762013010f0e200b86962013010c0e200b9026241271020e200b92762f3b709900b74600a1370d511a00a86162010310a0e100a86a6231571020e100a82763247105e00a82663013043105e00a8246301303b605e00a8236301033b605e00a91362a11611a1370099135f411611a13600991328311611a1360098e65cc1071060e60098145df11811b0e30098105de1051060e200995465c1951ea19000895165a1951e11900089526581951eb18e00894f6581951e118e00894f6581951df18d00894818321116716a00895565e1681ef16900895365d1681ed16900895365b1681ea1690089506591681df1690088f461b1ab11316600849e4781b41a81650088f361914e11214f0088f35b214b11214600891562b13d13e13e00891360011511a11a0088f25e81001001060081150081370d510600814d0081330201000088e85b40ef0f90f30088515ac0ef0e00e00088515e10ef0ac0e00088515ac0ef0960e00088745921260d40d10084b54a01671d40b80088885ec1671a10b80088255850ad11b0b00088755b40cd0ac0ad00884d5ce1340a40ac00882f5b51340900ac0087b65280ef0190ac0080ef0bd0ef0190ac0087b65290ef0110ac00884a56909809609600873f55b0cd1ec01300875e55a0cd1e00130088e65b81051060e600783c5a60d009f08700782d53f0880960870078f25eb10010010600684e58c0eb0a20e000684e58c0eb0a20de00684d5840eb0a20de00684c5840fc09a0de0068755b60cd0ac0ad0068305820980960870068555830890960870068305820950880870068545510ac09708600681954f08608807c00681f53b0ab07f07c00680f23909b3c407200680f6040a03b50580068555830880870060068ef63316943d10800547941a43c0fe00583e23c1063e20ee0058090ec0761010e10058175814740de00581557d12c4390de00581357d12c3cf0de00586462e3c80ac00581257d1033cf0aa0058605f03c809600584a56b09609509500582c53808a09608700580753107309507c00580753208809407c00580753107309407c00580753208507107c00581853a07e08700500581853607d08700500582c5370870860050056df03500708600500580753107309507c0047281f903808600400491e6665061de1b700195d66e1c01de1b700195c66d1c01da1b700195c66c1bd1da1b700192566a1c01c218f0019245051b01c21810019266361bd1b71240019266361b91b71240018b56361b81821240018b46361841821240018ea6181071060e60018ea6181061060e60018ea6180f41060e60018ea6181070fd0e60018e25cb1070ef0e00018e25cb1060ef0e00018e25cb1070ef0df0018e25b70f30ef0df0018ea6171070f40010018c26c78046c67a96c58c26bc8046bb7a96bb8cb52b4ac49a4ac1ea4984a64964961e24964a948f4ac1e248e4414415d10a73c641d3db0600c83c03d73db0600c83a43d73160600c83593f13f15930562ff3913160600a72e23843035af0822d83163160600a72a63162890600562a003028e2e32dd53c03c26e2df26503303326674b26754203c26572c23157b03c2602f122a57b2602f122a5432602de22a5432602df2dd03303325b70c25b53403c25a2bc25a03303325591224b8cc2407d42408c323f7e323f7eb23d7e123d6d023d02f23d23d2132138cb22d2132137d422a02a22a89f22768e22202a2222132132222228052207ae2207c421e6cf21e02f21e26f22a21e26922a21e28e21921927c2192192772192197ce20a21920a20a20a7aa1fc6f61fc71e1fa6cd1fa02f1fa7eb1f66cc1f66901f668f1f668c1f60671f602f1f67e31f57c41f471e1f40561f40331f41f47ae1f36f61f37eb1f268e1f221920568e23d1f223d1f221e1f21fa1f21f27c41f071e1f021920568e23d1f023d1f021e1f02051f01fa1f00301f002a1f01f01e41e41e41eb1e44c04be1b31e71b31b31b31b31e71b31b31b35071e41b34c04be1ce1e41b34bb4bc1ce1c91b34b14b31b31ce19b4b64b31b31cd1984ba4941b91c91984a649f1b31c019894f6581951df18d4bd49518a1df18b47347342005917d4bb4b11b31ce1741741741b31ce1744bb4b11b31ca1744b44b11b31ca1741741745041b31744bb4b81b91b31744b94b81b91b317494716f1681ee16791b62d1681d81678f461b1ab1131664ab4911b31af1644864771b317c1644aa4931b31bc15984f5d015a0a61598f361914e11214f84040b14a16114c4a54931b31ad1424974931b319f1424b04881aa1c313c4b04881b31b913c43543542005913c91316a11511a1351aa17d01213249745e18918512a4b045e17d18512a4b84931b917d12a42042042005912a8945870ba0bf1214b84931b91b311f4b84931b917d11f9135ea11511611a8955ea0bd0be11a8952760bd0be11a8745e80ac0ad11a8742740ac0ad11a8f36191ab1121198c760011511a11716516500800811516416400811591316a1671ee11446a40814a16111411f11f0121144023a138c05910f8945f30eb0c50f384b5b30eb0a50f38090ed08e0fc0e18090ed0820740de40a37a0fc10b0dd40a37a0eb10b0dd4183ab1270fc0dd4163ab1220fc0dd88c5ef0d21d70cf88a5ed0d21bc0cf8721674f917c0cf87856e0a71160cf79d5870cb0c50cf8945870ba0c30cf76e56e0a71160ce87456e0a70ad0ce1141140090cb8715cd4f91790bf87756c0a70be0bf8774e00a70be0bf76c56c0a70be0be87456e0a70ad0be8742180a70ad0be1140ba0090ba78c58d0d21bf0b58875880d21bf0b58875770d21a00b51000080cd0080b58855700d211b0b30960080cd0080ae88758d0d21b60ad78f5750b617a0ad78e5700b617a0ad78a5700b61780ad78d4e10b612e0ad78d5700b61240ad78a5700b61240ad8745e80cd0ac0ad76b5e80cd0ac0ad76b5860cd0ac0ad87656e0cd0ac0ad8745e80ac0ac0ad87456e0ac0ac0ad87456d0ac0ac0ad79c0c60ac0ac0ad8745e80ac0a70ad87456e0ac0a70ad8745740a70a70ad8735740a70a70ad79b5740a70a70ad87456b0a70a70ad79b4e20a70a70ad7c70a70a70a70ad79c0a70a70a70ad79b0a70a70a70ad76a0a70a70a70ad84b56b0eb0a30ad8505970cd0960ad1000ff0820080ac1000fc0820080ac1140c60080080ac88a5ee1671d80a788b4bf0a71d70a78894b20a71b70a778f2380a71770a78710ba0a71770a776b2160a70a70a776b0a70a70a70a776a0a70a70a70a71000ff0820080a71000fc0820080a713c13c0080a71141140a71140a70a70ba0a70a70a70a70a703c03c0a784b56a0cb09609684b5520cb09609685056b0a709509684b57a09109609584b56b09109609584a56b0960950957670ba0a71080911000fc0820881000ed08208883c5760af09608782d5860cb08808782d53f0820880878085500820740867b65270820570847b60560820020848415790cc1bf0828415770cc1a00827695400820820821000fc0820821000ed08208281f53b08707f07c80753106d07107c7c55680980920797b50ba05a0920797440ba0440920797b50bc05a0910797440bc0550910794073780820960774153a50a00910774153a50980910777c55680960910777c55680910910777060bc0550910777060ba0360910777b50bc0560560777440bc05003c0777060bc0500330777e65730a70a70687295860cb0530607980c60500500600a70a70500601140c606078956f0b612105d7c65720a70a705d78e2360a717505c79955305005005c76804904904905c0820cb00805c00305c0ba05005c0a704905c7b405605905705778b5780a71bf05678b4a10a71b505678a2350a712005679a5710a70a705479a5710a705c05478d2340a70c00504ad2340a70bf0504892340a70bf0504892340a705e05077957c08905205075656308905205071856308905205074156704e0520507415670530500506e40490370500506e40490320500500710330500500700330500507680490490490500a704905003c03c0500a70507885700ab11b04903c03c4400d204947f47f03c0a704944044003c0a70497415670500490496a40490490490496a30490490490496a20490490490490a70a70820490a70a70490910910490a70500490a704904906704904905c04904905004904903c03c0490a704905004903c0490490fc0fc08204274153608203c03c7411fe08203c03c70204903303c03c70203c03303c03c10007208200803c0fc0fc08203c0a709108203c09108208203c0a709105003c03c71823304904b03773023103704903772503703704003772703703703c03773023103303c03770303303303c03772703703703703770303303303303708208208203703c03303771823103704903371823003704903370204903303c0336e403103103c03306f03003703370204903303303370203303303303303c0370330336e40490370310336e403103103103309605605603309104905003309603c05003309503c05003306d0330336e404903703103102f05602d02d03c02d02d05602d21921902b03404f0093be3be03c0ab0084203b403c0ab0080fc0fc0820088cb8c28047eb7e37d47c47ae7a971e6f66cb6c36c268f68e68d68c68b52633b2437ec29b2592057c924b22121575f23f20a23f23d23d7c923d21e21375f23d23d26922a7d422a22321c1fb2201f222022021a1fb21f1f31f221f1f221f21f1f21f221e1f21f021e21e2061fc1fb1fa4173ab1080eb41d3b40ab3bd3b40ab38c2fc0ab4203be03c0a73be3be03c0a744023203c0a747a47a0a743f43f0a741d3b40a73b43b40a738c2fc0a743f22a0a73b422a0a72fc22a0a747a47a08243f43f08243f22a0633b422a0632fc22a05637f23205237e22a0522fc22a05243f22a0503b422a05003304d47347342003c42f42f3d703c09304900803c07a04900803c73123103c0377010330330376e40310310376db03103003707b03303706f03003703c03703308503303303803302f37f22a04902d37e22a04902d37f22a02d1f81f002d03702d02d3b422a02a2fc22a02a02a01303c01200a03c03c0090330090090330070030020013383383383383383292192192190820a70fc0fc08209109108208208208206d03703727727728e24343f22a3b422a2fc22a2ca22a2c922a2c622a2c222a26f22a26922a25622a22222221e21e21921921321321920a20a20a2052051fa1fa1f61f62191f21f61f21f21f22131f020a1f02051f01fa1f01f81f01f61f01f21f01141140a70a709109104905004904905003c03c03c05003703c03703303321320a2050a705605004903c03803703303103002d)
def ed1:ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Gd >>> (72*i))%4722366482869645213696
    let c:=ed0
    (c ((u >>> 0)%4096) <<< 0) |||
    (c ((u >>> 12)%4096) <<< 49) |||
    (c ((u >>> 24)%4096) <<< 98) |||
    (c ((u >>> 36)%4096) <<< 147) |||
    (c ((u >>> 48)%4096) <<< 196) |||
    (c ((u >>> 60)%4096) <<< 245)
def Ge:=inflate 11 8008 13 (nat_lit 0xfffffffcfdfbfffffffffffdfbe7c7dffffef8f1f3c78f3e3e7ffff7cf8f1e3c7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbf7efdfbefefbfbefefcffffffffffffffffffffffffffffffffffffffffffffffffffbe3c7cf1ffffffbf3ffffff7c7fffffffff7e7e78f1e3c78ffffffffffffffffffffffff7fffffffefdfbe6c5cb362cdcb162c58b96ec58b362c58b176e54b162eddab76eddbf7efdfbf7eeddb962c5fbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbd7efdfbf76c5fbf6efdfb162c58b17efddbb76eddbb74d9f3a74e993a74e9b3a54f9d3a7cf9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a7cc993a74e9d3e14f1e3c78f1e3c183060478f1e3408102040811a3c081020408102040811e0408102047860c183060c181060c1830604081060c18102040810204081020408102040810204081020c08102040810604383021c081020408102040810204081020408102040810204081020408102040810204081020408102040810e1c1810e0c181020c181020c1830e040810204081020c383060418106040810604181020408102040810204081060418302040810204081020c0810204081060408102040810204081020408102040810204081020408102040810204081020408102040810204081020c08102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081021c08102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040830204081020408102040810204081020408102040810204081020408102040870e0c183061c387061c2870e1c3830e0c183060c1830e0c081020408102040810e1c183020c1870e14383060c181061c0870e1c387021c3870e1c08106040810204183020408102040810204081020c18302040810204083060c1830204081060c181020438702041870e1c18706043830604383060c383020c183060c181060c183060c183020408102040810e1c3870a1c3870e143870e040810204081020418106041810604081020c081020c0810204081020408102040810e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38702041810204081020408102040810204081020408102040810204081020408102040810c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830604183060c183060c183060c1830604183060c183060c183060c183060c183060c183060c183020c183060c181060c08302081020408102040810204081020408102040) (nat_lit 0x1b6f6e6eddfdb6f6dedbdafb63776ffdadb5f6beafd61ad77867fd5fabf4f69fd5bba73be9ed3da1b43e86d0da1b42685d659a341e84d05a0b54e69cf79f32a654d7fc2329e53ca79532a6bedf994b29e53ca3947606f7ca394728e50ca1aaf7564fca194311623e2bb8311622c458430861edbb84308610c1f83f3060ec1f83f06e0dcb582f0660dbe17caf85f0be17bef9defbdf776ef5e1b4b772eedd9bb38234edd9bb3766e95d2bb7a56e95d2ba5746e8dd5b1d742e8dc3b8770ee1db5b736d6dada7b4fc42d45a9b2f66a93d97b0360a57d81aed5e2bb576aed5d2bbd74ae94da9b7189a74de98d31a739ce98d31a634c698d38c674c698d319bd37a7dcdd9bb37a654cd99532a654c999932664cc598b31662cbc9792f25e49192606648c688db22e34c688d11a22544c91913e2544a89512625c8689d11e244498590b63dc2f8570ae15c188371ea0c4188310620bc1a8f105e0bc1782f05a0cc7982d05a0b4168270523b41582504e09c0480b1ba0040180500df93fb8e0fcdf83f17e4f923548a7c8f91f23e47bafa235bdd7baf75eebdc7cf1adee3dc7b8f71cc39b8a0e65cc398730dc9bac2e6e4dc9b93726c4d8f543646c4d89b13539a9799a9b536a6d4da3b487f4d19a3b4768ecde626e666ecdd9bb3766cf9a37b3666ccd99b329656fb194329652ca5933277dac999332664cc79edc0863cc798f31e638e3608b16634c6d8e2dc5b8c1d7eadc5b8b715caba5beaf15cab9572ad95badb570ad55aab6532ac962a9a532a654ca78588c01392704e09c135aa45bc9ad35a6b4d68fd48abb47e8fd1fa3f45ea4159a2f45e8bd17a194327e0522164328610c1e91468550c21742e7704ea1442e7dcfb9f6142740fb9e83d079c4f1ca3d076ced9da136724ed9c538b844df9bf38c714e2f0e1166f8e29c438925cde9bd388710e270d0fe6f4e21c3387258dd9bb38670ce1f0c0f66ece19c238471cdc1c24dca997d1a1342684d09854e6c28c298530a614bea965765f4be97d2fa5f14aabb2f85f0be17c2c8a8d7d9642c8590b21434d250ca194328650ca2a685ba4e89d13a27451128ae92724e49c93926c6318213626c4d89b135314c149a93526a4d49a98b5ec4d49a93526a3b91b27b1dc3b8770ee1dc8d13d8ee1dc3b8770ed45c9ec768ed1da3b47594d5e43ac758eb1d63aca6af11d63ac758eb1d64f5670eb1d63ac758eb27ab34758eb1d63ac7593d5983ac758eb1d6374ac2e81ba3746e8dd1b8555798dc1b83706e0d7292b486b8d71ae35c6b9535a235c6b8d71ae35ca4acf1ae35c6b8d71ae4ed658d71ae35c6b8ce4c8ac0670ce19c338699575d4334668cd19a2c08ea541602c0580b01302644b89513026046b0f11a2344530e11422841082e16224448811082044087f0fe21e8307f0fe1fc3f87f1074143f87f0fe1fc3f88637a1fc3f87f0fe1fc4107f0fe1fc3e07ce141f83f07b0f61f4de07b0f61ec3d87b0f86f03d87b0f61ec3d87d3761ec3d87b0f61ec3e07b0f61ec3d87c0f61ecd5b79900848300600c06adbcc7f420180300600aed79f78570ae15c2b83f07f9778383f07e0fc1f83fcbbc181f83f07e0f81f6f907e0fc1f8290520a41482904c09a7702604c07c0f81f03e0780f01e03c0740e81d03a0700e01c03806c0d81b036049cec8902404809012022047508110220440880f8b9c080780f01e03c0233dde4010020040080119eeb400801002004008d4755004008010020046aba9c0200400801002004c5a010020040080100262600801002004008d567f004008010020046870800200400801001b3c7f200c0180300600d993e300600c01803006d521900300600c0133be2200801002004009963eb00400801002004ca9f500200400801002642fa401002004008008037c00040080100200def801002004008037bc00400801dcfba373ee7d71ae75c66acd7af74063ec7d8fb1f63ec7d8fb1e63cc798f31be37d478e319635c655c6b9db4ae35cada556aaf6d2a5d4bc976aace59dd31686d154aa9552aa4d49a93512a2544a89512a2544a8750ea1d3fa7f4fe9f53ea7d4d69af0fa494d691d23cbd48c1b639a4209c13ce69b33666cc518a719dc5c52794f2e32bc879210e26b9a734e21fe430714e2591be58ccc8d91b1772d0398ab185d8bb1772fc5b4bb544aa1594a0d42288500a6d642824fea053bac35fe9c537a6f4a0a7164a4d49c93d1e2944848f91d23d42684cfd0a53e27e4fc9f51407c0f51ea3da7acf01e13c409c139de4d8a9573187338670c2a73612614c29852c8a8d7c9642c85909a98a6064d49a93526a62d7a13526a4d495a4c5c0480901202549756011f23e47c8da374444448d11b23292d0f91223046488249442438879101d252d158e91d23a47494b4543a4748e91d24f1130e91d23a47493c44a3a4748e91ba561718dd1ba3746e1545a03706e0dc1b8545160dc1b83706b94945035c6b8d71ae521138d71ae35c6b93b44835c6b8d71ae4ed118d71ae35c7494a4523a46b0b448e880588b21682b461a1e0082b0568ad186874020ac15a2b461a1c0082b0568981327504a898122e5c4888b11623aaa08b1161fc3f88637a1fc3f9966f08442f85f0b08c50d0580b0160531215c20ec1d83b0540a8150290520a41382704e0881102203c0780f01273b2200901202402860a1b00801c05005692f880280500ad15f080500a011a04250080100233e702010020030b482401803004c7dad8020059eb3d6accf399f366f4ceb67ed0609d3967b17e2fd915af18630d89596b4d6acb157aa2544a88bc177af85d6a1d512c251eb19632b450c9d554a564aa8ed4c2414729717399d3089cd8418430858942afe2c44e1352f52704d0c41b42684d09a1893664d09a1343126c89a12e4c6b08978f24ae5e48e0f125a5e48a0e44705e4898e02b4b94850df2b2b906f8df2ac6bc6f8dc2a06946e0dc2a06906e0dc29e6386e0db21a6386d8da20e6386d0d929c6446c8d92986446c8d91f66346c8d91f46346c8cc28cb886503a260b04650071a04585b80719e4585b8b31a45e05988c11823f0988c0d6398350630e81882ea320f4178038bc22c15821092b18104038b922a04003b6f9fe01c03e0600f903206c2ded8ff1febcdeba0740eb6de39db3f6b3ddf8f71ee5fd8e098130aad3768ed25e5d2c0f74a029d260a74963104c0981361ba99536a761a04c098135ed15c2bac457eacd4ce99525930d3e03350672fda393393ae73ce71c8384704e01bd3766e06f95234c37c5109f1381fc3d8076df3f403802e32d978b805e2c0078a005e26d978945be13c146a70400fc0d9af01669c0064efddf7beb7c366de6daf76335dd7b97726e3dc5b876fededb5b676aed4da7b4b68ed0d9fb3b66eccd97b2b64902d8db1761ec1d77aeb5bb38d63ab802357d4cceb52ea4c49893516a0d35a674be91d21a3f4768dd19a2f45689d119e339671ce19bf3766dccd99732663cc59872e65bcb395f2b655c9d9372664ac9392323e46c8b91321e42c8348a9163ba414831d007c6d8d33a67dc5c01316007c578ab14804c5001f13e25c4201310004c3e0130ed04a098730ce18c2f85b0ae14c2582802e0700a01702804c0801301e0200380700003bff7fafedfc0057eefd004bf37e2fbdf6beb7d2f8deebd97aef55e9bd179c02de4bc600af1002bc177eed5d8baf75aea5d3b9f73802dcdb9972ee55c9b9171c015c6b8b712e15c1b816fedf5bdb796eedd5b8b6f6dad9db2b636c2d7daeb5b6b2d5da6b37666cc596b2b652c9d92b23642c7d8db1762ac4d87b0d616c2583b03602bfd7d0835f2bdd7aaf35d6b856fadd5b6b6568acf592b1d62ac3582afd5eabb572add5aab3562aad53aa5546a854fa93522a3d46a8b512a1541a814f69e53ba754d29852fa5d4b69652ba554a694526a3f47a8ed1ca3746a8cd18a2f45a8ad14a2744a88d10a1f43a86d0ca1742a84d08a0f40e81501a0001db74fc9f53e67c4f79ed3d67a4f39e53c6784ef9db3b275cea9d33a273ce59c938e714e19c137e6e4db9b53626bcd69ab34a68cd099f33a65cc898f31a61cc29833025fcbe97b2f25dcba9722625c4b796d2d65a4b39652c6584ae95b2b255caa9532a253ca694b29251ca29432824fc9e93b2724dc9a9332564a49292123e2ec5e90f186314851b12106c4830252086c481028e7a3f39c8671f5e2c1c8ee1223abfe81b1d1b3c7371ee4238b247e91b205c0c8c91f23e4631bd18246c8e8be1222d0488b204a2c0078ae04a2b0de8aa05a2a38c71d11803c4588910e214418810fe1f43d8790ec6a39f874351cfc391a90e1ce43786c3521a808868e55cac3169cfd615002852dcdba42802509c094260250900942384604a1136c6db0860f8611530782284683af51ea4106c2e520780401102a048496e2ffda13447fa0119fbf8684d11fb80364afb9ed3d900ef61ebbd67aaf4de90147a2051e83cf79cf35e63c778cf11e1bc2782f01dfbbe1aaef5b83bc1d4eeddd3b9770edddb3b5768015d9805764351d88d4760351d7bae75aeb1d58d4754351d48d4750e9dd33a5008011d2004008e8dd13a1008e8002b3372611023b8708811dc304070a0100238400ee0dc10bf17ee0003b7f006df9be804008df00237a006de80136800816db00476bad7002b5a008d6401b58004d480234d008d31a6004696011a50026822e99880366000d9780365c00d96b19628c4d89311620c358627651cc2c9b18c604b5d6c3015b2b657ba7a5acab957ad5558ab56a2a053eaf5202975623fd55855460aa892a5253aaf95fa6d41e83906a0c4168290420740c00d02a0400880cff0043fa7f04c1fb3e87ccf91ef1307b8f61e63ca260ef9dd3b2760eb1d53a6748e89cd39872cdd1b9370651541b72de9f8db1684f86d4b427d362605539b04ccb1cd730660c6b080174354404c79a92005d0d41002e869d2c97f340968bf19f2025cccf28a4ca66c809723343acb69991d65b0cc1002e265c7596b3263acb59924b051cc112524e5ec921272f42b46292909c2e0948ad18a45c558c222e2684b89512c2504989011021c428800fa1f03d85309e1342503d06e0ac1502905009c1302504808c1082003e0780e81c0360680c80e01a031ab40769cfd5923f46bee48c0391400decc83771cedd9b5369062c88013213fec800131d5a6b4d2f29e48aa4d222924e8a353028c4bea2ca1a6920699c932624b69853ca531ea9287a2481e69182e2431e08d45b2330a88b500a023c6790c19a32846889b995212618a09772805d89f1751b85c09616e1b85a86e1691fc59c91966244594741631fa5849f96020c57c7e15e1f25747c15c1ee56c998cb26432c988c02503208f015218024858f621004c82808208020760731cc1c8728081c6020710081c23501c0d10a431c778c60a0310290be0a22f4018bb0062d43c0a80f229c3b8770e21d8380750de1bc3706e0d21b81a86e0d01b43386c0681a0328660c81901a0620041641a04c06612c250340680c01902f05e0b41702c058010090070080100100400800c018025a69e52da454886b4930f01de2bc1e0390700600b81401602003003)
def ed2:ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Ge >>> (77*i))%151115727451828646838272
    let c:=ed1
    (c ((u >>> 0)%2048) <<< 0) |||
    (c ((u >>> 11)%2048) <<< 343) |||
    (c ((u >>> 22)%2048) <<< 686) |||
    (c ((u >>> 33)%2048) <<< 1029) |||
    (c ((u >>> 44)%2048) <<< 1372) |||
    (c ((u >>> 55)%2048) <<< 1715) |||
    (c ((u >>> 66)%2048) <<< 2058)
def Gf:=inflate 11 2037 11 (nat_lit 0x1fffffffdfbffef9fbe7ef9fbe7cf9ffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffcfffefdfbf7ffffffffffffffffffbf7effffffffffbffffffff7efffffffffffefeffffffffdfbffffffbf7efdf8f7efdfbf5efdfbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff860c183060c183020c18306fdfbf1efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efd982040813e040810204081020408102040810204081020408102040810204c8132040810204081020408102040810204081020408102040810204e9c3060) (nat_lit 0x800ffdfec01852ff9ff40580900a03c2b806e4a2dc5a8b317216b936b31b6334678c2f35bfb4a692d25a33b4684d15a4b49136ecda0b458d9196323f478ad2da234868e25dd9340686cfd9f42c678cf59732e65d0cd9cb2e65ccba1833665ccb596b2d864ce196b2d65b0bd9a32d658cb19643166ecb19632c85cccd9632b6570a99932b654caa14331654c9d92aee8d0bd193324644c798ebd963ec81903ec7d6c59ec31862ec5d8e30e6191d188314628c1582b00794c8588afc882fa97abd25f0bd97b4778eb1c9e9b8169cbcd86af25d718d72aed5d8bed722e18d2b9973ae760ec1d823d6636c4d70302602c0dea319624b6183306606f558d30f5b11c63846b788df9a7ac48df1ba353c36f8d3161c788ed1cdebb8069ab019429c4ff18950ab8570fe1fbbf679cdf5a82b47d2afd5abd1574af955c447ceadde7b5157aaa9752e950abc178a985c4a6d4a4554f4a5d4bb2354ca123028f520a0d742824f715946281500a693ba758bc9e13ca795aeb5d6bbcc5febe533ad65acb39e5afe5c69996aad559aded7d3084beb31662cb792c2d7ea5a598b31653c9614bf52d2c9592b2de4b095fa96936a4e48f17524249492b21642c778cb756da46590b21643c65beb692324d4848ca2c23d48690d1722e45cfd58aaf7474b1963271792b716f23758ab1538bc85b8b651bac558a9c5e3adc5b28d962ac54e2f196e2d946a9c93927078c99139a355a6b4958b8e6a8ac918ad45a8ac5c724b55e8c1382704dce392a26e45e9c13826e71c9293722f478e392c2b245a9c13823871c9513722d444889112c15108ad49a9144aa2944a2a444889112cf55a89111222444a2d56a247daf9953bc1532af10fad45a8ac1c6a3f55c87537a6f4dce351f26e434b515ca417168d11ca194de9bd2038b4668e10c22c4508f1c72574bc8511622646ee3929a5c428a81362048be82d012024fc9a0e73ef40a8010028d4c47f9f9a153a47fd4326539080cfc9fc52ca54e42744527ed4929138a9a9109fb50e964febf23f025cfd4437caf85ca3526527dd54aa3420f0909a113e6aa151a10760849079f353ca75083c2426834f9a6048e774f19e13c2a954fa017187d5051e04fa984efbf042c794ef27c4c27b9f8a173de754e61ca39315ce89cb396770ed1b849e740dc1b536a6cce21b6366f808b90a8104e49c9387c849888bb121e44c891101fe29e04901200400530a41470187f0a514a288508a07f83f4510a23d47a4454543442784f09d138084d089d13a25c4b8975a2ab04d22744e8f1c72564ba2651322646ee392925b13289d13a3b71c9552e89844c8991bb8e4a296c4c09712e25d6824413025c4b89749888c4c21e43879dc51f44102550da1b3cce28f920812aa915120e784830f409441281c4988712c250f89f012621c4b09441281c49887126250ea1d31262144989412e25c4a8943b6768479e237024ced9da11e788db89341281c4988712c248e01c0112680da0903b27644588611c73ce688b10c234469ce39a22c4308d11a71ce308933e230461d73ac220cf88a11914e253c0326cecb8083893101de0846746404144c878eecb19712c42062945177e670c718f100fedfd39133a630ca87e8a112dde9923086443e44787ee183d95b2b81ea1ebe37041e4ae8780f0fb9f73890fa658cb84c33666cbb0412f06341e19a3305cdac17730c0f1fcbe27061909291604913a2338504e590b381b88b0f9c201f2404780d44f89aef8199652dc0662444270e1fcb795e030fa15dab67a0b080b8177bef70838632324380abdf7b641c3191921a055ef3da20a0748c10c02a424840e60c639071015876ee9bd0fa1f21dc0a43a772de47c0f50d804e133af6ea1c47806d0250e1dab761e81d43a811872ee1bc0f71ec1d00843776eddc7e0c20e603e1b3b66dc1d85d06e01d091d3b6c0d43c43380d86aea1b686b1e60e40642374cdac348b20cc02e113ad6e61c86186f01507dd535e0aa2f025809840ea5ae85416612804c0c71eda82b0bd09202606b996b41205883b011095d73740c4320300078421c1b906118817c03413742da42b8bb08e0160f0fb6e01786385b009071d5b6f0ba3142c80483aeb1b885c18c16002410740da0298b908c00e0939f65e16860044007061d2b670a43042180382ee69b305217e10c01c17748d98288be08600e08b9e6c41405c04200703dceb6109e2dc2100382ce8db284e16c0fc01c14744d90270b607e00e0aba36c61385b03e007039ce35f08a2d41e80381ce6db004d1680f401c34720d58340f20ca00a0db986b80e858035003069cbb5506e2b81a801816e21a983615a0d000c1972cd6c1c0af02c00613b3584ecc177a45498880d72201ce8806e2201b48811026b3b09a4ec2b337098cd99993325d02017530a620c19666ae50cb91943166281915f2c2624181422a461cc395305e504a89823004d016937298604bf9340584d4a617e2fa4cc15936296568a290304a4bca517c2f44c81513127c5ecbc92b0504c09e9592884081292f27855ca00ef04a4bc9e15627e3bc1012e2765b4b49490624909516d2d4520189232525b0b412804c4889096b2b046c0f11f234580aa14705c4548a3dd7b44140e106216554960ef0464b48215029c518170ee1d453ca68eb0523b47493a24e3ac110ec1d04748e0e30383947089112267c47c0a72a9d92828e4c2819f9a173ec7acf21e2386708e09bf37c6f4de1bb3746e4d91b13606bcd71ad3586acd51a935069cd31a5348244489a33462244499e1c037c6f0dd1b63646c0d71ac3546a0d31a4344680cf19c334660cb194324560ab1542a45409f1387b4f608b10c25c4b89312424844889)
def ed3:ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Gf >>> (77*i))%151115727451828646838272
    let c:=ed2
    (c ((u >>> 0)%2048) <<< 0) |||
    (c ((u >>> 11)%2048) <<< 2401) |||
    (c ((u >>> 22)%2048) <<< 4802) |||
    (c ((u >>> 33)%2048) <<< 7203) |||
    (c ((u >>> 44)%2048) <<< 9604) |||
    (c ((u >>> 55)%2048) <<< 12005) |||
    (c ((u >>> 66)%2048) <<< 14406)
def Gg:=inflate 9 441 9 (nat_lit 0x1c7e3f1ffffffffff8fffe3f1fffc7e3fff8fffe3fffffc7fffffffc7ffbfdffc7ff3f9fdc4e271389c4e2713f9fcfe7f1f8fc7e7f3f8fc) (nat_lit 0x77bde130480b45dcf583c3200d076bda10d24c33dd6f27cbea050682b819abd5fb6dccea74b7dbab95e2f9b4e57439dbcdc5c3b1e6f887446210d632dccc6a7131c84b63299d74e47fc2df8cc5a998d2c09035d680d17aee3ad359998d0e17843e24fd65abcb05b4fa9932972a1653ca84ea58aa5a3028148a551a892a532b17d4ea14a1dcf881422392692461c4ea7b3fa3d16713b1e9008344a451a8a381d0f27e412191087429bce6783ea40e46e2615cb85d2f269389b26924944b27148a250279201a2e180ee3f1e8e2c8060d198f642ad010343e4135c2a06d95600832313238dfcd856008181e31b51aad6558081a322231408020686c70627dbd18401078ac7ec9672a8020c0c8f960b1548041a2a1bc8c1a2d1d4881a281e46c1a271cc501a261b44c1a2c21b101a292030c1a171a985e2ca60834262010c6a326d06844381d8c45cd80d0806035168a9b01e251a3215c220603c4624238880c0a059181207060382a16228240e0c0684828140381c0a06040200e07)
def ed4:ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Gg >>> (81*i))%2417851639229258349412352
    let c:=ed3
    (c ((u >>> 0)%512) <<< 0) |||
    (c ((u >>> 9)%512) <<< 16807) |||
    (c ((u >>> 18)%512) <<< 33614) |||
    (c ((u >>> 27)%512) <<< 50421) |||
    (c ((u >>> 36)%512) <<< 67228) |||
    (c ((u >>> 45)%512) <<< 84035) |||
    (c ((u >>> 54)%512) <<< 100842) |||
    (c ((u >>> 63)%512) <<< 117649) |||
    (c ((u >>> 72)%512) <<< 134456)
def Gh:=nat_lit 0x11093d95585d604420e40c5134811073512ca1850836a7a2a9a902cb6ec31beb0006dc8e592200001e7e181d000000
def ed5:ℕ→ℕ
  | 0=>0
  | i+1=>
    let u:=(Gh >>> (54*i))%18014398509481984
    let c:=ed4
    (c ((u >>> 0)%64) <<< 0) |||
    (c ((u >>> 6)%64) <<< 151263) |||
    (c ((u >>> 12)%64) <<< 302526) |||
    (c ((u >>> 18)%64) <<< 453789) |||
    (c ((u >>> 24)%64) <<< 605052) |||
    (c ((u >>> 30)%64) <<< 756315) |||
    (c ((u >>> 36)%64) <<< 907578) |||
    (c ((u >>> 42)%64) <<< 1058841) |||
    (c ((u >>> 48)%64) <<< 1210104)
def Gi:=nat_lit 0x1778d1
def ed6 (l:ℕ):=ed5 ((Gi >>> (3*l))%8)
def UB (l:ℕ):=[6,5,4,3,2,1,0].map (fun k=>plane 7 k (ed6 l))
def excluded:List Zc:=[
  ⟨0,0,-2,4,0,1,3⟩,
  ⟨0,0,-2,4,0,1,5⟩,
  ⟨0,0,-2,6,0,1,3⟩,
  ⟨0,0,-2,6,0,1,5⟩,
  ⟨0,1,-2,4,0,1,3⟩,
  ⟨0,1,-2,4,0,1,5⟩,
  ⟨0,1,-2,6,0,1,3⟩,
  ⟨0,1,-2,6,0,1,5⟩,
  ⟨0,2,-1,4,0,1,1⟩,
  ⟨0,2,-1,6,0,1,1⟩,
  ⟨0,2,0,0,2,1,1⟩,
  ⟨0,2,0,0,2,1,5⟩,
  ⟨0,2,0,0,4,1,1⟩,
  ⟨0,2,0,0,6,1,1⟩]
def draws:List Zc:=[
  ⟨0,0,-2,2,-2,1,3⟩,
  ⟨0,0,-2,2,-2,1,5⟩,
  ⟨0,0,-2,2,2,1,3⟩,
  ⟨0,0,-2,2,2,1,5⟩,
  ⟨0,0,-2,2,4,1,3⟩,
  ⟨0,0,-2,2,4,1,5⟩,
  ⟨0,0,-2,2,6,1,3⟩,
  ⟨0,0,-2,2,6,1,5⟩,
  ⟨0,0,2,-2,2,3,1⟩,
  ⟨0,0,2,-2,2,5,1⟩,
  ⟨0,0,2,2,2,3,1⟩,
  ⟨0,0,2,2,2,5,1⟩,
  ⟨0,0,2,4,2,3,1⟩,
  ⟨0,0,2,4,2,5,1⟩,
  ⟨0,0,2,6,2,3,1⟩,
  ⟨0,0,2,6,2,5,1⟩,
  ⟨0,1,-2,2,-2,1,3⟩,
  ⟨0,1,-2,2,-2,1,5⟩,
  ⟨0,1,-2,2,2,1,3⟩,
  ⟨0,1,-2,2,2,1,5⟩,
  ⟨0,1,-2,2,4,1,3⟩,
  ⟨0,1,-2,2,4,1,5⟩,
  ⟨0,1,-2,2,6,1,3⟩,
  ⟨0,1,-2,2,6,1,5⟩,
  ⟨0,1,2,-2,2,3,1⟩,
  ⟨0,1,2,-2,2,5,1⟩,
  ⟨0,1,2,2,2,3,1⟩,
  ⟨0,1,2,2,2,5,1⟩,
  ⟨0,1,2,4,2,3,1⟩,
  ⟨0,1,2,4,2,5,1⟩,
  ⟨0,1,2,6,2,3,1⟩,
  ⟨0,1,2,6,2,5,1⟩,
  ⟨0,2,-1,2,-2,1,1⟩,
  ⟨0,2,-1,2,2,1,1⟩,
  ⟨0,2,-1,2,4,1,1⟩,
  ⟨0,2,-1,2,6,1,1⟩,
  ⟨0,2,0,-6,6,1,1⟩,
  ⟨0,2,0,-4,4,1,1⟩,
  ⟨0,2,0,-4,6,1,1⟩,
  ⟨0,2,0,-2,2,1,1⟩,
  ⟨0,2,0,-2,4,1,1⟩,
  ⟨0,2,0,-2,6,1,1⟩,
  ⟨0,2,0,2,-2,1,1⟩,
  ⟨0,2,0,2,4,1,1⟩,
  ⟨0,2,0,2,6,1,1⟩,
  ⟨0,2,0,4,-4,1,1⟩,
  ⟨0,2,0,4,-2,1,1⟩,
  ⟨0,2,0,4,2,1,1⟩,
  ⟨0,2,0,4,4,1,1⟩,
  ⟨0,2,0,4,6,1,1⟩,
  ⟨0,2,0,6,-6,1,1⟩,
  ⟨0,2,0,6,-4,1,1⟩,
  ⟨0,2,0,6,-2,1,1⟩,
  ⟨0,2,0,6,2,1,1⟩,
  ⟨0,2,0,6,4,1,1⟩,
  ⟨0,2,0,6,6,1,1⟩,
  ⟨0,2,1,-2,2,1,1⟩,
  ⟨0,2,1,2,2,1,1⟩,
  ⟨0,2,1,4,2,1,1⟩,
  ⟨0,2,1,6,2,1,1⟩]
def depth0:=UB 0
def depth1:=UB 1
def depth2:=UB 2
def depth3:=UB 3
def depth4:=UB 4
def depth5:=UB 5
def depth6:=UB 6
def Zi (z:ℤ):List ℤ:=match z.toNat with
  | 0=>[2,4,6,12,14,16,18,20,22,24,26,28,30,51,53,55,61,63,65,67,69,71,73,75,77,79,81,104,106,112,114,116,118,120,122,124,126,128,130,155,161,163,165,167,169,171,173,175,177,179,181,204,212,214,216,218,220,222,224,226,228,263,265,267,269,271,273,275,277,279,314,316,318,320,322,324,326,328,365,367,369,371,375,416,418,420,467]
  | 1=>[2,4,10,12,14,16,18,20,22,24,26,28,30,51,53,57,61,63,65,67,69,71,73,75,77,81,102,104,110,112,114,116,118,120,122,124,126,128,130,132,153,155,161,163,165,167,169,171,173,175,177,179,210,212,214,216,218,220,222,224,226,263,265,267,269,271,275,277,314,316,318,322,365,367]
  | 2=>[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,51,53,55,57,59,61,63,65,67,69,71,73,75,77,79,81,102,104,110,112,114,116,118,120,122,124,126,153,159,161,163,165,167,169,171,179,210,212,214,216,218,220,222,259,263,265,269,310]
  | 3=>[2,4,6,8,10,12,14,16,18,20,22,24,26,51,53,55,57,59,61,63,65,67,69,71,73,75,77,102,104,106,108,110,112,114,116,118,120,124,155,161,163,165,167,169,171,173,208,212,214,216,259]
  | 4=>[2,4,6,8,10,12,14,16,18,20,22,24,26,28,51,53,55,57,59,61,63,65,67,69,71,102,104,106,110,112,114,116,120,153,155,157,163,165,208]
  | 5=>[2,4,6,8,10,12,14,16,18,22,51,53,55,59,61,63,65,102,104,106,110,112,114,153,157]
  | 6=>[2,4,6,8,10,51,53,55,59,61,102,104,106,153]
  | _=>[]
def Zo (z:ℤ):List ℕ:=match z.toNat with
  | 0=>depth0
  | 1=>depth1
  | 2=>depth2
  | 3=>depth3
  | 4=>depth4
  | 5=>depth5
  | 6=>depth6
  | _=>[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_0:([0,2,4,6,12,14,16,18]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_1:([20,22,24,26,28,30,51,53]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_2:([55,61,63,65,67,69,71,73]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_3:([75,77,79,81,104,106,112,114]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_4:([116,118,120,122,124,126,128,130]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_5:([155,161,163,165,167,169,171,173]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_6:([175,177,179,181,204,212,214,216]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_7:([218,220,222,224,226,228,263,265]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_8:([267,269,271,273,275,277,279,314]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_9:([316,318,320,322,324,326,328,365]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e0_10:([367,369,371,375,416,418,420,467]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by decide +kernel
lemma Gj:(0::Zi 0).all (Zn draws (Zl excluded Zi Zo) 0)=true:=by
  rw [show (0::Zi 0)=[0,2,4,6,12,14,16,18] ++ [20,22,24,26,28,30,51,53] ++ [55,61,63,65,67,69,71,73] ++ [75,77,79,81,104,106,112,114] ++ [116,118,120,122,124,126,128,130] ++ [155,161,163,165,167,169,171,173] ++ [175,177,179,181,204,212,214,216] ++ [218,220,222,224,226,228,263,265] ++ [267,269,271,273,275,277,279,314] ++ [316,318,320,322,324,326,328,365] ++ [367,369,371,375,416,418,420,467] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,e0_0,e0_1,e0_2,e0_3,e0_4,e0_5,e0_6,e0_7,e0_8,e0_9,e0_10]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_0:([0,2,4,10,12,14,16,18]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_1:([20,22,24,26,28,30,51,53]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_2:([57,61,63,65,67,69,71,73]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_3:([75,77,81,102,104,110,112,114]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_4:([116,118,120,122,124,126,128,130]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_5:([132,153,155,161,163,165,167,169]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_6:([171,173,175,177,179,210,212,214]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_7:([216,218,220,222,224,226,263,265]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_8:([267,269,271,275,277,314,316,318]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e1_9:([322,365,367]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by decide +kernel
lemma Gk:(0::Zi 1).all (Zn draws (Zl excluded Zi Zo) 1)=true:=by
  rw [show (0::Zi 1)=[0,2,4,10,12,14,16,18] ++ [20,22,24,26,28,30,51,53] ++ [57,61,63,65,67,69,71,73] ++ [75,77,81,102,104,110,112,114] ++ [116,118,120,122,124,126,128,130] ++ [132,153,155,161,163,165,167,169] ++ [171,173,175,177,179,210,212,214] ++ [216,218,220,222,224,226,263,265] ++ [267,269,271,275,277,314,316,318] ++ [322,365,367] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,e1_0,e1_1,e1_2,e1_3,e1_4,e1_5,e1_6,e1_7,e1_8,e1_9]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_0:([0,2,4,6,8,10,12,14]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_1:([16,18,20,22,24,26,28,30]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_2:([51,53,55,57,59,61,63,65]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_3:([67,69,71,73,75,77,79,81]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_4:([102,104,110,112,114,116,118,120]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_5:([122,124,126,153,159,161,163,165]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_6:([167,169,171,179,210,212,214,216]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e2_7:([218,220,222,259,263,265,269,310]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by decide +kernel
lemma Gl:(0::Zi 2).all (Zn draws (Zl excluded Zi Zo) 2)=true:=by
  rw [show (0::Zi 2)=[0,2,4,6,8,10,12,14] ++ [16,18,20,22,24,26,28,30] ++ [51,53,55,57,59,61,63,65] ++ [67,69,71,73,75,77,79,81] ++ [102,104,110,112,114,116,118,120] ++ [122,124,126,153,159,161,163,165] ++ [167,169,171,179,210,212,214,216] ++ [218,220,222,259,263,265,269,310] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,e2_0,e2_1,e2_2,e2_3,e2_4,e2_5,e2_6,e2_7]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e3_0:([0,2,4,6,8,10,12,14]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e3_1:([16,18,20,22,24,26,51,53]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e3_2:([55,57,59,61,63,65,67,69]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e3_3:([71,73,75,77,102,104,106,108]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e3_4:([110,112,114,116,118,120,124,155]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e3_5:([161,163,165,167,169,171,173,208]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e3_6:([212,214,216,259]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by decide +kernel
lemma Gm:(0::Zi 3).all (Zn draws (Zl excluded Zi Zo) 3)=true:=by
  rw [show (0::Zi 3)=[0,2,4,6,8,10,12,14] ++ [16,18,20,22,24,26,51,53] ++ [55,57,59,61,63,65,67,69] ++ [71,73,75,77,102,104,106,108] ++ [110,112,114,116,118,120,124,155] ++ [161,163,165,167,169,171,173,208] ++ [212,214,216,259] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,List.all_append,e3_0,e3_1,e3_2,e3_3,e3_4,e3_5,e3_6]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e4_0:([0,2,4,6,8,10,12,14]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 4)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e4_1:([16,18,20,22,24,26,28,51]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 4)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e4_2:([53,55,57,59,61,63,65,67]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 4)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e4_3:([69,71,102,104,106,110,112,114]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 4)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e4_4:([116,120,153,155,157,163,165,208]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 4)=true:=by decide +kernel
lemma Gn:(0::Zi 4).all (Zn draws (Zl excluded Zi Zo) 4)=true:=by
  rw [show (0::Zi 4)=[0,2,4,6,8,10,12,14] ++ [16,18,20,22,24,26,28,51] ++ [53,55,57,59,61,63,65,67] ++ [69,71,102,104,106,110,112,114] ++ [116,120,153,155,157,163,165,208] by decide +kernel,
    List.all_append,List.all_append,List.all_append,List.all_append,e4_0,e4_1,e4_2,e4_3,e4_4]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e5_0:([0,2,4,6,8,10,12,14]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 5)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e5_1:([16,18,22,51,53,55,59,61]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 5)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e5_2:([63,65,102,104,106,110,112,114]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 5)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e5_3:([153,157]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 5)=true:=by decide +kernel
lemma Go:(0::Zi 5).all (Zn draws (Zl excluded Zi Zo) 5)=true:=by
  rw [show (0::Zi 5)=[0,2,4,6,8,10,12,14] ++ [16,18,22,51,53,55,59,61] ++ [63,65,102,104,106,110,112,114] ++ [153,157] by decide +kernel,
    List.all_append,List.all_append,List.all_append,e5_0,e5_1,e5_2,e5_3]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e6_0:([0,2,4,6,8,10,51,53]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 6)=true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma e6_1:([55,59,61,102,104,106,153]:List ℤ).all (Zn draws (Zl excluded Zi Zo) 6)=true:=by decide +kernel
lemma Gp:(0::Zi 6).all (Zn draws (Zl excluded Zi Zo) 6)=true:=by
  rw [show (0::Zi 6)=[0,2,4,6,8,10,51,53] ++ [55,59,61,102,104,106,153] by decide +kernel,
    List.all_append,e6_0,e6_1]
  rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Gq:
    Ja (QS (edgeValue excluded Zi Zo))=true:=by
  refine Ha (stale:=draws) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  rw [show Zw 0 6 1=[0,1,2,3,4,5,6] by decide]
  have h0:=Gj
  have h1:=Gk
  have h2:=Gl
  have h3:=Gm
  have h4:=Gn
  have h5:=Go
  have h6:=Gp
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true] at h0 h1 h2 h3 h4 h5 h6 ⊢
  exact ⟨h0,h1,h2,h3,h4,h5,h6,True.intro⟩
end OMA.S_oeis_a225557.Work.Parallel
namespace OMA.S_oeis_a225557.Work.Sweep
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma initial:YW=true:=by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma repeated:repeats=true:=by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma odd:test false 17 19 6=true:=by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma even:test false 18 18 4=true:=by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma bottom:test true 19 19 18=true:=by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma narrow:test true 17 19 6=true:=by decide +kernel
lemma done:Regions:=⟨initial,repeated,odd,even,bottom,narrow⟩
end OMA.S_oeis_a225557.Work.Sweep
open OMA.S_oeis_a225557.Work OMA.S_oeis_a225557.Work.Parallel
open OMA.S_oeis_a225557.Work.Finish OMA.S_oeis_a225557.Work.Sweep
theorem OMA.disproof:¬ (type_of% @OMA.S_oeis_a225557.main):=by
  apply HA (by decide:(1:ℤ)≤8) FS Gb Gq
  intro n hn
  exact Hz hn (Fj hn done)
