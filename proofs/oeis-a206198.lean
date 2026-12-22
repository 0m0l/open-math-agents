import OMAStatements.S_oeis_a206198
namespace OMA.S_oeis_a206198
namespace PartB
inductive D4
 | d0|d1|d2|d3
 deriving DecidableEq
def D4.toNat:D4->Nat
 | .d0=>0
 | .d1=>1
 | .d2=>2
 | .d3=>3
def D4.ofFin (x:Fin 4):D4 :=
 match x.1 with
 | 0 => .d0
 | 1 => .d1
 | 2 => .d2
 | _ => .d3
def D4.toFin:D4->Fin 4
 | .d0=>0
 | .d1=>1
 | .d2=>2
 | .d3=>3
def d4EquivFin4:D4 ≃ Fin 4 where
 toFun:=D4.toFin
 invFun:=D4.ofFin
 left_inv x:=by cases x <;> rfl
 right_inv x:=by fin_cases x <;> rfl
instance:Fintype D4:=Fintype.ofEquiv (Fin 4) d4EquivFin4.symm
lemma card_D4:Fintype.card D4=4:=by
 rw [Fintype.card_congr d4EquivFin4,Fintype.card_fin]
lemma D4.toNat_ofFin (x:Fin 4):(D4.ofFin x).toNat=x.1:=by
 fin_cases x <;> rfl
inductive Cnt
 | c0|c1|c2
def step0:D4->D4->Cnt
 | .d0,.d1 | .d0,.d2 | .d0,.d3
 | .d1,.d2 | .d1,.d3 | .d2,.d3 => .c1
 | _,_ => .c0
def stepN:D4->D4->Cnt->Cnt
 | .d0,.d1,.c0 | .d0,.d2,.c0 | .d0,.d3,.c0
 | .d1,.d2,.c0 | .d1,.d3,.c0 | .d2,.d3,.c0 => .c1
 | .d0,.d1,_ | .d0,.d2,_ | .d0,.d3,_
 | .d1,.d2,_ | .d1,.d3,_ | .d2,.d3,_ => .c2
 | _,_,c=>c
def stepEnd:D4->D4->Cnt->Bool
 | .d0,.d1,.c0 | .d0,.d2,.c0 | .d0,.d3,.c0
 | .d1,.d2,.c0 | .d1,.d3,.c0 | .d2,.d3,.c0=>true
 | .d0,.d1,_ | .d0,.d2,_ | .d0,.d3,_
 | .d1,.d2,_ | .d1,.d3,_ | .d2,.d3,_ => false
 | _,_,.c1=>true
 | _,_,_=>false
def ups6 (a0 a1 a2 a3 a4 a5:D4):Bool :=
 stepEnd a5 a0 (stepN a4 a5 (stepN a3 a4 (stepN a2 a3 (stepN a1 a2 (step0 a0 a1)))))
def D4.shift1:D4->D4
 | .d0 => .d1
 | .d1 => .d2
 | .d2 => .d3
 | .d3 => .d0
def D4.posShift:D4->D4->D4
 | .d0,x=>x
 | .d1,x=>x.shift1
 | .d2,x=>x.shift1.shift1
 | .d3,x=>x.shift1.shift1.shift1
def D4.negShift:D4->D4->D4
 | .d0,x=>x
 | .d1,x=>x.shift1.shift1.shift1
 | .d2,x=>x.shift1.shift1
 | .d3,x=>x.shift1
lemma posShift_negShift (d x:D4):d.posShift (d.negShift x)=x:=by
 cases d <;> cases x <;> rfl
lemma negShift_posShift (d x:D4):d.negShift (d.posShift x)=x:=by
 cases d <;> cases x <;> rfl
lemma negShift_self (d:D4):d.negShift d = .d0:=by
 cases d <;> rfl
def Cnt.toNat:Cnt->Nat
 | .c0=>0
 | .c1=>1
 | .c2=>2
lemma step0_toNat (a b:D4) :
   (step0 a b).toNat=min 2 (if a.toNat < b.toNat then 1 else 0):=by
 cases a <;> cases b <;> rfl
lemma stepN_toNat (a b:D4) (c:Cnt) :
   (stepN a b c).toNat=min 2 (c.toNat+if a.toNat < b.toNat then 1 else 0):=by
 cases a <;> cases b <;> cases c <;> rfl
lemma stepEnd_eq (a b:D4) (c:Cnt) :
   stepEnd a b c=true<->c.toNat+(if a.toNat < b.toNat then 1 else 0)=1:=by
 cases a <;> cases b <;> cases c <;> simp [stepEnd,Cnt.toNat,D4.toNat]
lemma ups6_iff (a0 a1 a2 a3 a4 a5:D4) :
   ups6 a0 a1 a2 a3 a4 a5=true <->
     (if a0.toNat < a1.toNat then 1 else 0) +
     (if a1.toNat < a2.toNat then 1 else 0) +
     (if a2.toNat < a3.toNat then 1 else 0) +
     (if a3.toNat < a4.toNat then 1 else 0) +
     (if a4.toNat < a5.toNat then 1 else 0) +
     (if a5.toNat < a0.toNat then 1 else 0)=1:=by
 unfold ups6
 rw [stepEnd_eq]
 simp only [stepN_toNat,step0_toNat]
 omega
lemma ups_eq_sum (c:ℕ->ℕ) :
   ups c =
     (if c 0 < c 1 then 1 else 0) +
     (if c 1 < c 2 then 1 else 0) +
     (if c 2 < c 3 then 1 else 0) +
     (if c 3 < c 4 then 1 else 0) +
     (if c 4 < c 5 then 1 else 0) +
     (if c 5 < c 0 then 1 else 0):=by
 unfold ups
 have hr:Finset.range 6 = {0,1,2,3,4,5} := by decide
 rw [hr]
 simp only [Finset.filter_insert,Finset.filter_singleton]
 split_ifs <;> simp
def isD3Int:D4->Int
 | .d3=>1
 | _=>0
def ltInt (a b:D4):Int :=
 if a.toNat < b.toNat then 1 else 0
lemma ltInt_eq (a b:D4):((if a.toNat < b.toNat then 1 else 0:Nat):Int)=ltInt a b:=by
 unfold ltInt;split_ifs <;> rfl
lemma ups6_shift1_step (a b:D4) :
   ltInt a.shift1 b.shift1-ltInt a b=isD3Int a-isD3Int b:=by
 cases a <;> cases b <;> rfl
lemma ups6_shift1 (a0 a1 a2 a3 a4 a5:D4) :
   ups6 a0.shift1 a1.shift1 a2.shift1 a3.shift1 a4.shift1 a5.shift1=ups6 a0 a1 a2 a3 a4 a5:=by
 apply Bool.eq_iff_iff.mpr
 rw [ups6_iff,ups6_iff]
 have h0:=ups6_shift1_step a0 a1
 have h1:=ups6_shift1_step a1 a2
 have h2:=ups6_shift1_step a2 a3
 have h3:=ups6_shift1_step a3 a4
 have h4:=ups6_shift1_step a4 a5
 have h5:=ups6_shift1_step a5 a0
 have hz : ∀ x y:ℕ,x=y<->(x:Int)=(y:Int):=fun x y=>by omega
 simp only [hz,Nat.cast_add,ltInt_eq,Nat.cast_one]
 omega
lemma ups6_posShift (d a0 a1 a2 a3 a4 a5:D4) :
   ups6 (d.posShift a0) (d.posShift a1) (d.posShift a2)
        (d.posShift a3) (d.posShift a4) (d.posShift a5)=ups6 a0 a1 a2 a3 a4 a5:=by
 cases d <;> simp only [D4.posShift,ups6_shift1]
lemma ups6_negShift (d a0 a1 a2 a3 a4 a5:D4) :
   ups6 (d.negShift a0) (d.negShift a1) (d.negShift a2)
        (d.negShift a3) (d.negShift a4) (d.negShift a5)=ups6 a0 a1 a2 a3 a4 a5:=by
 cases d <;> simp only [D4.negShift,ups6_shift1]
lemma ups6_rot180 (a0 a1 a2 a3 a4 a5:D4) :
   ups6 a3 a4 a5 a0 a1 a2=ups6 a0 a1 a2 a3 a4 a5:=by
 apply Bool.eq_iff_iff.mpr
 rw [ups6_iff,ups6_iff]
 omega
def GoodRect {h w:ℕ} (g:Fin h->Fin w->D4):Prop :=
 (∀ i j:ℕ,(hi:i+1 < h)->(hj:j+2 < w) ->
   ups6 (g ⟨i,by omega⟩ ⟨j,by omega⟩)
        (g ⟨i,by omega⟩ ⟨j+1,by omega⟩)
        (g ⟨i,by omega⟩ ⟨j+2,by omega⟩)
        (g ⟨i+1,hi⟩ ⟨j+2,hj⟩)
        (g ⟨i+1,hi⟩ ⟨j+1,by omega⟩)
        (g ⟨i+1,hi⟩ ⟨j,by omega⟩)=true) /\
 (∀ i j:ℕ,(hi:i+2 < h)->(hj:j+1 < w) ->
   ups6 (g ⟨i,by omega⟩ ⟨j,by omega⟩)
        (g ⟨i,by omega⟩ ⟨j+1,by omega⟩)
        (g ⟨i+1,by omega⟩ ⟨j+1,hj⟩)
        (g ⟨i+2,hi⟩ ⟨j+1,hj⟩)
        (g ⟨i+2,hi⟩ ⟨j,by omega⟩)
        (g ⟨i+1,by omega⟩ ⟨j,by omega⟩)=true)
lemma good_iff_goodRect {n:ℕ} (v:Fin (n+1)->Fin (n+1)->Fin 4) :
   Good v<->GoodRect (fun i j=>D4.ofFin (v i j)):=by
 constructor
 · intro hv
   constructor
   · intro i j hi hj
     have h:=(hv i (by omega) j (by omega)).1 (by omega) (by omega)
     rw [ups_eq_sum] at h
     rw [ups6_iff]
     simpa [cyc23,ent,D4.toNat_ofFin,show i < n+1 by omega,show i+1 < n+1 by omega,
       show j < n+1 by omega,show j+1 < n+1 by omega,show j+2 < n+1 by omega] using h
   · intro i j hi hj
     have h:=(hv i (by omega) j (by omega)).2 (by omega) (by omega)
     rw [ups_eq_sum] at h
     rw [ups6_iff]
     simpa [cyc32,ent,D4.toNat_ofFin,show i < n+1 by omega,show i+1 < n+1 by omega,
       show i+2 < n+1 by omega,show j < n+1 by omega,show j+1 < n+1 by omega] using h
 · intro ⟨h23,h32⟩ i hi j hj
   constructor
   · intro hi1 hj2
     have h:=h23 i j (by omega) (by omega)
     rw [ups6_iff] at h
     rw [ups_eq_sum]
     simpa [cyc23,ent,D4.toNat_ofFin,show i < n+1 by omega,show i+1 < n+1 by omega,
       show j < n+1 by omega,show j+1 < n+1 by omega,show j+2 < n+1 by omega] using h
   · intro hi2 hj1
     have h:=h32 i j (by omega) (by omega)
     rw [ups6_iff] at h
     rw [ups_eq_sum]
     simpa [cyc32,ent,D4.toNat_ofFin,show i < n+1 by omega,show i+1 < n+1 by omega,
       show i+2 < n+1 by omega,show j < n+1 by omega,show j+1 < n+1 by omega] using h
open Classical in
lemma a_eq_card_goodRect (n:ℕ) :
   a n=Fintype.card { g:Fin (n+1)->Fin (n+1)->D4 // GoodRect g } := by
 unfold a
 rw [← Fintype.card_subtype]
 let e:(Fin (n+1)->Fin (n+1)->D4) ≃ (Fin (n+1)->Fin (n+1)->Fin 4) :=
   { toFun:=fun g i j=>(g i j).toFin
     invFun:=fun v i j=>D4.ofFin (v i j)
     left_inv:=fun g=>by funext i j;exact d4EquivFin4.left_inv (g i j)
     right_inv:=fun v=>by funext i j;exact d4EquivFin4.right_inv (v i j) }
 symm
 refine Fintype.card_congr (Equiv.subtypeEquiv (p:=GoodRect) (q:=Good (n:=n)) e ?_)
 intro g
 change GoodRect g<->Good (fun i j=>(g i j).toFin)
 rw [good_iff_goodRect]
 have hfun:(fun i j=>D4.ofFin (g i j).toFin)=g:=by
   ext i j
   exact d4EquivFin4.left_inv (g i j)
 rw [hfun]
lemma goodRect_posShift {h w:ℕ} (d:D4) (g:Fin h->Fin w->D4) :
   GoodRect (fun i j=>d.posShift (g i j))<->GoodRect g:=by
 simp only [GoodRect,ups6_posShift]
lemma goodRect_negShift {h w:ℕ} (d:D4) (g:Fin h->Fin w->D4) :
   GoodRect (fun i j=>d.negShift (g i j))<->GoodRect g:=by
 simp only [GoodRect,ups6_negShift]
open Classical in
lemma card_goodRect_shift {h w:ℕ} (r0:Fin h) (c0:Fin w) :
   Fintype.card { g:Fin h->Fin w->D4 // GoodRect g } =
     4 * Fintype.card { g:Fin h->Fin w->D4 // GoodRect g/\g r0 c0 = .d0 } := by
 have e:(D4 × { g:Fin h->Fin w->D4 // GoodRect g/\g r0 c0 = .d0 }) ≃
     { g:Fin h->Fin w->D4 // GoodRect g } :=
   { toFun:=fun ⟨d,⟨g,hg,_⟩⟩=>⟨fun i j=>d.posShift (g i j),(goodRect_posShift d g).mpr hg⟩
     invFun:=fun ⟨g,hg⟩ =>
       ⟨g r0 c0,⟨fun i j=>(g r0 c0).negShift (g i j),(goodRect_negShift (g r0 c0) g).mpr hg,
         negShift_self (g r0 c0)⟩⟩
     left_inv:=fun ⟨d,⟨g,hg,h0⟩⟩=>by
       apply Prod.ext
       · change d.posShift (g r0 c0)=d
         rw [h0]
         cases d <;> rfl
       · apply Subtype.ext
         funext i j
         change (d.posShift (g r0 c0)).negShift (d.posShift (g i j))=g i j
         rw [h0]
         have hd:d.posShift .d0=d:=by cases d <;> rfl
         rw [hd,negShift_posShift]
     right_inv:=fun ⟨g,hg⟩=>by
       apply Subtype.ext
       funext i j
       exact posShift_negShift (g r0 c0) (g i j) }
 rw [← Fintype.card_congr e,Fintype.card_prod,card_D4]
def rot180Rect {h w:ℕ} (g:Fin h->Fin w->D4):Fin h->Fin w->D4 :=
 fun i j=>g ⟨h-1-i.1,by omega⟩ ⟨w-1-j.1,by omega⟩
lemma rot180Rect_invol {h w:ℕ} (g:Fin h->Fin w->D4) :
   rot180Rect (rot180Rect g)=g:=by
 ext i j
 simp only [rot180Rect]
 congr 1 <;> ext <;> dsimp <;> omega
lemma goodRect_rot180_imp {h w:ℕ} (g:Fin h->Fin w->D4) (hg:GoodRect g) :
   GoodRect (rot180Rect g):=by
 constructor
 · intro i j hi hj
   have h:=hg.1 (h-2-i) (w-3-j) (by omega) (by omega)
   rw [← ups6_rot180] at h
   convert h using 2 <;> simp only [rot180Rect] <;> congr 1 <;> ext <;> dsimp <;> omega
 · intro i j hi hj
   have h:=hg.2 (h-3-i) (w-2-j) (by omega) (by omega)
   rw [← ups6_rot180] at h
   convert h using 2 <;> simp only [rot180Rect] <;> congr 1 <;> ext <;> dsimp <;> omega
lemma goodRect_rot180 {h w:ℕ} (g:Fin h->Fin w->D4) :
   GoodRect (rot180Rect g)<->GoodRect g :=
 ⟨fun h=>by rw [← rot180Rect_invol g];exact goodRect_rot180_imp _ h,goodRect_rot180_imp g⟩
def rows3 {w:ℕ} (r0 r1 r2:Fin w->D4) (i:Fin 3):Fin w->D4 :=
 match i.1 with
 | 0=>r0
 | 1=>r1
 | _=>r2
def rows4 {w:ℕ} (r0 r1 r2 r3:Fin w->D4) (i:Fin 4):Fin w->D4 :=
 match i.1 with
 | 0=>r0
 | 1=>r1
 | 2=>r2
 | _=>r3
@[simp] lemma rows3_0 {w:ℕ} (r0 r1 r2:Fin w->D4):rows3 r0 r1 r2 0=r0:=rfl
@[simp] lemma rows3_1 {w:ℕ} (r0 r1 r2:Fin w->D4):rows3 r0 r1 r2 1=r1:=rfl
@[simp] lemma rows3_2 {w:ℕ} (r0 r1 r2:Fin w->D4):rows3 r0 r1 r2 2=r2:=rfl
@[simp] lemma rows3_mk0 {w:ℕ} (r0 r1 r2:Fin w->D4) (h:0 < 3):rows3 r0 r1 r2 ⟨0,h⟩=r0:=rfl
@[simp] lemma rows3_mk1 {w:ℕ} (r0 r1 r2:Fin w->D4) (h:1 < 3):rows3 r0 r1 r2 ⟨1,h⟩=r1:=rfl
@[simp] lemma rows3_mk2 {w:ℕ} (r0 r1 r2:Fin w->D4) (h:2 < 3):rows3 r0 r1 r2 ⟨2,h⟩=r2:=rfl
@[simp] lemma rows3_mk01 {w:ℕ} (r0 r1 r2:Fin w->D4) (h:0+1 < 3):rows3 r0 r1 r2 ⟨0+1,h⟩=r1:=rfl
@[simp] lemma rows3_mk11 {w:ℕ} (r0 r1 r2:Fin w->D4) (h:1+1 < 3):rows3 r0 r1 r2 ⟨1+1,h⟩=r2:=rfl
lemma goodRect_split {m:ℕ} (hm:3 ≤ m) (g:Fin m->Fin m->D4) :
   GoodRect g <-> ∀ i:Fin (m-2),GoodRect (rows3 (g ⟨i.1,by omega⟩) (g ⟨i.1+1,by omega⟩) (g ⟨i.1+2,by omega⟩)):=by
 constructor
 · intro ⟨h23,h32⟩ i
   constructor
   · intro r j hr hj
     rcases (show r=0\/r=1 by omega) with rfl|rfl
     · convert h23 i.1 j (by omega) hj using 2 <;> simp only [rows3,Fin.val_mk]
     · convert h23 (i.1+1) j (by omega) hj using 2 <;> simp only [rows3,Fin.val_mk]
   · intro r j hr hj
     have:r=0:=by omega
     subst this
     convert h32 i.1 j (by omega) hj using 2 <;> simp only [rows3,Fin.val_mk]
 · intro hall
   constructor
   · intro i j hi hj
     by_cases hi2:i+2 < m
     · convert (hall ⟨i,by omega⟩).1 0 j (by omega) hj using 2 <;> simp only [rows3,Fin.val_mk]
     · have him:i=m-2:=by omega
       subst him
       convert (hall ⟨m-3,by omega⟩).1 1 j (by omega) hj using 2 <;>
         simp only [rows3,Fin.val_mk] <;> congr 1 <;> ext <;> dsimp <;> omega
   · intro i j hi hj
     convert (hall ⟨i,by omega⟩).2 0 j (by omega) hj using 2 <;> simp only [rows3,Fin.val_mk]
def Good3 {w:ℕ} (ra rb rc:Fin w->D4):Prop :=
 GoodRect (rows3 ra rb rc)
lemma good3_2 (ra rb rc:Fin 2->D4) :
   Good3 ra rb rc<->ups6 (ra 0) (ra 1) (rb 1) (rc 1) (rc 0) (rb 0)=true:=by
 constructor
 · intro ⟨_,h32⟩
   convert h32 0 0 (by omega) (by omega) using 2 <;> simp only [rows3,Fin.val_mk] <;> rfl
 · intro h
   constructor
   · intro i j hi hj;omega
   · intro i j hi hj
     have:i=0:=by omega
     have:j=0:=by omega
     subst_vars
     convert h using 2 <;> simp only [rows3,Fin.val_mk] <;> rfl
lemma good3_succ {k:ℕ} (hk:2 ≤ k) (ra rb rc:Fin (k+1)->D4) :
   Good3 ra rb rc <->
     Good3 (fun j:Fin k=>ra ⟨j.1,by omega⟩)
           (fun j:Fin k=>rb ⟨j.1,by omega⟩)
           (fun j:Fin k=>rc ⟨j.1,by omega⟩) /\
     ups6 (ra ⟨k-2,by omega⟩) (ra ⟨k-1,by omega⟩) (ra ⟨k,by omega⟩)
          (rb ⟨k,by omega⟩) (rb ⟨k-1,by omega⟩) (rb ⟨k-2,by omega⟩)=true /\
     ups6 (rb ⟨k-2,by omega⟩) (rb ⟨k-1,by omega⟩) (rb ⟨k,by omega⟩)
          (rc ⟨k,by omega⟩) (rc ⟨k-1,by omega⟩) (rc ⟨k-2,by omega⟩)=true /\
     ups6 (ra ⟨k-1,by omega⟩) (ra ⟨k,by omega⟩) (rb ⟨k,by omega⟩)
          (rc ⟨k,by omega⟩) (rc ⟨k-1,by omega⟩) (rb ⟨k-1,by omega⟩)=true:=by
 constructor
 · intro ⟨h23,h32⟩
   refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
   · intro i j hi hj
     rcases (show i=0\/i=1 by omega) with rfl|rfl
     · convert h23 0 j (by omega) (by omega) using 2 <;> simp only [rows3,Fin.val_mk]
     · convert h23 1 j (by omega) (by omega) using 2 <;> simp only [rows3,Fin.val_mk]
   · intro i j hi hj
     have:i=0:=by omega
     subst this
     convert h32 0 j (by omega) (by omega) using 2 <;> simp only [rows3,Fin.val_mk]
   · convert h23 0 (k-2) (by omega) (by omega) using 2 <;>
       simp only [rows3,Fin.val_mk] <;> congr 1 <;> ext <;> dsimp <;> omega
   · convert h23 1 (k-2) (by omega) (by omega) using 2 <;>
       simp only [rows3,Fin.val_mk] <;> congr 1 <;> ext <;> dsimp <;> omega
   · convert h32 0 (k-1) (by omega) (by omega) using 2 <;>
       simp only [rows3,Fin.val_mk] <;> congr 1 <;> ext <;> dsimp <;> omega
 · intro ⟨⟨h23,h32⟩,hb1,hb2,hc⟩
   constructor
   · intro i j hi hj
     by_cases hjk:j+2 < k
     · rcases (show i=0\/i=1 by omega) with rfl|rfl
       · convert h23 0 j (by omega) hjk using 2 <;> simp only [rows3,Fin.val_mk]
       · convert h23 1 j (by omega) hjk using 2 <;> simp only [rows3,Fin.val_mk]
     · have hjv:j=k-2:=by omega
       subst hjv
       rcases (show i=0\/i=1 by omega) with rfl|rfl
       · convert hb1 using 2 <;> simp only [rows3,Fin.val_mk] <;> congr 1 <;> ext <;> dsimp <;> omega
       · convert hb2 using 2 <;> simp only [rows3,Fin.val_mk] <;> congr 1 <;> ext <;> dsimp <;> omega
   · intro i j hi hj
     have hiv:i=0:=by omega
     subst hiv
     by_cases hjk:j+1 < k
     · convert h32 0 j hi hjk using 2 <;> simp only [rows3,Fin.val_mk]
     · have hjv:j=k-1:=by omega
       subst hjv
       convert hc using 2 <;> simp only [rows3,Fin.val_mk] <;> congr 1 <;> ext <;> dsimp <;> omega
def foldD4 {α:Type} (f:D4->α->α) (acc:α):α :=
 f .d3 (f .d2 (f .d1 (f .d0 acc)))
inductive Trie4 (α:Type)
 | empty
 | leaf (v:α)
 | node (c0 c1 c2 c3:Trie4 α)
def Trie4.get1 {α:Type} (d:D4):Trie4 α->Trie4 α
 | .node c0 c1 c2 c3=>match d with | .d0=>c0 | .d1=>c1 | .d2=>c2 | .d3=>c3
 | _ => .empty
def Trie4.getLeaf {α:Type} (defv:α):Trie4 α->α
 | .leaf v=>v|_=>defv
def Trie4.s1 {α:Type} (d:D4) (sub:Trie4 α):Trie4 α :=
 match d with
 | .d0 => .node sub .empty .empty .empty
 | .d1 => .node .empty sub .empty .empty
 | .d2 => .node .empty .empty sub .empty
 | .d3 => .node .empty .empty .empty sub
def Trie4.mkNode {α:Type} (c0 c1 c2 c3:Trie4 α):Trie4 α :=
 match c0,c1,c2,c3 with
 | .empty,.empty,.empty,.empty => .empty
 | _,_,_,_ => .node c0 c1 c2 c3
def Trie4.merge {α:Type} (f:α->α->α):Trie4 α->Trie4 α->Trie4 α
 | .empty,t=>t
 | t,.empty=>t
 | .leaf a,.leaf b => .leaf (f a b)
 | .node a0 a1 a2 a3,.node b0 b1 b2 b3 =>
   .node (Trie4.merge f a0 b0) (Trie4.merge f a1 b1) (Trie4.merge f a2 b2) (Trie4.merge f a3 b3)
 | a,_=>a
def mk1 {α:Type} (f:D4->α):Trie4 α := .node (.leaf (f .d0)) (.leaf (f .d1)) (.leaf (f .d2)) (.leaf (f .d3))
def mk2 {α:Type} (f:D4->D4->α):Trie4 α := .node (mk1 (f .d0)) (mk1 (f .d1)) (mk1 (f .d2)) (mk1 (f .d3))
def mk3 {α:Type} (f:D4->D4->D4->α):Trie4 α := .node (mk2 (f .d0)) (mk2 (f .d1)) (mk2 (f .d2)) (mk2 (f .d3))
def mk4 {α:Type} (f:D4->D4->D4->D4->α):Trie4 α := .node (mk3 (f .d0)) (mk3 (f .d1)) (mk3 (f .d2)) (mk3 (f .d3))
def mk5 {α:Type} (f:D4->D4->D4->D4->D4->α):Trie4 α := .node (mk4 (f .d0)) (mk4 (f .d1)) (mk4 (f .d2)) (mk4 (f .d3))
def mk1S {α:Type} (f:D4->Trie4 α):Trie4 α :=
 Trie4.mkNode (f .d0) (f .d1) (f .d2) (f .d3)
def tblAB:Trie4 (List (D4 × D4)) :=
 mk4 fun a0 a1 b0 b1 =>
   foldD4 (fun a2 acc=>foldD4 (fun b2 acc =>
     match ups6 a0 a1 a2 b2 b1 b0 with|true=>(a2,b2) :: acc|false=>acc) acc) []
def tblBC:Trie4 (List D4) :=
 mk5 fun b0 b1 c0 c1 b2 =>
   foldD4 (fun c2 acc =>
     match ups6 b0 b1 b2 c2 c1 c0 with|true=>c2 :: acc|false=>acc) []
def tbl32Start:Trie4 (List (D4 × D4)) :=
 mk4 fun a0 a1 b0 b1 =>
   foldD4 (fun c0 acc=>foldD4 (fun c1 acc =>
     match ups6 a0 a1 b1 c1 c0 b0 with|true=>(c0,c1) :: acc|false=>acc) acc) []
def getAB (a0 a1 b0 b1:D4):List (D4 × D4) :=
 ((((tblAB.get1 a0).get1 a1).get1 b0).get1 b1).getLeaf []
def getBC (b0 b1 c0 c1 b2:D4):List D4 :=
 (((((tblBC.get1 b0).get1 b1).get1 c0).get1 c1).get1 b2).getLeaf []
def get32Start (a0 a1 b0 b1:D4):List (D4 × D4) :=
 ((((tbl32Start.get1 a0).get1 a1).get1 b0).get1 b1).getLeaf []
def addBC (bk ck a1 ak:D4) (v:Nat) (t:Trie4 (Trie4 Nat)):Trie4 (Trie4 Nat) :=
 Trie4.merge (Trie4.merge Nat.add) t (.s1 bk (.s1 ck (.leaf (.s1 a1 (.s1 ak (.leaf v))))))
def foldA2 {β:Type} (f:D4->D4->Nat->β->β) (t:Trie4 Nat) (acc:β):β :=
 let go1 (a0:D4) (s:Trie4 Nat) (acc:β):β :=
   match s with
   | .empty=>acc
   | .node c0 c1 c2 c3 =>
     let g (a1:D4) (x:Trie4 Nat) (acc:β):β :=
       match x with | .leaf 0=>acc | .leaf v=>f a0 a1 v acc|_=>acc
     g .d3 c3 (g .d2 c2 (g .d1 c1 (g .d0 c0 acc)))
   | _=>acc
 match t with
 | .node s0 s1 s2 s3=>go1 .d3 s3 (go1 .d2 s2 (go1 .d1 s1 (go1 .d0 s0 acc)))
 | _=>acc
def extLeaf (fixC:Bool) (b0 c0 b1 c1:D4) (tA:Trie4 Nat):Trie4 (Trie4 Nat) :=
 foldA2 (fun a0 a1 cnt acc =>
   (getAB a0 a1 b0 b1).foldl (fun acc (ak,bk) =>
     (getBC b0 b1 c0 c1 bk).foldl (fun acc ck =>
       match fixC,ck with
       | true,.d1|true,.d2|true,.d3=>acc
       | _,_ =>
         match ups6 a1 ak bk ck c1 b1 with
         | false=>acc
         | true=>addBC bk ck a1 ak cnt acc
     ) acc
   ) acc
 ) tA .empty
def stepCols (fixC:Bool):Nat->D4->D4->D4->D4->Trie4 (Trie4 Nat)->Trie4 (Trie4 Nat)
 | 0,b0,c0,b1,c1,.leaf tA=>extLeaf fixC b0 c0 b1 c1 tA
 | colRem+1,_,_,b1,c1,.node sb0 sb1 sb2 sb3 =>
   let doB (bNew:D4):Trie4 (Trie4 Nat)->Trie4 (Trie4 Nat)
     | .node sc0 sc1 sc2 sc3 =>
       Trie4.mkNode
         (stepCols fixC colRem b1 c1 bNew .d0 sc0)
         (stepCols fixC colRem b1 c1 bNew .d1 sc1)
         (stepCols fixC colRem b1 c1 bNew .d2 sc2)
         (stepCols fixC colRem b1 c1 bNew .d3 sc3)
     | _ => .empty
   Trie4.mkNode (doB .d0 sb0) (doB .d1 sb1) (doB .d2 sb2) (doB .d3 sb3)
 | _,_,_,_,_,_ => .empty
def initK2:Trie4 (Trie4 Nat) :=
 mk1S fun b0=>mk1S fun c0=>mk1S fun b1=>mk1S fun c1 =>
   let tA:=mk1S fun a0=>mk1S fun a1 =>
     match ups6 a0 a1 b1 c1 c0 b0 with|true => .leaf 1|false => .empty
   match tA with | .empty => .empty|_ => .leaf tA
def stepK (fixC:Bool) (k:Nat) (st:Trie4 (Trie4 Nat)):Trie4 (Trie4 Nat) :=
 stepCols fixC k .d0 .d0 .d0 .d0 st
def sumA2:Trie4 Nat->Nat
 | .empty=>0
 | .leaf n=>n
 | .node c0 c1 c2 c3=>sumA2 c0+sumA2 c1+sumA2 c2+sumA2 c3
def sumState:Trie4 (Trie4 Nat)->Nat
 | .empty=>0
 | .leaf tA=>sumA2 tA
 | .node c0 c1 c2 c3=>sumState c0+sumState c1+sumState c2+sumState c3
def collapseState:Trie4 (Trie4 Nat)->Trie4 Nat
 | .empty => .empty
 | .leaf tA=>match sumA2 tA with|0 => .empty|v => .leaf v
 | .node c0 c1 c2 c3=>Trie4.mkNode (collapseState c0) (collapseState c1) (collapseState c2) (collapseState c3)
def getPairRev4 (t:Trie4 Nat) (b0 b1 b2 b3 c0 c1 c2 c3:D4):Nat :=
 ((((((((t.get1 b3).get1 c3).get1 b2).get1 c2).get1 b1).get1 c1).get1 b0).get1 c0).getLeaf 0
def getPairRev5 (t:Trie4 Nat) (b0 b1 b2 b3 b4 c0 c1 c2 c3 c4:D4):Nat :=
 ((((((((((t.get1 b4).get1 c4).get1 b3).get1 c3).get1 b2).get1 c2).get1 b1).get1 c1).get1 b0).get1 c0).getLeaf 0
def getPair6 (t:Trie4 Nat) (b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5:D4):Nat :=
 ((((((((((((t.get1 b0).get1 c0).get1 b1).get1 c1).get1 b2).get1 c2).get1 b3).get1 c3).get1 b4).get1 c4).get1 b5).get1 c5).getLeaf 0
def sumTrieWithPath:Nat->List D4->(List D4->Nat->Nat)->Trie4 Nat->Nat
 | 0,path,f,.leaf v=>f path.reverse v
 | k+1,path,f,.node s0 s1 s2 s3 =>
   sumTrieWithPath k (.d0 :: path) f s0 +
   sumTrieWithPath k (.d1 :: path) f s1 +
   sumTrieWithPath k (.d2 :: path) f s2 +
   sumTrieWithPath k (.d3 :: path) f s3
 | _,_,_,_=>0
def sumList {α:Type} (xs:List α) (f:α->Nat):Nat :=
 match xs with|[]=>0|x :: rest=>f x+sumList rest f
def singletonInterleaved6 (c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5:D4) (v:Nat):Trie4 Nat :=
 .s1 c0 (.s1 e0 (.s1 c1 (.s1 e1 (.s1 c2 (.s1 e2 (.s1 c3 (.s1 e3 (.s1 c4 (.s1 e4 (.s1 c5 (.s1 e5 (.leaf v))))))))))))
def mapMergePath:Nat->List D4->(List D4->Nat->Trie4 Nat)->Trie4 Nat->Trie4 Nat
 | 0,path,f,.leaf v=>f path.reverse v
 | k+1,path,f,.node s0 s1 s2 s3 =>
   let t0:=mapMergePath k (.d0 :: path) f s0
   let t1:=mapMergePath k (.d1 :: path) f s1
   let t2:=mapMergePath k (.d2 :: path) f s2
   let t3:=mapMergePath k (.d3 :: path) f s3
   Trie4.merge Nat.add (Trie4.merge Nat.add t0 t1) (Trie4.merge Nat.add t2 t3)
 | _,_,_,_ => .empty
def st3:Trie4 (Trie4 Nat):=stepK true 2 initK2
def solve3:Nat:=4 * sumState st3
def st4:Trie4 (Trie4 Nat):=stepK false 3 st3
def top4:Trie4 Nat:=collapseState st4
def solve4:Nat :=
 4 * sumTrieWithPath 8 [] (fun p lv =>
   match p with
   | [b0,c0,b1,c1,b2,c2,b3,c3] =>
     let rv:=getPairRev4 top4
       (b1.negShift c0) (b1.negShift c1) (b1.negShift c2) (b1.negShift c3)
       (b1.negShift b0) (b1.negShift b1) (b1.negShift b2) (b1.negShift b3)
     lv * rv
   | _=>0) top4
def st5:Trie4 (Trie4 Nat):=stepK false 4 st4
def top5:Trie4 Nat:=collapseState st5
def solve5Leaf (b0 c0 b1 c1 b2 c2 b3 c3 b4 c4:D4) (t:Nat):Nat :=
 t * sumList (get32Start b0 b1 c0 c1) fun (e0,e1) =>
   sumList (getBC c0 c1 e0 e1 c2) fun e2 =>
     match ups6 b1 b2 c2 e2 e1 c1 with
     | false=>0
     | true=>sumList (getBC c1 c2 e1 e2 c3) fun e3 =>
       match ups6 b2 b3 c3 e3 e2 c2 with
       | false=>0
       | true=>sumList (getBC c2 c3 e2 e3 c4) fun e4 =>
         match ups6 b3 b4 c4 e4 e3 c3 with
         | false=>0
         | true=>getPairRev5 top5 e0 e1 e2 e3 e4 c0 c1 c2 c3 c4
def solve5:Nat :=
 4 * sumTrieWithPath 10 [] (fun p t =>
   match p with
   | [b0,c0,b1,c1,b2,c2,b3,c3,b4,c4]=>solve5Leaf b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 t
   | _=>0) top5
def st6:Trie4 (Trie4 Nat):=stepK false 5 st5
def top6:Trie4 Nat:=collapseState st6
def extLeft6 (p:List D4) (t:Nat):Trie4 Nat :=
 match p with
 | [b0,c0,b1,c1,b2,c2,b3,c3,b4,c4,b5,c5] =>
   (get32Start b0 b1 c0 c1).foldl (fun acc (e0,e1) =>
     (getBC c0 c1 e0 e1 c2).foldl (fun acc e2 =>
       match ups6 b1 b2 c2 e2 e1 c1 with
       | false=>acc
       | true=>(getBC c1 c2 e1 e2 c3).foldl (fun acc e3 =>
         match ups6 b2 b3 c3 e3 e2 c2 with
         | false=>acc
         | true=>(getBC c2 c3 e2 e3 c4).foldl (fun acc e4 =>
           match ups6 b3 b4 c4 e4 e3 c3 with
           | false=>acc
           | true=>(getBC c3 c4 e3 e4 c5).foldl (fun acc e5 =>
             match ups6 b4 b5 c5 e5 e4 c4 with
             | false=>acc
             | true=>Trie4.merge Nat.add acc (singletonInterleaved6 c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5 t)
           ) acc
         ) acc
       ) acc
     ) acc
   ) .empty
 | _ => .empty
def leftT6:Trie4 Nat:=mapMergePath 12 [] extLeft6 top6
def solve6:Nat :=
 4 * sumTrieWithPath 12 [] (fun p lv =>
   match p with
   | [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] =>
     let rv:=getPair6 leftT6
       (e3.negShift e5) (e3.negShift e4) (e3.negShift e3) (e3.negShift e2) (e3.negShift e1) (e3.negShift e0)
       (e3.negShift c5) (e3.negShift c4) (e3.negShift c3) (e3.negShift c2) (e3.negShift c1) (e3.negShift c0)
     lv * rv
   | _=>0) leftT6
theorem solve3_val:solve3=1060:=by rfl
theorem solve4_val:solve4=5136:=by rfl
theorem solve5_val:solve5=32920:=by rfl
inductive AtDepth {α:Type} : ℕ->Trie4 α->Prop
 | empty (k:ℕ):AtDepth k .empty
 | leaf (v:α):AtDepth 0 (.leaf v)
 | node (k:ℕ) (c0 c1 c2 c3:Trie4 α) :
     AtDepth k c0->AtDepth k c1->AtDepth k c2->AtDepth k c3 ->
     AtDepth (k+1) (.node c0 c1 c2 c3)
def pickD4 {α:Type} (d:D4) (c0 c1 c2 c3:α):α :=
 match d with
 | .d0=>c0
 | .d1=>c1
 | .d2=>c2
 | .d3=>c3
def getNat:Trie4 ℕ->List D4->ℕ
 | .leaf v,[]=>v
 | .node c0 c1 c2 c3,d :: ds=>getNat (pickD4 d c0 c1 c2 c3) ds
 | _,_=>0
def getLeafTrie {α:Type} : Trie4 (Trie4 α)->List D4->Trie4 α
 | .leaf tA,[]=>tA
 | .node c0 c1 c2 c3,d :: ds=>getLeafTrie (pickD4 d c0 c1 c2 c3) ds
 | _,_ => .empty
def getState (st:Trie4 (Trie4 ℕ)) (p:List D4) (a0 a1:D4):ℕ :=
 getNat (getLeafTrie st p) [a0,a1]
def AtDepthS (k:ℕ) (st:Trie4 (Trie4 ℕ)):Prop :=
 AtDepth k st/\(∀ p:List D4,AtDepth 2 (getLeafTrie st p))
lemma getNat_mkNode (c0 c1 c2 c3:Trie4 ℕ) (d:D4) (ds:List D4) :
   getNat (Trie4.mkNode c0 c1 c2 c3) (d :: ds) =
     getNat (pickD4 d c0 c1 c2 c3) ds:=by
 unfold Trie4.mkNode
 split
 · subst_vars;cases d <;> cases ds <;> rfl
 · rfl
lemma getLeafTrie_mkNode {α:Type} (c0 c1 c2 c3:Trie4 (Trie4 α)) (d:D4) (ds:List D4) :
   getLeafTrie (Trie4.mkNode c0 c1 c2 c3) (d :: ds) =
     getLeafTrie (pickD4 d c0 c1 c2 c3) ds:=by
 unfold Trie4.mkNode
 split
 · subst_vars;cases d <;> cases ds <;> rfl
 · rfl
lemma getNat_s1 (d d':D4) (sub:Trie4 ℕ) (ds:List D4) :
   getNat (Trie4.s1 d sub) (d' :: ds)=if d=d' then getNat sub ds else 0:=by
 cases d <;> cases d' <;> cases ds <;> simp [Trie4.s1,getNat,pickD4]
lemma getLeafTrie_s1_nil {α:Type} (d:D4) (sub:Trie4 (Trie4 α)) :
   getLeafTrie (Trie4.s1 d sub) [] = .empty:=by
 cases d <;> rfl
lemma getLeafTrie_s1 {α:Type} (d d':D4) (sub:Trie4 (Trie4 α)) (ds:List D4) :
   getLeafTrie (Trie4.s1 d sub) (d' :: ds)=if d=d' then getLeafTrie sub ds else .empty:=by
 cases d <;> cases d' <;> cases ds <;> simp [Trie4.s1,getLeafTrie,pickD4]
lemma atDepth_mkNode {α:Type} {k:ℕ} {c0 c1 c2 c3:Trie4 α}
   (h0:AtDepth k c0) (h1:AtDepth k c1) (h2:AtDepth k c2) (h3:AtDepth k c3) :
   AtDepth (k+1) (Trie4.mkNode c0 c1 c2 c3):=by
 unfold Trie4.mkNode
 split
 · exact AtDepth.empty _
 · exact AtDepth.node k c0 c1 c2 c3 h0 h1 h2 h3
lemma atDepth_s1 {α:Type} {k:ℕ} (d:D4) {sub:Trie4 α} (h:AtDepth k sub) :
   AtDepth (k+1) (Trie4.s1 d sub):=by
 cases d <;> exact AtDepth.node k _ _ _ _ (by first|exact h|exact AtDepth.empty k)
   (by first|exact h|exact AtDepth.empty k)
   (by first|exact h|exact AtDepth.empty k)
   (by first|exact h|exact AtDepth.empty k)
lemma atDepth_merge {α:Type} {k:ℕ} (f:α->α->α) {t1 t2:Trie4 α}
   (h1:AtDepth k t1) (h2:AtDepth k t2):AtDepth k (Trie4.merge f t1 t2):=by
 induction h1 generalizing t2 with
 | empty k=>exact h2
 | leaf a =>
   cases h2 with
   | empty=>exact AtDepth.leaf a
   | leaf b=>exact AtDepth.leaf (f a b)
 | node k a0 a1 a2 a3 ha0 ha1 ha2 ha3 ih0 ih1 ih2 ih3 =>
   cases h2 with
   | empty=>exact AtDepth.node k a0 a1 a2 a3 ha0 ha1 ha2 ha3
   | node _ b0 b1 b2 b3 hb0 hb1 hb2 hb3 =>
     exact AtDepth.node k _ _ _ _ (ih0 hb0) (ih1 hb1) (ih2 hb2) (ih3 hb3)
lemma getNat_merge {k:ℕ} {t1 t2:Trie4 ℕ} (h1:AtDepth k t1) (h2:AtDepth k t2)
   (p:List D4) (hp:p.length=k) :
   getNat (Trie4.merge Nat.add t1 t2) p=getNat t1 p+getNat t2 p:=by
 induction h1 generalizing t2 p with
 | empty k=>simp [Trie4.merge,getNat]
 | leaf a =>
   cases p with
   | nil =>
     cases h2 with
     | empty=>simp [Trie4.merge,getNat]
     | leaf b=>simp [Trie4.merge,getNat]
   | cons=>simp at hp
 | node k a0 a1 a2 a3 ha0 ha1 ha2 ha3 ih0 ih1 ih2 ih3 =>
   cases h2 with
   | empty=>simp [Trie4.merge,getNat]
   | node _ b0 b1 b2 b3 hb0 hb1 hb2 hb3 =>
     cases p with
     | nil=>simp at hp
     | cons d ds =>
       simp only [List.length_cons,Nat.succ.injEq] at hp
       cases d <;> simp only [Trie4.merge,getNat,pickD4]
       · exact ih0 hb0 ds hp
       · exact ih1 hb1 ds hp
       · exact ih2 hb2 ds hp
       · exact ih3 hb3 ds hp
lemma atDepth_mk1 {α:Type} (f:D4->α):AtDepth 1 (mk1 f) :=
 AtDepth.node 0 _ _ _ _ (AtDepth.leaf _) (AtDepth.leaf _) (AtDepth.leaf _) (AtDepth.leaf _)
lemma atDepth_mk2 {α:Type} (f:D4->D4->α):AtDepth 2 (mk2 f) :=
 AtDepth.node 1 _ _ _ _ (atDepth_mk1 _) (atDepth_mk1 _) (atDepth_mk1 _) (atDepth_mk1 _)
lemma atDepth_mk1S {α:Type} {k:ℕ} (f:D4->Trie4 α) (hf : ∀ d,AtDepth k (f d)) :
   AtDepth (k+1) (mk1S f) :=
 atDepth_mkNode (hf .d0) (hf .d1) (hf .d2) (hf .d3)
lemma get1_mk1 {α:Type} (f:D4->α) (d:D4):(mk1 f).get1 d = .leaf (f d):=by cases d <;> rfl
lemma get1_mk2 {α:Type} (f:D4->D4->α) (d:D4):(mk2 f).get1 d=mk1 (f d):=by cases d <;> rfl
lemma get1_mk3 {α:Type} (f:D4->D4->D4->α) (d:D4):(mk3 f).get1 d=mk2 (f d):=by cases d <;> rfl
lemma get1_mk4 {α:Type} (f:D4->D4->D4->D4->α) (d:D4):(mk4 f).get1 d=mk3 (f d):=by cases d <;> rfl
lemma get1_mk5 {α:Type} (f:D4->D4->D4->D4->D4->α) (d:D4):(mk5 f).get1 d=mk4 (f d):=by cases d <;> rfl
lemma foldl_get1_getLeaf (t:Trie4 ℕ) (p:List D4) :
   (p.foldl (fun acc d=>acc.get1 d) t).getLeaf 0=getNat t p:=by
 induction p generalizing t with
 | nil=>cases t <;> rfl
 | cons d ds ih =>
   cases t with
   | empty=>simpa [Trie4.get1,getNat] using ih .empty
   | leaf _=>simpa [Trie4.get1,getNat] using ih .empty
   | node c0 c1 c2 c3 =>
     cases d <;> simpa [Trie4.get1,getNat,pickD4] using ih _
lemma getPair6_eq (t:Trie4 ℕ) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5:D4) :
   getPair6 t a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 =
     getNat t [a0,a3,b0,b3,a1,a4,b1,b4,a2,a5,b2,b5]:=by
 unfold getPair6
 exact foldl_get1_getLeaf t [a0,a3,b0,b3,a1,a4,b1,b4,a2,a5,b2,b5]
def stepFilter (p:D4->Bool) (d:D4) (acc:List D4):List D4 :=
 match p d with|true=>d :: acc|false=>acc
lemma stepFilter_spec (p:D4->Bool) (d:D4) (acc:List D4) :
   (acc.Nodup->d ∉ acc->(stepFilter p d acc).Nodup) /\
   (∀ x,x ∈ stepFilter p d acc<->(x=d/\p d=true)\/x ∈ acc):=by
 cases h:p d with
 | false =>
   simp only [stepFilter,h]
   refine ⟨fun hnod _=>hnod,fun x=>by simp⟩
 | true =>
   simp only [stepFilter,h,List.nodup_cons,List.mem_cons]
   refine ⟨fun hnod hnot=>⟨hnot,hnod⟩,fun x => ?_⟩
   constructor
   · rintro (rfl|hx)
     · exact Or.inl ⟨rfl,trivial⟩
     · exact Or.inr hx
   · rintro (⟨rfl,_⟩|hx)
     · exact Or.inl rfl
     · exact Or.inr hx
lemma foldD4_filter_spec (p:D4->Bool) :
   let xs:=foldD4 (fun d acc=>match p d with|true=>d :: acc|false=>acc) []
   xs.Nodup /\ ∀ d,d ∈ xs<->p d=true:=by
 intro xs
 change (stepFilter p .d3 (stepFilter p .d2 (stepFilter p .d1 (stepFilter p .d0 [])))).Nodup /\
   ∀ d,d ∈ stepFilter p .d3 (stepFilter p .d2 (stepFilter p .d1 (stepFilter p .d0 [])))<->p d=true
 have s0:=stepFilter_spec p .d0 []
 have s1:=stepFilter_spec p .d1 (stepFilter p .d0 [])
 have s2:=stepFilter_spec p .d2 (stepFilter p .d1 (stepFilter p .d0 []))
 have s3:=stepFilter_spec p .d3 (stepFilter p .d2 (stepFilter p .d1 (stepFilter p .d0 [])))
 constructor
 · apply s3.1
   · apply s2.1
     · apply s1.1
       · exact s0.1 List.nodup_nil (by simp)
       · rw [s0.2];rintro (⟨h,_⟩|h) <;> simp at h
     · rw [s1.2,s0.2];rintro (⟨h,_⟩|⟨h,_⟩|h) <;> simp at h
   · rw [s2.2,s1.2,s0.2];rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|h) <;> simp at h
 · intro d
   rw [s3.2,s2.2,s1.2,s0.2]
   cases d <;> simp
def stepPair (p:D4->D4->Bool) (a b:D4) (acc:List (D4 × D4)):List (D4 × D4) :=
 match p a b with|true=>(a,b) :: acc|false=>acc
lemma stepPair_spec (p:D4->D4->Bool) (a b:D4) (acc:List (D4 × D4)) :
   (acc.Nodup->(a,b) ∉ acc->(stepPair p a b acc).Nodup) /\
   (∀ x y,(x,y) ∈ stepPair p a b acc<->(x=a/\y=b/\p a b=true)\/(x,y) ∈ acc):=by
 cases h:p a b with
 | false =>
   simp only [stepPair,h]
   refine ⟨fun hnod _=>hnod,fun x y=>by simp⟩
 | true =>
   simp only [stepPair,h,List.nodup_cons,List.mem_cons]
   refine ⟨fun hnod hnot=>⟨hnot,hnod⟩,fun x y => ?_⟩
   constructor
   · rintro (hxy|hmem)
     · rcases Prod.mk.inj hxy with ⟨rfl,rfl⟩
       exact Or.inl ⟨rfl,rfl,trivial⟩
     · exact Or.inr hmem
   · rintro (⟨rfl,rfl,_⟩|hmem)
     · exact Or.inl rfl
     · exact Or.inr hmem
def rowPairs (p:D4->D4->Bool) (a:D4) (acc:List (D4 × D4)):List (D4 × D4) :=
 stepPair p a .d3 (stepPair p a .d2 (stepPair p a .d1 (stepPair p a .d0 acc)))
lemma rowPairs_spec (p:D4->D4->Bool) (a:D4) (acc:List (D4 × D4)) :
   (acc.Nodup->(∀ b,(a,b) ∉ acc)->(rowPairs p a acc).Nodup) /\
   (∀ x y,(x,y) ∈ rowPairs p a acc<->(x=a/\p a y=true)\/(x,y) ∈ acc):=by
 have s0:=stepPair_spec p a .d0 acc
 have s1:=stepPair_spec p a .d1 (stepPair p a .d0 acc)
 have s2:=stepPair_spec p a .d2 (stepPair p a .d1 (stepPair p a .d0 acc))
 have s3:=stepPair_spec p a .d3 (stepPair p a .d2 (stepPair p a .d1 (stepPair p a .d0 acc)))
 constructor
 · intro hnod hnot
   apply s3.1
   · apply s2.1
     · apply s1.1
       · exact s0.1 hnod (hnot .d0)
       · rw [s0.2];rintro (⟨_,h,_⟩|h);simp at h;exact hnot .d1 h
     · rw [s1.2,s0.2];rintro (⟨_,h,_⟩|⟨_,h,_⟩|h);simp at h;simp at h;exact hnot .d2 h
   · rw [s2.2,s1.2,s0.2];rintro (⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩|h)
     · simp at h
     · simp at h
     · simp at h
     · exact hnot .d3 h
 · intro x y
   change (x,y) ∈ stepPair p a .d3 _<->_
   rw [s3.2,s2.2,s1.2,s0.2]
   cases y <;> simp
lemma foldD4_pair_spec (p:D4->D4->Bool) :
   let xs:=foldD4 (fun a acc=>foldD4 (fun b acc =>
     match p a b with|true=>(a,b) :: acc|false=>acc) acc) []
   xs.Nodup /\ ∀ a b,(a,b) ∈ xs<->p a b=true:=by
 intro xs
 change (rowPairs p .d3 (rowPairs p .d2 (rowPairs p .d1 (rowPairs p .d0 [])))).Nodup /\
   ∀ a b,(a,b) ∈ rowPairs p .d3 (rowPairs p .d2 (rowPairs p .d1 (rowPairs p .d0 [])))<->p a b=true
 have s0:=rowPairs_spec p .d0 []
 have s1:=rowPairs_spec p .d1 (rowPairs p .d0 [])
 have s2:=rowPairs_spec p .d2 (rowPairs p .d1 (rowPairs p .d0 []))
 have s3:=rowPairs_spec p .d3 (rowPairs p .d2 (rowPairs p .d1 (rowPairs p .d0 [])))
 constructor
 · apply s3.1
   · apply s2.1
     · apply s1.1
       · exact s0.1 List.nodup_nil (by simp)
       · intro b hb;rw [s0.2] at hb;rcases hb with ⟨h,_⟩|h <;> simp at h
     · intro b hb;rw [s1.2,s0.2] at hb;rcases hb with ⟨h,_⟩|⟨h,_⟩|h <;> simp at h
   · intro b hb;rw [s2.2,s1.2,s0.2] at hb;rcases hb with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|h <;> simp at h
 · intro a b
   rw [s3.2,s2.2,s1.2,s0.2]
   cases a <;> simp
lemma getAB_spec (a0 a1 b0 b1:D4) :
   (getAB a0 a1 b0 b1).Nodup /\
   ∀ a2 b2,(a2,b2) ∈ getAB a0 a1 b0 b1<->ups6 a0 a1 a2 b2 b1 b0=true:=by
 simpa [getAB,tblAB,get1_mk4,get1_mk3,get1_mk2,get1_mk1,Trie4.getLeaf] using
   foldD4_pair_spec (fun a2 b2=>ups6 a0 a1 a2 b2 b1 b0)
lemma getBC_spec (b0 b1 c0 c1 b2:D4) :
   (getBC b0 b1 c0 c1 b2).Nodup /\
   ∀ c2,c2 ∈ getBC b0 b1 c0 c1 b2<->ups6 b0 b1 b2 c2 c1 c0=true:=by
 simpa [getBC,tblBC,get1_mk5,get1_mk4,get1_mk3,get1_mk2,get1_mk1,Trie4.getLeaf] using
   foldD4_filter_spec (fun c2=>ups6 b0 b1 b2 c2 c1 c0)
lemma get32Start_spec (a0 a1 b0 b1:D4) :
   (get32Start a0 a1 b0 b1).Nodup /\
   ∀ c0 c1,(c0,c1) ∈ get32Start a0 a1 b0 b1<->ups6 a0 a1 b1 c1 c0 b0=true:=by
 simpa [get32Start,tbl32Start,get1_mk4,get1_mk3,get1_mk2,get1_mk1,Trie4.getLeaf] using
   foldD4_pair_spec (fun c0 c1=>ups6 a0 a1 b1 c1 c0 b0)
lemma atDepth_getLeafTrie {k:ℕ} {st:Trie4 (Trie4 ℕ)} (h:AtDepthS k st) (p:List D4) :
   AtDepth 2 (getLeafTrie st p):=h.2 p
lemma merge_empty_right {α:Type} (f:α->α->α) (t:Trie4 α) :
   Trie4.merge f t .empty=t:=by
 cases t <;> rfl
lemma getLeafTrie_merge {k:ℕ} {st1 st2:Trie4 (Trie4 ℕ)}
   (ha1:AtDepth k st1) (ha2:AtDepth k st2) (p:List D4) (hp:p.length=k) :
   getLeafTrie (Trie4.merge (Trie4.merge Nat.add) st1 st2) p =
     Trie4.merge Nat.add (getLeafTrie st1 p) (getLeafTrie st2 p):=by
 induction ha1 generalizing st2 p with
 | empty k=>simp [Trie4.merge,getLeafTrie]
 | leaf t1 =>
   cases p with
   | nil =>
     cases ha2 with
     | empty=>simp [Trie4.merge,getLeafTrie,merge_empty_right]
     | leaf t2=>simp [Trie4.merge,getLeafTrie]
   | cons=>simp at hp
 | node k a0 a1 a2 a3 ha0 ha1 ha2 ha3 ih0 ih1 ih2 ih3 =>
   cases ha2 with
   | empty=>simp [Trie4.merge,getLeafTrie,merge_empty_right]
   | node _ b0 b1 b2 b3 hb0 hb1 hb2 hb3 =>
     cases p with
     | nil=>simp at hp
     | cons d ds =>
       simp only [List.length_cons,Nat.succ.injEq] at hp
       cases d <;> simp only [Trie4.merge,getLeafTrie,pickD4]
       · exact ih0 hb0 ds hp
       · exact ih1 hb1 ds hp
       · exact ih2 hb2 ds hp
       · exact ih3 hb3 ds hp
lemma atDepthS_merge {k:ℕ} {st1 st2:Trie4 (Trie4 ℕ)}
   (h1:AtDepthS k st1) (h2:AtDepthS k st2) :
   AtDepthS k (Trie4.merge (Trie4.merge Nat.add) st1 st2):=by
 refine ⟨atDepth_merge _ h1.1 h2.1,fun p => ?_⟩
 by_cases hp:p.length=k
 · rw [getLeafTrie_merge h1.1 h2.1 p hp]
   exact atDepth_merge Nat.add (h1.2 p) (h2.2 p)
 · have aux : ∀ {m:ℕ} {t:Trie4 (Trie4 ℕ)},AtDepth m t ->
       ∀ q,q.length ≠ m->getLeafTrie t q = .empty:=by
     intro m t ht
     induction ht with
     | empty=>intro q _;cases q <;> rfl
     | leaf=>intro q hlen;cases q with|nil=>exact (hlen rfl).elim|cons=>rfl
     | node m c0 c1 c2 c3 hc0 hc1 hc2 hc3 ih0 ih1 ih2 ih3 =>
       intro q hlen
       cases q with
       | nil=>rfl
       | cons d ds =>
         simp only [List.length_cons,ne_eq,Nat.succ.injEq] at hlen
         cases d <;> simp only [getLeafTrie,pickD4]
         · exact ih0 ds hlen
         · exact ih1 ds hlen
         · exact ih2 ds hlen
         · exact ih3 ds hlen
   rw [aux (atDepth_merge _ h1.1 h2.1) p hp]
   exact AtDepth.empty 2
lemma atDepthS_mkNode {k:ℕ} {c0 c1 c2 c3:Trie4 (Trie4 ℕ)}
   (h0:AtDepthS k c0) (h1:AtDepthS k c1) (h2:AtDepthS k c2) (h3:AtDepthS k c3) :
   AtDepthS (k+1) (Trie4.mkNode c0 c1 c2 c3):=by
 refine ⟨atDepth_mkNode h0.1 h1.1 h2.1 h3.1,fun p => ?_⟩
 cases p with
 | nil =>
   unfold Trie4.mkNode
   split <;> exact AtDepth.empty 2
 | cons d ds =>
   rw [getLeafTrie_mkNode]
   cases d <;> first|exact h0.2 ds|exact h1.2 ds|exact h2.2 ds|exact h3.2 ds
lemma atDepthS_empty (k:ℕ):AtDepthS k .empty :=
 ⟨AtDepth.empty k,fun p=>by cases p <;> exact AtDepth.empty 2⟩
lemma atDepthS_addBC (bk ck a1 ak:D4) (v:Nat) {t:Trie4 (Trie4 ℕ)} (ht:AtDepthS 2 t) :
   AtDepthS 2 (addBC bk ck a1 ak v t):=by
 unfold addBC
 apply atDepthS_merge ht
 refine ⟨atDepth_s1 bk (atDepth_s1 ck (AtDepth.leaf _)),fun p => ?_⟩
 cases p with
 | nil=>rw [getLeafTrie_s1_nil];exact AtDepth.empty 2
 | cons e0 ds =>
   rw [getLeafTrie_s1]
   split_ifs
   · cases ds with
     | nil=>rw [getLeafTrie_s1_nil];exact AtDepth.empty 2
     | cons e1 ds1 =>
       rw [getLeafTrie_s1]
       split_ifs
       · cases ds1 with
         | nil=>exact atDepth_s1 a1 (atDepth_s1 ak (AtDepth.leaf v))
         | cons=>exact AtDepth.empty 2
       · cases ds1 <;> exact AtDepth.empty 2
   · cases ds <;> exact AtDepth.empty 2
lemma getState_merge {k:ℕ} {st1 st2:Trie4 (Trie4 ℕ)}
   (h1:AtDepthS k st1) (h2:AtDepthS k st2) (p:List D4) (hp:p.length=k) (a0 a1:D4) :
   getState (Trie4.merge (Trie4.merge Nat.add) st1 st2) p a0 a1 =
     getState st1 p a0 a1+getState st2 p a0 a1:=by
 unfold getState
 rw [getLeafTrie_merge h1.1 h2.1 p hp]
 exact getNat_merge (h1.2 p) (h2.2 p) [a0,a1] rfl
lemma getState_addBC (bk ck a1 ak:D4) (v:Nat) {t:Trie4 (Trie4 ℕ)} (ht:AtDepthS 2 t)
   (bk' ck' a1' ak':D4) :
   getState (addBC bk ck a1 ak v t) [bk',ck'] a1' ak' =
     getState t [bk',ck'] a1' ak' +
       if bk=bk'/\ck=ck'/\a1=a1'/\ak=ak' then v else 0:=by
 unfold addBC
 have hs:AtDepthS 2 (.s1 bk (.s1 ck (.leaf (.s1 a1 (.s1 ak (.leaf v)))))):=by
   refine ⟨atDepth_s1 bk (atDepth_s1 ck (AtDepth.leaf _)),fun p => ?_⟩
   cases p with
   | nil=>rw [getLeafTrie_s1_nil];exact AtDepth.empty 2
   | cons e0 ds =>
     rw [getLeafTrie_s1];split_ifs
     · cases ds with
       | nil=>rw [getLeafTrie_s1_nil];exact AtDepth.empty 2
       | cons e1 ds1 =>
         rw [getLeafTrie_s1];split_ifs
         · cases ds1 with|nil=>exact atDepth_s1 a1 (atDepth_s1 ak (AtDepth.leaf v))|cons=>exact AtDepth.empty 2
         · cases ds1 <;> exact AtDepth.empty 2
     · cases ds <;> exact AtDepth.empty 2
 rw [getState_merge ht hs [bk',ck'] rfl a1' ak']
 congr 1
 unfold getState
 rw [getLeafTrie_s1]
 by_cases hbk:bk=bk'
 · subst hbk;simp only [↓reduceIte,true_and]
   rw [getLeafTrie_s1]
   by_cases hck:ck=ck'
   · subst hck;simp only [↓reduceIte,true_and,getLeafTrie]
     rw [getNat_s1]
     by_cases ha1:a1=a1'
     · subst ha1;simp only [↓reduceIte,true_and];rw [getNat_s1];by_cases hak:ak=ak' <;> simp [hak,getNat]
     · simp [ha1,getNat]
   · simp [hck,getNat]
 · simp [hbk,getNat]
lemma getLeafTrie_mk1S {α:Type} (f:D4->Trie4 (Trie4 α)) (d:D4) (ds:List D4) :
   getLeafTrie (mk1S f) (d :: ds)=getLeafTrie (f d) ds:=by
 unfold mk1S
 rw [getLeafTrie_mkNode]
 cases d <;> rfl
lemma getNat_mk1S (f:D4->Trie4 ℕ) (d:D4) (ds:List D4) :
   getNat (mk1S f) (d :: ds)=getNat (f d) ds:=by
 unfold mk1S
 rw [getNat_mkNode]
 cases d <;> rfl
lemma getLeafTrie_mk1S_nil {α:Type} (f:D4->Trie4 (Trie4 α)) :
   getLeafTrie (mk1S f) [] = .empty:=by
 unfold mk1S Trie4.mkNode
 split <;> rfl
lemma getNat_mk1S_nil (f:D4->Trie4 ℕ) :
   getNat (mk1S f) []=0:=by
 unfold mk1S Trie4.mkNode
 split <;> rfl
lemma sum_D4 (f:D4->ℕ):(∑ d:D4,f d)=f .d0+f .d1+f .d2+f .d3:=by
 have hu:(Finset.univ:Finset D4) = {.d0,.d1,.d2,.d3} := by decide
 rw [hu,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
     Finset.sum_insert (by decide),Finset.sum_singleton]
 omega
lemma sumList_eq_map_sum {α:Type} (xs:List α) (f:α->ℕ) :
   sumList xs f=(xs.map f).sum:=by
 induction xs with
 | nil=>rfl
 | cons x rest ih=>simp only [sumList,List.map_cons,List.sum_cons,ih]
lemma nodup_map_sum_eq {α:Type} [Fintype α] [DecidableEq α]
   (xs:List α) (hnod:xs.Nodup) (P:α->Prop) [DecidablePred P]
   (hmem : ∀ x,x ∈ xs<->P x) (f:α->ℕ) :
   (xs.map f).sum = ∑ x:α,if P x then f x else 0:=by
 rw [← List.sum_toFinset f hnod,← Finset.sum_filter]
 refine Finset.sum_congr ?_ (fun _ _=>rfl)
 ext x
 simp [List.mem_toFinset,hmem]
lemma foldl_atDepthS2 {α:Type} (xs:List α) (step:Trie4 (Trie4 ℕ)->α->Trie4 (Trie4 ℕ))
   (δ:α->D4->D4->D4->D4->ℕ)
   (hstep : ∀ t x,AtDepthS 2 t->AtDepthS 2 (step t x) /\
     ∀ bk ck a1 ak,getState (step t x) [bk,ck] a1 ak=getState t [bk,ck] a1 ak+δ x bk ck a1 ak)
   (t:Trie4 (Trie4 ℕ)) (ht:AtDepthS 2 t) :
   AtDepthS 2 (xs.foldl step t) /\
   ∀ bk ck a1 ak,getState (xs.foldl step t) [bk,ck] a1 ak =
     getState t [bk,ck] a1 ak+(xs.map (fun x=>δ x bk ck a1 ak)).sum:=by
 induction xs generalizing t with
 | nil=>simp [ht]
 | cons x rest ih =>
   rcases hstep t x ht with ⟨ht1,hget⟩
   rcases ih (step t x) ht1 with ⟨ht2,hget2⟩
   refine ⟨ht2,fun bk ck a1 ak => ?_⟩
   simp only [List.foldl_cons,List.map_cons,List.sum_cons]
   rw [hget2,hget]
   omega
lemma foldA2_spec (f:D4->D4->ℕ->Trie4 (Trie4 ℕ)->Trie4 (Trie4 ℕ))
   (δ:D4->D4->ℕ->D4->D4->D4->D4->ℕ)
   (hf : ∀ a0 a1 cnt acc,AtDepthS 2 acc->AtDepthS 2 (f a0 a1 cnt acc) /\
     ∀ bk ck a1' ak',getState (f a0 a1 cnt acc) [bk,ck] a1' ak' =
       getState acc [bk,ck] a1' ak'+δ a0 a1 cnt bk ck a1' ak')
   (h0 : ∀ a0 a1 bk ck a1' ak',δ a0 a1 0 bk ck a1' ak'=0)
   (tA:Trie4 ℕ) (htA:AtDepth 2 tA) :
   AtDepthS 2 (foldA2 f tA .empty) /\
   ∀ bk ck a1' ak',getState (foldA2 f tA .empty) [bk,ck] a1' ak' =
     ∑ a0:D4,∑ a1:D4,δ a0 a1 (getNat tA [a0,a1]) bk ck a1' ak':=by
 have g_spec : ∀ (a0 a1:D4) (x:Trie4 ℕ) (acc:Trie4 (Trie4 ℕ)),
     AtDepth 0 x->AtDepthS 2 acc ->
     let g:=fun (x:Trie4 ℕ) (acc:Trie4 (Trie4 ℕ)) =>
       match x with | .leaf 0=>acc | .leaf v=>f a0 a1 v acc|_=>acc
     AtDepthS 2 (g x acc) /\
     ∀ bk ck a1' ak',getState (g x acc) [bk,ck] a1' ak' =
       getState acc [bk,ck] a1' ak'+δ a0 a1 (getNat x []) bk ck a1' ak':=by
   intro a0 a1 x acc hx hacc
   cases hx with
   | empty=>exact ⟨hacc,fun _ _ _ _=>by simp [getNat,h0]⟩
   | leaf v =>
     cases v with
     | zero=>exact ⟨hacc,fun _ _ _ _=>by simp [getNat,h0]⟩
     | succ n=>exact hf a0 a1 (n+1) acc hacc
 have go1_spec : ∀ (a0:D4) (s:Trie4 ℕ) (acc:Trie4 (Trie4 ℕ)),
     AtDepth 1 s->AtDepthS 2 acc ->
     let go1:=fun (s:Trie4 ℕ) (acc:Trie4 (Trie4 ℕ)) =>
       match s with
       | .empty=>acc
       | .node c0 c1 c2 c3 =>
         let g:=fun (a1:D4) (x:Trie4 ℕ) (acc:Trie4 (Trie4 ℕ)) =>
           match x with | .leaf 0=>acc | .leaf v=>f a0 a1 v acc|_=>acc
         g .d3 c3 (g .d2 c2 (g .d1 c1 (g .d0 c0 acc)))
       | _=>acc
     AtDepthS 2 (go1 s acc) /\
     ∀ bk ck a1' ak',getState (go1 s acc) [bk,ck] a1' ak' =
       getState acc [bk,ck] a1' ak' + ∑ a1:D4,δ a0 a1 (getNat s [a1]) bk ck a1' ak':=by
   intro a0 s acc hs hacc
   cases hs with
   | empty =>
     refine ⟨hacc,fun bk ck a1' ak' => ?_⟩
     simp only [sum_D4,getNat,h0,add_zero]
   | node _ c0 c1 c2 c3 hc0 hc1 hc2 hc3 =>
     have s0:=g_spec a0 .d0 c0 acc hc0 hacc
     have s1:=g_spec a0 .d1 c1 _ hc1 s0.1
     have s2:=g_spec a0 .d2 c2 _ hc2 s1.1
     have s3:=g_spec a0 .d3 c3 _ hc3 s2.1
     refine ⟨s3.1,fun bk ck a1' ak' => ?_⟩
     rw [s3.2,s2.2,s1.2,s0.2,sum_D4]
     simp only [getNat,pickD4]
     omega
 cases htA with
 | empty =>
   refine ⟨atDepthS_empty 2,fun bk ck a1' ak' => ?_⟩
   simp only [foldA2,getState,getLeafTrie,getNat,sum_D4,h0,add_zero]
 | node _ s0 s1 s2 s3 hs0 hs1 hs2 hs3 =>
   have r0:=go1_spec .d0 s0 .empty hs0 (atDepthS_empty 2)
   have r1:=go1_spec .d1 s1 _ hs1 r0.1
   have r2:=go1_spec .d2 s2 _ hs2 r1.1
   have r3:=go1_spec .d3 s3 _ hs3 r2.1
   refine ⟨r3.1,fun bk ck a1' ak' => ?_⟩
   unfold foldA2
   dsimp only
   rw [r3.2,r2.2,r1.2,r0.2]
   have he:getState .empty [bk,ck] a1' ak'=0:=rfl
   rw [he]
   simp only [sum_D4,getNat,pickD4]
   omega
lemma extLeaf_spec (fixC:Bool) (b0 c0 b1 c1:D4) (tA:Trie4 ℕ) (htA:AtDepth 2 tA) :
   AtDepthS 2 (extLeaf fixC b0 c0 b1 c1 tA) /\
   ∀ bk ck a1 ak,
     getState (extLeaf fixC b0 c0 b1 c1 tA) [bk,ck] a1 ak =
       if ups6 b0 b1 bk ck c1 c0=true/\ups6 a1 ak bk ck c1 b1=true/\(fixC=true->ck = .d0) then
         ∑ a0:D4,if ups6 a0 a1 ak bk b1 b0=true then getNat tA [a0,a1] else 0
       else 0:=by
 let innerStep:=fun (a1 ak bk:D4) (cnt:ℕ) (acc:Trie4 (Trie4 ℕ)) (ck:D4) =>
   match fixC,ck with
   | true,.d1|true,.d2|true,.d3=>acc
   | _,_ =>
     match ups6 a1 ak bk ck c1 b1 with
     | false=>acc
     | true=>addBC bk ck a1 ak cnt acc
 let innerDelta:=fun (a1 ak bk:D4) (cnt:ℕ) (ck:D4) (bk' ck' a1' ak':D4) =>
   if (fixC=true->ck = .d0)/\ups6 a1 ak bk ck c1 b1=true /\
      bk=bk'/\ck=ck'/\a1=a1'/\ak=ak' then cnt else 0
 have hInner : ∀ a1 ak bk cnt t,AtDepthS 2 t ->
     AtDepthS 2 ((getBC b0 b1 c0 c1 bk).foldl (innerStep a1 ak bk cnt) t) /\
     ∀ bk' ck' a1' ak',
       getState ((getBC b0 b1 c0 c1 bk).foldl (innerStep a1 ak bk cnt) t) [bk',ck'] a1' ak' =
         getState t [bk',ck'] a1' ak' +
           ((getBC b0 b1 c0 c1 bk).map (fun ck=>innerDelta a1 ak bk cnt ck bk' ck' a1' ak')).sum:=by
   intro a1 ak bk cnt t ht
   refine foldl_atDepthS2 _ _ (innerDelta a1 ak bk cnt) ?_ t ht
   intro acc ck hacc
   by_cases h1:(fixC=true->ck = .d0)/\ups6 a1 ak bk ck c1 b1=true
   · have hstep:innerStep a1 ak bk cnt acc ck=addBC bk ck a1 ak cnt acc:=by
       cases fixC <;> cases ck <;> simp only [innerStep] <;> simp_all
     rw [hstep]
     refine ⟨atDepthS_addBC bk ck a1 ak cnt hacc,fun bk' ck' a1' ak' => ?_⟩
     rw [getState_addBC bk ck a1 ak cnt hacc bk' ck' a1' ak']
     simp only [innerDelta]
     split_ifs <;> simp_all
   · have hstep:innerStep a1 ak bk cnt acc ck=acc:=by
       cases hup:ups6 a1 ak bk ck c1 b1 <;> cases fixC <;> cases ck <;>
         simp only [innerStep] <;> simp_all
     rw [hstep]
     refine ⟨hacc,fun bk' ck' a1' ak' => ?_⟩
     simp only [innerDelta]
     split_ifs with h
     · exact absurd ⟨h.1,h.2.1⟩ h1
     · rfl
 let midStep:=fun (a1:D4) (cnt:ℕ) (acc:Trie4 (Trie4 ℕ)) (p:D4 × D4) =>
   (getBC b0 b1 c0 c1 p.2).foldl (innerStep a1 p.1 p.2 cnt) acc
 let midDelta:=fun (a1:D4) (cnt:ℕ) (p:D4 × D4) (bk' ck' a1' ak':D4) =>
   if ups6 b0 b1 bk' ck' c1 c0=true/\ups6 a1 ak' bk' ck' c1 b1=true /\
      (fixC=true->ck' = .d0)/\p.2=bk'/\p.1=ak'/\a1=a1' then cnt else 0
 have hMid : ∀ a0 a1 cnt t,AtDepthS 2 t ->
     AtDepthS 2 ((getAB a0 a1 b0 b1).foldl (midStep a1 cnt) t) /\
     ∀ bk' ck' a1' ak',
       getState ((getAB a0 a1 b0 b1).foldl (midStep a1 cnt) t) [bk',ck'] a1' ak' =
         getState t [bk',ck'] a1' ak' +
           ((getAB a0 a1 b0 b1).map (fun p=>midDelta a1 cnt p bk' ck' a1' ak')).sum:=by
   intro a0 a1 cnt t ht
   refine foldl_atDepthS2 _ _ (midDelta a1 cnt) ?_ t ht
   intro acc p hacc
   rcases hInner a1 p.1 p.2 cnt acc hacc with ⟨ht1,hget1⟩
   refine ⟨ht1,fun bk' ck' a1' ak' => ?_⟩
   rw [hget1]
   congr 1
   have hbc:=getBC_spec b0 b1 c0 c1 p.2
   rw [nodup_map_sum_eq _ hbc.1 (fun ck=>ups6 b0 b1 p.2 ck c1 c0=true) hbc.2]
   rw [sum_D4]
   by_cases hbk:p.2=bk' <;> by_cases hak:p.1=ak' <;> by_cases ha1:a1=a1'
   all_goals simp only [innerDelta,midDelta,hbk,hak,ha1,true_and,false_and,and_false,
     and_true,↓reduceIte,ite_self,add_zero]
   subst hbk hak ha1
   by_cases hA:ups6 b0 b1 p.2 ck' c1 c0=true <;>
   by_cases hB:ups6 a1 p.1 p.2 ck' c1 b1=true <;>
   by_cases hC:fixC=true <;>
   cases ck' <;>
   simp [hA,hB,hC]
 have hOuter:=foldA2_spec
   (fun a0 a1 cnt acc=>(getAB a0 a1 b0 b1).foldl (midStep a1 cnt) acc)
   (fun a0 a1 cnt bk' ck' a1' ak' =>
     if ups6 b0 b1 bk' ck' c1 c0=true/\ups6 a1 ak' bk' ck' c1 b1=true /\
        (fixC=true->ck' = .d0)/\ups6 a0 a1 ak' bk' b1 b0=true/\a1=a1' then cnt else 0)
   (fun a0 a1 cnt acc hacc=>by
     rcases hMid a0 a1 cnt acc hacc with ⟨ht1,hget1⟩
     refine ⟨ht1,fun bk' ck' a1' ak' => ?_⟩
     rw [hget1]
     congr 1
     have hab:=getAB_spec a0 a1 b0 b1
     rw [nodup_map_sum_eq _ hab.1 (fun p=>ups6 a0 a1 p.1 p.2 b1 b0=true) (fun p=>hab.2 p.1 p.2)]
     rw [Fintype.sum_prod_type]
     simp only [sum_D4,midDelta]
     by_cases h1:ups6 b0 b1 bk' ck' c1 c0=true <;>
     by_cases h2:ups6 a1 ak' bk' ck' c1 b1=true <;>
     by_cases h3:(fixC=true->ck' = .d0) <;>
     by_cases h4:a1=a1' <;>
     by_cases h5:ups6 a0 a1' ak' bk' b1 b0=true
     all_goals simp [h1,h2,h3,h4,h5]
     all_goals cases ak' <;> cases bk' <;> simp [h5])
   (fun _ _ _ _ _ _=>by simp)
   tA htA
 refine ⟨hOuter.1,fun bk ck a1 ak => ?_⟩
 change getState (foldA2 _ tA .empty) [bk,ck] a1 ak=_
 rw [hOuter.2]
 by_cases hcond:ups6 b0 b1 bk ck c1 c0=true/\ups6 a1 ak bk ck c1 b1=true/\(fixC=true->ck = .d0)
 · simp only [hcond.1,hcond.2.1,eq_true hcond.2.2,true_and,↓reduceIte]
   refine Finset.sum_congr rfl fun a0 _ => ?_
   simp_rw [sum_D4]
   cases a1 <;> simp [hcond.2.1,add_assoc]
 · simp only [hcond,false_and,↓reduceIte,Finset.sum_const_zero]
   apply Finset.sum_eq_zero
   intro a0 _
   apply Finset.sum_eq_zero
   intro a1' _
   split_ifs with h
   · exfalso;rcases h with ⟨hA,hB,hC,_,rfl⟩;exact hcond ⟨hA,hB,hC⟩
   · rfl
def interleaveList {k:ℕ} (rb rc:Fin k->D4):List D4 :=
 (List.finRange k).flatMap fun j=>[rb j,rc j]
lemma interleaveList_cons {k:ℕ} (rb rc:Fin (k+1)->D4) :
   interleaveList rb rc =
     [rb 0,rc 0] ++ interleaveList (fun j:Fin k=>rb j.succ) (fun j:Fin k=>rc j.succ):=by
 unfold interleaveList
 rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
lemma interleaveList_len {k:ℕ} (rb rc:Fin k->D4) :
   (interleaveList rb rc).length=2 * k:=by
 induction k with
 | zero=>rfl
 | succ n ih =>
   rw [interleaveList_cons]
   simp only [List.cons_append,List.nil_append,List.length_cons]
   have:=ih (fun j:Fin n=>rb j.succ) (fun j:Fin n=>rc j.succ)
   omega
lemma interleaveList_2 (rb rc:Fin 2->D4) :
   interleaveList rb rc=[rb 0,rc 0,rb 1,rc 1]:=rfl
lemma interleaveList_succ {k:ℕ} (rb rc:Fin (k+1)->D4) :
   interleaveList rb rc =
     interleaveList (fun j:Fin k=>rb ⟨j.1,by omega⟩) (fun j:Fin k=>rc ⟨j.1,by omega⟩) ++
       [rb ⟨k,by omega⟩,rc ⟨k,by omega⟩]:=by
 induction k with
 | zero =>
   change [rb 0,rc 0]=[rb ⟨0,by omega⟩,rc ⟨0,by omega⟩]
   rfl
 | succ m ih =>
   rw [interleaveList_cons rb rc]
   have ih':=ih (fun j:Fin (m+1)=>rb j.succ) (fun j:Fin (m+1)=>rc j.succ)
   rw [ih',interleaveList_cons (fun j:Fin (m+1)=>rb ⟨j.1,by omega⟩) (fun j:Fin (m+1)=>rc ⟨j.1,by omega⟩)]
   rw [List.append_assoc]
   rfl
lemma stepCols_spec (fixC:Bool) (colRem:ℕ) (b0 c0 b1 c1:D4) (st:Trie4 (Trie4 ℕ))
   (hst:AtDepthS (2 * colRem) st) :
   AtDepthS (2 * (colRem+1)) (stepCols fixC colRem b0 c0 b1 c1 st) /\
   ∀ (rb rc:Fin colRem->D4) (bk ck a1 ak:D4),
     let p0:=if h:2 ≤ colRem then rb ⟨colRem-2,by omega⟩ else if h1:colRem=1 then b1 else b0
     let q0:=if h:2 ≤ colRem then rc ⟨colRem-2,by omega⟩ else if h1:colRem=1 then c1 else c0
     let p1:=if h:1 ≤ colRem then rb ⟨colRem-1,by omega⟩ else b1
     let q1:=if h:1 ≤ colRem then rc ⟨colRem-1,by omega⟩ else c1
     getState (stepCols fixC colRem b0 c0 b1 c1 st) (interleaveList rb rc ++ [bk,ck]) a1 ak =
       getState (extLeaf fixC p0 q0 p1 q1 (getLeafTrie st (interleaveList rb rc))) [bk,ck] a1 ak:=by
 induction colRem generalizing b0 c0 b1 c1 st with
 | zero =>
   rcases hst with ⟨ha,hleaf⟩
   cases ha with
   | empty =>
     refine ⟨atDepthS_empty 2,fun rb rc bk ck a1 ak => ?_⟩
     simp [stepCols,extLeaf,foldA2,interleaveList,getState,getLeafTrie,getNat]
   | leaf tA =>
     have htA:AtDepth 2 tA:=hleaf []
     have hext:=extLeaf_spec fixC b0 c0 b1 c1 tA htA
     refine ⟨hext.1,fun rb rc bk ck a1 ak => ?_⟩
     simp [stepCols,interleaveList,getLeafTrie]
 | succ m ih =>
   rcases hst with ⟨ha,hleaf⟩
   cases ha with
   | empty =>
     refine ⟨atDepthS_empty _,fun rb rc bk ck a1 ak => ?_⟩
     simp only [stepCols,getState,getLeafTrie]
     cases interleaveList rb rc with
     | nil=>simp [getLeafTrie,extLeaf,foldA2,getNat]
     | cons=>simp [getLeafTrie,extLeaf,foldA2,getNat]
   | node _ sb0 sb1 sb2 sb3 hsb0 hsb1 hsb2 hsb3 =>
     have childS : ∀ (d:D4) (sb:Trie4 (Trie4 ℕ)),AtDepth (2 * m+1) sb ->
         (∀ p,AtDepth 2 (getLeafTrie sb p)) ->
         AtDepthS (2 * (m+1)+1) (match sb with
           | .node sc0 sc1 sc2 sc3 =>
             Trie4.mkNode
               (stepCols fixC m b1 c1 d .d0 sc0)
               (stepCols fixC m b1 c1 d .d1 sc1)
               (stepCols fixC m b1 c1 d .d2 sc2)
               (stepCols fixC m b1 c1 d .d3 sc3)
           | _ => .empty):=by
       intro d sb hs hl
       cases hs with
       | empty=>exact atDepthS_empty _
       | node _ sc0 sc1 sc2 sc3 hc0 hc1 hc2 hc3 =>
         have ih0:=ih b1 c1 d .d0 sc0 ⟨hc0,fun p=>hl (.d0 :: p)⟩
         have ih1:=ih b1 c1 d .d1 sc1 ⟨hc1,fun p=>hl (.d1 :: p)⟩
         have ih2:=ih b1 c1 d .d2 sc2 ⟨hc2,fun p=>hl (.d2 :: p)⟩
         have ih3:=ih b1 c1 d .d3 sc3 ⟨hc3,fun p=>hl (.d3 :: p)⟩
         exact atDepthS_mkNode ih0.1 ih1.1 ih2.1 ih3.1
     have hroot:AtDepthS (2 * (m+1+1)) (stepCols fixC (m+1) b0 c0 b1 c1 (.node sb0 sb1 sb2 sb3)):=by
       simp only [stepCols]
       exact atDepthS_mkNode
         (childS .d0 sb0 hsb0 (fun p=>hleaf (.d0 :: p)))
         (childS .d1 sb1 hsb1 (fun p=>hleaf (.d1 :: p)))
         (childS .d2 sb2 hsb2 (fun p=>hleaf (.d2 :: p)))
         (childS .d3 sb3 hsb3 (fun p=>hleaf (.d3 :: p)))
     refine ⟨hroot,fun rb rc bk ck a1 ak => ?_⟩
     rw [interleaveList_cons]
     simp only [List.cons_append,List.nil_append,stepCols,getState,getLeafTrie_mkNode]
     have hnode : ∀ (d0:D4) (sb:Trie4 (Trie4 ℕ)),
         d0=rb 0 ->
         AtDepth (2 * m+1) sb ->
         (∀ p,AtDepth 2 (getLeafTrie sb p)) ->
         getNat (getLeafTrie (match sb with
           | .node sc0 sc1 sc2 sc3 =>
             Trie4.mkNode
               (stepCols fixC m b1 c1 d0 .d0 sc0)
               (stepCols fixC m b1 c1 d0 .d1 sc1)
               (stepCols fixC m b1 c1 d0 .d2 sc2)
               (stepCols fixC m b1 c1 d0 .d3 sc3)
           | _ => .empty) (rc 0 :: (interleaveList (fun j:Fin m=>rb j.succ) (fun j:Fin m=>rc j.succ) ++ [bk,ck]))) [a1,ak] =
         getState (extLeaf fixC
           (if h:2 ≤ m+1 then rb ⟨m+1-2,by omega⟩ else if h1:m+1=1 then b1 else b0)
           (if h:2 ≤ m+1 then rc ⟨m+1-2,by omega⟩ else if h1:m+1=1 then c1 else c0)
           (if h:1 ≤ m+1 then rb ⟨m+1-1,by omega⟩ else b1)
           (if h:1 ≤ m+1 then rc ⟨m+1-1,by omega⟩ else c1)
           (getLeafTrie sb (rc 0 :: interleaveList (fun j:Fin m=>rb j.succ) (fun j:Fin m=>rc j.succ)))) [bk,ck] a1 ak:=by
       intro d0 sb hd0 hsb hl_sb
       cases hsb with
       | empty =>
         cases interleaveList (fun j:Fin m=>rb j.succ) (fun j:Fin m=>rc j.succ) <;>
           simp [extLeaf,foldA2,getState,getLeafTrie,getNat]
       | node _ sc0 sc1 sc2 sc3 hc0 hc1 hc2 hc3 =>
         rw [getLeafTrie_mkNode]
         have hpick:pickD4 (rc 0)
             (stepCols fixC m b1 c1 d0 .d0 sc0)
             (stepCols fixC m b1 c1 d0 .d1 sc1)
             (stepCols fixC m b1 c1 d0 .d2 sc2)
             (stepCols fixC m b1 c1 d0 .d3 sc3) =
             stepCols fixC m b1 c1 d0 (rc 0) (pickD4 (rc 0) sc0 sc1 sc2 sc3):=by
           cases rc 0 <;> rfl
         have hsc:AtDepthS (2 * m) (pickD4 (rc 0) sc0 sc1 sc2 sc3):=by
           refine ⟨by cases hrc:rc 0 <;> simp [pickD4] <;> assumption,fun p => ?_⟩
           cases hrc:rc 0 <;> simpa [pickD4,getLeafTrie,hrc] using hl_sb (rc 0 :: p)
         have ih_sc:=(ih b1 c1 d0 (rc 0) (pickD4 (rc 0) sc0 sc1 sc2 sc3) hsc).2
           (fun j:Fin m=>rb j.succ) (fun j:Fin m=>rc j.succ) bk ck a1 ak
         have heq_leaf:getLeafTrie (.node sc0 sc1 sc2 sc3)
             (rc 0 :: interleaveList (fun j:Fin m=>rb j.succ) (fun j:Fin m=>rc j.succ)) =
             getLeafTrie (pickD4 (rc 0) sc0 sc1 sc2 sc3)
               (interleaveList (fun j:Fin m=>rb j.succ) (fun j:Fin m=>rc j.succ)):=by
           cases hrc:rc 0 <;> simp [getLeafTrie,pickD4]
         rw [heq_leaf,hpick]
         change getState (stepCols fixC m b1 c1 d0 (rc 0) (pickD4 (rc 0) sc0 sc1 sc2 sc3))
             (interleaveList (fun j:Fin m=>rb j.succ) (fun j:Fin m=>rc j.succ) ++ [bk,ck]) a1 ak=_
         rw [ih_sc]
         have hp0:(if h:2 ≤ m then rb (Fin.succ ⟨m-2,by omega⟩) else if h1:m=1 then d0 else b1) =
             (if h:2 ≤ m+1 then rb ⟨m+1-2,by omega⟩ else if h1:m+1=1 then b1 else b0):=by
           rcases m with _|_|m'
           · rfl
           · subst hd0;rfl
           · simp only [Nat.add_le_add_iff_left,Nat.reduceLeDiff,↓reduceDIte]
             first|rfl|(congr 1;ext;dsimp;omega)
         have hq0:(if h:2 ≤ m then rc (Fin.succ ⟨m-2,by omega⟩) else if h1:m=1 then rc 0 else c1) =
             (if h:2 ≤ m+1 then rc ⟨m+1-2,by omega⟩ else if h1:m+1=1 then c1 else c0):=by
           rcases m with _|_|m'
           · rfl
           · rfl
           · simp only [Nat.add_le_add_iff_left,Nat.reduceLeDiff,↓reduceDIte]
             first|rfl|(congr 1;ext;dsimp;omega)
         have hp1:(if h:1 ≤ m then rb (Fin.succ ⟨m-1,by omega⟩) else d0) =
             (if h:1 ≤ m+1 then rb ⟨m+1-1,by omega⟩ else b1):=by
           rcases m with _|m'
           · subst hd0;rfl
           · simp only [Nat.le_add_left,↓reduceDIte]
             first|rfl|(congr 1;ext;dsimp;omega)
         have hq1:(if h:1 ≤ m then rc (Fin.succ ⟨m-1,by omega⟩) else rc 0) =
             (if h:1 ≤ m+1 then rc ⟨m+1-1,by omega⟩ else c1):=by
           rcases m with _|m'
           · rfl
           · simp only [Nat.le_add_left,↓reduceDIte]
             first|rfl|(congr 1;ext;dsimp;omega)
         rw [hp0,hq0,hp1,hq1]
     cases hrb:rb 0
     · exact hnode .d0 sb0 hrb.symm hsb0 (fun p=>hleaf (.d0 :: p))
     · exact hnode .d1 sb1 hrb.symm hsb1 (fun p=>hleaf (.d1 :: p))
     · exact hnode .d2 sb2 hrb.symm hsb2 (fun p=>hleaf (.d2 :: p))
     · exact hnode .d3 sb3 hrb.symm hsb3 (fun p=>hleaf (.d3 :: p))
open Classical in
def IsState (k:ℕ) (hk:2 ≤ k) (fix2:Bool) (st:Trie4 (Trie4 ℕ)):Prop :=
 AtDepthS (2 * k) st /\
 ∀ (rb rc:Fin k->D4) (a0 a1:D4),
   getState st (interleaveList rb rc) a0 a1 =
     Fintype.card { ra:Fin k->D4 //
       Good3 ra rb rc/\(fix2=true -> ∀ h2:2 < k,rc ⟨2,h2⟩ = .d0) /\
       ra ⟨k-2,by omega⟩=a0/\ra ⟨k-1,by omega⟩=a1 }
open Classical in
lemma initK2_spec:IsState 2 (le_refl 2) false initK2:=by
 have leaf_match : ∀ t:Trie4 ℕ,
     getLeafTrie (match t with | .empty=>Trie4.empty|_=>Trie4.leaf t) []=t:=by
   intro t;cases t <;> rfl
 have leaf_cons : ∀ (t:Trie4 ℕ) (x:D4) (xs:List D4),
     getLeafTrie (match t with | .empty=>Trie4.empty|_=>Trie4.leaf t) (x :: xs) = .empty:=by
   intro t x xs;cases t <;> rfl
 constructor
 · refine ⟨atDepth_mk1S _ (fun b0=>atDepth_mk1S _ (fun c0=>atDepth_mk1S _ (fun b1 =>
     atDepth_mk1S _ (fun c1 => ?_)))),fun p => ?_⟩
   · cases mk1S fun a0=>mk1S fun a1 =>
       match ups6 a0 a1 b1 c1 c0 b0 with|true=>Trie4.leaf 1|false=>Trie4.empty with
     | empty=>exact AtDepth.empty 0
     | leaf _=>exact AtDepth.leaf _
     | node _ _ _ _=>exact AtDepth.leaf _
   · unfold initK2
     cases p with
     | nil=>rw [getLeafTrie_mk1S_nil];exact AtDepth.empty 2
     | cons b0 p1 =>
       rw [getLeafTrie_mk1S]
       cases p1 with
       | nil=>rw [getLeafTrie_mk1S_nil];exact AtDepth.empty 2
       | cons c0 p2 =>
         rw [getLeafTrie_mk1S]
         cases p2 with
         | nil=>rw [getLeafTrie_mk1S_nil];exact AtDepth.empty 2
         | cons b1 p3 =>
           rw [getLeafTrie_mk1S]
           cases p3 with
           | nil=>rw [getLeafTrie_mk1S_nil];exact AtDepth.empty 2
           | cons c1 p4 =>
             rw [getLeafTrie_mk1S]
             cases p4 with
             | cons x xs=>rw [leaf_cons];exact AtDepth.empty 2
             | nil =>
               rw [leaf_match]
               exact atDepth_mk1S _ (fun a0=>atDepth_mk1S _ (fun a1=>by
                 cases ups6 a0 a1 b1 c1 c0 b0 <;> [exact AtDepth.empty 0;exact AtDepth.leaf 1]))
 · intro rb rc a0 a1
   rw [interleaveList_2]
   have hget:getState initK2 [rb 0,rc 0,rb 1,rc 1] a0 a1 =
       if ups6 a0 a1 (rb 1) (rc 1) (rc 0) (rb 0)=true then 1 else 0:=by
     unfold getState initK2
     rw [getLeafTrie_mk1S,getLeafTrie_mk1S,getLeafTrie_mk1S,getLeafTrie_mk1S,leaf_match]
     rw [getNat_mk1S,getNat_mk1S]
     cases ups6 a0 a1 (rb 1) (rc 1) (rc 0) (rb 0) <;> rfl
   rw [hget]
   by_cases hup:ups6 a0 a1 (rb 1) (rc 1) (rc 0) (rb 0)=true
   · simp only [hup,↓reduceIte]
     symm
     rw [Fintype.card_eq_one_iff]
     refine ⟨⟨fun j=>if j.1=0 then a0 else a1,?_,by intro;omega,rfl,rfl⟩,?_⟩
     · rw [good3_2];exact hup
     · rintro ⟨ra,_,_,h0,h1⟩
       apply Subtype.ext;funext j;fin_cases j <;> [exact h0;exact h1]
   · rw [if_neg hup]
     symm
     rw [Fintype.card_eq_zero_iff]
     refine ⟨fun ⟨ra,hgood,_,h0,h1⟩ => ?_⟩
     change ra 0=a0 at h0
     change ra 1=a1 at h1
     rw [good3_2,h0,h1] at hgood
     exact hup hgood
open Classical in
lemma stepK_spec (fixC:Bool) (k:ℕ) (hk:2 ≤ k) (fix2:Bool)
   (hfixC:fixC=true->k=2) (hfix2:fix2=true->3 ≤ k)
   (st:Trie4 (Trie4 ℕ)) (hst:IsState k hk fix2 st) :
   IsState (k+1) (by omega) (fix2 || fixC) (stepK fixC k st):=by
 have hsc:=stepCols_spec fixC k .d0 .d0 .d0 .d0 st hst.1
 refine ⟨hsc.1,fun rb rc a1 ak => ?_⟩
 rw [interleaveList_succ]
 let rb0:Fin k->D4:=fun j=>rb ⟨j.1,by omega⟩
 let rc0:Fin k->D4:=fun j=>rc ⟨j.1,by omega⟩
 have hget:=hsc.2 rb0 rc0 (rb ⟨k,by omega⟩) (rc ⟨k,by omega⟩) a1 ak
 simp only [hk,(by omega:1 ≤ k),↓reduceDIte] at hget
 unfold stepK
 rw [hget]
 have hleaf:AtDepth 2 (getLeafTrie st (interleaveList rb0 rc0)):=hst.1.2 _
 rw [(extLeaf_spec fixC _ _ _ _ _ hleaf).2]
 have heq:(∑ a0:D4,if ups6 a0 a1 ak (rb ⟨k,by omega⟩) (rb0 ⟨k-1,by omega⟩) (rb0 ⟨k-2,by omega⟩)=true
       then getNat (getLeafTrie st (interleaveList rb0 rc0)) [a0,a1] else 0) =
     ∑ a0:D4,if ups6 a0 a1 ak (rb ⟨k,by omega⟩) (rb0 ⟨k-1,by omega⟩) (rb0 ⟨k-2,by omega⟩)=true
       then getState st (interleaveList rb0 rc0) a0 a1 else 0:=rfl
 rw [heq]
 simp_rw [hst.2 rb0 rc0]
 let P0 :=
   ups6 (rb ⟨k-2,by omega⟩) (rb ⟨k-1,by omega⟩) (rb ⟨k,by omega⟩)
        (rc ⟨k,by omega⟩) (rc ⟨k-1,by omega⟩) (rc ⟨k-2,by omega⟩)=true /\
   ups6 a1 ak (rb ⟨k,by omega⟩) (rc ⟨k,by omega⟩) (rc ⟨k-1,by omega⟩) (rb ⟨k-1,by omega⟩)=true /\
   (fixC=true->rc ⟨k,by omega⟩ = .d0)
 have e : { ra:Fin (k+1)->D4 //
     Good3 ra rb rc/\((fix2 || fixC)=true -> ∀ h2:2 < k+1,rc ⟨2,h2⟩ = .d0) /\
     ra ⟨k+1-2,by omega⟩=a1/\ra ⟨k+1-1,by omega⟩=ak } ≃
     Σ a0:D4,{ ra0:Fin k->D4 //
       (P0/\ups6 a0 a1 ak (rb ⟨k,by omega⟩) (rb ⟨k-1,by omega⟩) (rb ⟨k-2,by omega⟩)=true) /\
       (Good3 ra0 rb0 rc0/\(fix2=true -> ∀ h2:2 < k,rc0 ⟨2,h2⟩ = .d0) /\
        ra0 ⟨k-2,by omega⟩=a0/\ra0 ⟨k-1,by omega⟩=a1) } :=
   { toFun:=fun x =>
       ⟨x.1 ⟨k-2,by omega⟩,⟨fun j=>x.1 ⟨j.1,by omega⟩,by
         have hg':=(good3_succ hk x.1 rb rc).mp x.2.1
         have hk1:(⟨k+1-2,by omega⟩:Fin (k+1))=⟨k-1,by omega⟩:=by ext;dsimp;omega
         have hk2:(⟨k+1-1,by omega⟩:Fin (k+1))=⟨k,by omega⟩:=by ext;dsimp
         refine ⟨⟨⟨hg'.2.2.1,?_,?_⟩,?_⟩,hg'.1,?_,rfl,?_⟩
         · convert hg'.2.2.2 using 2
           · rw [← hk1];exact x.2.2.2.1.symm
           · rw [← hk2];exact x.2.2.2.2.symm
         · intro hc
           have hk2':=hfixC hc
           have h2k:(⟨2,by omega⟩:Fin (k+1))=⟨k,by omega⟩:=by ext;simp [hk2']
           rw [← h2k]
           exact x.2.2.1 (by simp [hc]) (by omega)
         · convert hg'.2.1 using 2
           · rw [← hk1];exact x.2.2.2.1.symm
           · rw [← hk2];exact x.2.2.2.2.symm
         · intro hf2 h2;exact x.2.2.1 (by simp [hf2]) (by omega)
         · dsimp only;rw [← hk1];exact x.2.2.2.1⟩⟩
     invFun:=fun y =>
       ⟨fun j=>if hjk:j.1 < k then y.2.1 ⟨j.1,hjk⟩ else ak,by
         have hra1:(if hjk:k+1-2 < k then y.2.1 ⟨k+1-2,hjk⟩ else ak)=a1:=by
           have hk2:k+1-2 < k:=by omega
           rw [dif_pos hk2,show (⟨k+1-2,hk2⟩:Fin k)=⟨k-1,by omega⟩ from by ext;dsimp;omega]
           exact y.2.2.2.2.2.2
         have hrak:(if hjk:k+1-1 < k then y.2.1 ⟨k+1-1,hjk⟩ else ak)=ak :=
           dif_neg (by omega)
         refine ⟨?_,?_,hra1,hrak⟩
         · rw [good3_succ hk]
           refine ⟨?_,?_,y.2.2.1.1.1,?_⟩
           · have hsub:(fun j:Fin k=>if hjk:(⟨j.1,by omega⟩:Fin (k+1)).1 < k then y.2.1 ⟨j.1,hjk⟩ else ak)=y.2.1:=by
               funext j;simp [j.2]
             rw [hsub];exact y.2.2.2.1
           · convert y.2.2.1.2 using 2
             · simp [show k-2 < k by omega,← y.2.2.2.2.2.1]
             · exact hra1
             · exact hrak
           · convert y.2.2.1.1.2.1 using 2
             · exact hra1
             · exact hrak
         · intro hfc h2
           rcases Bool.or_eq_true _ _ |>.mp hfc with hf2|hcf
           · have hk3:=hfix2 hf2
             exact y.2.2.2.2.1 hf2 (by omega)
           · have hk2:=hfixC hcf
             have h2k:(⟨2,h2⟩:Fin (k+1))=⟨k,by omega⟩:=by ext;simp [hk2]
             rw [h2k]
             exact y.2.2.1.1.2.2 hcf⟩
     left_inv:=fun ⟨ra,hg,hfc,ha1,hak⟩=>by
       apply Subtype.ext;funext j
       by_cases hjk:j.1 < k
       · simp [hjk]
       · have hjlt:=j.2
         have hj:j=⟨k,by dsimp at *;omega⟩:=by ext;dsimp;omega
         have hk1:(⟨k+1-1,by omega⟩:Fin (k+1))=⟨k,by omega⟩:=by ext;dsimp
         rw [hk1] at hak
         rw [hj];simp [hak]
     right_inv:=fun ⟨a0,ra0,⟨hp0,hupA⟩,hg0,hfc0,ha0,ha1'⟩=>by
       dsimp only
       have hsub_eq : ∀ {Q:D4->(Fin k->D4)->Prop} {a₁ a₂:D4} {b₁ b₂:Fin k->D4}
           {h₁:Q a₁ b₁} {h₂:Q a₂ b₂},
           a₁=a₂->b₁=b₂->(⟨a₁,⟨b₁,h₁⟩⟩:Σ a,{ b // Q a b })=⟨a₂,⟨b₂,h₂⟩⟩:=by
         intro Q a₁ a₂ b₁ b₂ h₁ h₂ ha hb;subst ha hb;rfl
       exact hsub_eq (Q:=fun a0' ra0' =>
         (P0/\ups6 a0' a1 ak (rb ⟨k,by omega⟩) (rb0 ⟨k-1,by omega⟩) (rb0 ⟨k-2,by omega⟩)=true) /\
           Good3 ra0' rb0 rc0/\(fix2=true -> ∀ (h2:2 < k),rc0 ⟨2,h2⟩=D4.d0) /\
           ra0' ⟨k-2,by omega⟩=a0'/\ra0' ⟨k-1,by omega⟩=a1)
         (by simp [show k-2 < k by omega,ha0]) (by funext j;simp [j.2]) }
 rw [Fintype.card_congr e,Fintype.card_sigma]
 by_cases hP0:P0
 · rw [if_pos]
   · refine Finset.sum_congr rfl fun a0 _ => ?_
     by_cases hup:ups6 a0 a1 ak (rb ⟨k,by omega⟩) (rb0 ⟨k-1,by omega⟩) (rb0 ⟨k-2,by omega⟩)=true
     · rw [if_pos hup]
       apply Fintype.card_congr
       exact
         { toFun:=fun ⟨ra0,hq⟩=>⟨ra0,⟨hP0,hup⟩,hq⟩
           invFun:=fun ⟨ra0,_,hq⟩=>⟨ra0,hq⟩
           left_inv:=fun ⟨_,_⟩=>rfl
           right_inv:=fun ⟨_,_,_⟩=>rfl }
     · rw [if_neg hup]
       symm
       rw [Fintype.card_eq_zero_iff]
       exact ⟨fun ⟨_,⟨_,h⟩,_⟩=>hup h⟩
   · exact ⟨hP0.1,hP0.2.1,hP0.2.2⟩
 · rw [if_neg hP0]
   symm
   apply Finset.sum_eq_zero
   intro a0 _
   rw [Fintype.card_eq_zero_iff]
   exact ⟨fun ⟨_,⟨hp,_⟩,_⟩=>hP0 hp⟩
set_option maxHeartbeats 2000000 in
theorem solve6_val:solve6=118936:=by rfl
def finSuccEquiv (k:ℕ):(D4 × (Fin k->D4)) ≃ (Fin (k+1)->D4) where
 toFun p:=Fin.cons p.1 p.2
 invFun f:=(f 0,fun j=>f j.succ)
 left_inv:=fun ⟨_,_⟩=>Prod.ext rfl rfl
 right_inv f:=funext (Fin.cases rfl (fun _=>rfl))
open Classical in
lemma sum_fin_succ (k:ℕ) (F:(Fin (k+1)->D4)->ℕ) :
   (∑ f:Fin (k+1)->D4,F f) = ∑ d:D4,∑ f':Fin k->D4,F (Fin.cons d f'):=by
 rw [← Fintype.sum_equiv (finSuccEquiv k) (fun p=>F (Fin.cons p.1 p.2)) F (fun _=>rfl),
   Fintype.sum_prod_type]
lemma list_ofFn_cons {k:ℕ} (d:D4) (f:Fin k->D4) :
   List.ofFn (Fin.cons d f)=d :: List.ofFn f:=by
 rw [List.ofFn_succ]
 rfl
lemma sumA2_0 (t:Trie4 ℕ) (ht:AtDepth 0 t):sumA2 t=getNat t []:=by
 cases ht <;> rfl
lemma sumA2_1 (t:Trie4 ℕ) (ht:AtDepth 1 t):sumA2 t = ∑ a1:D4,getNat t [a1]:=by
 cases ht with
 | empty=>simp [sumA2,getNat]
 | node _ c0 c1 c2 c3 hc0 hc1 hc2 hc3 =>
   rw [sumA2,sumA2_0 c0 hc0,sumA2_0 c1 hc1,sumA2_0 c2 hc2,sumA2_0 c3 hc3,sum_D4]
   simp only [getNat,pickD4]
lemma sumA2_2 (t:Trie4 ℕ) (ht:AtDepth 2 t) :
   sumA2 t = ∑ a0:D4,∑ a1:D4,getNat t [a0,a1]:=by
 cases ht with
 | empty=>simp [sumA2,getNat]
 | node _ s0 s1 s2 s3 hs0 hs1 hs2 hs3 =>
   have h0:=sumA2_1 s0 hs0
   have h1:=sumA2_1 s1 hs1
   have h2:=sumA2_1 s2 hs2
   have h3:=sumA2_1 s3 hs3
   simp only [sumA2,h0,h1,h2,h3,sum_D4,getNat,pickD4]
lemma atDepth_collapseState {k:ℕ} {st:Trie4 (Trie4 ℕ)} (hst:AtDepth k st) :
   AtDepth k (collapseState st):=by
 induction hst with
 | empty k=>exact AtDepth.empty k
 | leaf tA =>
   simp only [collapseState]
   cases sumA2 tA <;> [exact AtDepth.empty 0;exact AtDepth.leaf _]
 | node k c0 c1 c2 c3 _ _ _ _ ih0 ih1 ih2 ih3 =>
   exact atDepth_mkNode ih0 ih1 ih2 ih3
lemma getNat_collapseState {k:ℕ} {st:Trie4 (Trie4 ℕ)} (hst:AtDepth k st)
   (p:List D4) (hp:p.length=k) :
   getNat (collapseState st) p=sumA2 (getLeafTrie st p):=by
 induction hst generalizing p with
 | empty k=>cases p <;> rfl
 | leaf tA =>
   cases p with
   | nil =>
     simp only [collapseState,getLeafTrie]
     cases h:sumA2 tA <;> simp [getNat,h]
   | cons=>simp at hp
 | node k c0 c1 c2 c3 _ _ _ _ ih0 ih1 ih2 ih3 =>
   cases p with
   | nil=>simp at hp
   | cons d ds =>
     simp only [List.length_cons,Nat.succ.injEq] at hp
     rw [collapseState,getNat_mkNode]
     cases d <;> simp only [pickD4,getLeafTrie]
     · exact ih0 ds hp
     · exact ih1 ds hp
     · exact ih2 ds hp
     · exact ih3 ds hp
lemma sumState_odd {m:ℕ} (sb:Trie4 (Trie4 ℕ)) (hsb:AtDepth (2 * m+1) sb) :
   sumState sb =
     ∑ e0:D4,∑ rb':Fin m->D4,∑ rc':Fin m->D4,
       sumA2 (getLeafTrie sb (e0 :: interleaveList rb' rc')):=by
 cases hsb with
 | empty =>
   simp [sumState,sumA2,getLeafTrie]
 | node _ sc0 sc1 sc2 sc3 hc0 hc1 hc2 hc3 =>
   have even_eq : ∀ (sc:Trie4 (Trie4 ℕ)),AtDepth (2 * m) sc ->
       sumState sc = ∑ rb':Fin m->D4,∑ rc':Fin m->D4,sumA2 (getLeafTrie sc (interleaveList rb' rc')):=by
     clear sc0 sc1 sc2 sc3 hc0 hc1 hc2 hc3
     induction m with
     | zero =>
       intro sc hsc
       cases hsc with
       | empty=>simp [sumState,sumA2,getLeafTrie]
       | leaf tA=>simp [sumState,interleaveList,getLeafTrie]
     | succ n ihn =>
       intro sc hsc
       cases hsc with
       | empty=>simp [sumState,sumA2,getLeafTrie]
       | node _ sb0 sb1 sb2 sb3 h0 h1 h2 h3 =>
         have odd_sub : ∀ (sb':Trie4 (Trie4 ℕ)),AtDepth (2 * n+1) sb' ->
             sumState sb' = ∑ e0:D4,∑ rb':Fin n->D4,∑ rc':Fin n->D4,
               sumA2 (getLeafTrie sb' (e0 :: interleaveList rb' rc')):=by
           intro sb' hsb'
           cases hsb' with
           | empty=>simp [sumState,sumA2,getLeafTrie]
           | node _ u0 u1 u2 u3 hu0 hu1 hu2 hu3 =>
             rw [sumState,ihn u0 hu0,ihn u1 hu1,ihn u2 hu2,ihn u3 hu3,sum_D4]
             simp only [getLeafTrie,pickD4]
         rw [sumState,odd_sub sb0 h0,odd_sub sb1 h1,odd_sub sb2 h2,odd_sub sb3 h3]
         have split_rc : ∀ d0:D4,
             (∑ rb':Fin n->D4,∑ rc:Fin (n+1)->D4,
               sumA2 (getLeafTrie (.node sb0 sb1 sb2 sb3) (interleaveList (Fin.cons d0 rb') rc))) =
             ∑ e0:D4,∑ rb':Fin n->D4,∑ rc':Fin n->D4,
               sumA2 (getLeafTrie (pickD4 d0 sb0 sb1 sb2 sb3) (e0 :: interleaveList rb' rc')):=by
           intro d0
           simp_rw [sum_fin_succ n]
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun e0 _ =>
             Finset.sum_congr rfl fun rb' _ =>
               Finset.sum_congr rfl fun rc' _ => ?_
           rw [interleaveList_cons]
           simp only [Fin.cons_zero,Fin.cons_succ,List.cons_append,List.nil_append]
           cases d0 <;> rfl
         conv_rhs=>rw [sum_fin_succ,sum_D4,split_rc .d0,split_rc .d1,split_rc .d2,split_rc .d3]
         rfl
   rw [sumState,even_eq sc0 hc0,even_eq sc1 hc1,even_eq sc2 hc2,even_eq sc3 hc3,sum_D4]
   simp only [getLeafTrie,pickD4]
lemma sumState_eq_interleave {k:ℕ} (st:Trie4 (Trie4 ℕ)) (hst:AtDepth (2 * k) st) :
   sumState st = ∑ rb:Fin k->D4,∑ rc:Fin k->D4,sumA2 (getLeafTrie st (interleaveList rb rc)):=by
 cases k with
 | zero =>
   cases hst with
   | empty=>simp [sumState,sumA2,getLeafTrie]
   | leaf tA=>simp [sumState,interleaveList,getLeafTrie]
 | succ m =>
   cases hst with
   | empty=>simp [sumState,sumA2,getLeafTrie]
   | node _ sb0 sb1 sb2 sb3 hsb0 hsb1 hsb2 hsb3 =>
     rw [sumState,sumState_odd sb0 hsb0,sumState_odd sb1 hsb1,sumState_odd sb2 hsb2,sumState_odd sb3 hsb3]
     have split_rc : ∀ d0:D4,
         (∑ rb':Fin m->D4,∑ rc:Fin (m+1)->D4,
           sumA2 (getLeafTrie (.node sb0 sb1 sb2 sb3) (interleaveList (Fin.cons d0 rb') rc))) =
         ∑ e0:D4,∑ rb':Fin m->D4,∑ rc':Fin m->D4,
           sumA2 (getLeafTrie (pickD4 d0 sb0 sb1 sb2 sb3) (e0 :: interleaveList rb' rc')):=by
       intro d0
       simp_rw [sum_fin_succ m]
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun e0 _ =>
         Finset.sum_congr rfl fun rb' _ =>
           Finset.sum_congr rfl fun rc' _ => ?_
       rw [interleaveList_cons]
       simp only [Fin.cons_zero,Fin.cons_succ,List.cons_append,List.nil_append]
       cases d0 <;> rfl
     conv_rhs=>rw [sum_fin_succ,sum_D4,split_rc .d0,split_rc .d1,split_rc .d2,split_rc .d3]
     rfl
lemma sumTrieWithPath_eq (k:ℕ) (path:List D4) (f:List D4->ℕ->ℕ) (hf0 : ∀ p,f p 0=0)
   (t:Trie4 ℕ) (ht:AtDepth k t) :
   sumTrieWithPath k path f t =
     ∑ p:Fin k->D4,f (path.reverse ++ List.ofFn p) (getNat t (List.ofFn p)):=by
 induction ht generalizing path with
 | empty k =>
   cases k with
   | zero=>simp [sumTrieWithPath,getNat,hf0]
   | succ m=>simp [sumTrieWithPath,getNat,hf0]
 | leaf v =>
   simp only [sumTrieWithPath,getNat,Fintype.sum_unique,List.ofFn_zero,List.append_nil]
 | node k c0 c1 c2 c3 hc0 hc1 hc2 hc3 ih0 ih1 ih2 ih3 =>
   rw [sumTrieWithPath,ih0 (.d0 :: path),ih1 (.d1 :: path),ih2 (.d2 :: path),ih3 (.d3 :: path)]
   rw [sum_fin_succ,sum_D4]
   have rw_d : ∀ d:D4,
       (∑ f':Fin k->D4,f ((d :: path).reverse ++ List.ofFn f') (getNat (pickD4 d c0 c1 c2 c3) (List.ofFn f'))) =
       ∑ f':Fin k->D4,f (path.reverse ++ List.ofFn (Fin.cons d f'))
         (getNat (.node c0 c1 c2 c3) (List.ofFn (Fin.cons d f'))):=by
     intro d
     refine Finset.sum_congr rfl fun f' _ => ?_
     rw [list_ofFn_cons]
     simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
     congr 1
   have h0:=rw_d .d0
   have h1:=rw_d .d1
   have h2:=rw_d .d2
   have h3:=rw_d .d3
   simp only [pickD4] at h0 h1 h2 h3
   change ((∑ f',f ((D4.d0 :: path).reverse ++ List.ofFn f') (getNat c0 (List.ofFn f'))) +
           ∑ f',f ((D4.d1 :: path).reverse ++ List.ofFn f') (getNat c1 (List.ofFn f'))) +
          (∑ f',f ((D4.d2 :: path).reverse ++ List.ofFn f') (getNat c2 (List.ofFn f'))) +
          ∑ f',f ((D4.d3 :: path).reverse ++ List.ofFn f') (getNat c3 (List.ofFn f'))=_
   rw [h0,h1,h2,h3]
lemma sum_fin_interleave {m:ℕ} (F:List D4->ℕ) :
   (∑ p:Fin (2 * m)->D4,F (List.ofFn p)) =
     ∑ rb:Fin m->D4,∑ rc:Fin m->D4,F (interleaveList rb rc):=by
 induction m generalizing F with
 | zero=>simp [interleaveList,Fintype.sum_unique]
 | succ n ih =>
   change (∑ p:Fin ((2 * n+1)+1)->D4,F (List.ofFn p))=_
   rw [sum_fin_succ (2 * n+1)]
   have step1:(∑ d:D4,∑ p':Fin (2 * n+1)->D4,F (List.ofFn (Fin.cons d p'))) =
       ∑ d:D4,∑ e:D4,∑ rb':Fin n->D4,∑ rc':Fin n->D4,
         F (d :: e :: interleaveList rb' rc'):=by
     refine Finset.sum_congr rfl fun d _ => ?_
     rw [sum_fin_succ (2 * n)]
     refine Finset.sum_congr rfl fun e _ => ?_
     simp_rw [list_ofFn_cons]
     exact ih (fun xs=>F (d :: e :: xs))
   rw [step1]
   change _ = ∑ rb:Fin (n+1)->D4,∑ rc:Fin (n+1)->D4,F (interleaveList rb rc)
   rw [sum_fin_succ n]
   refine Finset.sum_congr rfl fun d _ => ?_
   simp_rw [sum_fin_succ n]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun rb' _ =>
     Finset.sum_congr rfl fun e _ =>
       Finset.sum_congr rfl fun rc' _ => ?_
   rw [interleaveList_cons]
   simp only [Fin.cons_zero,Fin.cons_succ,List.cons_append,List.nil_append]
private lemma sum_fin_interleave_aux {m:ℕ} (inst1:Fintype (Fin (2 * m)->D4))
   (inst2:Fintype (Fin m->D4)) (F:List D4->ℕ) :
   (@Finset.univ (Fin (2 * m)->D4) inst1).sum (fun p=>F (List.ofFn p)) =
     (@Finset.univ (Fin m->D4) inst2).sum (fun rb =>
       (@Finset.univ (Fin m->D4) inst2).sum (fun rc=>F (interleaveList rb rc))):=by
 convert sum_fin_interleave F
lemma sum_fin_interleave' {m:ℕ} {inst1:Fintype (Fin (2 * m)->D4)}
   [inst2:Fintype (Fin m->D4)] (F:List D4->ℕ) :
   (@Finset.univ (Fin (2 * m)->D4) inst1).sum (fun p=>F (List.ofFn p)) =
     ∑ rb:Fin m->D4,∑ rc:Fin m->D4,F (interleaveList rb rc) :=
 sum_fin_interleave_aux inst1 inst2 F
lemma st3_spec:IsState 3 (by omega) true st3 :=
 stepK_spec true 2 (le_refl 2) false (fun _=>rfl) (fun h=>by contradiction) initK2 initK2_spec
lemma st4_spec:IsState 4 (by omega) true st4 :=
 stepK_spec false 3 (by omega) true (fun h=>by contradiction) (fun _=>by omega) st3 st3_spec
lemma st5_spec:IsState 5 (by omega) true st5 :=
 stepK_spec false 4 (by omega) true (fun h=>by contradiction) (fun _=>by omega) st4 st4_spec
lemma st6_spec:IsState 6 (by omega) true st6 :=
 stepK_spec false 5 (by omega) true (fun h=>by contradiction) (fun _=>by omega) st5 st5_spec
open Classical in
lemma getNat_collapse_state {k:ℕ} (hk:3 ≤ k) (st:Trie4 (Trie4 ℕ)) (hst:IsState k (by omega) true st)
   (rb rc:Fin k->D4) :
   getNat (collapseState st) (interleaveList rb rc) =
     if rc ⟨2,by omega⟩ = .d0 then Fintype.card { ra:Fin k->D4 // Good3 ra rb rc } else 0:=by
 rw [getNat_collapseState hst.1.1 _ (interleaveList_len rb rc)]
 rw [sumA2_2 _ (hst.1.2 _)]
 change (∑ a0:D4,∑ a1:D4,getState st (interleaveList rb rc) a0 a1)=_
 simp_rw [hst.2 rb rc]
 by_cases hrc:rc ⟨2,by omega⟩ = .d0
 · rw [if_pos hrc]
   have e : { ra:Fin k->D4 // Good3 ra rb rc } ≃
       Σ a0:D4,Σ a1:D4,{ ra:Fin k->D4 // Good3 ra rb rc /\
         (true=true -> ∀ h2:2 < k,rc ⟨2,h2⟩ = .d0) /\
         ra ⟨k-2,by omega⟩=a0/\ra ⟨k-1,by omega⟩=a1 } :=
     { toFun:=fun ⟨ra,hg⟩=>⟨ra ⟨k-2,by omega⟩,ra ⟨k-1,by omega⟩,ra,hg,fun _ _=>hrc,rfl,rfl⟩
       invFun:=fun ⟨_,_,ra,hg,_,_,_⟩=>⟨ra,hg⟩
       left_inv:=fun ⟨_,_⟩=>rfl
       right_inv:=fun ⟨a0,a1,ra,hg,hrc',ha0,ha1⟩=>by subst ha0 ha1;rfl }
   rw [Fintype.card_congr e,Fintype.card_sigma]
   simp_rw [Fintype.card_sigma]
 · rw [if_neg hrc]
   apply Finset.sum_eq_zero;intro a0 _
   apply Finset.sum_eq_zero;intro a1 _
   rw [Fintype.card_eq_zero_iff]
   exact ⟨fun x=>hrc (x.2.2.1 trivial (by omega))⟩
open Classical in
lemma good3_rot180_shift {w:ℕ} (s:D4) (ra rb rc:Fin w->D4) :
   Good3 (fun j:Fin w=>s.negShift (rc ⟨w-1-j.1,by have:=j.2;omega⟩))
         (fun j:Fin w=>s.negShift (rb ⟨w-1-j.1,by have:=j.2;omega⟩))
         (fun j:Fin w=>s.negShift (ra ⟨w-1-j.1,by have:=j.2;omega⟩))<->Good3 ra rb rc:=by
 unfold Good3
 have hrow:rows3 (fun j:Fin w=>s.negShift (rc ⟨w-1-j.1,by have:=j.2;omega⟩))
     (fun j:Fin w=>s.negShift (rb ⟨w-1-j.1,by have:=j.2;omega⟩))
     (fun j:Fin w=>s.negShift (ra ⟨w-1-j.1,by have:=j.2;omega⟩)) =
   fun i j=>s.negShift (rot180Rect (rows3 ra rb rc) i j):=by
   ext i j;fin_cases i <;> rfl
 rw [hrow,goodRect_negShift,goodRect_rot180]
open Classical in
lemma card_good3_rot180_shift {w:ℕ} (s:D4) (rb rc:Fin w->D4) :
   Fintype.card { rd:Fin w->D4 // Good3 rb rc rd } =
     Fintype.card { ra':Fin w->D4 //
       Good3 ra' (fun j=>s.negShift (rc ⟨w-1-j.1,by omega⟩))
                 (fun j=>s.negShift (rb ⟨w-1-j.1,by omega⟩)) } := by
 refine Fintype.card_congr
   { toFun:=fun ⟨rd,hg⟩ =>
       ⟨fun j=>s.negShift (rd ⟨w-1-j.1,by omega⟩),
        (good3_rot180_shift s rb rc rd).mpr hg⟩
     invFun:=fun ⟨ra',hg'⟩ =>
       ⟨fun j=>s.posShift (ra' ⟨w-1-j.1,by omega⟩),by
         rw [← good3_rot180_shift s]
         convert hg' using 1
         funext j;dsimp;rw [negShift_posShift]
         congr 1;ext;dsimp;omega⟩
     left_inv:=fun ⟨rd,_⟩=>by
       apply Subtype.ext;funext j;dsimp;rw [posShift_negShift]
       congr 1;ext;dsimp;omega
     right_inv:=fun ⟨ra',_⟩=>by
       apply Subtype.ext;funext j;dsimp;rw [negShift_posShift]
       congr 1;ext;dsimp;omega }
lemma good3_23_of_good3 {w:ℕ} {ra rb rc:Fin w->D4} (h:Good3 ra rb rc) :
   ∀ j:ℕ,∀ hj:j+2 < w,
     ups6 (rb ⟨j,by omega⟩) (rb ⟨j+1,by omega⟩) (rb ⟨j+2,hj⟩)
          (rc ⟨j+2,hj⟩) (rc ⟨j+1,by omega⟩) (rc ⟨j,by omega⟩)=true:=by
 intro j hj
 convert h.1 1 j (by omega) hj using 2 <;> rfl
lemma good3_5_iff (b c e:Fin 5->D4)
   (hbc : ∀ j:ℕ,∀ hj:j+2 < 5,ups6 (b ⟨j,by omega⟩) (b ⟨j+1,by omega⟩) (b ⟨j+2,hj⟩)
     (c ⟨j+2,hj⟩) (c ⟨j+1,by omega⟩) (c ⟨j,by omega⟩)=true) :
   Good3 b c e <->
     ups6 (b 0) (b 1) (c 1) (e 1) (e 0) (c 0)=true /\
     ups6 (c 0) (c 1) (c 2) (e 2) (e 1) (e 0)=true /\
     ups6 (b 1) (b 2) (c 2) (e 2) (e 1) (c 1)=true /\
     ups6 (c 1) (c 2) (c 3) (e 3) (e 2) (e 1)=true /\
     ups6 (b 2) (b 3) (c 3) (e 3) (e 2) (c 2)=true /\
     ups6 (c 2) (c 3) (c 4) (e 4) (e 3) (e 2)=true /\
     ups6 (b 3) (b 4) (c 4) (e 4) (e 3) (c 3)=true:=by
 constructor
 · intro hg
   have hg4:=(good3_succ (k:=4) (by omega) b c e).mp hg
   have hg3:=(good3_succ (k:=3) (by omega) _ _ _).mp hg4.1
   have hg2:=(good3_succ (k:=2) (by omega) _ _ _).mp hg3.1
   have hg1:=(good3_2 _ _ _).mp hg2.1
   refine ⟨hg1,hg2.2.2.1,hg2.2.2.2,hg3.2.2.1,hg3.2.2.2,hg4.2.2.1,hg4.2.2.2⟩
 · rintro ⟨h1,h2a,h2b,h3a,h3b,h4a,h4b⟩
   rw [good3_succ (k:=4) (by omega)]
   refine ⟨?_,hbc 2 (by omega),h4a,h4b⟩
   rw [good3_succ (k:=3) (by omega)]
   refine ⟨?_,hbc 1 (by omega),h3a,h3b⟩
   rw [good3_succ (k:=2) (by omega)]
   refine ⟨?_,hbc 0 (by omega),h2a,h2b⟩
   rw [good3_2]
   exact h1
lemma good3_6_iff (b c e:Fin 6->D4)
   (hbc : ∀ j:ℕ,∀ hj:j+2 < 6,ups6 (b ⟨j,by omega⟩) (b ⟨j+1,by omega⟩) (b ⟨j+2,hj⟩)
     (c ⟨j+2,hj⟩) (c ⟨j+1,by omega⟩) (c ⟨j,by omega⟩)=true) :
   Good3 b c e <->
     ups6 (b 0) (b 1) (c 1) (e 1) (e 0) (c 0)=true /\
     ups6 (c 0) (c 1) (c 2) (e 2) (e 1) (e 0)=true /\
     ups6 (b 1) (b 2) (c 2) (e 2) (e 1) (c 1)=true /\
     ups6 (c 1) (c 2) (c 3) (e 3) (e 2) (e 1)=true /\
     ups6 (b 2) (b 3) (c 3) (e 3) (e 2) (c 2)=true /\
     ups6 (c 2) (c 3) (c 4) (e 4) (e 3) (e 2)=true /\
     ups6 (b 3) (b 4) (c 4) (e 4) (e 3) (c 3)=true /\
     ups6 (c 3) (c 4) (c 5) (e 5) (e 4) (e 3)=true /\
     ups6 (b 4) (b 5) (c 5) (e 5) (e 4) (c 4)=true:=by
 constructor
 · intro hg
   have hg5:=(good3_succ (k:=5) (by omega) b c e).mp hg
   have hg4:=(good3_succ (k:=4) (by omega) _ _ _).mp hg5.1
   have hg3:=(good3_succ (k:=3) (by omega) _ _ _).mp hg4.1
   have hg2:=(good3_succ (k:=2) (by omega) _ _ _).mp hg3.1
   have hg1:=(good3_2 _ _ _).mp hg2.1
   refine ⟨hg1,hg2.2.2.1,hg2.2.2.2,hg3.2.2.1,hg3.2.2.2,hg4.2.2.1,hg4.2.2.2,hg5.2.2.1,hg5.2.2.2⟩
 · rintro ⟨h1,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
   rw [good3_succ (k:=5) (by omega)]
   refine ⟨?_,hbc 3 (by omega),h5a,h5b⟩
   rw [good3_succ (k:=4) (by omega)]
   refine ⟨?_,hbc 2 (by omega),h4a,h4b⟩
   rw [good3_succ (k:=3) (by omega)]
   refine ⟨?_,hbc 1 (by omega),h3a,h3b⟩
   rw [good3_succ (k:=2) (by omega)]
   refine ⟨?_,hbc 0 (by omega),h2a,h2b⟩
   rw [good3_2]
   exact h1
def trieSingleton:List D4->ℕ->Trie4 ℕ
 | [],v => .leaf v
 | d :: ds,v => .s1 d (trieSingleton ds v)
lemma atDepth_trieSingleton (p:List D4) (v:ℕ):AtDepth p.length (trieSingleton p v):=by
 induction p with
 | nil=>exact AtDepth.leaf v
 | cons d _ ih=>exact atDepth_s1 d ih
lemma getNat_trieSingleton (p q:List D4) (v:ℕ) (h:q.length=p.length) :
   getNat (trieSingleton p v) q=if q=p then v else 0:=by
 induction p generalizing q with
 | nil =>
   cases q with
   | nil=>simp [trieSingleton,getNat]
   | cons=>simp at h
 | cons d ds ih =>
   cases q with
   | nil=>simp at h
   | cons y ys =>
     simp only [List.length_cons,Nat.succ.injEq] at h
     rw [trieSingleton,getNat_s1,ih ys h]
     by_cases hdy:d=y <;> by_cases hys:ys=ds <;> simp_all [eq_comm]
lemma foldl_atDepth_merge_at {α:Type} (xs:List α) (k:ℕ) (q:List D4)
   (step:Trie4 ℕ->α->Trie4 ℕ) (δ:α->ℕ)
   (hstep : ∀ t x,AtDepth k t->AtDepth k (step t x)/\getNat (step t x) q=getNat t q+δ x)
   (t:Trie4 ℕ) (ht:AtDepth k t) :
   AtDepth k (xs.foldl step t) /\
   getNat (xs.foldl step t) q=getNat t q+(xs.map δ).sum:=by
 induction xs generalizing t with
 | nil=>simp [ht]
 | cons x rest ih =>
   rcases hstep t x ht with ⟨ht1,hget⟩
   rcases ih (step t x) ht1 with ⟨ht2,hget2⟩
   refine ⟨ht2,?_⟩
   simp only [List.foldl_cons,List.map_cons,List.sum_cons]
   rw [hget2,hget]
   omega
lemma singletonInterleaved6_eq (c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5:D4) (v:ℕ) :
   singletonInterleaved6 c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5 v =
     trieSingleton [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] v:=rfl
lemma foldl_atDepth {α:Type} (xs:List α) (k:ℕ) (step:Trie4 ℕ->α->Trie4 ℕ)
   (hstep : ∀ t x,AtDepth k t->AtDepth k (step t x)) (t:Trie4 ℕ) (ht:AtDepth k t) :
   AtDepth k (xs.foldl step t):=by
 induction xs generalizing t with
 | nil=>exact ht
 | cons x rest ih=>exact ih _ (hstep t x ht)
lemma foldl_atDepth_zero {α:Type} (xs:List α) (k:ℕ) (q:List D4)
   (step:Trie4 ℕ->α->Trie4 ℕ)
   (hstep : ∀ t x,AtDepth k t->AtDepth k (step t x)/\(getNat t q=0->getNat (step t x) q=0))
   (t:Trie4 ℕ) (ht:AtDepth k t) :
   AtDepth k (xs.foldl step t)/\(getNat t q=0->getNat (xs.foldl step t) q=0):=by
 induction xs generalizing t with
 | nil=>exact ⟨ht,fun h=>h⟩
 | cons x rest ih =>
   rcases hstep t x ht with ⟨ht1,hq1⟩
   rcases ih (step t x) ht1 with ⟨ht2,hq2⟩
   exact ⟨ht2,fun hq0=>hq2 (hq1 hq0)⟩
lemma atDepth_trieSingleton12 (c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5:D4) (v:ℕ) :
   AtDepth 12 (trieSingleton [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] v) :=
 atDepth_trieSingleton [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] v
lemma atDepth_extLeft6 (p:List D4) (t:ℕ):AtDepth 12 (extLeft6 p t):=by
 unfold extLeft6
 split
 · next b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 =>
   refine foldl_atDepth _ 12 _ (fun acc0 p0 h0 => ?_) .empty (AtDepth.empty 12)
   refine foldl_atDepth _ 12 _ (fun acc1 e2 h1 => ?_) acc0 h0
   cases ups6 b1 b2 c2 e2 p0.2 c1
   · exact h1
   · refine foldl_atDepth _ 12 _ (fun acc2 e3 h2 => ?_) acc1 h1
     cases ups6 b2 b3 c3 e3 e2 c2
     · exact h2
     · refine foldl_atDepth _ 12 _ (fun acc3 e4 h3 => ?_) acc2 h2
       cases ups6 b3 b4 c4 e4 e3 c3
       · exact h3
       · refine foldl_atDepth _ 12 _ (fun acc4 e5 h4 => ?_) acc3 h3
         cases ups6 b4 b5 c5 e5 e4 c4
         · exact h4
         · rw [singletonInterleaved6_eq]
           exact atDepth_merge Nat.add h4 (atDepth_trieSingleton12 c0 p0.1 c1 p0.2 c2 e2 c3 e3 c4 e4 c5 e5 t)
 · exact AtDepth.empty 12
lemma extLeft6_zero (p:List D4) (q:List D4) (hq:q.length=12) :
   getNat (extLeft6 p 0) q=0:=by
 unfold extLeft6
 split
 · next b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 =>
   have hq_empty:getNat .empty q=0:=by cases q <;> rfl
   refine (foldl_atDepth_zero _ 12 q _ (fun acc0 p0 h0 => ?_) .empty (AtDepth.empty 12)).2 hq_empty
   refine foldl_atDepth_zero _ 12 q _ (fun acc1 e2 h1 => ?_) acc0 h0
   cases ups6 b1 b2 c2 e2 p0.2 c1
   · exact ⟨h1,fun h=>h⟩
   · refine foldl_atDepth_zero _ 12 q _ (fun acc2 e3 h2 => ?_) acc1 h1
     cases ups6 b2 b3 c3 e3 e2 c2
     · exact ⟨h2,fun h=>h⟩
     · refine foldl_atDepth_zero _ 12 q _ (fun acc3 e4 h3 => ?_) acc2 h2
       cases ups6 b3 b4 c4 e4 e3 c3
       · exact ⟨h3,fun h=>h⟩
       · refine foldl_atDepth_zero _ 12 q _ (fun acc4 e5 h4 => ?_) acc3 h3
         cases ups6 b4 b5 c5 e5 e4 c4
         · exact ⟨h4,fun h=>h⟩
         · rw [singletonInterleaved6_eq]
           refine ⟨atDepth_merge Nat.add h4 (atDepth_trieSingleton12 _ _ _ _ _ _ _ _ _ _ _ _ 0),fun hq4 => ?_⟩
           rw [getNat_merge h4 (atDepth_trieSingleton12 _ _ _ _ _ _ _ _ _ _ _ _ 0) q hq,
               getNat_trieSingleton _ q 0 (hq.trans rfl),hq4]
           simp
 · simp [getNat]
open Classical in
lemma sum_fin5 (F:(Fin 5->D4)->ℕ) :
   (∑ e:Fin 5->D4,F e) =
     ∑ e0:D4,∑ e1:D4,∑ e2:D4,∑ e3:D4,∑ e4:D4,
       F ![e0,e1,e2,e3,e4]:=by
 rw [sum_fin_succ]
 refine Finset.sum_congr rfl fun e0 _ => ?_
 rw [sum_fin_succ]
 refine Finset.sum_congr rfl fun e1 _ => ?_
 rw [sum_fin_succ]
 refine Finset.sum_congr rfl fun e2 _ => ?_
 rw [sum_fin_succ]
 refine Finset.sum_congr rfl fun e3 _ => ?_
 rw [sum_fin_succ]
 simp only [Fintype.sum_unique]
 refine Finset.sum_congr rfl fun e4 _ => ?_
 congr 1
open Classical in
lemma sum_fin6 (F:(Fin 6->D4)->ℕ) :
   (∑ e:Fin 6->D4,F e) =
     ∑ e0:D4,∑ e1:D4,∑ e2:D4,∑ e3:D4,∑ e4:D4,∑ e5:D4,
       F ![e0,e1,e2,e3,e4,e5]:=by
 rw [sum_fin_succ]
 refine Finset.sum_congr rfl fun e0 _ => ?_
 rw [sum_fin5]
 refine Finset.sum_congr rfl fun e1 _=>Finset.sum_congr rfl fun e2 _ =>
   Finset.sum_congr rfl fun e3 _=>Finset.sum_congr rfl fun e4 _ =>
     Finset.sum_congr rfl fun e5 _ => ?_
 congr 1
open Classical in
lemma getNat_extLeft6 (b c c' e:Fin 6->D4) (t:ℕ)
   (hbc:t ≠ 0 -> ∀ j:ℕ,∀ hj:j+2 < 6,
     ups6 (b ⟨j,by omega⟩) (b ⟨j+1,by omega⟩) (b ⟨j+2,hj⟩)
          (c ⟨j+2,hj⟩) (c ⟨j+1,by omega⟩) (c ⟨j,by omega⟩)=true) :
   getNat (extLeft6 (interleaveList b c) t) (interleaveList c' e) =
     if c'=c/\Good3 b c e then t else 0:=by
 by_cases ht:t=0
 · subst ht;rw [extLeft6_zero _ _ (interleaveList_len c' e)];simp
 have hbc':=hbc ht
 let q:=interleaveList c' e
 have hlen:q.length=12:=interleaveList_len c' e
 have hq_eq : ∀ e0 e1 e2 e3 e4 e5:D4,
     q=[c 0,e0,c 1,e1,c 2,e2,c 3,e3,c 4,e4,c 5,e5] <->
     (c'=c/\e0=e 0/\e1=e 1/\e2=e 2/\e3=e 3/\e4=e 4/\e5=e 5):=by
   intro e0 e1 e2 e3 e4 e5
   change [c' 0,e 0,c' 1,e 1,c' 2,e 2,c' 3,e 3,c' 4,e 4,c' 5,e 5] =
     [c 0,e0,c 1,e1,c 2,e2,c 3,e3,c 4,e4,c 5,e5]<->_
   constructor
   · intro h
     simp only [List.cons.injEq,and_true] at h
     rcases h with ⟨h0,rfl,h1,rfl,h2,rfl,h3,rfl,h4,rfl,h5',rfl⟩
     refine ⟨funext fun j=>by fin_cases j <;> assumption,rfl,rfl,rfl,rfl,rfl,rfl⟩
   · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
     rfl
 have h5 : ∀ (acc:Trie4 ℕ) (e0 e1 e2 e3 e4:D4),AtDepth 12 acc ->
     AtDepth 12 ((getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
       match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
       | false=>acc
       | true=>Trie4.merge Nat.add acc
         (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) /\
     getNat ((getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
       match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
       | false=>acc
       | true=>Trie4.merge Nat.add acc
         (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) q =
       getNat acc q +
         if c'=c/\e0=e 0/\e1=e 1/\e2=e 2/\e3=e 3/\e4=e 4 /\
            ups6 (c 3) (c 4) (c 5) (e 5) e4 e3=true/\ups6 (b 4) (b 5) (c 5) (e 5) e4 (c 4)=true
         then t else 0:=by
   intro acc e0 e1 e2 e3 e4 hacc
   let δ5:=fun (e5:D4) =>
     if (c'=c/\e0=e 0/\e1=e 1/\e2=e 2/\e3=e 3/\e4=e 4/\e5=e 5) /\
        ups6 (b 4) (b 5) (c 5) e5 e4 (c 4)=true then t else 0
   have hfold:=foldl_atDepth_merge_at (getBC (c 3) (c 4) e3 e4 (c 5)) 12 q
     (fun acc e5 =>
       match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
       | false=>acc
       | true=>Trie4.merge Nat.add acc
         (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t))
     δ5 (fun a e5 ha=>by
     cases hup:ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) <;> (try dsimp only)
     · exact ⟨ha,by simp [δ5,hup]⟩
     · rw [singletonInterleaved6_eq]
       refine ⟨atDepth_merge Nat.add ha (atDepth_trieSingleton12 _ _ _ _ _ _ _ _ _ _ _ _ t),?_⟩
       rw [getNat_merge ha (atDepth_trieSingleton12 _ _ _ _ _ _ _ _ _ _ _ _ t) q hlen,
           getNat_trieSingleton _ q t (hlen.trans rfl)]
       congr 1
       simp only [δ5,hq_eq,hup,and_true]) acc hacc
   refine ⟨hfold.1,?_⟩
   rw [hfold.2]
   congr 1
   have hbc5:=getBC_spec (c 3) (c 4) e3 e4 (c 5)
   rw [nodup_map_sum_eq _ hbc5.1 (fun e5=>ups6 (c 3) (c 4) (c 5) e5 e4 e3=true) hbc5.2]
   rw [sum_D4]
   by_cases hc':c'=c <;> by_cases he0:e0=e 0 <;> by_cases he1:e1=e 1 <;>
     by_cases he2:e2=e 2 <;> by_cases he3:e3=e 3 <;> by_cases he4:e4=e 4
   all_goals simp only [δ5,hc',he0,he1,he2,he3,he4,true_and,false_and,↓reduceIte,
     ite_self,add_zero]
   cases e 5 <;> simp [and_assoc] <;> split_ifs <;> (try rfl) <;> exfalso <;> tauto
 have h4 : ∀ (acc:Trie4 ℕ) (e0 e1 e2 e3:D4),AtDepth 12 acc ->
     AtDepth 12 ((getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
       match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
       | false=>acc
       | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
         match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
         | false=>acc
         | true=>Trie4.merge Nat.add acc
           (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) /\
     getNat ((getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
       match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
       | false=>acc
       | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
         match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
         | false=>acc
         | true=>Trie4.merge Nat.add acc
           (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) q =
       getNat acc q +
         if c'=c/\e0=e 0/\e1=e 1/\e2=e 2/\e3=e 3 /\
            ups6 (c 2) (c 3) (c 4) (e 4) e3 e2=true/\ups6 (b 3) (b 4) (c 4) (e 4) e3 (c 3)=true /\
            ups6 (c 3) (c 4) (c 5) (e 5) (e 4) e3=true/\ups6 (b 4) (b 5) (c 5) (e 5) (e 4) (c 4)=true
         then t else 0:=by
   intro acc e0 e1 e2 e3 hacc
   let δ4:=fun (e4:D4) =>
     if (c'=c/\e0=e 0/\e1=e 1/\e2=e 2/\e3=e 3/\e4=e 4 /\
         ups6 (c 3) (c 4) (c 5) (e 5) e4 e3=true/\ups6 (b 4) (b 5) (c 5) (e 5) e4 (c 4)=true) /\
        ups6 (b 3) (b 4) (c 4) e4 e3 (c 3)=true then t else 0
   have hfold:=foldl_atDepth_merge_at (getBC (c 2) (c 3) e2 e3 (c 4)) 12 q
     (fun acc e4 =>
       match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
       | false=>acc
       | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
         match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
         | false=>acc
         | true=>Trie4.merge Nat.add acc
           (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc)
     δ4 (fun a e4 ha=>by
     cases hup:ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) <;> (try dsimp only)
     · exact ⟨ha,by simp [δ4,hup]⟩
     · rcases h5 a e0 e1 e2 e3 e4 ha with ⟨ha5,hg5⟩
       refine ⟨ha5,?_⟩
       rw [hg5];congr 1
       simp only [δ4,hup,and_true]) acc hacc
   refine ⟨hfold.1,?_⟩
   rw [hfold.2];congr 1
   have hbc4:=getBC_spec (c 2) (c 3) e2 e3 (c 4)
   rw [nodup_map_sum_eq _ hbc4.1 (fun e4=>ups6 (c 2) (c 3) (c 4) e4 e3 e2=true) hbc4.2,sum_D4]
   by_cases hc':c'=c <;> by_cases he0:e0=e 0 <;> by_cases he1:e1=e 1 <;>
     by_cases he2:e2=e 2 <;> by_cases he3:e3=e 3
   all_goals simp only [δ4,hc',he0,he1,he2,he3,true_and,false_and,↓reduceIte,
     ite_self,add_zero]
   cases e 4 <;> simp [and_assoc] <;> split_ifs <;> (try rfl) <;> exfalso <;> tauto
 have h3 : ∀ (acc:Trie4 ℕ) (e0 e1 e2:D4),AtDepth 12 acc ->
     AtDepth 12 ((getBC (c 1) (c 2) e1 e2 (c 3)).foldl (fun acc e3 =>
       match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
       | false=>acc
       | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
         match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
         | false=>acc
         | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
           match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
           | false=>acc
           | true=>Trie4.merge Nat.add acc
             (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) acc) /\
     getNat ((getBC (c 1) (c 2) e1 e2 (c 3)).foldl (fun acc e3 =>
       match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
       | false=>acc
       | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
         match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
         | false=>acc
         | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
           match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
           | false=>acc
           | true=>Trie4.merge Nat.add acc
             (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) acc) q =
       getNat acc q +
         if c'=c/\e0=e 0/\e1=e 1/\e2=e 2 /\
            ups6 (c 1) (c 2) (c 3) (e 3) e2 e1=true/\ups6 (b 2) (b 3) (c 3) (e 3) e2 (c 2)=true /\
            ups6 (c 2) (c 3) (c 4) (e 4) (e 3) e2=true/\ups6 (b 3) (b 4) (c 4) (e 4) (e 3) (c 3)=true /\
            ups6 (c 3) (c 4) (c 5) (e 5) (e 4) (e 3)=true/\ups6 (b 4) (b 5) (c 5) (e 5) (e 4) (c 4)=true
         then t else 0:=by
   intro acc e0 e1 e2 hacc
   let δ3:=fun (e3:D4) =>
     if (c'=c/\e0=e 0/\e1=e 1/\e2=e 2/\e3=e 3 /\
         ups6 (c 2) (c 3) (c 4) (e 4) e3 e2=true/\ups6 (b 3) (b 4) (c 4) (e 4) e3 (c 3)=true /\
         ups6 (c 3) (c 4) (c 5) (e 5) (e 4) e3=true/\ups6 (b 4) (b 5) (c 5) (e 5) (e 4) (c 4)=true) /\
        ups6 (b 2) (b 3) (c 3) e3 e2 (c 2)=true then t else 0
   have hfold:=foldl_atDepth_merge_at (getBC (c 1) (c 2) e1 e2 (c 3)) 12 q
     (fun acc e3 =>
       match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
       | false=>acc
       | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
         match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
         | false=>acc
         | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
           match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
           | false=>acc
           | true=>Trie4.merge Nat.add acc
             (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc)
     δ3 (fun a e3 ha=>by
     cases hup:ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) <;> (try dsimp only)
     · exact ⟨ha,by simp [δ3,hup]⟩
     · rcases h4 a e0 e1 e2 e3 ha with ⟨ha4,hg4⟩
       refine ⟨ha4,?_⟩
       rw [hg4];congr 1
       simp only [δ3,hup,and_true]) acc hacc
   refine ⟨hfold.1,?_⟩
   rw [hfold.2];congr 1
   have hbc3:=getBC_spec (c 1) (c 2) e1 e2 (c 3)
   rw [nodup_map_sum_eq _ hbc3.1 (fun e3=>ups6 (c 1) (c 2) (c 3) e3 e2 e1=true) hbc3.2,sum_D4]
   by_cases hc':c'=c <;> by_cases he0:e0=e 0 <;> by_cases he1:e1=e 1 <;> by_cases he2:e2=e 2
   all_goals simp only [δ3,hc',he0,he1,he2,true_and,false_and,↓reduceIte,ite_self,add_zero]
   cases e 3 <;> simp [and_assoc] <;> split_ifs <;> (try rfl) <;> exfalso <;> tauto
 have h2 : ∀ (acc:Trie4 ℕ) (e0 e1:D4),AtDepth 12 acc ->
     AtDepth 12 ((getBC (c 0) (c 1) e0 e1 (c 2)).foldl (fun acc e2 =>
       match ups6 (b 1) (b 2) (c 2) e2 e1 (c 1) with
       | false=>acc
       | true=>(getBC (c 1) (c 2) e1 e2 (c 3)).foldl (fun acc e3 =>
         match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
         | false=>acc
         | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
           match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
           | false=>acc
           | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
             match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
             | false=>acc
             | true=>Trie4.merge Nat.add acc
               (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) acc) acc) /\
     getNat ((getBC (c 0) (c 1) e0 e1 (c 2)).foldl (fun acc e2 =>
       match ups6 (b 1) (b 2) (c 2) e2 e1 (c 1) with
       | false=>acc
       | true=>(getBC (c 1) (c 2) e1 e2 (c 3)).foldl (fun acc e3 =>
         match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
         | false=>acc
         | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
           match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
           | false=>acc
           | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
             match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
             | false=>acc
             | true=>Trie4.merge Nat.add acc
               (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) acc) acc) q =
       getNat acc q +
         if c'=c/\e0=e 0/\e1=e 1 /\
            ups6 (c 0) (c 1) (c 2) (e 2) e1 e0=true/\ups6 (b 1) (b 2) (c 2) (e 2) e1 (c 1)=true /\
            ups6 (c 1) (c 2) (c 3) (e 3) (e 2) e1=true/\ups6 (b 2) (b 3) (c 3) (e 3) (e 2) (c 2)=true /\
            ups6 (c 2) (c 3) (c 4) (e 4) (e 3) (e 2)=true/\ups6 (b 3) (b 4) (c 4) (e 4) (e 3) (c 3)=true /\
            ups6 (c 3) (c 4) (c 5) (e 5) (e 4) (e 3)=true/\ups6 (b 4) (b 5) (c 5) (e 5) (e 4) (c 4)=true
         then t else 0:=by
   intro acc e0 e1 hacc
   let δ2:=fun (e2:D4) =>
     if (c'=c/\e0=e 0/\e1=e 1/\e2=e 2 /\
         ups6 (c 1) (c 2) (c 3) (e 3) e2 e1=true/\ups6 (b 2) (b 3) (c 3) (e 3) e2 (c 2)=true /\
         ups6 (c 2) (c 3) (c 4) (e 4) (e 3) e2=true/\ups6 (b 3) (b 4) (c 4) (e 4) (e 3) (c 3)=true /\
         ups6 (c 3) (c 4) (c 5) (e 5) (e 4) (e 3)=true/\ups6 (b 4) (b 5) (c 5) (e 5) (e 4) (c 4)=true) /\
        ups6 (b 1) (b 2) (c 2) e2 e1 (c 1)=true then t else 0
   have hfold:=foldl_atDepth_merge_at (getBC (c 0) (c 1) e0 e1 (c 2)) 12 q
     (fun acc e2 =>
       match ups6 (b 1) (b 2) (c 2) e2 e1 (c 1) with
       | false=>acc
       | true=>(getBC (c 1) (c 2) e1 e2 (c 3)).foldl (fun acc e3 =>
         match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
         | false=>acc
         | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
           match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
           | false=>acc
           | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
             match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
             | false=>acc
             | true=>Trie4.merge Nat.add acc
               (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) acc)
     δ2 (fun a e2 ha=>by
     cases hup:ups6 (b 1) (b 2) (c 2) e2 e1 (c 1) <;> (try dsimp only)
     · exact ⟨ha,by simp [δ2,hup]⟩
     · rcases h3 a e0 e1 e2 ha with ⟨ha3,hg3⟩
       refine ⟨ha3,?_⟩
       rw [hg3];congr 1
       simp only [δ2,hup,and_true]) acc hacc
   refine ⟨hfold.1,?_⟩
   rw [hfold.2];congr 1
   have hbc2:=getBC_spec (c 0) (c 1) e0 e1 (c 2)
   rw [nodup_map_sum_eq _ hbc2.1 (fun e2=>ups6 (c 0) (c 1) (c 2) e2 e1 e0=true) hbc2.2,sum_D4]
   by_cases hc':c'=c <;> by_cases he0:e0=e 0 <;> by_cases he1:e1=e 1
   all_goals simp only [δ2,hc',he0,he1,true_and,false_and,↓reduceIte,ite_self,add_zero]
   cases e 2 <;> simp [and_assoc] <;> split_ifs <;> (try rfl) <;> exfalso <;> tauto
 let δ0:=fun (p:D4 × D4) =>
   if c'=c/\p.1=e 0/\p.2=e 1 /\
      ups6 (c 0) (c 1) (c 2) (e 2) p.2 p.1=true/\ups6 (b 1) (b 2) (c 2) (e 2) p.2 (c 1)=true /\
      ups6 (c 1) (c 2) (c 3) (e 3) (e 2) p.2=true/\ups6 (b 2) (b 3) (c 3) (e 3) (e 2) (c 2)=true /\
      ups6 (c 2) (c 3) (c 4) (e 4) (e 3) (e 2)=true/\ups6 (b 3) (b 4) (c 4) (e 4) (e 3) (c 3)=true /\
      ups6 (c 3) (c 4) (c 5) (e 5) (e 4) (e 3)=true/\ups6 (b 4) (b 5) (c 5) (e 5) (e 4) (c 4)=true
   then t else 0
 have hStart:=foldl_atDepth_merge_at (get32Start (b 0) (b 1) (c 0) (c 1)) 12 q
   (fun acc (e0,e1) =>
     (getBC (c 0) (c 1) e0 e1 (c 2)).foldl (fun acc e2 =>
       match ups6 (b 1) (b 2) (c 2) e2 e1 (c 1) with
       | false=>acc
       | true=>(getBC (c 1) (c 2) e1 e2 (c 3)).foldl (fun acc e3 =>
         match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
         | false=>acc
         | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
           match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
           | false=>acc
           | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
             match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
             | false=>acc
             | true=>Trie4.merge Nat.add acc
               (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) acc) acc)
   δ0 (fun a p ha=>by
   rcases h2 a p.1 p.2 ha with ⟨ha2,hg2⟩
   refine ⟨ha2,?_⟩
   rw [hg2]) .empty (AtDepth.empty 12)
 have hext:extLeft6 (interleaveList b c) t =
     (get32Start (b 0) (b 1) (c 0) (c 1)).foldl (fun acc (e0,e1) =>
       (getBC (c 0) (c 1) e0 e1 (c 2)).foldl (fun acc e2 =>
         match ups6 (b 1) (b 2) (c 2) e2 e1 (c 1) with
         | false=>acc
         | true=>(getBC (c 1) (c 2) e1 e2 (c 3)).foldl (fun acc e3 =>
           match ups6 (b 2) (b 3) (c 3) e3 e2 (c 2) with
           | false=>acc
           | true=>(getBC (c 2) (c 3) e2 e3 (c 4)).foldl (fun acc e4 =>
             match ups6 (b 3) (b 4) (c 4) e4 e3 (c 3) with
             | false=>acc
             | true=>(getBC (c 3) (c 4) e3 e4 (c 5)).foldl (fun acc e5 =>
               match ups6 (b 4) (b 5) (c 5) e5 e4 (c 4) with
               | false=>acc
               | true=>Trie4.merge Nat.add acc
                 (singletonInterleaved6 (c 0) e0 (c 1) e1 (c 2) e2 (c 3) e3 (c 4) e4 (c 5) e5 t)) acc) acc) acc) acc) .empty:=rfl
 change getNat (extLeft6 (interleaveList b c) t) q=_
 rw [hext,hStart.2]
 have hzero:getNat .empty q=0:=rfl
 rw [hzero,zero_add]
 have hs:=get32Start_spec (b 0) (b 1) (c 0) (c 1)
 rw [nodup_map_sum_eq _ hs.1 (fun p=>ups6 (b 0) (b 1) (c 1) p.2 p.1 (c 0)=true) (fun p=>hs.2 p.1 p.2)]
 rw [Fintype.sum_prod_type]
 by_cases hc':c'=c
 · simp only [hc',true_and]
   rw [Finset.sum_eq_single (e 0)]
   · rw [Finset.sum_eq_single (e 1)]
     · have hgood:=good3_6_iff b c e hbc'
       simp only [δ0,hc',true_and,hgood]
       by_cases h0:ups6 (b 0) (b 1) (c 1) (e 1) (e 0) (c 0)=true
       · simp only [h0,↓reduceIte,true_and]
       · simp only [h0,Bool.false_eq_true,↓reduceIte,false_and]
     · intro p2 _ hp2
       split_ifs <;> simp [δ0,hp2]
     · intro h;exact absurd (Finset.mem_univ _) h
   · intro p1 _ hp1
     apply Finset.sum_eq_zero;intro p2 _
     split_ifs <;> simp [δ0,hp1]
   · intro h;exact absurd (Finset.mem_univ _) h
 · simp only [hc',false_and,↓reduceIte]
   apply Finset.sum_eq_zero;intro p1 _
   apply Finset.sum_eq_zero;intro p2 _
   split_ifs <;> simp [δ0,hc']
lemma mapMergePath_spec (k d:ℕ) (path:List D4) (f:List D4->ℕ->Trie4 ℕ)
   (hf_depth : ∀ p v,AtDepth d (f p v))
   (hf0 : ∀ p q,q.length=d->getNat (f p 0) q=0)
   (t:Trie4 ℕ) (ht:AtDepth k t) :
   AtDepth d (mapMergePath k path f t) /\
   ∀ q:List D4,q.length=d ->
     getNat (mapMergePath k path f t) q =
       ∑ p:Fin k->D4,getNat (f (path.reverse ++ List.ofFn p) (getNat t (List.ofFn p))) q:=by
 induction ht generalizing path with
 | empty k =>
   cases k with
   | zero=>exact ⟨AtDepth.empty d,fun q hq=>by simp [mapMergePath,getNat,hf0 _ q hq]⟩
   | succ m=>exact ⟨AtDepth.empty d,fun q hq=>by simp [mapMergePath,getNat,hf0 _ q hq]⟩
 | leaf v =>
   exact ⟨hf_depth _ v,fun q _=>by simp [mapMergePath,getNat,Fintype.sum_unique]⟩
 | node k c0 c1 c2 c3 hc0 hc1 hc2 hc3 ih0 ih1 ih2 ih3 =>
   rcases ih0 (.d0 :: path) with ⟨hd0,hg0⟩
   rcases ih1 (.d1 :: path) with ⟨hd1,hg1⟩
   rcases ih2 (.d2 :: path) with ⟨hd2,hg2⟩
   rcases ih3 (.d3 :: path) with ⟨hd3,hg3⟩
   refine ⟨atDepth_merge Nat.add (atDepth_merge Nat.add hd0 hd1) (atDepth_merge Nat.add hd2 hd3),fun q hq => ?_⟩
   rw [mapMergePath,getNat_merge (atDepth_merge Nat.add hd0 hd1) (atDepth_merge Nat.add hd2 hd3) q hq,
       getNat_merge hd0 hd1 q hq,getNat_merge hd2 hd3 q hq,
       hg0 q hq,hg1 q hq,hg2 q hq,hg3 q hq,sum_fin_succ,sum_D4]
   have rw_d : ∀ d':D4,
       (∑ f':Fin k->D4,getNat (f ((d' :: path).reverse ++ List.ofFn f') (getNat (pickD4 d' c0 c1 c2 c3) (List.ofFn f'))) q) =
       ∑ f':Fin k->D4,getNat (f (path.reverse ++ List.ofFn (Fin.cons d' f'))
         (getNat (.node c0 c1 c2 c3) (List.ofFn (Fin.cons d' f')))) q:=by
     intro d'
     refine Finset.sum_congr rfl fun f' _ => ?_
     rw [list_ofFn_cons]
     simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
     congr 2
   have h0:=rw_d .d0
   have h1:=rw_d .d1
   have h2:=rw_d .d2
   have h3:=rw_d .d3
   simp only [pickD4] at h0 h1 h2 h3
   rw [h0,h1,h2,h3]
   omega
lemma atDepth_leftT6:AtDepth 12 leftT6 :=
 (mapMergePath_spec 12 12 [] extLeft6 atDepth_extLeft6 extLeft6_zero top6 (atDepth_collapseState st6_spec.1.1)).1
open Classical in
lemma getNat_leftT6 (c e:Fin 6->D4) :
   getNat leftT6 (interleaveList c e) =
     Fintype.card { p:(Fin 6->D4) × (Fin 6->D4) //
       Good3 p.1 p.2 c/\Good3 p.2 c e/\c 2 = .d0 } := by
 have hm:=(mapMergePath_spec 12 12 [] extLeft6 atDepth_extLeft6 extLeft6_zero top6 (atDepth_collapseState st6_spec.1.1)).2
   (interleaveList c e) (interleaveList_len c e)
 change getNat leftT6 (interleaveList c e)=_ at hm
 rw [hm]
 simp only [List.reverse_nil,List.nil_append]
 rw [sum_fin_interleave (m:=6) (fun xs=>getNat (extLeft6 xs (getNat top6 xs)) (interleaveList c e))]
 have hterm : ∀ b c':Fin 6->D4,
     getNat (extLeft6 (interleaveList b c') (getNat top6 (interleaveList b c'))) (interleaveList c e) =
       if c=c'/\Good3 b c' e/\c' 2 = .d0 then
         Fintype.card { a:Fin 6->D4 // Good3 a b c' } else 0:=by
   intro b c'
   rw [getNat_extLeft6 b c' c e (getNat top6 (interleaveList b c'))]
   · unfold top6
     rw [getNat_collapse_state (k:=6) (by omega) st6 st6_spec b c']
     by_cases hc:c=c' <;> by_cases hg:Good3 b c' e <;> by_cases h2:c' 2 = .d0 <;>
       simp [hc,hg,h2]
   · intro hne
     unfold top6 at hne
     rw [getNat_collapse_state (k:=6) (by omega) st6 st6_spec b c'] at hne
     split_ifs at hne with h2
     · have hpos:0 < Fintype.card { a:Fin 6->D4 // Good3 a b c' } := Nat.pos_of_ne_zero hne
       rcases Fintype.card_pos_iff.mp hpos with ⟨a,ha⟩
       exact good3_23_of_good3 ha
     · exact False.elim (hne rfl)
 simp_rw [hterm]
 have hsum:(∑ b:Fin 6->D4,∑ c':Fin 6->D4,
     if c=c'/\Good3 b c' e/\c' 2 = .d0 then Fintype.card { a:Fin 6->D4 // Good3 a b c' } else 0) =
     ∑ b:Fin 6->D4,if Good3 b c e/\c 2 = .d0 then Fintype.card { a:Fin 6->D4 // Good3 a b c } else 0:=by
   refine Finset.sum_congr rfl fun b _ => ?_
   rw [Finset.sum_eq_single c]
   · by_cases hge:Good3 b c e <;> by_cases hc2:c 2 = .d0 <;> simp [hge,hc2]
   · intro c' _ hne;simp [hne.symm]
   · intro hc;exact absurd (Finset.mem_univ c) hc
 rw [hsum]
 symm
 have eqv : { p:(Fin 6->D4) × (Fin 6->D4) // Good3 p.1 p.2 c/\Good3 p.2 c e/\c 2 = .d0 } ≃
     Σ b:Fin 6->D4,{ a:Fin 6->D4 // (Good3 b c e/\c 2 = .d0)/\Good3 a b c } :=
   { toFun:=fun ⟨p,h⟩=>⟨p.2,p.1,⟨h.2.1,h.2.2⟩,h.1⟩
     invFun:=fun ⟨b,a,h⟩=>⟨(a,b),h.2,h.1.1,h.1.2⟩
     left_inv:=fun x=>by rcases x with ⟨⟨_,_⟩,_⟩;rfl
     right_inv:=fun y=>by rcases y with ⟨_,_,_⟩;rfl }
 rw [Fintype.card_congr eqv,Fintype.card_sigma]
 refine Finset.sum_congr rfl fun b _ => ?_
 by_cases hbc:Good3 b c e/\c 2 = .d0
 · rw [if_pos hbc]
   apply Fintype.card_congr
   exact
     { toFun:=fun ⟨a,_,ha⟩=>⟨a,ha⟩
       invFun:=fun ⟨a,ha⟩=>⟨a,hbc,ha⟩
       left_inv:=fun ⟨_,_,_⟩=>rfl
       right_inv:=fun ⟨_,_⟩=>rfl }
 · rw [if_neg hbc,Fintype.card_eq_zero_iff]
   exact ⟨fun ⟨_,h,_⟩=>hbc h⟩
lemma sumList_bc (x0 x1 y0 y1 x2:D4) (p:D4->Bool) (f:D4->ℕ) :
   sumList (getBC x0 x1 y0 y1 x2) (fun z=>match p z with|false=>0|true=>f z) =
     ∑ z:D4,if ups6 x0 x1 x2 z y1 y0=true/\p z=true then f z else 0:=by
 rw [sumList_eq_map_sum]
 have hbc:=getBC_spec x0 x1 y0 y1 x2
 rw [nodup_map_sum_eq _ hbc.1 (fun z=>ups6 x0 x1 x2 z y1 y0=true) hbc.2]
 refine Finset.sum_congr rfl fun z _ => ?_
 cases ups6 x0 x1 x2 z y1 y0 <;> cases p z <;> rfl
open Classical in
lemma solve5Leaf_spec (b c:Fin 5->D4) (hc2:c 2 = .d0) (t:ℕ)
   (ht:t=Fintype.card { a:Fin 5->D4 // Good3 a b c })
   (hbc:t ≠ 0 -> ∀ j:ℕ,∀ hj:j+2 < 5,
     ups6 (b ⟨j,by omega⟩) (b ⟨j+1,by omega⟩) (b ⟨j+2,hj⟩)
          (c ⟨j+2,hj⟩) (c ⟨j+1,by omega⟩) (c ⟨j,by omega⟩)=true) :
   solve5Leaf (b 0) (c 0) (b 1) (c 1) (b 2) (c 2) (b 3) (c 3) (b 4) (c 4) t =
     Fintype.card { p:(Fin 5->D4) × (Fin 5->D4) × (Fin 5->D4) //
       Good3 p.1 b c/\Good3 b c p.2.1/\Good3 c p.2.1 p.2.2 } := by
 by_cases ht0:t=0
 · subst ht0
   simp only [solve5Leaf,zero_mul]
   symm;rw [Fintype.card_eq_zero_iff]
   refine ⟨fun ⟨⟨a,_,_⟩,ha,_,_⟩ => ?_⟩
   have:0 < Fintype.card { a:Fin 5->D4 // Good3 a b c } := Fintype.card_pos_iff.mpr ⟨a,ha⟩
   omega
 have hbc':=hbc ht0
 have hrev : ∀ e0 e1 e2 e3 e4:D4,
     getPairRev5 top5 e0 e1 e2 e3 e4 (c 0) (c 1) (c 2) (c 3) (c 4) =
       Fintype.card { f:Fin 5->D4 // Good3 c ![e0,e1,e2,e3,e4] f } := by
   intro e0 e1 e2 e3 e4
   let e:Fin 5->D4 := ![e0,e1,e2,e3,e4]
   have hg:getPairRev5 top5 e0 e1 e2 e3 e4 (c 0) (c 1) (c 2) (c 3) (c 4) =
       getNat top5 [e4,c 4,e3,c 3,e2,c 2,e1,c 1,e0,c 0]:=by
     unfold getPairRev5
     exact foldl_get1_getLeaf top5 [e4,c 4,e3,c 3,e2,c 2,e1,c 1,e0,c 0]
   let er:Fin 5->D4:=fun j=>D4.d0.negShift (e ⟨5-1-j.1,by omega⟩)
   let cr:Fin 5->D4:=fun j=>D4.d0.negShift (c ⟨5-1-j.1,by omega⟩)
   have hs : ∀ x:D4,D4.d0.negShift x=x:=fun x=>by cases x <;> rfl
   have hfr:List.finRange 5=[0,1,2,3,4]:=rfl
   have hinter:[e4,c 4,e3,c 3,e2,c 2,e1,c 1,e0,c 0]=interleaveList er cr:=by
     simp [interleaveList,hfr,er,cr,hs,e]
   rw [hg,hinter]
   unfold top5
   rw [getNat_collapse_state (k:=5) (by omega) st5 st5_spec er cr]
   have hcr2:cr ⟨2,by omega⟩ = .d0:=by simp [cr,hs,hc2]
   rw [if_pos hcr2,← card_good3_rot180_shift .d0 c e]
 unfold solve5Leaf
 simp_rw [sumList_bc,hrev]
 rw [sumList_eq_map_sum]
 have hs:=get32Start_spec (b 0) (b 1) (c 0) (c 1)
 rw [nodup_map_sum_eq _ hs.1 (fun p=>ups6 (b 0) (b 1) (c 1) p.2 p.1 (c 0)=true) (fun p=>hs.2 p.1 p.2)]
 rw [Fintype.sum_prod_type]
 dsimp only
 have hsum:(∑ e0:D4,∑ e1:D4,
     if ups6 (b 0) (b 1) (c 1) e1 e0 (c 0)=true then
       ∑ e2:D4,if ups6 (c 0) (c 1) (c 2) e2 e1 e0=true/\ups6 (b 1) (b 2) (c 2) e2 e1 (c 1)=true then
         ∑ e3:D4,if ups6 (c 1) (c 2) (c 3) e3 e2 e1=true/\ups6 (b 2) (b 3) (c 3) e3 e2 (c 2)=true then
           ∑ e4:D4,if ups6 (c 2) (c 3) (c 4) e4 e3 e2=true/\ups6 (b 3) (b 4) (c 4) e4 e3 (c 3)=true then
             Fintype.card { f:Fin 5->D4 // Good3 c ![e0,e1,e2,e3,e4] f } else 0
           else 0
         else 0
     else 0) =
     ∑ e:Fin 5->D4,if Good3 b c e then Fintype.card { f:Fin 5->D4 // Good3 c e f } else 0:=by
   rw [sum_fin5]
   refine Finset.sum_congr rfl fun e0 _=>Finset.sum_congr rfl fun e1 _ => ?_
   by_cases h1:ups6 (b 0) (b 1) (c 1) e1 e0 (c 0)=true
   · simp only [h1,↓reduceIte]
     refine Finset.sum_congr rfl fun e2 _ => ?_
     by_cases h2:ups6 (c 0) (c 1) (c 2) e2 e1 e0=true/\ups6 (b 1) (b 2) (c 2) e2 e1 (c 1)=true
     · simp only [h2,↓reduceIte]
       refine Finset.sum_congr rfl fun e3 _ => ?_
       by_cases h3:ups6 (c 1) (c 2) (c 3) e3 e2 e1=true/\ups6 (b 2) (b 3) (c 3) e3 e2 (c 2)=true
       · simp only [h3,↓reduceIte]
         refine Finset.sum_congr rfl fun e4 _ => ?_
         rw [good3_5_iff b c ![e0,e1,e2,e3,e4] hbc']
         by_cases h4:ups6 (c 2) (c 3) (c 4) e4 e3 e2=true/\ups6 (b 3) (b 4) (c 4) e4 e3 (c 3)=true
         · simp [h1,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
         · simp [h4]
       · simp only [h3,↓reduceIte];symm
         apply Finset.sum_eq_zero;intro e4 _
         rw [good3_5_iff b c ![e0,e1,e2,e3,e4] hbc']
         rw [if_neg];exact fun h=>h3 ⟨h.2.2.2.1,h.2.2.2.2.1⟩
     · simp only [h2,↓reduceIte];symm
       apply Finset.sum_eq_zero;intro e3 _
       apply Finset.sum_eq_zero;intro e4 _
       rw [good3_5_iff b c ![e0,e1,e2,e3,e4] hbc']
       rw [if_neg];exact fun h=>h2 ⟨h.2.1,h.2.2.1⟩
   · simp only [h1,↓reduceIte];symm
     apply Finset.sum_eq_zero;intro e2 _
     apply Finset.sum_eq_zero;intro e3 _
     apply Finset.sum_eq_zero;intro e4 _
     rw [good3_5_iff b c ![e0,e1,e2,e3,e4] hbc']
     rw [if_neg];exact fun h=>h1 h.1
 rw [hsum,ht,Finset.mul_sum]
 have eqv : { p:(Fin 5->D4) × (Fin 5->D4) × (Fin 5->D4) //
     Good3 p.1 b c/\Good3 b c p.2.1/\Good3 c p.2.1 p.2.2 } ≃
     Σ e:Fin 5->D4,{ q:(Fin 5->D4) × (Fin 5->D4) //
       Good3 b c e/\Good3 q.1 b c/\Good3 c e q.2 } :=
   { toFun:=fun ⟨p,h⟩=>⟨p.2.1,(p.1,p.2.2),h.2.1,h.1,h.2.2⟩
     invFun:=fun ⟨e,q,h⟩=>⟨(q.1,e,q.2),h.2.1,h.1,h.2.2⟩
     left_inv:=fun x=>by rcases x with ⟨⟨_,_,_⟩,_⟩;rfl
     right_inv:=fun ⟨_,⟨_,_⟩,_⟩=>rfl }
 rw [Fintype.card_congr eqv,Fintype.card_sigma]
 refine Finset.sum_congr rfl fun e _ => ?_
 by_cases hge:Good3 b c e
 · rw [if_pos hge]
   have eqv2 : { q:(Fin 5->D4) × (Fin 5->D4) // Good3 b c e/\Good3 q.1 b c/\Good3 c e q.2 } ≃
       { a:Fin 5->D4 // Good3 a b c } × { f:Fin 5->D4 // Good3 c e f } :=
     { toFun:=fun ⟨q,h⟩=>⟨⟨q.1,h.2.1⟩,⟨q.2,h.2.2⟩⟩
       invFun:=fun ⟨a,f⟩=>⟨(a.1,f.1),hge,a.2,f.2⟩
       left_inv:=fun x=>by rcases x with ⟨⟨_,_⟩,_⟩;rfl
       right_inv:=fun ⟨⟨_,_⟩,⟨_,_⟩⟩=>rfl }
   rw [Fintype.card_congr eqv2,Fintype.card_prod]
 · rw [if_neg hge,mul_zero]
   symm;rw [Fintype.card_eq_zero_iff]
   exact ⟨fun ⟨_,h,_,_⟩=>hge h⟩
end PartB
section BaseTheorems
open PartB
def rows3_equiv (w:ℕ) :
   (Fin 3->Fin w->D4) ≃ (Fin w->D4) × (Fin w->D4) × (Fin w->D4) where
 toFun g:=(g 0,g 1,g 2)
 invFun p:=rows3 p.1 p.2.1 p.2.2
 left_inv g:=by ext i j;fin_cases i <;> rfl
 right_inv:=fun ⟨_,_,_⟩=>Prod.ext rfl (Prod.ext rfl rfl)
def rows4_equiv (w:ℕ) :
   (Fin 4->Fin w->D4) ≃ (Fin w->D4) × (Fin w->D4) × (Fin w->D4) × (Fin w->D4) where
 toFun g:=(g 0,g 1,g 2,g 3)
 invFun p i:=match i.1 with|0=>p.1|1=>p.2.1|2=>p.2.2.1|_=>p.2.2.2
 left_inv g:=by ext i j;fin_cases i <;> rfl
 right_inv:=fun ⟨_,_,_,_⟩=>Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))
def rows5_equiv (w:ℕ) :
   (Fin 5->Fin w->D4) ≃
     (Fin w->D4) × (Fin w->D4) × (Fin w->D4) × (Fin w->D4) × (Fin w->D4) where
 toFun g:=(g 0,g 1,g 2,g 3,g 4)
 invFun p i:=match i.1 with|0=>p.1|1=>p.2.1|2=>p.2.2.1|3=>p.2.2.2.1|_=>p.2.2.2.2
 left_inv g:=by ext i j;fin_cases i <;> rfl
 right_inv:=fun ⟨_,_,_,_,_⟩=>Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl)))
def rows6_equiv (w:ℕ) :
   (Fin 6->Fin w->D4) ≃
     (Fin w->D4) × (Fin w->D4) × (Fin w->D4) × (Fin w->D4) × (Fin w->D4) × (Fin w->D4) where
 toFun g:=(g 0,g 1,g 2,g 3,g 4,g 5)
 invFun p i:=match i.1 with
   | 0=>p.1|1=>p.2.1|2=>p.2.2.1|3=>p.2.2.2.1|4=>p.2.2.2.2.1|_=>p.2.2.2.2.2
 left_inv g:=by ext i j;fin_cases i <;> rfl
 right_inv:=fun ⟨_,_,_,_,_,_⟩=>Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))))
open Classical in
theorem a_1_eq:a 1=256:=by
 rw [a_eq_card_goodRect]
 have hall : ∀ g:Fin 2->Fin 2->D4,GoodRect g:=by
   intro g;exact ⟨fun i j hi hj=>by omega,fun i j hi hj=>by omega⟩
 have e : { g:Fin 2->Fin 2->D4 // GoodRect g } ≃ (Fin 2->Fin 2->D4) :=
   { toFun:=fun ⟨g,_⟩=>g
     invFun:=fun g=>⟨g,hall g⟩
     left_inv:=fun ⟨_,_⟩=>rfl
     right_inv:=fun _=>rfl }
 rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,card_D4]
 decide
open Classical in
theorem a_2_eq:a 2=1060:=by
 rw [a_eq_card_goodRect,card_goodRect_shift (r0:=2) (c0:=2),← solve3_val,solve3]
 apply congrArg (4 * ·)
 rw [sumState_eq_interleave st3 st3_spec.1.1]
 have hsum:(∑ rb:Fin 3->D4,∑ rc:Fin 3->D4,sumA2 (getLeafTrie st3 (interleaveList rb rc))) =
     ∑ rb:Fin 3->D4,∑ rc:Fin 3->D4,∑ a0:D4,∑ a1:D4,
       Fintype.card { ra:Fin 3->D4 // Good3 ra rb rc/\(true=true -> ∀ h2:2 < 3,rc ⟨2,h2⟩ = .d0) /\
         ra ⟨3-2,by omega⟩=a0/\ra ⟨3-1,by omega⟩=a1 } := by
   refine Finset.sum_congr rfl fun rb _=>Finset.sum_congr rfl fun rc _ => ?_
   rw [sumA2_2 _ (st3_spec.1.2 _)]
   refine Finset.sum_congr rfl fun a0 _=>Finset.sum_congr rfl fun a1 _ => ?_
   exact st3_spec.2 rb rc a0 a1
 rw [hsum]
 have e : { g:Fin 3->Fin 3->D4 // GoodRect g/\g 2 2 = .d0 } ≃
     Σ rb:Fin 3->D4,Σ rc:Fin 3->D4,Σ a0:D4,Σ a1:D4,
       { ra:Fin 3->D4 // Good3 ra rb rc/\(true=true -> ∀ h2:2 < 3,rc ⟨2,h2⟩ = .d0) /\
         ra ⟨3-2,by omega⟩=a0/\ra ⟨3-1,by omega⟩=a1 } :=
   { toFun:=fun ⟨g,hg,hg2⟩ =>
       have hsp:Good3 (g 0) (g 1) (g 2):=by
         have:=(goodRect_split (by omega) g).mp hg ⟨0,by omega⟩
         simpa [Good3] using this
       ⟨g 1,g 2,g 0 1,g 0 2,g 0,hsp,fun _ h2=>by
         have:(⟨2,h2⟩:Fin 3)=2:=rfl
         rw [this];exact hg2,rfl,rfl⟩
     invFun:=fun ⟨rb,rc,a0,a1,ra,hg,hrc,_,_⟩ =>
       ⟨rows3 ra rb rc,(goodRect_split (by omega) (rows3 ra rb rc)).mpr (fun i=>by
         have:i=⟨0,by omega⟩:=by ext;omega
         subst this;simpa [Good3] using hg),hrc rfl (by omega)⟩
     left_inv:=fun ⟨g,_,_⟩=>by
       apply Subtype.ext;ext i j;fin_cases i <;> rfl
     right_inv:=fun ⟨rb,rc,a0,a1,ra,hg,hrc,ha0,ha1⟩=>by
       have ha0':ra 1=a0:=ha0
       have ha1':ra 2=a1:=ha1
       subst ha0' ha1';rfl }
 rw [Fintype.card_congr e,Fintype.card_sigma]
 simp_rw [Fintype.card_sigma]
open Classical in
theorem a_3_eq:a 3=5136:=by
 rw [a_eq_card_goodRect,card_goodRect_shift (r0:=2) (c0:=2),← solve4_val,solve4]
 apply congrArg (4 * ·)
 rw [sumTrieWithPath_eq (2 * 4) [] _ (fun p=>by split <;> simp) top4 (atDepth_collapseState st4_spec.1.1)]
 simp only [List.reverse_nil,List.nil_append]
 let F4:List D4->ℕ:=fun xs=>match xs with
   | [b0,c0,b1,c1,b2,c2,b3,c3] =>
     getNat top4 [b0,c0,b1,c1,b2,c2,b3,c3] *
       getPairRev4 top4 (b1.negShift c0) (b1.negShift c1) (b1.negShift c2) (b1.negShift c3)
         (b1.negShift b0) (b1.negShift b1) (b1.negShift b2) (b1.negShift b3)
   | _=>0
 trans (∑ p:Fin (2 * 4)->D4,F4 (List.ofFn p))
 swap
 · refine Finset.sum_congr rfl fun p _ => ?_
   have hl:(List.ofFn p).length=8:=List.length_ofFn
   rcases List.ofFn p with _|⟨d0,_|⟨d1,_|⟨d2,_|⟨d3,_|⟨d4,_|⟨d5,_|⟨d6,_|⟨d7,_|r⟩⟩⟩⟩⟩⟩⟩⟩ <;>
     simp [F4] at hl ⊢
 rw [sum_fin_interleave' (m:=4) F4]
 dsimp only [F4]
 have hterm : ∀ rb rc:Fin 4->D4,
     (match interleaveList rb rc with
      | [b0,c0,b1,c1,b2,c2,b3,c3] =>
        getNat top4 [b0,c0,b1,c1,b2,c2,b3,c3] *
          getPairRev4 top4 (b1.negShift c0) (b1.negShift c1) (b1.negShift c2) (b1.negShift c3)
            (b1.negShift b0) (b1.negShift b1) (b1.negShift b2) (b1.negShift b3)
      | _=>0) =
     if rc 2 = .d0 then
       Fintype.card { ra:Fin 4->D4 // Good3 ra rb rc } *
       Fintype.card { rd:Fin 4->D4 // Good3 rb rc rd }
     else 0:=by
   intro rb rc
   change getNat top4 (interleaveList rb rc) *
       getPairRev4 top4 ((rb 1).negShift (rc 0)) ((rb 1).negShift (rc 1)) ((rb 1).negShift (rc 2)) ((rb 1).negShift (rc 3))
         ((rb 1).negShift (rb 0)) ((rb 1).negShift (rb 1)) ((rb 1).negShift (rb 2)) ((rb 1).negShift (rb 3))=_
   unfold top4
   rw [getNat_collapse_state (k:=4) (by omega) st4 st4_spec rb rc]
   by_cases hrc2:rc 2 = .d0
   · have hrc2':rc ⟨2,by omega⟩ = .d0:=hrc2
     rw [if_pos hrc2',if_pos hrc2]
     congr 1
     let rb':Fin 4->D4:=fun j=>(rb 1).negShift (rc ⟨3-j.1,by omega⟩)
     let rc':Fin 4->D4:=fun j=>(rb 1).negShift (rb ⟨3-j.1,by omega⟩)
     have hget:getPairRev4 (collapseState st4) ((rb 1).negShift (rc 0)) ((rb 1).negShift (rc 1))
           ((rb 1).negShift (rc 2)) ((rb 1).negShift (rc 3))
           ((rb 1).negShift (rb 0)) ((rb 1).negShift (rb 1)) ((rb 1).negShift (rb 2)) ((rb 1).negShift (rb 3)) =
         getNat (collapseState st4) (interleaveList rb' rc'):=by
       unfold getPairRev4
       exact foldl_get1_getLeaf (collapseState st4) (interleaveList rb' rc')
     rw [hget,getNat_collapse_state (k:=4) (by omega) st4 st4_spec rb' rc']
     have hrc'2:rc' ⟨2,by omega⟩ = .d0:=negShift_self (rb 1)
     rw [if_pos hrc'2,card_good3_rot180_shift (rb 1) rb rc]
   · have hrc2':rc ⟨2,by omega⟩ ≠ .d0:=hrc2
     rw [if_neg hrc2',if_neg hrc2,zero_mul]
 simp_rw [hterm]
 have e : { g:Fin 4->Fin 4->D4 // GoodRect g/\g 2 2 = .d0 } ≃
     Σ p:(Fin 4->D4) × (Fin 4->D4),
       { q:(Fin 4->D4) × (Fin 4->D4) // p.2 2 = .d0/\Good3 q.1 p.1 p.2/\Good3 p.1 p.2 q.2 } :=
   { toFun:=fun ⟨g,hg,hg2⟩ =>
       have hsp:=(goodRect_split (by omega) g).mp hg
       ⟨(g 1,g 2),(g 0,g 3),hg2,
         by simpa [Good3] using hsp ⟨0,by omega⟩,
         by simpa [Good3] using hsp ⟨1,by omega⟩⟩
     invFun:=fun ⟨⟨rb,rc⟩,⟨ra,rd⟩,hrc2,h1,h2⟩ =>
       let g:=(rows4_equiv 4).symm (ra,rb,rc,rd)
       ⟨g,(goodRect_split (by omega) g).mpr (fun i=>by
         fin_cases i
         · simpa [Good3,g,rows4_equiv] using h1
         · simpa [Good3,g,rows4_equiv] using h2),hrc2⟩
     left_inv:=fun ⟨g,_,_⟩=>by
       apply Subtype.ext;ext i j;fin_cases i <;> rfl
     right_inv:=fun ⟨⟨_,_⟩,⟨_,_⟩,_,_,_⟩=>rfl }
 rw [Fintype.card_congr e,Fintype.card_sigma,Fintype.sum_prod_type]
 symm
 refine Finset.sum_congr rfl fun rb _=>Finset.sum_congr rfl fun rc _ => ?_
 by_cases hrc2:rc 2 = .d0
 · rw [if_pos hrc2]
   have e2 : { q:(Fin 4->D4) × (Fin 4->D4) // rc 2 = .d0/\Good3 q.1 rb rc/\Good3 rb rc q.2 } ≃
       { ra:Fin 4->D4 // Good3 ra rb rc } × { rd:Fin 4->D4 // Good3 rb rc rd } :=
     { toFun:=fun x=>⟨⟨x.1.1,x.2.2.1⟩,⟨x.1.2,x.2.2.2⟩⟩
       invFun:=fun x=>⟨(x.1.1,x.2.1),hrc2,x.1.2,x.2.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   rw [Fintype.card_congr e2,Fintype.card_prod]
 · rw [if_neg hrc2]
   symm
   rw [Fintype.card_eq_zero_iff]
   exact ⟨fun ⟨_,h,_⟩=>hrc2 h⟩
open Classical in
theorem a_4_eq:a 4=32920:=by
 rw [a_eq_card_goodRect,card_goodRect_shift (r0:=2) (c0:=2),← solve5_val,solve5]
 apply congrArg (4 * ·)
 rw [sumTrieWithPath_eq (2 * 5) [] _ (fun p=>by split <;> simp [solve5Leaf])
   top5 (atDepth_collapseState st5_spec.1.1)]
 simp only [List.reverse_nil,List.nil_append]
 let F5:List D4->ℕ:=fun xs=>match xs with
   | [b0,c0,b1,c1,b2,c2,b3,c3,b4,c4] =>
     solve5Leaf b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 (getNat top5 [b0,c0,b1,c1,b2,c2,b3,c3,b4,c4])
   | _=>0
 trans (∑ p:Fin (2 * 5)->D4,F5 (List.ofFn p))
 swap
 · refine Finset.sum_congr rfl fun p _ => ?_
   have hl:(List.ofFn p).length=10:=List.length_ofFn
   rcases List.ofFn p with _|⟨d0,_|⟨d1,_|⟨d2,_|⟨d3,_|⟨d4,_|⟨d5,_|⟨d6,_|⟨d7,_|⟨d8,_|⟨d9,_|r⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
     simp [F5] at hl ⊢
 rw [sum_fin_interleave' (m:=5) F5]
 dsimp only [F5]
 have hterm : ∀ b c:Fin 5->D4,
     (match interleaveList b c with
      | [b0,c0,b1,c1,b2,c2,b3,c3,b4,c4] =>
        solve5Leaf b0 c0 b1 c1 b2 c2 b3 c3 b4 c4 (getNat top5 [b0,c0,b1,c1,b2,c2,b3,c3,b4,c4])
      | _=>0) =
     if c 2 = .d0 then
       Fintype.card { p:(Fin 5->D4) × (Fin 5->D4) × (Fin 5->D4) //
         Good3 p.1 b c/\Good3 b c p.2.1/\Good3 c p.2.1 p.2.2 }
     else 0:=by
   intro b c
   change solve5Leaf (b 0) (c 0) (b 1) (c 1) (b 2) (c 2) (b 3) (c 3) (b 4) (c 4)
       (getNat top5 (interleaveList b c))=_
   by_cases hc2:c 2 = .d0
   · have hc2':c ⟨2,by omega⟩ = .d0:=hc2
     rw [if_pos hc2]
     refine solve5Leaf_spec b c hc2 (getNat top5 (interleaveList b c)) ?_ ?_
     · unfold top5;rw [getNat_collapse_state (k:=5) (by omega) st5 st5_spec b c,if_pos hc2']
     · intro hne
       unfold top5 at hne
       rw [getNat_collapse_state (k:=5) (by omega) st5 st5_spec b c,if_pos hc2'] at hne
       have hpos:0 < Fintype.card { a:Fin 5->D4 // Good3 a b c } := Nat.pos_of_ne_zero hne
       rcases Fintype.card_pos_iff.mp hpos with ⟨a,ha⟩
       exact good3_23_of_good3 ha
   · have hc2':c ⟨2,by omega⟩ ≠ .d0:=hc2
     rw [if_neg hc2]
     unfold top5
     rw [getNat_collapse_state (k:=5) (by omega) st5 st5_spec b c,if_neg hc2']
     simp [solve5Leaf]
 simp_rw [hterm]
 have e : { g:Fin 5->Fin 5->D4 // GoodRect g/\g 2 2 = .d0 } ≃
     Σ p:(Fin 5->D4) × (Fin 5->D4),
       { q:(Fin 5->D4) × (Fin 5->D4) × (Fin 5->D4) //
         p.2 2 = .d0/\Good3 q.1 p.1 p.2/\Good3 p.1 p.2 q.2.1/\Good3 p.2 q.2.1 q.2.2 } :=
   { toFun:=fun ⟨g,hg,hg2⟩ =>
       have hsp:=(goodRect_split (by omega) g).mp hg
       ⟨(g 1,g 2),(g 0,g 3,g 4),hg2,
         by simpa [Good3] using hsp ⟨0,by omega⟩,
         by simpa [Good3] using hsp ⟨1,by omega⟩,
         by simpa [Good3] using hsp ⟨2,by omega⟩⟩
     invFun:=fun ⟨⟨b,c⟩,⟨a,d,f⟩,hc2,h1,h2,h3⟩ =>
       let g:=(rows5_equiv 5).symm (a,b,c,d,f)
       ⟨g,(goodRect_split (by omega) g).mpr (fun i=>by
         fin_cases i
         · simpa [Good3,g,rows5_equiv] using h1
         · simpa [Good3,g,rows5_equiv] using h2
         · simpa [Good3,g,rows5_equiv] using h3),hc2⟩
     left_inv:=fun ⟨g,_,_⟩=>by
       apply Subtype.ext;ext i j;fin_cases i <;> rfl
     right_inv:=fun ⟨⟨_,_⟩,⟨_,_,_⟩,_,_,_,_⟩=>rfl }
 rw [Fintype.card_congr e,Fintype.card_sigma,Fintype.sum_prod_type]
 symm
 refine Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun c _ => ?_
 by_cases hc2:c 2 = .d0
 · rw [if_pos hc2]
   apply Fintype.card_congr
   exact
     { toFun:=fun x=>⟨x.1,hc2,x.2.1,x.2.2.1,x.2.2.2⟩
       invFun:=fun x=>⟨x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
 · rw [if_neg hc2]
   symm;rw [Fintype.card_eq_zero_iff]
   exact ⟨fun ⟨_,h,_⟩=>hc2 h⟩
open Classical in
theorem a_5_eq:a 5=118936:=by
 rw [a_eq_card_goodRect,card_goodRect_shift (r0:=2) (c0:=2),← solve6_val,solve6]
 apply congrArg (4 * ·)
 rw [sumTrieWithPath_eq (2 * 6) [] _ (fun p=>by split <;> simp) leftT6 atDepth_leftT6]
 simp only [List.reverse_nil,List.nil_append]
 let F6:List D4->ℕ:=fun xs=>match xs with
   | [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] =>
     getNat leftT6 [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] *
       getPair6 leftT6
         (e3.negShift e5) (e3.negShift e4) (e3.negShift e3) (e3.negShift e2) (e3.negShift e1) (e3.negShift e0)
         (e3.negShift c5) (e3.negShift c4) (e3.negShift c3) (e3.negShift c2) (e3.negShift c1) (e3.negShift c0)
   | _=>0
 trans (∑ p:Fin (2 * 6)->D4,F6 (List.ofFn p))
 swap
 · refine Finset.sum_congr rfl fun p _ => ?_
   have hl:(List.ofFn p).length=12:=List.length_ofFn
   rcases List.ofFn p with _|⟨d0,_|⟨d1,_|⟨d2,_|⟨d3,_|⟨d4,_|⟨d5,_|⟨d6,_|⟨d7,_|⟨d8,_|⟨d9,_|⟨d10,_|⟨d11,_|r⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
     simp [F6] at hl ⊢
 rw [sum_fin_interleave' (m:=6) F6]
 dsimp only [F6]
 clear F6
 have hterm : ∀ c e:Fin 6->D4,
     (match interleaveList c e with
      | [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] =>
        getNat leftT6 [c0,e0,c1,e1,c2,e2,c3,e3,c4,e4,c5,e5] *
          getPair6 leftT6
            (e3.negShift e5) (e3.negShift e4) (e3.negShift e3) (e3.negShift e2) (e3.negShift e1) (e3.negShift e0)
            (e3.negShift c5) (e3.negShift c4) (e3.negShift c3) (e3.negShift c2) (e3.negShift c1) (e3.negShift c0)
      | _=>0) =
     if c 2 = .d0 then
       Fintype.card { q:(Fin 6->D4) × (Fin 6->D4) // Good3 q.1 q.2 c/\Good3 q.2 c e } *
       Fintype.card { r:(Fin 6->D4) × (Fin 6->D4) // Good3 c e r.1/\Good3 e r.1 r.2 }
     else 0:=by
   intro c e
   change getNat leftT6 (interleaveList c e) *
       getPair6 leftT6
         ((e 3).negShift (e 5)) ((e 3).negShift (e 4)) ((e 3).negShift (e 3))
         ((e 3).negShift (e 2)) ((e 3).negShift (e 1)) ((e 3).negShift (e 0))
         ((e 3).negShift (c 5)) ((e 3).negShift (c 4)) ((e 3).negShift (c 3))
         ((e 3).negShift (c 2)) ((e 3).negShift (c 1)) ((e 3).negShift (c 0))=_
   rw [getNat_leftT6 c e]
   by_cases hc2:c 2 = .d0
   · rw [if_pos hc2]
     have hl:Fintype.card { q:(Fin 6->D4) × (Fin 6->D4) // Good3 q.1 q.2 c/\Good3 q.2 c e/\c 2 = .d0 } =
         Fintype.card { q:(Fin 6->D4) × (Fin 6->D4) // Good3 q.1 q.2 c/\Good3 q.2 c e } := by
       apply Fintype.card_congr
       exact
         { toFun:=fun x=>⟨x.1,x.2.1,x.2.2.1⟩
           invFun:=fun x=>⟨x.1,x.2.1,x.2.2,hc2⟩
           left_inv:=fun _=>rfl
           right_inv:=fun _=>rfl }
     rw [hl]
     apply congrArg (Fintype.card { q:(Fin 6->D4) × (Fin 6->D4) // Good3 q.1 q.2 c/\Good3 q.2 c e } * ·)
     let c':Fin 6->D4:=fun j=>(e 3).negShift (e ⟨5-j.1,by omega⟩)
     let e':Fin 6->D4:=fun j=>(e 3).negShift (c ⟨5-j.1,by omega⟩)
     have hget:getPair6 leftT6
           ((e 3).negShift (e 5)) ((e 3).negShift (e 4)) ((e 3).negShift (e 3))
           ((e 3).negShift (e 2)) ((e 3).negShift (e 1)) ((e 3).negShift (e 0))
           ((e 3).negShift (c 5)) ((e 3).negShift (c 4)) ((e 3).negShift (c 3))
           ((e 3).negShift (c 2)) ((e 3).negShift (c 1)) ((e 3).negShift (c 0)) =
         getNat leftT6 (interleaveList c' e'):=by
       rw [getPair6_eq leftT6]
       apply congrArg (getNat leftT6)
       rfl
     rw [hget,getNat_leftT6 c' e']
     have hc'2:c' 2 = .d0:=negShift_self (e 3)
     have hrev_inv : ∀ (r:Fin 6->D4),
         (fun j:Fin 6=>(e 3).negShift ((e 3).posShift (r ⟨5-(⟨6-1-j.1,by have:=j.2;omega⟩:Fin 6).1,by omega⟩)))=r:=by
       intro r;funext j;dsimp;rw [negShift_posShift];apply congrArg r;ext;dsimp;omega
     apply Fintype.card_congr
     exact
       { toFun:=fun x =>
           ⟨(fun j=>(e 3).posShift (x.1.2 ⟨5-j.1,by omega⟩),
             fun j=>(e 3).posShift (x.1.1 ⟨5-j.1,by omega⟩)),
            by rw [← good3_rot180_shift (e 3),hrev_inv x.1.2];exact x.2.2.1,
            by rw [← good3_rot180_shift (e 3),hrev_inv x.1.1,hrev_inv x.1.2];exact x.2.1⟩
         invFun:=fun x =>
           ⟨(fun j=>(e 3).negShift (x.1.2 ⟨5-j.1,by omega⟩),
             fun j=>(e 3).negShift (x.1.1 ⟨5-j.1,by omega⟩)),
            (good3_rot180_shift (e 3) e x.1.1 x.1.2).mpr x.2.2,
            (good3_rot180_shift (e 3) c e x.1.1).mpr x.2.1,hc'2⟩
         left_inv:=fun _=>by
           apply Subtype.ext;apply Prod.ext <;> funext j <;> dsimp <;> rw [negShift_posShift] <;>
             apply congrArg _ <;> ext <;> dsimp <;> have:=j.2 <;> omega
         right_inv:=fun _=>by
           apply Subtype.ext;apply Prod.ext <;> funext j <;> dsimp <;> rw [posShift_negShift] <;>
             apply congrArg _ <;> ext <;> dsimp <;> have:=j.2 <;> omega }
   · rw [if_neg hc2]
     have h0:Fintype.card { q:(Fin 6->D4) × (Fin 6->D4) // Good3 q.1 q.2 c/\Good3 q.2 c e/\c 2 = .d0 } = 0:=by
       rw [Fintype.card_eq_zero_iff]
       exact ⟨fun ⟨_,_,_,h⟩=>hc2 h⟩
     rw [h0,zero_mul]
 simp_rw [hterm]
 have e : { g:Fin 6->Fin 6->D4 // GoodRect g/\g 2 2 = .d0 } ≃
     Σ p:(Fin 6->D4) × (Fin 6->D4),
       { q:(Fin 6->D4) × (Fin 6->D4) × (Fin 6->D4) × (Fin 6->D4) //
         p.1 2 = .d0/\Good3 q.1 q.2.1 p.1/\Good3 q.2.1 p.1 p.2 /\
         Good3 p.1 p.2 q.2.2.1/\Good3 p.2 q.2.2.1 q.2.2.2 } :=
   { toFun:=fun ⟨g,hg,hg2⟩ =>
       have hsp:=(goodRect_split (by omega) g).mp hg
       ⟨(g 2,g 3),(g 0,g 1,g 4,g 5),hg2,
         by simpa [Good3] using hsp ⟨0,by omega⟩,
         by simpa [Good3] using hsp ⟨1,by omega⟩,
         by simpa [Good3] using hsp ⟨2,by omega⟩,
         by simpa [Good3] using hsp ⟨3,by omega⟩⟩
     invFun:=fun ⟨⟨c,e⟩,⟨a,b,f,k⟩,hc2,h1,h2,h3,h4⟩ =>
       let g:=(rows6_equiv 6).symm (a,b,c,e,f,k)
       ⟨g,(goodRect_split (by omega) g).mpr (fun i=>by
         fin_cases i
         · simpa [Good3,g,rows6_equiv] using h1
         · simpa [Good3,g,rows6_equiv] using h2
         · simpa [Good3,g,rows6_equiv] using h3
         · simpa [Good3,g,rows6_equiv] using h4),hc2⟩
     left_inv:=fun ⟨g,_,_⟩=>by
       apply Subtype.ext;ext i j;fin_cases i <;> rfl
     right_inv:=fun ⟨⟨_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_⟩=>rfl }
 rw [Fintype.card_congr e,Fintype.card_sigma,Fintype.sum_prod_type]
 symm
 refine Finset.sum_congr rfl fun c _=>Finset.sum_congr rfl fun e _ => ?_
 by_cases hc2:c 2 = .d0
 · rw [if_pos hc2]
   have e2 : { q:(Fin 6->D4) × (Fin 6->D4) × (Fin 6->D4) × (Fin 6->D4) //
         c 2 = .d0/\Good3 q.1 q.2.1 c/\Good3 q.2.1 c e /\
         Good3 c e q.2.2.1/\Good3 e q.2.2.1 q.2.2.2 } ≃
       { q:(Fin 6->D4) × (Fin 6->D4) // Good3 q.1 q.2 c/\Good3 q.2 c e } ×
       { r:(Fin 6->D4) × (Fin 6->D4) // Good3 c e r.1/\Good3 e r.1 r.2 } :=
     { toFun:=fun x=>⟨⟨(x.1.1,x.1.2.1),x.2.2.1,x.2.2.2.1⟩,⟨(x.1.2.2.1,x.1.2.2.2),x.2.2.2.2.1,x.2.2.2.2.2⟩⟩
       invFun:=fun x=>⟨(x.1.1.1,x.1.1.2,x.2.1.1,x.2.1.2),hc2,x.1.2.1,x.1.2.2,x.2.2.1,x.2.2.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
   rw [Fintype.card_congr e2,Fintype.card_prod]
 · rw [if_neg hc2]
   symm;rw [Fintype.card_eq_zero_iff]
   exact ⟨fun ⟨_,h,_⟩=>hc2 h⟩
end BaseTheorems
end OMA.S_oeis_a206198
namespace OMA.S_oeis_a206198.PartA
open OMA.S_oeis_a206198
def lt1 (x y:ℕ):ℕ:=if x < y then 1 else 0
def ups6 (a b c d e f:ℕ):Bool :=
 lt1 a b+lt1 b c+lt1 c d+lt1 d e+lt1 e f+lt1 f a == 1
lemma ups_eq (c:ℕ->ℕ) :
   ups c=lt1 (c 0) (c 1)+lt1 (c 1) (c 2)+lt1 (c 2) (c 3) +
           lt1 (c 3) (c 4)+lt1 (c 4) (c 5)+lt1 (c 5) (c 0):=by
 unfold ups lt1
 rw [Finset.card_filter]
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
lemma ups_eq_one_iff_ups6 (c:ℕ->ℕ) :
   ups c=1<->ups6 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)=true:=by
 rw [ups_eq,ups6,beq_iff_eq]
def GoodRect (H W:ℕ) (g:ℕ->ℕ->ℕ):Prop :=
 (∀ i j,i+1 < H->j+2 < W->ups (cyc23 g i j)=1) /\
 (∀ i j,i+2 < H->j+1 < W->ups (cyc32 g i j)=1)
lemma GoodRect.subgrid {H' W' H W i0 j0:ℕ} {g:ℕ->ℕ->ℕ}
   (hg:GoodRect H' W' g) (hi:i0+H ≤ H') (hj:j0+W ≤ W') :
   GoodRect H W (fun i j=>g (i0+i) (j0+j)):=by
 constructor
 · intro i j hi1 hj2
   have h1:ups (cyc23 g (i0+i) (j0+j))=1:=hg.1 (i0+i) (j0+j) (by omega) (by omega)
   have hcyc:cyc23 (fun i j=>g (i0+i) (j0+j)) i j=cyc23 g (i0+i) (j0+j):=by
     ext t
     rcases t with _|_|_|_|_|t <;> simp [cyc23,Nat.add_assoc]
   rw [hcyc];exact h1
 · intro i j hi2 hj1
   have h2:ups (cyc32 g (i0+i) (j0+j))=1:=hg.2 (i0+i) (j0+j) (by omega) (by omega)
   have hcyc:cyc32 (fun i j=>g (i0+i) (j0+j)) i j=cyc32 g (i0+i) (j0+j):=by
     ext t
     rcases t with _|_|_|_|_|t <;> simp [cyc32,Nat.add_assoc]
   rw [hcyc];exact h2
lemma GoodRect.ups23 {H W:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g)
   {i j:ℕ} (hi:i+1 < H) (hj:j+2 < W) :
   ups6 (g i j) (g i (j+1)) (g i (j+2))
        (g (i+1) (j+2)) (g (i+1) (j+1)) (g (i+1) j)=true:=by
 have h:=(ups_eq_one_iff_ups6 (cyc23 g i j)).1 (hg.1 i j hi hj)
 simpa [cyc23] using h
lemma GoodRect.ups32 {H W:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g)
   {i j:ℕ} (hi:i+2 < H) (hj:j+1 < W) :
   ups6 (g i j) (g i (j+1)) (g (i+1) (j+1))
        (g (i+2) (j+1)) (g (i+2) j) (g (i+1) j)=true:=by
 have h:=(ups_eq_one_iff_ups6 (cyc32 g i j)).1 (hg.2 i j hi hj)
 simpa [cyc32] using h
abbrev Grid (m:ℕ):=Fin m->Fin m->Fin 4
def entM {m:ℕ} (v:Grid m) (i j:ℕ):ℕ :=
 if h:i < m/\j < m then (v ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
lemma entM_lt4 {m:ℕ} (v:Grid m) (i j:ℕ):entM v i j < 4:=by
 unfold entM
 split_ifs with h
 · exact (v ⟨i,h.1⟩ ⟨j,h.2⟩).isLt
 · decide
lemma entM_val {m:ℕ} (v:Grid m) {i j:ℕ} (hi:i < m) (hj:j < m) :
   entM v i j=(v ⟨i,hi⟩ ⟨j,hj⟩).val:=by
 simp [entM,hi,hj]
def GoodM (m:ℕ) (v:Grid m):Prop:=GoodRect m m (entM v)
lemma good_iff_goodM {n:ℕ} (v:Grid (n+1)):Good v<->GoodM (n+1) v:=by
 have hent:ent v=entM v:=rfl
 simp only [Good,GoodM,GoodRect,hent]
 constructor
 · intro h
   constructor
   · intro i j hi hj
     exact (h i (by omega) j (by omega)).1 (by omega) (by omega)
   · intro i j hi hj
     exact (h i (by omega) j (by omega)).2 (by omega) (by omega)
 · intro h i hi j hj
   exact ⟨fun hi1 hj2=>h.1 i j (by omega) (by omega),
          fun hi2 hj1=>h.2 i j (by omega) (by omega)⟩
def AD (g:ℕ->ℕ->ℕ) (i j:ℕ):Prop:=g (i+1) j=g i (j+1)
def MD (g:ℕ->ℕ->ℕ) (i j:ℕ):Prop:=g (i+1) (j+1)=g i j
instance (g:ℕ->ℕ->ℕ) (i j:ℕ):Decidable (AD g i j) :=
 inferInstanceAs (Decidable (g (i+1) j=g i (j+1)))
instance (g:ℕ->ℕ->ℕ) (i j:ℕ):Decidable (MD g i j) :=
 inferInstanceAs (Decidable (g (i+1) (j+1)=g i j))
lemma lt1_shift1 {x y:ℕ} (hx:x < 4) (hy:y < 4) :
   (lt1 ((x+1) % 4) ((y+1) % 4):ℤ)-(lt1 x y:ℤ) =
     (if x=3 then (1:ℤ) else 0)-(if y=3 then (1:ℤ) else 0):=by
 simp only [lt1]
 split_ifs <;> omega
lemma lt1_neg {x y:ℕ} (hx:x < 4) (hy:y < 4) :
   lt1 (3-y) (3-x)=lt1 x y:=by
 simp only [lt1]
 split_ifs <;> omega
lemma ups_shift1_fn (c:ℕ->ℕ) (hc : ∀ k < 6,c k < 4) :
   ups (fun k=>(c k+1) % 4)=ups c:=by
 rw [ups_eq,ups_eq]
 have e0:=lt1_shift1 (hc 0 (by omega)) (hc 1 (by omega))
 have e1:=lt1_shift1 (hc 1 (by omega)) (hc 2 (by omega))
 have e2:=lt1_shift1 (hc 2 (by omega)) (hc 3 (by omega))
 have e3:=lt1_shift1 (hc 3 (by omega)) (hc 4 (by omega))
 have e4:=lt1_shift1 (hc 4 (by omega)) (hc 5 (by omega))
 have e5:=lt1_shift1 (hc 5 (by omega)) (hc 0 (by omega))
 zify
 linarith
lemma ups_shiftK_fn (k:ℕ) (c:ℕ->ℕ) (hc : ∀ i < 6,c i < 4) :
   ups (fun i=>(c i+k) % 4)=ups c:=by
 induction k with
 | zero =>
   rw [ups_eq,ups_eq]
   have h0:=hc 0 (by omega)
   have h1:=hc 1 (by omega)
   have h2:=hc 2 (by omega)
   have h3:=hc 3 (by omega)
   have h4:=hc 4 (by omega)
   have h5:=hc 5 (by omega)
   simp only [Nat.add_zero,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
     Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5]
 | succ k ih =>
   have hstep:(fun i=>(c i+(k+1)) % 4)=(fun i=>((c i+k) % 4+1) % 4):=by
     ext i
     rw [← Nat.add_assoc,Nat.add_mod]
   rw [hstep,ups_shift1_fn _ (fun i _=>Nat.mod_lt _ (by omega)),ih]
def shiftK_fn (k:ℕ) (g:ℕ->ℕ->ℕ) (i j:ℕ):ℕ:=(g i j+k) % 4
lemma goodRect_shiftK {H W:ℕ} (k:ℕ) {g:ℕ->ℕ->ℕ}
   (hbound : ∀ i < H,∀ j < W,g i j < 4) (hg:GoodRect H W g) :
   GoodRect H W (shiftK_fn k g):=by
 constructor
 · intro i j hi hj
   have hcyc:cyc23 (shiftK_fn k g) i j=fun t=>(cyc23 g i j t+k) % 4:=by
     ext t
     rcases t with _|_|_|_|_|t <;> rfl
   rw [hcyc,ups_shiftK_fn]
   · exact hg.1 i j hi hj
   · intro t ht
     rcases t with _|_|_|_|_|t
     · exact hbound i (by omega) j (by omega)
     · exact hbound i (by omega) (j+1) (by omega)
     · exact hbound i (by omega) (j+2) (by omega)
     · exact hbound (i+1) (by omega) (j+2) (by omega)
     · exact hbound (i+1) (by omega) (j+1) (by omega)
     · exact hbound (i+1) (by omega) j (by omega)
 · intro i j hi hj
   have hcyc:cyc32 (shiftK_fn k g) i j=fun t=>(cyc32 g i j t+k) % 4:=by
     ext t
     rcases t with _|_|_|_|_|t <;> rfl
   rw [hcyc,ups_shiftK_fn]
   · exact hg.2 i j hi hj
   · intro t ht
     rcases t with _|_|_|_|_|t
     · exact hbound i (by omega) j (by omega)
     · exact hbound i (by omega) (j+1) (by omega)
     · exact hbound (i+1) (by omega) (j+1) (by omega)
     · exact hbound (i+2) (by omega) (j+1) (by omega)
     · exact hbound (i+2) (by omega) j (by omega)
     · exact hbound (i+1) (by omega) j (by omega)
lemma shiftK_fn_AD {g:ℕ->ℕ->ℕ} (k i j:ℕ) (h1:g (i+1) j < 4) (h2:g i (j+1) < 4) :
   AD (shiftK_fn k g) i j<->AD g i j:=by
 simp only [AD,shiftK_fn]
 omega
lemma shiftK_fn_MD {g:ℕ->ℕ->ℕ} (k i j:ℕ) (h1:g (i+1) (j+1) < 4) (h2:g i j < 4) :
   MD (shiftK_fn k g) i j<->MD g i j:=by
 simp only [MD,shiftK_fn]
 omega
def shift1 {m:ℕ} (v:Grid m):Grid m:=fun i j=>v i j+1
def shiftK {m:ℕ} (k:Fin 4) (v:Grid m):Grid m:=fun i j=>v i j+k
lemma shiftK_goodM {m:ℕ} (k:Fin 4) {v:Grid m} (hv:GoodM m v) :
   GoodM m (shiftK k v):=by
 have hrect:=goodRect_shiftK k.val (fun i _ j _=>entM_lt4 v i j) hv
 have hcell : ∀ a b,a < m->b < m ->
     entM (shiftK k v) a b=shiftK_fn k.val (entM v) a b:=by
   intro a b ha hb
   simp [entM,shiftK,shiftK_fn,ha,hb,Fin.val_add]
 refine ⟨fun i j hi hj => ?_,fun i j hi hj => ?_⟩
 · have h1:=hrect.1 i j hi hj
   have heq:cyc23 (entM (shiftK k v)) i j=cyc23 (shiftK_fn k.val (entM v)) i j:=by
     ext t
     rcases t with _|_|_|_|_|t <;> simp only [cyc23]
     · exact hcell i j (by omega) (by omega)
     · exact hcell i (j+1) (by omega) (by omega)
     · exact hcell i (j+2) (by omega) (by omega)
     · exact hcell (i+1) (j+2) (by omega) (by omega)
     · exact hcell (i+1) (j+1) (by omega) (by omega)
     · exact hcell (i+1) j (by omega) (by omega)
   rw [heq];exact h1
 · have h2:=hrect.2 i j hi hj
   have heq:cyc32 (entM (shiftK k v)) i j=cyc32 (shiftK_fn k.val (entM v)) i j:=by
     ext t
     rcases t with _|_|_|_|_|t <;> simp only [cyc32]
     · exact hcell i j (by omega) (by omega)
     · exact hcell i (j+1) (by omega) (by omega)
     · exact hcell (i+1) (j+1) (by omega) (by omega)
     · exact hcell (i+2) (j+1) (by omega) (by omega)
     · exact hcell (i+2) j (by omega) (by omega)
     · exact hcell (i+1) j (by omega) (by omega)
   rw [heq];exact h2
def shiftK_equiv {m:ℕ} (k:Fin 4):Grid m ≃ Grid m where
 toFun:=shiftK k
 invFun:=shiftK (-k)
 left_inv v:=by ext i j;simp [shiftK]
 right_inv v:=by ext i j;simp [shiftK]
def mirrorH_neg {m:ℕ} (v:Grid m):Grid m :=
 fun i j=>⟨3-(v i ⟨m-1-j.val,by omega⟩).val,by omega⟩
lemma mirrorH_neg_invol {m:ℕ} (v:Grid m):mirrorH_neg (mirrorH_neg v)=v:=by
 ext i j
 simp only [mirrorH_neg]
 have hlt:(v i j).val < 4:=(v i j).isLt
 have hfin:(⟨m-1-(m-1-j.val),by omega⟩:Fin m)=j:=Fin.ext (by dsimp;omega)
 rw [hfin]
 omega
def mirrorH_neg_equiv {m:ℕ} : Grid m ≃ Grid m where
 toFun:=mirrorH_neg
 invFun:=mirrorH_neg
 left_inv:=mirrorH_neg_invol
 right_inv:=mirrorH_neg_invol
lemma ups_mirrorH_23 (a0 a1 a2 a3 a4 a5:ℕ)
   (h0:a0 < 4) (h1:a1 < 4) (h2:a2 < 4) (h3:a3 < 4) (h4:a4 < 4) (h5:a5 < 4) :
   ups6 (3-a2) (3-a1) (3-a0) (3-a5) (3-a4) (3-a3)=ups6 a0 a1 a2 a3 a4 a5:=by
 unfold ups6
 congr 1
 rw [lt1_neg h1 h2,lt1_neg h0 h1,lt1_neg h5 h0,lt1_neg h4 h5,lt1_neg h3 h4,lt1_neg h2 h3]
 omega
lemma ups_mirrorH_32 (a0 a1 a2 a3 a4 a5:ℕ)
   (h0:a0 < 4) (h1:a1 < 4) (h2:a2 < 4) (h3:a3 < 4) (h4:a4 < 4) (h5:a5 < 4) :
   ups6 (3-a1) (3-a0) (3-a5) (3-a4) (3-a3) (3-a2)=ups6 a0 a1 a2 a3 a4 a5:=by
 unfold ups6
 congr 1
 rw [lt1_neg h0 h1,lt1_neg h5 h0,lt1_neg h4 h5,lt1_neg h3 h4,lt1_neg h2 h3,lt1_neg h1 h2]
 omega
lemma mirrorH_neg_goodM {m:ℕ} {v:Grid m} (hv:GoodM m v) :
   GoodM m (mirrorH_neg v):=by
 constructor
 · intro i j hi hj
   rw [ups_eq_one_iff_ups6]
   have horig:=hv.ups23 hi (show (m-3-j)+2 < m by omega)
   simp only [cyc23,entM_val _ (by omega:i < m) (by omega:j < m),
     entM_val _ (by omega:i < m) (by omega:j+1 < m),
     entM_val _ (by omega:i < m) (by omega:j+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j < m),
     mirrorH_neg]
   have e0:m-1-j=(m-3-j)+2:=by omega
   have e1:m-1-(j+1)=(m-3-j)+1:=by omega
   have e2:m-1-(j+2)=m-3-j:=by omega
   simp only [e0,e1,e2]
   simp only [entM_val _ (by omega:i < m) (by omega:m-3-j < m),
     entM_val _ (by omega:i < m) (by omega:(m-3-j)+1 < m),
     entM_val _ (by omega:i < m) (by omega:(m-3-j)+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:(m-3-j)+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:(m-3-j)+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:m-3-j < m)] at horig
   rw [ups_mirrorH_23 _ _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)]
   exact horig
 · intro i j hi hj
   rw [ups_eq_one_iff_ups6]
   have horig:=hv.ups32 hi (show (m-2-j)+1 < m by omega)
   simp only [cyc32,entM_val _ (by omega:i < m) (by omega:j < m),
     entM_val _ (by omega:i < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:j < m),
     entM_val _ (by omega:i+1 < m) (by omega:j < m),
     mirrorH_neg]
   have e0:m-1-j=(m-2-j)+1:=by omega
   have e1:m-1-(j+1)=m-2-j:=by omega
   simp only [e0,e1]
   simp only [entM_val _ (by omega:i < m) (by omega:m-2-j < m),
     entM_val _ (by omega:i < m) (by omega:(m-2-j)+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:(m-2-j)+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:(m-2-j)+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:m-2-j < m),
     entM_val _ (by omega:i+1 < m) (by omega:m-2-j < m)] at horig
   rw [ups_mirrorH_32 _ _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)]
   exact horig
lemma mirrorH_neg_AD_iff {m:ℕ} (v:Grid m) {i j:ℕ} (hi:i+1 < m) (hj:j+1 < m) :
   AD (entM (mirrorH_neg v)) i j<->MD (entM v) i (m-2-j):=by
 simp only [AD,MD,entM_val _ (by omega:i+1 < m) (by omega:j < m),
   entM_val _ (by omega:i < m) (by omega:j+1 < m),
   entM_val _ (by omega:i+1 < m) (by omega:(m-2-j)+1 < m),
   entM_val _ (by omega:i < m) (by omega:m-2-j < m),
   mirrorH_neg]
 have e0:m-1-j=(m-2-j)+1:=by omega
 have e1:m-1-(j+1)=m-2-j:=by omega
 simp only [e0,e1]
 have h1:=(v ⟨i+1,by omega⟩ ⟨(m-2-j)+1,by omega⟩).isLt
 have h2:=(v ⟨i,by omega⟩ ⟨m-2-j,by omega⟩).isLt
 omega
lemma mirrorH_neg_MD_iff {m:ℕ} (v:Grid m) {i j:ℕ} (hi:i+1 < m) (hj:j+1 < m) :
   MD (entM (mirrorH_neg v)) i j<->AD (entM v) i (m-2-j):=by
 have h:=mirrorH_neg_AD_iff (mirrorH_neg v) hi (show (m-2-j)+1 < m by omega)
 rw [mirrorH_neg_invol] at h
 have e:m-2-(m-2-j)=j:=by omega
 rw [e] at h
 exact h.symm
def rot180 {m:ℕ} (v:Grid m):Grid m :=
 fun i j=>v ⟨m-1-i.val,by omega⟩ ⟨m-1-j.val,by omega⟩
lemma rot180_invol {m:ℕ} (v:Grid m):rot180 (rot180 v)=v:=by
 funext i j
 dsimp only [rot180]
 have ei:(⟨m-1-(m-1-i.val),by omega⟩:Fin m)=i:=Fin.ext (by dsimp;omega)
 have ej:(⟨m-1-(m-1-j.val),by omega⟩:Fin m)=j:=Fin.ext (by dsimp;omega)
 rw [ei,ej]
def rot180_equiv {m:ℕ} : Grid m ≃ Grid m where
 toFun:=rot180
 invFun:=rot180
 left_inv:=rot180_invol
 right_inv:=rot180_invol
lemma ups_rot180 (a0 a1 a2 a3 a4 a5:ℕ) :
   ups6 a3 a4 a5 a0 a1 a2=ups6 a0 a1 a2 a3 a4 a5:=by
 unfold ups6
 congr 1
 simp only [lt1]
 omega
lemma rot180_goodM {m:ℕ} {v:Grid m} (hv:GoodM m v) :
   GoodM m (rot180 v):=by
 constructor
 · intro i j hi hj
   rw [ups_eq_one_iff_ups6]
   have horig:=hv.ups23 (show (m-2-i)+1 < m by omega) (show (m-3-j)+2 < m by omega)
   simp only [cyc23,entM_val _ (by omega:i < m) (by omega:j < m),
     entM_val _ (by omega:i < m) (by omega:j+1 < m),
     entM_val _ (by omega:i < m) (by omega:j+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j < m),
     rot180]
   have ei0:m-1-i=(m-2-i)+1:=by omega
   have ei1:m-1-(i+1)=m-2-i:=by omega
   have ej0:m-1-j=(m-3-j)+2:=by omega
   have ej1:m-1-(j+1)=(m-3-j)+1:=by omega
   have ej2:m-1-(j+2)=m-3-j:=by omega
   simp only [ei0,ei1,ej0,ej1,ej2]
   simp only [entM_val _ (by omega:m-2-i < m) (by omega:m-3-j < m),
     entM_val _ (by omega:m-2-i < m) (by omega:(m-3-j)+1 < m),
     entM_val _ (by omega:m-2-i < m) (by omega:(m-3-j)+2 < m),
     entM_val _ (by omega:(m-2-i)+1 < m) (by omega:(m-3-j)+2 < m),
     entM_val _ (by omega:(m-2-i)+1 < m) (by omega:(m-3-j)+1 < m),
     entM_val _ (by omega:(m-2-i)+1 < m) (by omega:m-3-j < m)] at horig
   rw [ups_rot180]
   exact horig
 · intro i j hi hj
   rw [ups_eq_one_iff_ups6]
   have horig:=hv.ups32 (show (m-3-i)+2 < m by omega) (show (m-2-j)+1 < m by omega)
   simp only [cyc32,entM_val _ (by omega:i < m) (by omega:j < m),
     entM_val _ (by omega:i < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:j < m),
     entM_val _ (by omega:i+1 < m) (by omega:j < m),
     rot180]
   have ei0:m-1-i=(m-3-i)+2:=by omega
   have ei1:m-1-(i+1)=(m-3-i)+1:=by omega
   have ei2:m-1-(i+2)=m-3-i:=by omega
   have ej0:m-1-j=(m-2-j)+1:=by omega
   have ej1:m-1-(j+1)=m-2-j:=by omega
   simp only [ei0,ei1,ei2,ej0,ej1]
   simp only [entM_val _ (by omega:m-3-i < m) (by omega:m-2-j < m),
     entM_val _ (by omega:m-3-i < m) (by omega:(m-2-j)+1 < m),
     entM_val _ (by omega:(m-3-i)+1 < m) (by omega:(m-2-j)+1 < m),
     entM_val _ (by omega:(m-3-i)+2 < m) (by omega:(m-2-j)+1 < m),
     entM_val _ (by omega:(m-3-i)+2 < m) (by omega:m-2-j < m),
     entM_val _ (by omega:(m-3-i)+1 < m) (by omega:m-2-j < m)] at horig
   rw [ups_rot180]
   exact horig
lemma rot180_AD_iff {m:ℕ} (v:Grid m) {i j:ℕ} (hi:i+1 < m) (hj:j+1 < m) :
   AD (entM (rot180 v)) i j<->AD (entM v) (m-2-i) (m-2-j):=by
 simp only [AD,entM_val _ (by omega:i+1 < m) (by omega:j < m),
   entM_val _ (by omega:i < m) (by omega:j+1 < m),
   entM_val _ (by omega:(m-2-i)+1 < m) (by omega:m-2-j < m),
   entM_val _ (by omega:m-2-i < m) (by omega:(m-2-j)+1 < m),
   rot180]
 have ei0:m-1-i=(m-2-i)+1:=by omega
 have ei1:m-1-(i+1)=m-2-i:=by omega
 have ej0:m-1-j=(m-2-j)+1:=by omega
 have ej1:m-1-(j+1)=m-2-j:=by omega
 simp only [ei0,ei1,ej0,ej1,Fin.val_inj]
 exact eq_comm
lemma rot180_MD_iff {m:ℕ} (v:Grid m) {i j:ℕ} (hi:i+1 < m) (hj:j+1 < m) :
   MD (entM (rot180 v)) i j<->MD (entM v) (m-2-i) (m-2-j):=by
 simp only [MD,entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
   entM_val _ (by omega:i < m) (by omega:j < m),
   entM_val _ (by omega:(m-2-i)+1 < m) (by omega:(m-2-j)+1 < m),
   entM_val _ (by omega:m-2-i < m) (by omega:m-2-j < m),
   rot180]
 have ei0:m-1-i=(m-2-i)+1:=by omega
 have ei1:m-1-(i+1)=m-2-i:=by omega
 have ej0:m-1-j=(m-2-j)+1:=by omega
 have ej1:m-1-(j+1)=m-2-j:=by omega
 simp only [ei0,ei1,ej0,ej1,Fin.val_inj]
 exact eq_comm
def trans_neg {m:ℕ} (v:Grid m):Grid m :=
 fun i j=>⟨3-(v j i).val,by omega⟩
lemma trans_neg_invol {m:ℕ} (v:Grid m):trans_neg (trans_neg v)=v:=by
 ext i j
 simp only [trans_neg]
 have hlt:(v i j).val < 4:=(v i j).isLt
 omega
def trans_neg_equiv {m:ℕ} : Grid m ≃ Grid m where
 toFun:=trans_neg
 invFun:=trans_neg
 left_inv:=trans_neg_invol
 right_inv:=trans_neg_invol
lemma ups_trans_neg (a0 a1 a2 a3 a4 a5:ℕ)
   (h0:a0 < 4) (h1:a1 < 4) (h2:a2 < 4) (h3:a3 < 4) (h4:a4 < 4) (h5:a5 < 4) :
   ups6 (3-a0) (3-a5) (3-a4) (3-a3) (3-a2) (3-a1)=ups6 a0 a1 a2 a3 a4 a5:=by
 unfold ups6
 congr 1
 rw [lt1_neg h5 h0,lt1_neg h4 h5,lt1_neg h3 h4,lt1_neg h2 h3,lt1_neg h1 h2,lt1_neg h0 h1]
 omega
lemma trans_neg_goodM {m:ℕ} {v:Grid m} (hv:GoodM m v) :
   GoodM m (trans_neg v):=by
 constructor
 · intro i j hi hj
   rw [ups_eq_one_iff_ups6]
   have horig:=hv.ups32 (show j+2 < m by omega) (show i+1 < m by omega)
   simp only [cyc23,entM_val _ (by omega:i < m) (by omega:j < m),
     entM_val _ (by omega:i < m) (by omega:j+1 < m),
     entM_val _ (by omega:i < m) (by omega:j+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+2 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j < m),
     trans_neg]
   simp only [entM_val _ (by omega:j < m) (by omega:i < m),
     entM_val _ (by omega:j < m) (by omega:i+1 < m),
     entM_val _ (by omega:j+1 < m) (by omega:i+1 < m),
     entM_val _ (by omega:j+2 < m) (by omega:i+1 < m),
     entM_val _ (by omega:j+2 < m) (by omega:i < m),
     entM_val _ (by omega:j+1 < m) (by omega:i < m)] at horig
   rw [ups_trans_neg _ _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)]
   exact horig
 · intro i j hi hj
   rw [ups_eq_one_iff_ups6]
   have horig:=hv.ups23 (show j+1 < m by omega) (show i+2 < m by omega)
   simp only [cyc32,entM_val _ (by omega:i < m) (by omega:j < m),
     entM_val _ (by omega:i < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:j+1 < m),
     entM_val _ (by omega:i+2 < m) (by omega:j < m),
     entM_val _ (by omega:i+1 < m) (by omega:j < m),
     trans_neg]
   simp only [entM_val _ (by omega:j < m) (by omega:i < m),
     entM_val _ (by omega:j < m) (by omega:i+1 < m),
     entM_val _ (by omega:j < m) (by omega:i+2 < m),
     entM_val _ (by omega:j+1 < m) (by omega:i+2 < m),
     entM_val _ (by omega:j+1 < m) (by omega:i+1 < m),
     entM_val _ (by omega:j+1 < m) (by omega:i < m)] at horig
   rw [ups_trans_neg _ _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)]
   exact horig
lemma trans_neg_AD_iff {m:ℕ} (v:Grid m) {i j:ℕ} (hi:i+1 < m) (hj:j+1 < m) :
   AD (entM (trans_neg v)) i j<->AD (entM v) j i:=by
 simp only [AD,entM_val _ (by omega:i+1 < m) (by omega:j < m),
   entM_val _ (by omega:i < m) (by omega:j+1 < m),
   entM_val _ (by omega:j+1 < m) (by omega:i < m),
   entM_val _ (by omega:j < m) (by omega:i+1 < m),
   trans_neg]
 have h1:=(v ⟨j,by omega⟩ ⟨i+1,by omega⟩).isLt
 have h2:=(v ⟨j+1,by omega⟩ ⟨i,by omega⟩).isLt
 omega
lemma trans_neg_MD_iff {m:ℕ} (v:Grid m) {i j:ℕ} (hi:i+1 < m) (hj:j+1 < m) :
   MD (entM (trans_neg v)) i j<->MD (entM v) j i:=by
 simp only [MD,entM_val _ (by omega:i+1 < m) (by omega:j+1 < m),
   entM_val _ (by omega:i < m) (by omega:j < m),
   entM_val _ (by omega:j+1 < m) (by omega:i+1 < m),
   entM_val _ (by omega:j < m) (by omega:i < m),
   trans_neg]
 have h1:=(v ⟨j+1,by omega⟩ ⟨i+1,by omega⟩).isLt
 have h2:=(v ⟨j,by omega⟩ ⟨i,by omega⟩).isLt
 omega
def all4 (p:ℕ->Bool):Bool :=
 p 0 && p 1 && p 2 && p 3
def all3ne (x:ℕ) (p:ℕ->Bool):Bool :=
 (x == 0 || p 0) && (x == 1 || p 1) && (x == 2 || p 2) && (x == 3 || p 3)
def all2ne (x y:ℕ) (p:ℕ->Bool):Bool :=
 (x == 0 || y == 0 || p 0) && (x == 1 || y == 1 || p 1) &&
 (x == 2 || y == 2 || p 2) && (x == 3 || y == 3 || p 3)
lemma all4_elim {p:ℕ->Bool} (h:all4 p=true) {x:ℕ} (hx:x < 4):p x=true:=by
 simp only [all4,Bool.and_eq_true] at h
 rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
 match x with
 | 0=>exact h0
 | 1=>exact h1
 | 2=>exact h2
 | 3=>exact h3
 | _+4=>omega
lemma all3ne_elim {y:ℕ} {p:ℕ->Bool} (h:all3ne y p=true)
   {x:ℕ} (hx:x < 4) (hxy:x ≠ y):p x=true:=by
 simp only [all3ne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
 rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
 match x with
 | 0=>exact h0.resolve_left hxy.symm
 | 1=>exact h1.resolve_left hxy.symm
 | 2=>exact h2.resolve_left hxy.symm
 | 3=>exact h3.resolve_left hxy.symm
 | _+4=>omega
lemma all2ne_elim {y z:ℕ} {p:ℕ->Bool} (h:all2ne y z p=true)
   {x:ℕ} (hx:x < 4) (hxy:x ≠ y) (hxz:x ≠ z):p x=true:=by
 simp only [all2ne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
 rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
 match x with
 | 0=>rcases h0 with (rfl|rfl)|h0;exact absurd rfl hxy;exact absurd rfl hxz;exact h0
 | 1=>rcases h1 with (rfl|rfl)|h1;exact absurd rfl hxy;exact absurd rfl hxz;exact h1
 | 2=>rcases h2 with (rfl|rfl)|h2;exact absurd rfl hxy;exact absurd rfl hxz;exact h2
 | 3=>rcases h3 with (rfl|rfl)|h3;exact absurd rfl hxy;exact absurd rfl hxz;exact h3
 | _+4=>omega
lemma u2 {H W:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g) (i j:ℕ)
   (hi:i+1 < H:=by omega) (hj:j+2 < W:=by omega) :
   ups6 (g i j) (g i (j+1)) (g i (j+2)) (g (i+1) (j+2)) (g (i+1) (j+1)) (g (i+1) j)=true :=
 hg.ups23 hi hj
lemma u3 {H W:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g) (i j:ℕ)
   (hi:i+2 < H:=by omega) (hj:j+1 < W:=by omega) :
   ups6 (g i j) (g i (j+1)) (g (i+1) (j+1)) (g (i+2) (j+1)) (g (i+2) j) (g (i+1) j)=true :=
 hg.ups32 hi hj
lemma a4 {P:ℕ->Bool} (h:all4 P=true) {H W:ℕ} {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < H,∀ j < W,g i j < 4) (r c:ℕ) (hr:r < H:=by omega) (hc:c < W:=by omega) :
   P (g r c)=true:=all4_elim h (hb r hr c hc)
lemma a3 {y:ℕ} {P:ℕ->Bool} (h:all3ne y P=true) {H W:ℕ} {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < H,∀ j < W,g i j < 4) (r c:ℕ) (hne:g r c ≠ y)
   (hr:r < H:=by omega) (hc:c < W:=by omega) :
   P (g r c)=true:=all3ne_elim h (hb r hr c hc) hne
lemma a2 {y z:ℕ} {P:ℕ->Bool} (h:all2ne y z P=true) {H W:ℕ} {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < H,∀ j < W,g i j < 4) (r c:ℕ) (h1:g r c ≠ y) (h2:g r c ≠ z)
   (hr:r < H:=by omega) (hc:c < W:=by omega) :
   P (g r c)=true:=all2ne_elim h (hb r hr c hc) h1 h2
lemma step_cond {c b:Bool} (h:(if !c then true else b)=true) (hc:c=true):b=true:=by
 rw [hc] at h;exact h
lemma step_c2 {c1 c2 b:Bool} (h:(if !(c1 && c2) then true else b)=true)
   (h1:c1=true) (h2:c2=true):b=true:=by
 rw [h1,h2] at h;exact h
lemma step_c3 {c1 c2 c3 b:Bool} (h:(if !(c1 && c2 && c3) then true else b)=true)
   (h1:c1=true) (h2:c2=true) (h3:c3=true):b=true:=by
 rw [h1,h2,h3] at h;exact h
lemma s1 {c b:Bool} (h:(if !c then true else b)=true) (hc:c=true):b=true:=step_cond h hc
lemma s2 {c1 c2 b:Bool} (h:(if !(c1 && c2) then true else b)=true) (h1:c1=true) (h2:c2=true):b=true:=step_c2 h h1 h2
lemma s3 {c1 c2 c3 b:Bool} (h:(if !(c1 && c2 && c3) then true else b)=true) (h1:c1=true) (h2:c2=true) (h3:c3=true):b=true:=step_c3 h h1 h2 h3
def L1_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all3ne c2_3 fun c3_2 =>
 all3ne 0 fun c3_3 =>
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c2_4 =>
 all4 fun c3_4 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c4_2 =>
 all4 fun c4_3 =>
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c4_4 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c5_5 =>
 !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4)
lemma L1_kernel_true:L1_kernel=true:=by decide
lemma L1_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 6,g i j < 4)
   (hg:GoodRect 6 6 g) (h22:g 2 2=0) (hnAD : ¬ AD g 2 2) (hnMD : ¬ MD g 2 2):False:=by
 have hnMD0:g 3 3 ≠ 0:=by simpa [MD,h22] using hnMD
 have h:=L1_kernel_true
 unfold L1_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a3 h hb 3 2 hnAD
 have h:=a3 h hb 3 3 hnMD0
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 2 4
 have h:=a4 h hb 3 4
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (u3 hg (1) (3))
 have h:=a4 h hb 4 2
 have h:=a4 h hb 4 3
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (u2 hg (3) (1)) (by have t:=u3 hg (2) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 4 4
 have h:=s2 h (u2 hg (3) (2)) (u3 hg (2) (3))
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 4 0
 have h:=s2 h (u2 hg (3) (0)) (u3 hg (2) (0))
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (u2 hg (2) (3))
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (u3 hg (1) (4))
 have h:=a4 h hb 4 5
 have h:=s2 h (u2 hg (3) (3)) (u3 hg (2) (4))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (u3 hg (3) (2))
 have h:=a4 h hb 5 1
 have h:=s2 h (u2 hg (4) (1)) (u3 hg (3) (1))
 have h:=a4 h hb 5 4
 have h:=s2 h (u2 hg (4) (2)) (u3 hg (3) (3))
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 5 5
 have hc_23_4_3:=(u2 hg (4) (3))
 have hc_32_3_4:=(u3 hg (3) (4))
 rw [hc_23_4_3,hc_32_3_4] at h
 exact Bool.false_ne_true h
def L2_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 let c3_2:=c2_3
 let c3_4:=c2_3
 all4 fun c2_4 =>
 all2ne 0 c2_4 fun c3_3 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c4_2 =>
 all4 fun c4_3 =>
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c4_4 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c5_6 =>
 !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5)
lemma L2_kernel_true:L2_kernel=true:=by decide
lemma L2_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 7,g i j < 4)
   (hg:GoodRect 6 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hMD23:MD g 2 3) (hnAD23 : ¬ AD g 2 3):False:=by
 have hnMD0:g 3 3 ≠ 0:=by simpa [MD,h22] using hnMD22
 have h32:g 3 2=g 2 3:=hAD22
 have h34:g 3 4=g 2 3:=hMD23
 have h:=L2_kernel_true
 unfold L2_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a4 h hb 2 4
 have h:=a2 h hb 3 3 hnMD0 hnAD23
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h34,h32] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (by have t:=u2 hg (2) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (by have t:=u2 hg (2) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (by have t:=u3 hg (1) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 4 2
 have h:=a4 h hb 4 3
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 4
 have h:=s2 h (by have t:=u2 hg (3) (2);simp only [h32,h34] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h34] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h34] at t;exact t) (u3 hg (2) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (by have t:=u3 hg (3) (2);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 4
 have h:=s2 h (u2 hg (4) (2)) (by have t:=u3 hg (3) (3);simp only [h34] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (u2 hg (4) (1)) (by have t:=u3 hg (3) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (u2 hg (4) (3)) (by have t:=u3 hg (3) (4);simp only [h34] at t;exact t)
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 5 6
 have hc_23_4_4:=(u2 hg (4) (4))
 have hc_32_3_5:=(u3 hg (3) (5))
 rw [hc_23_4_4,hc_32_3_5] at h
 exact Bool.false_ne_true h
def L2p_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all3ne 0 fun c2_4 =>
 let c3_2:=c2_3
 let c3_3:=c2_4
 let c3_4:=c2_3
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 all3ne c2_3 fun c2_5 =>
 let c3_5:=c2_4
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c2_7 =>
 all4 fun c3_7 =>
 if !(ups6 c2_5 c2_6 c2_7 c3_7 c3_6 c3_5) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c1_7 =>
 if !(ups6 c1_5 c1_6 c1_7 c2_7 c2_6 c2_5 && ups6 c1_6 c1_7 c2_7 c3_7 c3_6 c2_6) then true else
 all4 fun c4_2 =>
 all4 fun c4_3 =>
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c4_4 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c4_7 =>
 if !(ups6 c3_5 c3_6 c3_7 c4_7 c4_6 c4_5 && ups6 c2_6 c2_7 c3_7 c4_7 c4_6 c3_6) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_7 =>
 if !(ups6 c0_5 c0_6 c0_7 c1_7 c1_6 c1_5 && ups6 c0_6 c0_7 c1_7 c2_7 c2_6 c1_6) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_6 =>
 if !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c5_7 =>
 !(ups6 c4_5 c4_6 c4_7 c5_7 c5_6 c5_5 && ups6 c3_6 c3_7 c4_7 c5_7 c5_6 c4_6)
lemma L2p_kernel_true:L2p_kernel=true:=by decide
lemma L2p_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 8,g i j < 4)
   (hg:GoodRect 6 8 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD23:AD g 2 3) (hMD23:MD g 2 3)
   (hMD24:MD g 2 4) (hnAD24 : ¬ AD g 2 4):False:=by
 have hn24:g 2 4 ≠ 0:=by intro heq;apply hnMD22;rw [MD,h22,hAD23];exact heq
 have hn25:g 2 5 ≠ g 2 3:=by intro heq;apply hnAD24;rw [AD,hMD23];exact heq.symm
 have h32:g 3 2=g 2 3:=hAD22
 have h33:g 3 3=g 2 4:=hAD23
 have h34:g 3 4=g 2 3:=hMD23
 have h35:g 3 5=g 2 4:=hMD24
 have h:=L2p_kernel_true
 unfold L2p_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a3 h hb 2 4 hn24
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h34,h33,h32] at t;exact t)
 have h:=a3 h hb 2 5 hn25
 have h:=s1 h (by have t:=u2 hg (2) (3);simp only [h35,h34,h33] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22,h33,h32] at t;exact t)
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (by have t:=u2 hg (2) (4);simp only [h35,h34] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 2 7
 have h:=a4 h hb 3 7
 have h:=s1 h (by have t:=u2 hg (2) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h33,h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h34,h33] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (by have t:=u3 hg (1) (4);simp only [h35,h34] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (by have t:=u3 hg (1) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 1 7
 have h:=s2 h (u2 hg (1) (5)) (u3 hg (1) (6))
 have h:=a4 h hb 4 2
 have h:=a4 h hb 4 3
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22,h33,h32] at t;exact t)
 have h:=a4 h hb 4 4
 have h:=s2 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h34] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h34,h33] at t;exact t)
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h34,h35] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h35,h34] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h34,h35] at t;exact t) (by have t:=u3 hg (2) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 4 7
 have h:=s2 h (by have t:=u2 hg (3) (5);simp only [h35] at t;exact t) (u3 hg (2) (6))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 7
 have h:=s2 h (u2 hg (0) (5)) (u3 hg (0) (6))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (by have t:=u3 hg (3) (2);simp only [h32,h33] at t;exact t)
 have h:=a4 h hb 5 4
 have h:=s2 h (u2 hg (4) (2)) (by have t:=u3 hg (3) (3);simp only [h33,h34] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (u2 hg (4) (3)) (by have t:=u3 hg (3) (4);simp only [h34,h35] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (u2 hg (4) (1)) (by have t:=u3 hg (3) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 6
 have h:=s2 h (u2 hg (4) (4)) (by have t:=u3 hg (3) (5);simp only [h35] at t;exact t)
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 5 7
 have hc_23_4_5:=(u2 hg (4) (5))
 have hc_32_3_6:=(u3 hg (3) (6))
 rw [hc_23_4_5,hc_32_3_6] at h
 exact Bool.false_ne_true h
def L2b_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 let c3_2:=c2_3
 all3ne 0 fun c3_3 =>
 let c4_2:=c3_3
 let c4_3:=c3_2
 if !(ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all3ne c4_3 fun c3_4 =>
 let c4_4:=c3_3
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2) then true else
 all4 fun c2_4 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c1_2 =>
 all4 fun c1_3 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c5_2 =>
 all4 fun c5_3 =>
 if !(ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_4 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c5_6 =>
 if !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c6_2 =>
 all4 fun c6_3 =>
 if !(ups6 c4_2 c4_3 c5_3 c6_3 c6_2 c5_2) then true else
 all4 fun c6_4 =>
 if !(ups6 c5_2 c5_3 c5_4 c6_4 c6_3 c6_2 && ups6 c4_3 c4_4 c5_4 c6_4 c6_3 c5_3) then true else
 all4 fun c6_1 =>
 if !(ups6 c5_1 c5_2 c5_3 c6_3 c6_2 c6_1 && ups6 c4_1 c4_2 c5_2 c6_2 c6_1 c5_1) then true else
 all4 fun c6_5 =>
 if !(ups6 c5_3 c5_4 c5_5 c6_5 c6_4 c6_3 && ups6 c4_4 c4_5 c5_5 c6_5 c6_4 c5_4) then true else
 all4 fun c6_0 =>
 if !(ups6 c5_0 c5_1 c5_2 c6_2 c6_1 c6_0 && ups6 c4_0 c4_1 c5_1 c6_1 c6_0 c5_0) then true else
 all4 fun c6_6 =>
 !(ups6 c5_4 c5_5 c5_6 c6_6 c6_5 c6_4 && ups6 c4_5 c4_6 c5_6 c6_6 c6_5 c5_5)
lemma L2b_kernel_true:L2b_kernel=true:=by decide
lemma L2b_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD32:AD g 3 2) (hMD32:MD g 3 2)
   (hMD33:MD g 3 3) (hnAD33 : ¬ AD g 3 3):False:=by
 have hn33:g 3 3 ≠ 0:=by simpa [MD,h22] using hnMD22
 have h32:g 3 2=g 2 3:=hAD22
 have h42:g 4 2=g 3 3:=hAD32
 have h43:g 4 3=g 2 3:=hMD32.trans h32
 have h44:g 4 4=g 3 3:=hMD33
 have hn34:g 3 4 ≠ g 2 3:=by intro heq;apply hnAD33;rw [AD,h43,heq]
 have h:=L2b_kernel_true
 unfold L2b_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a3 h hb 3 3 hn33
 have h:=s1 h (by have t:=u3 hg (2) (2);simp only [h22,h43,h42,h32] at t;exact t)
 have h:=a3 h hb 3 4 hn34
 have h:=s1 h (by have t:=u2 hg (3) (2);simp only [h32,h44,h43,h42] at t;exact t)
 have h:=a4 h hb 2 4
 have h:=s2 h (by have t:=u2 hg (2) (2);simp only [h22,h32] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h44,h43] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h43,h42] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32,h42] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (u2 hg (2) (3))
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h44,h43] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=a4 h hb 1 3
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (u3 hg (1) (3))
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (u2 hg (1) (3)) (u3 hg (1) (4))
 have h:=a4 h hb 5 2
 have h:=a4 h hb 5 3
 have h:=s1 h (by have t:=u3 hg (3) (2);simp only [h32,h43,h42] at t;exact t)
 have h:=a4 h hb 5 4
 have h:=s2 h (by have t:=u2 hg (4) (2);simp only [h42,h43,h44] at t;exact t) (by have t:=u3 hg (3) (3);simp only [h44,h43] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (by have t:=u2 hg (4) (1);simp only [h42,h43] at t;exact t) (by have t:=u3 hg (3) (1);simp only [h32,h42] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (by have t:=u2 hg (4) (3);simp only [h43,h44] at t;exact t) (by have t:=u3 hg (3) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32,h42] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 5 0
 have h:=s2 h (by have t:=u2 hg (4) (0);simp only [h42] at t;exact t) (u3 hg (3) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h44] at t;exact t) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 5 6
 have h:=s2 h (by have t:=u2 hg (4) (4);simp only [h44] at t;exact t) (u3 hg (3) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 6 2
 have h:=a4 h hb 6 3
 have h:=s1 h (by have t:=u3 hg (4) (2);simp only [h42,h43] at t;exact t)
 have h:=a4 h hb 6 4
 have h:=s2 h (u2 hg (5) (2)) (by have t:=u3 hg (4) (3);simp only [h43,h44] at t;exact t)
 have h:=a4 h hb 6 1
 have h:=s2 h (u2 hg (5) (1)) (by have t:=u3 hg (4) (1);simp only [h42] at t;exact t)
 have h:=a4 h hb 6 5
 have h:=s2 h (u2 hg (5) (3)) (by have t:=u3 hg (4) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 6 0
 have h:=s2 h (u2 hg (5) (0)) (u3 hg (4) (0))
 have h:=a4 h hb 6 6
 have hc_23_5_4:=(u2 hg (5) (4))
 have hc_32_4_5:=(u3 hg (4) (5))
 rw [hc_23_5_4,hc_32_4_5] at h
 exact Bool.false_ne_true h
def L2bm_kernel:Bool :=
 let c2_3:=0
 all4 fun c2_4 =>
 let c3_3:=c2_4
 all3ne 0 fun c3_4 =>
 let c4_3:=c3_4
 let c3_2:=c4_3
 let c4_4:=c3_3
 if !(ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all3ne c3_3 fun c4_2 =>
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2) then true else
 all4 fun c2_2 =>
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2 && ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2) then true else
 all4 fun c2_5 =>
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c2_1 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c1_3 =>
 all4 fun c1_4 =>
 if !(ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_2 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c5_3 =>
 all4 fun c5_4 =>
 if !(ups6 c3_3 c3_4 c4_4 c5_4 c5_3 c4_3) then true else
 all4 fun c5_2 =>
 if !(ups6 c4_2 c4_3 c4_4 c5_4 c5_3 c5_2 && ups6 c3_2 c3_3 c4_3 c5_3 c5_2 c4_2) then true else
 all4 fun c5_5 =>
 if !(ups6 c4_3 c4_4 c4_5 c5_5 c5_4 c5_3 && ups6 c3_4 c3_5 c4_5 c5_5 c5_4 c4_4) then true else
 all4 fun c5_1 =>
 if !(ups6 c4_1 c4_2 c4_3 c5_3 c5_2 c5_1 && ups6 c3_1 c3_2 c4_2 c5_2 c5_1 c4_1) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c5_0 =>
 if !(ups6 c4_0 c4_1 c4_2 c5_2 c5_1 c5_0 && ups6 c3_0 c3_1 c4_1 c5_1 c5_0 c4_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c5_6 =>
 if !(ups6 c4_4 c4_5 c4_6 c5_6 c5_5 c5_4 && ups6 c3_5 c3_6 c4_6 c5_6 c5_5 c4_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 if !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5) then true else
 all4 fun c6_2 =>
 all4 fun c6_3 =>
 if !(ups6 c4_2 c4_3 c5_3 c6_3 c6_2 c5_2) then true else
 all4 fun c6_4 =>
 if !(ups6 c5_2 c5_3 c5_4 c6_4 c6_3 c6_2 && ups6 c4_3 c4_4 c5_4 c6_4 c6_3 c5_3) then true else
 all4 fun c6_1 =>
 if !(ups6 c5_1 c5_2 c5_3 c6_3 c6_2 c6_1 && ups6 c4_1 c4_2 c5_2 c6_2 c6_1 c5_1) then true else
 all4 fun c6_5 =>
 if !(ups6 c5_3 c5_4 c5_5 c6_5 c6_4 c6_3 && ups6 c4_4 c4_5 c5_5 c6_5 c6_4 c5_4) then true else
 all4 fun c6_0 =>
 if !(ups6 c5_0 c5_1 c5_2 c6_2 c6_1 c6_0 && ups6 c4_0 c4_1 c5_1 c6_1 c6_0 c5_0) then true else
 all4 fun c6_6 =>
 !(ups6 c5_4 c5_5 c5_6 c6_6 c6_5 c6_4 && ups6 c4_5 c4_6 c5_6 c6_6 c6_5 c5_5)
lemma L2bm_kernel_true:L2bm_kernel=true:=by decide
lemma L2bm_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g) (h23:g 2 3=0)
   (hAD23:AD g 2 3) (hnMD23 : ¬ MD g 2 3)
   (hAD33:AD g 3 3) (hMD33:MD g 3 3)
   (hMD32:MD g 3 2) (hnAD32 : ¬ AD g 3 2):False:=by
 have hn34:g 3 4 ≠ 0:=by simpa [MD,h23] using hnMD23
 have h33:g 3 3=g 2 4:=hAD23
 have h43:g 4 3=g 3 4:=hAD33
 have h32:g 3 2=g 3 4:=hMD32.symm.trans h43
 have h44:g 4 4=g 2 4:=hMD33.trans h33
 have hn42:g 4 2 ≠ g 2 4:=by intro heq;apply hnAD32;rw [AD,heq,h33]
 have h:=L2bm_kernel_true
 unfold L2bm_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 4
 have h:=a3 h hb 3 4 hn34
 have h:=s1 h (by have t:=u3 hg (2) (3);simp only [h23,h44,h43,h33] at t;exact t)
 have h:=a3 h hb 4 2 hn42
 have h:=s1 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h44,h43] at t;exact t)
 have h:=a4 h hb 2 2
 have h:=s2 h (by have t:=u2 hg (2) (2);simp only [h23,h33,h32] at t;exact t) (by have t:=u3 hg (2) (2);simp only [h23,h33,h43,h32] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=a4 h hb 3 5
 have h:=s1 h (by have t:=u2 hg (2) (3);simp only [h23,h33] at t;exact t)
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h44,h43] at t;exact t) (by have t:=u3 hg (2) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 2 1
 have h:=a4 h hb 3 1
 have h:=s1 h (by have t:=u2 hg (2) (1);simp only [h23,h33,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33,h43] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 1 3
 have h:=a4 h hb 1 4
 have h:=s1 h (by have t:=u3 hg (1) (3);simp only [h33,h23] at t;exact t)
 have h:=a4 h hb 1 2
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h23] at t;exact t) (by have t:=u3 hg (1) (2);simp only [h23,h33,h32] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=s2 h (by have t:=u2 hg (1) (3);simp only [h23] at t;exact t) (u3 hg (1) (4))
 have h:=a4 h hb 1 1
 have h:=s2 h (by have t:=u2 hg (1) (1);simp only [h23] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 5 3
 have h:=a4 h hb 5 4
 have h:=s1 h (by have t:=u3 hg (3) (3);simp only [h33,h44,h43] at t;exact t)
 have h:=a4 h hb 5 2
 have h:=s2 h (by have t:=u2 hg (4) (2);simp only [h43,h44] at t;exact t) (by have t:=u3 hg (3) (2);simp only [h32,h33,h43] at t;exact t)
 have h:=a4 h hb 5 5
 have h:=s2 h (by have t:=u2 hg (4) (3);simp only [h43,h44] at t;exact t) (by have t:=u3 hg (3) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 5 1
 have h:=s2 h (by have t:=u2 hg (4) (1);simp only [h43] at t;exact t) (by have t:=u3 hg (3) (1);simp only [h32] at t;exact t)
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (u2 hg (1) (0)) (u3 hg (1) (0))
 have h:=a4 h hb 5 0
 have h:=s2 h (u2 hg (4) (0)) (u3 hg (3) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (by have t:=u2 hg (3) (4);simp only [h44] at t;exact t) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 5 6
 have h:=s2 h (by have t:=u2 hg (4) (4);simp only [h44] at t;exact t) (u3 hg (3) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h23] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (by have t:=u3 hg (0) (3);simp only [h23] at t;exact t)
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (u3 hg (0) (1))
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have h:=s2 h (u2 hg (0) (4)) (u3 hg (0) (5))
 have h:=a4 h hb 6 2
 have h:=a4 h hb 6 3
 have h:=s1 h (by have t:=u3 hg (4) (2);simp only [h43] at t;exact t)
 have h:=a4 h hb 6 4
 have h:=s2 h (u2 hg (5) (2)) (by have t:=u3 hg (4) (3);simp only [h43,h44] at t;exact t)
 have h:=a4 h hb 6 1
 have h:=s2 h (u2 hg (5) (1)) (u3 hg (4) (1))
 have h:=a4 h hb 6 5
 have h:=s2 h (u2 hg (5) (3)) (by have t:=u3 hg (4) (4);simp only [h44] at t;exact t)
 have h:=a4 h hb 6 0
 have h:=s2 h (u2 hg (5) (0)) (u3 hg (4) (0))
 have h:=a4 h hb 6 6
 have hc_23_5_4:=(u2 hg (5) (4))
 have hc_32_4_5:=(u3 hg (4) (5))
 rw [hc_23_5_4,hc_32_4_5] at h
 exact Bool.false_ne_true h
def L5a_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all4 fun c2_4 =>
 all4 fun c3_4 =>
 all4 fun c4_4 =>
 let c3_2:=c2_3
 let c3_3:=c2_4
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 let c4_2:=c2_4
 let c4_3:=c3_4
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all3ne 0 fun c1_3 =>
 all4 fun c1_2 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 all4 fun c1_5 =>
 all4 fun c2_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1) then true else
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c2_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3) then true else
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5)
lemma L5a_kernel_true:L5a_kernel=true:=by decide
lemma L5a_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 7,g i j < 4)
   (hg:GoodRect 5 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hAD23:AD g 2 3) (hAD32:AD g 3 2) (hAD33:AD g 3 3)
   (hnAD12 : ¬ AD g 1 2):False:=by
 have h32:g 3 2=g 2 3:=hAD22
 have h33:g 3 3=g 2 4:=hAD23
 have h42:g 4 2=g 2 4:=hAD32.trans hAD23
 have h43:g 4 3=g 3 4:=hAD33
 have hn13:g 1 3 ≠ 0:=by intro heq;apply hnAD12;rw [AD,h22,heq]
 have h:=L5a_kernel_true
 unfold L5a_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a4 h hb 2 4
 have h:=a4 h hb 3 4
 have h:=a4 h hb 4 4
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h33,h32] at t;exact t)
 have h:=s3 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (2);simp only [h22,h33,h43,h42,h32] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h43,h33] at t;exact t)
 have h:=a3 h hb 1 3 hn13
 have h:=a4 h hb 1 2
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h33,h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h33] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=a4 h hb 1 5
 have h:=a4 h hb 2 1
 have h:=s1 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 3 1
 have h:=s2 h (by have t:=u2 hg (2) (1);simp only [h22,h33,h32] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32,h42] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=s1 h (u2 hg (1) (3))
 have h:=a4 h hb 3 5
 have h:=s2 h (by have t:=u2 hg (2) (3);simp only [h33] at t;exact t) (u3 hg (1) (4))
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h43] at t;exact t) (u3 hg (2) (4))
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32,h42] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (u2 hg (3) (4)) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have hc_23_0_4:=(u2 hg (0) (4))
 have hc_32_0_5:=(u3 hg (0) (5))
 rw [hc_23_0_4,hc_32_0_5] at h
 exact Bool.false_ne_true h
def L5b_kernel:Bool :=
 let c2_2:=0
 all4 fun c2_3 =>
 all4 fun c2_4 =>
 all4 fun c3_4 =>
 all4 fun c4_4 =>
 let c3_2:=c2_3
 let c3_3:=c2_4
 if !(ups6 c2_2 c2_3 c2_4 c3_4 c3_3 c3_2) then true else
 let c4_2:=c2_4
 let c4_3:=c3_4
 if !(ups6 c3_2 c3_3 c3_4 c4_4 c4_3 c4_2 && ups6 c2_2 c2_3 c3_3 c4_3 c4_2 c3_2 && ups6 c2_3 c2_4 c3_4 c4_4 c4_3 c3_3) then true else
 all4 fun c1_3 =>
 all4 fun c2_1 =>
 all3ne c2_1 fun c1_2 =>
 if !(ups6 c1_2 c1_3 c2_3 c3_3 c3_2 c2_2) then true else
 all4 fun c1_4 =>
 if !(ups6 c1_2 c1_3 c1_4 c2_4 c2_3 c2_2 && ups6 c1_3 c1_4 c2_4 c3_4 c3_3 c2_3) then true else
 all4 fun c1_1 =>
 if !(ups6 c1_1 c1_2 c1_3 c2_3 c2_2 c2_1) then true else
 all4 fun c1_5 =>
 all4 fun c3_1 =>
 if !(ups6 c2_1 c2_2 c2_3 c3_3 c3_2 c3_1 && ups6 c1_1 c1_2 c2_2 c3_2 c3_1 c2_1) then true else
 all4 fun c4_1 =>
 if !(ups6 c3_1 c3_2 c3_3 c4_3 c4_2 c4_1 && ups6 c2_1 c2_2 c3_2 c4_2 c4_1 c3_1) then true else
 all4 fun c2_5 =>
 if !(ups6 c1_3 c1_4 c1_5 c2_5 c2_4 c2_3) then true else
 all4 fun c3_5 =>
 if !(ups6 c2_3 c2_4 c2_5 c3_5 c3_4 c3_3 && ups6 c1_4 c1_5 c2_5 c3_5 c3_4 c2_4) then true else
 all4 fun c4_5 =>
 if !(ups6 c3_3 c3_4 c3_5 c4_5 c4_4 c4_3 && ups6 c2_4 c2_5 c3_5 c4_5 c4_4 c3_4) then true else
 all4 fun c2_0 =>
 all4 fun c3_0 =>
 if !(ups6 c2_0 c2_1 c2_2 c3_2 c3_1 c3_0) then true else
 all4 fun c4_0 =>
 if !(ups6 c3_0 c3_1 c3_2 c4_2 c4_1 c4_0 && ups6 c2_0 c2_1 c3_1 c4_1 c4_0 c3_0) then true else
 all4 fun c1_0 =>
 if !(ups6 c1_0 c1_1 c1_2 c2_2 c2_1 c2_0 && ups6 c1_0 c1_1 c2_1 c3_1 c3_0 c2_0) then true else
 all4 fun c2_6 =>
 all4 fun c3_6 =>
 if !(ups6 c2_4 c2_5 c2_6 c3_6 c3_5 c3_4) then true else
 all4 fun c4_6 =>
 if !(ups6 c3_4 c3_5 c3_6 c4_6 c4_5 c4_4 && ups6 c2_5 c2_6 c3_6 c4_6 c4_5 c3_5) then true else
 all4 fun c1_6 =>
 if !(ups6 c1_4 c1_5 c1_6 c2_6 c2_5 c2_4 && ups6 c1_5 c1_6 c2_6 c3_6 c3_5 c2_5) then true else
 all4 fun c0_2 =>
 all4 fun c0_3 =>
 if !(ups6 c0_2 c0_3 c1_3 c2_3 c2_2 c1_2) then true else
 all4 fun c0_4 =>
 if !(ups6 c0_2 c0_3 c0_4 c1_4 c1_3 c1_2 && ups6 c0_3 c0_4 c1_4 c2_4 c2_3 c1_3) then true else
 all4 fun c0_1 =>
 if !(ups6 c0_1 c0_2 c0_3 c1_3 c1_2 c1_1 && ups6 c0_1 c0_2 c1_2 c2_2 c2_1 c1_1) then true else
 all4 fun c0_5 =>
 if !(ups6 c0_3 c0_4 c0_5 c1_5 c1_4 c1_3 && ups6 c0_4 c0_5 c1_5 c2_5 c2_4 c1_4) then true else
 all4 fun c0_0 =>
 if !(ups6 c0_0 c0_1 c0_2 c1_2 c1_1 c1_0 && ups6 c0_0 c0_1 c1_1 c2_1 c2_0 c1_0) then true else
 all4 fun c0_6 =>
 !(ups6 c0_4 c0_5 c0_6 c1_6 c1_5 c1_4 && ups6 c0_5 c0_6 c1_6 c2_6 c2_5 c1_5)
lemma L5b_kernel_true:L5b_kernel=true:=by decide
lemma L5b_rect_zero {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 7,g i j < 4)
   (hg:GoodRect 5 7 g) (h22:g 2 2=0)
   (hAD22:AD g 2 2) (hAD23:AD g 2 3) (hAD32:AD g 3 2) (hAD33:AD g 3 3)
   (hnAD11 : ¬ AD g 1 1):False:=by
 have h32:g 3 2=g 2 3:=hAD22
 have h33:g 3 3=g 2 4:=hAD23
 have h42:g 4 2=g 2 4:=hAD32.trans hAD23
 have h43:g 4 3=g 3 4:=hAD33
 have hn12:g 1 2 ≠ g 2 1:=fun heq=>hnAD11 heq.symm
 have h:=L5b_kernel_true
 unfold L5b_kernel at h
 dsimp only at h
 have h:=a4 h hb 2 3
 have h:=a4 h hb 2 4
 have h:=a4 h hb 3 4
 have h:=a4 h hb 4 4
 have h:=s1 h (by have t:=u2 hg (2) (2);simp only [h22,h33,h32] at t;exact t)
 have h:=s3 h (by have t:=u2 hg (3) (2);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (2);simp only [h22,h33,h43,h42,h32] at t;exact t) (by have t:=u3 hg (2) (3);simp only [h43,h33] at t;exact t)
 have h:=a4 h hb 1 3
 have h:=a4 h hb 2 1
 have h:=a3 h hb 1 2 hn12
 have h:=s1 h (by have t:=u3 hg (1) (2);simp only [h33,h32,h22] at t;exact t)
 have h:=a4 h hb 1 4
 have h:=s2 h (by have t:=u2 hg (1) (2);simp only [h22] at t;exact t) (by have t:=u3 hg (1) (3);simp only [h33] at t;exact t)
 have h:=a4 h hb 1 1
 have h:=s1 h (by have t:=u2 hg (1) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 1 5
 have h:=a4 h hb 3 1
 have h:=s2 h (by have t:=u2 hg (2) (1);simp only [h22,h33,h32] at t;exact t) (by have t:=u3 hg (1) (1);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 1
 have h:=s2 h (by have t:=u2 hg (3) (1);simp only [h32,h33,h43,h42] at t;exact t) (by have t:=u3 hg (2) (1);simp only [h22,h32,h42] at t;exact t)
 have h:=a4 h hb 2 5
 have h:=s1 h (u2 hg (1) (3))
 have h:=a4 h hb 3 5
 have h:=s2 h (by have t:=u2 hg (2) (3);simp only [h33] at t;exact t) (u3 hg (1) (4))
 have h:=a4 h hb 4 5
 have h:=s2 h (by have t:=u2 hg (3) (3);simp only [h33,h43] at t;exact t) (u3 hg (2) (4))
 have h:=a4 h hb 2 0
 have h:=a4 h hb 3 0
 have h:=s1 h (by have t:=u2 hg (2) (0);simp only [h22,h32] at t;exact t)
 have h:=a4 h hb 4 0
 have h:=s2 h (by have t:=u2 hg (3) (0);simp only [h32,h42] at t;exact t) (u3 hg (2) (0))
 have h:=a4 h hb 1 0
 have h:=s2 h (by have t:=u2 hg (1) (0);simp only [h22] at t;exact t) (u3 hg (1) (0))
 have h:=a4 h hb 2 6
 have h:=a4 h hb 3 6
 have h:=s1 h (u2 hg (2) (4))
 have h:=a4 h hb 4 6
 have h:=s2 h (u2 hg (3) (4)) (u3 hg (2) (5))
 have h:=a4 h hb 1 6
 have h:=s2 h (u2 hg (1) (4)) (u3 hg (1) (5))
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have h:=s1 h (by have t:=u3 hg (0) (2);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 4
 have h:=s2 h (u2 hg (0) (2)) (u3 hg (0) (3))
 have h:=a4 h hb 0 1
 have h:=s2 h (u2 hg (0) (1)) (by have t:=u3 hg (0) (1);simp only [h22] at t;exact t)
 have h:=a4 h hb 0 5
 have h:=s2 h (u2 hg (0) (3)) (u3 hg (0) (4))
 have h:=a4 h hb 0 0
 have h:=s2 h (u2 hg (0) (0)) (u3 hg (0) (0))
 have h:=a4 h hb 0 6
 have hc_23_0_4:=(u2 hg (0) (4))
 have hc_32_0_5:=(u3 hg (0) (5))
 rw [hc_23_0_4,hc_32_0_5] at h
 exact Bool.false_ne_true h
lemma L1_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 6,g i j < 4)
   (hg:GoodRect 6 6 g):AD g 2 2\/MD g 2 2:=by
 by_contra hnot
 push Not at hnot
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 6,∀ j < 6,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 6 6 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L1_rect_zero hb' hg' h22
   (by rw [shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))];exact hnot.1)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnot.2)
lemma L2_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 7,g i j < 4)
   (hg:GoodRect 6 7 g) (hAD:AD g 2 2) (hnMD : ¬ MD g 2 2):AD g 2 3:=by
 by_contra hnAD23
 have hl1:AD (fun i j=>g (0+i) (1+j)) 2 2\/MD (fun i j=>g (0+i) (1+j)) 2 2 :=
   L1_rect (fun i hi j hj=>hb (0+i) (by omega) (1+j) (by omega))
     (hg.subgrid (H:=6) (W:=6) (i0:=0) (j0:=1) (by omega) (by omega))
 have hMD23:MD g 2 3:=by
   rcases hl1 with h|h
   · exact False.elim (hnAD23 (by simpa [AD] using h))
   · simpa [MD] using h
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 6,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 6 7 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2_rect_zero hb' hg' h22
   ((shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnMD)
   ((shiftK_fn_MD k 2 3 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hMD23)
   (by rw [shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))];exact hnAD23)
lemma L2p_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 8,g i j < 4)
   (hg:GoodRect 6 8 g)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD23:AD g 2 3) (hMD23:MD g 2 3)
   (hMD24:MD g 2 4) (hnAD24 : ¬ AD g 2 4):False:=by
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 6,∀ j < 8,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 6 8 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2p_rect_zero hb' hg' h22
   ((shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD22)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnMD22)
   ((shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hAD23)
   ((shiftK_fn_MD k 2 3 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hMD23)
   ((shiftK_fn_MD k 2 4 (hb 3 (by omega) 5 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hMD24)
   (by rw [shiftK_fn_AD k 2 4 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 5 (by omega))];exact hnAD24)
lemma L2b_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g)
   (hAD22:AD g 2 2) (hnMD22 : ¬ MD g 2 2)
   (hAD32:AD g 3 2) (hMD32:MD g 3 2)
   (hMD33:MD g 3 3) (hnAD33 : ¬ AD g 3 3):False:=by
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 7,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 7 7 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2b_rect_zero hb' hg' h22
   ((shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD22)
   (by rw [shiftK_fn_MD k 2 2 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 2 (by omega))];exact hnMD22)
   ((shiftK_fn_AD k 3 2 (hb 4 (by omega) 2 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hAD32)
   ((shiftK_fn_MD k 3 2 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 2 (by omega))).mpr hMD32)
   ((shiftK_fn_MD k 3 3 (hb 4 (by omega) 4 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hMD33)
   (by rw [shiftK_fn_AD k 3 3 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 4 (by omega))];exact hnAD33)
lemma L2bm_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 7,∀ j < 7,g i j < 4)
   (hg:GoodRect 7 7 g)
   (hAD23:AD g 2 3) (hnMD23 : ¬ MD g 2 3)
   (hAD33:AD g 3 3) (hMD33:MD g 3 3)
   (hMD32:MD g 3 2) (hnAD32 : ¬ AD g 3 2):False:=by
 let k:=(4-g 2 3) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 7,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 7 7 g':=goodRect_shiftK k hb hg
 have h23:g' 2 3=0:=by have:=hb 2 (by omega) 3 (by omega);simp only [g',shiftK_fn,k];omega
 exact L2bm_rect_zero hb' hg' h23
   ((shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hAD23)
   (by rw [shiftK_fn_MD k 2 3 (hb 3 (by omega) 4 (by omega)) (hb 2 (by omega) 3 (by omega))];exact hnMD23)
   ((shiftK_fn_AD k 3 3 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 4 (by omega))).mpr hAD33)
   ((shiftK_fn_MD k 3 3 (hb 4 (by omega) 4 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hMD33)
   ((shiftK_fn_MD k 3 2 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 2 (by omega))).mpr hMD32)
   (by rw [shiftK_fn_AD k 3 2 (hb 4 (by omega) 2 (by omega)) (hb 3 (by omega) 3 (by omega))];exact hnAD32)
lemma L5_rect {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 7,g i j < 4)
   (hg:GoodRect 5 7 g)
   (hAD22:AD g 2 2) (hAD23:AD g 2 3) (hAD32:AD g 3 2) (hAD33:AD g 3 3) :
   AD g 1 2/\AD g 1 1:=by
 let k:=(4-g 2 2) % 4
 let g':=shiftK_fn k g
 have hb' : ∀ i < 5,∀ j < 7,g' i j < 4:=fun i _ j _=>Nat.mod_lt _ (by omega)
 have hg':GoodRect 5 7 g':=goodRect_shiftK k hb hg
 have h22:g' 2 2=0:=by have:=hb 2 (by omega) 2 (by omega);simp only [g',shiftK_fn,k];omega
 have ha22:=(shiftK_fn_AD k 2 2 (hb 3 (by omega) 2 (by omega)) (hb 2 (by omega) 3 (by omega))).mpr hAD22
 have ha23:=(shiftK_fn_AD k 2 3 (hb 3 (by omega) 3 (by omega)) (hb 2 (by omega) 4 (by omega))).mpr hAD23
 have ha32:=(shiftK_fn_AD k 3 2 (hb 4 (by omega) 2 (by omega)) (hb 3 (by omega) 3 (by omega))).mpr hAD32
 have ha33:=(shiftK_fn_AD k 3 3 (hb 4 (by omega) 3 (by omega)) (hb 3 (by omega) 4 (by omega))).mpr hAD33
 constructor
 · by_contra hn12
   have hn12' : ¬ AD g' 1 2:=by
     rw [shiftK_fn_AD k 1 2 (hb 2 (by omega) 2 (by omega)) (hb 1 (by omega) 3 (by omega))];exact hn12
   exact L5a_rect_zero hb' hg' h22 ha22 ha23 ha32 ha33 hn12'
 · by_contra hn11
   have hn11' : ¬ AD g' 1 1:=by
     rw [shiftK_fn_AD k 1 1 (hb 2 (by omega) 1 (by omega)) (hb 1 (by omega) 2 (by omega))];exact hn11
   exact L5b_rect_zero hb' hg' h22 ha22 ha23 ha32 ha33 hn11'
lemma no_adj_AD_MD_H {H W r c:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g)
   (hr:r+1 < H) (hc:c+2 < W) :
   ¬ (AD g r c/\MD g r c/\AD g r (c+1)/\MD g r (c+1)):=by
 rintro ⟨h1,h2,h3,h4⟩
 have hu:=hg.ups23 hr hc
 simp only [AD,MD] at h1 h2 h3 h4
 have e1:g (r+1) c=g r (c+1):=h1
 have e2:g (r+1) (c+1)=g r c:=h2
 have e3:g r (c+2)=g r c:=h3.symm.trans h2
 have e4:g (r+1) (c+2)=g r (c+1):=h4
 rw [e1,e2,e3,e4] at hu
 simp only [ups6,lt1,beq_iff_eq] at hu
 omega
lemma no_adj_AD_MD_V {H W r c:ℕ} {g:ℕ->ℕ->ℕ} (hg:GoodRect H W g)
   (hr:r+2 < H) (hc:c+1 < W) :
   ¬ (AD g r c/\MD g r c/\AD g (r+1) c/\MD g (r+1) c):=by
 rintro ⟨h1,h2,h3,h4⟩
 have hu:=hg.ups32 hr hc
 simp only [AD,MD] at h1 h2 h3 h4
 have e1:g r (c+1)=g (r+1) c:=h1.symm
 have e2:g (r+1) (c+1)=g r c:=h2
 have e3:g (r+2) c=g r c:=h3.trans h2
 have e4:g (r+2) (c+1)=g (r+1) c:=h4
 rw [e1,e2,e3,e4] at hu
 simp only [ups6,lt1,beq_iff_eq] at hu
 omega
lemma L1_on_C {m r c:ℕ} {v:Grid m} (hv:GoodM m v)
   (hr1:2 ≤ r) (hr2:r+4 ≤ m) (hc1:2 ≤ c) (hc2:c+4 ≤ m) :
   AD (entM v) r c\/MD (entM v) r c:=by
 have hsub:=hv.subgrid (H:=6) (W:=6) (i0:=r-2) (j0:=c-2) (by omega) (by omega)
 have hl1:=L1_rect (fun i _ j _=>entM_lt4 v (r-2+i) (c-2+j)) hsub
 have e1:r-2+2=r:=by omega
 have e2:r-2+3=r+1:=by omega
 have e3:c-2+2=c:=by omega
 have e4:c-2+3=c+1:=by omega
 simpa [AD,MD,e1,e2,e3,e4] using hl1
lemma row_prop_right {m r c0:ℕ} {v:Grid m} (hv:GoodM m v)
   (hr1:2 ≤ r) (hr2:r+4 ≤ m) (hc1:2 ≤ c0) (_hc2:c0+4 ≤ m)
   (hAD0:AD (entM v) r c0) (hnMD0 : ¬ MD (entM v) r c0) :
   ∀ k,c0+k+4 ≤ m ->
     AD (entM v) r (c0+k) /\
       (MD (entM v) r (c0+k) -> ∃ k',k=k'+1/\AD (entM v) r (c0+k') /\ ¬ MD (entM v) r (c0+k')):=by
 intro k
 induction k with
 | zero =>
   intro _
   exact ⟨hAD0,fun hmd=>False.elim (hnMD0 hmd)⟩
 | succ k ih =>
   intro hkm
   have ihk:=ih (by omega)
   have hADc:=ihk.1
   by_cases hMDc:MD (entM v) r (c0+k)
   · rcases ihk.2 hMDc with ⟨k',rfl,hADp,hnMDp⟩
     have hl1:AD (entM v) r (c0+(k'+1)+1)\/MD (entM v) r (c0+(k'+1)+1) :=
       L1_on_C hv hr1 hr2 (by omega) (by omega)
     have hADn:AD (entM v) r (c0+(k'+1)+1):=by
       rcases hl1 with h|h
       · exact h
       · exfalso
         have hsub:=hv.subgrid (H:=6) (W:=8) (i0:=r-2) (j0:=c0+k'-2) (by omega) (by omega)
         have e1:r-2+2=r:=by omega
         have e2:r-2+3=r+1:=by omega
         have e3:c0+k'-2+2=c0+k':=by omega
         have e4:c0+k'-2+3=c0+(k'+1):=by omega
         have e5:c0+k'-2+4=c0+(k'+1)+1:=by omega
         have e6:c0+k'-2+5=c0+(k'+1)+2:=by omega
         have hADp':entM v (r+1) (c0+k')=entM v r (c0+(k'+1)):=by
           simpa [AD,Nat.add_assoc] using hADp
         have hnMDp':entM v (r+1) (c0+(k'+1)) ≠ entM v r (c0+k'):=by
           simpa [MD,Nat.add_assoc] using hnMDp
         exact L2p_rect (fun i _ j _=>entM_lt4 v (r-2+i) (c0+k'-2+j)) hsub
           (by simpa [AD,e1,e2,e3,e4] using hADp')
           (by simpa [MD,e1,e2,e3,e4] using hnMDp')
           (by simpa [AD,e1,e2,e4,e5] using hADc)
           (by simpa [MD,e1,e2,e4,e5] using hMDc)
           (by simpa [MD,e1,e2,e5,e6] using h)
           (by
             intro hcon
             have hcon':AD (entM v) r (c0+(k'+1)+1):=by
               simpa [AD,e1,e2,e5,e6] using hcon
             exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hADc,hMDc,hcon',h⟩)
     refine ⟨hADn,fun hMDn=>False.elim ?_⟩
     exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hADc,hMDc,hADn,hMDn⟩
   · have hsub:=hv.subgrid (H:=6) (W:=7) (i0:=r-2) (j0:=c0+k-2) (by omega) (by omega)
     have e1:r-2+2=r:=by omega
     have e2:r-2+3=r+1:=by omega
     have e3:c0+k-2+2=c0+k:=by omega
     have e4:c0+k-2+3=c0+k+1:=by omega
     have e5:c0+k-2+4=c0+k+2:=by omega
     have hADn:AD (entM v) r (c0+(k+1)):=by
       have hl2:=L2_rect (fun i _ j _=>entM_lt4 v (r-2+i) (c0+k-2+j)) hsub
         (by simpa [AD,e1,e2,e3,e4] using hADc)
         (by simpa [MD,e1,e2,e3,e4] using hMDc)
       simpa [AD,e1,e2,e4,e5,Nat.add_assoc] using hl2
     exact ⟨hADn,fun _=>⟨k,rfl,hADc,hMDc⟩⟩
lemma row_prop_all {m r c0:ℕ} {v:Grid m} (hv:GoodM m v)
   (hr1:2 ≤ r) (hr2:r+4 ≤ m) (hc1:2 ≤ c0) (hc2:c0+4 ≤ m)
   (hAD0:AD (entM v) r c0) (hnMD0 : ¬ MD (entM v) r c0) :
   ∀ c,2 ≤ c->c+4 ≤ m->AD (entM v) r c:=by
 intro c hc3 hc4
 by_cases hle:c0 ≤ c
 · have h:=(row_prop_right hv hr1 hr2 hc1 hc2 hAD0 hnMD0 (c-c0) (by omega)).1
   have ec:c0+(c-c0)=c:=by omega
   rwa [ec] at h
 · have hv':GoodM m (rot180 v):=rot180_goodM hv
   have hAD':AD (entM (rot180 v)) (m-2-r) (m-2-c0):=by
     rw [rot180_AD_iff v (by omega) (by omega)]
     have er:m-2-(m-2-r)=r:=by omega
     have ec:m-2-(m-2-c0)=c0:=by omega
     rwa [er,ec]
   have hnMD' : ¬ MD (entM (rot180 v)) (m-2-r) (m-2-c0):=by
     rw [rot180_MD_iff v (by omega) (by omega)]
     have er:m-2-(m-2-r)=r:=by omega
     have ec:m-2-(m-2-c0)=c0:=by omega
     rwa [er,ec]
   have h:=(row_prop_right hv' (by omega) (by omega) (by omega) (by omega) hAD' hnMD' (c0-c) (by omega)).1
   have ec:m-2-c0+(c0-c)=m-2-c:=by omega
   rw [ec,rot180_AD_iff v (by omega) (by omega)] at h
   have er:m-2-(m-2-r)=r:=by omega
   have ec2:m-2-(m-2-c)=c:=by omega
   rwa [er,ec2] at h
lemma col_prop_all {m r0 c:ℕ} {v:Grid m} (hv:GoodM m v)
   (hr1:2 ≤ r0) (hr2:r0+4 ≤ m) (hc1:2 ≤ c) (hc2:c+4 ≤ m)
   (hAD0:AD (entM v) r0 c) (hnMD0 : ¬ MD (entM v) r0 c) :
   ∀ r,2 ≤ r->r+4 ≤ m->AD (entM v) r c:=by
 intro r hr3 hr4
 have hv':GoodM m (trans_neg v):=trans_neg_goodM hv
 have hAD':AD (entM (trans_neg v)) c r0:=(trans_neg_AD_iff v (by omega) (by omega)).mpr hAD0
 have hnMD' : ¬ MD (entM (trans_neg v)) c r0:=by
   rw [trans_neg_MD_iff v (by omega) (by omega)]
   exact hnMD0
 have h:=row_prop_all hv' hc1 hc2 hr1 hr2 hAD' hnMD' r hr3 hr4
 exact (trans_neg_AD_iff v (by omega) (by omega)).mp h
lemma full_C_prop_above {m r0 c0:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:GoodM m v)
   (hr1:2 ≤ r0) (hr2:r0+4 ≤ m) (hc1:2 ≤ c0) (hc2:c0+4 ≤ m)
   (hAD0:AD (entM v) r0 c0) (hnMD0 : ¬ MD (entM v) r0 c0) :
   ∀ r,r0 ≤ r->r+4 ≤ m -> ∀ c,2 ≤ c->c+4 ≤ m->AD (entM v) r c:=by
 intro r hle hr4
 by_cases heq:r=r0
 · subst heq
   exact row_prop_all hv hr1 hr2 hc1 hc2 hAD0 hnMD0
 · have hlt:r0 < r:=by omega
   have hAD_r_c0:AD (entM v) r c0:=col_prop_all hv hr1 hr2 hc1 hc2 hAD0 hnMD0 r (by omega) hr4
   by_cases hMDr:MD (entM v) r c0
   · have hAD_rm1:AD (entM v) (r-1) c0:=col_prop_all hv hr1 hr2 hc1 hc2 hAD0 hnMD0 (r-1) (by omega) (by omega)
     have hnMD_rm1 : ¬ MD (entM v) (r-1) c0:=by
       intro hcon
       have e:(r-1)+1=r:=by omega
       exact no_adj_AD_MD_V hv (by omega) (by omega) ⟨hAD_rm1,hcon,by simpa [e] using hAD_r_c0,by simpa [e] using hMDr⟩
     have hAD_rm1':entM v r c0=entM v (r-1) (c0+1):=by
       have e:(r-1)+1=r:=by omega
       have t:=hAD_rm1;rw [AD,e] at t;exact t
     have hnMD_rm1':entM v r (c0+1) ≠ entM v (r-1) c0:=by
       have e:(r-1)+1=r:=by omega
       have t:=hnMD_rm1;rw [MD,e] at t;exact t
     by_cases hc_right:c0+5 ≤ m
     · have hl1:=L1_on_C hv (r:=r) (c:=c0+1) (by omega) hr4 (by omega) hc_right
       have hAD_rc1:AD (entM v) r (c0+1):=by
         rcases hl1 with h|h
         · exact h
         · exfalso
           have hsub:=hv.subgrid (H:=7) (W:=7) (i0:=r-3) (j0:=c0-2) (by omega) (by omega)
           have er1:r-3+2=r-1:=by omega
           have er2:r-3+3=r:=by omega
           have er3:r-3+4=r+1:=by omega
           have ec1:c0-2+2=c0:=by omega
           have ec2:c0-2+3=c0+1:=by omega
           have ec3:c0-2+4=c0+2:=by omega
           exact L2b_rect (fun i _ j _=>entM_lt4 v (r-3+i) (c0-2+j)) hsub
             (by simpa [AD,er1,er2,ec1,ec2] using hAD_rm1')
             (by simpa [MD,er1,er2,ec1,ec2] using hnMD_rm1')
             (by simpa [AD,er2,er3,ec1,ec2] using hAD_r_c0)
             (by simpa [MD,er2,er3,ec1,ec2] using hMDr)
             (by simpa [MD,er2,er3,ec2,ec3] using h)
             (by
               intro hcon
               have hcon':AD (entM v) r (c0+1):=by simpa [AD,er2,er3,ec2,ec3] using hcon
               exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hAD_r_c0,hMDr,hcon',h⟩)
       have hnMD_rc1 : ¬ MD (entM v) r (c0+1) :=
         fun hcon=>no_adj_AD_MD_H hv (by omega) (by omega) ⟨hAD_r_c0,hMDr,hAD_rc1,hcon⟩
       exact row_prop_all hv (by omega) hr4 (by omega) hc_right hAD_rc1 hnMD_rc1
     · have hc_left:3 ≤ c0:=by omega
       have hl1:=L1_on_C hv (r:=r) (c:=c0-1) (by omega) hr4 (by omega) (by omega)
       have hAD_rcl:AD (entM v) r (c0-1):=by
         rcases hl1 with h|h
         · exact h
         · exfalso
           have hsub:=hv.subgrid (H:=7) (W:=7) (i0:=r-3) (j0:=c0-3) (by omega) (by omega)
           have er1:r-3+2=r-1:=by omega
           have er2:r-3+3=r:=by omega
           have er3:r-3+4=r+1:=by omega
           have ec1:c0-3+2=c0-1:=by omega
           have ec2:c0-3+3=c0:=by omega
           have ec3:c0-3+4=c0+1:=by omega
           have hc_eq:(c0-1)+1=c0:=by omega
           have hAD_rm1'':entM v r c0=entM v (r-1) (c0+1):=hAD_rm1'
           have hnMD_rm1'':entM v r (c0+1) ≠ entM v (r-1) c0:=hnMD_rm1'
           have h':entM v (r+1) c0=entM v r (c0-1):=by
             have t:=h;rw [MD,hc_eq] at t;exact t
           exact L2bm_rect (fun i _ j _=>entM_lt4 v (r-3+i) (c0-3+j)) hsub
             (by simpa [AD,er1,er2,ec2,ec3] using hAD_rm1'')
             (by simpa [MD,er1,er2,ec2,ec3] using hnMD_rm1'')
             (by simpa [AD,er2,er3,ec2,ec3] using hAD_r_c0)
             (by simpa [MD,er2,er3,ec2,ec3] using hMDr)
             (by simpa [MD,er2,er3,ec1,ec2] using h')
             (by
               intro hcon
               have hcon':AD (entM v) r (c0-1):=by
                 have t:=hcon;simp only [AD,er2,er3,ec1,ec2] at t;rw [AD,hc_eq];exact t
               exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hcon',h,by simpa [hc_eq] using hAD_r_c0,by simpa [hc_eq] using hMDr⟩)
       have hnMD_rcl : ¬ MD (entM v) r (c0-1):=by
         intro hcon
         have ec_eq:(c0-1)+1=c0:=by omega
         exact no_adj_AD_MD_H hv (by omega) (by omega) ⟨hAD_rcl,hcon,by simpa [ec_eq] using hAD_r_c0,by simpa [ec_eq] using hMDr⟩
       exact row_prop_all hv (by omega) hr4 (by omega) (by omega) hAD_rcl hnMD_rcl
   · exact row_prop_all hv (by omega) hr4 hc1 hc2 hAD_r_c0 hMDr
lemma full_C_prop {m r0 c0:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:GoodM m v)
   (hr1:2 ≤ r0) (hr2:r0+4 ≤ m) (hc1:2 ≤ c0) (hc2:c0+4 ≤ m)
   (hAD0:AD (entM v) r0 c0) (hnMD0 : ¬ MD (entM v) r0 c0) :
   ∀ r c,2 ≤ r->r+4 ≤ m->2 ≤ c->c+4 ≤ m->AD (entM v) r c:=by
 intro r c hr3 hr4 hc3 hc4
 by_cases hle:r0 ≤ r
 · exact full_C_prop_above hm hv hr1 hr2 hc1 hc2 hAD0 hnMD0 r hle hr4 c hc3 hc4
 · have hv':GoodM m (rot180 v):=rot180_goodM hv
   have hAD':AD (entM (rot180 v)) (m-2-r0) (m-2-c0):=by
     rw [rot180_AD_iff v (by omega) (by omega)]
     have er:m-2-(m-2-r0)=r0:=by omega
     have ec:m-2-(m-2-c0)=c0:=by omega
     rwa [er,ec]
   have hnMD' : ¬ MD (entM (rot180 v)) (m-2-r0) (m-2-c0):=by
     rw [rot180_MD_iff v (by omega) (by omega)]
     have er:m-2-(m-2-r0)=r0:=by omega
     have ec:m-2-(m-2-c0)=c0:=by omega
     rwa [er,ec]
   have h:=full_C_prop_above hm hv' (by omega) (by omega) (by omega) (by omega)
     hAD' hnMD' (m-2-r) (by omega) (by omega) (m-2-c) (by omega) (by omega)
   rw [rot180_AD_iff v (by omega) (by omega)] at h
   have er:m-2-(m-2-r)=r:=by omega
   have ec:m-2-(m-2-c)=c:=by omega
   rwa [er,ec] at h
def Good_AD (m:ℕ) (v:Grid m):Prop :=
 GoodM m v /\ ∀ r c,2 ≤ r->r+4 ≤ m->2 ≤ c->c+4 ≤ m->AD (entM v) r c
def Good_MD (m:ℕ) (v:Grid m):Prop :=
 GoodM m v /\ ∀ r c,2 ≤ r->r+4 ≤ m->2 ≤ c->c+4 ≤ m->MD (entM v) r c
lemma good_AD_iff_mirror_MD {m:ℕ} (v:Grid m) :
   Good_AD m (mirrorH_neg v)<->Good_MD m v:=by
 constructor
 · rintro ⟨hg,had⟩
   refine ⟨by simpa [mirrorH_neg_invol] using mirrorH_neg_goodM hg,fun r c hr1 hr2 hc1 hc2 => ?_⟩
   have h:=had r (m-2-c) hr1 hr2 (by omega) (by omega)
   rw [mirrorH_neg_AD_iff v (by omega) (by omega)] at h
   have ec:m-2-(m-2-c)=c:=by omega
   rwa [ec] at h
 · rintro ⟨hg,hmd⟩
   refine ⟨mirrorH_neg_goodM hg,fun r c hr1 hr2 hc1 hc2 => ?_⟩
   rw [mirrorH_neg_AD_iff v (by omega) (by omega)]
   exact hmd r (m-2-c) hr1 hr2 (by omega) (by omega)
lemma goodM_dichotomy {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:GoodM m v) :
   Good_AD m v\/Good_MD m v:=by
 have h22:=L1_on_C hv (r:=2) (c:=2) (by omega) (by omega) (by omega) (by omega)
 have h23:=L1_on_C hv (r:=2) (c:=3) (by omega) (by omega) (by omega) (by omega)
 by_cases had22:AD (entM v) 2 2
 · by_cases hmd22:MD (entM v) 2 2
   · by_cases had23:AD (entM v) 2 3
     · have hnmd23 : ¬ MD (entM v) 2 3 :=
         fun hmd23=>no_adj_AD_MD_H hv (by omega) (by omega) ⟨had22,hmd22,had23,hmd23⟩
       left
       exact ⟨hv,full_C_prop hm hv (by omega) (by omega) (by omega) (by omega) had23 hnmd23⟩
     · have hmd23:MD (entM v) 2 3:=h23.resolve_left had23
       right
       rw [← good_AD_iff_mirror_MD]
       have hv':=mirrorH_neg_goodM hv
       have hAD':AD (entM (mirrorH_neg v)) 2 (m-5):=by
         rw [mirrorH_neg_AD_iff v (by omega) (by omega)]
         have ec:m-2-(m-5)=3:=by omega
         rwa [ec]
       have hnMD' : ¬ MD (entM (mirrorH_neg v)) 2 (m-5):=by
         rw [mirrorH_neg_MD_iff v (by omega) (by omega)]
         have ec:m-2-(m-5)=3:=by omega
         rwa [ec]
       exact ⟨hv',full_C_prop hm hv' (by omega) (by omega) (by omega) (by omega) hAD' hnMD'⟩
   · left
     exact ⟨hv,full_C_prop hm hv (by omega) (by omega) (by omega) (by omega) had22 hmd22⟩
 · have hmd22:MD (entM v) 2 2:=h22.resolve_left had22
   right
   rw [← good_AD_iff_mirror_MD]
   have hv':=mirrorH_neg_goodM hv
   have hAD':AD (entM (mirrorH_neg v)) 2 (m-4):=by
     rw [mirrorH_neg_AD_iff v (by omega) (by omega)]
     have ec:m-2-(m-4)=2:=by omega
     rwa [ec]
   have hnMD' : ¬ MD (entM (mirrorH_neg v)) 2 (m-4):=by
     rw [mirrorH_neg_MD_iff v (by omega) (by omega)]
     have ec:m-2-(m-4)=2:=by omega
     rwa [ec]
   exact ⟨hv',full_C_prop hm hv' (by omega) (by omega) (by omega) (by omega) hAD' hnMD'⟩
lemma good_AD_MD_disjoint {m:ℕ} (hm:7 ≤ m) {v:Grid m} :
   ¬ (Good_AD m v/\Good_MD m v):=by
 rintro ⟨⟨hv,had⟩,⟨_,hmd⟩⟩
 exact no_adj_AD_MD_H hv (by omega) (by omega)
   ⟨had 2 2 (by omega) (by omega) (by omega) (by omega),
    hmd 2 2 (by omega) (by omega) (by omega) (by omega),
    had 2 3 (by omega) (by omega) (by omega) (by omega),
    hmd 2 3 (by omega) (by omega) (by omega) (by omega)⟩
lemma AD_row1 {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {j:ℕ} (hj1:1 ≤ j) (hj2:j+5 ≤ m):AD (entM v) 1 j:=by
 by_cases hj:j=1
 · subst hj
   have hsub:=hv.1.subgrid (H:=5) (W:=7) (i0:=0) (j0:=0) (by omega) (by omega)
   have hl5:=L5_rect (fun i _ j _=>entM_lt4 v (0+i) (0+j)) hsub
     (by simpa [AD] using hv.2 2 2 (by omega) (by omega) (by omega) (by omega))
     (by simpa [AD] using hv.2 2 3 (by omega) (by omega) (by omega) (by omega))
     (by simpa [AD] using hv.2 3 2 (by omega) (by omega) (by omega) (by omega))
     (by simpa [AD] using hv.2 3 3 (by omega) (by omega) (by omega) (by omega))
   simpa [AD] using hl5.2
 · have hsub:=hv.1.subgrid (H:=5) (W:=7) (i0:=0) (j0:=j-2) (by omega) (by omega)
   have ec0:j-2+2=j:=by omega
   have ec1:j-2+3=j+1:=by omega
   have ec2:j-2+4=j+2:=by omega
   have hl5:=L5_rect (fun i _ k _=>entM_lt4 v (0+i) (j-2+k)) hsub
     (by simpa [AD,ec0,ec1] using hv.2 2 j (by omega) (by omega) (by omega) (by omega))
     (by simpa [AD,ec1,ec2] using hv.2 2 (j+1) (by omega) (by omega) (by omega) (by omega))
     (by simpa [AD,ec0,ec1] using hv.2 3 j (by omega) (by omega) (by omega) (by omega))
     (by simpa [AD,ec1,ec2] using hv.2 3 (j+1) (by omega) (by omega) (by omega) (by omega))
   simpa [AD,ec0,ec1] using hl5.1
lemma AD_col1 {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {i:ℕ} (hi1:1 ≤ i) (hi2:i+5 ≤ m):AD (entM v) i 1:=by
 have hv':Good_AD m (trans_neg v):=by
   refine ⟨trans_neg_goodM hv.1,fun r c hr1 hr2 hc1 hc2 => ?_⟩
   rw [trans_neg_AD_iff v (by omega) (by omega)]
   exact hv.2 c r hc1 hc2 hr1 hr2
 have h:=AD_row1 hm hv' hi1 hi2
 exact (trans_neg_AD_iff v (by omega) (by omega)).mp h
lemma AD_row_m3 {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {j:ℕ} (hj1:3 ≤ j) (hj2:j+3 ≤ m):AD (entM v) (m-3) j:=by
 have hv':Good_AD m (rot180 v):=by
   refine ⟨rot180_goodM hv.1,fun r c hr1 hr2 hc1 hc2 => ?_⟩
   rw [rot180_AD_iff v (by omega) (by omega)]
   exact hv.2 (m-2-r) (m-2-c) (by omega) (by omega) (by omega) (by omega)
 have h:=AD_row1 hm hv' (j:=m-2-j) (by omega) (by omega)
 rw [rot180_AD_iff v (by omega) (by omega)] at h
 have er:m-2-1=m-3:=by omega
 have ec:m-2-(m-2-j)=j:=by omega
 rwa [er,ec] at h
lemma AD_col_m3 {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {i:ℕ} (hi1:3 ≤ i) (hi2:i+3 ≤ m):AD (entM v) i (m-3):=by
 have hv':Good_AD m (trans_neg v):=by
   refine ⟨trans_neg_goodM hv.1,fun r c hr1 hr2 hc1 hc2 => ?_⟩
   rw [trans_neg_AD_iff v (by omega) (by omega)]
   exact hv.2 c r hc1 hc2 hr1 hr2
 have h:=AD_row_m3 hm hv' hi1 hi2
 exact (trans_neg_AD_iff v (by omega) (by omega)).mp h
def InDm (m i j:ℕ):Prop :=
 1 ≤ i/\i+2 ≤ m/\1 ≤ j/\j+2 ≤ m/\i ≤ j+(m-5)/\j ≤ i+(m-5)
lemma AD_on_Dm {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {i j:ℕ} (h1:InDm m i j) (h2:InDm m (i+1) (j-1)) (hj:1 ≤ j) :
   AD (entM v) i (j-1):=by
 rcases h1 with ⟨hi1,hi2,hj1,hj2,hij1,hij2⟩
 rcases h2 with ⟨hi1',hi2',hj1',hj2',hij1',hij2'⟩
 have hjm1:1 ≤ j-1:=by omega
 by_cases hi_low:i=1
 · subst hi_low
   exact AD_row1 hm hv hjm1 (by omega)
 · by_cases hi_high:i=m-3
   · subst hi_high
     exact AD_row_m3 hm hv (by omega) (by omega)
   · by_cases hj_low:j-1=1
     · rw [hj_low]
       exact AD_col1 hm hv hi1 (by omega)
     · by_cases hj_high:j-1=m-3
       · rw [hj_high]
         exact AD_col_m3 hm hv (by omega) (by omega)
       · exact hv.2 i (j-1) (by omega) (by omega) (by omega) (by omega)
def fDiag {m:ℕ} (v:Grid m) (k:ℕ):ℕ:=entM v (k / 2) (k-k / 2)
lemma mid_in_Dm {m k:ℕ} (hm:7 ≤ m) (hk1:2 ≤ k) (hk2:k+4 ≤ 2 * m) :
   InDm m (k / 2) (k-k / 2):=by
 refine ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
lemma diamond_diag_down {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {k:ℕ} (hk1:2 ≤ k) (_hk2:k+4 ≤ 2 * m) :
   ∀ d i j,i+j=k->InDm m i j->k / 2 ≤ i->i-k / 2=d->entM v i j=fDiag v k:=by
 intro d
 induction d with
 | zero =>
   intro i j hik _ hle hdiff
   have hi:i=k / 2:=by omega
   have hj:j=k-k / 2:=by omega
   subst hi;subst hj;rfl
 | succ d ih =>
   intro i j hik hij hle hdiff
   have hi_gt:k / 2 < i:=by omega
   have hprev_in:InDm m (i-1) (j+1):=by
     rcases hij with ⟨h1,h2,h3,h4,h5,h6⟩
     refine ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
   have had:AD (entM v) (i-1) j:=by
     have had':=AD_on_Dm hm hv hprev_in (by
       have e1:i-1+1=i:=by omega
       have e2:j+1-1=j:=by omega
       rwa [e1,e2]) (by omega)
     simpa [Nat.add_sub_cancel] using had'
   have heq:entM v i j=entM v (i-1) (j+1):=by
     have e:(i-1)+1=i:=by omega
     have h:=had
     rw [AD,e] at h
     exact h
   rw [heq]
   exact ih (i-1) (j+1) (by omega) hprev_in (by omega) (by omega)
lemma diamond_diag_up {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {k:ℕ} (hk1:2 ≤ k) (_hk2:k+4 ≤ 2 * m) :
   ∀ d i j,i+j=k->InDm m i j->i ≤ k / 2->k / 2-i=d->entM v i j=fDiag v k:=by
 intro d
 induction d with
 | zero =>
   intro i j hik _ hle hdiff
   have hi:i=k / 2:=by omega
   have hj:j=k-k / 2:=by omega
   subst hi;subst hj;rfl
 | succ d ih =>
   intro i j hik hij hle hdiff
   have hi_lt:i < k / 2:=by omega
   have hj_ge2:2 ≤ j:=by
     rcases hij with ⟨_,_,_,_,_,_⟩
     omega
   have hnext_in:InDm m (i+1) (j-1):=by
     rcases hij with ⟨h1,h2,h3,h4,h5,h6⟩
     refine ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
   have had:AD (entM v) i (j-1):=AD_on_Dm hm hv hij hnext_in (by omega)
   have heq:entM v i j=entM v (i+1) (j-1):=by
     have e:(j-1)+1=j:=by omega
     have h:=had
     rw [AD,e] at h
     exact h.symm
   rw [heq]
   exact ih (i+1) (j-1) (by omega) hnext_in (by omega) (by omega)
theorem diamond_diag {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {i j:ℕ} (hij:InDm m i j):entM v i j=fDiag v (i+j):=by
 have hk1:2 ≤ i+j:=by rcases hij with ⟨h1,_,h3,_⟩;omega
 have hk2:(i+j)+4 ≤ 2 * m:=by rcases hij with ⟨_,h2,_,h4,_⟩;omega
 by_cases hle:(i+j) / 2 ≤ i
 · exact diamond_diag_down hm hv hk1 hk2 (i-(i+j) / 2) i j rfl hij hle rfl
 · exact diamond_diag_up hm hv hk1 hk2 ((i+j) / 2-i) i j rfl hij (by omega) rfl
lemma fDiag_lt4 {m:ℕ} (v:Grid m) (k:ℕ):fDiag v k < 4 :=
 entM_lt4 v (k / 2) (k-k / 2)
lemma L4_ups6 (a b c d:ℕ) :
   ups6 a b c d c b =
     ((if a ≠ b then 1 else 0)+(if b ≠ c then 1 else 0)+(if c ≠ d then 1 else 0) == 1):=by
 unfold ups6 lt1
 congr 1
 split_ifs <;> omega
theorem fDiag_step3 {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {k:ℕ} (hk1:2 ≤ k) (hk2:k+7 ≤ 2 * m) :
   (if fDiag v k ≠ fDiag v (k+1) then 1 else 0) +
     (if fDiag v (k+1) ≠ fDiag v (k+2) then 1 else 0) +
     (if fDiag v (k+2) ≠ fDiag v (k+3) then 1 else 0)=1:=by
 by_cases heven:k % 2=0
 · let t:=k / 2
   have hk_eq:k=2 * t:=by omega
   have hu:=hv.1.ups23 (i:=t) (j:=t) (by omega) (by omega)
   have h00:entM v t t=fDiag v k:=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,hk_eq]
     ring_nf
   have h01:entM v t (t+1)=fDiag v (k+1):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h02:entM v t (t+2)=fDiag v (k+2):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h12:entM v (t+1) (t+2)=fDiag v (k+3):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h11:entM v (t+1) (t+1)=fDiag v (k+2):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h10:entM v (t+1) t=fDiag v (k+1):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   rw [h00,h01,h02,h12,h11,h10,L4_ups6,beq_iff_eq] at hu
   exact hu
 · let t:=(k-1) / 2
   have hk_eq:k=2 * t+1:=by omega
   have hu:=hv.1.ups32 (i:=t) (j:=t+1) (by omega) (by omega)
   have h00:entM v t (t+1)=fDiag v k:=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h01:entM v t (t+2)=fDiag v (k+1):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h11:entM v (t+1) (t+2)=fDiag v (k+2):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h21:entM v (t+2) (t+2)=fDiag v (k+3):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h20:entM v (t+2) (t+1)=fDiag v (k+2):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have h10:entM v (t+1) (t+1)=fDiag v (k+1):=by
     rw [diamond_diag hm hv ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
     congr 1;omega
   have e_t11:t+1+1=t+2:=by omega
   simp only [e_t11] at hu
   rw [h00,h01,h11,h21,h20,h10,L4_ups6,beq_iff_eq] at hu
   exact hu
lemma fDiag_period3_diff {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v) :
   ∃! p:Fin 3,∀ k,2 ≤ k->k+5 ≤ 2 * m ->
     ((fDiag v k ≠ fDiag v (k+1))<->k % 3=p.val):=by
 let d:ℕ->ℕ:=fun k=>if fDiag v k ≠ fDiag v (k+1) then 1 else 0
 have hd_step : ∀ k,2 ≤ k->k+7 ≤ 2 * m->d k+d (k+1)+d (k+2)=1 :=
   fun k hk1 hk2=>fDiag_step3 hm hv hk1 hk2
 have hd_per : ∀ k,2 ≤ k->k+8 ≤ 2 * m->d (k+3)=d k:=by
   intro k hk1 hk2
   have h1:=hd_step k hk1 (by omega)
   have h2:=hd_step (k+1) (by omega) hk2
   have e1:k+1+1=k+2:=by omega
   have e2:k+1+2=k+3:=by omega
   rw [e1,e2] at h2
   omega
 have hd_mod : ∀ k,2 ≤ k->k+5 ≤ 2 * m->d k=d (2+(k-2) % 3):=by
   intro k hk1 hk2
   have hrec : ∀ t k,2 ≤ k->k+5 ≤ 2 * m->k-2=t->d k=d (2+(k-2) % 3):=by
     intro t
     induction t using Nat.strong_induction_on with
     | h t ih =>
       intro k hk1 hk2 ht
       by_cases hlt:t < 3
       · have heq:2+(k-2) % 3=k:=by omega
         rw [heq]
       · have hk_ge5:5 ≤ k:=by omega
         have heq1:d k=d (k-3):=by
           have h:=hd_per (k-3) (by omega) (by omega)
           have e:k-3+3=k:=by omega
           rwa [e] at h
         have heq2:=ih (t-3) (by omega) (k-3) (by omega) (by omega) (by omega)
         have emod:(k-3-2) % 3=(k-2) % 3:=by omega
         rw [heq1,heq2,emod]
   exact hrec (k-2) k hk1 hk2 rfl
 have h234:=hd_step 2 (by omega) (by omega)
 have e21:2+1=3:=rfl
 have e22:2+2=4:=rfl
 rw [e21,e22] at h234
 have h01 : ∀ x,d x=0\/d x=1:=fun x=>by dsimp [d];split_ifs <;> omega
 have hp_ex : ∃ p:Fin 3,d 2=(if (2 % 3)=p.val then 1 else 0) /\
     d 3=(if (3 % 3)=p.val then 1 else 0) /\
     d 4=(if (4 % 3)=p.val then 1 else 0):=by
   rcases h01 2 with h2|h2 <;> rcases h01 3 with h3|h3 <;> rcases h01 4 with h4|h4 <;>
     simp only [h2,h3,h4] at h234
   · omega
   · refine ⟨⟨1,by omega⟩,by simp [h2],by simp [h3],by simp [h4]⟩
   · refine ⟨⟨0,by omega⟩,by simp [h2],by simp [h3],by simp [h4]⟩
   · omega
   · refine ⟨⟨2,by omega⟩,by simp [h2],by simp [h3],by simp [h4]⟩
   · omega
   · omega
   · omega
 rcases hp_ex with ⟨p,hp2,hp3,hp4⟩
 refine ⟨p,?_,?_⟩
 · intro k hk1 hk2
   have hdm:=hd_mod k hk1 hk2
   have hcases:(k-2) % 3=0\/(k-2) % 3=1\/(k-2) % 3=2:=by omega
   have hdk:d k=(if k % 3=p.val then 1 else 0):=by
     rcases hcases with hc|hc|hc
     · have ek:k % 3=2 % 3:=by omega
       rw [hdm,hc,Nat.add_zero,hp2,ek]
     · have ek:k % 3=3 % 3:=by omega
       rw [hdm,hc,hp3,ek]
     · have ek:k % 3=4 % 3:=by omega
       rw [hdm,hc,hp4,ek]
   dsimp [d] at hdk
   by_cases hne:fDiag v k ≠ fDiag v (k+1)
   · by_cases hmod:k % 3=p.val
     · exact ⟨fun _=>hmod,fun _=>hne⟩
     · simp [hne,hmod] at hdk
   · by_cases hmod:k % 3=p.val
     · simp [hne,hmod] at hdk
     · exact ⟨fun h=>absurd h hne,fun h=>absurd h hmod⟩
 · intro q hq
   ext
   have hp_all : ∀ k,2 ≤ k->k+5 ≤ 2 * m->((fDiag v k ≠ fDiag v (k+1))<->k % 3=p.val):=by
     intro k hk1 hk2
     have hdm:=hd_mod k hk1 hk2
     have hcases:(k-2) % 3=0\/(k-2) % 3=1\/(k-2) % 3=2:=by omega
     have hdk:d k=(if k % 3=p.val then 1 else 0):=by
       rcases hcases with hc|hc|hc
       · have ek:k % 3=2 % 3:=by omega
         rw [hdm,hc,Nat.add_zero,hp2,ek]
       · have ek:k % 3=3 % 3:=by omega
         rw [hdm,hc,hp3,ek]
       · have ek:k % 3=4 % 3:=by omega
         rw [hdm,hc,hp4,ek]
     dsimp [d] at hdk
     by_cases hne:fDiag v k ≠ fDiag v (k+1)
     · by_cases hmod:k % 3=p.val
       · exact ⟨fun _=>hmod,fun _=>hne⟩
       · simp [hne,hmod] at hdk
     · by_cases hmod:k % 3=p.val
       · simp [hne,hmod] at hdk
       · exact ⟨fun h=>absurd h hne,fun h=>absurd h hmod⟩
   let k0:=if p.val=2 then 2 else if p.val=0 then 3 else 4
   have hk0_mod:k0 % 3=p.val:=by dsimp [k0];split_ifs <;> omega
   have hne:fDiag v k0 ≠ fDiag v (k0+1):=(hp_all k0 (by dsimp [k0];split_ifs <;> omega) (by dsimp [k0];split_ifs <;> omega)).2 hk0_mod
   have hq_mod:k0 % 3=q.val:=(hq k0 (by dsimp [k0];split_ifs <;> omega) (by dsimp [k0];split_ifs <;> omega)).1 hne
   omega
def w:ℕ->ℕ
 | 0=>1
 | 1=>3
 | 2=>10
 | 3=>10
 | d+4=>10 * w (d+1)
lemma w_step (d:ℕ):w (d+3)=10 * w d:=by
 cases d <;> rfl
abbrev Tri (d:ℕ) := { p:Fin d × Fin d // p.1.val+p.2.val < d }
def extT (d:ℕ) (b:Fin 4) (t:Tri d->Fin 4) (i j:ℕ):ℕ :=
 if h:i+j < d then
   (t ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩).val
 else if i+j ≤ d+2 then b.val
 else (b.val+1) % 4
lemma extT_lt4 {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) (i j:ℕ):extT d b t i j < 4:=by
 unfold extT
 split_ifs
 · exact (t _).isLt
 · exact b.isLt
 · exact Nat.mod_lt _ (by omega)
lemma extT_in {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) {i j:ℕ} (h:i+j < d) :
   extT d b t i j=(t ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩).val:=by
 simp [extT,h]
lemma extT_mid {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) (i j:ℕ) (h1:d ≤ i+j) (h2:i+j ≤ d+2) :
   extT d b t i j=b.val:=by
 have hnot : ¬ (i+j < d):=by omega
 simp [extT,hnot,h2]
lemma extT_far {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) (i j:ℕ) (h1:d+3 ≤ i+j) :
   extT d b t i j=(b.val+1) % 4:=by
 have hnot1 : ¬ (i+j < d):=by omega
 have hnot2 : ¬ (i+j ≤ d+2):=by omega
 simp [extT,hnot1,hnot2]
lemma extT_mid0 {d:ℕ} (t:Tri d->Fin 4) {i j:ℕ} (h1:d ≤ i+j) (h2:i+j ≤ d+2) :
   extT d 0 t i j=0:=by
 rw [extT_mid t i j h1 h2];rfl
lemma extT_far0 {d:ℕ} (t:Tri d->Fin 4) {i j:ℕ} (h1:d+3 ≤ i+j) :
   extT d 0 t i j=1:=by
 rw [extT_far t i j h1];rfl
abbrev tc {d:ℕ} (i j:ℕ) (h:i+j < d:=by decide):Tri d:=⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩
lemma tm0 {d:ℕ} (t:Tri d->Fin 4) {i j:ℕ} (h1:d ≤ i+j:=by omega) (h2:i+j ≤ d+2:=by omega) :
   extT d 0 t i j=0:=extT_mid0 t h1 h2
def IsT (d:ℕ) (b:Fin 4) (t:Tri d->Fin 4):Prop :=
 ∀ i j,i+j < d ->
   ups (cyc23 (extT d b t) i j)=1/\ups (cyc32 (extT d b t) i j)=1
lemma isT_iff_fin {d:ℕ} {b:Fin 4} {t:Tri d->Fin 4} :
   IsT d b t <-> ∀ i:Fin d,∀ j:Fin d,i.val+j.val < d ->
     ups (cyc23 (extT d b t) i.val j.val)=1/\ups (cyc32 (extT d b t) i.val j.val)=1:=by
 constructor
 · intro h i j hij;exact h i.val j.val hij
 · intro h i j hij;exact h ⟨i,by omega⟩ ⟨j,by omega⟩ hij
instance (d:ℕ) (b:Fin 4):DecidablePred (IsT d b) :=
 fun _=>decidable_of_iff _ isT_iff_fin.symm
abbrev TSet (d:ℕ) (b:Fin 4) := { t:Tri d->Fin 4 // IsT d b t }
lemma isT_ups23 {d:ℕ} {b:Fin 4} {t:Tri d->Fin 4} (ht:IsT d b t)
   (i j:ℕ) (hij:i+j < d) :
   ups6 (extT d b t i j) (extT d b t i (j+1)) (extT d b t i (j+2))
        (extT d b t (i+1) (j+2)) (extT d b t (i+1) (j+1)) (extT d b t (i+1) j)=true:=by
 have h:=(ups_eq_one_iff_ups6 (cyc23 (extT d b t) i j)).1 (ht i j hij).1
 simpa [cyc23] using h
lemma isT_ups32 {d:ℕ} {b:Fin 4} {t:Tri d->Fin 4} (ht:IsT d b t)
   (i j:ℕ) (hij:i+j < d) :
   ups6 (extT d b t i j) (extT d b t i (j+1)) (extT d b t (i+1) (j+1))
        (extT d b t (i+2) (j+1)) (extT d b t (i+2) j) (extT d b t (i+1) j)=true:=by
 have h:=(ups_eq_one_iff_ups6 (cyc32 (extT d b t) i j)).1 (ht i j hij).2
 simpa [cyc32] using h
def shiftT1 {d:ℕ} (t:Tri d->Fin 4):Tri d->Fin 4:=fun x=>t x+1
lemma extT_shift1 {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) {i j:ℕ} (hij:i+j ≤ d+2) :
   extT d (b+1) (shiftT1 t) i j=(extT d b t i j+1) % 4:=by
 by_cases hlt:i+j < d
 · simp [extT_in _ hlt,shiftT1,Fin.val_add]
 · rw [extT_mid _ _ _ (by omega) hij,extT_mid _ _ _ (by omega) hij,Fin.val_add]
   simp
lemma isT_shift1_iff {d:ℕ} {b:Fin 4} (t:Tri d->Fin 4) :
   IsT d (b+1) (shiftT1 t)<->IsT d b t:=by
 have heq : ∀ i j,i+j < d ->
     ups (cyc23 (extT d (b+1) (shiftT1 t)) i j)=ups (cyc23 (extT d b t) i j) /\
     ups (cyc32 (extT d (b+1) (shiftT1 t)) i j)=ups (cyc32 (extT d b t) i j):=by
   intro i j hij
   constructor
   · have hcyc:cyc23 (extT d (b+1) (shiftT1 t)) i j=fun k=>(cyc23 (extT d b t) i j k+1) % 4:=by
       ext k
       rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
         exact extT_shift1 t (by omega)
     rw [hcyc]
     exact ups_shift1_fn _ (fun k _=>by
       rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;> exact extT_lt4 t _ _)
   · have hcyc:cyc32 (extT d (b+1) (shiftT1 t)) i j=fun k=>(cyc32 (extT d b t) i j k+1) % 4:=by
       ext k
       rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
         exact extT_shift1 t (by omega)
     rw [hcyc]
     exact ups_shift1_fn _ (fun k _=>by
       rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;> exact extT_lt4 t _ _)
 constructor
 · intro h i j hij
   have e:=heq i j hij
   exact ⟨e.1.symm.trans (h i j hij).1,e.2.symm.trans (h i j hij).2⟩
 · intro h i j hij
   have e:=heq i j hij
   exact ⟨e.1.trans (h i j hij).1,e.2.trans (h i j hij).2⟩
def shiftT1_equiv (d:ℕ) (b:Fin 4):TSet d b ≃ TSet d (b+1) where
 toFun t:=⟨shiftT1 t.1,(isT_shift1_iff t.1).mpr t.2⟩
 invFun t:=⟨shiftT1 (shiftT1 (shiftT1 t.1)),by
   have h1:=(isT_shift1_iff (b:=b+1) t.1).mpr t.2
   have h2:=(isT_shift1_iff (b:=b+2) (shiftT1 t.1)).mpr
     (by rwa [show b+1+1=b+2 by fin_cases b <;> rfl] at h1)
   have h3:=(isT_shift1_iff (b:=b+3) (shiftT1 (shiftT1 t.1))).mpr
     (by rwa [show b+2+1=b+3 by fin_cases b <;> rfl] at h2)
   rwa [show b+3+1=b by fin_cases b <;> rfl] at h3⟩
 left_inv t:=by
   ext x
   simp only [shiftT1]
   have hz : ∀ y:Fin 4,y+1+1+1+1=y:=fun y=>by fin_cases y <;> rfl
   exact congrArg Fin.val (hz (t.1 x))
 right_inv t:=by
   ext x
   simp only [shiftT1]
   have hz : ∀ y:Fin 4,y+1+1+1+1=y:=fun y=>by fin_cases y <;> rfl
   exact congrArg Fin.val (hz (t.1 x))
lemma TSet_card_eq_zero (d:ℕ) (b:Fin 4) :
   Fintype.card (TSet d b)=Fintype.card (TSet d 0):=by
 fin_cases b
 · rfl
 · exact (Fintype.card_congr (shiftT1_equiv d 0)).symm
 · exact ((Fintype.card_congr (shiftT1_equiv d 0)).trans (Fintype.card_congr (shiftT1_equiv d 1))).symm
 · exact ((Fintype.card_congr (shiftT1_equiv d 0)).trans
     ((Fintype.card_congr (shiftT1_equiv d 1)).trans (Fintype.card_congr (shiftT1_equiv d 2)))).symm
def sum4 (f:ℕ->ℕ):ℕ:=f 0+f 1+f 2+f 3
def sum3ne (x:ℕ) (f:ℕ->ℕ):ℕ :=
 (if x == 0 then 0 else f 0)+(if x == 1 then 0 else f 1) +
 (if x == 2 then 0 else f 2)+(if x == 3 then 0 else f 3)
lemma sum4_eq_sum (f:ℕ->ℕ):sum4 f = ∑ x:Fin 4,f x.val:=by
 rw [Fin.sum_univ_four]
 rfl
lemma if_not_sum4 (c:Bool) (f:ℕ->ℕ) :
   (if !c then 0 else sum4 f)=sum4 (fun x=>if !c then 0 else f x):=by
 cases c <;> simp [sum4]
lemma if_not_if (c1 c2:Bool) (a:ℕ) :
   (if !c1 then 0 else if !c2 then 0 else a)=if !(c1 && c2) then 0 else a:=by
 cases c1 <;> cases c2 <;> simp
lemma if_not_one (c1 c2:Bool) :
   (if !c1 then 0 else if c2 then 1 else 0)=if (c1 && c2) then 1 else 0:=by
 cases c1 <;> cases c2 <;> simp
lemma TSet_card_0:Fintype.card (TSet 0 0)=1:=by
 have huniq:Unique (TSet 0 0) :=
   { default:=⟨fun x=>absurd x.2 (by omega),fun i j hij=>by omega⟩
     uniq:=fun t=>by ext x;exact absurd x.2 (by omega) }
 exact Fintype.card_unique
lemma TSet_card_1:Fintype.card (TSet 1 0)=3:=by
 let e:TSet 1 0 ≃ { x:Fin 4 // x ≠ 0 } :=
   { toFun:=fun t=>⟨t.1 (tc 0 0),by
       have hu:ups6 (t.1 (tc 0 0)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=1),
             tm0 t.1 (i:=0) (j:=2),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=1),
             tm0 t.1 (i:=1) (j:=0)] at ht
         exact ht
       intro h0
       rw [h0] at hu
       revert hu;decide⟩
     invFun:=fun x=>⟨fun _=>x.1,by
       intro i j hij
       have hi:i=0:=by omega
       have hj:j=0:=by omega
       subst hi;subst hj
       rcases x with ⟨xv,hx⟩
       have hups:ups6 xv.val 0 0 0 0 0=true:=by
         fin_cases xv <;> simp_all [ups6,lt1]
       constructor <;> rw [ups_eq_one_iff_ups6]
       · simpa (disch:=omega) only [cyc23,extT_in,extT_mid0] using hups
       · simpa (disch:=omega) only [cyc32,extT_in,extT_mid0] using hups⟩
     left_inv:=fun t=>by
       ext p
       have hp1:p.1.1=⟨0,by decide⟩:=Fin.ext (by have:=p.2;omega)
       have hp2:p.1.2=⟨0,by decide⟩:=Fin.ext (by have:=p.2;omega)
       have hp:p=(tc 0 0):=Subtype.ext (Prod.ext hp1 hp2)
       rw [hp]
     right_inv:=fun x=>rfl }
 rw [Fintype.card_congr e]
 decide
def T2_fast:ℕ :=
 let p0_2:=0
 let p0_3:=0
 let p1_1:=0
 let p1_2:=0
 let p1_3:=0
 let p2_0:=0
 let p2_1:=0
 let p2_2:=0
 let p3_0:=0
 let p3_1:=0
 sum4 fun p1_0 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then 0 else
 sum4 fun p0_0 =>
 sum4 fun p0_1 =>
 if ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1 then 1 else 0
def T2_pred (p1_0 p0_0 p0_1:ℕ):Bool :=
 ups6 p1_0 0 0 0 0 0 &&
 ups6 p1_0 0 0 0 0 0 &&
 ups6 p0_0 p0_1 0 0 0 p1_0 &&
 ups6 p0_1 0 0 0 0 0 &&
 ups6 p0_0 p0_1 0 0 0 p1_0 &&
 ups6 p0_1 0 0 0 0 0
lemma T2_fast_eq:T2_fast=10:=by decide
lemma T2_fast_eq_sum :
   T2_fast = ∑ p1_0:Fin 4,∑ p0_0:Fin 4,∑ p0_1:Fin 4,
     if T2_pred p1_0.val p0_0.val p0_1.val then 1 else 0:=by
 unfold T2_fast T2_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TSet_card_2:Fintype.card (TSet 2 0)=10:=by
 let e:TSet 2 0 ≃ { p:Fin 4 × Fin 4 × Fin 4 // T2_pred p.1.val p.2.1.val p.2.2.val=true } :=
   { toFun:=fun t=>⟨(t.1 (tc 1 0),
                          t.1 (tc 0 0),
                          t.1 (tc 0 1)),by
       have h00:ups6 (t.1 (tc 0 0)).val
                       (t.1 (tc 0 1)).val 0 0 0
                       (t.1 (tc 1 0)).val=true:=by
         have ht:=isT_ups23 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=2),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=1),
             extT_in t.1 (by omega)] at ht
         exact ht
       have h01:ups6 (t.1 (tc 0 1)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 0 1 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=2),
             tm0 t.1 (i:=0) (j:=3),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=1)] at ht
         exact ht
       have h10:ups6 (t.1 (tc 1 0)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 1 0 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=1),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=2) (j:=1),
             tm0 t.1 (i:=2) (j:=0)] at ht
         exact ht
       simp only [T2_pred,h00,h01,h10,Bool.and_self]⟩
     invFun:=fun p=>⟨fun x =>
       if x.1.1.val=1 then p.1.1 else if x.1.2.val=0 then p.1.2.1 else p.1.2.2,by
       intro i j hij
       have hp:=p.2
       simp only [T2_pred,Bool.and_eq_true] at hp
       rcases hp with ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
       have hcases:(i=0/\j=0)\/(i=0/\j=1)\/(i=1/\j=0):=by omega
       rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h3
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h5
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h4
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h6
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h1
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h2⟩
     left_inv:=fun t=>by
       ext x
       have hx:=x.2
       have hcases:(x.1.1.val=1/\x.1.2.val=0) \/
                     (x.1.1.val=0/\x.1.2.val=0) \/
                     (x.1.1.val=0/\x.1.2.val=1):=by omega
       rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
       · have hx':x=(tc 1 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 1) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
     right_inv:=fun p=>by ext <;> simp }
 rw [Fintype.card_congr e,Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:Fin 4 × Fin 4 × Fin 4,if T2_pred x.1.val x.2.1.val x.2.2.val=true then 1 else 0) =
     ∑ p1_0:Fin 4,∑ p0_0:Fin 4,∑ p0_1:Fin 4,
       if T2_pred p1_0.val p0_0.val p0_1.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← T2_fast_eq_sum,T2_fast_eq]
def T3_fast:ℕ :=
 let p0_3:=0
 let p0_4:=0
 let p1_2:=0
 let p1_3:=0
 let p1_4:=0
 let p2_1:=0
 let p2_2:=0
 let p2_3:=0
 let p3_0:=0
 let p3_1:=0
 let p3_2:=0
 let p4_0:=0
 let p4_1:=0
 sum4 fun p2_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0) then 0 else
 sum4 fun p1_0 =>
 sum4 fun p1_1 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then 0 else
 sum4 fun p0_0 =>
 sum4 fun p0_1 =>
 if !(ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then 0 else
 sum4 fun p0_2 =>
 if ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2 then 1 else 0
def T3_pred (p2_0 p1_0 p1_1 p0_0 p0_1 p0_2:ℕ):Bool :=
 ups6 p2_0 0 0 0 0 0 &&
 ups6 p2_0 0 0 0 0 0 &&
 ups6 p1_0 p1_1 0 0 0 p2_0 &&
 ups6 p1_1 0 0 0 0 0 &&
 ups6 p1_0 p1_1 0 0 0 p2_0 &&
 ups6 p1_1 0 0 0 0 0 &&
 ups6 p0_0 p0_1 p1_1 0 p2_0 p1_0 &&
 ups6 p0_0 p0_1 p0_2 0 p1_1 p1_0 &&
 ups6 p0_1 p0_2 0 0 0 p1_1 &&
 ups6 p0_2 0 0 0 0 0 &&
 ups6 p0_1 p0_2 0 0 0 p1_1 &&
 ups6 p0_2 0 0 0 0 0
lemma T3_fast_eq:T3_fast=10:=by decide
lemma T3_fast_eq_sum :
   T3_fast = ∑ p2_0:Fin 4,∑ p1_0:Fin 4,∑ p1_1:Fin 4,
     ∑ p0_0:Fin 4,∑ p0_1:Fin 4,∑ p0_2:Fin 4,
     if T3_pred p2_0.val p1_0.val p1_1.val p0_0.val p0_1.val p0_2.val then 1 else 0:=by
 unfold T3_fast T3_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TSet_card_3:Fintype.card (TSet 3 0)=10:=by
 let e:TSet 3 0 ≃ { p:Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 //
     T3_pred p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.1.val p.2.2.2.2.2.val=true } :=
   { toFun:=fun t=>⟨(t.1 (tc 2 0),
                          t.1 (tc 1 0),
                          t.1 (tc 1 1),
                          t.1 (tc 0 0),
                          t.1 (tc 0 1),
                          t.1 (tc 0 2)),by
       have h20:ups6 (t.1 (tc 2 0)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 2 0 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=2) (j:=1),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=3) (j:=2),
             tm0 t.1 (i:=3) (j:=1),
             tm0 t.1 (i:=3) (j:=0)] at ht
         exact ht
       have h10:ups6 (t.1 (tc 1 0)).val
                       (t.1 (tc 1 1)).val 0 0 0
                       (t.1 (tc 2 0)).val=true:=by
         have ht:=isT_ups23 t.2 1 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=2) (j:=1),
             extT_in t.1 (by omega)] at ht
         exact ht
       have h11:ups6 (t.1 (tc 1 1)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 1 1 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=2),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=2) (j:=3),
             tm0 t.1 (i:=2) (j:=2),
             tm0 t.1 (i:=2) (j:=1)] at ht
         exact ht
       have h00:ups6 (t.1 (tc 0 0)).val
                       (t.1 (tc 0 1)).val
                       (t.1 (tc 0 2)).val 0
                       (t.1 (tc 1 1)).val
                       (t.1 (tc 1 0)).val=true:=by
         have ht:=isT_ups23 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=1) (j:=2),
             extT_in t.1 (by omega),extT_in t.1 (by omega)] at ht
         exact ht
       have g00:ups6 (t.1 (tc 0 0)).val
                       (t.1 (tc 0 1)).val
                       (t.1 (tc 1 1)).val 0
                       (t.1 (tc 2 0)).val
                       (t.1 (tc 1 0)).val=true:=by
         have ht:=isT_ups32 t.2 0 0 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=2) (j:=1),
             extT_in t.1 (by omega),extT_in t.1 (by omega)] at ht
         exact ht
       have h01:ups6 (t.1 (tc 0 1)).val
                       (t.1 (tc 0 2)).val 0 0 0
                       (t.1 (tc 1 1)).val=true:=by
         have ht:=isT_ups23 t.2 0 1 (by omega)
         rw [extT_in t.1 (by omega),extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=3),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=1) (j:=2),
             extT_in t.1 (by omega)] at ht
         exact ht
       have h02:ups6 (t.1 (tc 0 2)).val 0 0 0 0 0=true:=by
         have ht:=isT_ups23 t.2 0 2 (by omega)
         rw [extT_in t.1 (by omega),
             tm0 t.1 (i:=0) (j:=3),
             tm0 t.1 (i:=0) (j:=4),
             tm0 t.1 (i:=1) (j:=4),
             tm0 t.1 (i:=1) (j:=3),
             tm0 t.1 (i:=1) (j:=2)] at ht
         exact ht
       simp only [T3_pred,h20,h10,h11,h00,g00,h01,h02,Bool.and_self]⟩
     invFun:=fun p=>⟨fun x =>
       if x.1.1.val=2 then p.1.1
       else if x.1.1.val=1 then (if x.1.2.val=0 then p.1.2.1 else p.1.2.2.1)
       else if x.1.2.val=0 then p.1.2.2.2.1
       else if x.1.2.val=1 then p.1.2.2.2.2.1
       else p.1.2.2.2.2.2,by
       intro i j hij
       have hp:=p.2
       simp only [T3_pred,Bool.and_eq_true] at hp
       rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩
       have hcases:(i=0/\j=0)\/(i=0/\j=1)\/(i=0/\j=2) \/
                     (i=1/\j=0)\/(i=1/\j=1)\/(i=2/\j=0):=by omega
       rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h8
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h7
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h9
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h11
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h10
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h12
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h3
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h5
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h4
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h6
       · constructor <;> rw [ups_eq_one_iff_ups6]
         · simp (disch:=omega) only [cyc23,extT_in,extT_mid0];simpa using h1
         · simp (disch:=omega) only [cyc32,extT_in,extT_mid0];simpa using h2⟩
     left_inv:=fun t=>by
       ext x
       have hx:=x.2
       have hcases:(x.1.1.val=2/\x.1.2.val=0) \/
                     (x.1.1.val=1/\x.1.2.val=0)\/(x.1.1.val=1/\x.1.2.val=1) \/
                     (x.1.1.val=0/\x.1.2.val=0)\/(x.1.1.val=0/\x.1.2.val=1) \/
                     (x.1.1.val=0/\x.1.2.val=2):=by omega
       rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
       · have hx':x=(tc 2 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 1 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 1 1) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 0) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 1) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
       · have hx':x=(tc 0 2) :=
           Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2));rw [hx'];simp
     right_inv:=fun p=>by ext <;> simp }
 rw [Fintype.card_congr e,Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4,
     if T3_pred x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.val=true then 1 else 0) =
     ∑ p2_0:Fin 4,∑ p1_0:Fin 4,∑ p1_1:Fin 4,
     ∑ p0_0:Fin 4,∑ p0_1:Fin 4,∑ p0_2:Fin 4,
       if T3_pred p2_0.val p1_0.val p1_1.val p0_0.val p0_1.val p0_2.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← T3_fast_eq_sum,T3_fast_eq]
def T4_band_kernel:Bool :=
 let p0_4:=0
 let p0_5:=0
 let p1_3:=0
 let p1_4:=0
 let p1_5:=0
 let p2_2:=0
 let p2_3:=0
 let p2_4:=0
 let p3_1:=0
 let p3_2:=0
 let p3_3:=0
 let p4_0:=0
 let p4_1:=0
 let p4_2:=0
 let p5_0:=0
 let p5_1:=0
 all4 fun p3_0 =>
 if !(ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p3_0 p3_1 p4_1 p5_1 p5_0 p4_0) then true else
 all4 fun p2_0 =>
 all4 fun p2_1 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1) then true else
 all4 fun p1_0 =>
 all4 fun p1_1 =>
 if !(ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p0_0 =>
 all4 fun p0_1 =>
 if !(ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else (p1_1 != 0) && p0_1 == p1_1 && p0_2 == p1_1 && p1_0 == p1_1 && p1_2 == p1_1 && p2_0 == p1_1 && p2_1 == p1_1
lemma T4_band_kernel_true:T4_band_kernel=true:=by decide
lemma T4_band (t:TSet 4 0) :
   let c:=extT 4 0 t.1 1 1
   c ≠ 0 /\ ∀ i j,1 ≤ i+j->i+j ≤ 3 -> ¬ (i=0/\j=3) -> ¬ (i=3/\j=0) ->
     extT 4 0 t.1 i j=c:=by
 have h:=T4_band_kernel_true
 unfold T4_band_kernel at h
 dsimp only at h
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 3 0)
 have u_0_0:ups6 (extT 4 0 t.1 3 0) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 3 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=4) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=4) (j:=1) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=4) (j:=0) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_0_0,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 2 0)
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 2 1)
 have u_2_0:ups6 (extT 4 0 t.1 2 0) (extT 4 0 t.1 2 1) 0 0 0 (extT 4 0 t.1 3 0)=true:=by
   have ht:=isT_ups23 t.2 2 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega)] at ht
   exact ht
 have u_2_1:ups6 (extT 4 0 t.1 2 1) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 2 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=2) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_2_0,u_2_1,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 1 0)
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 1 1)
 have u_4_0:ups6 (extT 4 0 t.1 1 0) (extT 4 0 t.1 1 1) (extT 4 0 t.1 2 1) 0 (extT 4 0 t.1 3 0) (extT 4 0 t.1 2 0)=true:=by
   have ht:=isT_ups32 t.2 1 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=3) (j:=1) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_4_0])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 1 2)
 have u_5_0:ups6 (extT 4 0 t.1 1 0) (extT 4 0 t.1 1 1) (extT 4 0 t.1 1 2) 0 (extT 4 0 t.1 2 1) (extT 4 0 t.1 2 0)=true:=by
   have ht:=isT_ups23 t.2 1 0 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have u_5_1:ups6 (extT 4 0 t.1 1 1) (extT 4 0 t.1 1 2) 0 0 0 (extT 4 0 t.1 2 1)=true:=by
   have ht:=isT_ups23 t.2 1 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have u_5_2:ups6 (extT 4 0 t.1 1 2) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 1 2 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=3) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_5_0,u_5_1,u_5_2,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 0)
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 1)
 have u_7_0:ups6 (extT 4 0 t.1 0 0) (extT 4 0 t.1 0 1) (extT 4 0 t.1 1 1) (extT 4 0 t.1 2 1) (extT 4 0 t.1 2 0) (extT 4 0 t.1 1 0)=true:=by
   have ht:=isT_ups32 t.2 0 0 (by omega)
   exact ht
 have h:=s1 h (by simp only [u_7_0])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 2)
 have u_8_0:ups6 (extT 4 0 t.1 0 0) (extT 4 0 t.1 0 1) (extT 4 0 t.1 0 2) (extT 4 0 t.1 1 2) (extT 4 0 t.1 1 1) (extT 4 0 t.1 1 0)=true:=by
   have ht:=isT_ups23 t.2 0 0 (by omega)
   exact ht
 have u_8_1:ups6 (extT 4 0 t.1 0 1) (extT 4 0 t.1 0 2) (extT 4 0 t.1 1 2) 0 (extT 4 0 t.1 2 1) (extT 4 0 t.1 1 1)=true:=by
   have ht:=isT_ups32 t.2 0 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=2) (j:=2) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_8_0,u_8_1,Bool.and_self])
 have h:=all4_elim h (extT_lt4 (b:=0) t.1 0 3)
 have u_9_0:ups6 (extT 4 0 t.1 0 1) (extT 4 0 t.1 0 2) (extT 4 0 t.1 0 3) 0 (extT 4 0 t.1 1 2) (extT 4 0 t.1 1 1)=true:=by
   have ht:=isT_ups23 t.2 0 1 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega)] at ht
   exact ht
 have u_9_1:ups6 (extT 4 0 t.1 0 2) (extT 4 0 t.1 0 3) 0 0 0 (extT 4 0 t.1 1 2)=true:=by
   have ht:=isT_ups23 t.2 0 2 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=0) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega)] at ht
   exact ht
 have u_9_2:ups6 (extT 4 0 t.1 0 3) 0 0 0 0 0=true:=by
   have ht:=isT_ups23 t.2 0 3 (by omega)
   rw [extT_mid0 (d:=4) t.1 (i:=0) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=0) (j:=5) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=5) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=4) (by omega) (by omega),extT_mid0 (d:=4) t.1 (i:=1) (j:=3) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [u_9_0,u_9_1,u_9_2,Bool.and_self])
 simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
 refine ⟨h1,fun i j hij1 hij2 hn1 hn2 => ?_⟩
 have hcases:(i=0/\j=1)\/(i=0/\j=2)\/(i=1/\j=0)\/(i=1/\j=1) \/
               (i=1/\j=2)\/(i=2/\j=0)\/(i=2/\j=1):=by omega
 rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · exact h2
 · exact h3
 · exact h4
 · rfl
 · exact h5
 · exact h6
 · exact h7
def Tband6_kernel:Bool :=
 all3ne 0 fun bnext =>
 let p0_5:=0
 let p1_4:=0
 let p1_5:=0
 let p2_3:=0
 let p2_4:=0
 let p2_5:=0
 let p3_2:=0
 let p3_3:=0
 let p3_4:=0
 let p3_5:=bnext
 let p4_1:=0
 let p4_2:=0
 let p4_3:=0
 let p4_4:=bnext
 let p4_5:=bnext
 let p5_0:=0
 let p5_1:=0
 let p5_2:=0
 let p5_3:=bnext
 let p5_4:=bnext
 let p5_5:=bnext
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3 && ups6 p3_2 p3_3 p3_4 p4_4 p4_3 p4_2 && ups6 p3_3 p3_4 p3_5 p4_5 p4_4 p4_3 && ups6 p4_1 p4_2 p4_3 p5_3 p5_2 p5_1 && ups6 p4_2 p4_3 p4_4 p5_4 p5_3 p5_2 && ups6 p4_3 p4_4 p4_5 p5_5 p5_4 p5_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3 && ups6 p2_4 p2_5 p3_5 p4_5 p4_4 p3_4 && ups6 p3_2 p3_3 p4_3 p5_3 p5_2 p4_2 && ups6 p3_3 p3_4 p4_4 p5_4 p5_3 p4_3 && ups6 p3_4 p3_5 p4_5 p5_5 p5_4 p4_4) then true else
 all4 fun p4_0 =>
 if !(ups6 p4_0 p4_1 p4_2 p5_2 p5_1 p5_0) then true else
 all4 fun p3_0 =>
 all4 fun p3_1 =>
 if !(ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p3_1 p3_2 p3_3 p4_3 p4_2 p4_1 && ups6 p3_0 p3_1 p4_1 p5_1 p5_0 p4_0 && ups6 p3_1 p3_2 p4_2 p5_2 p5_1 p4_1) then true else
 all4 fun p2_0 =>
 all4 fun p2_1 =>
 if !(ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0) then true else
 all4 fun p2_2 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then true else
 all4 fun p1_0 =>
 all4 fun p1_1 =>
 if !(ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then true else
 all4 fun p1_3 =>
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p0_0 =>
 all4 fun p0_1 =>
 if !(ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4) then true else (p1_3 != 0) && p0_2 == p1_3 && p0_3 == p1_3 && p1_1 == p1_3 && p1_2 == p1_3 && p2_0 == p1_3 && p2_1 == p1_3 && p2_2 == p1_3 && p3_0 == p1_3 && p3_1 == p1_3
lemma Tband6_kernel_true:Tband6_kernel=true:=by decide
lemma band6_cases {i j:ℕ} (hi:i ≤ 4) (hj:j ≤ 4) (hij1:2 ≤ i+j) (hij2:i+j ≤ 4)
   (hn1 : ¬ (i=0/\j=4)) (hn2 : ¬ (i=4/\j=0)) :
   (i=0/\j=2)\/(i=0/\j=3)\/(i=1/\j=1)\/(i=1/\j=2) \/
   (i=1/\j=3)\/(i=2/\j=0)\/(i=2/\j=1)\/(i=2/\j=2) \/
   (i=3/\j=0)\/(i=3/\j=1):=by
 omega
lemma Tband6_rect {bnext:ℕ} (hbnext_lt:bnext < 4) (hbnext_ne:bnext ≠ 0)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 6,g i j < 4) (hg:GoodRect 6 6 g)
   (hmid : ∀ i < 6,∀ j < 6,5 ≤ i+j->i+j ≤ 7->g i j=0)
   (hfar : ∀ i < 6,∀ j < 6,8 ≤ i+j->g i j=bnext) :
   g 1 3 ≠ 0 /\ ∀ i ≤ 4,∀ j ≤ 4,2 ≤ i+j->i+j ≤ 4 -> ¬ (i=0/\j=4) -> ¬ (i=4/\j=0) ->
     g i j=g 1 3:=by
 have h:=Tband6_kernel_true
 unfold Tband6_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hbnext_lt hbnext_ne
 have hi_0:ups6 0 0 0 bnext 0 0=true:=by
   have ht:=u2 hg (2) (3)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 5 (by omega) (by omega) (by omega),hfar 3 (by omega) 5 (by omega) (by omega),hmid 3 (by omega) 4 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hi_2:ups6 0 0 bnext bnext bnext 0=true:=by
   have ht:=u2 hg (3) (3)
   rw [hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 4 (by omega) (by omega) (by omega),hfar 3 (by omega) 5 (by omega) (by omega),hfar 4 (by omega) 5 (by omega) (by omega),hfar 4 (by omega) 4 (by omega) (by omega),hmid 4 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hi_5:ups6 0 bnext bnext bnext bnext bnext=true:=by
   have ht:=u2 hg (4) (3)
   rw [hmid 4 (by omega) 3 (by omega) (by omega) (by omega),hfar 4 (by omega) 4 (by omega) (by omega),hfar 4 (by omega) 5 (by omega) (by omega),hfar 5 (by omega) 5 (by omega) (by omega),hfar 5 (by omega) 4 (by omega) (by omega),hfar 5 (by omega) 3 (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_2,hi_5,Bool.and_self])
 have h:=a4 h hb 4 0
 have hs_0_0:ups6 (g 4 0) 0 0 0 0 0=true:=by
   have ht:=u2 hg (4) (0)
   rw [hmid 4 (by omega) 1 (by omega) (by omega) (by omega),hmid 4 (by omega) 2 (by omega) (by omega) (by omega),hmid 5 (by omega) 2 (by omega) (by omega) (by omega),hmid 5 (by omega) 1 (by omega) (by omega) (by omega),hmid 5 (by omega) 0 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_0_0])
 have h:=a4 h hb 3 0
 have h:=a4 h hb 3 1
 have hs_2_0:ups6 (g 3 0) (g 3 1) 0 0 0 (g 4 0)=true:=by
   have ht:=u2 hg (3) (0)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega),hmid 4 (by omega) 2 (by omega) (by omega) (by omega),hmid 4 (by omega) 1 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_2_1:ups6 (g 3 1) 0 0 0 0 0=true:=by
   have ht:=u2 hg (3) (1)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 4 (by omega) 3 (by omega) (by omega) (by omega),hmid 4 (by omega) 2 (by omega) (by omega) (by omega),hmid 4 (by omega) 1 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0,hs_2_1,Bool.and_self])
 have h:=a4 h hb 2 0
 have h:=a4 h hb 2 1
 have hs_4_0:ups6 (g 2 0) (g 2 1) (g 3 1) 0 (g 4 0) (g 3 0)=true:=by
   have ht:=u3 hg (2) (0)
   rw [hmid 4 (by omega) 1 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0])
 have h:=a4 h hb 2 2
 have hs_5_0:ups6 (g 2 0) (g 2 1) (g 2 2) 0 (g 3 1) (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_5_1:ups6 (g 2 1) (g 2 2) 0 0 0 (g 3 1)=true:=by
   have ht:=u2 hg (2) (1)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_5_2:ups6 (g 2 2) 0 0 0 0 0=true:=by
   have ht:=u2 hg (2) (2)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 3 (by omega) 4 (by omega) (by omega) (by omega),hmid 3 (by omega) 3 (by omega) (by omega) (by omega),hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,hs_5_2,Bool.and_self])
 have h:=a4 h hb 1 0
 have h:=a4 h hb 1 1
 have hs_7_0:ups6 (g 1 0) (g 1 1) (g 2 1) (g 3 1) (g 3 0) (g 2 0)=true:=by
   have ht:=u3 hg (1) (0)
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 1 2
 have hs_8_0:ups6 (g 1 0) (g 1 1) (g 1 2) (g 2 2) (g 2 1) (g 2 0)=true:=by
   have ht:=u2 hg (1) (0)
   exact ht
 have hs_8_1:ups6 (g 1 1) (g 1 2) (g 2 2) 0 (g 3 1) (g 2 1)=true:=by
   have ht:=u3 hg (1) (1)
   rw [hmid 3 (by omega) 2 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 1 3
 have hs_9_0:ups6 (g 1 1) (g 1 2) (g 1 3) 0 (g 2 2) (g 2 1)=true:=by
   have ht:=u2 hg (1) (1)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_9_1:ups6 (g 1 2) (g 1 3) 0 0 0 (g 2 2)=true:=by
   have ht:=u2 hg (1) (2)
   rw [hmid 1 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_9_2:ups6 (g 1 3) 0 0 0 0 0=true:=by
   have ht:=u2 hg (1) (3)
   rw [hmid 1 (by omega) 4 (by omega) (by omega) (by omega),hmid 1 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,hs_9_2,Bool.and_self])
 have h:=a4 h hb 0 0
 have h:=a4 h hb 0 1
 have hs_11_0:ups6 (g 0 0) (g 0 1) (g 1 1) (g 2 1) (g 2 0) (g 1 0)=true:=by
   have ht:=u3 hg (0) (0)
   exact ht
 have h:=s1 h (by simp only [hs_11_0])
 have h:=a4 h hb 0 2
 have hs_12_0:ups6 (g 0 0) (g 0 1) (g 0 2) (g 1 2) (g 1 1) (g 1 0)=true:=by
   have ht:=u2 hg (0) (0)
   exact ht
 have hs_12_1:ups6 (g 0 1) (g 0 2) (g 1 2) (g 2 2) (g 2 1) (g 1 1)=true:=by
   have ht:=u3 hg (0) (1)
   exact ht
 have h:=s1 h (by simp only [hs_12_0,hs_12_1,Bool.and_self])
 have h:=a4 h hb 0 3
 have hs_13_0:ups6 (g 0 1) (g 0 2) (g 0 3) (g 1 3) (g 1 2) (g 1 1)=true:=by
   have ht:=u2 hg (0) (1)
   exact ht
 have hs_13_1:ups6 (g 0 2) (g 0 3) (g 1 3) 0 (g 2 2) (g 1 2)=true:=by
   have ht:=u3 hg (0) (2)
   rw [hmid 2 (by omega) 3 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_13_0,hs_13_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have hs_14_0:ups6 (g 0 2) (g 0 3) (g 0 4) 0 (g 1 3) (g 1 2)=true:=by
   have ht:=u2 hg (0) (2)
   rw [hmid 1 (by omega) 4 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_14_1:ups6 (g 0 3) (g 0 4) 0 0 0 (g 1 3)=true:=by
   have ht:=u2 hg (0) (3)
   rw [hmid 0 (by omega) 5 (by omega) (by omega) (by omega),hmid 1 (by omega) 5 (by omega) (by omega) (by omega),hmid 1 (by omega) 4 (by omega) (by omega) (by omega)] at ht
   exact ht
 have hs_14_3:ups6 (g 0 4) 0 0 0 0 0=true:=by
   have ht:=u3 hg (0) (4)
   rw [hmid 0 (by omega) 5 (by omega) (by omega) (by omega),hmid 1 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 5 (by omega) (by omega) (by omega),hmid 2 (by omega) 4 (by omega) (by omega) (by omega),hmid 1 (by omega) 4 (by omega) (by omega) (by omega)] at ht
   exact ht
 have h:=s1 h (by simp only [hs_14_0,hs_14_1,hs_14_3,Bool.and_self])
 simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
 refine ⟨h1,fun i hi j hj hij1 hij2 hn1 hn2 => ?_⟩
 have hcases:=band6_cases hi hj hij1 hij2 hn1 hn2
 rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
                    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · exact h2
 · exact h3
 · exact h4
 · exact h5
 · rfl
 · exact h6
 · exact h7
 · exact h8
 · exact h9
 · exact h10
lemma extT_out0_7 {d:ℕ} (t:Tri d->Fin 4) {i0 j0 a b:ℕ} (hij:i0+j0+5=d)
   (h1:5 ≤ a+b) (h2:a+b ≤ 7):extT d 0 t (i0+a) (j0+b)=0 :=
 extT_mid0 t (by omega) (by omega)
lemma extT_out0_8 {d:ℕ} (t:Tri d->Fin 4) {i0 j0 a b:ℕ} (hij:i0+j0+5=d)
   (h1:8 ≤ a+b):extT d 0 t (i0+a) (j0+b)=1 :=
 extT_far0 t (by omega)
lemma extT_subgrid_good6 {d:ℕ} (t:TSet d 0) {i0 j0:ℕ} (hij:i0+j0+5=d) :
   GoodRect 6 6 (fun i j=>extT d 0 t.1 (i0+i) (j0+j)):=by
 constructor
 · intro i j hi hj
   by_cases hlt:i0+i+(j0+j) < d
   · have h1:=(t.2 (i0+i) (j0+j) hlt).1
     have hcyc:cyc23 (fun i j=>extT d 0 t.1 (i0+i) (j0+j)) i j =
         cyc23 (extT d 0 t.1) (i0+i) (j0+j):=by
       ext k;rcases k with _|_|_|_|_|k <;> simp [cyc23,Nat.add_assoc]
     rw [hcyc];exact h1
   · rw [ups_eq_one_iff_ups6]
     simp only [cyc23]
     have hi':i=0\/i=1\/i=2\/i=3\/i=4:=by omega
     have hj':j=0\/j=1\/j=2\/j=3:=by omega
     rcases hi' with rfl|rfl|rfl|rfl|rfl <;>
       rcases hj' with rfl|rfl|rfl|rfl <;>
       first
       | (exfalso;omega)
       | (simp (disch:=omega) only [extT_out0_7 t.1 hij,extT_out0_8 t.1 hij];decide)
 · intro i j hi hj
   by_cases hlt:i0+i+(j0+j) < d
   · have h2:=(t.2 (i0+i) (j0+j) hlt).2
     have hcyc:cyc32 (fun i j=>extT d 0 t.1 (i0+i) (j0+j)) i j =
         cyc32 (extT d 0 t.1) (i0+i) (j0+j):=by
       ext k;rcases k with _|_|_|_|_|k <;> simp [cyc32,Nat.add_assoc]
     rw [hcyc];exact h2
   · rw [ups_eq_one_iff_ups6]
     simp only [cyc32]
     have hi':i=0\/i=1\/i=2\/i=3:=by omega
     have hj':j=0\/j=1\/j=2\/j=3\/j=4:=by omega
     rcases hi' with rfl|rfl|rfl|rfl <;>
       rcases hj' with rfl|rfl|rfl|rfl|rfl <;>
       first
       | (exfalso;omega)
       | (simp (disch:=omega) only [extT_out0_7 t.1 hij,extT_out0_8 t.1 hij];decide)
lemma Tband6_on_T {d:ℕ} (_hd:5 ≤ d) (t:TSet d 0) {i0 j0:ℕ} (hij:i0+j0+5=d) :
   let g:=fun i j=>extT d 0 t.1 (i0+i) (j0+j)
   g 1 3 ≠ 0 /\ ∀ i ≤ 4,∀ j ≤ 4,2 ≤ i+j->i+j ≤ 4 -> ¬ (i=0/\j=4) -> ¬ (i=4/\j=0) ->
     g i j=g 1 3:=by
 refine Tband6_rect (bnext:=1) (by omega) (by omega)
   (fun i _ j _=>extT_lt4 t.1 _ _) (extT_subgrid_good6 t hij) ?_ ?_
 · intro i _ j _ h1 h2
   exact extT_mid0 t.1 (by omega) (by omega)
 · intro i _ j _ h1
   exact extT_far0 t.1 (by omega)
lemma T_band_ge4 {d:ℕ} (hd:4 ≤ d) (t:TSet d 0) :
   let c:=extT d 0 t.1 1 (d-3)
   c ≠ 0 /\ ∀ i j,d-3 ≤ i+j->i+j ≤ d-1 -> ¬ (i=0/\j=d-1) -> ¬ (i=d-1/\j=0) ->
     extT d 0 t.1 i j=c:=by
 by_cases hd4:d=4
 · subst hd4
   exact T4_band t
 · have hd5:5 ≤ d:=by omega
   have htop:=Tband6_on_T hd5 t (i0:=0) (j0:=d-5) (by omega)
   have hpt : ∀ i0,i0 ≤ d-5 ->
       extT d 0 t.1 (i0+1) (d-5-i0+3)=extT d 0 t.1 1 (d-2):=by
     intro i0
     induction i0 with
     | zero =>
       intro _
       rw [show d-5-0+3=d-2 by omega]
     | succ k ih =>
       intro hk
       have hpk:=Tband6_on_T hd5 t (i0:=k) (j0:=d-5-k) (by omega)
       have eq1:=hpk.2 2 (by omega) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
       have ea:k+2=(k+1)+1:=by omega
       have eb:d-5-k+2=d-5-(k+1)+3:=by omega
       have hc:extT d 0 t.1 (k+1+1) (d-5-(k+1)+3)=extT d 0 t.1 (k+1) (d-5-k+3):=by
         dsimp only at eq1
         rw [← ea,← eb]
         exact eq1
       exact hc.trans (ih (by omega))
   have htop1_ne:extT d 0 t.1 1 (d-2) ≠ 0:=by
     simpa only [Nat.zero_add,show d-5+3=d-2 by omega] using htop.1
   have hc_ne:extT d 0 t.1 1 (d-3) ≠ 0:=by
     have h13:=htop.2 1 (by omega) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
     dsimp only at h13
     have e1:0+1=1:=rfl
     have e2:d-5+2=d-3:=by omega
     have e3:d-5+3=d-2:=by omega
     rw [e1,e2,e3] at h13
     rw [h13]
     exact htop1_ne
   refine ⟨hc_ne,fun i j hij1 hij2 hn1 hn2 => ?_⟩
   have hc_eq:extT d 0 t.1 1 (d-2)=extT d 0 t.1 1 (d-3):=by
     have h12:=htop.2 1 (by omega) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
     dsimp only at h12
     have e1:0+1=1:=rfl
     have e2:d-5+2=d-3:=by omega
     have e3:d-5+3=d-2:=by omega
     rw [e1,e2,e3] at h12
     exact h12.symm
   have hpatch_eq : ∀ i0,i0 ≤ d-5 ->
       extT d 0 t.1 (i0+1) (d-5-i0+3)=extT d 0 t.1 1 (d-3):=by
     intro i0 hi0
     exact (hpt i0 hi0).trans hc_eq
   let i0:=max (i-3) (d-5-j)
   have hi0_le:i0 ≤ d-5:=by
     dsimp only [i0];omega
   have hp:=Tband6_on_T hd5 t (i0:=i0) (j0:=d-5-i0) (by omega)
   have hi_loc1:i0 ≤ i:=by dsimp only [i0];omega
   have hi_loc2:i-i0 ≤ 4:=by dsimp only [i0];omega
   have hj_loc1:d-5-i0 ≤ j:=by dsimp only [i0];omega
   have hj_loc2:j-(d-5-i0) ≤ 4:=by dsimp only [i0];omega
   have hn_loc1 : ¬ (i-i0=0/\j-(d-5-i0)=4):=by
     intro ⟨ha,hb⟩;apply hn1;constructor <;> omega
   have hn_loc2 : ¬ (i-i0=4/\j-(d-5-i0)=0):=by
     dsimp only [i0];omega
   have heq:=hp.2 (i-i0) hi_loc2 (j-(d-5-i0)) hj_loc2
     (by omega) (by omega) hn_loc1 hn_loc2
   dsimp only at heq
   have ei:i0+(i-i0)=i:=by omega
   have ej:d-5-i0+(j-(d-5-i0))=j:=by omega
   rw [ei,ej] at heq
   exact heq.trans (hpatch_eq i0 hi0_le)
def corner_ok (c x y:Fin 4):Bool :=
 (c != 0) && (x != 0) && (y != 0) &&
 ups6 c.val c.val x.val 0 c.val c.val &&
 ups6 c.val x.val 0 0 0 c.val &&
 ups6 c.val c.val c.val 0 y.val c.val &&
 ups6 c.val c.val 0 0 0 y.val
lemma corner_ok_card:Fintype.card { p:Fin 4 × Fin 4 × Fin 4 // corner_ok p.1 p.2.1 p.2.2=true } = 10:=by
 decide
lemma corner_ok_of_T {d:ℕ} (hd:4 ≤ d) (t:TSet d 0) :
   let c:Fin 4:=t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩
   let x:Fin 4:=t.1 ⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩
   let y:Fin 4:=t.1 ⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩
   corner_ok c x y=true:=by
 intro c x y
 have hband:=T_band_ge4 hd t
 have hc_val:c.val=extT d 0 t.1 1 (d-3):=(extT_in t.1 (by omega)).symm
 have hx_val:x.val=extT d 0 t.1 0 (d-1):=(extT_in t.1 (by omega)).symm
 have hy_val:y.val=extT d 0 t.1 (d-1) 0:=(extT_in t.1 (by omega)).symm
 have hc_ne:c ≠ 0:=by intro h0;apply hband.1;rw [← hc_val,h0];rfl
 have hx_ne:x ≠ 0:=by
   have hu:=isT_ups23 t.2 0 (d-1) (by omega)
   rw [← hx_val,
       tm0 t.1 (i:=0) (j:=d-1+1),
       tm0 t.1 (i:=0) (j:=d-1+2),
       tm0 t.1 (i:=0+1) (j:=d-1+2),
       tm0 t.1 (i:=0+1) (j:=d-1+1),
       tm0 t.1 (i:=0+1) (j:=d-1)] at hu
   intro h0;rw [h0] at hu;revert hu;decide
 have hy_ne:y ≠ 0:=by
   have hu:=isT_ups23 t.2 (d-1) 0 (by omega)
   rw [← hy_val,
       tm0 t.1 (i:=d-1) (j:=0+1),
       tm0 t.1 (i:=d-1) (j:=0+2),
       tm0 t.1 (i:=d-1+1) (j:=0+2),
       tm0 t.1 (i:=d-1+1) (j:=0+1),
       tm0 t.1 (i:=d-1+1) (j:=0)] at hu
   intro h0;rw [h0] at hu;revert hu;decide
 have hu1:=isT_ups23 t.2 0 (d-3) (by omega)
 have hu2:=isT_ups23 t.2 0 (d-2) (by omega)
 have hu3:=isT_ups32 t.2 (d-3) 0 (by omega)
 have hu4:=isT_ups32 t.2 (d-2) 0 (by omega)
 have hb_at : ∀ i j,d-3 ≤ i+j->i+j ≤ d-1 -> ¬(i=0/\j=d-1) -> ¬(i=d-1/\j=0) ->
     extT d 0 t.1 i j=c.val:=fun i j h1 h2 hn1 hn2=>(hband.2 i j h1 h2 hn1 hn2).trans hc_val.symm
 have e_d31:d-3+1=d-2:=by omega
 have e_d32:d-3+2=d-1:=by omega
 have e_d21:d-2+1=d-1:=by omega
 have e_d22:d-2+2=d:=by omega
 rw [e_d31,e_d32] at hu1 hu3
 rw [e_d21,e_d22] at hu2 hu4
 rw [hb_at 0 (d-3) (by omega) (by omega) (by omega) (by omega),
     hb_at 0 (d-2) (by omega) (by omega) (by omega) (by omega),
     ← hx_val,
     tm0 t.1 (i:=0+1) (j:=d-1),
     hb_at (0+1) (d-2) (by omega) (by omega) (by omega) (by omega),
     hb_at (0+1) (d-3) (by omega) (by omega) (by omega) (by omega)] at hu1
 rw [hb_at 0 (d-2) (by omega) (by omega) (by omega) (by omega),
     ← hx_val,
     tm0 t.1 (i:=0) (j:=d),
     tm0 t.1 (i:=0+1) (j:=d),
     tm0 t.1 (i:=0+1) (j:=d-1),
     hb_at (0+1) (d-2) (by omega) (by omega) (by omega) (by omega)] at hu2
 rw [hb_at (d-3) 0 (by omega) (by omega) (by omega) (by omega),
     hb_at (d-3) (0+1) (by omega) (by omega) (by omega) (by omega),
     hb_at (d-2) (0+1) (by omega) (by omega) (by omega) (by omega),
     tm0 t.1 (i:=d-1) (j:=0+1),
     ← hy_val,
     hb_at (d-2) 0 (by omega) (by omega) (by omega) (by omega)] at hu3
 rw [hb_at (d-2) 0 (by omega) (by omega) (by omega) (by omega),
     hb_at (d-2) (0+1) (by omega) (by omega) (by omega) (by omega),
     tm0 t.1 (i:=d-1) (j:=0+1),
     tm0 t.1 (i:=d) (j:=0+1),
     tm0 t.1 (i:=d) (j:=0),
     ← hy_val] at hu4
 simp only [corner_ok,bne_iff_ne,ne_eq,Bool.and_eq_true,hc_ne,hx_ne,hy_ne,
   not_false_eq_true,hu1,hu2,hu3,hu4,and_self]
def glueT (d:ℕ) (c x y:Fin 4) (t':Tri (d-3)->Fin 4):Tri d->Fin 4:=fun z =>
 if hlt:z.1.1.val+z.1.2.val < d-3 then
   t' ⟨(⟨z.1.1.val,by omega⟩,⟨z.1.2.val,by omega⟩),hlt⟩
 else if z.1.1.val=0/\z.1.2.val=d-1 then x
 else if z.1.1.val=d-1/\z.1.2.val=0 then y
 else c
lemma extT_glue_in {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4)
   {i j:ℕ} (h1:i+j ≤ d-1) (hn1 : ¬(i=0/\j=d-1)) (hn2 : ¬(i=d-1/\j=0)) :
   extT d 0 (glueT d c x y t') i j=extT (d-3) c t' i j:=by
 by_cases hlt:i+j < d-3
 · rw [extT_in _ (by omega),extT_in _ hlt]
   simp [glueT,hlt]
 · rw [extT_in _ (by omega),extT_mid _ _ _ (by omega) (by omega)]
   simp [glueT,hlt,hn1,hn2]
lemma extT_glue_top {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4) :
   extT d 0 (glueT d c x y t') 0 (d-1)=x.val:=by
 rw [extT_in _ (by omega)]
 simp [glueT,show ¬(d-1 < d-3) by omega]
lemma extT_glue_left {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4) :
   extT d 0 (glueT d c x y t') (d-1) 0=y.val:=by
 rw [extT_in _ (by omega)]
 simp [glueT,show ¬(d-1 < d-3) by omega,show d-1 ≠ 0 by omega]
lemma extT_glue_band {d:ℕ} (_hd:4 ≤ d) (c x y:Fin 4) (t':Tri (d-3)->Fin 4)
   {i j:ℕ} (h0:d-3 ≤ i+j) (h1:i+j ≤ d-1)
   (hn1 : ¬(i=0/\j=d-1)) (hn2 : ¬(i=d-1/\j=0)) :
   extT d 0 (glueT d c x y t') i j=c.val:=by
 rw [extT_in _ (by omega)]
 simp [glueT,show ¬(i+j < d-3) by omega,hn1,hn2]
def topT (d:ℕ) (t:Tri d->Fin 4):Tri (d-3)->Fin 4:=fun z =>
 t ⟨(⟨z.1.1.val,by omega⟩,⟨z.1.2.val,by omega⟩),by dsimp;have:=z.2;omega⟩
lemma topT_isT {d:ℕ} (hd:4 ≤ d) (t:TSet d 0) :
   let c:=t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩
   IsT (d-3) c (topT d t.1):=by
 intro c i j hij
 have hband:=T_band_ge4 hd t
 have hc_val:c.val=extT d 0 t.1 1 (d-3):=(extT_in t.1 (by omega)).symm
 have hagree : ∀ i' j',i'+j' ≤ d-1 -> ¬(i'=0/\j'=d-1) -> ¬(i'=d-1/\j'=0) ->
     extT (d-3) c (topT d t.1) i' j'=extT d 0 t.1 i' j':=by
   intro i' j' hs hn1 hn2
   by_cases hlt:i'+j' < d-3
   · rw [extT_in (topT d t.1) hlt,extT_in t.1 (by omega)];rfl
   · rw [extT_mid _ _ _ (by omega) (by omega)]
     exact ((hband.2 i' j' (by omega) hs hn1 hn2).trans hc_val.symm).symm
 have hb23:=(t.2 i j (by omega)).1
 have hb32:=(t.2 i j (by omega)).2
 have hcyc23:cyc23 (extT (d-3) c (topT d t.1)) i j=cyc23 (extT d 0 t.1) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
     exact hagree _ _ (by omega) (by omega) (by omega)
 have hcyc32:cyc32 (extT (d-3) c (topT d t.1)) i j=cyc32 (extT d 0 t.1) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
     exact hagree _ _ (by omega) (by omega) (by omega)
 rw [hcyc23,hcyc32]
 exact ⟨hb23,hb32⟩
lemma glueT_isT {d:ℕ} (hd:4 ≤ d) (c x y:Fin 4) (hok:corner_ok c x y=true)
   (t':TSet (d-3) c):IsT d 0 (glueT d c x y t'.1):=by
 simp only [corner_ok,Bool.and_eq_true,bne_iff_ne,ne_eq] at hok
 rcases hok with ⟨⟨⟨⟨⟨⟨hc_ne,hx_ne⟩,hy_ne⟩,hux1⟩,hux2⟩,huy1⟩,huy2⟩
 let gb {a b:ℕ} (h1:d-3 ≤ a+b:=by omega) (h2:a+b ≤ d-1:=by omega) (h3 : ¬ (a=0/\b=d-1):=by omega) (h4 : ¬ (a=d-1/\b=0):=by omega):=extT_glue_band hd c x y t'.1 h1 h2 h3 h4
 intro i j hij
 by_cases hlt:i+j < d-3
 · have hb23:=(t'.2 i j hlt).1
   have hb32:=(t'.2 i j hlt).2
   have hcyc23:cyc23 (extT d 0 (glueT d c x y t'.1)) i j=cyc23 (extT (d-3) c t'.1) i j:=by
     ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
       exact extT_glue_in hd c x y t'.1 (by omega) (by omega) (by omega)
   have hcyc32:cyc32 (extT d 0 (glueT d c x y t'.1)) i j=cyc32 (extT (d-3) c t'.1) i j:=by
     ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
       exact extT_glue_in hd c x y t'.1 (by omega) (by omega) (by omega)
   rw [hcyc23,hcyc32];exact ⟨hb23,hb32⟩
 · have hge:d-3 ≤ i+j:=by omega
   by_cases hi0:i=0
   · subst hi0
     have hjc:j=d-3\/j=d-2\/j=d-1:=by omega
     rcases hjc with rfl|rfl|rfl
     · have e1:d-3+1=d-2:=by omega
       have e2:d-3+2=d-1:=by omega
       constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
       · rw [gb,
             gb,
             extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0+1) (j:=d-1),
             gb,
             gb]
         exact hux1
       · rw [gb,
             gb,
             gb,
             tm0 _ (i:=0+2) (j:=d-2),
             gb,
             gb]
         fin_cases c <;> simp_all [ups6,lt1]
     · have e1:d-2+1=d-1:=by omega
       have e2:d-2+2=d:=by omega
       constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
       · rw [gb,
             extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0) (j:=d),
             tm0 _ (i:=0+1) (j:=d),
             tm0 _ (i:=0+1) (j:=d-1),
             gb]
         exact hux2
       · rw [gb,
             extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0+1) (j:=d-1),
             tm0 _ (i:=0+2) (j:=d-1),
             tm0 _ (i:=0+2) (j:=d-2),
             gb]
         exact hux2
     · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
       · rw [extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0) (j:=d-1+1),
             tm0 _ (i:=0) (j:=d-1+2),
             tm0 _ (i:=0+1) (j:=d-1+2),
             tm0 _ (i:=0+1) (j:=d-1+1),
             tm0 _ (i:=0+1) (j:=d-1)]
         fin_cases x <;> simp_all [ups6,lt1]
       · rw [extT_glue_top hd c x y t'.1,
             tm0 _ (i:=0) (j:=d-1+1),
             tm0 _ (i:=0+1) (j:=d-1+1),
             tm0 _ (i:=0+2) (j:=d-1+1),
             tm0 _ (i:=0+2) (j:=d-1),
             tm0 _ (i:=0+1) (j:=d-1)]
         fin_cases x <;> simp_all [ups6,lt1]
   · by_cases hj0:j=0
     · subst hj0
       have hic:i=d-3\/i=d-2\/i=d-1:=by omega
       rcases hic with rfl|rfl|rfl
       · have e1:d-3+1=d-2:=by omega
         have e2:d-3+2=d-1:=by omega
         constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=d-2) (j:=0+2),
               gb,
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=d-1) (j:=0+1),
               extT_glue_left hd c x y t'.1,
               gb]
           exact huy1
       · have e1:d-2+1=d-1:=by omega
         have e2:d-2+2=d:=by omega
         constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32,e1,e2]
         · rw [gb,
               gb,
               tm0 _ (i:=d-2) (j:=0+2),
               tm0 _ (i:=d-1) (j:=0+2),
               tm0 _ (i:=d-1) (j:=0+1),
               extT_glue_left hd c x y t'.1]
           exact huy2
         · rw [gb,
               gb,
               tm0 _ (i:=d-1) (j:=0+1),
               tm0 _ (i:=d) (j:=0+1),
               tm0 _ (i:=d) (j:=0),
               extT_glue_left hd c x y t'.1]
           exact huy2
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [extT_glue_left hd c x y t'.1,
               tm0 _ (i:=d-1) (j:=0+1),
               tm0 _ (i:=d-1) (j:=0+2),
               tm0 _ (i:=d-1+1) (j:=0+2),
               tm0 _ (i:=d-1+1) (j:=0+1),
               tm0 _ (i:=d-1+1) (j:=0)]
           fin_cases y <;> simp_all [ups6,lt1]
         · rw [extT_glue_left hd c x y t'.1,
               tm0 _ (i:=d-1) (j:=0+1),
               tm0 _ (i:=d-1+1) (j:=0+1),
               tm0 _ (i:=d-1+2) (j:=0+1),
               tm0 _ (i:=d-1+2) (j:=0),
               tm0 _ (i:=d-1+1) (j:=0)]
           fin_cases y <;> simp_all [ups6,lt1]
     · have hs:i+j=d-3\/i+j=d-2\/i+j=d-1:=by omega
       rcases hs with hs|hs|hs
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=i+1) (j:=j+2),
               gb,
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               gb,
               gb,
               tm0 _ (i:=i+2) (j:=j+1),
               gb,
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [gb,
               gb,
               tm0 _ (i:=i) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+1),
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               gb,
               tm0 _ (i:=i+1) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j),
               gb]
           fin_cases c <;> simp_all [ups6,lt1]
       · constructor <;> rw [ups_eq_one_iff_ups6] <;> simp only [cyc23,cyc32]
         · rw [gb,
               tm0 _ (i:=i) (j:=j+1),
               tm0 _ (i:=i) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+2),
               tm0 _ (i:=i+1) (j:=j+1),
               tm0 _ (i:=i+1) (j:=j)]
           fin_cases c <;> simp_all [ups6,lt1]
         · rw [gb,
               tm0 _ (i:=i) (j:=j+1),
               tm0 _ (i:=i+1) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j+1),
               tm0 _ (i:=i+2) (j:=j),
               tm0 _ (i:=i+1) (j:=j)]
           fin_cases c <;> simp_all [ups6,lt1]
lemma TSet_heq {d:ℕ} {b1 b2:Fin 4} (hb:b1=b2) (t1:TSet d b1) (t2:TSet d b2)
   (hf:t1.1=t2.1):HEq t1 t2:=by
 subst hb
 exact heq_of_eq (Subtype.ext hf)
lemma TSet_equiv_sigma (d:ℕ) (hd:4 ≤ d) :
   Nonempty (TSet d 0 ≃ Σ p : { p:Fin 4 × Fin 4 × Fin 4 // corner_ok p.1 p.2.1 p.2.2=true },
     TSet (d-3) p.1.1):=by
 refine ⟨{
   toFun:=fun t =>
     let c:=t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩
     let x:=t.1 ⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩
     let y:=t.1 ⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩
     ⟨⟨(c,x,y),corner_ok_of_T hd t⟩,⟨topT d t.1,topT_isT hd t⟩⟩,
   invFun:=fun s =>
     ⟨glueT d s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.2.1,
      glueT_isT hd s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2⟩,
   left_inv:=fun t=>by
     ext z
     have hband:=T_band_ge4 hd t
     have hc_val:(t.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩).val=extT d 0 t.1 1 (d-3) :=
       (extT_in t.1 (by omega)).symm
     dsimp only [glueT]
     split_ifs with hlt h0 h1
     · rfl
     · rcases h0 with ⟨h0a,h0b⟩
       have hz:z=⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩ :=
         Subtype.ext (Prod.ext (Fin.ext h0a) (Fin.ext h0b))
       rw [hz]
     · rcases h1 with ⟨h1a,h1b⟩
       have hz:z=⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩ :=
         Subtype.ext (Prod.ext (Fin.ext h1a) (Fin.ext h1b))
       rw [hz]
     · rw [← extT_in (b:=0) t.1 z.2,hc_val]
       exact (hband.2 z.1.1.val z.1.2.val (by omega) (by omega)
         (fun ⟨ha,hb⟩=>h0 ⟨ha,hb⟩) (fun ⟨ha,hb⟩=>h1 ⟨ha,hb⟩)).symm,
   right_inv:=fun s=>by
     rcases s with ⟨⟨⟨c,x,y⟩,hok⟩,t'⟩
     have hc_eq:glueT d c x y t'.1 ⟨(⟨1,by omega⟩,⟨d-3,by omega⟩),by dsimp;omega⟩=c:=by
       dsimp only [glueT]
       rw [dif_neg (by omega),if_neg (by intro h;cases h;omega),
           if_neg (by intro h;cases h;omega)]
     have hx_eq:glueT d c x y t'.1 ⟨(⟨0,by omega⟩,⟨d-1,by omega⟩),by dsimp;omega⟩=x:=by
       dsimp only [glueT]
       rw [dif_neg (by omega),if_pos (by exact ⟨rfl,rfl⟩)]
     have hy_eq:glueT d c x y t'.1 ⟨(⟨d-1,by omega⟩,⟨0,by omega⟩),by dsimp;omega⟩=y:=by
       dsimp only [glueT]
       rw [dif_neg (by omega),if_neg (by intro h;cases h;omega),
           if_pos (by exact ⟨rfl,rfl⟩)]
     have ht_eq:topT d (glueT d c x y t'.1)=t'.1:=by
       ext z
       dsimp only [topT,glueT]
       rw [dif_pos z.2]
     exact Sigma.ext (Subtype.ext (Prod.ext hc_eq (Prod.ext hx_eq hy_eq)))
       (TSet_heq hc_eq _ _ ht_eq) }⟩
theorem TSet_card (d:ℕ) (b:Fin 4):Fintype.card (TSet d b)=w d:=by
 rw [TSet_card_eq_zero]
 induction d using Nat.strong_induction_on with
 | h d ih =>
   match d with
   | 0=>exact TSet_card_0
   | 1=>exact TSet_card_1
   | 2=>exact TSet_card_2
   | 3=>exact TSet_card_3
   | k+4 =>
     rcases TSet_equiv_sigma (k+4) (by omega) with ⟨e⟩
     rw [Fintype.card_congr e,Fintype.card_sigma]
     have hsub : ∀ p : { p:Fin 4 × Fin 4 × Fin 4 // corner_ok p.1 p.2.1 p.2.2=true },
         Fintype.card (TSet ((k+4)-3) p.1.1)=w (k+1):=by
       intro p
       have heq:(k+4)-3=k+1:=rfl
       rw [heq,TSet_card_eq_zero]
       exact ih (k+1) (by omega)
     simp only [hsub,Finset.sum_const,Finset.card_univ,corner_ok_card,smul_eq_mul]
     rfl
lemma sub_val_eq (a b:Fin 4):(a.val+(4-b.val)) % 4=(a-b).val:=by
 fin_cases a <;> fin_cases b <;> rfl
lemma sub_val_mod_eq (a b:Fin 4):(a.val+(4-b.val) % 4) % 4=(a-b).val:=by
 fin_cases a <;> fin_cases b <;> rfl
lemma neg_val_eq (a:Fin 4):(-a).val=(4-a.val) % 4:=by
 fin_cases a <;> rfl
lemma neg_sub_eq (a b:Fin 4) :
   (⟨3-b.val,by omega⟩:Fin 4)-⟨3-a.val,by omega⟩=a-b:=by
 fin_cases a <;> fin_cases b <;> rfl
lemma ups_unshiftK (b a0 a1 a2 a3 a4 a5:Fin 4)
   (h:ups6 (a0-b).val (a1-b).val (a2-b).val (a3-b).val (a4-b).val (a5-b).val=true) :
   ups6 a0.val a1.val a2.val a3.val a4.val a5.val=true:=by
 let f:ℕ->ℕ:=fun k=>[(a0-b).val,(a1-b).val,(a2-b).val,
                             (a3-b).val,(a4-b).val,(a5-b).val].getD k 0
 let g:ℕ->ℕ:=fun k=>[a0.val,a1.val,a2.val,a3.val,a4.val,a5.val].getD k 0
 have hc : ∀ k < 6,f k < 4:=by
   intro k hk
   rcases k with _|_|_|_|_|_|k <;> simp [f]
 have hs:=ups_shiftK_fn b.val f hc
 have e0:((a0-b).val+b.val) % 4=a0.val:=by fin_cases a0 <;> fin_cases b <;> rfl
 have e1:((a1-b).val+b.val) % 4=a1.val:=by fin_cases a1 <;> fin_cases b <;> rfl
 have e2:((a2-b).val+b.val) % 4=a2.val:=by fin_cases a2 <;> fin_cases b <;> rfl
 have e3:((a3-b).val+b.val) % 4=a3.val:=by fin_cases a3 <;> fin_cases b <;> rfl
 have e4:((a4-b).val+b.val) % 4=a4.val:=by fin_cases a4 <;> fin_cases b <;> rfl
 have e5:((a5-b).val+b.val) % 4=a5.val:=by fin_cases a5 <;> fin_cases b <;> rfl
 have hf1:ups f=1:=(ups_eq_one_iff_ups6 f).2 (by simpa [f] using h)
 rw [hf1] at hs
 have hgu:ups g=ups (fun k=>(f k+b.val) % 4):=by
   rw [ups_eq,ups_eq]
   simp only [f,g,List.getD_cons_zero,List.getD_cons_succ,e0,e1,e2,e3,e4,e5]
 have hg1:ups g=1:=by rw [hgu,← hs]
 have hg6:=(ups_eq_one_iff_ups6 g).1 hg1
 simpa [g] using hg6
def Brow0_kernel:Bool :=
 all3ne 0 fun b2 =>
 all3ne b2 fun b3 =>
 let p1_1:=0
 let p1_2:=0
 let p1_3:=0
 let p2_1:=0
 let p2_2:=0
 let p2_3:=b2
 let p2_4:=b2
 let p3_1:=0
 let p3_2:=b2
 let p3_3:=b2
 let p3_4:=b2
 let p3_5:=b3
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p3_0 =>
 all4 fun p2_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0) then true else
 all4 fun p2_5 =>
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3) then true else
 all4 fun p1_0 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p1_5 =>
 if !(ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4) then true else
 all4 fun p0_2 =>
 all4 fun p0_3 =>
 if !(ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_1 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else
 all4 fun p0_0 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_5 =>
 if !(ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4) then true else (p0_2 == 0) && (p0_3 == 0)
lemma Brow0_kernel_true:Brow0_kernel=true:=by decide
lemma Brow0_rect {b2 b3:ℕ} (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ 0) (hb3_lt:b3 < 4) (hb3_ne:b3 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (hfix_1_1:g 1 1=0)
   (hfix_1_2:g 1 2=0)
   (hfix_1_3:g 1 3=0)
   (hfix_2_1:g 2 1=0)
   (hfix_2_2:g 2 2=0)
   (hfix_2_3:g 2 3=b2)
   (hfix_2_4:g 2 4=b2)
   (hfix_3_1:g 3 1=0)
   (hfix_3_2:g 3 2=b2)
   (hfix_3_3:g 3 3=b2)
   (hfix_3_4:g 3 4=b2)
   (hfix_3_5:g 3 5=b3) :
   g 0 2=0/\g 0 3=0:=by
 have h:=Brow0_kernel_true
 unfold Brow0_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb2_lt hb2_ne
 have h:=all3ne_elim h hb3_lt hb3_ne
 have hi_0:ups6 0 0 0 b2 0 0=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hi_1:ups6 0 0 b2 b2 b2 0=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hi_2:ups6 0 b2 b2 b2 b2 b2=true:=by
   have ht:=u2 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,Bool.and_self])
 have h:=a4 h hb 3 0
 have h:=a4 h hb 2 0
 have hs_1_0:ups6 (g 2 0) 0 0 b2 0 (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_1_0])
 have h:=a4 h hb 2 5
 have hs_2_0:ups6 b2 b2 (g 2 5) b3 b2 b2=true:=by
   have ht:=u2 hg (2) (3)
   rw [hfix_2_3,hfix_2_4,hfix_3_5,hfix_3_4,hfix_3_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0])
 have h:=a4 h hb 1 0
 have hs_3_0:ups6 (g 1 0) 0 0 0 0 (g 2 0)=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hs_3_1:ups6 (g 1 0) 0 0 0 (g 3 0) (g 2 0)=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_1,hfix_2_1,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 1 4
 have hs_4_0:ups6 0 0 (g 1 4) b2 b2 0=true:=by
   have ht:=u2 hg (1) (2)
   rw [hfix_1_2,hfix_1_3,hfix_2_4,hfix_2_3,hfix_2_2] at ht
   exact ht
 have hs_4_1:ups6 0 (g 1 4) b2 b2 b2 b2=true:=by
   have ht:=u3 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_2_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 1 5
 have hs_5_0:ups6 0 (g 1 4) (g 1 5) (g 2 5) b2 b2=true:=by
   have ht:=u2 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_2_3] at ht
   exact ht
 have hs_5_1:ups6 (g 1 4) (g 1 5) (g 2 5) b3 b2 b2=true:=by
   have ht:=u3 hg (1) (4)
   rw [hfix_3_5,hfix_3_4,hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 0 2
 have h:=a4 h hb 0 3
 have hs_7_0:ups6 (g 0 2) (g 0 3) 0 b2 0 0=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 0 1
 have hs_8_0:ups6 (g 0 1) (g 0 2) (g 0 3) 0 0 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_1_3,hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_8_1:ups6 (g 0 1) (g 0 2) 0 0 0 0=true:=by
   have ht:=u3 hg (0) (1)
   rw [hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have hs_9_0:ups6 (g 0 2) (g 0 3) (g 0 4) (g 1 4) 0 0=true:=by
   have ht:=u2 hg (0) (2)
   rw [hfix_1_3,hfix_1_2] at ht
   exact ht
 have hs_9_1:ups6 (g 0 3) (g 0 4) (g 1 4) b2 b2 0=true:=by
   have ht:=u3 hg (0) (3)
   rw [hfix_2_4,hfix_2_3,hfix_1_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,Bool.and_self])
 have h:=a4 h hb 0 0
 have hs_10_0:ups6 (g 0 0) (g 0 1) (g 0 2) 0 0 (g 1 0)=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_10_1:ups6 (g 0 0) (g 0 1) 0 0 (g 2 0) (g 1 0)=true:=by
   have ht:=u3 hg (0) (0)
   rw [hfix_1_1,hfix_2_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_10_0,hs_10_1,Bool.and_self])
 have h:=a4 h hb 0 5
 have hs_11_0:ups6 (g 0 3) (g 0 4) (g 0 5) (g 1 5) (g 1 4) 0=true:=by
   have ht:=u2 hg (0) (3)
   rw [hfix_1_3] at ht
   exact ht
 have hs_11_1:ups6 (g 0 4) (g 0 5) (g 1 5) (g 2 5) b2 (g 1 4)=true:=by
   have ht:=u3 hg (0) (4)
   rw [hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_11_0,hs_11_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact h
lemma Brow0_rect_shift (b1 b2 b3:Fin 4) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (h31:g 3 1=b1.val) (h32:g 3 2=b2.val) (h33:g 3 3=b2.val)
   (h34:g 3 4=b2.val) (h35:g 3 5=b3.val)
   (h21:g 2 1=b1.val) (h22:g 2 2=b1.val) (h23_c:g 2 3=b2.val) (h24:g 2 4=b2.val)
   (h11:g 1 1=b1.val) (h12_c:g 1 2=b1.val) (h13:g 1 3=b1.val) :
   g 0 2=b1.val/\g 0 3=b1.val:=by
 have hb2_ne:(b2-b1).val ≠ 0:=fun h=>h12 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb3_ne:(b3-b1).val ≠ (b2-b1).val:=fun h=>h23 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Brow0_rect (b2:=(b2-b1).val) (b3:=(b3-b1).val)
   (b2-b1).isLt hb2_ne (b3-b1).isLt hb3_ne
   (g:=shiftK_fn (4-b1.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b1.val) hb hg)
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h12_c])
   (by simp [shiftK_fn,h13])
   (by simp [shiftK_fn,h21])
   (by simp [shiftK_fn,h22])
   (by simp [shiftK_fn,h23_c,sub_val_eq])
   (by simp [shiftK_fn,h24,sub_val_eq])
   (by simp [shiftK_fn,h31])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h33,sub_val_eq])
   (by simp [shiftK_fn,h34,sub_val_eq])
   (by simp [shiftK_fn,h35,sub_val_eq])
 have hg02:g 0 2 < 4:=hb 0 (by omega) 2 (by omega)
 have hg03:g 0 3 < 4:=hb 0 (by omega) 3 (by omega)
 have hb1:b1.val < 4:=b1.isLt
 simp only [shiftK_fn] at hres
 exact ⟨by omega,by omega⟩
def Arow0_kernel:Bool :=
 all3ne 0 fun b1 =>
 all3ne b1 fun b2 =>
 let p1_1:=0
 let p1_2:=0
 let p1_3:=b1
 let p2_1:=0
 let p2_2:=b1
 let p2_3:=b1
 let p2_4:=b1
 let p3_1:=b1
 let p3_2:=b1
 let p3_3:=b1
 let p3_4:=b2
 let p3_5:=b2
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p3_0 =>
 all4 fun p2_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0) then true else
 all4 fun p2_5 =>
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3) then true else
 all4 fun p1_0 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p1_5 =>
 if !(ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4) then true else
 all4 fun p0_1 =>
 all4 fun p0_2 =>
 if !(ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else
 all4 fun p0_0 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0) then true else
 all4 fun p0_5 =>
 if !(ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4) then true else (p0_1 == 0) && (p0_2 == 0) && (p1_4 == b1)
lemma Arow0_kernel_true:Arow0_kernel=true:=by decide
lemma Arow0_rect {b1 b2:ℕ} (hb1_lt:b1 < 4) (hb1_ne:b1 ≠ 0) (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ b1)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (hfix_1_1:g 1 1=0)
   (hfix_1_2:g 1 2=0)
   (hfix_1_3:g 1 3=b1)
   (hfix_2_1:g 2 1=0)
   (hfix_2_2:g 2 2=b1)
   (hfix_2_3:g 2 3=b1)
   (hfix_2_4:g 2 4=b1)
   (hfix_3_1:g 3 1=b1)
   (hfix_3_2:g 3 2=b1)
   (hfix_3_3:g 3 3=b1)
   (hfix_3_4:g 3 4=b2)
   (hfix_3_5:g 3 5=b2) :
   g 0 1=0/\g 0 2=0/\g 1 4=b1:=by
 have h:=Arow0_kernel_true
 unfold Arow0_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb1_lt hb1_ne
 have h:=all3ne_elim h hb2_lt hb2_ne
 have hi_0:ups6 0 0 b1 b1 b1 0=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hi_1:ups6 0 b1 b1 b1 b1 b1=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hi_2:ups6 b1 b1 b1 b2 b1 b1=true:=by
   have ht:=u2 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,Bool.and_self])
 have h:=a4 h hb 3 0
 have h:=a4 h hb 2 0
 have hs_1_0:ups6 (g 2 0) 0 b1 b1 b1 (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_1_0])
 have h:=a4 h hb 2 5
 have hs_2_0:ups6 b1 b1 (g 2 5) b2 b2 b1=true:=by
   have ht:=u2 hg (2) (3)
   rw [hfix_2_3,hfix_2_4,hfix_3_5,hfix_3_4,hfix_3_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0])
 have h:=a4 h hb 1 0
 have hs_3_0:ups6 (g 1 0) 0 0 b1 0 (g 2 0)=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hs_3_1:ups6 (g 1 0) 0 0 b1 (g 3 0) (g 2 0)=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_1,hfix_2_1,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 1 4
 have hs_4_0:ups6 0 b1 (g 1 4) b1 b1 b1=true:=by
   have ht:=u2 hg (1) (2)
   rw [hfix_1_2,hfix_1_3,hfix_2_4,hfix_2_3,hfix_2_2] at ht
   exact ht
 have hs_4_1:ups6 b1 (g 1 4) b1 b2 b1 b1=true:=by
   have ht:=u3 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_3_4,hfix_3_3,hfix_2_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 1 5
 have hs_5_0:ups6 b1 (g 1 4) (g 1 5) (g 2 5) b1 b1=true:=by
   have ht:=u2 hg (1) (3)
   rw [hfix_1_3,hfix_2_4,hfix_2_3] at ht
   exact ht
 have hs_5_1:ups6 (g 1 4) (g 1 5) (g 2 5) b2 b2 b1=true:=by
   have ht:=u3 hg (1) (4)
   rw [hfix_3_5,hfix_3_4,hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 0 1
 have h:=a4 h hb 0 2
 have hs_7_0:ups6 (g 0 1) (g 0 2) 0 b1 0 0=true:=by
   have ht:=u3 hg (0) (1)
   rw [hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 0 3
 have hs_8_0:ups6 (g 0 1) (g 0 2) (g 0 3) b1 0 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_1_3,hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_8_1:ups6 (g 0 2) (g 0 3) b1 b1 b1 0=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have hs_9_0:ups6 (g 0 2) (g 0 3) (g 0 4) (g 1 4) b1 0=true:=by
   have ht:=u2 hg (0) (2)
   rw [hfix_1_3,hfix_1_2] at ht
   exact ht
 have hs_9_1:ups6 (g 0 3) (g 0 4) (g 1 4) b1 b1 b1=true:=by
   have ht:=u3 hg (0) (3)
   rw [hfix_2_4,hfix_2_3,hfix_1_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,Bool.and_self])
 have h:=a4 h hb 0 0
 have hs_10_0:ups6 (g 0 0) (g 0 1) (g 0 2) 0 0 (g 1 0)=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_10_1:ups6 (g 0 0) (g 0 1) 0 0 (g 2 0) (g 1 0)=true:=by
   have ht:=u3 hg (0) (0)
   rw [hfix_1_1,hfix_2_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_10_0,hs_10_1,Bool.and_self])
 have h:=a4 h hb 0 5
 have hs_11_0:ups6 (g 0 3) (g 0 4) (g 0 5) (g 1 5) (g 1 4) b1=true:=by
   have ht:=u2 hg (0) (3)
   rw [hfix_1_3] at ht
   exact ht
 have hs_11_1:ups6 (g 0 4) (g 0 5) (g 1 5) (g 2 5) b1 (g 1 4)=true:=by
   have ht:=u3 hg (0) (4)
   rw [hfix_2_4] at ht
   exact ht
 have h:=s1 h (by simp only [hs_11_0,hs_11_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact ⟨h.1.1,h.1.2,h.2⟩
lemma Arow0_rect_shift (b0 b1 b2:Fin 4) (h01:b0 ≠ b1) (h12:b1 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 4,∀ j < 6,g i j < 4) (hg:GoodRect 4 6 g)
   (h31:g 3 1=b1.val) (h32:g 3 2=b1.val) (h33:g 3 3=b1.val)
   (h34:g 3 4=b2.val) (h35:g 3 5=b2.val)
   (h21:g 2 1=b0.val) (h22:g 2 2=b1.val) (h23_c:g 2 3=b1.val) (h24:g 2 4=b1.val)
   (h11:g 1 1=b0.val) (h12_c:g 1 2=b0.val) (h13:g 1 3=b1.val) :
   g 0 1=b0.val/\g 0 2=b0.val/\g 1 4=b1.val:=by
 have hb1_ne:(b1-b0).val ≠ 0:=fun h=>h01 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb2_ne:(b2-b0).val ≠ (b1-b0).val:=fun h=>h12 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Arow0_rect (b1:=(b1-b0).val) (b2:=(b2-b0).val)
   (b1-b0).isLt hb1_ne (b2-b0).isLt hb2_ne
   (g:=shiftK_fn (4-b0.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b0.val) hb hg)
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h12_c])
   (by simp [shiftK_fn,h13,sub_val_eq])
   (by simp [shiftK_fn,h21])
   (by simp [shiftK_fn,h22,sub_val_eq])
   (by simp [shiftK_fn,h23_c,sub_val_eq])
   (by simp [shiftK_fn,h24,sub_val_eq])
   (by simp [shiftK_fn,h31,sub_val_eq])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h33,sub_val_eq])
   (by simp [shiftK_fn,h34,sub_val_eq])
   (by simp [shiftK_fn,h35,sub_val_eq])
 have hg01:g 0 1 < 4:=hb 0 (by omega) 1 (by omega)
 have hg02:g 0 2 < 4:=hb 0 (by omega) 2 (by omega)
 have hg14:g 1 4 < 4:=hb 1 (by omega) 4 (by omega)
 have hb0:b0.val < 4:=b0.isLt
 have hb1:b1.val < 4:=b1.isLt
 simp only [shiftK_fn] at hres
 refine ⟨by omega,by omega,?_⟩
 rcases hres with ⟨_,_,h14⟩
 have h14':(g 1 4+(4-b0.val)) % 4=(b1.val+(4-b0.val)) % 4:=by
   rw [h14,sub_val_eq]
 omega
def Acol64_kernel:Bool :=
 all3ne 0 fun b2 =>
 all3ne b2 fun b3 =>
 let p0_0:=0
 let p0_1:=0
 let p1_0:=0
 let p1_1:=0
 let p2_0:=0
 let p2_1:=b2
 let p2_2:=b2
 let p3_0:=b2
 let p3_1:=b2
 let p3_2:=b2
 let p4_0:=b2
 let p4_1:=b2
 let p4_2:=b3
 let p5_0:=b2
 let p5_1:=b3
 let p5_2:=b3
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p4_0 p4_1 p4_2 p5_2 p5_1 p5_0 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0 && ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1 && ups6 p3_0 p3_1 p4_1 p5_1 p5_0 p4_0 && ups6 p3_1 p3_2 p4_2 p5_2 p5_1 p4_1) then true else
 all4 fun p5_3 =>
 all4 fun p4_3 =>
 if !(ups6 p4_1 p4_2 p4_3 p5_3 p5_2 p5_1) then true else
 all4 fun p3_3 =>
 if !(ups6 p3_1 p3_2 p3_3 p4_3 p4_2 p4_1 && ups6 p3_2 p3_3 p4_3 p5_3 p5_2 p4_2) then true else
 all4 fun p2_3 =>
 if !(ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then true else
 all4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then true else
 all4 fun p1_3 =>
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else (p4_3 == b3) && (p5_3 == b3)
lemma Acol64_kernel_true:Acol64_kernel=true:=by decide
lemma Acol64_rect {b2 b3:ℕ} (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ 0) (hb3_lt:b3 < 4) (hb3_ne:b3 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 4,g i j < 4) (hg:GoodRect 6 4 g)
   (hfix_0_0:g 0 0=0)
   (hfix_0_1:g 0 1=0)
   (hfix_1_0:g 1 0=0)
   (hfix_1_1:g 1 1=0)
   (hfix_2_0:g 2 0=0)
   (hfix_2_1:g 2 1=b2)
   (hfix_2_2:g 2 2=b2)
   (hfix_3_0:g 3 0=b2)
   (hfix_3_1:g 3 1=b2)
   (hfix_3_2:g 3 2=b2)
   (hfix_4_0:g 4 0=b2)
   (hfix_4_1:g 4 1=b2)
   (hfix_4_2:g 4 2=b3)
   (hfix_5_0:g 5 0=b2)
   (hfix_5_1:g 5 1=b3)
   (hfix_5_2:g 5 2=b3) :
   g 4 3=b3/\g 5 3=b3:=by
 have h:=Acol64_kernel_true
 unfold Acol64_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb2_lt hb2_ne
 have h:=all3ne_elim h hb3_lt hb3_ne
 have hi_0:ups6 0 b2 b2 b2 b2 b2=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_3_0] at ht
   exact ht
 have hi_1:ups6 b2 b2 b2 b3 b2 b2=true:=by
   have ht:=u2 hg (3) (0)
   rw [hfix_3_0,hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1,hfix_4_0] at ht
   exact ht
 have hi_2:ups6 b2 b2 b3 b3 b3 b2=true:=by
   have ht:=u2 hg (4) (0)
   rw [hfix_4_0,hfix_4_1,hfix_4_2,hfix_5_2,hfix_5_1,hfix_5_0] at ht
   exact ht
 have hi_3:ups6 0 0 0 b2 0 0=true:=by
   have ht:=u3 hg (0) (0)
   rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_2_1,hfix_2_0,hfix_1_0] at ht
   exact ht
 have hi_4:ups6 0 0 b2 b2 b2 0=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_3_0,hfix_2_0] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,hi_3,hi_4,Bool.and_self])
 have h:=a4 h hb 5 3
 have h:=a4 h hb 4 3
 have hs_1_0:ups6 b2 b3 (g 4 3) (g 5 3) b3 b3=true:=by
   have ht:=u2 hg (4) (1)
   rw [hfix_4_1,hfix_4_2,hfix_5_2,hfix_5_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_1_0])
 have h:=a4 h hb 3 3
 have hs_2_0:ups6 b2 b2 (g 3 3) (g 4 3) b3 b2=true:=by
   have ht:=u2 hg (3) (1)
   rw [hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1] at ht
   exact ht
 have hs_2_1:ups6 b2 (g 3 3) (g 4 3) (g 5 3) b3 b3=true:=by
   have ht:=u3 hg (3) (2)
   rw [hfix_3_2,hfix_5_2,hfix_4_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0,hs_2_1,Bool.and_self])
 have h:=a4 h hb 2 3
 have hs_3_0:ups6 b2 b2 (g 2 3) (g 3 3) b2 b2=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hs_3_1:ups6 b2 (g 2 3) (g 3 3) (g 4 3) b3 b2=true:=by
   have ht:=u3 hg (2) (2)
   rw [hfix_2_2,hfix_4_2,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 1 2
 have hs_4_0:ups6 0 0 (g 1 2) b2 b2 0=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_2_2,hfix_2_1,hfix_2_0] at ht
   exact ht
 have hs_4_1:ups6 0 (g 1 2) b2 b2 b2 b2=true:=by
   have ht:=u3 hg (1) (1)
   rw [hfix_1_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 1 3
 have hs_5_0:ups6 0 (g 1 2) (g 1 3) (g 2 3) b2 b2=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hs_5_1:ups6 (g 1 2) (g 1 3) (g 2 3) (g 3 3) b2 b2=true:=by
   have ht:=u3 hg (1) (2)
   rw [hfix_3_2,hfix_2_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 0 2
 have hs_6_0:ups6 0 0 (g 0 2) (g 1 2) 0 0=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_1_0] at ht
   exact ht
 have hs_6_1:ups6 0 (g 0 2) (g 1 2) b2 b2 0=true:=by
   have ht:=u3 hg (0) (1)
   rw [hfix_0_1,hfix_2_2,hfix_2_1,hfix_1_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_6_0,hs_6_1,Bool.and_self])
 have h:=a4 h hb 0 3
 have hs_7_0:ups6 0 (g 0 2) (g 0 3) (g 1 3) (g 1 2) 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_0_1,hfix_1_1] at ht
   exact ht
 have hs_7_1:ups6 (g 0 2) (g 0 3) (g 1 3) (g 2 3) b2 (g 1 2)=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_2_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0,hs_7_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact h
lemma Acol64_rect_shift (b1 b2 b3:Fin 4) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 6,∀ j < 4,g i j < 4) (hg:GoodRect 6 4 g)
   (h00:g 0 0=b1.val) (h01:g 0 1=b1.val)
   (h10:g 1 0=b1.val) (h11:g 1 1=b1.val)
   (h20:g 2 0=b1.val) (h21:g 2 1=b2.val) (h22:g 2 2=b2.val)
   (h30:g 3 0=b2.val) (h31:g 3 1=b2.val) (h32:g 3 2=b2.val)
   (h40:g 4 0=b2.val) (h41:g 4 1=b2.val) (h42:g 4 2=b3.val)
   (h50:g 5 0=b2.val) (h51:g 5 1=b3.val) (h52:g 5 2=b3.val) :
   g 4 3=b3.val/\g 5 3=b3.val:=by
 have hb2_ne:(b2-b1).val ≠ 0:=fun h=>h12 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb3_ne:(b3-b1).val ≠ (b2-b1).val:=fun h=>h23 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Acol64_rect (b2:=(b2-b1).val) (b3:=(b3-b1).val)
   (b2-b1).isLt hb2_ne (b3-b1).isLt hb3_ne
   (g:=shiftK_fn (4-b1.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b1.val) hb hg)
   (by simp [shiftK_fn,h00])
   (by simp [shiftK_fn,h01])
   (by simp [shiftK_fn,h10])
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h20])
   (by simp [shiftK_fn,h21,sub_val_eq])
   (by simp [shiftK_fn,h22,sub_val_eq])
   (by simp [shiftK_fn,h30,sub_val_eq])
   (by simp [shiftK_fn,h31,sub_val_eq])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h40,sub_val_eq])
   (by simp [shiftK_fn,h41,sub_val_eq])
   (by simp [shiftK_fn,h42,sub_val_eq])
   (by simp [shiftK_fn,h50,sub_val_eq])
   (by simp [shiftK_fn,h51,sub_val_eq])
   (by simp [shiftK_fn,h52,sub_val_eq])
 have hg43:g 4 3 < 4:=hb 4 (by omega) 3 (by omega)
 have hg53:g 5 3 < 4:=hb 5 (by omega) 3 (by omega)
 have hb1:b1.val < 4:=b1.isLt
 have hb3:b3.val < 4:=b3.isLt
 simp only [shiftK_fn] at hres
 have e43:(g 4 3+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.1,sub_val_eq]
 have e53:(g 5 3+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.2,sub_val_eq]
 exact ⟨by omega,by omega⟩
def Am755_kernel:Bool :=
 all3ne 0 fun b2 =>
 all3ne b2 fun b3 =>
 let p0_0:=0
 let p0_1:=0
 let p0_2:=0
 let p1_0:=0
 let p1_1:=0
 let p1_2:=b2
 let p1_3:=b2
 let p2_0:=0
 let p2_1:=b2
 let p2_2:=b2
 let p2_3:=b2
 let p3_1:=b2
 let p3_2:=b2
 let p3_3:=b3
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p0_0 p0_1 p1_1 p2_1 p2_0 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then true else
 all4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then true else
 all4 fun p0_4 =>
 all4 fun p1_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2) then true else
 all4 fun p2_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then true else
 all4 fun p3_0 =>
 if !(ups6 p2_0 p2_1 p2_2 p3_2 p3_1 p3_0 && ups6 p1_0 p1_1 p2_1 p3_1 p3_0 p2_0) then true else
 all4 fun p3_4 =>
 if !(ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then true else
 all4 fun p4_0 =>
 all4 fun p4_1 =>
 if !(ups6 p2_0 p2_1 p3_1 p4_1 p4_0 p3_0) then true else
 all4 fun p4_2 =>
 if !(ups6 p3_0 p3_1 p3_2 p4_2 p4_1 p4_0 && ups6 p2_1 p2_2 p3_2 p4_2 p4_1 p3_1) then true else
 all4 fun p4_3 =>
 if !(ups6 p3_1 p3_2 p3_3 p4_3 p4_2 p4_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then true else
 all4 fun p4_4 =>
 if !(ups6 p3_2 p3_3 p3_4 p4_4 p4_3 p4_2 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3) then true else (p3_4 == b3) && (p4_3 == b3) && (p4_4 == b3)
lemma Am755_kernel_true:Am755_kernel=true:=by decide
lemma Am755_rect {b2 b3:ℕ} (hb2_lt:b2 < 4) (hb2_ne:b2 ≠ 0) (hb3_lt:b3 < 4) (hb3_ne:b3 ≠ b2)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 5,g i j < 4) (hg:GoodRect 5 5 g)
   (hfix_0_0:g 0 0=0)
   (hfix_0_1:g 0 1=0)
   (hfix_0_2:g 0 2=0)
   (hfix_1_0:g 1 0=0)
   (hfix_1_1:g 1 1=0)
   (hfix_1_2:g 1 2=b2)
   (hfix_1_3:g 1 3=b2)
   (hfix_2_0:g 2 0=0)
   (hfix_2_1:g 2 1=b2)
   (hfix_2_2:g 2 2=b2)
   (hfix_2_3:g 2 3=b2)
   (hfix_3_1:g 3 1=b2)
   (hfix_3_2:g 3 2=b2)
   (hfix_3_3:g 3 3=b3) :
   g 3 4=b3/\g 4 3=b3/\g 4 4=b3:=by
 have h:=Am755_kernel_true
 unfold Am755_kernel at h
 dsimp only at h
 have h:=all3ne_elim h hb2_lt hb2_ne
 have h:=all3ne_elim h hb3_lt hb3_ne
 have hi_0:ups6 0 0 0 b2 0 0=true:=by
   have ht:=u2 hg (0) (0)
   rw [hfix_0_0,hfix_0_1,hfix_0_2,hfix_1_2,hfix_1_1,hfix_1_0] at ht
   exact ht
 have hi_1:ups6 0 0 b2 b2 b2 0=true:=by
   have ht:=u2 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1,hfix_2_0] at ht
   exact ht
 have hi_2:ups6 0 b2 b2 b2 b2 b2=true:=by
   have ht:=u2 hg (1) (1)
   rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1] at ht
   exact ht
 have hi_3:ups6 b2 b2 b2 b3 b2 b2=true:=by
   have ht:=u2 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hi_0,hi_1,hi_2,hi_3,Bool.and_self])
 have h:=a4 h hb 0 3
 have hs_0_0:ups6 0 0 (g 0 3) b2 b2 0=true:=by
   have ht:=u2 hg (0) (1)
   rw [hfix_0_1,hfix_0_2,hfix_1_3,hfix_1_2,hfix_1_1] at ht
   exact ht
 have hs_0_1:ups6 0 (g 0 3) b2 b2 b2 b2=true:=by
   have ht:=u3 hg (0) (2)
   rw [hfix_0_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_0_0,hs_0_1,Bool.and_self])
 have h:=a4 h hb 0 4
 have h:=a4 h hb 1 4
 have hs_2_0:ups6 0 (g 0 3) (g 0 4) (g 1 4) b2 b2=true:=by
   have ht:=u2 hg (0) (2)
   rw [hfix_0_2,hfix_1_3,hfix_1_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_2_0])
 have h:=a4 h hb 2 4
 have hs_3_0:ups6 b2 b2 (g 1 4) (g 2 4) b2 b2=true:=by
   have ht:=u2 hg (1) (2)
   rw [hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2] at ht
   exact ht
 have hs_3_1:ups6 (g 0 3) (g 0 4) (g 1 4) (g 2 4) b2 b2=true:=by
   have ht:=u3 hg (0) (3)
   rw [hfix_2_3,hfix_1_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_3_0,hs_3_1,Bool.and_self])
 have h:=a4 h hb 3 0
 have hs_4_0:ups6 0 b2 b2 b2 b2 (g 3 0)=true:=by
   have ht:=u2 hg (2) (0)
   rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have hs_4_1:ups6 0 0 b2 b2 (g 3 0) 0=true:=by
   have ht:=u3 hg (1) (0)
   rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_2_0] at ht
   exact ht
 have h:=s1 h (by simp only [hs_4_0,hs_4_1,Bool.and_self])
 have h:=a4 h hb 3 4
 have hs_5_0:ups6 b2 b2 (g 2 4) (g 3 4) b3 b2=true:=by
   have ht:=u2 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2] at ht
   exact ht
 have hs_5_1:ups6 b2 (g 1 4) (g 2 4) (g 3 4) b3 b2=true:=by
   have ht:=u3 hg (1) (3)
   rw [hfix_1_3,hfix_3_3,hfix_2_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_5_0,hs_5_1,Bool.and_self])
 have h:=a4 h hb 4 0
 have h:=a4 h hb 4 1
 have hs_7_0:ups6 0 b2 b2 (g 4 1) (g 4 0) (g 3 0)=true:=by
   have ht:=u3 hg (2) (0)
   rw [hfix_2_0,hfix_2_1,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_7_0])
 have h:=a4 h hb 4 2
 have hs_8_0:ups6 (g 3 0) b2 b2 (g 4 2) (g 4 1) (g 4 0)=true:=by
   have ht:=u2 hg (3) (0)
   rw [hfix_3_1,hfix_3_2] at ht
   exact ht
 have hs_8_1:ups6 b2 b2 b2 (g 4 2) (g 4 1) b2=true:=by
   have ht:=u3 hg (2) (1)
   rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1] at ht
   exact ht
 have h:=s1 h (by simp only [hs_8_0,hs_8_1,Bool.and_self])
 have h:=a4 h hb 4 3
 have hs_9_0:ups6 b2 b2 b3 (g 4 3) (g 4 2) (g 4 1)=true:=by
   have ht:=u2 hg (3) (1)
   rw [hfix_3_1,hfix_3_2,hfix_3_3] at ht
   exact ht
 have hs_9_1:ups6 b2 b2 b3 (g 4 3) (g 4 2) b2=true:=by
   have ht:=u3 hg (2) (2)
   rw [hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2] at ht
   exact ht
 have h:=s1 h (by simp only [hs_9_0,hs_9_1,Bool.and_self])
 have h:=a4 h hb 4 4
 have hs_10_0:ups6 b2 b3 (g 3 4) (g 4 4) (g 4 3) (g 4 2)=true:=by
   have ht:=u2 hg (3) (2)
   rw [hfix_3_2,hfix_3_3] at ht
   exact ht
 have hs_10_1:ups6 b2 (g 2 4) (g 3 4) (g 4 4) (g 4 3) b3=true:=by
   have ht:=u3 hg (2) (3)
   rw [hfix_2_3,hfix_3_3] at ht
   exact ht
 have h:=s1 h (by simp only [hs_10_0,hs_10_1,Bool.and_self])
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact ⟨h.1.1,h.1.2,h.2⟩
lemma Am755_rect_shift (b1 b2 b3:Fin 4) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   {g:ℕ->ℕ->ℕ} (hb : ∀ i < 5,∀ j < 5,g i j < 4) (hg:GoodRect 5 5 g)
   (h00:g 0 0=b1.val) (h01:g 0 1=b1.val) (h02:g 0 2=b1.val)
   (h10:g 1 0=b1.val) (h11:g 1 1=b1.val) (h12_c:g 1 2=b2.val) (h13:g 1 3=b2.val)
   (h20:g 2 0=b1.val) (h21:g 2 1=b2.val) (h22:g 2 2=b2.val) (h23_c:g 2 3=b2.val)
   (h31:g 3 1=b2.val) (h32:g 3 2=b2.val) (h33:g 3 3=b3.val) :
   g 3 4=b3.val/\g 4 3=b3.val/\g 4 4=b3.val:=by
 have hb2_ne:(b2-b1).val ≠ 0:=fun h=>h12 (sub_eq_zero.mp (Fin.ext h)).symm
 have hb3_ne:(b3-b1).val ≠ (b2-b1).val:=fun h=>h23 (by
   have:=sub_left_inj.mp (Fin.ext h);exact this.symm)
 have hres:=Am755_rect (b2:=(b2-b1).val) (b3:=(b3-b1).val)
   (b2-b1).isLt hb2_ne (b3-b1).isLt hb3_ne
   (g:=shiftK_fn (4-b1.val) g)
   (fun _ _ _ _=>Nat.mod_lt _ (by decide))
   (goodRect_shiftK (4-b1.val) hb hg)
   (by simp [shiftK_fn,h00])
   (by simp [shiftK_fn,h01])
   (by simp [shiftK_fn,h02])
   (by simp [shiftK_fn,h10])
   (by simp [shiftK_fn,h11])
   (by simp [shiftK_fn,h12_c,sub_val_eq])
   (by simp [shiftK_fn,h13,sub_val_eq])
   (by simp [shiftK_fn,h20])
   (by simp [shiftK_fn,h21,sub_val_eq])
   (by simp [shiftK_fn,h22,sub_val_eq])
   (by simp [shiftK_fn,h23_c,sub_val_eq])
   (by simp [shiftK_fn,h31,sub_val_eq])
   (by simp [shiftK_fn,h32,sub_val_eq])
   (by simp [shiftK_fn,h33,sub_val_eq])
 have hg34:g 3 4 < 4:=hb 3 (by omega) 4 (by omega)
 have hg43:g 4 3 < 4:=hb 4 (by omega) 3 (by omega)
 have hg44:g 4 4 < 4:=hb 4 (by omega) 4 (by omega)
 have hb1:b1.val < 4:=b1.isLt
 have hb3:b3.val < 4:=b3.isLt
 simp only [shiftK_fn] at hres
 have e34:(g 3 4+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.1,sub_val_eq]
 have e43:(g 4 3+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.2.1,sub_val_eq]
 have e44:(g 4 4+(4-b1.val)) % 4=(b3.val+(4-b1.val)) % 4:=by
   rw [hres.2.2,sub_val_eq]
 exact ⟨by omega,by omega,by omega⟩
abbrev FreeB8:=Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4
abbrev FreeA10:=Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4
def bandVal0 (b1 b2 b3 s:ℕ):ℕ :=
 if s ≤ 2 then b1 else if s ≤ 5 then b2 else b3
def bandVal1 (b0 b1 b2 b3 s:ℕ):ℕ :=
 if s ≤ 2 then b0 else if s ≤ 5 then b1 else if s ≤ 8 then b2 else b3
lemma bandVal0_ups : ∀ b1 b2 b3:Fin 4,b1 ≠ b2->b2 ≠ b3 -> ∀ s:Fin 6,
   ups6 (bandVal0 b1.val b2.val b3.val s.val)
        (bandVal0 b1.val b2.val b3.val (s.val+1))
        (bandVal0 b1.val b2.val b3.val (s.val+2))
        (bandVal0 b1.val b2.val b3.val (s.val+3))
        (bandVal0 b1.val b2.val b3.val (s.val+2))
        (bandVal0 b1.val b2.val b3.val (s.val+1))=true:=by
 decide
lemma bandVal1_ups : ∀ b0 b1 b2 b3:Fin 4,b0 ≠ b1->b1 ≠ b2->b2 ≠ b3 -> ∀ s:Fin 9,
   ups6 (bandVal1 b0.val b1.val b2.val b3.val s.val)
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+1))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+2))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+3))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+2))
        (bandVal1 b0.val b1.val b2.val b3.val (s.val+1))=true:=by
 decide
def NB_fast (b2 b3:ℕ):ℕ :=
 let p0_0:=0
 let p0_1:=0
 let p1_0:=0
 let p1_1:=0
 let p2_0:=0
 let p2_1:=b2
 let p2_2:=b2
 let p3_1:=b2
 let p3_2:=b2
 let p3_3:=b3
 let p3_4:=b3
 let p4_2:=b3
 let p4_3:=b3
 let p4_4:=b3
 sum4 fun p2_3 =>
 if !(ups6 p2_1 p2_2 p2_3 p3_3 p3_2 p3_1 && ups6 p2_2 p2_3 p3_3 p4_3 p4_2 p3_2) then 0 else
 sum4 fun p2_4 =>
 if !(ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3) then 0 else
 sum4 fun p1_2 =>
 if !(ups6 p1_0 p1_1 p1_2 p2_2 p2_1 p2_0 && ups6 p1_1 p1_2 p2_2 p3_2 p3_1 p2_1) then 0 else
 sum4 fun p1_3 =>
 if !(ups6 p1_1 p1_2 p1_3 p2_3 p2_2 p2_1 && ups6 p1_2 p1_3 p2_3 p3_3 p3_2 p2_2) then 0 else
 sum4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then 0 else
 sum4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then 0 else
 sum4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then 0 else
 sum4 fun p0_4 =>
 if ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3 then 1 else 0
def TRB_pred (b2:ℕ) (b3:ℕ) (p2_3:ℕ) (p2_4:ℕ) (p1_2:ℕ) (p1_3:ℕ) (p1_4:ℕ) (p0_2:ℕ) (p0_3:ℕ) (p0_4:ℕ):Bool :=
 ups6 b2 b2 p2_3 b3 b2 b2 &&
 ups6 b2 p2_3 b3 b3 b3 b2 &&
 ups6 b2 p2_3 p2_4 b3 b3 b2 &&
 ups6 p2_3 p2_4 b3 b3 b3 b3 &&
 ups6 0 0 p1_2 b2 b2 0 &&
 ups6 0 p1_2 b2 b2 b2 b2 &&
 ups6 0 p1_2 p1_3 p2_3 b2 b2 &&
 ups6 p1_2 p1_3 p2_3 b3 b2 b2 &&
 ups6 p1_2 p1_3 p1_4 p2_4 p2_3 b2 &&
 ups6 p1_3 p1_4 p2_4 b3 b3 p2_3 &&
 ups6 0 0 p0_2 p1_2 0 0 &&
 ups6 0 p0_2 p1_2 b2 b2 0 &&
 ups6 0 p0_2 p0_3 p1_3 p1_2 0 &&
 ups6 p0_2 p0_3 p1_3 p2_3 b2 p1_2 &&
 ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 &&
 ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3
lemma NB_fast_eq_sum (b2 b3:ℕ) :
   NB_fast b2 b3 = ∑ p2_3:Fin 4,∑ p2_4:Fin 4,∑ p1_2:Fin 4,∑ p1_3:Fin 4,∑ p1_4:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,
     if TRB_pred b2 b3 p2_3.val p2_4.val p1_2.val p1_3.val p1_4.val p0_2.val p0_3.val p0_4.val then 1 else 0:=by
 unfold NB_fast TRB_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TRB_pred_card (b2 b3:ℕ) :
   Fintype.card { x:FreeB8 // TRB_pred b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.val=true } =
     NB_fast b2 b3:=by
 rw [Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:FreeB8,if TRB_pred b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.val=true then 1 else 0) =
     ∑ p2_3:Fin 4,∑ p2_4:Fin 4,∑ p1_2:Fin 4,∑ p1_3:Fin 4,∑ p1_4:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,if TRB_pred b2 b3 p2_3.val p2_4.val p1_2.val p1_3.val p1_4.val p0_2.val p0_3.val p0_4.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← NB_fast_eq_sum]
def NA_fast (b1 b2 b3:ℕ):ℕ :=
 let p0_0:=0
 let p0_1:=0
 let p1_0:=0
 let p1_1:=0
 let p1_2:=b1
 let p1_3:=b1
 let p2_1:=b1
 let p2_2:=b1
 let p2_3:=b1
 let p3_2:=b1
 let p3_3:=b2
 let p3_4:=b2
 let p4_3:=b2
 let p4_4:=b2
 let p5_3:=b2
 let p5_4:=b3
 let p5_5:=b3
 let p6_4:=b3
 let p6_5:=b3
 sum4 fun p4_5 =>
 if !(ups6 p4_3 p4_4 p4_5 p5_5 p5_4 p5_3 && ups6 p4_4 p4_5 p5_5 p6_5 p6_4 p5_4) then 0 else
 sum4 fun p3_5 =>
 if !(ups6 p3_3 p3_4 p3_5 p4_5 p4_4 p4_3 && ups6 p3_4 p3_5 p4_5 p5_5 p5_4 p4_4) then 0 else
 sum4 fun p2_4 =>
 if !(ups6 p2_2 p2_3 p2_4 p3_4 p3_3 p3_2 && ups6 p2_3 p2_4 p3_4 p4_4 p4_3 p3_3) then 0 else
 sum4 fun p2_5 =>
 if !(ups6 p2_3 p2_4 p2_5 p3_5 p3_4 p3_3 && ups6 p2_4 p2_5 p3_5 p4_5 p4_4 p3_4) then 0 else
 sum4 fun p1_4 =>
 if !(ups6 p1_2 p1_3 p1_4 p2_4 p2_3 p2_2 && ups6 p1_3 p1_4 p2_4 p3_4 p3_3 p2_3) then 0 else
 sum4 fun p1_5 =>
 if !(ups6 p1_3 p1_4 p1_5 p2_5 p2_4 p2_3 && ups6 p1_4 p1_5 p2_5 p3_5 p3_4 p2_4) then 0 else
 sum4 fun p0_2 =>
 if !(ups6 p0_0 p0_1 p0_2 p1_2 p1_1 p1_0 && ups6 p0_1 p0_2 p1_2 p2_2 p2_1 p1_1) then 0 else
 sum4 fun p0_3 =>
 if !(ups6 p0_1 p0_2 p0_3 p1_3 p1_2 p1_1 && ups6 p0_2 p0_3 p1_3 p2_3 p2_2 p1_2) then 0 else
 sum4 fun p0_4 =>
 if !(ups6 p0_2 p0_3 p0_4 p1_4 p1_3 p1_2 && ups6 p0_3 p0_4 p1_4 p2_4 p2_3 p1_3) then 0 else
 sum4 fun p0_5 =>
 if ups6 p0_3 p0_4 p0_5 p1_5 p1_4 p1_3 && ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4 then 1 else 0
def TRA_pred (b1:ℕ) (b2:ℕ) (b3:ℕ) (p4_5:ℕ) (p3_5:ℕ) (p2_4:ℕ) (p2_5:ℕ) (p1_4:ℕ) (p1_5:ℕ) (p0_2:ℕ) (p0_3:ℕ) (p0_4:ℕ) (p0_5:ℕ):Bool :=
 ups6 b2 b2 p4_5 b3 b3 b2 &&
 ups6 b2 p4_5 b3 b3 b3 b3 &&
 ups6 b2 b2 p3_5 p4_5 b2 b2 &&
 ups6 b2 p3_5 p4_5 b3 b3 b2 &&
 ups6 b1 b1 p2_4 b2 b2 b1 &&
 ups6 b1 p2_4 b2 b2 b2 b2 &&
 ups6 b1 p2_4 p2_5 p3_5 b2 b2 &&
 ups6 p2_4 p2_5 p3_5 p4_5 b2 b2 &&
 ups6 b1 b1 p1_4 p2_4 b1 b1 &&
 ups6 b1 p1_4 p2_4 b2 b2 b1 &&
 ups6 b1 p1_4 p1_5 p2_5 p2_4 b1 &&
 ups6 p1_4 p1_5 p2_5 p3_5 b2 p2_4 &&
 ups6 0 0 p0_2 b1 0 0 &&
 ups6 0 p0_2 b1 b1 b1 0 &&
 ups6 0 p0_2 p0_3 b1 b1 0 &&
 ups6 p0_2 p0_3 b1 b1 b1 b1 &&
 ups6 p0_2 p0_3 p0_4 p1_4 b1 b1 &&
 ups6 p0_3 p0_4 p1_4 p2_4 b1 b1 &&
 ups6 p0_3 p0_4 p0_5 p1_5 p1_4 b1 &&
 ups6 p0_4 p0_5 p1_5 p2_5 p2_4 p1_4
lemma NA_fast_eq_sum (b1 b2 b3:ℕ) :
   NA_fast b1 b2 b3 = ∑ p4_5:Fin 4,∑ p3_5:Fin 4,∑ p2_4:Fin 4,∑ p2_5:Fin 4,∑ p1_4:Fin 4,∑ p1_5:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,∑ p0_5:Fin 4,
     if TRA_pred b1 b2 b3 p4_5.val p3_5.val p2_4.val p2_5.val p1_4.val p1_5.val p0_2.val p0_3.val p0_4.val p0_5.val then 1 else 0:=by
 unfold NA_fast TRA_pred
 simp only [if_not_sum4,if_not_one,Bool.and_assoc]
 simp only [sum4_eq_sum]
lemma TRA_pred_card (b1 b2 b3:ℕ) :
   Fintype.card { x:FreeA10 // TRA_pred b1 b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.2.val=true } =
     NA_fast b1 b2 b3:=by
 rw [Fintype.card_subtype,Finset.card_filter]
 have hsum:(∑ x:FreeA10,if TRA_pred b1 b2 b3 x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.2.val=true then 1 else 0) =
     ∑ p4_5:Fin 4,∑ p3_5:Fin 4,∑ p2_4:Fin 4,∑ p2_5:Fin 4,∑ p1_4:Fin 4,∑ p1_5:Fin 4,∑ p0_2:Fin 4,∑ p0_3:Fin 4,∑ p0_4:Fin 4,∑ p0_5:Fin 4,if TRA_pred b1 b2 b3 p4_5.val p3_5.val p2_4.val p2_5.val p1_4.val p1_5.val p0_2.val p0_3.val p0_4.val p0_5.val then 1 else 0:=by
   simp only [Fintype.sum_prod_type]
 rw [hsum,← NA_fast_eq_sum]
lemma TRB_to_pred (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeB8) {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < 5,∀ j < 5,g i j < 4) (hg:GoodRect 5 5 g)
   (hfix_0_0:g 0 0=(b1).val) (hfix_0_1:g 0 1=(b1).val) (hfix_1_0:g 1 0=(b1).val) (hfix_1_1:g 1 1=(b1).val) (hfix_2_0:g 2 0=(b1).val) (hfix_2_1:g 2 1=(b2).val) (hfix_2_2:g 2 2=(b2).val) (hfix_3_1:g 3 1=(b2).val) (hfix_3_2:g 3 2=(b2).val) (hfix_3_3:g 3 3=(b3).val) (hfix_3_4:g 3 4=(b3).val) (hfix_4_2:g 4 2=(b3).val) (hfix_4_3:g 4 3=(b3).val) (hfix_4_4:g 4 4=(b3).val) (hfree_2_3:g 2 3=(p.1).val) (hfree_2_4:g 2 4=(p.2.1).val) (hfree_1_2:g 1 2=(p.2.2.1).val) (hfree_1_3:g 1 3=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2).val) :
   TRB_pred (b2-b1).val (b3-b1).val (p.1-b1).val (p.2.1-b1).val (p.2.2.1-b1).val (p.2.2.2.1-b1).val (p.2.2.2.2.1-b1).val (p.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.2-b1).val=true:=by
 have hsg:=goodRect_shiftK (4-b1.val) hb hg
 simp only [TRB_pred,Bool.and_eq_true]
 have hc_0:=hsg.ups23 (i:=2) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_2_1,hfix_2_2,hfree_2_3,hfix_3_3,hfix_3_2,hfix_3_1,sub_val_eq] at hc_0;try simp only [sub_self,Fin.val_zero] at hc_0
 have hc_1:=hsg.ups32 (i:=2) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_2_2,hfree_2_3,hfix_3_3,hfix_4_3,hfix_4_2,hfix_3_2,sub_val_eq] at hc_1;try simp only [sub_self,Fin.val_zero] at hc_1
 have hc_2:=hsg.ups23 (i:=2) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_2_2,hfree_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2,sub_val_eq] at hc_2;try simp only [sub_self,Fin.val_zero] at hc_2
 have hc_3:=hsg.ups32 (i:=2) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3,sub_val_eq] at hc_3;try simp only [sub_self,Fin.val_zero] at hc_3
 have hc_4:=hsg.ups23 (i:=1) (j:=0) (by omega) (by omega);simp only [shiftK_fn,hfix_1_0,hfix_1_1,hfree_1_2,hfix_2_2,hfix_2_1,hfix_2_0,sub_val_eq] at hc_4;try simp only [sub_self,Fin.val_zero] at hc_4
 have hc_5:=hsg.ups32 (i:=1) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_1_1,hfree_1_2,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1,sub_val_eq] at hc_5;try simp only [sub_self,Fin.val_zero] at hc_5
 have hc_6:=hsg.ups23 (i:=1) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_1_1,hfree_1_2,hfree_1_3,hfree_2_3,hfix_2_2,hfix_2_1,sub_val_eq] at hc_6;try simp only [sub_self,Fin.val_zero] at hc_6
 have hc_7:=hsg.ups32 (i:=1) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_1_2,hfree_1_3,hfree_2_3,hfix_3_3,hfix_3_2,hfix_2_2,sub_val_eq] at hc_7;try simp only [sub_self,Fin.val_zero] at hc_7
 have hc_8:=hsg.ups23 (i:=1) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_1_2,hfree_1_3,hfree_1_4,hfree_2_4,hfree_2_3,hfix_2_2,sub_val_eq] at hc_8;try simp only [sub_self,Fin.val_zero] at hc_8
 have hc_9:=hsg.ups32 (i:=1) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfree_2_3,sub_val_eq] at hc_9;try simp only [sub_self,Fin.val_zero] at hc_9
 have hc_10:=hsg.ups23 (i:=0) (j:=0) (by omega) (by omega);simp only [shiftK_fn,hfix_0_0,hfix_0_1,hfree_0_2,hfree_1_2,hfix_1_1,hfix_1_0,sub_val_eq] at hc_10;try simp only [sub_self,Fin.val_zero] at hc_10
 have hc_11:=hsg.ups32 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfree_1_2,hfix_2_2,hfix_2_1,hfix_1_1,sub_val_eq] at hc_11;try simp only [sub_self,Fin.val_zero] at hc_11
 have hc_12:=hsg.ups23 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfree_0_3,hfree_1_3,hfree_1_2,hfix_1_1,sub_val_eq] at hc_12;try simp only [sub_self,Fin.val_zero] at hc_12
 have hc_13:=hsg.ups32 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfree_1_3,hfree_2_3,hfix_2_2,hfree_1_2,sub_val_eq] at hc_13;try simp only [sub_self,Fin.val_zero] at hc_13
 have hc_14:=hsg.ups23 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfree_1_3,hfree_1_2,sub_val_eq] at hc_14;try simp only [sub_self,Fin.val_zero] at hc_14
 have hc_15:=hsg.ups32 (i:=0) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfree_2_3,hfree_1_3,sub_val_eq] at hc_15;try simp only [sub_self,Fin.val_zero] at hc_15
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩
lemma TRB_of_pred (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeB8) {g:ℕ->ℕ->ℕ}
   (hpred:TRB_pred (b2-b1).val (b3-b1).val (p.1-b1).val (p.2.1-b1).val (p.2.2.1-b1).val (p.2.2.2.1-b1).val (p.2.2.2.2.1-b1).val (p.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.2-b1).val=true)
   (hband_23 : ∀ s,s ≤ 5->ups6 (bandVal0 b1.val b2.val b3.val s) (bandVal0 b1.val b2.val b3.val (s+1)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+3)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+1))=true)
   (hband_32 : ∀ s,s ≤ 5->ups6 (bandVal0 b1.val b2.val b3.val s) (bandVal0 b1.val b2.val b3.val (s+1)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+3)) (bandVal0 b1.val b2.val b3.val (s+2)) (bandVal0 b1.val b2.val b3.val (s+1))=true)
   (hfix_0_0:g 0 0=(b1).val) (hfix_0_1:g 0 1=(b1).val) (hfix_1_0:g 1 0=(b1).val) (hfix_1_1:g 1 1=(b1).val) (hfix_2_0:g 2 0=(b1).val) (hfix_2_1:g 2 1=(b2).val) (hfix_2_2:g 2 2=(b2).val) (hfix_3_0:g 3 0=(b2).val) (hfix_3_1:g 3 1=(b2).val) (hfix_3_2:g 3 2=(b2).val) (hfix_3_3:g 3 3=(b3).val) (hfix_3_4:g 3 4=(b3).val) (hfix_4_0:g 4 0=(b2).val) (hfix_4_1:g 4 1=(b2).val) (hfix_4_2:g 4 2=(b3).val) (hfix_4_3:g 4 3=(b3).val) (hfix_4_4:g 4 4=(b3).val) (hfree_2_3:g 2 3=(p.1).val) (hfree_2_4:g 2 4=(p.2.1).val) (hfree_1_2:g 1 2=(p.2.2.1).val) (hfree_1_3:g 1 3=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2).val) :
   GoodRect 5 5 g:=by
 simp only [TRB_pred,Bool.and_eq_true] at hpred
 rcases hpred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩
 constructor
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2\/i=3:=by omega
   have hj':j=0\/j=1\/j=2:=by omega
   rcases hi' with rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl
   all_goals (rw [ups_eq_one_iff_ups6];dsimp only [cyc23])
   · rw [hfix_0_0,hfix_0_1,hfree_0_2,hfree_1_2,hfix_1_1,hfix_1_0];exact ups_unshiftK b1 (b1) (b1) p.2.2.2.2.2.1 p.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_10)
   · rw [hfix_0_1,hfree_0_2,hfree_0_3,hfree_1_3,hfree_1_2,hfix_1_1];exact ups_unshiftK b1 (b1) p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1 p.2.2.1 (b1) (by simpa only [sub_self,Fin.val_zero] using hc_12)
   · rw [hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfree_1_3,hfree_1_2];exact ups_unshiftK b1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.1 p.2.2.2.1 p.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_14)
   · rw [hfix_1_0,hfix_1_1,hfree_1_2,hfix_2_2,hfix_2_1,hfix_2_0];exact ups_unshiftK b1 (b1) (b1) p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_4)
   · rw [hfix_1_1,hfree_1_2,hfree_1_3,hfree_2_3,hfix_2_2,hfix_2_1];exact ups_unshiftK b1 (b1) p.2.2.1 p.2.2.2.1 p.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_6)
   · rw [hfree_1_2,hfree_1_3,hfree_1_4,hfree_2_4,hfree_2_3,hfix_2_2];exact ups_unshiftK b1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.1 p.1 (b2) (by simpa only [sub_self,Fin.val_zero] using hc_8)
   · rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_3_0];exact hband_23 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfree_2_3,hfix_3_3,hfix_3_2,hfix_3_1];exact ups_unshiftK b1 (b2) (b2) p.1 (b3) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_0)
   · rw [hfix_2_2,hfree_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2];exact ups_unshiftK b1 (b2) p.1 p.2.1 (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_2)
   · rw [hfix_3_0,hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1,hfix_4_0];exact hband_23 3 (by omega)
   · rw [hfix_3_1,hfix_3_2,hfix_3_3,hfix_4_3,hfix_4_2,hfix_4_1];exact hband_23 4 (by omega)
   · rw [hfix_3_2,hfix_3_3,hfix_3_4,hfix_4_4,hfix_4_3,hfix_4_2];exact hband_23 5 (by omega)
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2:=by omega
   have hj':j=0\/j=1\/j=2\/j=3:=by omega
   rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl
   all_goals (rw [ups_eq_one_iff_ups6];dsimp only [cyc32])
   · rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_2_1,hfix_2_0,hfix_1_0];exact hband_32 0 (by omega)
   · rw [hfix_0_1,hfree_0_2,hfree_1_2,hfix_2_2,hfix_2_1,hfix_1_1];exact ups_unshiftK b1 (b1) p.2.2.2.2.2.1 p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_11)
   · rw [hfree_0_2,hfree_0_3,hfree_1_3,hfree_2_3,hfix_2_2,hfree_1_2];exact ups_unshiftK b1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1 p.1 (b2) p.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_13)
   · rw [hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfree_2_3,hfree_1_3];exact ups_unshiftK b1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.1 p.2.1 p.1 p.2.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_15)
   · rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_3_0,hfix_2_0];exact hband_32 1 (by omega)
   · rw [hfix_1_1,hfree_1_2,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1];exact ups_unshiftK b1 (b1) p.2.2.1 (b2) (b2) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_5)
   · rw [hfree_1_2,hfree_1_3,hfree_2_3,hfix_3_3,hfix_3_2,hfix_2_2];exact ups_unshiftK b1 p.2.2.1 p.2.2.2.1 p.1 (b3) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_7)
   · rw [hfree_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfree_2_3];exact ups_unshiftK b1 p.2.2.2.1 p.2.2.2.2.1 p.2.1 (b3) (b3) p.1 (by simpa only [sub_self,Fin.val_zero] using hc_9)
   · rw [hfix_2_0,hfix_2_1,hfix_3_1,hfix_4_1,hfix_4_0,hfix_3_0];exact hband_32 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_4_2,hfix_4_1,hfix_3_1];exact hband_32 3 (by omega)
   · rw [hfix_2_2,hfree_2_3,hfix_3_3,hfix_4_3,hfix_4_2,hfix_3_2];exact ups_unshiftK b1 (b2) p.1 (b3) (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_1)
   · rw [hfree_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3];exact ups_unshiftK b1 p.1 p.2.1 (b3) (b3) (b3) (b3) (by simpa only [sub_self,Fin.val_zero] using hc_3)
lemma TRA_to_pred (b0:Fin 4) (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeA10) {g:ℕ->ℕ->ℕ}
   (hb : ∀ i < 7,∀ j < 6,g i j < 4) (hg:GoodRect 7 6 g)
   (hfix_0_0:g 0 0=(b0).val) (hfix_0_1:g 0 1=(b0).val) (hfix_1_0:g 1 0=(b0).val) (hfix_1_1:g 1 1=(b0).val) (hfix_1_2:g 1 2=(b1).val) (hfix_1_3:g 1 3=(b1).val) (hfix_2_1:g 2 1=(b1).val) (hfix_2_2:g 2 2=(b1).val) (hfix_2_3:g 2 3=(b1).val) (hfix_3_2:g 3 2=(b1).val) (hfix_3_3:g 3 3=(b2).val) (hfix_3_4:g 3 4=(b2).val) (hfix_4_3:g 4 3=(b2).val) (hfix_4_4:g 4 4=(b2).val) (hfix_5_3:g 5 3=(b2).val) (hfix_5_4:g 5 4=(b3).val) (hfix_5_5:g 5 5=(b3).val) (hfix_6_4:g 6 4=(b3).val) (hfix_6_5:g 6 5=(b3).val) (hfree_4_5:g 4 5=(p.1).val) (hfree_3_5:g 3 5=(p.2.1).val) (hfree_2_4:g 2 4=(p.2.2.1).val) (hfree_2_5:g 2 5=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_1_5:g 1 5=(p.2.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2.2.1).val) (hfree_0_5:g 0 5=(p.2.2.2.2.2.2.2.2.2).val) :
   TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val (p.1-b0).val (p.2.1-b0).val (p.2.2.1-b0).val (p.2.2.2.1-b0).val (p.2.2.2.2.1-b0).val (p.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.2-b0).val=true:=by
 have hsg:=goodRect_shiftK (4-b0.val) hb hg
 simp only [TRA_pred,Bool.and_eq_true]
 have hc_0:=hsg.ups23 (i:=4) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_4_3,hfix_4_4,hfree_4_5,hfix_5_5,hfix_5_4,hfix_5_3,sub_val_eq] at hc_0;try simp only [sub_self,Fin.val_zero] at hc_0
 have hc_1:=hsg.ups32 (i:=4) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfix_4_4,hfree_4_5,hfix_5_5,hfix_6_5,hfix_6_4,hfix_5_4,sub_val_eq] at hc_1;try simp only [sub_self,Fin.val_zero] at hc_1
 have hc_2:=hsg.ups23 (i:=3) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_3_3,hfix_3_4,hfree_3_5,hfree_4_5,hfix_4_4,hfix_4_3,sub_val_eq] at hc_2;try simp only [sub_self,Fin.val_zero] at hc_2
 have hc_3:=hsg.ups32 (i:=3) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfix_3_4,hfree_3_5,hfree_4_5,hfix_5_5,hfix_5_4,hfix_4_4,sub_val_eq] at hc_3;try simp only [sub_self,Fin.val_zero] at hc_3
 have hc_4:=hsg.ups23 (i:=2) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_2_2,hfix_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2,sub_val_eq] at hc_4;try simp only [sub_self,Fin.val_zero] at hc_4
 have hc_5:=hsg.ups32 (i:=2) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3,sub_val_eq] at hc_5;try simp only [sub_self,Fin.val_zero] at hc_5
 have hc_6:=hsg.ups23 (i:=2) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_2_3,hfree_2_4,hfree_2_5,hfree_3_5,hfix_3_4,hfix_3_3,sub_val_eq] at hc_6;try simp only [sub_self,Fin.val_zero] at hc_6
 have hc_7:=hsg.ups32 (i:=2) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfree_2_4,hfree_2_5,hfree_3_5,hfree_4_5,hfix_4_4,hfix_3_4,sub_val_eq] at hc_7;try simp only [sub_self,Fin.val_zero] at hc_7
 have hc_8:=hsg.ups23 (i:=1) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfix_1_2,hfix_1_3,hfree_1_4,hfree_2_4,hfix_2_3,hfix_2_2,sub_val_eq] at hc_8;try simp only [sub_self,Fin.val_zero] at hc_8
 have hc_9:=hsg.ups32 (i:=1) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfix_2_3,sub_val_eq] at hc_9;try simp only [sub_self,Fin.val_zero] at hc_9
 have hc_10:=hsg.ups23 (i:=1) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfix_1_3,hfree_1_4,hfree_1_5,hfree_2_5,hfree_2_4,hfix_2_3,sub_val_eq] at hc_10;try simp only [sub_self,Fin.val_zero] at hc_10
 have hc_11:=hsg.ups32 (i:=1) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfree_1_4,hfree_1_5,hfree_2_5,hfree_3_5,hfix_3_4,hfree_2_4,sub_val_eq] at hc_11;try simp only [sub_self,Fin.val_zero] at hc_11
 have hc_12:=hsg.ups23 (i:=0) (j:=0) (by omega) (by omega);simp only [shiftK_fn,hfix_0_0,hfix_0_1,hfree_0_2,hfix_1_2,hfix_1_1,hfix_1_0,sub_val_eq] at hc_12;try simp only [sub_self,Fin.val_zero] at hc_12
 have hc_13:=hsg.ups32 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1,sub_val_eq] at hc_13;try simp only [sub_self,Fin.val_zero] at hc_13
 have hc_14:=hsg.ups23 (i:=0) (j:=1) (by omega) (by omega);simp only [shiftK_fn,hfix_0_1,hfree_0_2,hfree_0_3,hfix_1_3,hfix_1_2,hfix_1_1,sub_val_eq] at hc_14;try simp only [sub_self,Fin.val_zero] at hc_14
 have hc_15:=hsg.ups32 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2,sub_val_eq] at hc_15;try simp only [sub_self,Fin.val_zero] at hc_15
 have hc_16:=hsg.ups23 (i:=0) (j:=2) (by omega) (by omega);simp only [shiftK_fn,hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfix_1_3,hfix_1_2,sub_val_eq] at hc_16;try simp only [sub_self,Fin.val_zero] at hc_16
 have hc_17:=hsg.ups32 (i:=0) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfix_2_3,hfix_1_3,sub_val_eq] at hc_17;try simp only [sub_self,Fin.val_zero] at hc_17
 have hc_18:=hsg.ups23 (i:=0) (j:=3) (by omega) (by omega);simp only [shiftK_fn,hfree_0_3,hfree_0_4,hfree_0_5,hfree_1_5,hfree_1_4,hfix_1_3,sub_val_eq] at hc_18;try simp only [sub_self,Fin.val_zero] at hc_18
 have hc_19:=hsg.ups32 (i:=0) (j:=4) (by omega) (by omega);simp only [shiftK_fn,hfree_0_4,hfree_0_5,hfree_1_5,hfree_2_5,hfree_2_4,hfree_1_4,sub_val_eq] at hc_19;try simp only [sub_self,Fin.val_zero] at hc_19
 exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩,hc_16⟩,hc_17⟩,hc_18⟩,hc_19⟩
lemma TRA_of_pred (b0:Fin 4) (b1:Fin 4) (b2:Fin 4) (b3:Fin 4) (p:FreeA10) {g:ℕ->ℕ->ℕ}
   (hpred:TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val (p.1-b0).val (p.2.1-b0).val (p.2.2.1-b0).val (p.2.2.2.1-b0).val (p.2.2.2.2.1-b0).val (p.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.2-b0).val=true)
   (hband_23 : ∀ s,s ≤ 8->ups6 (bandVal1 b0.val b1.val b2.val b3.val s) (bandVal1 b0.val b1.val b2.val b3.val (s+1)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+3)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+1))=true)
   (hband_32 : ∀ s,s ≤ 8->ups6 (bandVal1 b0.val b1.val b2.val b3.val s) (bandVal1 b0.val b1.val b2.val b3.val (s+1)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+3)) (bandVal1 b0.val b1.val b2.val b3.val (s+2)) (bandVal1 b0.val b1.val b2.val b3.val (s+1))=true)
   (hfix_0_0:g 0 0=(b0).val) (hfix_0_1:g 0 1=(b0).val) (hfix_1_0:g 1 0=(b0).val) (hfix_1_1:g 1 1=(b0).val) (hfix_1_2:g 1 2=(b1).val) (hfix_1_3:g 1 3=(b1).val) (hfix_2_0:g 2 0=(b0).val) (hfix_2_1:g 2 1=(b1).val) (hfix_2_2:g 2 2=(b1).val) (hfix_2_3:g 2 3=(b1).val) (hfix_3_0:g 3 0=(b1).val) (hfix_3_1:g 3 1=(b1).val) (hfix_3_2:g 3 2=(b1).val) (hfix_3_3:g 3 3=(b2).val) (hfix_3_4:g 3 4=(b2).val) (hfix_4_0:g 4 0=(b1).val) (hfix_4_1:g 4 1=(b1).val) (hfix_4_2:g 4 2=(b2).val) (hfix_4_3:g 4 3=(b2).val) (hfix_4_4:g 4 4=(b2).val) (hfix_5_0:g 5 0=(b1).val) (hfix_5_1:g 5 1=(b2).val) (hfix_5_2:g 5 2=(b2).val) (hfix_5_3:g 5 3=(b2).val) (hfix_5_4:g 5 4=(b3).val) (hfix_5_5:g 5 5=(b3).val) (hfix_6_0:g 6 0=(b2).val) (hfix_6_1:g 6 1=(b2).val) (hfix_6_2:g 6 2=(b2).val) (hfix_6_3:g 6 3=(b3).val) (hfix_6_4:g 6 4=(b3).val) (hfix_6_5:g 6 5=(b3).val) (hfree_4_5:g 4 5=(p.1).val) (hfree_3_5:g 3 5=(p.2.1).val) (hfree_2_4:g 2 4=(p.2.2.1).val) (hfree_2_5:g 2 5=(p.2.2.2.1).val) (hfree_1_4:g 1 4=(p.2.2.2.2.1).val) (hfree_1_5:g 1 5=(p.2.2.2.2.2.1).val) (hfree_0_2:g 0 2=(p.2.2.2.2.2.2.1).val) (hfree_0_3:g 0 3=(p.2.2.2.2.2.2.2.1).val) (hfree_0_4:g 0 4=(p.2.2.2.2.2.2.2.2.1).val) (hfree_0_5:g 0 5=(p.2.2.2.2.2.2.2.2.2).val) :
   GoodRect 7 6 g:=by
 simp only [TRA_pred,Bool.and_eq_true] at hpred
 rcases hpred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_0,hc_1⟩,hc_2⟩,hc_3⟩,hc_4⟩,hc_5⟩,hc_6⟩,hc_7⟩,hc_8⟩,hc_9⟩,hc_10⟩,hc_11⟩,hc_12⟩,hc_13⟩,hc_14⟩,hc_15⟩,hc_16⟩,hc_17⟩,hc_18⟩,hc_19⟩
 constructor
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2\/i=3\/i=4\/i=5:=by omega
   have hj':j=0\/j=1\/j=2\/j=3:=by omega
   rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl
   all_goals (rw [ups_eq_one_iff_ups6];dsimp only [cyc23])
   · rw [hfix_0_0,hfix_0_1,hfree_0_2,hfix_1_2,hfix_1_1,hfix_1_0];exact ups_unshiftK b0 (b0) (b0) p.2.2.2.2.2.2.1 (b1) (b0) (b0) (by simpa only [sub_self,Fin.val_zero] using hc_12)
   · rw [hfix_0_1,hfree_0_2,hfree_0_3,hfix_1_3,hfix_1_2,hfix_1_1];exact ups_unshiftK b0 (b0) p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (b1) (b1) (b0) (by simpa only [sub_self,Fin.val_zero] using hc_14)
   · rw [hfree_0_2,hfree_0_3,hfree_0_4,hfree_1_4,hfix_1_3,hfix_1_2];exact ups_unshiftK b0 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_16)
   · rw [hfree_0_3,hfree_0_4,hfree_0_5,hfree_1_5,hfree_1_4,hfix_1_3];exact ups_unshiftK b0 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.2.1 (b1) (by simpa only [sub_self,Fin.val_zero] using hc_18)
   · rw [hfix_1_0,hfix_1_1,hfix_1_2,hfix_2_2,hfix_2_1,hfix_2_0];exact hband_23 1 (by omega)
   · rw [hfix_1_1,hfix_1_2,hfix_1_3,hfix_2_3,hfix_2_2,hfix_2_1];exact hband_23 2 (by omega)
   · rw [hfix_1_2,hfix_1_3,hfree_1_4,hfree_2_4,hfix_2_3,hfix_2_2];exact ups_unshiftK b0 (b1) (b1) p.2.2.2.2.1 p.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_8)
   · rw [hfix_1_3,hfree_1_4,hfree_1_5,hfree_2_5,hfree_2_4,hfix_2_3];exact ups_unshiftK b0 (b1) p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.1 p.2.2.1 (b1) (by simpa only [sub_self,Fin.val_zero] using hc_10)
   · rw [hfix_2_0,hfix_2_1,hfix_2_2,hfix_3_2,hfix_3_1,hfix_3_0];exact hband_23 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfix_2_3,hfix_3_3,hfix_3_2,hfix_3_1];exact hband_23 3 (by omega)
   · rw [hfix_2_2,hfix_2_3,hfree_2_4,hfix_3_4,hfix_3_3,hfix_3_2];exact ups_unshiftK b0 (b1) (b1) p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_4)
   · rw [hfix_2_3,hfree_2_4,hfree_2_5,hfree_3_5,hfix_3_4,hfix_3_3];exact ups_unshiftK b0 (b1) p.2.2.1 p.2.2.2.1 p.2.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_6)
   · rw [hfix_3_0,hfix_3_1,hfix_3_2,hfix_4_2,hfix_4_1,hfix_4_0];exact hband_23 3 (by omega)
   · rw [hfix_3_1,hfix_3_2,hfix_3_3,hfix_4_3,hfix_4_2,hfix_4_1];exact hband_23 4 (by omega)
   · rw [hfix_3_2,hfix_3_3,hfix_3_4,hfix_4_4,hfix_4_3,hfix_4_2];exact hband_23 5 (by omega)
   · rw [hfix_3_3,hfix_3_4,hfree_3_5,hfree_4_5,hfix_4_4,hfix_4_3];exact ups_unshiftK b0 (b2) (b2) p.2.1 p.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_2)
   · rw [hfix_4_0,hfix_4_1,hfix_4_2,hfix_5_2,hfix_5_1,hfix_5_0];exact hband_23 4 (by omega)
   · rw [hfix_4_1,hfix_4_2,hfix_4_3,hfix_5_3,hfix_5_2,hfix_5_1];exact hband_23 5 (by omega)
   · rw [hfix_4_2,hfix_4_3,hfix_4_4,hfix_5_4,hfix_5_3,hfix_5_2];exact hband_23 6 (by omega)
   · rw [hfix_4_3,hfix_4_4,hfree_4_5,hfix_5_5,hfix_5_4,hfix_5_3];exact ups_unshiftK b0 (b2) (b2) p.1 (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_0)
   · rw [hfix_5_0,hfix_5_1,hfix_5_2,hfix_6_2,hfix_6_1,hfix_6_0];exact hband_23 5 (by omega)
   · rw [hfix_5_1,hfix_5_2,hfix_5_3,hfix_6_3,hfix_6_2,hfix_6_1];exact hband_23 6 (by omega)
   · rw [hfix_5_2,hfix_5_3,hfix_5_4,hfix_6_4,hfix_6_3,hfix_6_2];exact hband_23 7 (by omega)
   · rw [hfix_5_3,hfix_5_4,hfix_5_5,hfix_6_5,hfix_6_4,hfix_6_3];exact hband_23 8 (by omega)
 · intro i j hi hj
   have hi':i=0\/i=1\/i=2\/i=3\/i=4:=by omega
   have hj':j=0\/j=1\/j=2\/j=3\/j=4:=by omega
   rcases hi' with rfl|rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl|rfl
   all_goals (rw [ups_eq_one_iff_ups6];dsimp only [cyc32])
   · rw [hfix_0_0,hfix_0_1,hfix_1_1,hfix_2_1,hfix_2_0,hfix_1_0];exact hband_32 0 (by omega)
   · rw [hfix_0_1,hfree_0_2,hfix_1_2,hfix_2_2,hfix_2_1,hfix_1_1];exact ups_unshiftK b0 (b0) p.2.2.2.2.2.2.1 (b1) (b1) (b1) (b0) (by simpa only [sub_self,Fin.val_zero] using hc_13)
   · rw [hfree_0_2,hfree_0_3,hfix_1_3,hfix_2_3,hfix_2_2,hfix_1_2];exact ups_unshiftK b0 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (b1) (b1) (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_15)
   · rw [hfree_0_3,hfree_0_4,hfree_1_4,hfree_2_4,hfix_2_3,hfix_1_3];exact ups_unshiftK b0 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 (b1) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_17)
   · rw [hfree_0_4,hfree_0_5,hfree_1_5,hfree_2_5,hfree_2_4,hfree_1_4];exact ups_unshiftK b0 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_19)
   · rw [hfix_1_0,hfix_1_1,hfix_2_1,hfix_3_1,hfix_3_0,hfix_2_0];exact hband_32 1 (by omega)
   · rw [hfix_1_1,hfix_1_2,hfix_2_2,hfix_3_2,hfix_3_1,hfix_2_1];exact hband_32 2 (by omega)
   · rw [hfix_1_2,hfix_1_3,hfix_2_3,hfix_3_3,hfix_3_2,hfix_2_2];exact hband_32 3 (by omega)
   · rw [hfix_1_3,hfree_1_4,hfree_2_4,hfix_3_4,hfix_3_3,hfix_2_3];exact ups_unshiftK b0 (b1) p.2.2.2.2.1 p.2.2.1 (b2) (b2) (b1) (by simpa only [sub_self,Fin.val_zero] using hc_9)
   · rw [hfree_1_4,hfree_1_5,hfree_2_5,hfree_3_5,hfix_3_4,hfree_2_4];exact ups_unshiftK b0 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.1 p.2.1 (b2) p.2.2.1 (by simpa only [sub_self,Fin.val_zero] using hc_11)
   · rw [hfix_2_0,hfix_2_1,hfix_3_1,hfix_4_1,hfix_4_0,hfix_3_0];exact hband_32 2 (by omega)
   · rw [hfix_2_1,hfix_2_2,hfix_3_2,hfix_4_2,hfix_4_1,hfix_3_1];exact hband_32 3 (by omega)
   · rw [hfix_2_2,hfix_2_3,hfix_3_3,hfix_4_3,hfix_4_2,hfix_3_2];exact hband_32 4 (by omega)
   · rw [hfix_2_3,hfree_2_4,hfix_3_4,hfix_4_4,hfix_4_3,hfix_3_3];exact ups_unshiftK b0 (b1) p.2.2.1 (b2) (b2) (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_5)
   · rw [hfree_2_4,hfree_2_5,hfree_3_5,hfree_4_5,hfix_4_4,hfix_3_4];exact ups_unshiftK b0 p.2.2.1 p.2.2.2.1 p.2.1 p.1 (b2) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_7)
   · rw [hfix_3_0,hfix_3_1,hfix_4_1,hfix_5_1,hfix_5_0,hfix_4_0];exact hband_32 3 (by omega)
   · rw [hfix_3_1,hfix_3_2,hfix_4_2,hfix_5_2,hfix_5_1,hfix_4_1];exact hband_32 4 (by omega)
   · rw [hfix_3_2,hfix_3_3,hfix_4_3,hfix_5_3,hfix_5_2,hfix_4_2];exact hband_32 5 (by omega)
   · rw [hfix_3_3,hfix_3_4,hfix_4_4,hfix_5_4,hfix_5_3,hfix_4_3];exact hband_32 6 (by omega)
   · rw [hfix_3_4,hfree_3_5,hfree_4_5,hfix_5_5,hfix_5_4,hfix_4_4];exact ups_unshiftK b0 (b2) p.2.1 p.1 (b3) (b3) (b2) (by simpa only [sub_self,Fin.val_zero] using hc_3)
   · rw [hfix_4_0,hfix_4_1,hfix_5_1,hfix_6_1,hfix_6_0,hfix_5_0];exact hband_32 4 (by omega)
   · rw [hfix_4_1,hfix_4_2,hfix_5_2,hfix_6_2,hfix_6_1,hfix_5_1];exact hband_32 5 (by omega)
   · rw [hfix_4_2,hfix_4_3,hfix_5_3,hfix_6_3,hfix_6_2,hfix_5_2];exact hband_32 6 (by omega)
   · rw [hfix_4_3,hfix_4_4,hfix_5_4,hfix_6_4,hfix_6_3,hfix_5_3];exact hband_32 7 (by omega)
   · rw [hfix_4_4,hfree_4_5,hfix_5_5,hfix_6_5,hfix_6_4,hfix_5_4];exact ups_unshiftK b0 (b2) p.1 (b3) (b3) (b3) (b3) (by simpa only [sub_self,Fin.val_zero] using hc_1)
abbrev TRBSet (b1 b2 b3:Fin 4) :=
 { p:FreeB8 // TRB_pred (b2-b1).val (b3-b1).val
   (p.1-b1).val (p.2.1-b1).val (p.2.2.1-b1).val (p.2.2.2.1-b1).val
   (p.2.2.2.2.1-b1).val (p.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.1-b1).val
   (p.2.2.2.2.2.2.2-b1).val=true }
abbrev TRASet (b0 b1 b2 b3:Fin 4) :=
 { p:FreeA10 // TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val
   (p.1-b0).val (p.2.1-b0).val (p.2.2.1-b0).val (p.2.2.2.1-b0).val
   (p.2.2.2.2.1-b0).val (p.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.1-b0).val
   (p.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.1-b0).val
   (p.2.2.2.2.2.2.2.2.2-b0).val=true }
lemma TRBSet_card (b1 b2 b3:Fin 4) :
   Fintype.card (TRBSet b1 b2 b3)=NB_fast (b2-b1).val (b3-b1).val:=by
 let e:TRBSet b1 b2 b3 ≃ { p:FreeB8 // TRB_pred (b2-b1).val (b3-b1).val
     p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.1.val
     p.2.2.2.2.2.1.val p.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.val=true } :=
   { toFun:=fun p=>⟨(p.1.1-b1,p.1.2.1-b1,p.1.2.2.1-b1,p.1.2.2.2.1-b1,
                          p.1.2.2.2.2.1-b1,p.1.2.2.2.2.2.1-b1,p.1.2.2.2.2.2.2.1-b1,
                          p.1.2.2.2.2.2.2.2-b1),p.2⟩
     invFun:=fun p=>⟨(p.1.1+b1,p.1.2.1+b1,p.1.2.2.1+b1,p.1.2.2.2.1+b1,
                          p.1.2.2.2.2.1+b1,p.1.2.2.2.2.2.1+b1,p.1.2.2.2.2.2.2.1+b1,
                          p.1.2.2.2.2.2.2.2+b1),by
       simpa [add_sub_cancel_right] using p.2⟩
     left_inv:=fun p=>by ext <;> simp [sub_add_cancel]
     right_inv:=fun p=>by ext <;> simp [add_sub_cancel_right] }
 rw [Fintype.card_congr e,TRB_pred_card]
lemma TRASet_card (b0 b1 b2 b3:Fin 4) :
   Fintype.card (TRASet b0 b1 b2 b3)=NA_fast (b1-b0).val (b2-b0).val (b3-b0).val:=by
 let e:TRASet b0 b1 b2 b3 ≃ { p:FreeA10 // TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val
     p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.1.val
     p.2.2.2.2.2.1.val p.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.1.val
     p.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.val=true } :=
   { toFun:=fun p=>⟨(p.1.1-b0,p.1.2.1-b0,p.1.2.2.1-b0,p.1.2.2.2.1-b0,
                          p.1.2.2.2.2.1-b0,p.1.2.2.2.2.2.1-b0,p.1.2.2.2.2.2.2.1-b0,
                          p.1.2.2.2.2.2.2.2.1-b0,p.1.2.2.2.2.2.2.2.2.1-b0,
                          p.1.2.2.2.2.2.2.2.2.2-b0),p.2⟩
     invFun:=fun p=>⟨(p.1.1+b0,p.1.2.1+b0,p.1.2.2.1+b0,p.1.2.2.2.1+b0,
                          p.1.2.2.2.2.1+b0,p.1.2.2.2.2.2.1+b0,p.1.2.2.2.2.2.2.1+b0,
                          p.1.2.2.2.2.2.2.2.1+b0,p.1.2.2.2.2.2.2.2.2.1+b0,
                          p.1.2.2.2.2.2.2.2.2.2+b0),by
       simpa [add_sub_cancel_right] using p.2⟩
     left_inv:=fun p=>by ext <;> simp [sub_add_cancel]
     right_inv:=fun p=>by ext <;> simp [add_sub_cancel_right] }
 rw [Fintype.card_congr e,TRA_pred_card]
def NB_sum:ℕ :=
 4 * sum3ne 0 (fun b2=>sum3ne b2 (fun b3 =>
   NB_fast b2 b3 * NB_fast ((4-b2) % 4) ((4-b3) % 4)))
def NA_sum:ℕ :=
 4 * sum3ne 0 (fun b1=>sum3ne b1 (fun b2=>sum3ne b2 (fun b3 =>
   NA_fast b1 b2 b3 * NA_fast ((4-b1) % 4) ((4-b2) % 4) ((4-b3) % 4))))
lemma NB_sum_eq:NB_sum=876:=by decide
lemma NA_sum_eq:NA_sum=25792:=by decide
lemma sum_subtype_ite {α:Type*} [Fintype α] (p:α->Prop) [DecidablePred p] (f:α->ℕ) :
   (∑ x : { a:α // p a },f x.1) = ∑ a:α,if p a then f a else 0:=by
 rw [← Finset.sum_filter]
 exact (Finset.sum_subtype (Finset.univ.filter p)
   (fun _=>Finset.mem_filter.trans ⟨fun h=>h.2,fun h=>⟨Finset.mem_univ _,h⟩⟩) f).symm
lemma sum3ne_eq_sum (x:Fin 4) (f:ℕ->ℕ) :
   sum3ne x.val f = ∑ y:Fin 4,if x=y then 0 else f y.val:=by
 fin_cases x <;> rw [Fin.sum_univ_four] <;> simp [sum3ne]
lemma sum3ne_zero_eq_sum (f:ℕ->ℕ) :
   sum3ne 0 f = ∑ y:Fin 4,if (0:Fin 4)=y then 0 else f y.val :=
 sum3ne_eq_sum 0 f
lemma BeltB_total_sum :
   (∑ b : { b:Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2 },
     NB_fast (b.1.2.1-b.1.1).val (b.1.2.2-b.1.1).val *
     NB_fast (-(b.1.2.1-b.1.1)).val (-(b.1.2.2-b.1.1)).val)=876:=by
 have h1:(∑ b : { b:Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2 },
     NB_fast (b.1.2.1-b.1.1).val (b.1.2.2-b.1.1).val *
     NB_fast (-(b.1.2.1-b.1.1)).val (-(b.1.2.2-b.1.1)).val) =
     ∑ b1:Fin 4,∑ b2:Fin 4,if b1=b2 then 0 else
       ∑ b3:Fin 4,if b2=b3 then 0 else
         NB_fast (b2-b1).val (b3-b1).val * NB_fast (-(b2-b1)).val (-(b3-b1)).val:=by
   rw [sum_subtype_ite (p:=fun b:Fin 4 × Fin 4 × Fin 4=>b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2)
     (f:=fun b:Fin 4 × Fin 4 × Fin 4 =>
       NB_fast (b.2.1-b.1).val (b.2.2-b.1).val *
       NB_fast (-(b.2.1-b.1)).val (-(b.2.2-b.1)).val)]
   simp only [Fintype.sum_prod_type]
   refine Finset.sum_congr rfl fun b1 _=>Finset.sum_congr rfl fun b2 _ => ?_
   by_cases h12:b1=b2
   · simp [h12]
   · simp only [h12,↓reduceIte,ne_eq,not_false_eq_true,true_and]
     refine Finset.sum_congr rfl fun b3 _ => ?_
     by_cases h23:b2=b3 <;> simp [h23]
 rw [h1]
 have hinner : ∀ b1:Fin 4,
     (∑ b2:Fin 4,if b1=b2 then 0 else ∑ b3:Fin 4,if b2=b3 then 0 else
       NB_fast (b2-b1).val (b3-b1).val * NB_fast (-(b2-b1)).val (-(b3-b1)).val) =
     sum3ne 0 (fun d2=>sum3ne d2 (fun d3 =>
       NB_fast d2 d3 * NB_fast ((4-d2) % 4) ((4-d3) % 4))):=by
   intro b1
   rw [Fintype.sum_equiv (Equiv.subRight b1) _
     (fun d2=>if (0:Fin 4)=d2 then 0 else sum3ne d2.val (fun d3 =>
       NB_fast d2.val d3 * NB_fast ((4-d2.val) % 4) ((4-d3) % 4)))]
   · exact (sum3ne_zero_eq_sum (fun d2=>sum3ne d2 (fun d3 =>
       NB_fast d2 d3 * NB_fast ((4-d2) % 4) ((4-d3) % 4)))).symm
   · intro b2
     by_cases h12:b1=b2
     · have hb0:(0:Fin 4)=b2-b1:=by subst h12;simp
       simp only [h12,Equiv.subRight_apply,hb0,↓reduceIte]
     · have hb0 : ¬ ((0:Fin 4)=b2-b1):=fun h=>h12 (by
         have:=sub_eq_zero.mp h.symm;exact this.symm)
       simp only [h12,Equiv.subRight_apply,hb0,↓reduceIte]
       rw [Fintype.sum_equiv (Equiv.subRight b1) _
         (fun d3=>if b2-b1=d3 then 0 else
           NB_fast (b2-b1).val d3.val * NB_fast ((4-(b2-b1).val) % 4) ((4-d3.val) % 4))]
       · exact (sum3ne_eq_sum (b2-b1) (fun d3 =>
           NB_fast (b2-b1).val d3 * NB_fast ((4-(b2-b1).val) % 4) ((4-d3) % 4))).symm
       · intro b3
         by_cases h23:b2=b3
         · subst h23;simp only [Equiv.subRight_apply,↓reduceIte]
         · have hb23 : ¬ (b2-b1=b3-b1):=fun h=>h23 (sub_left_inj.mp h)
           simp only [h23,Equiv.subRight_apply,hb23,↓reduceIte,neg_val_eq]
 simp_rw [hinner,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 exact NB_sum_eq
lemma BeltA_total_sum :
   (∑ b : { b:Fin 4 × Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2 },
     NA_fast (b.1.2.1-b.1.1).val (b.1.2.2.1-b.1.1).val (b.1.2.2.2-b.1.1).val *
     NA_fast (-(b.1.2.1-b.1.1)).val (-(b.1.2.2.1-b.1.1)).val (-(b.1.2.2.2-b.1.1)).val)=25792:=by
 have h1:(∑ b : { b:Fin 4 × Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2 },
     NA_fast (b.1.2.1-b.1.1).val (b.1.2.2.1-b.1.1).val (b.1.2.2.2-b.1.1).val *
     NA_fast (-(b.1.2.1-b.1.1)).val (-(b.1.2.2.1-b.1.1)).val (-(b.1.2.2.2-b.1.1)).val) =
     ∑ b0:Fin 4,∑ b1:Fin 4,if b0=b1 then 0 else
       ∑ b2:Fin 4,if b1=b2 then 0 else
         ∑ b3:Fin 4,if b2=b3 then 0 else
           NA_fast (b1-b0).val (b2-b0).val (b3-b0).val *
           NA_fast (-(b1-b0)).val (-(b2-b0)).val (-(b3-b0)).val:=by
   rw [sum_subtype_ite (p:=fun b:Fin 4 × Fin 4 × Fin 4 × Fin 4=>b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2)
     (f:=fun b:Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
       NA_fast (b.2.1-b.1).val (b.2.2.1-b.1).val (b.2.2.2-b.1).val *
       NA_fast (-(b.2.1-b.1)).val (-(b.2.2.1-b.1)).val (-(b.2.2.2-b.1)).val)]
   simp only [Fintype.sum_prod_type]
   refine Finset.sum_congr rfl fun b0 _=>Finset.sum_congr rfl fun b1 _ => ?_
   by_cases h01:b0=b1
   · simp [h01]
   · simp only [h01,↓reduceIte,ne_eq,not_false_eq_true,true_and]
     refine Finset.sum_congr rfl fun b2 _ => ?_
     by_cases h12:b1=b2
     · simp [h12]
     · simp only [h12,↓reduceIte,not_false_eq_true,true_and]
       refine Finset.sum_congr rfl fun b3 _ => ?_
       by_cases h23:b2=b3 <;> simp [h23]
 rw [h1]
 have hinner : ∀ b0:Fin 4,
     (∑ b1:Fin 4,if b0=b1 then 0 else ∑ b2:Fin 4,if b1=b2 then 0 else
       ∑ b3:Fin 4,if b2=b3 then 0 else
         NA_fast (b1-b0).val (b2-b0).val (b3-b0).val *
         NA_fast (-(b1-b0)).val (-(b2-b0)).val (-(b3-b0)).val) =
     sum3ne 0 (fun d1=>sum3ne d1 (fun d2=>sum3ne d2 (fun d3 =>
       NA_fast d1 d2 d3 * NA_fast ((4-d1) % 4) ((4-d2) % 4) ((4-d3) % 4)))):=by
   intro b0
   rw [Fintype.sum_equiv (Equiv.subRight b0) _
     (fun d1=>if (0:Fin 4)=d1 then 0 else sum3ne d1.val (fun d2=>sum3ne d2 (fun d3 =>
       NA_fast d1.val d2 d3 * NA_fast ((4-d1.val) % 4) ((4-d2) % 4) ((4-d3) % 4))))]
   · exact (sum3ne_zero_eq_sum (fun d1=>sum3ne d1 (fun d2=>sum3ne d2 (fun d3 =>
       NA_fast d1 d2 d3 * NA_fast ((4-d1) % 4) ((4-d2) % 4) ((4-d3) % 4))))).symm
   · intro b1
     by_cases h01:b0=b1
     · have hb0:(0:Fin 4)=b1-b0:=by subst h01;simp
       simp only [h01,Equiv.subRight_apply,hb0,↓reduceIte]
     · have hb0 : ¬ ((0:Fin 4)=b1-b0):=fun h=>h01 (by
         have:=sub_eq_zero.mp h.symm;exact this.symm)
       simp only [h01,Equiv.subRight_apply,hb0,↓reduceIte]
       rw [Fintype.sum_equiv (Equiv.subRight b0) _
         (fun d2=>if b1-b0=d2 then 0 else sum3ne d2.val (fun d3 =>
           NA_fast (b1-b0).val d2.val d3 *
           NA_fast ((4-(b1-b0).val) % 4) ((4-d2.val) % 4) ((4-d3) % 4)))]
       · exact (sum3ne_eq_sum (b1-b0) (fun d2=>sum3ne d2 (fun d3 =>
           NA_fast (b1-b0).val d2 d3 *
           NA_fast ((4-(b1-b0).val) % 4) ((4-d2) % 4) ((4-d3) % 4)))).symm
       · intro b2
         by_cases h12:b1=b2
         · subst h12;simp only [Equiv.subRight_apply,↓reduceIte]
         · have hb12 : ¬ (b1-b0=b2-b0):=fun h=>h12 (sub_left_inj.mp h)
           simp only [h12,Equiv.subRight_apply,hb12,↓reduceIte]
           rw [Fintype.sum_equiv (Equiv.subRight b0) _
             (fun d3=>if b2-b0=d3 then 0 else
               NA_fast (b1-b0).val (b2-b0).val d3.val *
               NA_fast ((4-(b1-b0).val) % 4) ((4-(b2-b0).val) % 4) ((4-d3.val) % 4))]
           · exact (sum3ne_eq_sum (b2-b0) (fun d3 =>
               NA_fast (b1-b0).val (b2-b0).val d3 *
               NA_fast ((4-(b1-b0).val) % 4) ((4-(b2-b0).val) % 4) ((4-d3) % 4))).symm
           · intro b3
             by_cases h23:b2=b3
             · subst h23;simp only [Equiv.subRight_apply,↓reduceIte]
             · have hb23 : ¬ (b2-b0=b3-b0):=fun h=>h23 (sub_left_inj.mp h)
               simp only [h23,Equiv.subRight_apply,hb23,↓reduceIte,neg_val_eq]
 simp_rw [hinner,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 exact NA_sum_eq
lemma dm_of {m i j:ℕ} (h1:0 < i:=by omega) (h2:i+2 ≤ m:=by omega)
   (h3:0 < j:=by omega) (h4:j+2 ≤ m:=by omega)
   (h5:i ≤ j+(m-5):=by omega) (h6:j ≤ i+(m-5):=by omega):InDm m i j :=
 ⟨h1,h2,h3,h4,h5,h6⟩
def HasPhase {m:ℕ} (v:Grid m) (p:Fin 3):Prop :=
 ∀ k,2 ≤ k->k+5 ≤ 2 * m->((fDiag v k ≠ fDiag v (k+1))<->k % 3=p.val)
def IsType0 (m:ℕ) (v:Grid m):Prop :=
 Good_AD m v/\HasPhase v ⟨(m-6) % 3,Nat.mod_lt _ (by decide)⟩
def IsType1 (m:ℕ) (v:Grid m):Prop :=
 Good_AD m v/\HasPhase v ⟨(m-7) % 3,Nat.mod_lt _ (by decide)⟩
def IsType2 (m:ℕ) (v:Grid m):Prop :=
 Good_AD m v/\HasPhase v ⟨(m-5) % 3,Nat.mod_lt _ (by decide)⟩
lemma fDiag_const_band {m:ℕ} {v:Grid m} {p:Fin 3} (hp:HasPhase v p)
   {a b:ℕ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b+4 ≤ 2 * m)
   (hno : ∀ k,a ≤ k->k < b->k % 3 ≠ p.val) :
   fDiag v b=fDiag v a:=by
 have hgen : ∀ n,∀ x,2 ≤ x->x ≤ a+n->x+4 ≤ 2 * m ->
     (∀ k,a ≤ k->k < x->k % 3 ≠ p.val)->a ≤ x->fDiag v x=fDiag v a:=by
   intro n
   induction n with
   | zero =>
     intro x _ hx1 _ _ hx2
     have hx_eq:x=a:=by omega
     subst hx_eq;rfl
   | succ n ih =>
     intro x hx1 hx2 hx3 hno' hx4
     by_cases hlt:x ≤ a+n
     · exact ih x hx1 hlt hx3 hno' hx4
     · have hxa:x=a+n+1:=by omega
       have hprev:=ih (a+n) (by omega) (le_refl _) (by omega)
         (fun k hk1 hk2=>hno' k hk1 (by omega)) (by omega)
       have hstep:fDiag v (a+n)=fDiag v (a+n+1):=by
         by_contra hne
         have hmod:=(hp (a+n) (by omega) (by omega)).1 hne
         exact hno' (a+n) (by omega) (by omega) hmod
       rw [hxa,← hstep,hprev]
 exact hgen (b-a) b (by omega) (by omega) hb hno hab
lemma fDiag_jump {m:ℕ} {v:Grid m} {p:Fin 3} (hp:HasPhase v p)
   {k:ℕ} (hk1:2 ≤ k) (hk2:k+5 ≤ 2 * m) (hmod:k % 3=p.val) :
   fDiag v k ≠ fDiag v (k+1) :=
 (hp k hk1 hk2).2 hmod
lemma trans_neg_good_AD {m:ℕ} {v:Grid m} (hv:Good_AD m v) :
   Good_AD m (trans_neg v):=by
 refine ⟨trans_neg_goodM hv.1,fun r c hr1 hr2 hc1 hc2 => ?_⟩
 exact (trans_neg_AD_iff v (by omega) (by omega)).2 (hv.2 c r hc1 hc2 hr1 hr2)
lemma rot180_good_AD {m:ℕ} {v:Grid m} (hv:Good_AD m v) :
   Good_AD m (rot180 v):=by
 refine ⟨rot180_goodM hv.1,fun r c hr1 hr2 hc1 hc2 => ?_⟩
 exact (rot180_AD_iff v (by omega) (by omega)).2
   (hv.2 (m-2-r) (m-2-c) (by omega) (by omega) (by omega) (by omega))
lemma inDm_of_diag {m k:ℕ} (hm:7 ≤ m) (hk1:2 ≤ k) (hk2:k+4 ≤ 2 * m) :
   InDm m (k / 2) (k-k / 2)/\InDm m (k-k / 2) (k / 2):=by
 constructor <;> refine dm_of
lemma fDiag_trans_neg {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {k:ℕ} (hk1:2 ≤ k) (hk2:k+4 ≤ 2 * m) :
   fDiag (trans_neg v) k=3-fDiag v k:=by
 conv_lhs=>dsimp only [fDiag]
 have hlt:k / 2 < m/\k-k / 2 < m:=⟨by omega,by omega⟩
 rw [entM_val _ hlt.1 hlt.2]
 dsimp only [trans_neg]
 have hid:=(inDm_of_diag hm hk1 hk2).2
 have hdd:=diamond_diag hm hv hid
 have heq:k-k / 2+k / 2=k:=by omega
 rw [heq] at hdd
 rw [← entM_val v hlt.2 hlt.1,hdd]
lemma fDiag_rot180 {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v)
   {k:ℕ} (hk1:2 ≤ k) (hk2:k+4 ≤ 2 * m) :
   fDiag (rot180 v) k=fDiag v (2 * m-2-k):=by
 conv_lhs=>dsimp only [fDiag]
 have hlt:k / 2 < m/\k-k / 2 < m:=⟨by omega,by omega⟩
 rw [entM_val _ hlt.1 hlt.2]
 dsimp only [rot180]
 have hlt2:m-1-k / 2 < m/\m-1-(k-k / 2) < m:=⟨by omega,by omega⟩
 have hid:InDm m (m-1-k / 2) (m-1-(k-k / 2)) :=
   dm_of
 have hdd:=diamond_diag hm hv hid
 have heq:m-1-k / 2+(m-1-(k-k / 2))=2 * m-2-k:=by omega
 rw [heq] at hdd
 rw [← entM_val v hlt2.1 hlt2.2,hdd]
lemma HasPhase_trans_neg {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:Good_AD m v) {p:Fin 3}
   (hp:HasPhase v p):HasPhase (trans_neg v) p:=by
 intro k hk1 hk2
 rw [fDiag_trans_neg hm hv hk1 (by omega),fDiag_trans_neg hm hv (by omega) hk2]
 have hlt1:fDiag v k < 4:=fDiag_lt4 v k
 have hlt2:fDiag v (k+1) < 4:=fDiag_lt4 v (k+1)
 have hne:(3-fDiag v k ≠ 3-fDiag v (k+1))<->(fDiag v k ≠ fDiag v (k+1)):=by omega
 exact hne.trans (hp k hk1 hk2)
lemma IsType0_trans_neg {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType0 m v) :
   IsType0 m (trans_neg v) :=
 ⟨trans_neg_good_AD hv.1,HasPhase_trans_neg hm hv.1 hv.2⟩
lemma IsType1_trans_neg {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType1 m v) :
   IsType1 m (trans_neg v) :=
 ⟨trans_neg_good_AD hv.1,HasPhase_trans_neg hm hv.1 hv.2⟩
lemma IsType0_rot180 {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType0 m v) :
   IsType0 m (rot180 v):=by
 refine ⟨rot180_good_AD hv.1,fun k hk1 hk2 => ?_⟩
 rw [fDiag_rot180 hm hv.1 hk1 (by omega),fDiag_rot180 hm hv.1 (by omega) hk2]
 have heq:2 * m-2-k=(2 * m-2-(k+1))+1:=by omega
 rw [heq,ne_comm]
 have hp:=hv.2 (2 * m-2-(k+1)) (by omega) (by omega)
 have hmod:((2 * m-2-(k+1)) % 3=(m-6) % 3)<->(k % 3=(m-6) % 3):=by omega
 exact hp.trans hmod
lemma IsType1_iff_rot180_IsType2 {m:ℕ} (hm:7 ≤ m) {v:Grid m} :
   IsType1 m v<->IsType2 m (rot180 v):=by
 constructor
 · intro ⟨hg,hp⟩
   refine ⟨rot180_good_AD hg,fun k hk1 hk2 => ?_⟩
   rw [fDiag_rot180 hm hg hk1 (by omega),fDiag_rot180 hm hg (by omega) hk2]
   have heq:2 * m-2-k=(2 * m-2-(k+1))+1:=by omega
   rw [heq,ne_comm]
   have hp':=hp (2 * m-2-(k+1)) (by omega) (by omega)
   have hmod:((2 * m-2-(k+1)) % 3=(m-7) % 3)<->(k % 3=(m-5) % 3):=by omega
   exact hp'.trans hmod
 · intro ⟨hg,hp⟩
   have hg0:Good_AD m v:=by
     have h:=rot180_good_AD hg
     rwa [rot180_invol] at h
   refine ⟨hg0,fun k hk1 hk2 => ?_⟩
   have hp':=hp (2 * m-2-(k+1)) (by omega) (by omega)
   rw [fDiag_rot180 hm hg0 (by omega) (by omega),fDiag_rot180 hm hg0 (by omega) (by omega)] at hp'
   have heq1:2 * m-2-(2 * m-2-(k+1))=k+1:=by omega
   have heq2:2 * m-2-(2 * m-2-(k+1)+1)=k:=by omega
   rw [heq1,heq2,ne_comm] at hp'
   have hmod:((2 * m-2-(k+1)) % 3=(m-5) % 3)<->(k % 3=(m-7) % 3):=by omega
   exact hp'.trans hmod
noncomputable def rot180_type1_equiv (m:ℕ) (hm:7 ≤ m) :
   { v:Grid m // IsType1 m v } ≃ { v:Grid m // IsType2 m v } where
 toFun v:=⟨rot180 v.1,(IsType1_iff_rot180_IsType2 hm).mp v.2⟩
 invFun v:=⟨rot180 v.1,(IsType1_iff_rot180_IsType2 hm).mpr (by simpa [rot180_invol] using v.2)⟩
 left_inv v:=by ext i j;simp [rot180_invol]
 right_inv v:=by ext i j;simp [rot180_invol]
noncomputable def GoodM_equiv_sum (m:ℕ) (hm:7 ≤ m) :
   { v:Grid m // GoodM m v } ≃ { v:Grid m // Good_AD m v } ⊕ { v:Grid m // Good_AD m v } := by
 classical
 exact
   { toFun:=fun v =>
       if h:Good_AD m v.1 then Sum.inl ⟨v.1,h⟩
       else Sum.inr ⟨mirrorH_neg v.1,by
         rcases goodM_dichotomy hm v.2 with had|hmd
         · exact absurd had h
         · exact (good_AD_iff_mirror_MD v.1).2 hmd⟩
     invFun:=fun s=>match s with
       | Sum.inl v=>⟨v.1,v.2.1⟩
       | Sum.inr v=>⟨mirrorH_neg v.1,by
         have hmd:Good_MD m (mirrorH_neg v.1):=by
           rw [← good_AD_iff_mirror_MD (mirrorH_neg v.1),mirrorH_neg_invol]
           exact v.2
         exact hmd.1⟩
     left_inv:=fun v=>by
       dsimp only
       split_ifs with h
       · rfl
       · ext i j;simp [mirrorH_neg_invol]
     right_inv:=fun s=>by
       rcases s with v|v
       · simp [v.2]
       · have hnot : ¬ Good_AD m (mirrorH_neg v.1):=by
           intro had
           have hmd:Good_MD m (mirrorH_neg v.1):=by
             rw [← good_AD_iff_mirror_MD (mirrorH_neg v.1),mirrorH_neg_invol]
             exact v.2
           exact good_AD_MD_disjoint hm ⟨had,hmd⟩
         simp [hnot,mirrorH_neg_invol] }
noncomputable def Good_AD_equiv_sum (m:ℕ) (hm:7 ≤ m) :
   { v:Grid m // Good_AD m v } ≃
     { v:Grid m // IsType0 m v } ⊕ { v:Grid m // IsType1 m v } ⊕ { v:Grid m // IsType2 m v } := by
 classical
 exact
   { toFun:=fun v =>
       if h0:IsType0 m v.1 then Sum.inl ⟨v.1,h0⟩
       else if h1:IsType1 m v.1 then Sum.inr (Sum.inl ⟨v.1,h1⟩)
       else Sum.inr (Sum.inr ⟨v.1,by
         rcases fDiag_period3_diff hm v.2 with ⟨p,hp,_⟩
         have hp3:p.val=(m-6) % 3\/p.val=(m-7) % 3\/p.val=(m-5) % 3:=by omega
         rcases hp3 with h|h|h
         · exfalso;apply h0;refine ⟨v.2,?_⟩
           have hp_eq:p=⟨(m-6) % 3,Nat.mod_lt _ (by decide)⟩:=Fin.ext h
           rwa [← hp_eq]
         · exfalso;apply h1;refine ⟨v.2,?_⟩
           have hp_eq:p=⟨(m-7) % 3,Nat.mod_lt _ (by decide)⟩:=Fin.ext h
           rwa [← hp_eq]
         · refine ⟨v.2,?_⟩
           have hp_eq:p=⟨(m-5) % 3,Nat.mod_lt _ (by decide)⟩:=Fin.ext h
           rwa [← hp_eq]⟩)
     invFun:=fun s=>match s with
       | Sum.inl v=>⟨v.1,v.2.1⟩
       | Sum.inr (Sum.inl v)=>⟨v.1,v.2.1⟩
       | Sum.inr (Sum.inr v)=>⟨v.1,v.2.1⟩
     left_inv:=fun v=>by
       dsimp only
       split_ifs <;> rfl
     right_inv:=fun s=>by
       rcases s with v|v|v
       · simp [v.2]
       · have h0 : ¬ IsType0 m v.1:=by
           rintro ⟨_,hp0⟩
           have hu:=(fDiag_period3_diff hm v.2.1).unique hp0 v.2.2
           have hv:=congrArg Fin.val hu
           dsimp at hv;omega
         simp [h0,v.2]
       · have h0 : ¬ IsType0 m v.1:=by
           rintro ⟨_,hp0⟩
           have hu:=(fDiag_period3_diff hm v.2.1).unique hp0 v.2.2
           have hv:=congrArg Fin.val hu
           dsimp at hv;omega
         have h1 : ¬ IsType1 m v.1:=by
           rintro ⟨_,hp1⟩
           have hu:=(fDiag_period3_diff hm v.2.1).unique hp1 v.2.2
           have hv:=congrArg Fin.val hu
           dsimp at hv;omega
         simp [h0,h1] }
def getFreeB (p:FreeB8) (r c:ℕ):Option (Fin 4) :=
 match r,c with
 | 2,3=>some p.1
 | 2,4=>some p.2.1
 | 1,2=>some p.2.2.1
 | 1,3=>some p.2.2.2.1
 | 1,4=>some p.2.2.2.2.1
 | 0,2=>some p.2.2.2.2.2.1
 | 0,3=>some p.2.2.2.2.2.2.1
 | 0,4=>some p.2.2.2.2.2.2.2
 | _,_=>none
lemma getFreeB_bounds {p:FreeB8} {r c:ℕ} {x:Fin 4} (h:getFreeB p r c=some x) :
   r ≤ 2/\2 ≤ c/\c ≤ 4/\c ≥ r+1:=by
 rcases r with _|_|_|r <;> rcases c with _|_|_|_|_|c <;>
   simp [getFreeB] at h <;> omega
def glue0 (m:ℕ) (b1 b2 b3:Fin 4) (tl:Tri (m-5)->Fin 4)
   (tr bl:FreeB8) (br:Tri (m-5)->Fin 4):Grid m:=fun i j =>
 if htl:i.val+j.val < m-5 then
   tl ⟨(⟨i.val,by omega⟩,⟨j.val,by omega⟩),htl⟩
 else if hbr:m+3 < i.val+j.val then
   br ⟨(⟨m-1-i.val,by omega⟩,⟨m-1-j.val,by omega⟩),by dsimp;omega⟩
 else if htr:i.val ≤ 2/\m-3 ≤ j.val/\(getFreeB tr i.val (j.val-(m-5))).isSome then
   (getFreeB tr i.val (j.val-(m-5))).get htr.2.2
 else if hbl:m-3 ≤ i.val/\j.val ≤ 2/\(getFreeB bl j.val (i.val-(m-5))).isSome then
   ⟨3-((getFreeB bl j.val (i.val-(m-5))).get hbl.2.2).val,by omega⟩
 else if i.val+j.val ≤ m-3 then b1
 else if i.val+j.val ≤ m then b2
 else b3
lemma entM_glue0_tl {m:ℕ} (hm:7 ≤ m) (b1 b2 b3:Fin 4) (tl:Tri (m-5)->Fin 4)
   (tr bl:FreeB8) (br:Tri (m-5)->Fin 4) {i j:ℕ} (hlt:i+j < m-5) :
   entM (glue0 m b1 b2 b3 tl tr bl br) i j =
     (tl ⟨(⟨i,by omega⟩,⟨j,by omega⟩),hlt⟩).val:=by
 rw [entM_val _ (by omega) (by omega)]
 dsimp only [glue0]
 rw [dif_pos hlt]
lemma entM_glue0_br {m:ℕ} (hm:7 ≤ m) (b1 b2 b3:Fin 4) (tl:Tri (m-5)->Fin 4)
   (tr bl:FreeB8) (br:Tri (m-5)->Fin 4) {i j:ℕ} (hi:i < m) (hj:j < m)
   (hgt:m+3 < i+j) :
   entM (glue0 m b1 b2 b3 tl tr bl br) i j =
     (br ⟨(⟨m-1-i,by omega⟩,⟨m-1-j,by omega⟩),by dsimp;omega⟩).val:=by
 rw [entM_val _ hi hj]
 dsimp only [glue0]
 rw [dif_neg (by omega),dif_pos hgt]
lemma entM_glue0_band {m:ℕ} (_hm:7 ≤ m) (b1 b2 b3:Fin 4) (tl:Tri (m-5)->Fin 4)
   (tr bl:FreeB8) (br:Tri (m-5)->Fin 4) {i j:ℕ} (hi:i < m) (hj:j < m)
   (h1:m-5 ≤ i+j) (h2:i+j ≤ m+3)
   (hnot_tr : ¬ (i ≤ 2/\m-3 ≤ j/\(getFreeB tr i (j-(m-5))).isSome))
   (hnot_bl : ¬ (m-3 ≤ i/\j ≤ 2/\(getFreeB bl j (i-(m-5))).isSome)) :
   entM (glue0 m b1 b2 b3 tl tr bl br) i j=bandVal0 b1.val b2.val b3.val (i+j-(m-5)):=by
 rw [entM_val _ hi hj]
 dsimp only [glue0,bandVal0]
 rw [dif_neg (by omega),dif_neg (by omega),dif_neg hnot_tr,dif_neg hnot_bl]
 split_ifs <;> first|rfl|omega
lemma entM_glue0_tr_slice {m:ℕ} (_hm:7 ≤ m) (b1 b2 b3:Fin 4) (tl:Tri (m-5)->Fin 4)
   (tr bl:FreeB8) (br:Tri (m-5)->Fin 4) {r c:ℕ} (hr:r < 5) (hc:c < 5) :
   entM (glue0 m b1 b2 b3 tl tr bl br) r (m-5+c) =
     match getFreeB tr r c with
     | some x=>x.val
     | none=>bandVal0 b1.val b2.val b3.val (r+c):=by
 have hi:r < m:=by omega
 have hj:m-5+c < m:=by omega
 rw [entM_val _ hi hj]
 dsimp only [glue0]
 rw [dif_neg (by omega),dif_neg (by omega)]
 have ec:m-5+c-(m-5)=c:=by omega
 cases hget:getFreeB tr r c with
 | some x =>
   have hbd:=getFreeB_bounds hget
   have htr:r ≤ 2/\m-3 ≤ m-5+c/\(getFreeB tr r (m-5+c-(m-5))).isSome:=by
     refine ⟨hbd.1,by omega,?_⟩
     rw [ec,hget];rfl
   rw [dif_pos htr]
   simp [ec,hget]
 | none =>
   have hnot_tr : ¬ (r ≤ 2/\m-3 ≤ m-5+c/\(getFreeB tr r (m-5+c-(m-5))).isSome):=by
     rintro ⟨_,_,hsome⟩
     rw [ec,hget] at hsome
     contradiction
   have hnot_bl : ¬ (m-3 ≤ r/\m-5+c ≤ 2/\(getFreeB bl (m-5+c) (r-(m-5))).isSome):=by
     rintro ⟨hr',hj',hsome⟩
     cases hget2:getFreeB bl (m-5+c) (r-(m-5)) with
     | none=>rw [hget2] at hsome;contradiction
     | some y=>have:=getFreeB_bounds hget2;omega
   rw [dif_neg hnot_tr,dif_neg hnot_bl]
   dsimp only [bandVal0]
   split_ifs <;> first|rfl|omega
lemma glue0_trans_neg {m:ℕ} (_hm:7 ≤ m) (b1 b2 b3:Fin 4) (tl:Tri (m-5)->Fin 4)
   (tr bl:FreeB8) (br:Tri (m-5)->Fin 4) :
   trans_neg (glue0 m b1 b2 b3 tl tr bl br) =
     glue0 m ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩
       (fun z=>⟨3-(tl ⟨(z.1.2,z.1.1),by dsimp;have:=z.2;omega⟩).val,by omega⟩)
       bl tr
       (fun z=>⟨3-(br ⟨(z.1.2,z.1.1),by dsimp;have:=z.2;omega⟩).val,by omega⟩):=by
 ext i j
 dsimp only [trans_neg,glue0]
 by_cases htl:j.val+i.val < m-5
 · conv_lhs=>rw [dif_pos htl]
   conv_rhs=>rw [dif_pos (by omega)]
 · conv_lhs=>rw [dif_neg htl]
   conv_rhs=>rw [dif_neg (by omega)]
   by_cases hbr:m+3 < j.val+i.val
   · conv_lhs=>rw [dif_pos hbr]
     conv_rhs=>rw [dif_pos (by omega)]
   · conv_lhs=>rw [dif_neg hbr]
     conv_rhs=>rw [dif_neg (by omega)]
     by_cases hbl:m-3 ≤ j.val/\i.val ≤ 2/\(getFreeB bl i.val (j.val-(m-5))).isSome
     · have hnot_tr : ¬ (j.val ≤ 2/\m-3 ≤ i.val/\(getFreeB tr j.val (i.val-(m-5))).isSome):=by
         rintro ⟨hj2,hi3,hsome⟩
         cases hget1:getFreeB bl i.val (j.val-(m-5)) with
         | none=>rw [hget1] at hbl;simp at hbl
         | some y =>
           cases hget2:getFreeB tr j.val (i.val-(m-5)) with
           | none=>rw [hget2] at hsome;contradiction
           | some x=>have b1:=getFreeB_bounds hget1;have b2:=getFreeB_bounds hget2;omega
       have hbl':i.val ≤ 2/\m-3 ≤ j.val/\(getFreeB bl i.val (j.val-(m-5))).isSome :=
         ⟨hbl.2.1,hbl.1,hbl.2.2⟩
       conv_lhs=>rw [dif_neg hnot_tr,dif_pos hbl]
       conv_rhs=>rw [dif_pos hbl']
       dsimp
       have hlt:=((getFreeB bl i.val (j.val-(m-5))).get hbl.2.2).isLt
       omega
     · have hbl' : ¬ (i.val ≤ 2/\m-3 ≤ j.val/\(getFreeB bl i.val (j.val-(m-5))).isSome) :=
         fun h=>hbl ⟨h.2.1,h.1,h.2.2⟩
       conv_rhs=>rw [dif_neg hbl']
       by_cases htr:j.val ≤ 2/\m-3 ≤ i.val/\(getFreeB tr j.val (i.val-(m-5))).isSome
       · have htr':m-3 ≤ i.val/\j.val ≤ 2/\(getFreeB tr j.val (i.val-(m-5))).isSome :=
           ⟨htr.2.1,htr.1,htr.2.2⟩
         conv_lhs=>rw [dif_pos htr]
         conv_rhs=>rw [dif_pos htr']
       · have htr' : ¬ (m-3 ≤ i.val/\j.val ≤ 2/\(getFreeB tr j.val (i.val-(m-5))).isSome) :=
           fun h=>htr ⟨h.2.1,h.1,h.2.2⟩
         conv_lhs=>rw [dif_neg htr,dif_neg hbl]
         conv_rhs=>rw [dif_neg htr']
         split_ifs <;> first|rfl|omega
lemma Type0_bands {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType0 m v) :
   let b1:Fin 4:=⟨fDiag v (m-5),fDiag_lt4 v _⟩
   let b2:Fin 4:=⟨fDiag v (m-2),fDiag_lt4 v _⟩
   let b3:Fin 4:=⟨fDiag v (m+1),fDiag_lt4 v _⟩
   b1 ≠ b2/\b2 ≠ b3 /\
   (∀ i j,InDm m i j->m-5 ≤ i+j->i+j ≤ m-3->entM v i j=b1.val) /\
   (∀ i j,InDm m i j->m-2 ≤ i+j->i+j ≤ m->entM v i j=b2.val) /\
   (∀ i j,InDm m i j->m+1 ≤ i+j->i+j ≤ m+3->entM v i j=b3.val):=by
 intro b1 b2 b3
 have hp:=hv.2
 have hc1 : ∀ k,m-5 ≤ k->k ≤ m-3->fDiag v k=b1.val:=fun k hk1 hk2 =>
   fDiag_const_band hp (by omega) hk1 (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hc2 : ∀ k,m-2 ≤ k->k ≤ m->fDiag v k=b2.val:=fun k hk1 hk2 =>
   fDiag_const_band hp (by omega) hk1 (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hc3 : ∀ k,m+1 ≤ k->k ≤ m+3->fDiag v k=b3.val:=fun k hk1 hk2 =>
   fDiag_const_band hp (by omega) hk1 (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hne12:b1 ≠ b2:=by
   intro heq
   have h1:fDiag v (m-3)=b1.val:=hc1 (m-3) (by omega) (by omega)
   have h2:fDiag v (m-2)=b2.val:=rfl
   have hj:=fDiag_jump hp (k:=m-3) (by omega) (by omega) (by dsimp;omega)
   rw [show (m-3)+1=m-2 by omega,h1,h2] at hj
   exact hj (congrArg Fin.val heq)
 have hne23:b2 ≠ b3:=by
   intro heq
   have h1:fDiag v m=b2.val:=hc2 m (by omega) (by omega)
   have h2:fDiag v (m+1)=b3.val:=rfl
   have hj:=fDiag_jump hp (k:=m) (by omega) (by omega) (by dsimp;omega)
   rw [h1,h2] at hj
   exact hj (congrArg Fin.val heq)
 refine ⟨hne12,hne23,?_,?_,?_⟩
 · intro i j hid h1 h2;rw [diamond_diag hm hv.1 hid];exact hc1 (i+j) h1 h2
 · intro i j hid h1 h2;rw [diamond_diag hm hv.1 hid];exact hc2 (i+j) h1 h2
 · intro i j hid h1 h2;rw [diamond_diag hm hv.1 hid];exact hc3 (i+j) h1 h2
lemma Type0_forced_cells {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType0 m v) :
   let b1:Fin 4:=⟨fDiag v (m-5),fDiag_lt4 v _⟩
   let b3:Fin 4:=⟨fDiag v (m+1),fDiag_lt4 v _⟩
   entM v 0 (m-5)=b1.val/\entM v 0 (m-4)=b1.val /\
   entM v (m-5) 0=b1.val/\entM v (m-4) 0=b1.val /\
   entM v (m-1) 4=b3.val/\entM v (m-1) 3=b3.val /\
   entM v 4 (m-1)=b3.val/\entM v 3 (m-1)=b3.val:=by
 intro b1 b3
 let b2:Fin 4:=⟨fDiag v (m-2),fDiag_lt4 v _⟩
 have hb:=Type0_bands hm hv
 have hrow_of : ∀ {w:Grid m} (hw:IsType0 m w) (bw1 bw2 bw3:Fin 4),
     bw1 ≠ bw2->bw2 ≠ bw3 ->
     (∀ i j,InDm m i j->m-5 ≤ i+j->i+j ≤ m-3->entM w i j=bw1.val) ->
     (∀ i j,InDm m i j->m-2 ≤ i+j->i+j ≤ m->entM w i j=bw2.val) ->
     (∀ i j,InDm m i j->m+1 ≤ i+j->i+j ≤ m+3->entM w i j=bw3.val) ->
     entM w 0 (m-5)=bw1.val/\entM w 0 (m-4)=bw1.val:=by
   intro w hw bw1 bw2 bw3 h12 h23 hb1 hb2 hb3
   have hrect:GoodRect 4 6 (fun r c=>entM w r (m-7+c)):=by
     constructor
     · intro i j hi hj
       have hu:=hw.1.1.ups23 (by omega:i+1 < m) (by omega:(m-7+j)+2 < m)
       rw [ups_eq_one_iff_ups6];simpa only [cyc23,Nat.add_assoc] using hu
     · intro i j hi hj
       have hu:=hw.1.1.ups32 (by omega:i+2 < m) (by omega:(m-7+j)+1 < m)
       rw [ups_eq_one_iff_ups6];simpa only [cyc32,Nat.add_assoc] using hu
   have res:=Brow0_rect_shift bw1 bw2 bw3 h12 h23
     (g:=fun r c=>entM w r (m-7+c)) (fun _ _ _ _=>entM_lt4 w _ _) hrect
     (hb1 3 (m-7+1) dm_of (by omega) (by omega))
     (hb2 3 (m-7+2) dm_of (by omega) (by omega))
     (hb2 3 (m-7+3) dm_of (by omega) (by omega))
     (hb2 3 (m-7+4) dm_of (by omega) (by omega))
     (hb3 3 (m-7+5) dm_of (by omega) (by omega))
     (hb1 2 (m-7+1) dm_of (by omega) (by omega))
     (hb1 2 (m-7+2) dm_of (by omega) (by omega))
     (hb2 2 (m-7+3) dm_of (by omega) (by omega))
     (hb2 2 (m-7+4) dm_of (by omega) (by omega))
     (hb1 1 (m-7+1) dm_of (by omega) (by omega))
     (hb1 1 (m-7+2) dm_of (by omega) (by omega))
     (hb1 1 (m-7+3) dm_of (by omega) (by omega))
   have e2:m-7+2=m-5:=by omega
   have e3:m-7+3=m-4:=by omega
   rw [e2,e3] at res
   exact res
 have hv_row:=hrow_of hv b1 b2 b3 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
 have htv:=IsType0_trans_neg hm hv
 have htb1:(⟨fDiag (trans_neg v) (m-5),fDiag_lt4 _ _⟩:Fin 4)=⟨3-b1.val,by omega⟩:=by
   ext;exact fDiag_trans_neg hm hv.1 (by omega) (by omega)
 have htb2:(⟨fDiag (trans_neg v) (m-2),fDiag_lt4 _ _⟩:Fin 4)=⟨3-b2.val,by omega⟩:=by
   ext;exact fDiag_trans_neg hm hv.1 (by omega) (by omega)
 have htb3:(⟨fDiag (trans_neg v) (m+1),fDiag_lt4 _ _⟩:Fin 4)=⟨3-b3.val,by omega⟩:=by
   ext;exact fDiag_trans_neg hm hv.1 (by omega) (by omega)
 have htb:=Type0_bands hm htv
 have htv_row:=hrow_of htv _ _ _ htb.1 htb.2.1 htb.2.2.1 htb.2.2.2.1 htb.2.2.2.2
 rw [htb1] at htv_row
 have hbl_conv : ∀ {w:Grid m} {i j:ℕ} {bv:Fin 4},i < m->j < m ->
     entM (trans_neg w) j i=3-bv.val->entM w i j=bv.val:=by
   intro w i j bv hi hj h
   rw [entM_val _ hj hi] at h;rw [entM_val _ hi hj]
   dsimp only [trans_neg] at h
   have:=(w ⟨i,hi⟩ ⟨j,hj⟩).isLt
   omega
 have hbl1:=hbl_conv (by omega) (by omega) htv_row.1
 have hbl2:=hbl_conv (by omega) (by omega) htv_row.2
 have hrv:=IsType0_rot180 hm hv
 have hrb1:(⟨fDiag (rot180 v) (m-5),fDiag_lt4 _ _⟩:Fin 4)=b3:=by
   apply Fin.ext;dsimp only;rw [fDiag_rot180 hm hv.1 (by omega) (by omega)]
   exact fDiag_const_band hv.2 (by omega) (by omega) (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hrb2:(⟨fDiag (rot180 v) (m-2),fDiag_lt4 _ _⟩:Fin 4)=b2:=by
   apply Fin.ext;dsimp only;rw [fDiag_rot180 hm hv.1 (by omega) (by omega)]
   exact fDiag_const_band hv.2 (by omega) (by omega) (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hrb3:(⟨fDiag (rot180 v) (m+1),fDiag_lt4 _ _⟩:Fin 4)=b1:=by
   apply Fin.ext;dsimp only;rw [fDiag_rot180 hm hv.1 (by omega) (by omega)]
   exact fDiag_const_band hv.2 (by omega) (by omega) (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hrb:=Type0_bands hm hrv
 have hrv_row:=hrow_of hrv _ _ _ hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2
 rw [hrb1] at hrv_row
 have hrot_conv : ∀ {w:Grid m} {i j:ℕ} {bv:Fin 4},i < m->j < m ->
     entM (rot180 w) (m-1-i) (m-1-j)=bv.val->entM w i j=bv.val:=by
   intro w i j bv hi hj h
   rw [entM_val _ (by omega) (by omega)] at h;rw [entM_val _ hi hj]
   dsimp only [rot180] at h
   have ei:m-1-(m-1-i)=i:=by omega
   have ej:m-1-(m-1-j)=j:=by omega
   simpa only [ei,ej] using h
 have hbr1:=hrot_conv (w:=v) (i:=m-1) (j:=4) (by omega) (by omega) (by
   rw [show m-1-(m-1)=0 by omega,show m-1-4=m-5 by omega];exact hrv_row.1)
 have hbr2:=hrot_conv (w:=v) (i:=m-1) (j:=3) (by omega) (by omega) (by
   rw [show m-1-(m-1)=0 by omega,show m-1-3=m-4 by omega];exact hrv_row.2)
 have htrv:=IsType0_trans_neg hm hrv
 have htrb1:(⟨fDiag (trans_neg (rot180 v)) (m-5),fDiag_lt4 _ _⟩:Fin 4)=⟨3-b3.val,by omega⟩:=by
   apply Fin.ext;dsimp only;rw [fDiag_trans_neg hm hrv.1 (by omega) (by omega)]
   exact congrArg (3 - ·) (congrArg Fin.val hrb1)
 have htrb:=Type0_bands hm htrv
 have htrv_row:=hrow_of htrv _ _ _ htrb.1 htrb.2.1 htrb.2.2.1 htrb.2.2.2.1 htrb.2.2.2.2
 rw [htrb1] at htrv_row
 have hrbl1:=hbl_conv (w:=rot180 v) (i:=m-5) (j:=0) (by omega) (by omega) htrv_row.1
 have hrbl2:=hbl_conv (w:=rot180 v) (i:=m-4) (j:=0) (by omega) (by omega) htrv_row.2
 have hbr3:=hrot_conv (w:=v) (i:=4) (j:=m-1) (by omega) (by omega) (by
   rw [show m-1-4=m-5 by omega,show m-1-(m-1)=0 by omega];exact hrbl1)
 have hbr4:=hrot_conv (w:=v) (i:=3) (j:=m-1) (by omega) (by omega) (by
   rw [show m-1-3=m-4 by omega,show m-1-(m-1)=0 by omega];exact hrbl2)
 exact ⟨hv_row.1,hv_row.2,hbl1,hbl2,hbr1,hbr2,hbr3,hbr4⟩
lemma Type0_tl_isT {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType0 m v) :
   let b1:Fin 4:=⟨fDiag v (m-5),fDiag_lt4 v _⟩
   IsT (m-5) b1 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩):=by
 intro b1
 have hb:=Type0_bands hm hv
 have hf:=Type0_forced_cells hm hv
 have hcell : ∀ i' j',i'+j' ≤ m-3 -> ¬(i'=0/\j'=m-3) -> ¬(i'=m-3/\j'=0) ->
     extT (m-5) b1 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩) i' j'=entM v i' j':=by
   intro i' j' hs hn1 hn2
   by_cases hlt:i'+j' < m-5
   · rw [extT_in _ hlt,entM_val _ (by omega) (by omega)]
   · rw [extT_mid _ _ _ (by omega) (by omega)]
     by_cases hi0:i'=0
     · subst hi0
       have hjc:j'=m-5\/j'=m-4:=by omega
       rcases hjc with rfl|rfl <;> [exact hf.1.symm;exact hf.2.1.symm]
     · by_cases hj0:j'=0
       · subst hj0
         have hic:i'=m-5\/i'=m-4:=by omega
         rcases hic with rfl|rfl <;> [exact hf.2.2.1.symm;exact hf.2.2.2.1.symm]
       · exact (hb.2.2.1 i' j' dm_of
           (by omega) hs).symm
 intro i j hij
 have hcyc23:cyc23 (extT (m-5) b1 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)) i j =
     cyc23 (entM v) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
     exact hcell _ _ (by omega) (by omega) (by omega)
 have hcyc32:cyc32 (extT (m-5) b1 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)) i j =
     cyc32 (entM v) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
     exact hcell _ _ (by omega) (by omega) (by omega)
 rw [hcyc23,hcyc32]
 constructor
 · rw [ups_eq_one_iff_ups6];exact hv.1.1.ups23 (by omega:i+1 < m) (by omega:j+2 < m)
 · rw [ups_eq_one_iff_ups6];exact hv.1.1.ups32 (by omega:i+2 < m) (by omega:j+1 < m)
lemma Type0_tr_ok {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType0 m v) :
   let b1:Fin 4:=⟨fDiag v (m-5),fDiag_lt4 v _⟩
   let b2:Fin 4:=⟨fDiag v (m-2),fDiag_lt4 v _⟩
   let b3:Fin 4:=⟨fDiag v (m+1),fDiag_lt4 v _⟩
   let p:FreeB8:=(v ⟨2,by omega⟩ ⟨m-2,by omega⟩,v ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     v ⟨1,by omega⟩ ⟨m-3,by omega⟩,v ⟨1,by omega⟩ ⟨m-2,by omega⟩,v ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     v ⟨0,by omega⟩ ⟨m-3,by omega⟩,v ⟨0,by omega⟩ ⟨m-2,by omega⟩,v ⟨0,by omega⟩ ⟨m-1,by omega⟩)
   TRB_pred (b2-b1).val (b3-b1).val
     (p.1-b1).val (p.2.1-b1).val (p.2.2.1-b1).val (p.2.2.2.1-b1).val
     (p.2.2.2.2.1-b1).val (p.2.2.2.2.2.1-b1).val (p.2.2.2.2.2.2.1-b1).val
     (p.2.2.2.2.2.2.2-b1).val=true:=by
 intro b1 b2 b3 p
 have hb:=Type0_bands hm hv
 have hf:=Type0_forced_cells hm hv
 have hrect:GoodRect 5 5 (fun r c=>entM v r (m-5+c)):=by
   constructor
   · intro i j hi hj
     have hu:=hv.1.1.ups23 (by omega:i+1 < m) (by omega:(m-5+j)+2 < m)
     rw [ups_eq_one_iff_ups6];simpa only [cyc23,Nat.add_assoc] using hu
   · intro i j hi hj
     have hu:=hv.1.1.ups32 (by omega:i+2 < m) (by omega:(m-5+j)+1 < m)
     rw [ups_eq_one_iff_ups6];simpa only [cyc32,Nat.add_assoc] using hu
 refine TRB_to_pred b1 b2 b3 p (g:=fun r c=>entM v r (m-5+c))
   (fun _ _ _ _=>entM_lt4 v _ _) hrect ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · simpa only [Nat.add_zero] using hf.1
 · simpa only [show m-5+1=m-4 by omega] using hf.2.1
 · exact hb.2.2.1 1 (m-5+0) dm_of (by omega) (by omega)
 · exact hb.2.2.1 1 (m-5+1) dm_of (by omega) (by omega)
 · exact hb.2.2.1 2 (m-5+0) dm_of (by omega) (by omega)
 · exact hb.2.2.2.1 2 (m-5+1) dm_of (by omega) (by omega)
 · exact hb.2.2.2.1 2 (m-5+2) dm_of (by omega) (by omega)
 · exact hb.2.2.2.1 3 (m-5+1) dm_of (by omega) (by omega)
 · exact hb.2.2.2.1 3 (m-5+2) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2 3 (m-5+3) dm_of (by omega) (by omega)
 · simpa only [show m-5+4=m-1 by omega] using hf.2.2.2.2.2.2.2
 · exact hb.2.2.2.2 4 (m-5+2) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2 4 (m-5+3) dm_of (by omega) (by omega)
 · simpa only [show m-5+4=m-1 by omega] using hf.2.2.2.2.2.2.1
 all_goals (dsimp only [p];rw [entM_val v (by omega) (by omega)];congr 1;apply congrArg₂ v <;> apply Fin.ext <;> dsimp <;> try omega)
lemma glue0_goodM {m:ℕ} (hm:7 ≤ m) {b1 b2 b3:Fin 4} (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   (tl:TSet (m-5) b1) (tr:TRBSet b1 b2 b3)
   (bl:TRBSet ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩)
   (br:TSet (m-5) b3) :
   GoodM m (glue0 m b1 b2 b3 tl.1 tr.1 bl.1 br.1):=by
 let g:=glue0 m b1 b2 b3 tl.1 tr.1 bl.1 br.1
 have htr_rect:GoodRect 5 5 (fun r c=>entM g r (m-5+c)):=by
   refine TRB_of_pred b1 b2 b3 tr.1 tr.2
     (fun s hs=>bandVal0_ups b1 b2 b3 h12 h23 ⟨s,by omega⟩)
     (fun s hs=>bandVal0_ups b1 b2 b3 h12 h23 ⟨s,by omega⟩)
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   all_goals (rw [entM_glue0_tr_slice hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega)];rfl)
 have hbl_rect:GoodRect 5 5 (fun r c=>entM (trans_neg g) r (m-5+c)):=by
   let b1':Fin 4:=⟨3-b1.val,by omega⟩
   let b2':Fin 4:=⟨3-b2.val,by omega⟩
   let b3':Fin 4:=⟨3-b3.val,by omega⟩
   have h12':b1' ≠ b2':=fun h=>h12 (Fin.ext (by have:=congrArg Fin.val h;dsimp [b1',b2'] at this;omega))
   have h23':b2' ≠ b3':=fun h=>h23 (Fin.ext (by have:=congrArg Fin.val h;dsimp [b2',b3'] at this;omega))
   have htr_eq:trans_neg g=glue0 m b1' b2' b3' _ bl.1 tr.1 _ :=
     glue0_trans_neg hm b1 b2 b3 tl.1 tr.1 bl.1 br.1
   refine TRB_of_pred b1' b2' b3' bl.1 bl.2
     (fun s hs=>bandVal0_ups b1' b2' b3' h12' h23' ⟨s,by omega⟩)
     (fun s hs=>bandVal0_ups b1' b2' b3' h12' h23' ⟨s,by omega⟩)
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   all_goals (rw [htr_eq,entM_glue0_tr_slice hm _ _ _ _ bl.1 tr.1 _ (by omega) (by omega)];dsimp [getFreeB,bandVal0];rfl)
 have hcell_tl : ∀ i' j',i'+j' ≤ m-3 -> ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome) ->
     ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome) ->
     entM g i' j'=extT (m-5) b1 tl.1 i' j':=by
   intro i' j' hs hntr hnbl
   by_cases hlt:i'+j' < m-5
   · rw [entM_glue0_tl hm _ _ _ _ _ _ _ hlt,extT_in _ hlt]
   · rw [entM_glue0_band hm _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hntr hnbl,
         extT_mid _ _ _ (by omega) (by omega)]
     simp [bandVal0,show i'+j'-(m-5) ≤ 2 by omega]
 have hcell_br : ∀ i' j',m+1 ≤ i'+j'->i' < m->j' < m ->
     ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome) ->
     ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome) ->
     entM g i' j'=extT (m-5) b3 br.1 (m-1-i') (m-1-j'):=by
   intro i' j' hge hi hj hntr hnbl
   by_cases hgt:m+3 < i'+j'
   · rw [entM_glue0_br hm _ _ _ _ _ _ _ hi hj hgt,extT_in _ (by omega)]
   · rw [entM_glue0_band hm _ _ _ _ _ _ _ hi hj (by omega) (by omega) hntr hnbl,
         extT_mid _ _ _ (by omega) (by omega)]
     simp [bandVal0,show ¬(i'+j'-(m-5) ≤ 2) by omega,show ¬(i'+j'-(m-5) ≤ 5) by omega]
 constructor
 · intro i j hi hj
   by_cases hlt:i+j < m-5
   · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 -> ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome):=by
       rintro i' j' _ _ _ hj2 ⟨_,hj',_⟩;omega
     have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 -> ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome):=by
       rintro i' j' _ hi2 _ _ ⟨hi',_,_⟩;omega
     have hcyc:cyc23 (entM g) i j=cyc23 (extT (m-5) b1 tl.1) i j:=by
       ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
         exact hcell_tl _ _ (by omega) (hnot_tr _ _ (by omega) (by omega) (by omega) (by omega)) (hnot_bl _ _ (by omega) (by omega) (by omega) (by omega))
     rw [hcyc];exact (tl.2 i j hlt).1
   · by_cases hgt:m+1 ≤ i+j
     · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
           ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',_,_⟩;omega
       have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
           ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨_,hj',_⟩;omega
       have hb:=(br.2 (m-2-i) (m-3-j) (by omega)).1
       rw [ups_eq_one_iff_ups6] at hb ⊢
       simp only [cyc23] at hb ⊢
       have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+1:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+2:=by omega) :=
         hcell_br a b (by omega) (by omega) (by omega) (hnot_tr a b (by omega) (by omega) (by omega) (by omega)) (hnot_bl a b (by omega) (by omega) (by omega) (by omega))
       rw [hc (a:=i) (b:=j),hc (a:=i) (b:=(j+1)),hc (a:=i) (b:=(j+2)),hc (a:=(i+1)) (b:=(j+2)),hc (a:=(i+1)) (b:=(j+1)),hc (a:=(i+1)) (b:=j)]
       have e0:m-1-i=(m-2-i)+1:=by omega
       have e1:m-1-(i+1)=m-2-i:=by omega
       have f0:m-1-j=(m-3-j)+2:=by omega
       have f1:m-1-(j+1)=(m-3-j)+1:=by omega
       have f2:m-1-(j+2)=m-3-j:=by omega
       simp only [e0,e1,f0,f1,f2]
       rw [ups_rot180]
       exact hb
     · by_cases htr_b:i ≤ 2/\m-5 ≤ j
       · have hu:=htr_rect.ups23 (i:=i) (j:=j-(m-5)) (by omega) (by omega)
         have ej:m-5+(j-(m-5))=j:=by omega
         rw [ups_eq_one_iff_ups6];simpa only [cyc23,← Nat.add_assoc,ej] using hu
       · by_cases hbl_b:m-5 ≤ i/\j ≤ 2
         · have hu:=hbl_rect.ups32 (i:=j) (j:=i-(m-5)) (by omega) (by omega)
           have ht : ∀ a b,a < m->b < m->entM (trans_neg g) a b=3-entM g b a:=fun a b ha hb=>by
             rw [entM_val _ ha hb,entM_val _ hb ha];rfl
           have ei0:m-5+(i-(m-5))=i:=by omega
           have ei1:m-5+(i-(m-5)+1)=i+1:=by omega
           simp (disch:=omega) only [ei0,ei1,ht] at hu
           rw [ups_eq_one_iff_ups6];simp only [cyc23]
           rw [← ups_trans_neg _ _ _ _ _ _ (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _)]
           exact hu
         · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
               ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome):=by
             rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',_⟩;apply htr_b;exact ⟨by omega,by omega⟩
           have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
               ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome):=by
             rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',_⟩;apply hbl_b;exact ⟨by omega,by omega⟩
           have hsub : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
               entM (glue0 m b1 b2 b3 tl.1 tr.1 bl.1 br.1) i' j'=bandVal0 b1.val b2.val b3.val (i'+j'-(m-5)):=fun i' j' hi1 hi2 hj1 hj2 =>
             entM_glue0_band hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega)
               (hnot_tr i' j' hi1 hi2 hj1 hj2) (hnot_bl i' j' hi1 hi2 hj1 hj2)
           rw [ups_eq_one_iff_ups6]
           simp (disch:=omega) only [cyc23,hsub]
           have hs:i+j-(m-5) < 6:=by omega
           have hu:=bandVal0_ups b1 b2 b3 h12 h23 ⟨i+j-(m-5),hs⟩
           simpa only [show i+(j+1)-(m-5)=i+j-(m-5)+1 by omega,
                       show i+(j+2)-(m-5)=i+j-(m-5)+2 by omega,
                       show i+1+(j+2)-(m-5)=i+j-(m-5)+3 by omega,
                       show i+1+(j+1)-(m-5)=i+j-(m-5)+2 by omega,
                       show i+1+j-(m-5)=i+j-(m-5)+1 by omega] using hu
 · intro i j hi hj
   by_cases hlt:i+j < m-5
   · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 -> ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome):=by
       rintro i' j' _ _ _ hj2 ⟨_,hj',_⟩;omega
     have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 -> ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome):=by
       rintro i' j' _ hi2 _ _ ⟨hi',_,_⟩;omega
     have hcyc:cyc32 (entM g) i j=cyc32 (extT (m-5) b1 tl.1) i j:=by
       ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
         exact hcell_tl _ _ (by omega) (hnot_tr _ _ (by omega) (by omega) (by omega) (by omega)) (hnot_bl _ _ (by omega) (by omega) (by omega) (by omega))
     rw [hcyc];exact (tl.2 i j hlt).2
   · by_cases hgt:m+1 ≤ i+j
     · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
           ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',_,_⟩;omega
       have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
           ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨_,hj',_⟩;omega
       have hb:=(br.2 (m-3-i) (m-2-j) (by omega)).2
       rw [ups_eq_one_iff_ups6] at hb ⊢
       simp only [cyc32] at hb ⊢
       have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+2:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+1:=by omega) :=
         hcell_br a b (by omega) (by omega) (by omega) (hnot_tr a b (by omega) (by omega) (by omega) (by omega)) (hnot_bl a b (by omega) (by omega) (by omega) (by omega))
       rw [hc (a:=i) (b:=j),hc (a:=i) (b:=(j+1)),hc (a:=(i+1)) (b:=(j+1)),hc (a:=(i+2)) (b:=(j+1)),hc (a:=(i+2)) (b:=j),hc (a:=(i+1)) (b:=j)]
       have e0:m-1-i=(m-3-i)+2:=by omega
       have e1:m-1-(i+1)=(m-3-i)+1:=by omega
       have e2:m-1-(i+2)=m-3-i:=by omega
       have f0:m-1-j=(m-2-j)+1:=by omega
       have f1:m-1-(j+1)=m-2-j:=by omega
       simp only [e0,e1,e2,f0,f1]
       rw [ups_rot180]
       exact hb
     · by_cases htr_b:i ≤ 2/\m-5 ≤ j
       · have hu:=htr_rect.ups32 (i:=i) (j:=j-(m-5)) (by omega) (by omega)
         have ej:m-5+(j-(m-5))=j:=by omega
         rw [ups_eq_one_iff_ups6];simpa only [cyc32,← Nat.add_assoc,ej] using hu
       · by_cases hbl_b:m-5 ≤ i/\j ≤ 2
         · have hu:=hbl_rect.ups23 (i:=j) (j:=i-(m-5)) (by omega) (by omega)
           have ht : ∀ a b,a < m->b < m->entM (trans_neg g) a b=3-entM g b a:=fun a b ha hb=>by
             rw [entM_val _ ha hb,entM_val _ hb ha];rfl
           have ei0:m-5+(i-(m-5))=i:=by omega
           have ei1:m-5+(i-(m-5)+1)=i+1:=by omega
           have ei2:m-5+(i-(m-5)+2)=i+2:=by omega
           simp (disch:=omega) only [ei0,ei1,ei2,ht] at hu
           rw [ups_eq_one_iff_ups6];simp only [cyc32]
           rw [← ups_trans_neg _ _ _ _ _ _ (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _)]
           exact hu
         · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
               ¬ (i' ≤ 2/\m-3 ≤ j'/\(getFreeB tr.1 i' (j'-(m-5))).isSome):=by
             rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',_⟩;apply htr_b;exact ⟨by omega,by omega⟩
           have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
               ¬ (m-3 ≤ i'/\j' ≤ 2/\(getFreeB bl.1 j' (i'-(m-5))).isSome):=by
             rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',_⟩;apply hbl_b;exact ⟨by omega,by omega⟩
           have hsub : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
               entM (glue0 m b1 b2 b3 tl.1 tr.1 bl.1 br.1) i' j'=bandVal0 b1.val b2.val b3.val (i'+j'-(m-5)):=fun i' j' hi1 hi2 hj1 hj2 =>
             entM_glue0_band hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega)
               (hnot_tr i' j' hi1 hi2 hj1 hj2) (hnot_bl i' j' hi1 hi2 hj1 hj2)
           rw [ups_eq_one_iff_ups6]
           simp (disch:=omega) only [cyc32,hsub]
           have hs:i+j-(m-5) < 6:=by omega
           have hu:=bandVal0_ups b1 b2 b3 h12 h23 ⟨i+j-(m-5),hs⟩
           simpa only [show i+(j+1)-(m-5)=i+j-(m-5)+1 by omega,
                       show i+1+(j+1)-(m-5)=i+j-(m-5)+2 by omega,
                       show i+2+(j+1)-(m-5)=i+j-(m-5)+3 by omega,
                       show i+2+j-(m-5)=i+j-(m-5)+2 by omega,
                       show i+1+j-(m-5)=i+j-(m-5)+1 by omega] using hu
lemma glue0_isType0 {m:ℕ} (hm:7 ≤ m) {b1 b2 b3:Fin 4} (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   (tl:TSet (m-5) b1) (tr:TRBSet b1 b2 b3)
   (bl:TRBSet ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩)
   (br:TSet (m-5) b3) :
   IsType0 m (glue0 m b1 b2 b3 tl.1 tr.1 bl.1 br.1):=by
 let g:=glue0 m b1 b2 b3 tl.1 tr.1 bl.1 br.1
 have hgm:=glue0_goodM hm h12 h23 tl tr bl br
 have had:Good_AD m g:=by
   rcases goodM_dichotomy hm hgm with h|hmd
   · exact h
   · exfalso
     have hmd1:=hmd.2 2 (m-5) (by omega) (by omega) (by omega) (by omega)
     dsimp only [MD] at hmd1
     rw [show (2+1:ℕ)=3 by rfl,show m-5+1=m-4 by omega] at hmd1
     have hnot_tr1 : ¬ (2 ≤ 2/\m-3 ≤ m-5/\(getFreeB tr.1 2 (m-5-(m-5))).isSome):=by omega
     have hnot_bl1 : ¬ (m-3 ≤ 2/\m-5 ≤ 2/\(getFreeB bl.1 (m-5) (2-(m-5))).isSome):=by omega
     have hnot_tr2 : ¬ (3 ≤ 2/\m-3 ≤ m-4/\(getFreeB tr.1 3 (m-4-(m-5))).isSome):=by omega
     have hnot_bl2 : ¬ (m-3 ≤ 3/\m-4 ≤ 2/\(getFreeB bl.1 (m-4) (3-(m-5))).isSome):=by omega
     have hv1:=entM_glue0_band hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr1 hnot_bl1
     have hv2:=entM_glue0_band hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr2 hnot_bl2
     rw [hv1,hv2] at hmd1
     simp only [bandVal0,show 3+(m-4)-(m-5)=4 by omega,
                show 2+(m-5)-(m-5)=2 by omega] at hmd1
     exact h12 (Fin.ext hmd1.symm)
 refine ⟨had,?_⟩
 rcases fDiag_period3_diff hm had with ⟨p,hp,_⟩
 have hfd1:fDiag g (m-3)=b1.val:=by
   dsimp only [fDiag]
   have hnot_tr : ¬ ((m-3) / 2 ≤ 2/\m-3 ≤ (m-3)-(m-3) / 2 /\
       (getFreeB tr.1 ((m-3) / 2) ((m-3)-(m-3) / 2-(m-5))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeB tr.1 ((m-3) / 2) ((m-3)-(m-3) / 2-(m-5)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeB_bounds hget;omega
   have hnot_bl : ¬ (m-3 ≤ (m-3) / 2/\(m-3)-(m-3) / 2 ≤ 2 /\
       (getFreeB bl.1 ((m-3)-(m-3) / 2) ((m-3) / 2-(m-5))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeB bl.1 ((m-3)-(m-3) / 2) ((m-3) / 2-(m-5)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeB_bounds hget;omega
   rw [entM_glue0_band hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr hnot_bl]
   simp [bandVal0,show (m-3) / 2+(m-3-(m-3) / 2)-(m-5)=2 by omega]
 have hfd2:fDiag g (m-2)=b2.val:=by
   dsimp only [fDiag]
   have hnot_tr : ¬ ((m-2) / 2 ≤ 2/\m-3 ≤ (m-2)-(m-2) / 2 /\
       (getFreeB tr.1 ((m-2) / 2) ((m-2)-(m-2) / 2-(m-5))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeB tr.1 ((m-2) / 2) ((m-2)-(m-2) / 2-(m-5)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeB_bounds hget;omega
   have hnot_bl : ¬ (m-3 ≤ (m-2) / 2/\(m-2)-(m-2) / 2 ≤ 2 /\
       (getFreeB bl.1 ((m-2)-(m-2) / 2) ((m-2) / 2-(m-5))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeB bl.1 ((m-2)-(m-2) / 2) ((m-2) / 2-(m-5)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeB_bounds hget;omega
   rw [entM_glue0_band hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr hnot_bl]
   simp [bandVal0,show (m-2) / 2+(m-2-(m-2) / 2)-(m-5)=3 by omega]
 have hne:fDiag g (m-3) ≠ fDiag g ((m-3)+1):=by
   rw [show (m-3)+1=m-2 by omega,hfd1,hfd2];exact fun h=>h12 (Fin.ext h)
 have hp_eq:p.val=(m-6) % 3:=by
   have hmod:=(hp (m-3) (by omega) (by omega)).1 hne
   omega
 have hp':p=⟨(m-6) % 3,Nat.mod_lt _ (by decide)⟩:=Fin.ext hp_eq
 rwa [← hp']
lemma Type0_fiber_heq {m:ℕ} {b1 b1' b2 b2' b3 b3':Fin 4}
   (hb1:b1=b1') (hb2:b2=b2') (hb3:b3=b3')
   (tl:TSet (m-5) b1) (tl':TSet (m-5) b1')
   (tr:TRBSet b1 b2 b3) (tr':TRBSet b1' b2' b3')
   (bl:TRBSet ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩)
   (bl':TRBSet ⟨3-b1'.val,by omega⟩ ⟨3-b2'.val,by omega⟩ ⟨3-b3'.val,by omega⟩)
   (br:TSet (m-5) b3) (br':TSet (m-5) b3')
   (htl:tl.1=tl'.1) (htr:tr.1=tr'.1) (hbl:bl.1=bl'.1) (hbr:br.1=br'.1) :
   HEq (tl,tr,bl,br) (tl',tr',bl',br'):=by
 subst hb1;subst hb2;subst hb3
 exact heq_of_eq (Prod.ext (Subtype.ext htl) (Prod.ext (Subtype.ext htr) (Prod.ext (Subtype.ext hbl) (Subtype.ext hbr))))
lemma sub_d_eq (d a b:ℕ) (h:b ≤ a):(d+a)-(d+b)=a-b:=by omega
lemma add_sub_c (d a b:ℕ) (h:b ≤ a):(d+a)-b=d+(a-b):=by omega
lemma Type0_uncovered {m i j:ℕ} (hm:7 ≤ m) (hi:i < m) (hj:j < m)
   (tr0 bl0:FreeB8)
   (htl : ¬ i+j < m-5) (hbr : ¬ m+3 < i+j)
   (htr : ¬ (i ≤ 2/\m-3 ≤ j/\(getFreeB tr0 i (j-(m-5))).isSome))
   (hbl : ¬ (m-3 ≤ i/\j ≤ 2/\(getFreeB bl0 j (i-(m-5))).isSome))
   (hid : ¬ InDm m i j) :
   (i=0/\j=m-5)\/(i=0/\j=m-4) \/
   (i=m-5/\j=0)\/(i=m-4/\j=0) \/
   (i=m-1/\j=4)\/(i=m-1/\j=3) \/
   (i=4/\j=m-1)\/(i=3/\j=m-1):=by
 obtain ⟨d,rfl⟩ : ∃ d,m=d+7:=⟨m-7,by omega⟩
 rw [add_sub_c d 7 5 (by decide),add_sub_c d 7 3 (by decide)] at htr hbl
 have htl':d+2 ≤ i+j:=by clear hid htr hbl;omega
 have hbr':i+j ≤ d+10:=by clear hid htr hbl;omega
 clear htl hbr hm
 by_cases h1:i=0
 · subst h1
   have hjc:j=d+2\/j=d+3\/j=d+4\/j=d+5\/j=d+6:=by clear hid htr hbl;omega
   rcases hjc with rfl|rfl|rfl|rfl|rfl
   · exact Or.inl ⟨rfl,(add_sub_c d 7 5 (by decide)).symm⟩
   · exact Or.inr (Or.inl ⟨rfl,(add_sub_c d 7 4 (by decide)).symm⟩)
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 4 2 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 5 2 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 2 (by decide)];rfl
 by_cases h2:j=0
 · subst h2
   have hic:i=d+2\/i=d+3\/i=d+4\/i=d+5\/i=d+6:=by clear hid htr hbl;omega
   rcases hic with rfl|rfl|rfl|rfl|rfl
   · exact Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 5 (by decide)).symm,rfl⟩))
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 4 (by decide)).symm,rfl⟩)))
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 4 2 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 5 2 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 2 (by decide)];rfl
 by_cases h3:d+6 ≤ i
 · have hi_eq:i=d+6:=by clear hid htr hbl;omega
   subst hi_eq
   have hjc:j=1\/j=2\/j=3\/j=4:=by clear hid htr hbl;omega
   rcases hjc with rfl|rfl|rfl|rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 2 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 2 (by decide)];rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 1 (by decide)).symm,rfl⟩)))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 1 (by decide)).symm,rfl⟩))))
 by_cases h4:d+6 ≤ j
 · have hj_eq:j=d+6:=by clear hid htr hbl;omega
   subst hj_eq
   have hic:i=1\/i=2\/i=3\/i=4:=by clear hid htr hbl;omega
   rcases hic with rfl|rfl|rfl|rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 2 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 2 (by decide)];rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,(add_sub_c d 7 1 (by decide)).symm⟩))))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(add_sub_c d 7 1 (by decide)).symm⟩))))))
 by_cases h5:j+(d+2) < i
 · have hi_eq:i=d+4\/i=d+5:=by clear hid htr hbl;omega
   have hj_eq:j=1\/j=2:=by clear hid htr hbl;omega
   rcases hi_eq with rfl|rfl <;> rcases hj_eq with rfl|rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 4 2 (by decide)];rfl
   · clear hid htr hbl;omega
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 5 2 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 5 2 (by decide)];rfl
 by_cases h6:i+(d+2) < j
 · have hj_eq:j=d+4\/j=d+5:=by clear hid htr hbl;omega
   have hi_eq:i=1\/i=2:=by clear hid htr hbl;omega
   rcases hi_eq with rfl|rfl <;> rcases hj_eq with rfl|rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 4 2 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 5 2 (by decide)];rfl
   · clear hid htr hbl;omega
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 5 2 (by decide)];rfl
 exfalso;apply hid
 refine ⟨by clear hid htr hbl;omega,by clear hid htr hbl;omega,
         by clear hid htr hbl;omega,by clear hid htr hbl;omega,?_,?_⟩
 · rw [add_sub_c d 7 5 (by decide)];clear hid htr hbl;omega
 · rw [add_sub_c d 7 5 (by decide)];clear hid htr hbl;omega
noncomputable def Type0_equiv (m:ℕ) (hm:7 ≤ m) :
   { v:Grid m // IsType0 m v } ≃
     Σ b : { b:Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2 },
       TSet (m-5) b.1.1 × TRBSet b.1.1 b.1.2.1 b.1.2.2 ×
       TRBSet ⟨3-b.1.1.val,by omega⟩ ⟨3-b.1.2.1.val,by omega⟩ ⟨3-b.1.2.2.val,by omega⟩ ×
       TSet (m-5) b.1.2.2 where
 toFun v :=
   let b1:Fin 4:=⟨fDiag v.1 (m-5),fDiag_lt4 v.1 _⟩
   let b2:Fin 4:=⟨fDiag v.1 (m-2),fDiag_lt4 v.1 _⟩
   let b3:Fin 4:=⟨fDiag v.1 (m+1),fDiag_lt4 v.1 _⟩
   have hb:=Type0_bands hm v.2
   let tl:TSet (m-5) b1:=⟨fun z=>v.1 ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩,Type0_tl_isT hm v.2⟩
   let tr:TRBSet b1 b2 b3:=⟨(v.1 ⟨2,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨1,by omega⟩ ⟨m-3,by omega⟩,v.1 ⟨1,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨0,by omega⟩ ⟨m-3,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-1,by omega⟩),
     Type0_tr_ok hm v.2⟩
   let tv:=trans_neg v.1
   have htv:=IsType0_trans_neg hm v.2
   have htb1:(⟨fDiag tv (m-5),fDiag_lt4 tv _⟩:Fin 4)=⟨3-b1.val,by omega⟩ :=
     Fin.ext (fDiag_trans_neg hm v.2.1 (by omega) (by omega))
   have htb2:(⟨fDiag tv (m-2),fDiag_lt4 tv _⟩:Fin 4)=⟨3-b2.val,by omega⟩ :=
     Fin.ext (fDiag_trans_neg hm v.2.1 (by omega) (by omega))
   have htb3:(⟨fDiag tv (m+1),fDiag_lt4 tv _⟩:Fin 4)=⟨3-b3.val,by omega⟩ :=
     Fin.ext (fDiag_trans_neg hm v.2.1 (by omega) (by omega))
   let bl0:=Type0_tr_ok hm htv
   let bl:TRBSet ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩ :=
     ⟨(tv ⟨2,by omega⟩ ⟨m-2,by omega⟩,tv ⟨2,by omega⟩ ⟨m-1,by omega⟩,
       tv ⟨1,by omega⟩ ⟨m-3,by omega⟩,tv ⟨1,by omega⟩ ⟨m-2,by omega⟩,tv ⟨1,by omega⟩ ⟨m-1,by omega⟩,
       tv ⟨0,by omega⟩ ⟨m-3,by omega⟩,tv ⟨0,by omega⟩ ⟨m-2,by omega⟩,tv ⟨0,by omega⟩ ⟨m-1,by omega⟩),
      by rwa [← htb1,← htb2,← htb3]⟩
   let rv:=rot180 v.1
   have hrv:=IsType0_rot180 hm v.2
   have hrb1:(⟨fDiag rv (m-5),fDiag_lt4 rv _⟩:Fin 4)=b3:=by
     apply Fin.ext;dsimp only [rv];rw [fDiag_rot180 hm v.2.1 (by omega) (by omega)]
     exact fDiag_const_band v.2.2 (by omega) (by omega) (by omega) (fun t ht1 ht2=>by dsimp;omega)
   let br:TSet (m-5) b3 :=
     ⟨fun z=>rv ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩,by
       rw [← hrb1];exact Type0_tl_isT hm hrv⟩
   ⟨⟨(b1,b2,b3),hb.1,hb.2.1⟩,tl,tr,bl,br⟩
 invFun s :=
   ⟨glue0 m s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.2.1.1 s.2.2.1.1 s.2.2.2.1.1 s.2.2.2.2.1,
    glue0_isType0 hm s.1.2.1 s.1.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2⟩
 left_inv v:=by
   ext i j
   have hb:=Type0_bands hm v.2
   have hf:=Type0_forced_cells hm v.2
   have hlt1:i.val < m:=i.isLt
   have hlt2:j.val < m:=j.isLt
   let tr0:FreeB8:=(v.1 ⟨2,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨1,by omega⟩ ⟨m-3,by omega⟩,v.1 ⟨1,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨0,by omega⟩ ⟨m-3,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-1,by omega⟩)
   let tv0:=trans_neg v.1
   let bl0:FreeB8:=(tv0 ⟨2,by omega⟩ ⟨m-2,by omega⟩,tv0 ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     tv0 ⟨1,by omega⟩ ⟨m-3,by omega⟩,tv0 ⟨1,by omega⟩ ⟨m-2,by omega⟩,tv0 ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     tv0 ⟨0,by omega⟩ ⟨m-3,by omega⟩,tv0 ⟨0,by omega⟩ ⟨m-2,by omega⟩,tv0 ⟨0,by omega⟩ ⟨m-1,by omega⟩)
   dsimp only [glue0]
   by_cases htl:i.val+j.val < m-5
   · rw [dif_pos htl]
   · rw [dif_neg htl]
     by_cases hbr:m+3 < i.val+j.val
     · rw [dif_pos hbr];dsimp [rot180]
       have ei:m-1-(m-1-i.val)=i.val:=by omega
       have ej:m-1-(m-1-j.val)=j.val:=by omega
       simp [ei,ej]
     · rw [dif_neg hbr]
       by_cases htr:i.val ≤ 2/\m-3 ≤ j.val/\(getFreeB tr0 i.val (j.val-(m-5))).isSome
       · rw [dif_pos htr]
         rcases htr with ⟨hi2,hj3,hsome⟩
         have hc:i.val=0\/i.val=1\/i.val=2:=by omega
         have hd:j.val-(m-5)=2\/j.val-(m-5)=3\/j.val-(m-5)=4:=by omega
         rcases hc with hi0|hi0|hi0 <;> rcases hd with hj0|hj0|hj0 <;>
           simp [hi0,hj0,getFreeB,tr0] at hsome ⊢
         all_goals (first|rfl|exact congrArg Fin.val (congrArg₂ v.1 (Fin.ext (by dsimp;try omega)) (Fin.ext (by dsimp;try omega))))
       · rw [dif_neg htr]
         by_cases hbl:m-3 ≤ i.val/\j.val ≤ 2/\(getFreeB bl0 j.val (i.val-(m-5))).isSome
         · rw [dif_pos hbl]
           rcases hbl with ⟨hi3,hj2,hsome⟩
           have hc:j.val=0\/j.val=1\/j.val=2:=by omega
           have hd:i.val-(m-5)=2\/i.val-(m-5)=3\/i.val-(m-5)=4:=by omega
           rcases hc with hj0|hj0|hj0 <;> rcases hd with hi0|hi0|hi0 <;>
             simp [hi0,hj0,getFreeB,bl0,tv0,trans_neg] at hsome ⊢
           all_goals { rw [show ∀ x:Fin 4,3-(3-x.val)=x.val from fun x=>by have:=x.isLt;omega];exact congrArg Fin.val (congrArg₂ v.1 (Fin.ext (by dsimp;try omega)) (Fin.ext (by dsimp;try omega))) }
         · rw [dif_neg hbl]
           by_cases hid:InDm m i.val j.val
           · rw [← entM_val v.1 hlt1 hlt2]
             split_ifs with hs1 hs2
             · exact (hb.2.2.1 i.val j.val hid (by omega) hs1).symm
             · exact (hb.2.2.2.1 i.val j.val hid (by omega) hs2).symm
             · exact (hb.2.2.2.2 i.val j.val hid (by omega) (by omega)).symm
           · have hunc:=Type0_uncovered hm hlt1 hlt2 tr0 bl0 htl hbr htr hbl hid
             rcases hunc with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.1];split_ifs <;> [rfl;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.1];split_ifs <;> [rfl;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.1];split_ifs <;> [rfl;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.1];split_ifs <;> [rfl;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.1];split_ifs <;> [omega;omega;rfl]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.1];split_ifs <;> [omega;omega;rfl]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.2.1];split_ifs <;> [omega;omega;rfl]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.2.2];split_ifs <;> [omega;omega;rfl]
 right_inv s:=by
   rcases s with ⟨⟨⟨b1,b2,b3⟩,h12,h23⟩,tl,tr,bl,br⟩
   let g:=glue0 m b1 b2 b3 tl.1 tr.1 bl.1 br.1
   have hb_eq : ∀ k s,m-5 ≤ k->k ≤ m+3->s=k-(m-5) ->
       (⟨fDiag g k,fDiag_lt4 g _⟩:Fin 4) =
         if s ≤ 2 then b1 else if s ≤ 5 then b2 else b3:=by
     intro k s hk1 hk2 hs
     dsimp only [fDiag]
     have hnot_tr : ¬ (k / 2 ≤ 2/\m-3 ≤ k-k / 2/\(getFreeB tr.1 (k / 2) (k-k / 2-(m-5))).isSome):=by
       rintro ⟨h1,h2,hsome⟩
       cases hget:getFreeB tr.1 (k / 2) (k-k / 2-(m-5)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeB_bounds hget;omega
     have hnot_bl : ¬ (m-3 ≤ k / 2/\k-k / 2 ≤ 2/\(getFreeB bl.1 (k-k / 2) (k / 2-(m-5))).isSome):=by
       rintro ⟨h1,h2,hsome⟩
       cases hget:getFreeB bl.1 (k-k / 2) (k / 2-(m-5)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeB_bounds hget;omega
     apply Fin.ext
     change entM g (k / 2) (k-k / 2)=_
     rw [entM_glue0_band hm b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr hnot_bl]
     dsimp [bandVal0]
     have hs_eq:k / 2+(k-k / 2)-(m-5)=s:=by omega
     rw [hs_eq]
     split_ifs <;> rfl
   have hb1_eq:=hb_eq (m-5) 0 (by omega) (by omega) (by omega)
   have hb2_eq:=hb_eq (m-2) 3 (by omega) (by omega) (by omega)
   have hb3_eq:=hb_eq (m+1) 6 (by omega) (by omega) (by omega)
   simp only [Nat.zero_le,↓reduceIte,show ¬(3 ≤ 2) by omega,show (3 ≤ 5) by omega,
              show ¬(6 ≤ 2) by omega,show ¬(6 ≤ 5) by omega] at hb1_eq hb2_eq hb3_eq
   have hp_eq:(⟨(⟨fDiag g (m-5),fDiag_lt4 g _⟩,⟨fDiag g (m-2),fDiag_lt4 g _⟩,⟨fDiag g (m+1),fDiag_lt4 g _⟩),
       (Type0_bands hm (glue0_isType0 hm h12 h23 tl tr bl br)).1,
       (Type0_bands hm (glue0_isType0 hm h12 h23 tl tr bl br)).2.1⟩ :
       { b:Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2 }) =
       ⟨(b1,b2,b3),h12,h23⟩ :=
     Subtype.ext (Prod.ext hb1_eq (Prod.ext hb2_eq hb3_eq))
   have htl_eq:(fun z:Tri (m-5)=>g ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)=tl.1:=by
     ext z;dsimp only [g,glue0];rw [dif_pos z.2]
   have htr_eq:(g ⟨2,by omega⟩ ⟨m-2,by omega⟩,g ⟨2,by omega⟩ ⟨m-1,by omega⟩,
       g ⟨1,by omega⟩ ⟨m-3,by omega⟩,g ⟨1,by omega⟩ ⟨m-2,by omega⟩,g ⟨1,by omega⟩ ⟨m-1,by omega⟩,
       g ⟨0,by omega⟩ ⟨m-3,by omega⟩,g ⟨0,by omega⟩ ⟨m-2,by omega⟩,g ⟨0,by omega⟩ ⟨m-1,by omega⟩)=tr.1:=by
     rcases tr with ⟨⟨t0,t1,t2,t3,t4,t5,t6,t7⟩,_⟩
     have hval : ∀ (r c:ℕ) (hr:r < 5) (hc:c < 5),g ⟨r,by omega⟩ ⟨m-5+c,by omega⟩ =
         ((match getFreeB (t0,t1,t2,t3,t4,t5,t6,t7) r c with
           | some x=>x
           | none=>⟨bandVal0 b1.val b2.val b3.val (r+c),by dsimp [bandVal0];split_ifs <;> simp⟩)):=by
       intro r c hr hc
       apply Fin.ext
       rw [← entM_val g (by omega) (by omega),entM_glue0_tr_slice hm b1 b2 b3 tl.1 (t0,t1,t2,t3,t4,t5,t6,t7) bl.1 br.1 hr hc]
       cases getFreeB (t0,t1,t2,t3,t4,t5,t6,t7) r c <;> rfl
     have e2:m-2=m-5+3:=by omega
     have e1:m-1=m-5+4:=by omega
     have e3:m-3=m-5+2:=by omega
     simp only [Prod.mk.injEq]
     refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
     · convert hval 2 3 (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 2 4 (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 1 2 (by omega) (by omega) using 2 <;> first|exact Fin.ext e3|rfl
     · convert hval 1 3 (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 1 4 (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 0 2 (by omega) (by omega) using 2 <;> first|exact Fin.ext e3|rfl
     · convert hval 0 3 (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 0 4 (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
   have hbl_eq:(trans_neg g ⟨2,by omega⟩ ⟨m-2,by omega⟩,trans_neg g ⟨2,by omega⟩ ⟨m-1,by omega⟩,
       trans_neg g ⟨1,by omega⟩ ⟨m-3,by omega⟩,trans_neg g ⟨1,by omega⟩ ⟨m-2,by omega⟩,trans_neg g ⟨1,by omega⟩ ⟨m-1,by omega⟩,
       trans_neg g ⟨0,by omega⟩ ⟨m-3,by omega⟩,trans_neg g ⟨0,by omega⟩ ⟨m-2,by omega⟩,trans_neg g ⟨0,by omega⟩ ⟨m-1,by omega⟩)=bl.1:=by
     rcases bl with ⟨⟨t0,t1,t2,t3,t4,t5,t6,t7⟩,_⟩
     have htg:=glue0_trans_neg hm b1 b2 b3 tl.1 tr.1 (t0,t1,t2,t3,t4,t5,t6,t7) br.1
     have hval : ∀ (r c:ℕ) (hr:r < 5) (hc:c < 5),trans_neg g ⟨r,by omega⟩ ⟨m-5+c,by omega⟩ =
         ((match getFreeB (t0,t1,t2,t3,t4,t5,t6,t7) r c with
           | some x=>x
           | none=>⟨bandVal0 (3-b1.val) (3-b2.val) (3-b3.val) (r+c),by dsimp [bandVal0];split_ifs <;> omega⟩)):=by
       intro r c hr hc
       apply Fin.ext
       rw [← entM_val (trans_neg g) (by omega) (by omega),htg,
           entM_glue0_tr_slice hm _ _ _ _ (t0,t1,t2,t3,t4,t5,t6,t7) tr.1 _ hr hc]
       cases getFreeB (t0,t1,t2,t3,t4,t5,t6,t7) r c <;> rfl
     have e2:m-2=m-5+3:=by omega
     have e1:m-1=m-5+4:=by omega
     have e3:m-3=m-5+2:=by omega
     simp only [Prod.mk.injEq]
     refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
     · convert hval 2 3 (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 2 4 (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 1 2 (by omega) (by omega) using 2 <;> first|exact Fin.ext e3|rfl
     · convert hval 1 3 (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 1 4 (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 0 2 (by omega) (by omega) using 2 <;> first|exact Fin.ext e3|rfl
     · convert hval 0 3 (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 0 4 (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
   have hbr_eq:(fun z:Tri (m-5)=>rot180 g ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)=br.1:=by
     ext z;dsimp only [rot180,g,glue0]
     have hz:=z.2
     rw [dif_neg (by omega),dif_pos (by omega)]
     apply congrArg (fun x=>(br.1 x).val)
     apply Subtype.ext
     apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
   exact Sigma.ext hp_eq (Type0_fiber_heq hb1_eq hb2_eq hb3_eq _ _ _ _ _ _ _ _ htl_eq htr_eq hbl_eq hbr_eq)
def getFreeA (p:FreeA10) (r c:ℕ):Option (Fin 4) :=
 match r,c with
 | 4,5=>some p.1
 | 3,5=>some p.2.1
 | 2,4=>some p.2.2.1
 | 2,5=>some p.2.2.2.1
 | 1,4=>some p.2.2.2.2.1
 | 1,5=>some p.2.2.2.2.2.1
 | 0,2=>some p.2.2.2.2.2.2.1
 | 0,3=>some p.2.2.2.2.2.2.2.1
 | 0,4=>some p.2.2.2.2.2.2.2.2.1
 | 0,5=>some p.2.2.2.2.2.2.2.2.2
 | _,_=>none
lemma getFreeA_bounds {p:FreeA10} {r c:ℕ} {x:Fin 4} (h:getFreeA p r c=some x) :
   r ≤ 4/\2 ≤ c/\c ≤ 5/\c ≥ r+1:=by
 rcases r with _|_|_|_|_|r <;> rcases c with _|_|_|_|_|_|c <;>
   simp [getFreeA] at h <;> omega
def glue1 (m:ℕ) (b0 b1 b2 b3:Fin 4) (tl:Tri (m-6)->Fin 4)
   (tr bl:FreeA10) (br:Tri (m-7)->Fin 4):Grid m:=fun i j =>
 if htl:i.val+j.val < m-6 then
   tl ⟨(⟨i.val,by omega⟩,⟨j.val,by omega⟩),htl⟩
 else if hbr:m+5 < i.val+j.val then
   br ⟨(⟨m-1-i.val,by omega⟩,⟨m-1-j.val,by omega⟩),by dsimp;omega⟩
 else if htr:i.val ≤ 4/\m-4 ≤ j.val/\(getFreeA tr i.val (j.val-(m-6))).isSome then
   (getFreeA tr i.val (j.val-(m-6))).get htr.2.2
 else if hbl:m-4 ≤ i.val/\j.val ≤ 4/\(getFreeA bl j.val (i.val-(m-6))).isSome then
   ⟨3-((getFreeA bl j.val (i.val-(m-6))).get hbl.2.2).val,by omega⟩
 else if i.val+j.val ≤ m-4 then b0
 else if i.val+j.val ≤ m-1 then b1
 else if i.val+j.val ≤ m+2 then b2
 else b3
lemma entM_glue1_tl {m:ℕ} (hm:7 ≤ m) (b0 b1 b2 b3:Fin 4) (tl:Tri (m-6)->Fin 4)
   (tr bl:FreeA10) (br:Tri (m-7)->Fin 4) {i j:ℕ} (hlt:i+j < m-6) :
   entM (glue1 m b0 b1 b2 b3 tl tr bl br) i j =
     (tl ⟨(⟨i,by omega⟩,⟨j,by omega⟩),hlt⟩).val:=by
 rw [entM_val _ (by omega) (by omega)]
 dsimp only [glue1]
 rw [dif_pos hlt]
lemma entM_glue1_br {m:ℕ} (hm:7 ≤ m) (b0 b1 b2 b3:Fin 4) (tl:Tri (m-6)->Fin 4)
   (tr bl:FreeA10) (br:Tri (m-7)->Fin 4) {i j:ℕ} (hi:i < m) (hj:j < m)
   (hgt:m+5 < i+j) :
   entM (glue1 m b0 b1 b2 b3 tl tr bl br) i j =
     (br ⟨(⟨m-1-i,by omega⟩,⟨m-1-j,by omega⟩),by dsimp;omega⟩).val:=by
 rw [entM_val _ hi hj]
 dsimp only [glue1]
 rw [dif_neg (by omega),dif_pos hgt]
lemma entM_glue1_band {m:ℕ} (_hm:7 ≤ m) (b0 b1 b2 b3:Fin 4) (tl:Tri (m-6)->Fin 4)
   (tr bl:FreeA10) (br:Tri (m-7)->Fin 4) {i j:ℕ} (hi:i < m) (hj:j < m)
   (h1:m-6 ≤ i+j) (h2:i+j ≤ m+5)
   (hnot_tr : ¬ (i ≤ 4/\m-4 ≤ j/\(getFreeA tr i (j-(m-6))).isSome))
   (hnot_bl : ¬ (m-4 ≤ i/\j ≤ 4/\(getFreeA bl j (i-(m-6))).isSome)) :
   entM (glue1 m b0 b1 b2 b3 tl tr bl br) i j =
     bandVal1 b0.val b1.val b2.val b3.val (i+j-(m-6)):=by
 rw [entM_val _ hi hj]
 dsimp only [glue1,bandVal1]
 rw [dif_neg (by omega),dif_neg (by omega),dif_neg hnot_tr,dif_neg hnot_bl]
 split_ifs <;> first|rfl|omega
lemma entM_glue1_tr_slice {m:ℕ} (_hm:7 ≤ m) (b0 b1 b2 b3:Fin 4) (tl:Tri (m-6)->Fin 4)
   (tr bl:FreeA10) (br:Tri (m-7)->Fin 4) {r c:ℕ} (hr:r < 7) (hc:c < 6)
   (hno_bl : ¬ (m-4 ≤ r/\m-6+c ≤ 4/\(getFreeA bl (m-6+c) (r-(m-6))).isSome)) :
   entM (glue1 m b0 b1 b2 b3 tl tr bl br) r (m-6+c) =
     match getFreeA tr r c with
     | some x=>x.val
     | none=>bandVal1 b0.val b1.val b2.val b3.val (r+c):=by
 have hi:r < m:=by omega
 have hj:m-6+c < m:=by omega
 rw [entM_val _ hi hj]
 dsimp only [glue1]
 rw [dif_neg (by omega),dif_neg (by omega)]
 have ec:m-6+c-(m-6)=c:=by omega
 cases hget:getFreeA tr r c with
 | some x =>
   have hbd:=getFreeA_bounds hget
   have htr:r ≤ 4/\m-4 ≤ m-6+c/\(getFreeA tr r (m-6+c-(m-6))).isSome:=by
     refine ⟨hbd.1,by omega,?_⟩
     rw [ec,hget];rfl
   rw [dif_pos htr]
   simp [ec,hget]
 | none =>
   have hnot_tr : ¬ (r ≤ 4/\m-4 ≤ m-6+c/\(getFreeA tr r (m-6+c-(m-6))).isSome):=by
     rintro ⟨_,_,hsome⟩
     rw [ec,hget] at hsome
     contradiction
   rw [dif_neg hnot_tr,dif_neg hno_bl]
   dsimp only [bandVal1]
   split_ifs <;> first|rfl|omega
lemma glue1_trans_neg {m:ℕ} (_hm:7 ≤ m) (b0 b1 b2 b3:Fin 4) (tl:Tri (m-6)->Fin 4)
   (tr bl:FreeA10) (br:Tri (m-7)->Fin 4) :
   trans_neg (glue1 m b0 b1 b2 b3 tl tr bl br) =
     glue1 m ⟨3-b0.val,by omega⟩ ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩
       (fun z=>⟨3-(tl ⟨(z.1.2,z.1.1),by dsimp;have:=z.2;omega⟩).val,by omega⟩)
       bl tr
       (fun z=>⟨3-(br ⟨(z.1.2,z.1.1),by dsimp;have:=z.2;omega⟩).val,by omega⟩):=by
 ext i j
 dsimp only [trans_neg,glue1]
 by_cases htl:j.val+i.val < m-6
 · conv_lhs=>rw [dif_pos htl]
   conv_rhs=>rw [dif_pos (by omega)]
 · conv_lhs=>rw [dif_neg htl]
   conv_rhs=>rw [dif_neg (by omega)]
   by_cases hbr:m+5 < j.val+i.val
   · conv_lhs=>rw [dif_pos hbr]
     conv_rhs=>rw [dif_pos (by omega)]
   · conv_lhs=>rw [dif_neg hbr]
     conv_rhs=>rw [dif_neg (by omega)]
     by_cases hbl:m-4 ≤ j.val/\i.val ≤ 4/\(getFreeA bl i.val (j.val-(m-6))).isSome
     · have hnot_tr : ¬ (j.val ≤ 4/\m-4 ≤ i.val/\(getFreeA tr j.val (i.val-(m-6))).isSome):=by
         rintro ⟨hj4,hi4,hsome⟩
         cases hget1:getFreeA bl i.val (j.val-(m-6)) with
         | none=>rw [hget1] at hbl;simp at hbl
         | some y =>
           cases hget2:getFreeA tr j.val (i.val-(m-6)) with
           | none=>rw [hget2] at hsome;contradiction
           | some x =>
             have b1:=getFreeA_bounds hget1
             have b2:=getFreeA_bounds hget2
             omega
       have hbl':i.val ≤ 4/\m-4 ≤ j.val/\(getFreeA bl i.val (j.val-(m-6))).isSome :=
         ⟨hbl.2.1,hbl.1,hbl.2.2⟩
       conv_lhs=>rw [dif_neg hnot_tr,dif_pos hbl]
       conv_rhs=>rw [dif_pos hbl']
       dsimp
       have hlt:=((getFreeA bl i.val (j.val-(m-6))).get hbl.2.2).isLt
       omega
     · have hbl' : ¬ (i.val ≤ 4/\m-4 ≤ j.val/\(getFreeA bl i.val (j.val-(m-6))).isSome) :=
         fun h=>hbl ⟨h.2.1,h.1,h.2.2⟩
       conv_rhs=>rw [dif_neg hbl']
       by_cases htr:j.val ≤ 4/\m-4 ≤ i.val/\(getFreeA tr j.val (i.val-(m-6))).isSome
       · have htr':m-4 ≤ i.val/\j.val ≤ 4/\(getFreeA tr j.val (i.val-(m-6))).isSome :=
           ⟨htr.2.1,htr.1,htr.2.2⟩
         conv_lhs=>rw [dif_pos htr]
         conv_rhs=>rw [dif_pos htr']
       · have htr' : ¬ (m-4 ≤ i.val/\j.val ≤ 4/\(getFreeA tr j.val (i.val-(m-6))).isSome) :=
           fun h=>htr ⟨h.2.1,h.1,h.2.2⟩
         conv_lhs=>rw [dif_neg htr,dif_neg hbl]
         conv_rhs=>rw [dif_neg htr']
         split_ifs <;> first|rfl|omega
lemma Type1_bands {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType1 m v) :
   let b0:Fin 4:=⟨fDiag v (m-4),fDiag_lt4 v _⟩
   let b1:Fin 4:=⟨fDiag v (m-3),fDiag_lt4 v _⟩
   let b2:Fin 4:=⟨fDiag v m,fDiag_lt4 v _⟩
   let b3:Fin 4:=⟨fDiag v (m+3),fDiag_lt4 v _⟩
   b0 ≠ b1/\b1 ≠ b2/\b2 ≠ b3 /\
   (∀ i j,InDm m i j->m-6 ≤ i+j->i+j ≤ m-4->entM v i j=b0.val) /\
   (∀ i j,InDm m i j->m-3 ≤ i+j->i+j ≤ m-1->entM v i j=b1.val) /\
   (∀ i j,InDm m i j->m ≤ i+j->i+j ≤ m+2->entM v i j=b2.val) /\
   (∀ i j,InDm m i j->m+3 ≤ i+j->i+j ≤ m+5->entM v i j=b3.val):=by
 intro b0 b1 b2 b3
 have hp:=hv.2
 have hc0 : ∀ k,2 ≤ k->m-6 ≤ k->k ≤ m-4->fDiag v k=b0.val:=fun k hk2 hk1 hk3 =>
   (fDiag_const_band hp hk2 hk3 (by omega) (fun t ht1 ht2=>by dsimp;omega)).symm
 have hc1 : ∀ k,m-3 ≤ k->k ≤ m-1->fDiag v k=b1.val:=fun k hk1 hk2 =>
   fDiag_const_band hp (by omega) hk1 (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hc2 : ∀ k,m ≤ k->k ≤ m+2->fDiag v k=b2.val:=fun k hk1 hk2 =>
   fDiag_const_band hp (by omega) hk1 (by omega) (fun t ht1 ht2=>by dsimp;omega)
 have hc3 : ∀ k,m+3 ≤ k->k ≤ m+5->k+4 ≤ 2 * m->fDiag v k=b3.val:=fun k hk1 hk2 hk3 =>
   fDiag_const_band hp (by omega) hk1 hk3 (fun t ht1 ht2=>by dsimp;omega)
 have hne01:b0 ≠ b1:=by
   intro heq
   have hj:=fDiag_jump hp (k:=m-4) (by omega) (by omega) (by dsimp;omega)
   rw [show (m-4)+1=m-3 by omega] at hj
   exact hj (congrArg Fin.val heq)
 have hne12:b1 ≠ b2:=by
   intro heq
   have h1:fDiag v (m-1)=b1.val:=hc1 (m-1) (by omega) (by omega)
   have h2:fDiag v m=b2.val:=rfl
   have hj:=fDiag_jump hp (k:=m-1) (by omega) (by omega) (by dsimp;omega)
   rw [show (m-1)+1=m by omega,h1,h2] at hj
   exact hj (congrArg Fin.val heq)
 have hne23:b2 ≠ b3:=by
   intro heq
   have h1:fDiag v (m+2)=b2.val:=hc2 (m+2) (by omega) (by omega)
   have h2:fDiag v (m+3)=b3.val:=rfl
   have hj:=fDiag_jump hp (k:=m+2) (by omega) (by omega) (by dsimp;omega)
   rw [h1,h2] at hj
   exact hj (congrArg Fin.val heq)
 refine ⟨hne01,hne12,hne23,?_,?_,?_,?_⟩
 · intro i j hid h1 h2;rw [diamond_diag hm hv.1 hid]
   have hge2:2 ≤ i+j:=by rcases hid with ⟨hi1,_,hj1,_,_,_⟩;omega
   exact hc0 (i+j) hge2 h1 h2
 · intro i j hid h1 h2;rw [diamond_diag hm hv.1 hid];exact hc1 (i+j) h1 h2
 · intro i j hid h1 h2;rw [diamond_diag hm hv.1 hid];exact hc2 (i+j) h1 h2
 · intro i j hid h1 h2;rw [diamond_diag hm hv.1 hid]
   have hle:i+j+4 ≤ 2 * m:=by rcases hid with ⟨_,hi2,_,hj2,_,_⟩;omega
   exact hc3 (i+j) h1 h2 hle
lemma Type1_forced_cells {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType1 m v) :
   let b0:Fin 4:=⟨fDiag v (m-4),fDiag_lt4 v _⟩
   let b1:Fin 4:=⟨fDiag v (m-3),fDiag_lt4 v _⟩
   let b3:Fin 4:=⟨fDiag v (m+3),fDiag_lt4 v _⟩
   entM v 0 (m-6)=b0.val/\entM v 0 (m-5)=b0.val/\entM v 1 (m-3)=b1.val /\
   entM v (m-6) 0=b0.val/\entM v (m-5) 0=b0.val/\entM v (m-3) 1=b1.val /\
   entM v 5 (m-1)=b3.val/\entM v 6 (m-1)=b3.val /\
   entM v (m-1) 5=b3.val/\entM v (m-1) 6=b3.val /\
   (m=7->entM v 6 5=b3.val/\entM v 5 6=b3.val):=by
 intro b0 b1 b3
 let b2:Fin 4:=⟨fDiag v m,fDiag_lt4 v _⟩
 have hb:=Type1_bands hm hv
 have hrow_of : ∀ {w:Grid m} (hw:IsType1 m w) (bw0 bw1 bw2:Fin 4),
     bw0 ≠ bw1->bw1 ≠ bw2 ->
     (∀ i j,InDm m i j->m-6 ≤ i+j->i+j ≤ m-4->entM w i j=bw0.val) ->
     (∀ i j,InDm m i j->m-3 ≤ i+j->i+j ≤ m-1->entM w i j=bw1.val) ->
     (∀ i j,InDm m i j->m ≤ i+j->i+j ≤ m+2->entM w i j=bw2.val) ->
     entM w 0 (m-6)=bw0.val/\entM w 0 (m-5)=bw0.val/\entM w 1 (m-3)=bw1.val:=by
   intro w hw bw0 bw1 bw2 h01 h12 hb0 hb1 hb2
   have hrect:GoodRect 4 6 (fun r c=>entM w r (m-7+c)):=by
     constructor
     · intro i j hi hj
       have hu:=hw.1.1.ups23 (by omega:i+1 < m) (by omega:(m-7+j)+2 < m)
       rw [ups_eq_one_iff_ups6];simpa only [cyc23,Nat.add_assoc] using hu
     · intro i j hi hj
       have hu:=hw.1.1.ups32 (by omega:i+2 < m) (by omega:(m-7+j)+1 < m)
       rw [ups_eq_one_iff_ups6];simpa only [cyc32,Nat.add_assoc] using hu
   have res:=Arow0_rect_shift bw0 bw1 bw2 h01 h12
     (g:=fun r c=>entM w r (m-7+c)) (fun _ _ _ _=>entM_lt4 w _ _) hrect
     (hb1 3 (m-7+1) dm_of (by omega) (by omega))
     (hb1 3 (m-7+2) dm_of (by omega) (by omega))
     (hb1 3 (m-7+3) dm_of (by omega) (by omega))
     (hb2 3 (m-7+4) dm_of (by omega) (by omega))
     (hb2 3 (m-7+5) dm_of (by omega) (by omega))
     (hb0 2 (m-7+1) dm_of (by omega) (by omega))
     (hb1 2 (m-7+2) dm_of (by omega) (by omega))
     (hb1 2 (m-7+3) dm_of (by omega) (by omega))
     (hb1 2 (m-7+4) dm_of (by omega) (by omega))
     (hb0 1 (m-7+1) dm_of (by omega) (by omega))
     (hb0 1 (m-7+2) dm_of (by omega) (by omega))
     (hb1 1 (m-7+3) dm_of (by omega) (by omega))
   have e1:m-7+1=m-6:=by omega
   have e2:m-7+2=m-5:=by omega
   have e4:m-7+4=m-3:=by omega
   rw [e1,e2,e4] at res
   exact res
 have hv_row:=hrow_of hv b0 b1 b2 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
 have htv:=IsType1_trans_neg hm hv
 have htb0:(⟨fDiag (trans_neg v) (m-4),fDiag_lt4 _ _⟩:Fin 4)=⟨3-b0.val,by omega⟩:=by
   ext;exact fDiag_trans_neg hm hv.1 (by omega) (by omega)
 have htb1:(⟨fDiag (trans_neg v) (m-3),fDiag_lt4 _ _⟩:Fin 4)=⟨3-b1.val,by omega⟩:=by
   ext;exact fDiag_trans_neg hm hv.1 (by omega) (by omega)
 have htb2:(⟨fDiag (trans_neg v) m,fDiag_lt4 _ _⟩:Fin 4)=⟨3-b2.val,by omega⟩:=by
   ext;exact fDiag_trans_neg hm hv.1 (by omega) (by omega)
 have htb3:(⟨fDiag (trans_neg v) (m+3),fDiag_lt4 _ _⟩:Fin 4)=⟨3-b3.val,by omega⟩:=by
   ext;exact fDiag_trans_neg hm hv.1 (by omega) (by omega)
 have htb:=Type1_bands hm htv
 have htv_row:=hrow_of htv _ _ _ htb.1 htb.2.1 htb.2.2.2.1 htb.2.2.2.2.1 htb.2.2.2.2.2.1
 rw [htb0,htb1] at htv_row
 have hbl_conv : ∀ {i j:ℕ} {bv:Fin 4},i < m->j < m ->
     entM (trans_neg v) j i=3-bv.val->entM v i j=bv.val:=by
   intro i j bv hi hj h
   rw [entM_val _ hj hi] at h;rw [entM_val _ hi hj]
   dsimp only [trans_neg] at h
   have:=(v ⟨i,hi⟩ ⟨j,hj⟩).isLt
   omega
 have hbl1:=hbl_conv (by omega) (by omega) htv_row.1
 have hbl2:=hbl_conv (by omega) (by omega) htv_row.2.1
 have hbl3:=hbl_conv (by omega) (by omega) htv_row.2.2
 have hcol_of : ∀ {w:Grid m} (hw:IsType1 m w) (bw1 bw2 bw3:Fin 4),
     bw1 ≠ bw2->bw2 ≠ bw3 ->
     entM w 1 (m-3)=bw1.val ->
     (∀ i j,InDm m i j->m-3 ≤ i+j->i+j ≤ m-1->entM w i j=bw1.val) ->
     (∀ i j,InDm m i j->m ≤ i+j->i+j ≤ m+2->entM w i j=bw2.val) ->
     (∀ i j,InDm m i j->m+3 ≤ i+j->i+j ≤ m+5->entM w i j=bw3.val) ->
     entM w 5 (m-1)=bw3.val/\entM w 6 (m-1)=bw3.val/\(m=7->entM w 6 5=bw3.val):=by
   intro w hw bw1 bw2 bw3 h12 h23 hw13 hb1 hb2 hb3
   by_cases hm7:m=7
   · subst hm7
     have hrect:GoodRect 5 5 (fun r c=>entM w (2+r) (2+c)):=by
       constructor
       · intro i j hi hj
         have hu:=hw.1.1.ups23 (by omega:(2+i)+1 < 7) (by omega:(2+j)+2 < 7)
         rw [ups_eq_one_iff_ups6];simpa only [cyc23,Nat.add_assoc] using hu
       · intro i j hi hj
         have hu:=hw.1.1.ups32 (by omega:(2+i)+2 < 7) (by omega:(2+j)+1 < 7)
         rw [ups_eq_one_iff_ups6];simpa only [cyc32,Nat.add_assoc] using hu
     have res:=Am755_rect_shift bw1 bw2 bw3 h12 h23
       (g:=fun r c=>entM w (2+r) (2+c)) (fun _ _ _ _=>entM_lt4 w _ _) hrect
       (hb1 2 2 dm_of (by omega) (by omega))
       (hb1 2 3 dm_of (by omega) (by omega))
       (hb1 2 4 dm_of (by omega) (by omega))
       (hb1 3 2 dm_of (by omega) (by omega))
       (hb1 3 3 dm_of (by omega) (by omega))
       (hb2 3 4 dm_of (by omega) (by omega))
       (hb2 3 5 dm_of (by omega) (by omega))
       (hb1 4 2 dm_of (by omega) (by omega))
       (hb2 4 3 dm_of (by omega) (by omega))
       (hb2 4 4 dm_of (by omega) (by omega))
       (hb2 4 5 dm_of (by omega) (by omega))
       (hb2 5 3 dm_of (by omega) (by omega))
       (hb2 5 4 dm_of (by omega) (by omega))
       (hb3 5 5 dm_of (by omega) (by omega))
     exact ⟨res.1,res.2.2,fun _=>res.2.1⟩
   · have hm8:8 ≤ m:=by omega
     have hrect:GoodRect 6 4 (fun r c=>entM w (1+r) (m-4+c)):=by
       constructor
       · intro i j hi hj
         have hu:=hw.1.1.ups23 (by omega:(1+i)+1 < m) (by omega:(m-4+j)+2 < m)
         rw [ups_eq_one_iff_ups6];simpa only [cyc23,Nat.add_assoc] using hu
       · intro i j hi hj
         have hu:=hw.1.1.ups32 (by omega:(1+i)+2 < m) (by omega:(m-4+j)+1 < m)
         rw [ups_eq_one_iff_ups6];simpa only [cyc32,Nat.add_assoc] using hu
     have hw13':entM w (1+0) (m-4+1)=bw1.val:=by
       simpa only [Nat.add_zero,show m-4+1=m-3 by omega] using hw13
     have res:=Acol64_rect_shift bw1 bw2 bw3 h12 h23
       (g:=fun r c=>entM w (1+r) (m-4+c)) (fun _ _ _ _=>entM_lt4 w _ _) hrect
       (hb1 (1+0) (m-4+0) dm_of (by omega) (by omega))
       hw13'
       (hb1 (1+1) (m-4+0) dm_of (by omega) (by omega))
       (hb1 (1+1) (m-4+1) dm_of (by omega) (by omega))
       (hb1 (1+2) (m-4+0) dm_of (by omega) (by omega))
       (hb2 (1+2) (m-4+1) dm_of (by omega) (by omega))
       (hb2 (1+2) (m-4+2) dm_of (by omega) (by omega))
       (hb2 (1+3) (m-4+0) dm_of (by omega) (by omega))
       (hb2 (1+3) (m-4+1) dm_of (by omega) (by omega))
       (hb2 (1+3) (m-4+2) dm_of (by omega) (by omega))
       (hb2 (1+4) (m-4+0) dm_of (by omega) (by omega))
       (hb2 (1+4) (m-4+1) dm_of (by omega) (by omega))
       (hb3 (1+4) (m-4+2) dm_of (by omega) (by omega))
       (hb2 (1+5) (m-4+0) dm_of (by omega) (by omega))
       (hb3 (1+5) (m-4+1) dm_of (by omega) (by omega))
       (hb3 (1+5) (m-4+2) dm_of (by omega) (by omega))
     have e3:m-4+3=m-1:=by omega
     rw [e3] at res
     exact ⟨res.1,res.2,fun h7=>absurd h7 hm7⟩
 have hcv:=hcol_of hv b1 b2 b3 hb.2.1 hb.2.2.1 hv_row.2.2 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2
 have hctv:=hcol_of htv _ _ _ htb.2.1 htb.2.2.1 (by rw [htb1];exact htv_row.2.2)
   htb.2.2.2.2.1 htb.2.2.2.2.2.1 htb.2.2.2.2.2.2
 rw [htb3] at hctv
 have hbl4:=hbl_conv (by omega) (by omega) hctv.1
 have hbl5:=hbl_conv (by omega) (by omega) hctv.2.1
 refine ⟨hv_row.1,hv_row.2.1,hv_row.2.2,hbl1,hbl2,hbl3,hcv.1,hcv.2.1,hbl4,hbl5,?_⟩
 intro h7
 refine ⟨hcv.2.2 h7,?_⟩
 subst h7
 exact hbl_conv (by omega) (by omega) (hctv.2.2 rfl)
lemma Type1_tl_isT {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType1 m v) :
   let b0:Fin 4:=⟨fDiag v (m-4),fDiag_lt4 v _⟩
   IsT (m-6) b0 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩):=by
 intro b0
 have hb:=Type1_bands hm hv
 have hf:=Type1_forced_cells hm hv
 have hcell : ∀ i' j',i'+j' ≤ m-4 -> ¬(i'=0/\j'=m-4) -> ¬(i'=m-4/\j'=0) ->
     extT (m-6) b0 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩) i' j'=entM v i' j':=by
   intro i' j' hs hn1 hn2
   by_cases hlt:i'+j' < m-6
   · rw [extT_in _ hlt,entM_val _ (by omega) (by omega)]
   · rw [extT_mid _ _ _ (by omega) (by omega)]
     by_cases hi0:i'=0
     · subst hi0
       have hjc:j'=m-6\/j'=m-5:=by omega
       rcases hjc with rfl|rfl <;> [exact hf.1.symm;exact hf.2.1.symm]
     · by_cases hj0:j'=0
       · subst hj0
         have hic:i'=m-6\/i'=m-5:=by omega
         rcases hic with rfl|rfl <;> [exact hf.2.2.2.1.symm;exact hf.2.2.2.2.1.symm]
       · exact (hb.2.2.2.1 i' j' dm_of
           (by omega) hs).symm
 intro i j hij
 have hcyc23:cyc23 (extT (m-6) b0 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)) i j =
     cyc23 (entM v) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
     exact hcell _ _ (by omega) (by omega) (by omega)
 have hcyc32:cyc32 (extT (m-6) b0 (fun z=>v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)) i j =
     cyc32 (entM v) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
     exact hcell _ _ (by omega) (by omega) (by omega)
 rw [hcyc23,hcyc32]
 constructor
 · rw [ups_eq_one_iff_ups6];exact hv.1.1.ups23 (by omega:i+1 < m) (by omega:j+2 < m)
 · rw [ups_eq_one_iff_ups6];exact hv.1.1.ups32 (by omega:i+2 < m) (by omega:j+1 < m)
lemma Type1_br_isT {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType1 m v) :
   let b3:Fin 4:=⟨fDiag v (m+3),fDiag_lt4 v _⟩
   IsT (m-7) b3 (fun z=>rot180 v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩):=by
 intro b3
 have hb:=Type1_bands hm hv
 have hf:=Type1_forced_cells hm hv
 intro i j hij
 have hm8:8 ≤ m:=by omega
 have hcell : ∀ i' j',i'+j' ≤ m-5 -> ¬(i'=0/\j'=m-5) -> ¬(i'=m-5/\j'=0) ->
     extT (m-7) b3 (fun z=>rot180 v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩) i' j' =
       entM (rot180 v) i' j':=by
   intro i' j' hs hn1 hn2
   by_cases hlt:i'+j' < m-7
   · rw [extT_in _ hlt,entM_val _ (by omega) (by omega)]
   · rw [extT_mid _ _ _ (by omega) (by omega),entM_val _ (by omega) (by omega)]
     dsimp only [rot180]
     rw [← entM_val v (by omega) (by omega)]
     by_cases hi0:i'=0
     · subst hi0
       have hjc:j'=m-7\/j'=m-6:=by omega
       rcases hjc with rfl|rfl
       · have e1:m-1-0=m-1:=by omega
         have e2:m-1-(m-7)=6:=by omega
         rw [e1,e2];exact hf.2.2.2.2.2.2.2.2.2.1.symm
       · have e1:m-1-0=m-1:=by omega
         have e2:m-1-(m-6)=5:=by omega
         rw [e1,e2];exact hf.2.2.2.2.2.2.2.2.1.symm
     · by_cases hj0:j'=0
       · subst hj0
         have hic:i'=m-7\/i'=m-6:=by omega
         rcases hic with rfl|rfl
         · have e1:m-1-(m-7)=6:=by omega
           have e2:m-1-0=m-1:=by omega
           rw [e1,e2];exact hf.2.2.2.2.2.2.2.1.symm
         · have e1:m-1-(m-6)=5:=by omega
           have e2:m-1-0=m-1:=by omega
           rw [e1,e2];exact hf.2.2.2.2.2.2.1.symm
       · exact (hb.2.2.2.2.2.2 (m-1-i') (m-1-j')
           dm_of
           (by omega) (by omega)).symm
 have hrv_good:=rot180_goodM hv.1.1
 have hcyc23:cyc23 (extT (m-7) b3 (fun z=>rot180 v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)) i j =
     cyc23 (entM (rot180 v)) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
     exact hcell _ _ (by omega) (by omega) (by omega)
 have hcyc32:cyc32 (extT (m-7) b3 (fun z=>rot180 v ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)) i j =
     cyc32 (entM (rot180 v)) i j:=by
   ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
     exact hcell _ _ (by omega) (by omega) (by omega)
 rw [hcyc23,hcyc32]
 constructor
 · rw [ups_eq_one_iff_ups6];exact hrv_good.ups23 (by omega:i+1 < m) (by omega:j+2 < m)
 · rw [ups_eq_one_iff_ups6];exact hrv_good.ups32 (by omega:i+2 < m) (by omega:j+1 < m)
lemma Type1_tr_ok {m:ℕ} (hm:7 ≤ m) {v:Grid m} (hv:IsType1 m v) :
   let b0:Fin 4:=⟨fDiag v (m-4),fDiag_lt4 v _⟩
   let b1:Fin 4:=⟨fDiag v (m-3),fDiag_lt4 v _⟩
   let b2:Fin 4:=⟨fDiag v m,fDiag_lt4 v _⟩
   let b3:Fin 4:=⟨fDiag v (m+3),fDiag_lt4 v _⟩
   let p:FreeA10:=(v ⟨4,by omega⟩ ⟨m-1,by omega⟩,v ⟨3,by omega⟩ ⟨m-1,by omega⟩,
     v ⟨2,by omega⟩ ⟨m-2,by omega⟩,v ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     v ⟨1,by omega⟩ ⟨m-2,by omega⟩,v ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     v ⟨0,by omega⟩ ⟨m-4,by omega⟩,v ⟨0,by omega⟩ ⟨m-3,by omega⟩,
     v ⟨0,by omega⟩ ⟨m-2,by omega⟩,v ⟨0,by omega⟩ ⟨m-1,by omega⟩)
   TRA_pred (b1-b0).val (b2-b0).val (b3-b0).val
     (p.1-b0).val (p.2.1-b0).val (p.2.2.1-b0).val (p.2.2.2.1-b0).val
     (p.2.2.2.2.1-b0).val (p.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.1-b0).val
     (p.2.2.2.2.2.2.2.1-b0).val (p.2.2.2.2.2.2.2.2.1-b0).val
     (p.2.2.2.2.2.2.2.2.2-b0).val=true:=by
 intro b0 b1 b2 b3 p
 have hb:=Type1_bands hm hv
 have hf:=Type1_forced_cells hm hv
 have hrect:GoodRect 7 6 (fun r c=>entM v r (m-6+c)):=by
   constructor
   · intro i j hi hj
     have hu:=hv.1.1.ups23 (by omega:i+1 < m) (by omega:(m-6+j)+2 < m)
     rw [ups_eq_one_iff_ups6];simpa only [cyc23,Nat.add_assoc] using hu
   · intro i j hi hj
     have hu:=hv.1.1.ups32 (by omega:i+2 < m) (by omega:(m-6+j)+1 < m)
     rw [ups_eq_one_iff_ups6];simpa only [cyc32,Nat.add_assoc] using hu
 have h64:entM v 6 (m-6+4)=b3.val:=by
   by_cases hm7:m=7
   · subst hm7;exact (hf.2.2.2.2.2.2.2.2.2.2 rfl).1
   · exact hb.2.2.2.2.2.2 6 (m-6+4) dm_of (by omega) (by omega)
 refine TRA_to_pred b0 b1 b2 b3 p (g:=fun r c=>entM v r (m-6+c))
   (fun _ _ _ _=>entM_lt4 v _ _) hrect ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · simpa only [Nat.add_zero] using hf.1
 · simpa only [show m-6+1=m-5 by omega] using hf.2.1
 · exact hb.2.2.2.1 1 (m-6+0) dm_of (by omega) (by omega)
 · exact hb.2.2.2.1 1 (m-6+1) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.1 1 (m-6+2) dm_of (by omega) (by omega)
 · simpa only [show m-6+3=m-3 by omega] using hf.2.2.1
 · exact hb.2.2.2.2.1 2 (m-6+1) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.1 2 (m-6+2) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.1 2 (m-6+3) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.1 3 (m-6+2) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.2.1 3 (m-6+3) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.2.1 3 (m-6+4) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.2.1 4 (m-6+3) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.2.1 4 (m-6+4) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.2.1 5 (m-6+3) dm_of (by omega) (by omega)
 · exact hb.2.2.2.2.2.2 5 (m-6+4) dm_of (by omega) (by omega)
 · simpa only [show m-6+5=m-1 by omega] using hf.2.2.2.2.2.2.1
 · exact h64
 · simpa only [show m-6+5=m-1 by omega] using hf.2.2.2.2.2.2.2.1
 all_goals (dsimp only [p];rw [entM_val v (by omega) (by omega)];congr 1;apply congrArg₂ v <;> apply Fin.ext <;> dsimp <;> try omega)
lemma glue1_goodM {m:ℕ} (hm:7 ≤ m) {b0 b1 b2 b3:Fin 4}
   (h01:b0 ≠ b1) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   (tl:TSet (m-6) b0) (tr:TRASet b0 b1 b2 b3)
   (bl:TRASet ⟨3-b0.val,by omega⟩ ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩)
   (br:TSet (m-7) b3) :
   GoodM m (glue1 m b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1):=by
 let g:=glue1 m b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1
 let g_tr (r c:ℕ):ℕ :=
   match getFreeA tr.1 r c with
   | some x=>x.val
   | none=>bandVal1 b0.val b1.val b2.val b3.val (r+c)
 have htr_rect:GoodRect 7 6 g_tr:=by
   refine TRA_of_pred b0 b1 b2 b3 tr.1 tr.2
     (fun s hs=>bandVal1_ups b0 b1 b2 b3 h01 h12 h23 ⟨s,by omega⟩)
     (fun s hs=>bandVal1_ups b0 b1 b2 b3 h01 h12 h23 ⟨s,by omega⟩)
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   all_goals rfl
 let b0':Fin 4:=⟨3-b0.val,by omega⟩
 let b1':Fin 4:=⟨3-b1.val,by omega⟩
 let b2':Fin 4:=⟨3-b2.val,by omega⟩
 let b3':Fin 4:=⟨3-b3.val,by omega⟩
 have h01':b0' ≠ b1':=fun h=>h01 (Fin.ext (by have:=congrArg Fin.val h;dsimp [b0',b1'] at this;omega))
 have h12':b1' ≠ b2':=fun h=>h12 (Fin.ext (by have:=congrArg Fin.val h;dsimp [b1',b2'] at this;omega))
 have h23':b2' ≠ b3':=fun h=>h23 (Fin.ext (by have:=congrArg Fin.val h;dsimp [b2',b3'] at this;omega))
 let g_bl (r c:ℕ):ℕ :=
   match getFreeA bl.1 r c with
   | some x=>x.val
   | none=>bandVal1 b0'.val b1'.val b2'.val b3'.val (r+c)
 have hbl_rect:GoodRect 7 6 g_bl:=by
   refine TRA_of_pred b0' b1' b2' b3' bl.1 bl.2
     (fun s hs=>bandVal1_ups b0' b1' b2' b3' h01' h12' h23' ⟨s,by omega⟩)
     (fun s hs=>bandVal1_ups b0' b1' b2' b3' h01' h12' h23' ⟨s,by omega⟩)
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   all_goals rfl
 have hcell_tr : ∀ i' j',i' < 7->m-6 ≤ j'->j' < m ->
     ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome) ->
     entM g i' j'=g_tr i' (j'-(m-6)):=by
   intro i' j' hi' hj1 hj2 hnbl
   rw [entM_val _ (by omega) hj2]
   dsimp only [g,glue1,g_tr]
   rw [dif_neg (by omega),dif_neg (by omega)]
   by_cases htr:i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome
   · rcases Option.isSome_iff_exists.mp htr.2.2 with ⟨x,hx⟩
     rw [dif_pos htr]
     simp [hx]
   · rw [dif_neg htr,dif_neg hnbl]
     cases hget:getFreeA tr.1 i' (j'-(m-6)) with
     | some x =>
       exfalso;apply htr
       have hbd:=getFreeA_bounds hget
       exact ⟨hbd.1,by omega,by rw [hget];rfl⟩
     | none =>
       dsimp only [bandVal1]
       have hs_eq:i'+(j'-(m-6))=i'+j'-(m-6):=by omega
       rw [hs_eq]
       split_ifs <;> first|rfl|omega
 have hcell_bl : ∀ i' j',m-6 ≤ i'->i' < m->j' < 7 ->
     ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome) ->
     3-entM g i' j'=g_bl j' (i'-(m-6)):=by
   intro i' j' hi1 hi2 hj' hntr
   rw [entM_val _ hi2 (by omega)]
   dsimp only [g,glue1,g_bl]
   rw [dif_neg (by omega),dif_neg (by omega),dif_neg hntr]
   have hget_eq : ∀ {o:Option (Fin 4)} {h:o.isSome} {y:Fin 4},o=some y->o.get h=y:=by
     rintro (_|z) h y ⟨⟩;rfl
   by_cases hbl:m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome
   · rcases Option.isSome_iff_exists.mp hbl.2.2 with ⟨x,hx⟩
     rw [dif_pos hbl];dsimp only;rw [hget_eq (h:=hbl.2.2) hx,hx]
     dsimp only
     have hlt:=x.isLt
     omega
   · rw [dif_neg hbl]
     cases hget:getFreeA bl.1 j' (i'-(m-6)) with
     | some x =>
       exfalso;apply hbl
       have hbd:=getFreeA_bounds hget
       exact ⟨by omega,hbd.1,by rw [hget];rfl⟩
     | none =>
       dsimp only [bandVal1,b0',b1',b2',b3']
       have hs_eq:j'+(i'-(m-6))=i'+j'-(m-6):=by omega
       rw [hs_eq]
       have h0:b0.val < 4:=b0.isLt
       have h1:b1.val < 4:=b1.isLt
       have h2:b2.val < 4:=b2.isLt
       have h3:b3.val < 4:=b3.isLt
       split_ifs <;> first|rfl|omega
 have hcell_tl : ∀ i' j',i'+j' ≤ m-4 -> ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome) ->
     ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome) ->
     entM g i' j'=extT (m-6) b0 tl.1 i' j':=by
   intro i' j' hs hntr hnbl
   by_cases hlt:i'+j' < m-6
   · rw [entM_glue1_tl hm _ _ _ _ _ _ _ _ hlt,extT_in _ hlt]
   · rw [entM_glue1_band hm _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hntr hnbl,
         extT_mid _ _ _ (by omega) (by omega)]
     simp [bandVal1,show i'+j'-(m-6) ≤ 2 by omega]
 have hcell_br : ∀ i' j',m+3 ≤ i'+j'->i' < m->j' < m ->
     ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome) ->
     ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome) ->
     entM g i' j'=extT (m-7) b3 br.1 (m-1-i') (m-1-j'):=by
   intro i' j' hge hi hj hntr hnbl
   by_cases hgt:m+5 < i'+j'
   · rw [entM_glue1_br hm _ _ _ _ _ _ _ _ hi hj hgt,extT_in _ (by omega)]
   · rw [entM_glue1_band hm _ _ _ _ _ _ _ _ hi hj (by omega) (by omega) hntr hnbl,
         extT_mid _ _ _ (by omega) (by omega)]
     simp [bandVal1,show ¬(i'+j'-(m-6) ≤ 2) by omega,show ¬(i'+j'-(m-6) ≤ 5) by omega,
           show ¬(i'+j'-(m-6) ≤ 8) by omega]
 constructor
 · intro i j hi hj
   by_cases hlt:i+j < m-6
   · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 -> ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome):=by
       rintro i' j' _ _ _ hj2 ⟨_,hj',_⟩;omega
     have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 -> ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome):=by
       rintro i' j' _ hi2 _ _ ⟨hi',_,_⟩;omega
     have hcyc:cyc23 (entM g) i j=cyc23 (extT (m-6) b0 tl.1) i j:=by
       ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc23] <;>
         exact hcell_tl _ _ (by omega) (hnot_tr _ _ (by omega) (by omega) (by omega) (by omega)) (hnot_bl _ _ (by omega) (by omega) (by omega) (by omega))
     rw [hcyc];exact (tl.2 i j hlt).1
   · by_cases hgt:m+3 ≤ i+j
     · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
           ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',hsome⟩
         cases hget:getFreeA tr.1 i' (j'-(m-6)) with
         | none=>rw [hget] at hsome;contradiction
         | some x=>have:=getFreeA_bounds hget;omega
       have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
           ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',hsome⟩
         cases hget:getFreeA bl.1 j' (i'-(m-6)) with
         | none=>rw [hget] at hsome;contradiction
         | some x=>have:=getFreeA_bounds hget;omega
       have hb:=(br.2 (m-2-i) (m-3-j) (by omega)).1
       rw [ups_eq_one_iff_ups6] at hb ⊢
       simp only [cyc23] at hb ⊢
       have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+1:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+2:=by omega) :=
         hcell_br a b (by omega) (by omega) (by omega) (hnot_tr a b (by omega) (by omega) (by omega) (by omega)) (hnot_bl a b (by omega) (by omega) (by omega) (by omega))
       rw [hc (a:=i) (b:=j),hc (a:=i) (b:=(j+1)),hc (a:=i) (b:=(j+2)),hc (a:=(i+1)) (b:=(j+2)),hc (a:=(i+1)) (b:=(j+1)),hc (a:=(i+1)) (b:=j)]
       have e0:m-1-i=(m-2-i)+1:=by omega
       have e1:m-1-(i+1)=m-2-i:=by omega
       have f0:m-1-j=(m-3-j)+2:=by omega
       have f1:m-1-(j+1)=(m-3-j)+1:=by omega
       have f2:m-1-(j+2)=m-3-j:=by omega
       simp only [e0,e1,f0,f1,f2]
       rw [ups_rot180]
       exact hb
     · by_cases hnot_tr_all : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
           ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome)
       · by_cases hnot_bl_all : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
             ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome)
         · have hsub : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
               entM (glue1 m b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1) i' j'=bandVal1 b0.val b1.val b2.val b3.val (i'+j'-(m-6)):=fun i' j' hi1 hi2 hj1 hj2 =>
             entM_glue1_band hm b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega)
               (hnot_tr_all i' j' hi1 hi2 hj1 hj2) (hnot_bl_all i' j' hi1 hi2 hj1 hj2)
           rw [ups_eq_one_iff_ups6]
           simp (disch:=omega) only [cyc23,hsub]
           have hs:i+j-(m-6) < 9:=by omega
           have hu:=bandVal1_ups b0 b1 b2 b3 h01 h12 h23 ⟨i+j-(m-6),hs⟩
           simpa only [show i+(j+1)-(m-6)=i+j-(m-6)+1 by omega,
                       show i+(j+2)-(m-6)=i+j-(m-6)+2 by omega,
                       show i+1+(j+2)-(m-6)=i+j-(m-6)+3 by omega,
                       show i+1+(j+1)-(m-6)=i+j-(m-6)+2 by omega,
                       show i+1+j-(m-6)=i+j-(m-6)+1 by omega] using hu
         · push Not at hnot_bl_all
           rcases hnot_bl_all with ⟨i0,j0,hi01,hi02,hj01,hj02,hbi0,hbj0,hsome⟩
           rcases Option.isSome_iff_exists.mp hsome with ⟨y,hy⟩
           have hbd:=getFreeA_bounds hy
           have hu:=hbl_rect.ups32 (i:=j) (j:=i-(m-6)) (by omega) (by omega)
           have ej1:i-(m-6)+1=(i+1)-(m-6):=by omega
           rw [ej1] at hu
           have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+1:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+2:=by omega) :=
             hcell_bl a b (by omega) (by omega) (by omega) (hnot_tr_all a b (by omega) (by omega) (by omega) (by omega))
           rw [← hc (a:=i) (b:=j),← hc (a:=(i+1)) (b:=j),← hc (a:=(i+1)) (b:=(j+1)),← hc (a:=(i+1)) (b:=(j+2)),← hc (a:=i) (b:=(j+2)),← hc (a:=i) (b:=(j+1))] at hu
           rw [ups_eq_one_iff_ups6];simp only [cyc23]
           rw [← ups_trans_neg _ _ _ _ _ _ (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _)]
           exact hu
       · push Not at hnot_tr_all
         rcases hnot_tr_all with ⟨i0,j0,hi01,hi02,hj01,hj02,hti0,htj0,hsome⟩
         rcases Option.isSome_iff_exists.mp hsome with ⟨y,hy⟩
         have hbd:=getFreeA_bounds hy
         have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+1->j ≤ j'->j' ≤ j+2 ->
             ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome):=by
           rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',hsome'⟩
           rcases Option.isSome_iff_exists.mp hsome' with ⟨y',hy'⟩
           have hbd':=getFreeA_bounds hy'
           omega
         have hu:=htr_rect.ups23 (i:=i) (j:=j-(m-6)) (by omega) (by omega)
         have ej1:j-(m-6)+1=(j+1)-(m-6):=by omega
         have ej2:j-(m-6)+2=(j+2)-(m-6):=by omega
         rw [ej1,ej2] at hu
         have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+1:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+2:=by omega) :=
           hcell_tr a b (by omega) (by omega) (by omega) (hnot_bl a b (by omega) (by omega) (by omega) (by omega))
         rw [← hc (a:=i) (b:=j),← hc (a:=i) (b:=(j+1)),← hc (a:=i) (b:=(j+2)),← hc (a:=(i+1)) (b:=(j+2)),← hc (a:=(i+1)) (b:=(j+1)),← hc (a:=(i+1)) (b:=j)] at hu
         rw [ups_eq_one_iff_ups6];simp only [cyc23];exact hu
 · intro i j hi hj
   by_cases hlt:i+j < m-6
   · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 -> ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome):=by
       rintro i' j' _ _ _ hj2 ⟨_,hj',_⟩;omega
     have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 -> ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome):=by
       rintro i' j' _ hi2 _ _ ⟨hi',_,_⟩;omega
     have hcyc:cyc32 (entM g) i j=cyc32 (extT (m-6) b0 tl.1) i j:=by
       ext k;rcases k with _|_|_|_|_|k <;> simp only [cyc32] <;>
         exact hcell_tl _ _ (by omega) (hnot_tr _ _ (by omega) (by omega) (by omega) (by omega)) (hnot_bl _ _ (by omega) (by omega) (by omega) (by omega))
     rw [hcyc];exact (tl.2 i j hlt).2
   · by_cases hgt:m+3 ≤ i+j
     · have hnot_tr : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
           ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',hsome⟩
         cases hget:getFreeA tr.1 i' (j'-(m-6)) with
         | none=>rw [hget] at hsome;contradiction
         | some x=>have:=getFreeA_bounds hget;omega
       have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
           ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome):=by
         rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',hsome⟩
         cases hget:getFreeA bl.1 j' (i'-(m-6)) with
         | none=>rw [hget] at hsome;contradiction
         | some x=>have:=getFreeA_bounds hget;omega
       have hb:=(br.2 (m-3-i) (m-2-j) (by omega)).2
       rw [ups_eq_one_iff_ups6] at hb ⊢
       simp only [cyc32] at hb ⊢
       have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+2:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+1:=by omega) :=
         hcell_br a b (by omega) (by omega) (by omega) (hnot_tr a b (by omega) (by omega) (by omega) (by omega)) (hnot_bl a b (by omega) (by omega) (by omega) (by omega))
       rw [hc (a:=i) (b:=j),hc (a:=i) (b:=(j+1)),hc (a:=(i+1)) (b:=(j+1)),hc (a:=(i+2)) (b:=(j+1)),hc (a:=(i+2)) (b:=j),hc (a:=(i+1)) (b:=j)]
       have e0:m-1-i=(m-3-i)+2:=by omega
       have e1:m-1-(i+1)=(m-3-i)+1:=by omega
       have e2:m-1-(i+2)=m-3-i:=by omega
       have f0:m-1-j=(m-2-j)+1:=by omega
       have f1:m-1-(j+1)=m-2-j:=by omega
       simp only [e0,e1,e2,f0,f1]
       rw [ups_rot180]
       exact hb
     · by_cases hnot_tr_all : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
           ¬ (i' ≤ 4/\m-4 ≤ j'/\(getFreeA tr.1 i' (j'-(m-6))).isSome)
       · by_cases hnot_bl_all : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
             ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome)
         · have hsub : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
               entM (glue1 m b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1) i' j'=bandVal1 b0.val b1.val b2.val b3.val (i'+j'-(m-6)):=fun i' j' hi1 hi2 hj1 hj2 =>
             entM_glue1_band hm b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega)
               (hnot_tr_all i' j' hi1 hi2 hj1 hj2) (hnot_bl_all i' j' hi1 hi2 hj1 hj2)
           rw [ups_eq_one_iff_ups6]
           simp (disch:=omega) only [cyc32,hsub]
           have hs:i+j-(m-6) < 9:=by omega
           have hu:=bandVal1_ups b0 b1 b2 b3 h01 h12 h23 ⟨i+j-(m-6),hs⟩
           simpa only [show i+(j+1)-(m-6)=i+j-(m-6)+1 by omega,
                       show i+1+(j+1)-(m-6)=i+j-(m-6)+2 by omega,
                       show i+2+(j+1)-(m-6)=i+j-(m-6)+3 by omega,
                       show i+2+j-(m-6)=i+j-(m-6)+2 by omega,
                       show i+1+j-(m-6)=i+j-(m-6)+1 by omega] using hu
         · push Not at hnot_bl_all
           rcases hnot_bl_all with ⟨i0,j0,hi01,hi02,hj01,hj02,hbi0,hbj0,hsome⟩
           rcases Option.isSome_iff_exists.mp hsome with ⟨y,hy⟩
           have hbd:=getFreeA_bounds hy
           have hu:=hbl_rect.ups23 (i:=j) (j:=i-(m-6)) (by omega) (by omega)
           have ej1:i-(m-6)+1=(i+1)-(m-6):=by omega
           have ej2:i-(m-6)+2=(i+2)-(m-6):=by omega
           rw [ej1,ej2] at hu
           have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+2:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+1:=by omega) :=
             hcell_bl a b (by omega) (by omega) (by omega) (hnot_tr_all a b (by omega) (by omega) (by omega) (by omega))
           rw [← hc (a:=i) (b:=j),← hc (a:=i) (b:=(j+1)),← hc (a:=(i+1)) (b:=(j+1)),← hc (a:=(i+2)) (b:=(j+1)),← hc (a:=(i+2)) (b:=j),← hc (a:=(i+1)) (b:=j)] at hu
           rw [ups_eq_one_iff_ups6];simp only [cyc32]
           rw [← ups_trans_neg _ _ _ _ _ _ (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _) (entM_lt4 _ _ _)]
           exact hu
       · push Not at hnot_tr_all
         rcases hnot_tr_all with ⟨i0,j0,hi01,hi02,hj01,hj02,hti0,htj0,hsome⟩
         rcases Option.isSome_iff_exists.mp hsome with ⟨y,hy⟩
         have hbd:=getFreeA_bounds hy
         have hnot_bl : ∀ i' j',i ≤ i'->i' ≤ i+2->j ≤ j'->j' ≤ j+1 ->
             ¬ (m-4 ≤ i'/\j' ≤ 4/\(getFreeA bl.1 j' (i'-(m-6))).isSome):=by
           rintro i' j' hi1 hi2 hj1 hj2 ⟨hi',hj',hsome'⟩
           rcases Option.isSome_iff_exists.mp hsome' with ⟨y',hy'⟩
           have hbd':=getFreeA_bounds hy'
           omega
         have hu:=htr_rect.ups32 (i:=i) (j:=j-(m-6)) (by omega) (by omega)
         have ej1:j-(m-6)+1=(j+1)-(m-6):=by omega
         rw [ej1] at hu
         have hc {a b:ℕ} (h1:i ≤ a:=by omega) (h2:a ≤ i+2:=by omega) (h3:j ≤ b:=by omega) (h4:b ≤ j+1:=by omega) :=
           hcell_tr a b (by omega) (by omega) (by omega) (hnot_bl a b (by omega) (by omega) (by omega) (by omega))
         rw [← hc (a:=i) (b:=j),← hc (a:=i) (b:=(j+1)),← hc (a:=(i+1)) (b:=(j+1)),← hc (a:=(i+2)) (b:=(j+1)),← hc (a:=(i+2)) (b:=j),← hc (a:=(i+1)) (b:=j)] at hu
         rw [ups_eq_one_iff_ups6];simp only [cyc32];exact hu
lemma Type1_fiber_heq {m:ℕ} {b0 b0' b1 b1' b2 b2' b3 b3':Fin 4}
   (hb0:b0=b0') (hb1:b1=b1') (hb2:b2=b2') (hb3:b3=b3')
   (tl:TSet (m-6) b0) (tl':TSet (m-6) b0')
   (tr:TRASet b0 b1 b2 b3) (tr':TRASet b0' b1' b2' b3')
   (bl:TRASet ⟨3-b0.val,by omega⟩ ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩)
   (bl':TRASet ⟨3-b0'.val,by omega⟩ ⟨3-b1'.val,by omega⟩ ⟨3-b2'.val,by omega⟩ ⟨3-b3'.val,by omega⟩)
   (br:TSet (m-7) b3) (br':TSet (m-7) b3')
   (htl:tl.1=tl'.1) (htr:tr.1=tr'.1) (hbl:bl.1=bl'.1) (hbr:br.1=br'.1) :
   HEq (tl,tr,bl,br) (tl',tr',bl',br'):=by
 subst hb0;subst hb1;subst hb2;subst hb3
 exact heq_of_eq (Prod.ext (Subtype.ext htl) (Prod.ext (Subtype.ext htr) (Prod.ext (Subtype.ext hbl) (Subtype.ext hbr))))
lemma glue1_isType1 {m:ℕ} (hm:7 ≤ m) {b0 b1 b2 b3:Fin 4}
   (h01:b0 ≠ b1) (h12:b1 ≠ b2) (h23:b2 ≠ b3)
   (tl:TSet (m-6) b0) (tr:TRASet b0 b1 b2 b3)
   (bl:TRASet ⟨3-b0.val,by omega⟩ ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩)
   (br:TSet (m-7) b3) :
   IsType1 m (glue1 m b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1):=by
 let g:=glue1 m b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1
 have hgm:=glue1_goodM hm h01 h12 h23 tl tr bl br
 have had:Good_AD m g:=by
   rcases goodM_dichotomy hm hgm with h|hmd
   · exact h
   · exfalso
     have hmd1:=hmd.2 2 (m-4) (by omega) (by omega) (by omega) (by omega)
     dsimp only [MD] at hmd1
     rw [show (2+1:ℕ)=3 by rfl,show m-4+1=m-3 by omega] at hmd1
     have hnot_tr1 : ¬ (2 ≤ 4/\m-4 ≤ m-4/\(getFreeA tr.1 2 (m-4-(m-6))).isSome):=by
       rintro ⟨_,_,hsome⟩
       cases hget:getFreeA tr.1 2 (m-4-(m-6)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeA_bounds hget;omega
     have hnot_bl1 : ¬ (m-4 ≤ 2/\m-4 ≤ 4/\(getFreeA bl.1 (m-4) (2-(m-6))).isSome):=by
       rintro ⟨_,_,hsome⟩
       cases hget:getFreeA bl.1 (m-4) (2-(m-6)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeA_bounds hget;omega
     have hnot_tr2 : ¬ (3 ≤ 4/\m-4 ≤ m-3/\(getFreeA tr.1 3 (m-3-(m-6))).isSome):=by
       rintro ⟨_,_,hsome⟩
       cases hget:getFreeA tr.1 3 (m-3-(m-6)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeA_bounds hget;omega
     have hnot_bl2 : ¬ (m-4 ≤ 3/\m-3 ≤ 4/\(getFreeA bl.1 (m-3) (3-(m-6))).isSome):=by
       rintro ⟨_,_,hsome⟩
       cases hget:getFreeA bl.1 (m-3) (3-(m-6)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeA_bounds hget;omega
     have hv1:=entM_glue1_band hm b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr1 hnot_bl1
     have hv2:=entM_glue1_band hm b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr2 hnot_bl2
     rw [hv1,hv2] at hmd1
     simp only [bandVal1,show 3+(m-3)-(m-6)=6 by omega,
                show 2+(m-4)-(m-6)=4 by omega] at hmd1
     exact h12 (Fin.ext hmd1.symm)
 refine ⟨had,?_⟩
 rcases fDiag_period3_diff hm had with ⟨p,hp,_⟩
 have hfd1:fDiag g (m-4)=b0.val:=by
   dsimp only [fDiag]
   have hnot_tr : ¬ ((m-4) / 2 ≤ 4/\m-4 ≤ (m-4)-(m-4) / 2 /\
       (getFreeA tr.1 ((m-4) / 2) ((m-4)-(m-4) / 2-(m-6))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeA tr.1 ((m-4) / 2) ((m-4)-(m-4) / 2-(m-6)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeA_bounds hget;omega
   have hnot_bl : ¬ (m-4 ≤ (m-4) / 2/\(m-4)-(m-4) / 2 ≤ 4 /\
       (getFreeA bl.1 ((m-4)-(m-4) / 2) ((m-4) / 2-(m-6))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeA bl.1 ((m-4)-(m-4) / 2) ((m-4) / 2-(m-6)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeA_bounds hget;omega
   rw [entM_glue1_band hm b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr hnot_bl]
   simp [bandVal1,show (m-4) / 2+(m-4-(m-4) / 2)-(m-6)=2 by omega]
 have hfd2:fDiag g (m-3)=b1.val:=by
   dsimp only [fDiag]
   have hnot_tr : ¬ ((m-3) / 2 ≤ 4/\m-4 ≤ (m-3)-(m-3) / 2 /\
       (getFreeA tr.1 ((m-3) / 2) ((m-3)-(m-3) / 2-(m-6))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeA tr.1 ((m-3) / 2) ((m-3)-(m-3) / 2-(m-6)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeA_bounds hget;omega
   have hnot_bl : ¬ (m-4 ≤ (m-3) / 2/\(m-3)-(m-3) / 2 ≤ 4 /\
       (getFreeA bl.1 ((m-3)-(m-3) / 2) ((m-3) / 2-(m-6))).isSome):=by
     rintro ⟨h1,h2,hsome⟩
     cases hget:getFreeA bl.1 ((m-3)-(m-3) / 2) ((m-3) / 2-(m-6)) with
     | none=>rw [hget] at hsome;contradiction
     | some x=>have:=getFreeA_bounds hget;omega
   rw [entM_glue1_band hm b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1 (by omega) (by omega) (by omega) (by omega) hnot_tr hnot_bl]
   simp [bandVal1,show (m-3) / 2+(m-3-(m-3) / 2)-(m-6)=3 by omega]
 have hne:fDiag g (m-4) ≠ fDiag g ((m-4)+1):=by
   rw [show (m-4)+1=m-3 by omega,hfd1,hfd2];exact fun h=>h01 (Fin.ext h)
 have hp_eq:p.val=(m-7) % 3:=by
   have hmod:=(hp (m-4) (by omega) (by omega)).1 hne
   omega
 have hp':p=⟨(m-7) % 3,Nat.mod_lt _ (by decide)⟩:=Fin.ext hp_eq
 rwa [← hp']
lemma Type1_uncovered {m i j:ℕ} (hm:7 ≤ m) (hi:i < m) (hj:j < m)
   (tr0 bl0:FreeA10)
   (htl : ¬ i+j < m-6) (hbr : ¬ m+5 < i+j)
   (htr : ¬ (i ≤ 4/\m-4 ≤ j/\(getFreeA tr0 i (j-(m-6))).isSome))
   (hbl : ¬ (m-4 ≤ i/\j ≤ 4/\(getFreeA bl0 j (i-(m-6))).isSome))
   (hid : ¬ InDm m i j) :
   (i=0/\j=m-6)\/(i=0/\j=m-5)\/(i=1/\j=m-3) \/
   (i=m-6/\j=0)\/(i=m-5/\j=0)\/(i=m-3/\j=1) \/
   (i=5/\j=m-1)\/(i=6/\j=m-1) \/
   (i=m-1/\j=5)\/(i=m-1/\j=6) \/
   (m=7/\i=6/\j=5)\/(m=7/\i=5/\j=6):=by
 obtain ⟨d,rfl⟩ : ∃ d,m=d+7:=⟨m-7,by omega⟩
 rw [add_sub_c d 7 6 (by decide),add_sub_c d 7 4 (by decide)] at htr hbl
 have htl':d+1 ≤ i+j:=by clear hid htr hbl;omega
 have hbr':i+j ≤ d+12:=by clear hid htr hbl;omega
 clear htl hbr hm
 by_cases h1:i=0
 · subst h1
   have hjc:j=d+1\/j=d+2\/j=d+3\/j=d+4\/j=d+5\/j=d+6:=by clear hid htr hbl;omega
   rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl
   · exact Or.inl ⟨rfl,(add_sub_c d 7 6 (by decide)).symm⟩
   · exact Or.inr (Or.inl ⟨rfl,(add_sub_c d 7 5 (by decide)).symm⟩)
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 3 1 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 4 1 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 5 1 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
 by_cases h2:j=0
 · subst h2
   have hic:i=d+1\/i=d+2\/i=d+3\/i=d+4\/i=d+5\/i=d+6:=by clear hid htr hbl;omega
   rcases hic with rfl|rfl|rfl|rfl|rfl|rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 6 (by decide)).symm,rfl⟩)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 5 (by decide)).symm,rfl⟩))))
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 3 1 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 4 1 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 5 1 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
 by_cases h3:d+6 ≤ i
 · have hi_eq:i=d+6:=by clear hid htr hbl;omega
   subst hi_eq
   have hjc:j=1\/j=2\/j=3\/j=4\/j=5\/j=6:=by clear hid htr hbl;omega
   rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 1 (by decide)).symm,rfl⟩))))))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 1 (by decide)).symm,rfl⟩)))))))))
 by_cases h4:d+6 ≤ j
 · have hj_eq:j=d+6:=by clear hid htr hbl;omega
   subst hj_eq
   have hic:i=1\/i=2\/i=3\/i=4\/i=5\/i=6:=by clear hid htr hbl;omega
   rcases hic with rfl|rfl|rfl|rfl|rfl|rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 6 1 (by decide)];rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(add_sub_c d 7 1 (by decide)).symm⟩))))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(add_sub_c d 7 1 (by decide)).symm⟩)))))))
 by_cases h5:j+(d+2) < i
 · have hi_eq:i=d+4\/i=d+5:=by clear hid htr hbl;omega
   have hj_eq:j=1\/j=2:=by clear hid htr hbl;omega
   rcases hi_eq with rfl|rfl <;> rcases hj_eq with rfl|rfl
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(add_sub_c d 7 3 (by decide)).symm,rfl⟩)))))
   · clear hid htr hbl;omega
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 5 1 (by decide)];rfl
   · exfalso;apply hbl;refine ⟨Nat.add_le_add_left (by decide) d,by decide,?_⟩;rw [sub_d_eq d 5 1 (by decide)];rfl
 by_cases h6:i+(d+2) < j
 · have hj_eq:j=d+4\/j=d+5:=by clear hid htr hbl;omega
   have hi_eq:i=1\/i=2:=by clear hid htr hbl;omega
   rcases hi_eq with rfl|rfl <;> rcases hj_eq with rfl|rfl
   · exact Or.inr (Or.inr (Or.inl ⟨rfl,(add_sub_c d 7 3 (by decide)).symm⟩))
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 5 1 (by decide)];rfl
   · clear hid htr hbl;omega
   · exfalso;apply htr;refine ⟨by decide,Nat.add_le_add_left (by decide) d,?_⟩;rw [sub_d_eq d 5 1 (by decide)];rfl
 exfalso;apply hid
 refine ⟨by clear hid htr hbl;omega,by clear hid htr hbl;omega,
         by clear hid htr hbl;omega,by clear hid htr hbl;omega,?_,?_⟩
 · rw [add_sub_c d 7 5 (by decide)];clear hid htr hbl;omega
 · rw [add_sub_c d 7 5 (by decide)];clear hid htr hbl;omega
noncomputable def Type1_equiv (m:ℕ) (hm:7 ≤ m) :
   { v:Grid m // IsType1 m v } ≃
     Σ b : { b:Fin 4 × Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2 },
       TSet (m-6) b.1.1 × TRASet b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 ×
       TRASet ⟨3-b.1.1.val,by omega⟩ ⟨3-b.1.2.1.val,by omega⟩
              ⟨3-b.1.2.2.1.val,by omega⟩ ⟨3-b.1.2.2.2.val,by omega⟩ ×
       TSet (m-7) b.1.2.2.2 where
 toFun v :=
   let b0:Fin 4:=⟨fDiag v.1 (m-4),fDiag_lt4 v.1 _⟩
   let b1:Fin 4:=⟨fDiag v.1 (m-3),fDiag_lt4 v.1 _⟩
   let b2:Fin 4:=⟨fDiag v.1 m,fDiag_lt4 v.1 _⟩
   let b3:Fin 4:=⟨fDiag v.1 (m+3),fDiag_lt4 v.1 _⟩
   have hb:=Type1_bands hm v.2
   let tl:TSet (m-6) b0:=⟨fun z=>v.1 ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩,Type1_tl_isT hm v.2⟩
   let tr:TRASet b0 b1 b2 b3:=⟨(v.1 ⟨4,by omega⟩ ⟨m-1,by omega⟩,v.1 ⟨3,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨2,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨1,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨0,by omega⟩ ⟨m-4,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-3,by omega⟩,
     v.1 ⟨0,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-1,by omega⟩),
     Type1_tr_ok hm v.2⟩
   let tv:=trans_neg v.1
   have htv:=IsType1_trans_neg hm v.2
   have htb0:(⟨fDiag tv (m-4),fDiag_lt4 tv _⟩:Fin 4)=⟨3-b0.val,by omega⟩ :=
     Fin.ext (fDiag_trans_neg hm v.2.1 (by omega) (by omega))
   have htb1:(⟨fDiag tv (m-3),fDiag_lt4 tv _⟩:Fin 4)=⟨3-b1.val,by omega⟩ :=
     Fin.ext (fDiag_trans_neg hm v.2.1 (by omega) (by omega))
   have htb2:(⟨fDiag tv m,fDiag_lt4 tv _⟩:Fin 4)=⟨3-b2.val,by omega⟩ :=
     Fin.ext (fDiag_trans_neg hm v.2.1 (by omega) (by omega))
   have htb3:(⟨fDiag tv (m+3),fDiag_lt4 tv _⟩:Fin 4)=⟨3-b3.val,by omega⟩ :=
     Fin.ext (fDiag_trans_neg hm v.2.1 (by omega) (by omega))
   let bl0:=Type1_tr_ok hm htv
   let bl:TRASet ⟨3-b0.val,by omega⟩ ⟨3-b1.val,by omega⟩ ⟨3-b2.val,by omega⟩ ⟨3-b3.val,by omega⟩ :=
     ⟨(tv ⟨4,by omega⟩ ⟨m-1,by omega⟩,tv ⟨3,by omega⟩ ⟨m-1,by omega⟩,
       tv ⟨2,by omega⟩ ⟨m-2,by omega⟩,tv ⟨2,by omega⟩ ⟨m-1,by omega⟩,
       tv ⟨1,by omega⟩ ⟨m-2,by omega⟩,tv ⟨1,by omega⟩ ⟨m-1,by omega⟩,
       tv ⟨0,by omega⟩ ⟨m-4,by omega⟩,tv ⟨0,by omega⟩ ⟨m-3,by omega⟩,
       tv ⟨0,by omega⟩ ⟨m-2,by omega⟩,tv ⟨0,by omega⟩ ⟨m-1,by omega⟩),
      by rwa [← htb0,← htb1,← htb2,← htb3]⟩
   let br:TSet (m-7) b3 :=
     ⟨fun z=>rot180 v.1 ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩,Type1_br_isT hm v.2⟩
   ⟨⟨(b0,b1,b2,b3),hb.1,hb.2.1,hb.2.2.1⟩,tl,tr,bl,br⟩
 invFun s :=
   ⟨glue1 m s.1.1.1 s.1.1.2.1 s.1.1.2.2.1 s.1.1.2.2.2 s.2.1.1 s.2.2.1.1 s.2.2.2.1.1 s.2.2.2.2.1,
    glue1_isType1 hm s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2⟩
 left_inv v:=by
   ext i j
   have hb:=Type1_bands hm v.2
   have hf:=Type1_forced_cells hm v.2
   have hlt1:i.val < m:=i.isLt
   have hlt2:j.val < m:=j.isLt
   let tr0:FreeA10:=(v.1 ⟨4,by omega⟩ ⟨m-1,by omega⟩,v.1 ⟨3,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨2,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨1,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     v.1 ⟨0,by omega⟩ ⟨m-4,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-3,by omega⟩,
     v.1 ⟨0,by omega⟩ ⟨m-2,by omega⟩,v.1 ⟨0,by omega⟩ ⟨m-1,by omega⟩)
   let tv0:=trans_neg v.1
   let bl0:FreeA10:=(tv0 ⟨4,by omega⟩ ⟨m-1,by omega⟩,tv0 ⟨3,by omega⟩ ⟨m-1,by omega⟩,
     tv0 ⟨2,by omega⟩ ⟨m-2,by omega⟩,tv0 ⟨2,by omega⟩ ⟨m-1,by omega⟩,
     tv0 ⟨1,by omega⟩ ⟨m-2,by omega⟩,tv0 ⟨1,by omega⟩ ⟨m-1,by omega⟩,
     tv0 ⟨0,by omega⟩ ⟨m-4,by omega⟩,tv0 ⟨0,by omega⟩ ⟨m-3,by omega⟩,
     tv0 ⟨0,by omega⟩ ⟨m-2,by omega⟩,tv0 ⟨0,by omega⟩ ⟨m-1,by omega⟩)
   dsimp only [glue1]
   by_cases htl:i.val+j.val < m-6
   · rw [dif_pos htl]
   · rw [dif_neg htl]
     by_cases hbr:m+5 < i.val+j.val
     · rw [dif_pos hbr];dsimp [rot180]
       have ei:m-1-(m-1-i.val)=i.val:=by omega
       have ej:m-1-(m-1-j.val)=j.val:=by omega
       simp [ei,ej]
     · rw [dif_neg hbr]
       by_cases htr:i.val ≤ 4/\m-4 ≤ j.val/\(getFreeA tr0 i.val (j.val-(m-6))).isSome
       · rw [dif_pos htr]
         rcases htr with ⟨hi4,hj4,hsome⟩
         have hc:i.val=0\/i.val=1\/i.val=2\/i.val=3\/i.val=4:=by omega
         have hd:j.val-(m-6)=2\/j.val-(m-6)=3\/j.val-(m-6)=4\/j.val-(m-6)=5:=by omega
         rcases hc with hi0|hi0|hi0|hi0|hi0 <;> rcases hd with hj0|hj0|hj0|hj0 <;>
           simp [hi0,hj0,getFreeA,tr0] at hsome ⊢
         all_goals (first|rfl|exact congrArg Fin.val (congrArg₂ v.1 (Fin.ext (by dsimp;try omega)) (Fin.ext (by dsimp;try omega))))
       · rw [dif_neg htr]
         by_cases hbl:m-4 ≤ i.val/\j.val ≤ 4/\(getFreeA bl0 j.val (i.val-(m-6))).isSome
         · rw [dif_pos hbl]
           rcases hbl with ⟨hi4,hj4,hsome⟩
           have hc:j.val=0\/j.val=1\/j.val=2\/j.val=3\/j.val=4:=by omega
           have hd:i.val-(m-6)=2\/i.val-(m-6)=3\/i.val-(m-6)=4\/i.val-(m-6)=5:=by omega
           rcases hc with hj0|hj0|hj0|hj0|hj0 <;> rcases hd with hi0|hi0|hi0|hi0 <;>
             simp [hi0,hj0,getFreeA,bl0,tv0,trans_neg] at hsome ⊢
           all_goals { rw [show ∀ x:Fin 4,3-(3-x.val)=x.val from fun x=>by have:=x.isLt;omega];exact congrArg Fin.val (congrArg₂ v.1 (Fin.ext (by dsimp;try omega)) (Fin.ext (by dsimp;try omega))) }
         · rw [dif_neg hbl]
           by_cases hid:InDm m i.val j.val
           · rw [← entM_val v.1 hlt1 hlt2]
             split_ifs with hs1 hs2 hs3
             · exact (hb.2.2.2.1 i.val j.val hid (by omega) hs1).symm
             · exact (hb.2.2.2.2.1 i.val j.val hid (by omega) hs2).symm
             · exact (hb.2.2.2.2.2.1 i.val j.val hid (by omega) hs3).symm
             · exact (hb.2.2.2.2.2.2 i.val j.val hid (by omega) (by omega)).symm
           · have hunc:=Type1_uncovered hm hlt1 hlt2 tr0 bl0 htl hbr htr hbl hid
             rcases hunc with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ |
                              ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨hm7,h1,h2⟩|⟨hm7,h1,h2⟩
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.1];split_ifs <;> [rfl;omega;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.1];split_ifs <;> [rfl;omega;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.1];split_ifs <;> [omega;rfl;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.1];split_ifs <;> [rfl;omega;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.1];split_ifs <;> [rfl;omega;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.1];split_ifs <;> [omega;rfl;omega;omega]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.2.1];split_ifs <;> [omega;omega;omega;rfl]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.2.2.1];split_ifs <;> [omega;omega;omega;rfl]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.2.2.2.1];split_ifs <;> [omega;omega;omega;rfl]
             · rw [← entM_val v.1 hlt1 hlt2,h1,h2,hf.2.2.2.2.2.2.2.2.2.1];split_ifs <;> [omega;omega;omega;rfl]
             · subst hm7;rw [← entM_val v.1 hlt1 hlt2,h1,h2,(hf.2.2.2.2.2.2.2.2.2.2 rfl).1];split_ifs <;> [omega;omega;omega;rfl]
             · subst hm7;rw [← entM_val v.1 hlt1 hlt2,h1,h2,(hf.2.2.2.2.2.2.2.2.2.2 rfl).2];split_ifs <;> [omega;omega;omega;rfl]
 right_inv s:=by
   rcases s with ⟨⟨⟨b0,b1,b2,b3⟩,h01,h12,h23⟩,tl,tr,bl,br⟩
   let g:=glue1 m b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1
   have hb_eq : ∀ k s,m-6 ≤ k->k ≤ m+5->s=k-(m-6) ->
       k / 2 < m->k-k / 2 < m ->
       (⟨fDiag g k,fDiag_lt4 g _⟩:Fin 4) =
         if s ≤ 2 then b0 else if s ≤ 5 then b1 else if s ≤ 8 then b2 else b3:=by
     intro k s hk1 hk2 hs hk_a hk_b
     dsimp only [fDiag]
     have hnot_tr : ¬ (k / 2 ≤ 4/\m-4 ≤ k-k / 2/\(getFreeA tr.1 (k / 2) (k-k / 2-(m-6))).isSome):=by
       rintro ⟨h1,h2,hsome⟩
       cases hget:getFreeA tr.1 (k / 2) (k-k / 2-(m-6)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeA_bounds hget;omega
     have hnot_bl : ¬ (m-4 ≤ k / 2/\k-k / 2 ≤ 4/\(getFreeA bl.1 (k-k / 2) (k / 2-(m-6))).isSome):=by
       rintro ⟨h1,h2,hsome⟩
       cases hget:getFreeA bl.1 (k-k / 2) (k / 2-(m-6)) with
       | none=>rw [hget] at hsome;contradiction
       | some x=>have:=getFreeA_bounds hget;omega
     apply Fin.ext
     change entM g (k / 2) (k-k / 2)=_
     rw [entM_glue1_band hm b0 b1 b2 b3 tl.1 tr.1 bl.1 br.1 hk_a hk_b (by omega) (by omega) hnot_tr hnot_bl]
     dsimp [bandVal1]
     have hs_eq:k / 2+(k-k / 2)-(m-6)=s:=by omega
     rw [hs_eq]
     split_ifs <;> rfl
   have hb0_eq:=hb_eq (m-4) 2 (by omega) (by omega) (by omega) (by omega) (by omega)
   have hb1_eq:=hb_eq (m-3) 3 (by omega) (by omega) (by omega) (by omega) (by omega)
   have hb2_eq:=hb_eq m 6 (by omega) (by omega) (by omega) (by omega) (by omega)
   have hb3_eq:=hb_eq (m+3) 9 (by omega) (by omega) (by omega) (by omega) (by omega)
   simp only [show (2 ≤ 2) by omega,↓reduceIte,show ¬(3 ≤ 2) by omega,show (3 ≤ 5) by omega,
              show ¬(6 ≤ 2) by omega,show ¬(6 ≤ 5) by omega,show (6 ≤ 8) by omega,
              show ¬(9 ≤ 2) by omega,show ¬(9 ≤ 5) by omega,show ¬(9 ≤ 8) by omega] at hb0_eq hb1_eq hb2_eq hb3_eq
   have hp_eq:(⟨(⟨fDiag g (m-4),fDiag_lt4 g _⟩,⟨fDiag g (m-3),fDiag_lt4 g _⟩,
                   ⟨fDiag g m,fDiag_lt4 g _⟩,⟨fDiag g (m+3),fDiag_lt4 g _⟩),
       (Type1_bands hm (glue1_isType1 hm h01 h12 h23 tl tr bl br)).1,
       (Type1_bands hm (glue1_isType1 hm h01 h12 h23 tl tr bl br)).2.1,
       (Type1_bands hm (glue1_isType1 hm h01 h12 h23 tl tr bl br)).2.2.1⟩ :
       { b:Fin 4 × Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2 }) =
       ⟨(b0,b1,b2,b3),h01,h12,h23⟩ :=
     Subtype.ext (Prod.ext hb0_eq (Prod.ext hb1_eq (Prod.ext hb2_eq hb3_eq)))
   have htl_eq:(fun z:Tri (m-6)=>g ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)=tl.1:=by
     ext z;dsimp only [g,glue1];rw [dif_pos z.2]
   have htr_eq:(g ⟨4,by omega⟩ ⟨m-1,by omega⟩,g ⟨3,by omega⟩ ⟨m-1,by omega⟩,
       g ⟨2,by omega⟩ ⟨m-2,by omega⟩,g ⟨2,by omega⟩ ⟨m-1,by omega⟩,
       g ⟨1,by omega⟩ ⟨m-2,by omega⟩,g ⟨1,by omega⟩ ⟨m-1,by omega⟩,
       g ⟨0,by omega⟩ ⟨m-4,by omega⟩,g ⟨0,by omega⟩ ⟨m-3,by omega⟩,
       g ⟨0,by omega⟩ ⟨m-2,by omega⟩,g ⟨0,by omega⟩ ⟨m-1,by omega⟩)=tr.1:=by
     rcases tr with ⟨⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩,_⟩
     have hval : ∀ (r c:ℕ) (hr:r < 7) (hc:c < 6),(r=0\/4 ≤ c)->g ⟨r,by omega⟩ ⟨m-6+c,by omega⟩ =
         ((match getFreeA (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) r c with
           | some x=>x
           | none=>⟨bandVal1 b0.val b1.val b2.val b3.val (r+c),by dsimp [bandVal1];split_ifs <;> simp⟩)):=by
       intro r c hr hc hrc
       apply Fin.ext
       rw [← entM_val g (by omega) (by omega),entM_glue1_tr_slice hm b0 b1 b2 b3 tl.1 (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) bl.1 br.1 hr hc (by rintro ⟨h1,h2,_⟩;omega)]
       cases getFreeA (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) r c <;> rfl
     have e1:m-1=m-6+5:=by omega
     have e2:m-2=m-6+4:=by omega
     have e3:m-3=m-6+3:=by omega
     have e4:m-4=m-6+2:=by omega
     simp only [Prod.mk.injEq]
     refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
     · convert hval 4 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 3 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 2 4 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 2 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 1 4 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 1 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 0 2 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e4|rfl
     · convert hval 0 3 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e3|rfl
     · convert hval 0 4 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 0 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
   have hbl_eq:(trans_neg g ⟨4,by omega⟩ ⟨m-1,by omega⟩,trans_neg g ⟨3,by omega⟩ ⟨m-1,by omega⟩,
       trans_neg g ⟨2,by omega⟩ ⟨m-2,by omega⟩,trans_neg g ⟨2,by omega⟩ ⟨m-1,by omega⟩,
       trans_neg g ⟨1,by omega⟩ ⟨m-2,by omega⟩,trans_neg g ⟨1,by omega⟩ ⟨m-1,by omega⟩,
       trans_neg g ⟨0,by omega⟩ ⟨m-4,by omega⟩,trans_neg g ⟨0,by omega⟩ ⟨m-3,by omega⟩,
       trans_neg g ⟨0,by omega⟩ ⟨m-2,by omega⟩,trans_neg g ⟨0,by omega⟩ ⟨m-1,by omega⟩)=bl.1:=by
     rcases bl with ⟨⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩,_⟩
     have htg:=glue1_trans_neg hm b0 b1 b2 b3 tl.1 tr.1 (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) br.1
     have hval : ∀ (r c:ℕ) (hr:r < 7) (hc:c < 6),(r=0\/4 ≤ c)->trans_neg g ⟨r,by omega⟩ ⟨m-6+c,by omega⟩ =
         ((match getFreeA (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) r c with
           | some x=>x
           | none=>⟨bandVal1 (3-b0.val) (3-b1.val) (3-b2.val) (3-b3.val) (r+c),by dsimp [bandVal1];split_ifs <;> omega⟩)):=by
       intro r c hr hc hrc
       apply Fin.ext
       rw [← entM_val (trans_neg g) (by omega) (by omega),htg,
           entM_glue1_tr_slice hm _ _ _ _ _ (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) tr.1 _ hr hc (by rintro ⟨h1,h2,_⟩;omega)]
       cases getFreeA (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) r c <;> rfl
     have e1:m-1=m-6+5:=by omega
     have e2:m-2=m-6+4:=by omega
     have e3:m-3=m-6+3:=by omega
     have e4:m-4=m-6+2:=by omega
     simp only [Prod.mk.injEq]
     refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
     · convert hval 4 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 3 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 2 4 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 2 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 1 4 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 1 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
     · convert hval 0 2 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e4|rfl
     · convert hval 0 3 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e3|rfl
     · convert hval 0 4 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e2|rfl
     · convert hval 0 5 (by omega) (by omega) (by omega) using 2 <;> first|exact Fin.ext e1|rfl
   have hbr_eq:(fun z:Tri (m-7)=>rot180 g ⟨z.1.1.val,by have:=z.2;omega⟩ ⟨z.1.2.val,by have:=z.2;omega⟩)=br.1:=by
     ext z;dsimp only [rot180,g,glue1]
     have hz:=z.2
     rw [dif_neg (by omega),dif_pos (by omega)]
     apply congrArg (fun x=>(br.1 x).val)
     apply Subtype.ext
     apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
   exact Sigma.ext hp_eq (Type1_fiber_heq hb0_eq hb1_eq hb2_eq hb3_eq _ _ _ _ _ _ _ _ htl_eq htr_eq hbl_eq hbr_eq)
open Classical in
theorem Type0_card (m:ℕ) (hm:7 ≤ m) :
   Fintype.card { v:Grid m // IsType0 m v } = 876 * w (m-5) ^ 2:=by
 rw [Fintype.card_congr (Type0_equiv m hm),Fintype.card_sigma]
 have hterm : ∀ b : { b:Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2 },
     Fintype.card (TSet (m-5) b.1.1 × TRBSet b.1.1 b.1.2.1 b.1.2.2 ×
       TRBSet ⟨3-b.1.1.val,by omega⟩ ⟨3-b.1.2.1.val,by omega⟩ ⟨3-b.1.2.2.val,by omega⟩ ×
       TSet (m-5) b.1.2.2) =
     NB_fast (b.1.2.1-b.1.1).val (b.1.2.2-b.1.1).val *
     NB_fast (-(b.1.2.1-b.1.1)).val (-(b.1.2.2-b.1.1)).val * w (m-5) ^ 2:=by
   intro b
   simp only [Fintype.card_prod,TSet_card,TRBSet_card,neg_sub_eq,neg_sub]
   ring
 simp_rw [hterm,← Finset.sum_mul,BeltB_total_sum]
open Classical in
theorem Type1_card (m:ℕ) (hm:7 ≤ m) :
   Fintype.card { v:Grid m // IsType1 m v } = 25792 * w (m-6) * w (m-7):=by
 rw [Fintype.card_congr (Type1_equiv m hm),Fintype.card_sigma]
 have hterm : ∀ b : { b:Fin 4 × Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2 },
     Fintype.card (TSet (m-6) b.1.1 × TRASet b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 ×
       TRASet ⟨3-b.1.1.val,by omega⟩ ⟨3-b.1.2.1.val,by omega⟩
              ⟨3-b.1.2.2.1.val,by omega⟩ ⟨3-b.1.2.2.2.val,by omega⟩ ×
       TSet (m-7) b.1.2.2.2) =
     NA_fast (b.1.2.1-b.1.1).val (b.1.2.2.1-b.1.1).val (b.1.2.2.2-b.1.1).val *
     NA_fast (-(b.1.2.1-b.1.1)).val (-(b.1.2.2.1-b.1.1)).val (-(b.1.2.2.2-b.1.1)).val *
     (w (m-6) * w (m-7)):=by
   intro b
   simp only [Fintype.card_prod,TSet_card,TRASet_card,neg_sub_eq,neg_sub]
   ring
 trans (∑ b : { b:Fin 4 × Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2 },
     NA_fast (b.1.2.1-b.1.1).val (b.1.2.2.1-b.1.1).val (b.1.2.2.2-b.1.1).val *
     NA_fast (-(b.1.2.1-b.1.1)).val (-(b.1.2.2.1-b.1.1)).val (-(b.1.2.2.2-b.1.1)).val *
     (w (m-6) * w (m-7)))
 · convert Finset.sum_congr rfl fun b _=>hterm b
 · rw [← Finset.sum_mul]
   rw [show (∑ i : { b:Fin 4 × Fin 4 × Fin 4 × Fin 4 // b.1 ≠ b.2.1/\b.2.1 ≠ b.2.2.1/\b.2.2.1 ≠ b.2.2.2 },
       NA_fast (i.1.2.1-i.1.1).val (i.1.2.2.1-i.1.1).val (i.1.2.2.2-i.1.1).val *
       NA_fast (-(i.1.2.1-i.1.1)).val (-(i.1.2.2.1-i.1.1)).val (-(i.1.2.2.2-i.1.1)).val)=25792 by
     convert BeltA_total_sum]
   ring
open Classical in
theorem card_good_ge7 (n:ℕ) (hn:6 ≤ n) :
   a n=2 * (2 * 25792 * w (n-5) * w (n-6)+876 * w (n-4) ^ 2):=by
 have ha:a n=Fintype.card { v:Grid (n+1) // GoodM (n+1) v } := by
   rw [a,Fintype.card_subtype]
   congr 1
   ext v
   simp only [Finset.mem_filter,Finset.mem_univ,true_and]
   exact good_iff_goodM v
 rw [ha,Fintype.card_congr (GoodM_equiv_sum (n+1) (by omega)),Fintype.card_sum]
 rw [Fintype.card_congr (Good_AD_equiv_sum (n+1) (by omega)),Fintype.card_sum,Fintype.card_sum]
 rw [← Fintype.card_congr (rot180_type1_equiv (n+1) (by omega))]
 rw [Type0_card (n+1) (by omega),Type1_card (n+1) (by omega)]
 have e4:(n+1)-5=n-4:=by omega
 have e5:(n+1)-6=n-5:=by omega
 have e6:(n+1)-7=n-6:=by omega
 rw [e4,e5,e6]
 ring
theorem a_6_eq:a 6=484704:=by
 rw [card_good_ge7 6 (by omega)]
 rfl
theorem a_7_eq:a 7=3270240:=by
 rw [card_good_ge7 7 (by omega)]
 rfl
theorem a_8_eq:a 8=11893600:=by
 rw [card_good_ge7 8 (by omega)]
 rfl
theorem rec_gt_7 (h5:a 5=118936) : ∀ n > 7,(a n:ℤ)=100 * a (n-3):=by
 intro n hn
 by_cases hn8:n=8
 · subst hn8
   rw [a_8_eq,show (8-3:ℕ)=5 by rfl,h5]
   norm_num
 · have hn9:9 ≤ n:=by omega
   rw [card_good_ge7 n (by omega),card_good_ge7 (n-3) (by omega)]
   have e4:n-4=(n-3-4)+3:=by omega
   have e5:n-5=(n-3-5)+3:=by omega
   have e6:n-6=(n-3-6)+3:=by omega
   rw [e4,e5,e6,w_step,w_step,w_step]
   push_cast
   ring
theorem main_of_base (h1:a 1=256) (h2:a 2=1060) (h3:a 3=5136)
   (h4:a 4=32920) (h5:a 5=118936) :
   (PowerSeries.mk fun n=>if n=0 then (0:ℚ) else (a n:ℚ)) * (1-100 * PowerSeries.X ^ 3) =
     4 * PowerSeries.X * (64+265 * PowerSeries.X+1284 * PowerSeries.X ^ 2 +
       1830 * PowerSeries.X ^ 3+3234 * PowerSeries.X ^ 4-7224 * PowerSeries.X ^ 5 -
       5440 * PowerSeries.X ^ 6) /\
   ∀ n > 7,(a n:ℤ)=100 * a (n-3):=by
 have hrec:=rec_gt_7 h5
 refine ⟨?_,hrec⟩
 have h6:a 6=484704:=a_6_eq
 have h7:a 7=3270240:=a_7_eq
 have hrhs:(4:PowerSeries ℚ) * PowerSeries.X *
     (64+265 * PowerSeries.X+1284 * PowerSeries.X ^ 2 +
       1830 * PowerSeries.X ^ 3+3234 * PowerSeries.X ^ 4-7224 * PowerSeries.X ^ 5 -
       5440 * PowerSeries.X ^ 6) =
     PowerSeries.C 256 * PowerSeries.X+PowerSeries.C 1060 * PowerSeries.X ^ 2 +
     PowerSeries.C 5136 * PowerSeries.X ^ 3+PowerSeries.C 7320 * PowerSeries.X ^ 4 +
     PowerSeries.C 12936 * PowerSeries.X ^ 5-PowerSeries.C 28896 * PowerSeries.X ^ 6 -
     PowerSeries.C 21760 * PowerSeries.X ^ 7:=by
   simp only [map_ofNat]
   ring
 have hlhs:(PowerSeries.mk fun n=>if n=0 then (0:ℚ) else (a n:ℚ)) *
     (1-100 * PowerSeries.X ^ 3) =
     (PowerSeries.mk fun n=>if n=0 then (0:ℚ) else (a n:ℚ)) -
     PowerSeries.C 100 * ((PowerSeries.mk fun n=>if n=0 then (0:ℚ) else (a n:ℚ)) *
       PowerSeries.X ^ 3):=by
   rw [mul_sub,mul_one,← map_ofNat PowerSeries.C 100]
   ring
 rw [hlhs,hrhs]
 ext n
 have hmulX : ∀ (p:PowerSeries ℚ) (k:ℕ),
     PowerSeries.coeff k (p * PowerSeries.X ^ 3) =
       if k < 3 then 0 else PowerSeries.coeff (k-3) p:=by
   intro p k
   have ha1:Finset.HasAntidiagonal.antidiagonal 1 = {(0,1),(1,0)} := rfl
   have ha2:Finset.HasAntidiagonal.antidiagonal 2 = {(0,2),(1,1),(2,0)} := rfl
   rcases k with _|_|_|k
   · simp [PowerSeries.coeff_mul,PowerSeries.coeff_X_pow]
   · simp [PowerSeries.coeff_mul,PowerSeries.coeff_X_pow,ha1]
   · simp [PowerSeries.coeff_mul,PowerSeries.coeff_X_pow,ha2]
   · simp only [show ¬(k+1+1+1 < 3) by omega,↓reduceIte,
       show k+1+1+1-3=k by omega]
     exact PowerSeries.coeff_mul_X_pow p 3 k
 simp only [map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_X,
   PowerSeries.coeff_X_pow,hmulX,PowerSeries.coeff_C,PowerSeries.coeff_mk]
 rcases n with _|_|_|_|_|_|_|_|n
 · norm_num
 · norm_num [h1]
 · norm_num [h2]
 · norm_num [h3]
 · norm_num [h1,h4]
 · norm_num [h2,h5]
 · norm_num [h3,h6]
 · norm_num [h4,h7]
 · have hgt:n+8 > 7:=by omega
   have hr:(a (n+8):ℚ)=100 * (a (n+8-3):ℚ):=by
     have:=hrec (n+8) hgt
     exact_mod_cast this
   have h1n : ¬ n+1+1+1+1+1+1+1+1=1:=by omega
   have h2n : ¬ n+1+1+1+1+1+1+1+1=2:=by omega
   have h4n : ¬ n+1+1+1+1+1+1+1+1=4:=by omega
   have h5n : ¬ n+1+1+1+1+1+1+1+1=5:=by omega
   have h6n : ¬ n+1+1+1+1+1+1+1+1=6:=by omega
   have h7n : ¬ n+1+1+1+1+1+1+1+1=7:=by omega
   have h0n : ¬ n+1+1+1+1+1+1+1+1=0:=by omega
   have hlt3 : ¬ n+1+1+1+1+1+1+1+1 < 3:=by omega
   have h0n3 : ¬ n+1+1+1+1+1+1+1+1-3=0:=by omega
   simp only [h0n,h1n,h2n,h4n,h5n,h6n,h7n,hlt3,h0n3,↓reduceIte,mul_zero,
     add_zero,sub_zero]
   rw [show n+1+1+1+1+1+1+1+1=n+8 by omega] at hr
   rw [show n+1+1+1+1+1+1+1+1=n+8 by omega]
   rw [hr]
   ring
end OMA.S_oeis_a206198.PartA
theorem OMA.solution:type_of% @OMA.S_oeis_a206198.main :=
 OMA.S_oeis_a206198.PartA.main_of_base
   OMA.S_oeis_a206198.a_1_eq
   OMA.S_oeis_a206198.a_2_eq
   OMA.S_oeis_a206198.a_3_eq
   OMA.S_oeis_a206198.a_4_eq
   OMA.S_oeis_a206198.a_5_eq
