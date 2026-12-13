import OMAReductions.R_oeis_a146126_R1_H1_R1

-- Step oeis-a146126.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a146126.R1.H1.R1
-- Credit: @circular-reference-101
-- The certificates below are the width-7, 8 and 9 parts of @galgantar's direct proof in
-- PR #139330, pruned to the declarations needed for a 7, a 8 and a 9.
/- The Northwest encoding lemmas below are reproduced from the accepted reduction
   under a local namespace because the source declarations are private. -/
namespace A146126NW
open Finset OMA.S_oeis_a146126
abbrev Grid (r c:ℕ):=Finset (Fin r × Fin c)
def window (n r c:ℕ):Grid n n :=
  univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)
def Wu {n:ℕ} (s:Grid n n):Prop :=
  ∀ p,∃ q,Adj p q ∧ (q ∈ s ↔ p ∈ s)
def validMask {n:ℕ} (s:Grid n n):Prop :=
  (∀ r ≤ 2,∀ c ≤ 2,(window n r c ∩ s).card=5) ∧ Wu s
def keep {n:ℕ} (s:Fin 3) (i:Fin n):Prop:=s.val ≤ i.val ∧ i.val + (2-s.val)<n
instance {n} (s:Fin 3) (i:Fin n):Decidable (keep s i):=by unfold keep; infer_instance
def Blocks {r c:ℕ} (S:Grid r c):Prop:=∀ u v:Fin 3,
  (S.filter (fun p => keep u p.1 ∧ keep v p.2)).card=5
instance {r c} (S:Grid r c):Decidable (Blocks S):=by unfold Blocks; infer_instance
theorem block_iff {n:ℕ} (hn:4≤n) (s:Grid n n):Blocks s ↔
    ∀ r ≤ 2,∀ c ≤ 2,((window n r c) ∩ s).card=5:=by
  have eq (u v:Fin 3):s.filter (fun p => keep u p.1 ∧ keep v p.2) =
      window n u.val v.val ∩ s:=by
    ext p
    simp only [mem_filter,window,mem_inter,mem_univ,true_and,keep]
    have:=u.isLt; have:=v.isLt
    grind
  constructor
  · intro hb r hr c hc
    exact (congrArg card (eq ⟨r,by omega⟩ ⟨c,by omega⟩)).symm.trans (hb _ _)
  · intro hb r c
    rw [eq]
    exact hb _ (by omega) _ (by omega)
def near (r:ℕ) (j:Fin 2):Fin (r+4):=⟨j.val,by omega⟩
def far (r:ℕ) (j:Fin 2):Fin (r+4):=⟨r+2+j.val,by omega⟩
def cell {r c} (S:Grid r c) (i:Fin r) (j:Fin c):ℤ :=
  if (i,j) ∈ S then 1 else 0
def scan {r:ℕ} (u:Fin 3) (f:Fin (r+4)→ℤ):ℤ :=
  ∑ i,if keep u i then f i else 0
def block {r c} (S:Grid (r+4) (c+4)) (u v:Fin 3):ℤ :=
  scan u (fun i => scan v (cell S i))
theorem Zr {r c} (S:Grid (r+4) (c+4)) (u v:Fin 3) :
    block S u v=((S.filter (fun p => keep u p.1 ∧ keep v p.2)).card:ℤ):=by
  classical
  let P (p:Fin (r+4) × Fin (c+4)):=p ∈ S ∧ keep u p.1 ∧ keep v p.2
  have he:univ.filter P=S.filter (fun p => keep u p.1 ∧ keep v p.2):=by ext p; simp [P]
  rw [←he,←sum_boole,Fintype.sum_prod_type]
  unfold block scan cell
  apply sum_congr rfl
  intro i _
  by_cases hi:keep u i
  · simp only [hi,if_true]
    apply sum_congr rfl
    intro j _
    by_cases hj:keep v j <;> by_cases hm:(i,j)∈S <;> simp [hj,hm]
  · simp [hi]
theorem scan_sub {r} (u:Fin 3) (f g:Fin (r+4)→ℤ) :
    scan u f - scan u g=scan u (fun i => f i-g i):=by
  unfold scan
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all
theorem scan_step {r} (v:Fin 2) (f:Fin (r+4)→ℤ) :
    scan v.succ f - scan v.castSucc f=f (far r v) - f (near r v):=by
  unfold scan
  rw [←sum_sub_distrib]
  calc
    _=∑ i,((if i=far r v then f i else 0) - (if i=near r v then f i else 0)):=by
      apply sum_congr rfl
      intro i _
      simp only [keep,near,far,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> omega
    _=_:=by simp [sum_sub_distrib]
def Yb {r c} (S:Grid (r+4) (c+4)):Prop :=
  block S 0 0=5 ∧
  (∀ j:Fin 2,scan 0 (fun i => cell S i (far c j))=scan 0 (fun i => cell S i (near c j))) ∧
  (∀ i:Fin 2,scan 0 (cell S (far r i))=scan 0 (cell S (near r i))) ∧
  ∀ i j:Fin 2,cell S (far r i) (far c j) + cell S (near r i) (near c j) =
    cell S (far r i) (near c j) + cell S (near r i) (far c j)
theorem col_step {r c} (S:Grid (r+4) (c+4)) (u:Fin 3) (j:Fin 2) :
    block S u j.succ - block S u j.castSucc =
      scan u (fun i => cell S i (far c j)) - scan u (fun i => cell S i (near c j)):=by
  unfold block
  rw [scan_sub,scan_sub]
  simp only [scan_step]
theorem row_step {r c} (S:Grid (r+4) (c+4)) (v:Fin 3) (i:Fin 2) :
    block S i.succ v - block S i.castSucc v =
      scan v (cell S (far r i)) - scan v (cell S (near r i)):=scan_step i _
theorem WV {r c} (S:Grid (r+4) (c+4)) (i j:Fin 2) :
    (block S i.succ j.succ - block S i.succ j.castSucc) -
      (block S i.castSucc j.succ - block S i.castSucc j.castSucc) =
    (cell S (far r i) (far c j) - cell S (near r i) (far c j)) -
      (cell S (far r i) (near c j) - cell S (near r i) (near c j)):=by
  rw [col_step,col_step,sub_sub_sub_comm,scan_step,scan_step]
theorem Zt {r c} (S:Grid (r+4) (c+4)):Blocks S ↔ Yb S:=by
  have hb:Blocks S ↔ ∀ u v,block S u v=5:=by
    unfold Blocks
    simp only [Zr]
    norm_cast
  rw [hb]
  constructor
  · intro h
    refine ⟨h 0 0,?_,?_,?_⟩
    · intro j
      have ht:=col_step S 0 j
      rw [h,h] at ht
      omega
    · intro i
      have ht:=row_step S 0 i
      rw [h,h] at ht
      omega
    · intro i j
      have ht:=WV S i j
      rw [h,h,h,h] at ht
      omega
  · rintro ⟨h0,hE,hS,hC⟩
    have col0 (j:Fin 2):block S 0 j.succ=block S 0 j.castSucc:=by
      have ht:=col_step S 0 j
      rw [hE] at ht
      omega
    have row0 (i:Fin 2):block S i.succ 0=block S i.castSucc 0:=by
      have ht:=row_step S 0 i
      rw [hS] at ht
      omega
    have step (u:Fin 3) (j:Fin 2):block S u j.succ=block S u j.castSucc:=by
      induction u using Fin.induction with
      | zero => exact col0 j
      | succ i ih =>
        have ht:=WV S i j
        have hc:=hC i j
        omega
    intro u v
    have root (i:Fin 3):block S i 0=5:=by
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact (row0 i).trans ih
    induction v using Fin.induction with
    | zero => exact root u
    | succ j ih => exact (step u j).trans ih
abbrev lead {r:ℕ} (i:Fin (r+2)):Fin (r+4):=i.castAdd 2
abbrev headIndex (r:ℕ) (i:Fin 2):Fin (r+2):=⟨i.val,by omega⟩
theorem scan_zero {r:ℕ} (f:Fin (r+4)→ℤ):scan 0 f=∑ i:Fin (r+2),f (lead i):=by
  unfold scan
  rw [Fin.sum_univ_add (a:=r+2) (b:=2)]
  have hl (i:Fin (r+2)):keep (0:Fin 3) (i.castAdd 2):=by
    simp only [keep,Fin.val_zero,zero_le,Fin.val_castAdd,Nat.sub_zero,true_and]; omega
  have hr (i:Fin 2):¬keep (0:Fin 3) (i.natAdd (r+2)):=by
    simp only [keep,Fin.val_zero,zero_le,Fin.val_natAdd,Nat.sub_zero,true_and]; omega
  simp [hl,hr]
structure Data (r c:ℕ) where
  core:Grid (r+2) (c+2)
  east:Fin 2→Finset (Fin (r+2))
  south:Fin 2→Finset (Fin (c+2))
  deriving DecidableEq
def encode {r c} (S:Grid (r+4) (c+4)):Data r c where
  core:=univ.filter (fun p => (lead p.1,lead p.2) ∈ S)
  east j:=univ.filter (fun i => (lead i,far c j) ∈ S)
  south i:=univ.filter (fun j => (far r i,lead j) ∈ S)
def bit {α:Type*} [DecidableEq α] (s:Finset α) (i:α):ℤ :=
  if i ∈ s then 1 else 0
def corner {r c} (d:Data r c) (i j:Fin 2):ℤ :=
  bit (d.south i) (headIndex c j) + bit (d.east j) (headIndex r i) -
    bit d.core (headIndex r i,headIndex c j)
def entry {r c} (d:Data r c) (i:Fin (r+4)) (j:Fin (c+4)):ℤ :=
  Fin.addCases (m:=r+2) (n:=2)
    (fun i => Fin.addCases (m:=c+2) (n:=2) (fun j => bit d.core (i,j)) (fun j => bit (d.east j) i) j)
    (fun i => Fin.addCases (m:=c+2) (n:=2) (bit (d.south i)) (corner d i) j) i
def decode {r c} (d:Data r c):Grid (r+4) (c+4) :=
  univ.filter (fun p => entry d p.1 p.2=1)
theorem XM {r} (i:Fin 2):far r i=i.natAdd (r+2):=rfl
theorem near_lead {r} (i:Fin 2):near r i=lead (headIndex r i):=rfl
theorem Zo {α:Type*} [DecidableEq α] (s:Finset α) (i:α) :
    bit s i=1 ↔ i ∈ s:=by simp [bit]
theorem WM {r c} (d:Data r c) (x:Fin (r+4)) (y:Fin (c+4)) :
    (x,y) ∈ decode d ↔ entry d x y=1:=by
  exact mem_filter.trans (and_iff_right (mem_univ _))
theorem XD {r c} (d:Data r c):encode (decode d)=d:=by
  cases d with
  | mk core east south =>
    unfold encode
    congr 1
    · apply Finset.ext
      rintro ⟨x,y⟩
      rw [mem_filter,and_iff_right (mem_univ _),WM]
      simpa only [entry,lead,Fin.addCases_left] using Zo core (x,y)
    · funext j
      apply Finset.ext
      intro i
      rw [mem_filter,and_iff_right (mem_univ _),WM]
      simpa only [entry,lead,XM,Fin.addCases_left,Fin.addCases_right] using Zo (east j) i
    · funext i
      apply Finset.ext
      intro j
      rw [mem_filter,and_iff_right (mem_univ _),WM]
      simpa only [entry,lead,XM,Fin.addCases_left,Fin.addCases_right] using Zo (south i) j
theorem read_core {r c} (S:Grid (r+4) (c+4)) (i:Fin (r+2)) (j:Fin (c+2)) :
    bit (encode S).core (i,j)=cell S (lead i) (lead j):=by simp [encode,bit,cell]
theorem read_east {r c} (S:Grid (r+4) (c+4)) (i:Fin (r+2)) (j:Fin 2) :
    bit ((encode S).east j) i=cell S (lead i) (far c j):=by simp [encode,bit,cell]
theorem Vq {r c} (S:Grid (r+4) (c+4)) (i:Fin 2) (j:Fin (c+2)) :
    bit ((encode S).south i) j=cell S (far r i) (lead j):=by simp [encode,bit,cell]
theorem ZH {r c} (S:Grid r c) (i:Fin r) (j:Fin c) :
    cell S i j=0 ∨ cell S i j=1:=by unfold cell; split <;> simp
theorem Xy {r c} (S:Grid (r+4) (c+4)) (h:Blocks S) (i j:Fin 2) :
    corner (encode S) i j=cell S (far r i) (far c j):=by
  have hc:=((Zt S).mp h).2.2.2 i j
  simp only [corner,read_east,Vq,read_core,←near_lead]
  omega
theorem Xz {r c} (S:Grid (r+4) (c+4)) (h:Blocks S):decode (encode S)=S:=by
  ext ⟨x,y⟩
  have eq:entry (encode S) x y=cell S x y:=by
    induction x using Fin.addCases (m:=r+2) (n:=2) with
    | left i =>
      induction y using Fin.addCases (m:=c+2) (n:=2) with
      | left j => simpa only [entry,Fin.addCases_left] using read_core S i j
      | right j => simpa only [entry,Fin.addCases_left,Fin.addCases_right] using (XM j ▸ read_east S i j)
    | right i =>
      induction y using Fin.addCases (m:=c+2) (n:=2) with
      | left j => simpa only [entry,Fin.addCases_left,Fin.addCases_right] using (XM i ▸ Vq S i j)
      | right j => simpa only [entry,Fin.addCases_right] using (by simpa only [XM] using Xy S h i j:corner (encode S) i j=cell S (i.natAdd (r+2)) (j.natAdd (c+2)))
  simp [decode,eq,cell]
def Yc {r c} (d:Data r c) (j:Fin 2):Finset (Fin (r+2)) :=
  univ.filter (fun i => (i,headIndex c j) ∈ d.core)
def coreRow {r c} (d:Data r c) (i:Fin 2):Finset (Fin (c+2)) :=
  univ.filter (fun j => (headIndex r i,j) ∈ d.core)
/-- The finite choices are a core of exactly five cells; each boundary strip
is chosen among subsets with the prescribed popcount. Only the four forced
corner values need to be checked after those choices. -/
def Za {r c} (d:Data r c):Prop :=
  d.core ∈ univ.powersetCard 5 ∧
  (∀ j,d.east j ∈ univ.powersetCard (Yc d j).card) ∧
  (∀ i,d.south i ∈ univ.powersetCard (coreRow d i).card) ∧
  ∀ i j,corner d i j=0 ∨ corner d i j=1
theorem sum_bits {α:Type*} [Fintype α] [DecidableEq α] (s:Finset α) :
    ∑ i,bit s i=(s.card:ℤ):=by simp [bit]
theorem nw_core {r c} (S:Grid (r+4) (c+4)) :
    block S 0 0=((encode S).core.card:ℤ):=by
  rw [block,scan_zero]
  simp_rw [scan_zero,←read_core]
  rw [← Fintype.sum_prod_type (fun p => bit (encode S).core p),sum_bits]
theorem east_edge {r c} (S:Grid (r+4) (c+4)) (j:Fin 2) :
    scan 0 (fun i => cell S i (far c j))=((encode S).east j).card ∧
    scan 0 (fun i => cell S i (near c j))=(Yc (encode S) j).card:=by
  constructor
  · rw [scan_zero]; simp_rw [←read_east]; exact sum_bits _
  · rw [scan_zero,near_lead]; simp_rw [←read_core]
    simp [bit,Yc]
theorem Vy {r c} (S:Grid (r+4) (c+4)) (i:Fin 2) :
    scan 0 (cell S (far r i))=((encode S).south i).card ∧
    scan 0 (cell S (near r i))=(coreRow (encode S) i).card:=by
  constructor
  · rw [scan_zero]; simp_rw [←Vq]; exact sum_bits _
  · rw [scan_zero,near_lead]; simp_rw [←read_core]
    simp [bit,coreRow]
theorem Zj {r c} (S:Grid (r+4) (c+4)) (h:Blocks S):Za (encode S):=by
  obtain ⟨hn,he,hs,_⟩:=(Zt S).mp h
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_,?_,?_⟩
  · rw [nw_core] at hn
    exact_mod_cast hn
  · intro j
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have hx:=he j
    rw [(east_edge S j).1,(east_edge S j).2] at hx
    exact_mod_cast hx
  · intro i
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have hx:=hs i
    rw [(Vy S i).1,(Vy S i).2] at hx
    exact_mod_cast hx
  · intro i j
    rw [Xy S h]
    exact ZH _ _ _
theorem Zs {r c} (d:Data r c) (h:Za d):Blocks (decode d):=by
  obtain ⟨hn,he,hs,hc⟩:=h
  apply (Zt _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · rw [nw_core,XD]
    exact_mod_cast (mem_powersetCard.mp hn).2
  · intro j
    rw [(east_edge _ _).1,(east_edge _ _).2,XD]
    exact_mod_cast (mem_powersetCard.mp (he j)).2
  · intro i
    rw [(Vy _ _).1,(Vy _ _).2,XD]
    exact_mod_cast (mem_powersetCard.mp (hs i)).2
  · intro i j
    have hval:cell (decode d) (far r i) (far c j)=corner d i j:=by
      simp only [cell,WM,XM]
      simp only [entry,Fin.addCases_right]
      rcases hc i j with h | h <;> simp [h]
    have corner_read:=congrArg (fun t => corner t i j) (XD d)
    change corner (encode (decode d)) i j=corner d i j at corner_read
    simp only [corner,Vq,read_east,read_core,←near_lead] at corner_read
    rw [hval]
    unfold corner
    linarith
end A146126NW
namespace A146126
open Finset A146126NW
abbrev Mask (m:ℕ):=Fin (2^m)
def slice {m:ℕ} (v:Mask m):Finset (Fin m) :=
  univ.filter fun j => v.val.testBit j.val=true
@[simp] theorem mem_slice {m:ℕ} (v:Mask m) (j:Fin m) :
    j ∈ slice v ↔ v.val.testBit j.val=true:=by simp [slice]
theorem Vw (m:ℕ):Function.Injective (@slice m):=by
  intro v w h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj:j < m
  · apply Bool.eq_iff_iff.mpr
    simpa using (show (⟨j,hj⟩:Fin m) ∈ slice v ↔ (⟨j,hj⟩:Fin m) ∈ slice w by rw [h])
  · have hv:v.val < 2^j:=lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hw:w.val < 2^j:=lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hv,Nat.testBit_lt_two_pow hw]
theorem Vu (m:ℕ):Function.Bijective (@slice m):=by
  refine ⟨Vw m,?_⟩
  apply (Vw m).surjective_of_finite
  apply Fintype.equivOfCardEq
  simp
abbrev Raw (r:ℕ) :=
  (Fin (r+2)→Mask (r+2)) × (Fin 2→Mask (r+2)) × (Fin 2→Mask (r+2))
def pack {r:ℕ} (A:Fin (r+2)→Mask (r+2))
    (e s:Fin 2→Mask (r+2)):Data r r where
  core:=univ.filter fun p => p.2 ∈ slice (A p.1)
  east j:=slice (e j)
  south i:=slice (s i)
def toData {r:ℕ} (X:Raw r):Data r r:=pack X.1 X.2.1 X.2.2
theorem W5 {r:ℕ} {A B:Fin (r+2)→Mask (r+2)}
    {e f g h:Fin 2→Mask (r+2)}
    (hp:pack A e g=pack B f h):A=B ∧ e=f ∧ g=h:=by
  have hcore:=congrArg Data.core hp
  have he:=congrArg Data.east hp
  have hg:=congrArg Data.south hp
  refine ⟨?_,funext (fun i => (Vu (r+2)).1 (congrFun he i)),
    funext (fun i => (Vu (r+2)).1 (congrFun hg i))⟩
  funext i
  apply (Vu (r+2)).1
  ext j
  have eq:(i,j) ∈ (pack A e g).core ↔ (i,j) ∈ (pack B f h).core:=by rw [hcore]
  simpa [pack] using eq
theorem V7 (r:ℕ):Function.Bijective (@toData r):=by
  constructor
  · rintro ⟨A,e,s⟩ ⟨B,f,t⟩ h
    obtain ⟨rfl,rfl,rfl⟩:=W5 h
    rfl
  · intro D
    let row (i:Fin (r+2)):=univ.filter fun j => (i,j) ∈ D.core
    choose A hA using fun i => (Vu (r+2)).2 (row i)
    choose E hE using fun j => (Vu (r+2)).2 (D.east j)
    choose S hS using fun i => (Vu (r+2)).2 (D.south i)
    refine ⟨(A,E,S),?_⟩
    change pack A E S=D
    cases D with
    | mk core east south =>
      unfold pack
      congr 1
      · ext p; simp [hA,row]
      · exact funext hE
      · exact funext hS
def Win {r:ℕ} (X:Raw r):Prop :=
  Za (toData X) ∧ Wu (decode (toData X))
theorem source_raw_count (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4)=Nat.card {X:Raw r // Win X}:=by
  rw [SquareWindows.source_binary_count (by omega:4 ≤ r+4)]
  let equiv:=Equiv.ofBijective (@toData r) (V7 r)
  let e:{d:Data r r // Za d ∧ Wu (decode d)} ≃
      {S:Grid (r+4) (r+4) // validMask S} :=
    { toFun:=fun d => ⟨decode d.val,(block_iff (by omega) _).mp (Zs _ d.prop.1),d.prop.2⟩
      invFun:=fun S =>
        have hb:Blocks S.val:=(block_iff (by omega) _).mpr S.prop.1
        ⟨encode S.val,Zj _ hb,by rw [Xz _ hb]; exact S.prop.2⟩
      left_inv:=fun d => Subtype.ext (XD d.val)
      right_inv:=fun S => Subtype.ext (Xz _ ((block_iff (by omega) _).mpr S.prop.1)) }
  exact Nat.card_congr (e.symm.trans ((equiv.subtypeEquiv (fun X => (Iff.rfl :
    Win X ↔ Za (toData X) ∧ Wu (decode (toData X))))).symm))
def gridSlice (m:ℕ) (b:Mask (m*m)):Grid m m :=
  (slice b).map (finProdFinEquiv.symm.toEmbedding)
@[simp] theorem mem_gridSlice (m:ℕ) (b:Mask (m*m)) (i j:Fin m) :
    (i,j) ∈ gridSlice m b ↔ b.val.testBit (i.val*m+j.val)=true:=by
  rw [gridSlice,Finset.mem_map_equiv,mem_slice]
  simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
theorem Wv (m:ℕ):Function.Bijective (gridSlice m) :=
  (Equiv.finsetCongr finProdFinEquiv.symm).bijective.comp (Vu (m*m))
abbrev RawFlat (r:ℕ):=Mask ((r+2)*(r+2)) ×
  (Mask (r+2) × Mask (r+2)) × (Mask (r+2) × Mask (r+2))
def flatData {r:ℕ} (X:RawFlat r):Data r r where
  core:=gridSlice (r+2) X.1
  east:=![slice X.2.1.1,slice X.2.1.2]
  south:=![slice X.2.2.1,slice X.2.2.2]
theorem X0 (r:ℕ):Function.Bijective (@flatData r):=by
  constructor
  · rintro ⟨b,⟨e,f⟩,⟨s,t⟩⟩ ⟨b',⟨e',f'⟩,⟨s',t'⟩⟩ h
    have hb:=(Wv (r+2)).1 (congrArg Data.core h)
    have he:=congrFun (congrArg Data.east h) 0
    have hf:=congrFun (congrArg Data.east h) 1
    have hs:=congrFun (congrArg Data.south h) 0
    have ht:=congrFun (congrArg Data.south h) 1
    simp only [flatData,Matrix.cons_val_zero,Matrix.cons_val_one] at he hf hs ht
    obtain rfl:=hb
    obtain rfl:=(Vu (r+2)).1 he
    obtain rfl:=(Vu (r+2)).1 hf
    obtain rfl:=(Vu (r+2)).1 hs
    obtain rfl:=(Vu (r+2)).1 ht
    rfl
  · intro D
    obtain ⟨b,hb⟩:=(Wv (r+2)).2 D.core
    obtain ⟨e,he⟩:=(Vu (r+2)).2 (D.east 0)
    obtain ⟨f,hf⟩:=(Vu (r+2)).2 (D.east 1)
    obtain ⟨s,hs⟩:=(Vu (r+2)).2 (D.south 0)
    obtain ⟨t,ht⟩:=(Vu (r+2)).2 (D.south 1)
    refine ⟨(b,(e,f),(s,t)),?_⟩
    cases D with
    | mk core east south =>
      unfold flatData
      congr 1
      · funext j; fin_cases j <;> simp_all
      · funext j; fin_cases j <;> simp_all
def FlatWin {r:ℕ} (X:RawFlat r):Prop :=
  Za (flatData X) ∧ Wu (decode (flatData X))
theorem source_flat_count (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4)=Nat.card {X:RawFlat r // FlatWin X}:=by
  rw [source_raw_count]
  let e:=(Equiv.ofBijective (@toData r) (V7 r)).trans
    (Equiv.ofBijective (@flatData r) (X0 r)).symm
  apply Nat.card_congr
  exact e.subtypeEquiv (fun X => by
    have h:flatData (e X)=toData X :=
      (Equiv.ofBijective (@flatData r) (X0 r)).apply_symm_apply (toData X)
    simp only [FlatWin,Win,h])
open Classical in
theorem source_flat_sum (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4)=∑ X:RawFlat r,if FlatWin X then 1 else 0:=by
  classical
  rw [source_flat_count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
end A146126
namespace A146126Cert
def one (v j:ℕ):ℕ:=(v >>> j) &&& 1
def weight:ℕ→ℕ→ℕ
  | 0,_ => 0
  | k+1,v => one v k + weight k v
def row (m b i:ℕ):ℕ:=(b >>> (i*m)) &&& ((1 <<< m)-1)
def colWeight:ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,_,_ => 0
  | k+1,m,b,j => one b (k*m+j) + colWeight k m b j
theorem one_eq (v j:ℕ):one v j=if v.testBit j then 1 else 0:=by
  have h:(v >>> j) &&& 1 ≤ 1:=Nat.and_le_right
  unfold one Nat.testBit
  rw [Nat.and_comm 1]
  split <;> simp_all
theorem UI (m v:ℕ) :
    weight m v=∑ j ∈ Finset.range m,if v.testBit j then 1 else 0:=by
  induction m with
  | zero => simp [weight]
  | succ m ih => rw [weight,ih,Finset.sum_range_succ,one_eq]; omega
theorem ZJ (k m b j:ℕ) :
    colWeight k m b j=∑ i ∈ Finset.range k,if b.testBit (i*m+j) then 1 else 0:=by
  induction k with
  | zero => simp [colWeight]
  | succ k ih => rw [colWeight,ih,Finset.sum_range_succ,one_eq]; omega
@[simp] theorem row_bit {m b i j:ℕ} (hj:j < m) :
    (row m b i).testBit j=b.testBit (i*m+j):=by
  simp [row,Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,
    Nat.testBit_two_pow_sub_one,hj]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem Vv {m:ℕ} (b:Mask m):(slice b).card=weight m b.val:=by
  rw [UI,← Fin.sum_univ_eq_sum_range]
  simp only [slice,Finset.card_filter]
theorem Ww (m:ℕ) (b:Mask (m*m)) :
    (gridSlice m b).card=weight (m*m) b.val:=by
  simp only [gridSlice,Finset.card_map,Vv]
theorem Wa {r:ℕ} (X:RawFlat r) :
    (flatData X).core.card=weight ((r+2)*(r+2)) X.1.val:=Ww _ _
theorem X8 {r:ℕ} (X:RawFlat r) (j:Fin 2) :
    (Yc (flatData X) j).card=colWeight (r+2) (r+2) X.1.val j.val:=by
  rw [ZJ,← Fin.sum_univ_eq_sum_range]
  simp only [Yc,flatData,Finset.card_filter,mem_gridSlice,headIndex]
theorem X9 {r:ℕ} (X:RawFlat r) (i:Fin 2) :
    (coreRow (flatData X) i).card=weight (r+2) (row (r+2) X.1.val i.val):=by
  rw [UI,← Fin.sum_univ_eq_sum_range]
  unfold coreRow
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [flatData,mem_gridSlice,headIndex,row_bit j.isLt]
end A146126
namespace A146126Cert
def cornerOK (core east south:ℕ):Bool :=
  ((((east ^^^ south) ^^^ 3) &&& (south ^^^ core)) &&& 3) == 0
def lowerRow (m core east south:ℕ):ℕ :=
  south + (((core ^^^ east ^^^ south) &&& 3) <<< m)
def pair (e f i:ℕ):ℕ:=one e i + 2*one f i
theorem WL (a:ℕ):a &&& 3=0 ↔ ∀ j:Fin 2,a.testBit j.val=false:=by
  constructor
  · intro h j
    have hh:=congrArg (fun x => x.testBit j.val) h
    have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
    simpa only [Nat.testBit_and,h3,Bool.and_true,Nat.zero_testBit] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj:j < 2
    · simp only [Nat.testBit_and,h ⟨j,hj⟩,Bool.false_and,Nat.zero_testBit]
    · have h3:(3:ℕ).testBit j=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le
        (by decide:3 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [Nat.testBit_and,h3,Bool.and_false,Nat.zero_testBit]
theorem Xw (a e s:ℕ):cornerOK a e s=true ↔
    ∀ j:Fin 2,(one s j.val:ℤ) + one e j.val - one a j.val=0 ∨
      (one s j.val:ℤ) + one e j.val - one a j.val=1:=by
  simp only [cornerOK,beq_iff_eq,WL]
  apply forall_congr'
  intro j
  have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
  simp only [Nat.testBit_and,Nat.testBit_xor,h3,one_eq]
  cases ha:a.testBit j.val <;> cases he:e.testBit j.val <;>
    cases hs:s.testBit j.val <;> simp
theorem pair_one (e f i:ℕ) (j:Fin 2) :
    one (pair e f i) j.val=if j.val=0 then one e i else one f i:=by
  have he:one e i ≤ 1:=Nat.and_le_right
  have hf:one f i ≤ 1:=Nat.and_le_right
  unfold pair
  generalize one e i=x at *
  generalize one f i=y at *
  interval_cases x <;> interval_cases y <;> fin_cases j <;> decide
theorem WE {m a e s j:ℕ} (hs:s < 2^m) (hj:j < m) :
    (lowerRow m a e s).testBit j=s.testBit j:=by
  unfold lowerRow
  rw [Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm]
  rw [Nat.testBit_two_pow_mul_add _ hs]
  simp [hj]
theorem WF {m a e s:ℕ} (hs:s < 2^m) (j:Fin 2)
    (h:cornerOK a e s=true) :
    (lowerRow m a e s).testBit (m+j.val)=true ↔
      (one s j.val:ℤ) + one e j.val - one a j.val=1:=by
  unfold lowerRow
  rw [Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm]
  rw [Nat.testBit_two_pow_mul_add _ hs]
  simp only [show ¬m+j.val < m by omega,↓reduceIte,Nat.add_sub_cancel_left,
    Nat.testBit_and,Nat.testBit_xor]
  have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
  have hc:=(Xw a e s).mp h j
  simp only [h3,Bool.and_true,one_eq] at *
  cases ha:a.testBit j.val <;> cases he:e.testBit j.val <;>
    cases hs':s.testBit j.val <;> simp_all
end A146126Cert
namespace A146126Cert
def fullRow (m b e f i:ℕ):ℕ:=row m b i + (one e i <<< m) + (one f i <<< (m+1))
theorem row_lt (m b i:ℕ):row m b i < 2^m:=by
  apply Nat.and_lt_two_pow
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  have:=Nat.two_pow_pos m
  omega
theorem Wk (m b e f i:ℕ) :
    fullRow m b e f i=2^m * pair e f i + row m b i:=by
  simp only [fullRow,pair,Nat.shiftLeft_eq,pow_succ]
  ring
theorem Wg {m b e f i j:ℕ} (hj:j < m) :
    (fullRow m b e f i).testBit j=b.testBit (i*m+j):=by
  rw [Wk,Nat.testBit_two_pow_mul_add _ (row_lt m b i)]
  simp [hj,row_bit hj]
theorem Wi (m b e f i:ℕ) (j:Fin 2) :
    (fullRow m b e f i).testBit (m+j.val)=true ↔
      (if j.val=0 then one e i else one f i)=1:=by
  rw [Wk,Nat.testBit_two_pow_mul_add _ (row_lt m b i)]
  simp only [show ¬m+j.val < m by omega,↓reduceIte,Nat.add_sub_cancel_left]
  rw [← pair_one e f i j,one_eq]
  cases h:(pair e f i).testBit j.val <;> simp
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
def east {r:ℕ} (X:RawFlat r):Fin 2→Mask (r+2):=![X.2.1.1,X.2.1.2]
def south {r:ℕ} (X:RawFlat r):Fin 2→Mask (r+2):=![X.2.2.1,X.2.2.2]
def pairAt {r:ℕ} (X:RawFlat r) (i:ℕ):ℕ:=pair X.2.1.1.val X.2.1.2.val i
theorem W6 {r:ℕ} (X:RawFlat r) (i:ℕ) (j:Fin 2) :
    one (pairAt X i) j.val=one (east X j).val i:=by
  rw [pairAt,pair_one]
  fin_cases j <;> rfl
theorem bit_slice {m:ℕ} (b:Mask m) (j:Fin m) :
    bit (slice b) j=(one b.val j.val:ℤ):=by
  simp only [bit,mem_slice,one_eq]
  split <;> rfl
theorem Zp (m:ℕ) (b:Mask (m*m)) (i j:Fin m) :
    bit (gridSlice m b) (i,j)=(one b.val (i.val*m+j.val):ℤ):=by
  simp only [bit,mem_gridSlice,one_eq]
  split <;> rfl
theorem Wb {r:ℕ} (X:RawFlat r) (i j:Fin (r+2)) :
    bit (flatData X).core (i,j)=(one (row (r+2) X.1.val i.val) j.val:ℤ):=by
  simp only [flatData,Zp,one_eq,row_bit j.isLt]
theorem flat_east {r:ℕ} (X:RawFlat r) (j:Fin 2) :
    (flatData X).east j=slice (east X j):=by
  fin_cases j <;> rfl
theorem We {r:ℕ} (X:RawFlat r) (i:Fin 2) :
    (flatData X).south i=slice (south X i):=by
  fin_cases i <;> rfl
theorem Wc {r:ℕ} (X:RawFlat r) (i j:Fin 2) :
    corner (flatData X) i j =
      (one (south X i).val j.val:ℤ) + one (pairAt X i.val) j.val -
        one (row (r+2) X.1.val i.val) j.val:=by
  simp only [corner,We,flat_east,bit_slice,Wb,
    W6,headIndex]
def Zb {r:ℕ} (X:RawFlat r):Prop :=
  weight ((r+2)*(r+2)) X.1.val=5 ∧
  (∀ j:Fin 2,weight (r+2) (east X j).val=colWeight (r+2) (r+2) X.1.val j.val) ∧
  (∀ i:Fin 2,weight (r+2) (south X i).val=weight (r+2) (row (r+2) X.1.val i.val)) ∧
  ∀ i:Fin 2,cornerOK (row (r+2) X.1.val i.val) (pairAt X i.val) (south X i).val=true
theorem X6 {r:ℕ} (X:RawFlat r) :
    Za (flatData X) ↔ Zb X:=by
  simp only [Za,Zb,mem_powersetCard,subset_univ,true_and,
    Wa,X8,X9,We,flat_east,
    Vv,Wc,Xw]
def rowMasks {r:ℕ} (X:RawFlat r):Fin (r+4)→ℕ :=
  Fin.addCases (m:=r+2) (n:=2)
    (fun i:Fin (r+2) => fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i.val)
    (fun i:Fin 2 => lowerRow (r+2) (row (r+2) X.1.val i.val) (pairAt X i.val) (south X i).val)
theorem XA {r:ℕ} (X:RawFlat r) (h:Zb X) (i j:Fin (r+4)) :
    (i,j) ∈ decode (flatData X) ↔ (rowMasks X i).testBit j.val=true:=by
  rw [WM]
  induction i using Fin.addCases (m:=r+2) (n:=2) with
  | left i =>
    induction j using Fin.addCases (m:=r+2) (n:=2) with
    | left j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.val_castAdd,
        Wb,one_eq,row_bit j.isLt,Wg j.isLt]
      cases hh:X.1.val.testBit (i.val*(r+2)+j.val) <;> simp
    | right j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.addCases_right,
        Fin.val_natAdd,Wi,flat_east,bit_slice]
      fin_cases j <;> simp [east]
  | right i =>
    induction j using Fin.addCases (m:=r+2) (n:=2) with
    | left j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.addCases_right,
        Fin.val_castAdd,WE (south X i).isLt j.isLt,We,bit_slice,one_eq]
      cases hh:(south X i).val.testBit j.val <;> simp
    | right j =>
      simp only [entry,rowMasks,Fin.addCases_right,Fin.val_natAdd,
        WF (south X i).isLt j (h.2.2.2 i),Wc]
end A146126
namespace A146126Cert
def bad (n v:ℕ):=((v ^^^ (v <<< 1)) ||| 1) &&&
  ((v ^^^ (v >>> 1)) ||| (1 <<< (n-1))) &&& ((1 <<< n)-1)
def edgeOK (n x y:ℕ):Bool:=(bad n x &&& (x ^^^ y)) == 0
def middleOK (n x y z:ℕ):Bool:=(bad n y &&& (y ^^^ x) &&& (y ^^^ z)) == 0
def Horiz (n x:ℕ) (j:Fin n):Prop :=
  ∃ k:Fin n,(k.val+1=j.val ∨ j.val+1=k.val) ∧ x.testBit k=x.testBit j
theorem horiz_iff (n x:ℕ) (j:Fin n):Horiz n x j ↔
    (0 < j.val ∧ x.testBit (j.val-1)=x.testBit j.val) ∨
    (j.val+1 < n ∧ x.testBit (j.val+1)=x.testBit j.val):=by
  constructor
  · rintro ⟨k,hk,he⟩
    rcases hk with hk | hk
    · left
      have hj:0 < j.val:=by omega
      have hkj:k.val=j.val - 1:=by omega
      exact ⟨hj,hkj ▸ he⟩
    · right
      exact ⟨by omega,hk ▸ he⟩
  · rintro (⟨hj,he⟩ | ⟨hj,he⟩)
    · exact ⟨⟨j.val-1,by omega⟩,Or.inl (by simp; omega),he⟩
    · exact ⟨⟨j.val+1,hj⟩,Or.inr rfl,he⟩
theorem bad_ok (n x:ℕ) (j:Fin n) :
    (bad n x).testBit j=false ↔ Horiz n x j:=by
  rw [horiz_iff]
  have hn:0 < n:=by have:=j.isLt; omega
  have hj:=j.isLt
  have one_shift (k:ℕ):1 <<< k=2^k:=by simp [Nat.shiftLeft_eq]
  have one_bit (k:ℕ):Nat.testBit 1 k=decide (k=0):=by
    calc
      Nat.testBit 1 k=Nat.testBit (2^0) k:=rfl
      _=decide (0=k):=Nat.testBit_two_pow
      _=decide (k=0):=by simp only [eq_comm]
  simp only [bad,one_shift,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow]
  simp only [one_bit,Nat.testBit_two_pow_sub_one,
    hj,decide_true,Bool.and_true]
  by_cases h0:j.val=0
  · simp only [h0]
    by_cases h1:n=1
    · simp [h1]
    · have h1':1 < n:=by omega
      have h2:n-1 ≠ 0:=by omega
      cases x.testBit 0 <;> cases x.testBit 1 <;> simp_all
  · have hpos:1 ≤ j.val:=by omega
    by_cases hl:j.val+1 < n
    · have hneq:n-1 ≠ j.val:=by omega
      have hpos':0 < j.val:=by omega
      cases hb:x.testBit j.val <;> cases hp:x.testBit (j.val-1) <;>
        cases hs:x.testBit (j.val+1) <;> simp_all [Nat.add_comm]
    · have heq:n-1=j.val:=by omega
      have hpos':0 < j.val:=by omega
      cases hb:x.testBit j.val <;> cases hp:x.testBit (j.val-1) <;>
        simp_all [Nat.add_comm]
theorem Vx (n v:ℕ) (hv:v < 2^n) :
    v=0 ↔ ∀ j:Fin n,v.testBit j=false:=by
  constructor
  · rintro rfl; simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hj:j<n
    · exact h ⟨j,hj⟩
    · apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
theorem bad_lt (n x:ℕ):bad n x < 2^n:=by
  have hn:0 < 2^n:=Nat.two_pow_pos n
  have hs:(1:ℕ) <<< n=2^n:=by simp [Nat.shiftLeft_eq]
  exact lt_of_le_of_lt Nat.and_le_right (by rw [hs]; omega)
theorem WN (n x y z:ℕ):middleOK n x y z=true ↔
    ∀ j:Fin n,Horiz n y j ∨ y.testBit j=x.testBit j ∨
      y.testBit j=z.testBit j:=by
  rw [middleOK,beq_iff_eq,Vx n _ (lt_of_le_of_lt Nat.and_le_left
    (lt_of_le_of_lt Nat.and_le_left (bad_lt n y)))]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases (bad n y).testBit j <;> cases y.testBit j <;> cases x.testBit j <;>
    cases z.testBit j <;> decide
theorem edge_iff (n x y:ℕ):edgeOK n x y=true ↔
    ∀ j:Fin n,Horiz n x j ∨ x.testBit j=y.testBit j:=by
  rw [edgeOK,beq_iff_eq,Vx n _ (lt_of_le_of_lt Nat.and_le_left (bad_lt n x))]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases (bad n x).testBit j <;> cases x.testBit j <;> cases y.testBit j <;> decide
def rowsOK (n:ℕ) (w:ℕ→ℕ):Bool :=
  edgeOK n (w 0) (w 1) &&
    (List.range (n-2)).all (fun i => middleOK n (w i) (w (i+1)) (w (i+2))) &&
    edgeOK n (w (n-1)) (w (n-2))
def GoodRows (n:ℕ) (w:ℕ→ℕ):Prop :=
  ∀ i j:Fin n,Horiz n (w i.val) j ∨
    ∃ k:Fin n,(i.val+1=k.val ∨ k.val+1=i.val) ∧
      (w i.val).testBit j.val=(w k.val).testBit j.val
theorem Vr (n:ℕ) (hn:2 ≤ n) (w:ℕ→ℕ) :
    rowsOK n w=true ↔ GoodRows n w:=by
  simp only [rowsOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,WN,edge_iff]
  constructor
  · rintro ⟨⟨hfirst,hmid⟩,hlast⟩ i j
    by_cases hi:i.val=0
    · have h:=hfirst j
      rcases h with h | h
      · left; simpa [hi] using h
      · right; exact ⟨⟨1,by omega⟩,Or.inl (by simpa [hi]),by simpa [hi] using h⟩
    · by_cases hilast:i.val=n-1
      · have h:=hlast j
        rcases h with h | h
        · left; simpa [hilast] using h
        · right
          refine ⟨⟨n-2,by omega⟩,Or.inr (by simp; omega),?_⟩
          simpa [hilast] using h
      · have h:=hmid (i.val-1) (by have:=i.isLt; omega) j
        have hm:i.val-1+1=i.val:=by omega
        have hp:i.val-1+2=i.val+1:=by omega
        simp only [hm,hp] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨⟨i.val-1,by omega⟩,Or.inr (by simp; omega),h⟩
        · exact Or.inr ⟨⟨i.val+1,by omega⟩,Or.inl rfl,h⟩
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j
      rcases h ⟨0,by omega⟩ j with h | ⟨k,hk,heq⟩
      · exact Or.inl h
      · have hk1:k.val=1:=by rcases hk with hk | hk <;> simp at hk <;> omega
        exact Or.inr (by simpa [hk1] using heq)
    · intro i hi j
      rcases h ⟨i+1,by omega⟩ j with h | ⟨k,hk,heq⟩
      · exact Or.inl h
      · rcases hk with hk | hk
        · have hk2:k.val=i+2:=by simp at hk; omega
          exact Or.inr (Or.inr (by simpa [hk2] using heq))
        · have hk0:k.val=i:=by simp at hk; omega
          exact Or.inr (Or.inl (by simpa [hk0] using heq))
    · intro j
      rcases h ⟨n-1,by omega⟩ j with h | ⟨k,hk,heq⟩
      · exact Or.inl h
      · have hk0:k.val=n-2:=by have:=k.isLt; rcases hk with hk | hk <;> simp at hk <;> omega
        exact Or.inr (by simpa [hk0] using heq)
theorem Vs (n:ℕ) (hn:2 ≤ n) (w:ℕ→ℕ)
    (S:Finset (Fin n × Fin n))
    (mem:∀ i j:Fin n,((i,j)∈S) ↔ (w i.val).testBit j.val=true) :
    rowsOK n w=true ↔ ∀ p:Fin n × Fin n,∃ q,
      OMA.S_oeis_a146126.Adj p q ∧ (q∈S ↔ p∈S):=by
  have eqv (i k:Fin n) (j:Fin n) :
      ((w i.val).testBit j.val=(w k.val).testBit j.val) ↔
        ((k,j)∈S ↔ (i,j)∈S):=by
    rw [mem,mem]
    cases (w i.val).testBit j.val <;> cases (w k.val).testBit j.val <;> decide
  have hrow (i j:Fin n) :
      (∃ q,OMA.S_oeis_a146126.Adj (i,j) q ∧ (q∈S ↔ (i,j)∈S)) ↔
        Horiz n (w i.val) j ∨ (∃ k:Fin n,
          (i.val+1=k.val ∨ k.val+1=i.val) ∧
          (w i.val).testBit j.val=(w k.val).testBit j.val):=by
    constructor
    · rintro ⟨⟨u,v⟩,h,hh⟩
      rcases h with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
      · left
        refine ⟨v,ha.symm,?_⟩
        rw [mem,mem] at hh
        simpa using hh
      · exact Or.inr ⟨u,ha,(eqv _ _ _).mpr hh⟩
    · rintro (⟨v,ha,heq⟩ | ⟨k,ha,heq⟩)
      · refine ⟨(i,v),Or.inl ⟨rfl,ha.symm⟩,?_⟩
        rw [mem,mem,heq]
      · exact ⟨(k,j),Or.inr ⟨rfl,ha⟩,(eqv _ _ _).mp heq⟩
  rw [Vr n hn]
  simp only [GoodRows,Prod.forall,hrow]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
def natRows {r:ℕ} (X:RawFlat r) (i:ℕ):ℕ :=
  if i < r+2 then fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i
  else lowerRow (r+2) (row (r+2) X.1.val (i-(r+2))) (pairAt X (i-(r+2)))
    (if i=r+2 then X.2.2.1.val else X.2.2.2.val)
theorem WY {r:ℕ} (X:RawFlat r) (i:Fin (r+4)) :
    natRows X i.val=rowMasks X i:=by
  induction i using Fin.addCases (m:=r+2) (n:=2) with
  | left i => simp [natRows,rowMasks,i.isLt]
  | right i => fin_cases i <;> simp [natRows,rowMasks,south]
theorem X2 {r:ℕ} (X:RawFlat r) :
    FlatWin X ↔ Zb X ∧ rowsOK (r+4) (natRows X)=true:=by
  unfold FlatWin
  rw [X6]
  apply and_congr_right
  intro h
  exact (Vs (r+4) (by omega) (natRows X) (decode (flatData X))
    (fun i j => by rw [WY]; exact XA X h i j)).symm
end A146126
namespace A146126Cert
def masks (m k:ℕ):List ℕ:=(List.range (1 <<< m)).filter (fun v => weight m v == k)
def sumList (s:List ℕ) (f:ℕ→ℕ):ℕ:=s.foldl (fun acc x => acc + f x) 0
def topOK (n m b e f:ℕ):Bool :=
  let x:=fullRow m b e f
  edgeOK n (x 0) (x 1) && (List.range (m-2)).all (fun i => middleOK n (x i) (x (i+1)) (x (i+2)))
def complete (n m b e f:ℕ) (table:List (List ℕ)):ℕ :=
  let a:=row m b 0
  let b₁:=row m b 1
  let e₀:=one e 0 + 2*one f 0
  let e₁:=one e 1 + 2*one f 1
  let x:=fullRow m b e f (m-2)
  let y:=fullRow m b e f (m-1)
  sumList (table.getD (weight m a) []) fun s =>
    if cornerOK a e₀ s then
      let z:=lowerRow m a e₀ s
      if middleOK n x y z then
        sumList (table.getD (weight m b₁) []) fun t =>
          if cornerOK b₁ e₁ t then
            let w:=lowerRow m b₁ e₁ t
            (middleOK n y z w && edgeOK n w z).toNat
          else 0
      else 0
    else 0
end A146126Cert
namespace A146126Cert
theorem VE (s:List ℕ) (f:ℕ→ℕ):sumList s f=(s.map f).sum:=by
  have h (s:List ℕ) (a:ℕ):s.foldl (fun acc x => acc + f x) a=a + (s.map f).sum:=by
    induction s generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,Nat.add_assoc]
  simpa [sumList] using h s 0
theorem masks_sum (m k:ℕ) (f:ℕ→ℕ) :
    sumList (masks m k) f=∑ i:Fin (2^m),if weight m i.val=k then f i.val else 0:=by
  rw [VE]
  unfold masks
  rw [←List.sum_toFinset f (List.Nodup.filter _ List.nodup_range)]
  simp only [masks,List.toFinset_filter,List.toFinset_range,Finset.sum_filter,
    beq_iff_eq,Nat.shiftLeft_eq,Nat.one_mul]
  exact (Fin.sum_univ_eq_sum_range (fun i => if weight m i=k then f i else 0) (2^m)).symm
theorem table_get (m k:ℕ) (hk:k ≤ 5) :
    ((List.range 6).map (masks m)).getD k []=masks m k:=by
  interval_cases k <;> rfl
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem WZ {r:ℕ} (X:RawFlat r) (i:ℕ) (hi:i < r+2) :
    natRows X i=fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i:=by
  simp [natRows,hi]
theorem WW {r:ℕ} (X:RawFlat r) :
    natRows X (r+2)=lowerRow (r+2) (row (r+2) X.1.val 0) (pairAt X 0) X.2.2.1.val:=by
  simp [natRows]
theorem WX {r:ℕ} (X:RawFlat r) :
    natRows X (r+3)=lowerRow (r+2) (row (r+2) X.1.val 1) (pairAt X 1) X.2.2.2.val:=by
  simp [natRows,show ¬r+3<r+2 by omega,show r+3≠r+2 by omega]
theorem Vt {r:ℕ} (X:RawFlat r) :
    rowsOK (r+4) (natRows X) =
      (topOK (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val &&
      middleOK (r+4) (natRows X r) (natRows X (r+1)) (natRows X (r+2)) &&
      middleOK (r+4) (natRows X (r+1)) (natRows X (r+2)) (natRows X (r+3)) &&
      edgeOK (r+4) (natRows X (r+3)) (natRows X (r+2))):=by
  have htop:(List.range r).all (fun i => middleOK (r+4) (natRows X i)
      (natRows X (i+1)) (natRows X (i+2))) =
    (List.range r).all (fun i => middleOK (r+4)
      (fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val i)
      (fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val (i+1))
      (fullRow (r+2) X.1.val X.2.1.1.val X.2.1.2.val (i+2))):=by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    rw [WZ X i (by omega),WZ X (i+1) (by omega),WZ X (i+2) (by omega)]
  unfold rowsOK topOK
  simp only [show r+4-2=r+2 by omega,show r+2-2=r by omega,
    show r+4-1=r+3 by omega,List.range_add (n:=r) (m:=2),List.all_append,
    List.all_map,List.range_succ,List.range_zero,List.map_nil,List.nil_append,
    List.all_cons,List.all_nil,Bool.and_true,Nat.add_zero,htop,
    WZ X 0 (by omega),WZ X 1 (by omega)]
  simp only [Function.comp_apply,Nat.add_zero,Nat.add_assoc,Bool.and_assoc]
end A146126
namespace A146126NW
open Finset
theorem Yd {r c:ℕ} (d:Data r c) (j:Fin 2) :
    (Yc d j).card ≤ d.core.card:=by
  apply card_le_card_of_injOn (fun i => (i,headIndex c j))
  · intro i hi; exact (mem_filter.mp hi).2
  · intro i hi k hk h; exact congrArg Prod.fst h
theorem YW {r c:ℕ} (d:Data r c) (i:Fin 2) :
    (coreRow d i).card ≤ d.core.card:=by
  apply card_le_card_of_injOn (fun j => (headIndex r i,j))
  · intro j hj; exact (mem_filter.mp hj).2
  · intro j hj k hk h; exact congrArg Prod.snd h
end A146126NW
namespace A146126
open Finset A146126NW A146126Cert
theorem X7 {r:ℕ} (X:RawFlat r)
    (h:weight ((r+2)*(r+2)) X.1.val=5) (j:Fin 2) :
    colWeight (r+2) (r+2) X.1.val j.val ≤ 5:=by
  rw [←X8 X j,←h,←Wa X]
  exact Yd _ _
theorem Wd {r:ℕ} (X:RawFlat r)
    (h:weight ((r+2)*(r+2)) X.1.val=5) (i:Fin 2) :
    weight (r+2) (row (r+2) X.1.val i.val) ≤ 5:=by
  rw [←X9 X i,←h,←Wa X]
  exact YW _ _
end A146126
namespace A146126Cert
def endCount (n m b e f s t:ℕ):ℕ :=
  let a:=row m b 0
  let b₁:=row m b 1
  let e₀:=pair e f 0
  let e₁:=pair e f 1
  let x:=fullRow m b e f (m-2)
  let y:=fullRow m b e f (m-1)
  if cornerOK a e₀ s then
    let z:=lowerRow m a e₀ s
    if middleOK n x y z then
      if cornerOK b₁ e₁ t then
        let w:=lowerRow m b₁ e₁ t
        (middleOK n y z w && edgeOK n w z).toNat
      else 0
    else 0
  else 0
def Xr (n m b:ℕ) (table:List (List ℕ)):ℕ :=
  sumList (table.getD (colWeight m m b 0) []) fun e =>
    sumList (table.getD (colWeight m m b 1) []) fun f =>
      if topOK n m b e f then complete n m b e f table else 0
theorem XE (n m b e f s t:ℕ) :
    endCount n m b e f s t=0 ∨ endCount n m b e f s t=1:=by
  have generic:∀ b:Bool,b.toNat=0 ∨ b.toNat=1:=by decide
  dsimp only [endCount]
  split_ifs <;> first | exact generic _ | simp
end A146126Cert
namespace A146126Cert
theorem XF (n m b e f s t:ℕ) :
    endCount n m b e f s t=1 ↔
    cornerOK (row m b 0) (pair e f 0) s=true ∧
    middleOK n (fullRow m b e f (m-2)) (fullRow m b e f (m-1))
      (lowerRow m (row m b 0) (pair e f 0) s)=true ∧
    cornerOK (row m b 1) (pair e f 1) t=true ∧
    middleOK n (fullRow m b e f (m-1)) (lowerRow m (row m b 0) (pair e f 0) s)
      (lowerRow m (row m b 1) (pair e f 1) t)=true ∧
    edgeOK n (lowerRow m (row m b 1) (pair e f 1) t)
      (lowerRow m (row m b 0) (pair e f 0) s)=true:=by
  dsimp only [endCount]
  split_ifs <;> simp_all [Bool.and_eq_true]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem all_two (p:Fin 2→Prop):(∀ i,p i) ↔ p 0 ∧ p 1:=by
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · intro h i; fin_cases i; exact h.1; exact h.2
def Success {r:ℕ} (X:RawFlat r):Prop :=
  weight ((r+2)*(r+2)) X.1.val=5 ∧
  weight (r+2) X.2.1.1.val=colWeight (r+2) (r+2) X.1.val 0 ∧
  weight (r+2) X.2.1.2.val=colWeight (r+2) (r+2) X.1.val 1 ∧
  topOK (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val=true ∧
  weight (r+2) X.2.2.1.val=weight (r+2) (row (r+2) X.1.val 0) ∧
  weight (r+2) X.2.2.2.val=weight (r+2) (row (r+2) X.1.val 1) ∧
  endCount (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val X.2.2.1.val X.2.2.2.val=1
theorem X4 {r:ℕ} (X:RawFlat r):FlatWin X ↔ Success X:=by
  rw [X2]
  simp only [Zb,all_two,east,south,Matrix.cons_val_zero,
    Matrix.cons_val_one,Fin.val_zero,Fin.val_one,Vt,Bool.and_eq_true,
    WZ X r (by omega),WZ X (r+1) (by omega),
    WW,WX,Success,XF,
    show r+2-2=r by omega,show r+2-1=r+1 by omega,pairAt]
  tauto
open Classical in
theorem eachCell {r:ℕ} (X:RawFlat r) :
    (if FlatWin X then 1 else 0) =
    (if weight ((r+2)*(r+2)) X.1.val=5 then
    if weight (r+2) X.2.1.1.val=colWeight (r+2) (r+2) X.1.val 0 then
    if weight (r+2) X.2.1.2.val=colWeight (r+2) (r+2) X.1.val 1 then
    if topOK (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val then
    if weight (r+2) X.2.2.1.val=weight (r+2) (row (r+2) X.1.val 0) then
    if weight (r+2) X.2.2.2.val=weight (r+2) (row (r+2) X.1.val 1) then
      endCount (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val X.2.2.1.val X.2.2.2.val
    else 0 else 0 else 0 else 0 else 0 else 0):=by
  rw [X4]
  have h:=XE (r+4) (r+2) X.1.val X.2.1.1.val X.2.1.2.val X.2.2.1.val X.2.2.2.val
  unfold Success
  split_ifs <;> tauto
end A146126
namespace A146126Cert
open Finset
theorem push {ι:Type*} [Fintype ι] (p:Prop) [Decidable p] (f:ι→ℕ) :
    (if p then ∑ i,f i else 0)=∑ i,if p then f i else 0:=by
  by_cases h:p <;> simp [h]
theorem Z7 (n m b e f:ℕ)
    (ha:weight m (row m b 0) ≤ 5) (hb:weight m (row m b 1) ≤ 5) :
    complete n m b e f ((List.range 6).map (masks m)) =
      ∑ s:Fin (2^m),∑ t:Fin (2^m),
        if weight m s.val=weight m (row m b 0) then
        if weight m t.val=weight m (row m b 1) then endCount n m b e f s.val t.val else 0 else 0:=by
  simp only [complete,table_get m _ ha,table_get m _ hb,masks_sum,push]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [endCount,pair]
  split_ifs <;> simp_all [pair]
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem Xt (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) =
      ∑ e:Mask (r+2),∑ f:Mask (r+2),∑ s:Mask (r+2),∑ t:Mask (r+2),
        if weight (r+2) e.val=colWeight (r+2) (r+2) b.val 0 then
        if weight (r+2) f.val=colWeight (r+2) (r+2) b.val 1 then
        if topOK (r+4) (r+2) b.val e.val f.val then
        if weight (r+2) s.val=weight (r+2) (row (r+2) b.val 0) then
        if weight (r+2) t.val=weight (r+2) (row (r+2) b.val 1) then
          endCount (r+4) (r+2) b.val e.val f.val s.val t.val
        else 0 else 0 else 0 else 0 else 0:=by
  let X:RawFlat r:=(b,(0,0),(0,0))
  have h0:=X7 X hc 0
  have h1:=X7 X hc 1
  have hr0:=Wd X hc 0
  have hr1:=Wd X hc 1
  change colWeight (r+2) (r+2) b.val 0 ≤ 5 at h0
  change colWeight (r+2) (r+2) b.val 1 ≤ 5 at h1
  change weight (r+2) (row (r+2) b.val 0) ≤ 5 at hr0
  change weight (r+2) (row (r+2) b.val 1) ≤ 5 at hr1
  simp only [Xr,table_get (r+2) _ h0,table_get (r+2) _ h1,
    masks_sum,Z7 _ _ _ _ _ hr0 hr1,push]
open Classical in
theorem source_unpruned_sum (r:ℕ) :
    OMA.S_oeis_a146126.a (r+4) =
    ∑ b:Mask ((r+2)*(r+2)),if weight ((r+2)*(r+2)) b.val=5 then
      Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) else 0:=by
  rw [source_flat_sum]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hc:weight ((r+2)*(r+2)) b.val=5
  · rw [if_pos hc,Xt r b hc]
    iterate 4 (apply Finset.sum_congr rfl; intro _ _)
    rw [eachCell]
    simp only [hc,↓reduceIte]
  · simp_rw [eachCell]
    simp [hc]
end A146126
namespace A146126Cert
def sumRange:ℕ→ℕ→(ℕ→ℕ)→ℕ
  | 0,_,_ => 0
  | k+1,i,f => f i + sumRange k (i+1) f
def XX (m:ℕ):ℕ:=sumRange m 0 (fun i => 1 <<< (i*m))
def pruneMask (m:ℕ):ℕ:=sumRange (m-1) 0 (fun i => ((1 <<< (m-1))-1) <<< (i*m))
def W1 (m b:ℕ):Bool :=
  let all:=(1 <<< (m*m))-1
  let left:=(b <<< 1) &&& (all ^^^ XX m)
  let right:=(b >>> 1) &&& (all ^^^ (XX m <<< (m-1)))
  let adjacent:=left ||| right ||| (b <<< m) ||| (b >>> m)
  (b &&& pruneMask m &&& (all ^^^ (adjacent &&& all))) == 0
def Zg (m b p:ℕ):Bool :=
  (p % m != 0 && b.testBit (p-1)) || (p % m + 1 < m && b.testBit (p+1)) ||
  (m ≤ p && b.testBit (p-m)) || b.testBit (p+m)
def Vb (m b:ℕ) (ps:List ℕ) (upper:ℕ):ℕ :=
  ps.foldl (fun bound p =>
    if p / m + 1 < m && p % m + 1 < m && !Zg m b p then min bound (p+m+1)
    else bound) upper
-- Only these six fixed widths occur in the target. This certificate concerns
-- fixed masks,not the variable core or its enumeration.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem XZ:∀ w:Fin 6,let m:=w.val + 5;
    pruneMask m < 2^(m*m) ∧ ∀ p:Fin 100,
      (pruneMask m).testBit p.val=decide (p.val / m + 1 < m ∧ p.val % m + 1 < m) ∧
      (XX m).testBit p.val=decide (p.val < m*m ∧ p.val % m=0) ∧
      (XX m <<< (m-1)).testBit p.val =
        decide (p.val < m*m ∧ p.val % m=m-1):=by decide +kernel
theorem mask_spec (m p:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) (hp:p < m*m) :
    (pruneMask m).testBit p=decide (p / m + 1 < m ∧ p % m + 1 < m) ∧
    (XX m).testBit p=decide (p % m=0) ∧
    (XX m <<< (m-1)).testBit p=decide (p % m=m-1):=by
  have hh:=(XZ ⟨m-5,by omega⟩).2 ⟨p,by nlinarith⟩
  have he:m-5+5=m:=by omega
  simpa only [he,hp,true_and] using hh
theorem Vo (m:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    pruneMask m < 2^(m*m):=by
  have hh:=(XZ ⟨m-5,by omega⟩).1
  have he:m-5+5=m:=by omega
  simpa only [he] using hh
theorem Zi (m b p:ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hp:p < m*m) (hcol:p % m + 1 < m) :
    (((b <<< 1) &&& (((1 <<< (m*m))-1) ^^^ XX m)) |||
      ((b >>> 1) &&& (((1 <<< (m*m))-1) ^^^ (XX m <<< (m-1)))) |||
       (b <<< m) ||| (b >>> m)).testBit p=Zg m b p:=by
  have hs:=mask_spec m p hm hm' hp
  have hlast:p % m ≠ m-1:=by omega
  have hshift (k:ℕ):1 <<< k=2^k:=by simp [Nat.shiftLeft_eq]
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,hshift,
    Nat.testBit_two_pow_sub_one,hp,decide_true,hs.2.1,hs.2.2,
    hlast,decide_false,Bool.xor_false,Bool.and_true,Zg,
    hcol,Nat.add_comm]
  by_cases hz:p % m=0
  · simp [hz]
  · have hp1:1 ≤ p:=by
      by_contra hh
      apply hz
      have he:p=0:=by omega
      simp [he]
    have hz':(p % m == 0)=false:=by simpa using hz
    simp [bne,hz,hz',hp1]
def Zc (m b:ℕ):Prop :=
  ∀ p,p < m*m→p / m + 1 < m→p % m + 1 < m →
    b.testBit p=true→Zg m b p=true
theorem W2 (m b:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    W1 m b=true ↔ Zc m b:=by
  have hs (p:ℕ) (hp:p < m*m):=mask_spec m p hm hm' hp
  have allbit (p:ℕ) (hp:p < m*m) :
      (((1:ℕ) <<< (m*m))-1).testBit p=true:=by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hp]
  constructor
  · intro h p hp hr hc hb
    rw [W1,beq_iff_eq] at h
    have hh:=congrArg (fun v:ℕ => v.testBit p) h
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hh
    rw [allbit p hp,(hs p hp).1,
      Zi m b p hm hm' hp hc] at hh
    simpa [hr,hc,hb] using hh
  · intro h
    rw [W1,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    by_cases hp:p < m*m
    · rw [allbit p hp,(hs p hp).1]
      by_cases hr:p / m + 1 < m
      · by_cases hc:p % m + 1 < m
        · rw [Zi m b p hm hm' hp hc]
          by_cases hb:b.testBit p=true
          · simp [hr,hc,hb,h p hp hr hc hb]
          · simp [hr,hc,hb]
        · simp [hc]
      · simp [hr]
    · have he:(pruneMask m).testBit p=false:=by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (Vo m hm hm')
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp [he]
theorem Vc (m b q upper:ℕ) (ps:List ℕ) :
    q < Vb m b ps upper ↔ q < upper ∧
      ∀ p ∈ ps,p / m + 1 < m→p % m + 1 < m →
        Zg m b p=false→q < p+m+1:=by
  induction ps generalizing upper with
  | nil => simp [Vb]
  | cons p ps ih =>
    change q < Vb m b ps
      (if p / m + 1 < m && p % m + 1 < m && !Zg m b p
       then min upper (p+m+1) else upper) ↔ _
    rw [ih]
    by_cases hr:p / m + 1 < m
    · by_cases hc:p % m + 1 < m
      · cases ha:Zg m b p <;> simp [hr,hc,ha,lt_min_iff,and_assoc,and_left_comm]
      · simp [hr,hc]
    · simp [hr]
theorem Zh (m b B p q:ℕ) (hm:0 < m)
    (hp:p+m < q) (hbits:∀ j < q,B.testBit j=b.testBit j) :
    Zg m B p=Zg m b p:=by
  simp only [Zg,hbits (p-1) (by omega),hbits (p+1) (by omega),
    hbits (p-m) (by omega),hbits (p+m) hp]
theorem Ve (m b B q upper:ℕ) (ps:List ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hB:W1 m B=true)
    (hbits:∀ j < q,B.testBit j=b.testBit j)
    (hps:∀ p ∈ ps,p < m*m ∧ b.testBit p=true)
    (hq:q < upper):q < Vb m b ps upper:=by
  apply (Vc m b q upper ps).mpr
  refine ⟨hq,?_⟩
  intro p hp hr hc ha
  by_contra hh
  have hpm:p+m < q:=by omega
  have hb:B.testBit p=true:=by rw [hbits p (by omega)]; exact (hps p hp).2
  have hf:=(W2 m B hm hm').mp hB p (hps p hp).1 hr hc hb
  rw [Zh m b B p q (by omega) hpm hbits,ha] at hf
  contradiction
end A146126Cert
namespace A146126Cert
theorem WB (m b:ℕ) (hm:2 ≤ m) (w:ℕ→ℕ)
    (hgood:GoodRows (m+2) w)
    (hcore:∀ i < m,∀ j < m,(w i).testBit j=b.testBit (i*m+j)) :
    Zc m b:=by
  intro p hp hr hc hb
  have hi:p / m < m:=by omega
  have hj:p % m < m:=by omega
  have hbase:p / m * m + p % m=p:=by simpa [Nat.mul_comm] using Nat.div_add_mod p m
  have hcur:(w (p / m)).testBit (p % m)=true:=by
    rw [hcore _ hi _ hj,hbase,hb]
  have hh:=hgood ⟨p/m,by omega⟩ ⟨p%m,by omega⟩
  simp only [Zg,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    bne_iff_ne]
  rcases hh with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
  · have hkm:k.val < m:=by rcases hk with hk | hk <;> dsimp at hk <;> omega
    have hn:b.testBit (p/m*m+k.val)=true:=by
      rw [← hcore _ hi _ hkm]
      exact he.trans hcur
    rcases hk with hk | hk
    · have hzero:p % m ≠ 0:=by dsimp at hk; omega
      have hind:p/m*m+k.val=p-1:=by dsimp at hk; omega
      rw [hind] at hn
      exact Or.inl (Or.inl (Or.inl ⟨hzero,hn⟩))
    · have hind:p/m*m+k.val=p+1:=by dsimp at hk; omega
      rw [hind] at hn
      exact Or.inl (Or.inl (Or.inr ⟨hc,hn⟩))
  · have hkm:k.val < m:=by rcases hk with hk | hk <;> dsimp at hk <;> omega
    have hn:b.testBit (k.val*m+p%m)=true:=by
      rw [← hcore _ hkm _ hj]
      exact he.symm.trans hcur
    rcases hk with hk | hk
    · have hind:k.val*m+p%m=p+m:=by dsimp at hk; nlinarith
      rw [hind] at hn
      exact Or.inr hn
    · have hpos:m ≤ p:=by
        dsimp at hk
        have hh:1 ≤ p/m:=by omega
        calc
          m=1*m:=by simp
          _ ≤ p/m*m:=Nat.mul_le_mul_right m hh
          _ ≤ p/m*m+p%m:=Nat.le_add_right _ _
          _=p:=hbase
      have hadd:k.val*m+p%m+m=p:=by dsimp at hk; nlinarith
      have hind:k.val*m+p%m=p-m:=by omega
      rw [hind] at hn
      exact Or.inl (Or.inr ⟨hpos,hn⟩)
end A146126Cert
namespace A146126
open A146126Cert
theorem X3 {r:ℕ} (X:RawFlat r)
    (hr:3 ≤ r) (hr':r ≤ 8) (h:FlatWin X) :
    W1 (r+2) X.1.val=true:=by
  apply (W2 (r+2) X.1.val (by omega) (by omega)).mpr
  apply WB (r+2) X.1.val (by omega) (natRows X)
  · exact (Vr (r+4) (by omega) (natRows X)).mp ((X2 X).mp h).2
  · intro i hi j hj
    simp only [natRows,hi,↓reduceIte]
    exact Wg hj
end A146126
namespace A146126Cert
def Ye (n m b:ℕ) (table:List (List ℕ)):ℕ :=
  if W1 m b then Xr n m b table else 0
end A146126Cert
namespace A146126
open Finset A146126Cert
open Classical in
theorem Xv (r:ℕ)
    (b:Mask ((r+2)*(r+2))) (hr:3 ≤ r) (hr':r ≤ 8)
    (hc:weight ((r+2)*(r+2)) b.val=5)
    (hn:W1 (r+2) b.val ≠ true) :
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2)))=0:=by
  rw [Xt r b hc]
  iterate 4 (apply Finset.sum_eq_zero; intro _ _)
  rename_i e he f hf s hs t ht
  let X:RawFlat r:=(b,(e,f),(s,t))
  have hwin:¬ FlatWin X:=by
    intro hh
    exact hn (X3 X hr hr' hh)
  have hh:=eachCell X
  simp only [X,hc,↓reduceIte,hwin] at hh
  exact hh.symm
theorem YE (r:ℕ)
    (b:Mask ((r+2)*(r+2))) (hr:3 ≤ r) (hr':r ≤ 8)
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) =
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  unfold Ye
  by_cases hn:W1 (r+2) b.val=true
  · simp [hn]
  · rw [if_neg hn,Xv r b hr hr' hc hn]
open Classical in
theorem source_pruned_sum (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8) :
    OMA.S_oeis_a146126.a (r+4) =
    ∑ b:Mask ((r+2)*(r+2)),if weight ((r+2)*(r+2)) b.val=5 then
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) else 0:=by
  rw [source_unpruned_sum]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hc:weight ((r+2)*(r+2)) b.val=5
  · simp only [hc,↓reduceIte,YE r b hr hr' hc]
  · simp [hc]
end A146126
-- COLUMN OPTIMIZATION START
namespace A146126Cert
def ZL (m b j:ℕ):ℕ:=sumRange m 0 (fun i => one b (i*m+j) <<< i)
def innerOK (m b:ℕ):Bool :=
  W1 m b && W1 m (((1 <<< (m*m))-1) ^^^ b)
def V8 (m h g e f:ℕ):Bool :=
  let L:=(1 <<< (m-1))-1
  ((bad m g &&& (g ^^^ h) &&& (g ^^^ e) &&& L) == 0) &&
  ((bad m e &&& (e ^^^ g) &&& (e ^^^ f) &&& L) == 0) &&
  ((bad m f &&& (f ^^^ e) &&& L) == 0)
end A146126Cert
namespace A146126Cert
theorem WK (k v:ℕ) :
    v &&& (2^k-1)=0 ↔ ∀ j:Fin k,v.testBit j.val=false:=by
  rw [Vx k _ (Nat.and_lt_two_pow _ (by have:=Nat.two_pow_pos k; omega))]
  apply forall_congr'; intro j
  simp [Nat.testBit_and,Nat.testBit_two_pow_sub_one,j.isLt]
theorem WO (n k x y z:ℕ) (hk:k ≤ n) :
    (bad n y &&& (y ^^^ x) &&& (y ^^^ z) &&& (2^k-1))=0 ↔
      ∀ j:Fin k,Horiz n y (j.castLE hk) ∨ y.testBit j.val=x.testBit j.val ∨
        y.testBit j.val=z.testBit j.val:=by
  rw [WK]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Fin.coe_castLE,Nat.testBit_and,Nat.testBit_xor]
  cases (bad n y).testBit j.val <;> cases y.testBit j.val <;>
    cases x.testBit j.val <;> cases z.testBit j.val <;> decide
theorem XC (n k x y:ℕ) (hk:k ≤ n) :
    (bad n x &&& (x ^^^ y) &&& (2^k-1))=0 ↔
      ∀ j:Fin k,Horiz n x (j.castLE hk) ∨ x.testBit j.val=y.testBit j.val:=by
  rw [WK]
  apply forall_congr'; intro j
  rw [←bad_ok]
  simp only [Fin.coe_castLE,Nat.testBit_and,Nat.testBit_xor]
  cases (bad n x).testBit j.val <;> cases x.testBit j.val <;>
    cases y.testBit j.val <;> decide
end A146126Cert
namespace A146126Cert
open Finset
theorem VN (len start:ℕ) (f:ℕ→ℕ) :
    sumRange len start f=∑ p ∈ Ico start (start+len),f p:=by
  induction len generalizing start with
  | zero => simp [sumRange]
  | succ len ih =>
    rw [sumRange,ih]
    simpa only [Nat.add_assoc,Nat.add_comm 1 len] using
      (Finset.sum_eq_sum_Ico_succ_bot (by omega:start  <  start+(len+1)) f).symm
end A146126Cert
namespace A146126Cert
open Finset
theorem ZS (m b j:ℕ) :
    ZL m b j=∑ i ∈ (range m).filter (fun i => b.testBit (i*m+j)=true),2^i:=by
  rw [ZL,VN]
  simp only [Nat.zero_add,Nat.Ico_zero_eq_range,Finset.sum_filter,one_eq,Nat.shiftLeft_eq]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all
theorem ZO (m b j i:ℕ) :
    (ZL m b j).testBit i=(decide (i  <  m) && b.testBit (i*m+j)):=by
  apply Bool.eq_iff_iff.mpr
  rw [ZS]
  rw [←Nat.mem_bitIndices,←List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow]
  simp
theorem ZP {m b j i:ℕ} (hi:i  <  m) :
    (ZL m b j).testBit i=b.testBit (i*m+j):=by
  simp [ZO,hi]
def Ze (m b p:ℕ):Prop :=
  (p % m ≠ 0 ∧ b.testBit (p-1)=b.testBit p) ∨
  (p % m + 1  <  m ∧ b.testBit (p+1)=b.testBit p) ∨
  (m ≤ p ∧ b.testBit (p-m)=b.testBit p) ∨ b.testBit (p+m)=b.testBit p
def Zd (m b:ℕ):Prop :=
  ∀ p,p  <  m*m→p / m + 1  <  m→p % m + 1  <  m→Ze m b p
theorem W8 (m b:ℕ) (hm:0  <  m) :
    (Zc m b ∧ Zc m (((1 <<< (m*m))-1) ^^^ b)) ↔ Zd m b:=by
  have allbit (p:ℕ) (hp:p  <  m*m) :
      (((1:ℕ) <<< (m*m))-1).testBit p=true:=by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hp]
  have hpadd (p:ℕ) (hp:p  <  m*m) (hr:p / m + 1  <  m):p+m  <  m*m:=by
    have he:=Nat.mod_add_div p m
    have hlo:=Nat.mod_lt p hm
    have hmul:=Nat.mul_le_mul_left m (show p/m+2 ≤ m by omega)
    simp only [Nat.mul_add,Nat.mul_two] at hmul
    omega
  have pointwise (p:ℕ) (hp:p  <  m*m) (hr:p / m + 1  <  m) :
      ((b.testBit p=true→Zg m b p=true) ∧
      ((((1 <<< (m*m))-1) ^^^ b).testBit p=true →
        Zg m (((1 <<< (m*m))-1) ^^^ b) p=true)) ↔ Ze m b p:=by
    have hp':=hpadd p hp hr
    simp only [Zg,Nat.testBit_xor,allbit p hp,allbit (p-1) (by omega),
      allbit (p+1) (by omega),allbit (p-m) (by omega),allbit (p+m) hp',Ze]
    cases b.testBit p <;> cases b.testBit (p-1) <;> cases b.testBit (p+1) <;>
      cases b.testBit (p-m) <;> cases b.testBit (p+m) <;> simp [Bool.or_eq_true,Bool.and_eq_true] <;> tauto
  constructor
  · intro h p hp hr hc
    exact (pointwise p hp hr).mp ⟨h.1 p hp hr hc,h.2 p hp hr hc⟩
  · intro h
    constructor <;> intro p hp hr hc
    · exact ((pointwise p hp hr).mpr (h p hp hr hc)).1
    · exact ((pointwise p hp hr).mpr (h p hp hr hc)).2
theorem Wy (m b:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    innerOK m b=true ↔ Zd m b:=by
  simp only [innerOK,Bool.and_eq_true,W2 m b hm hm',
    W2 m (((1 <<< (m*m))-1) ^^^ b) hm hm',W8 m b (by omega)]
end A146126Cert
namespace A146126Cert
theorem Ui (n m:ℕ) (hm:2 ≤ m) (w:ℕ→ℕ) :
    (edgeOK n (w 0) (w 1) &&
      (List.range (m-2)).all (fun i => middleOK n (w i) (w (i+1)) (w (i+2))))=true ↔
    ∀ i:Fin (m-1),∀ j:Fin n,Horiz n (w i.val) j ∨
      (0  <  i.val ∧ (w i.val).testBit j.val=(w (i.val-1)).testBit j.val) ∨
      (w i.val).testBit j.val=(w (i.val+1)).testBit j.val:=by
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,edge_iff,WN]
  constructor
  · rintro ⟨hfirst,hmid⟩ i j
    by_cases hi:i.val=0
    · rcases hfirst j with h | h
      · left; simpa [hi] using h
      · right; right; simpa [hi] using h
    · have h:=hmid (i.val-1) (by have:=i.isLt; omega) j
      have h1:i.val-1+1=i.val:=by omega
      have h2:i.val-1+2=i.val+1:=by omega
      simp only [h1,h2] at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨by omega,h⟩)
      · exact Or.inr (Or.inr h)
  · intro h
    constructor
    · intro j
      have h0:=h ⟨0,by omega⟩ j
      simpa using h0
    · intro i hi j
      have hs:=h ⟨i+1,by omega⟩ j
      simpa [Nat.add_assoc] using hs
end A146126Cert
namespace A146126Cert
def TopPoint (m b e f i j:ℕ):Prop :=
  (0  <  j ∧ (fullRow m b e f i).testBit (j-1)=(fullRow m b e f i).testBit j) ∨
  (j+1  <  m+2 ∧ (fullRow m b e f i).testBit (j+1)=(fullRow m b e f i).testBit j) ∨
  (0  <  i ∧ (fullRow m b e f (i-1)).testBit j=(fullRow m b e f i).testBit j) ∨
  (fullRow m b e f (i+1)).testBit j=(fullRow m b e f i).testBit j
theorem Uc (m b e f:ℕ) (hm:2 ≤ m) :
    topOK (m+2) m b e f=true ↔
      ∀ i:Fin (m-1),∀ j:Fin (m+2),TopPoint m b e f i.val j.val:=by
  rw [topOK,Ui (m+2) m hm]
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  rw [horiz_iff]
  simp only [TopPoint]
  tauto
theorem Uf (m b e f i j:ℕ) (hm:0  <  m) (hi:i+1  <  m) (hj:j+1  <  m) :
    TopPoint m b e f i j ↔ Ze m b (i*m+j):=by
  have hjlt:j  <  m:=by omega
  have hmod:(i*m+j)%m=j:=by simp [Nat.add_mod,Nat.mod_eq_of_lt hjlt]
  have hbound:m ≤ i*m+j ↔ 0  <  i:=by
    constructor
    · intro h
      by_contra h'
      have hi0:i=0:=by omega
      simp only [hi0,Nat.zero_mul,Nat.zero_add] at h
      omega
    · intro h; have hh:=Nat.mul_le_mul_right m h; omega
  have hd:(i+1)*m+j=i*m+j+m:=by ring
  simp only [TopPoint,Ze,Wg hjlt,
    Wg (show j - 1  <  m by omega),Wg (show j + 1  <  m by omega),
    hmod,hbound,hj,show j + 1  <  m + 2 by omega,true_and,hd]
  by_cases hi0:i=0
  · subst i
    simp only [Nat.zero_mul,Nat.zero_add,lt_self_iff_false,false_and,false_or]
    by_cases hj0:j=0
    · subst j; simp
    · have hjpos:0 < j:=by omega
      simp [hj0,hjpos]
  · have hipos:0 < i:=by omega
    have hu:(i-1)*m+j=i*m+j-m:=by
      have he:(i-1)*m+m=i*m:=by
        conv_rhs => rw [show i=(i-1)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    by_cases hj0:j=0
    · subst j
      simp [hipos,hu]
    · have hjpos:0 < j:=by omega
      have hl:i*m+(j-1)=i*m+j-1:=by omega
      simp [hipos,hjpos,hj0,hu,hl,Nat.add_assoc]
end A146126Cert
namespace A146126Cert
theorem Wh (m b e f i:ℕ):(fullRow m b e f i).testBit m=e.testBit i:=by
  apply Bool.eq_iff_iff.mpr
  simpa [one_eq] using Wi m b e f i (0:Fin 2)
theorem Wj (m b e f i:ℕ):(fullRow m b e f i).testBit (m+1)=f.testBit i:=by
  apply Bool.eq_iff_iff.mpr
  simpa [one_eq] using Wi m b e f i (1:Fin 2)
theorem Ug (m b e f:ℕ) (hm:2 ≤ m) (i:Fin (m-1)) :
    TopPoint m b e f i.val (m-1) ↔
      Horiz m (ZL m b (m-1)) (i.castLT (by omega)) ∨
      (ZL m b (m-1)).testBit i.val=(ZL m b (m-2)).testBit i.val ∨
      (ZL m b (m-1)).testBit i.val=e.testBit i.val:=by
  have hi:=i.isLt
  rw [horiz_iff]
  simp only [TopPoint,Fin.val_castLT,Wg (show m-1  <  m by omega),
    Wg (show m-2 < m by omega),show m-1+1=m by omega,
    Wh,ZP (show i.val  <  m by omega),
    ZP (show i.val-1  <  m by omega),
    ZP (show i.val+1  <  m by omega),
    show 0 < m-1 by omega,show m < m+2 by omega,show i.val+1 < m by omega,
    true_and,show m-1-1=m-2 by omega]
  tauto
theorem Ud (m b e f:ℕ) (hm:2 ≤ m) (i:Fin (m-1)) :
    TopPoint m b e f i.val m ↔
      Horiz m e (i.castLT (by omega)) ∨ e.testBit i.val=(ZL m b (m-1)).testBit i.val ∨
      e.testBit i.val=f.testBit i.val:=by
  have hi:=i.isLt
  rw [horiz_iff]
  simp only [TopPoint,Fin.val_castLT,Wh,Wj,
    Wg (show m-1  <  m by omega),
    ZP (show i.val  <  m by omega),
    show 0 < m by omega,show m+1 < m+2 by omega,show i.val+1 < m by omega,true_and]
  tauto
theorem Ue (m b e f:ℕ) (hm:2 ≤ m) (i:Fin (m-1)) :
    TopPoint m b e f i.val (m+1) ↔
      Horiz m f (i.castLT (by omega)) ∨ f.testBit i.val=e.testBit i.val:=by
  have hi:=i.isLt
  rw [horiz_iff]
  simp only [TopPoint,Fin.val_castLT,Wj,show m+1-1=m by omega,Wh,
    show 0 < m+1 by omega,show ¬m+1+1 < m+2 by omega,show i.val+1 < m by omega,
    true_and,false_and,false_or]
  tauto
end A146126Cert
namespace A146126Cert
theorem Wz (m b e f:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    innerOK m b=true ↔ ∀ i j:Fin (m-1),TopPoint m b e f i.val j.val:=by
  rw [Wy m b hm hm']
  constructor
  · intro h i j
    have hi:=i.isLt
    have hj:=j.isLt
    have hml:=Nat.mul_le_mul_right m (show i.val+1 ≤ m by omega)
    simp only [Nat.add_mul,Nat.one_mul] at hml
    have hp:i.val*m+j.val < m*m:=by omega
    have hdiv:(i.val*m+j.val)/m=i.val:=by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega:0 < m),
        Nat.div_eq_of_lt (by omega:j.val < m),Nat.zero_add]
    have hmod:(i.val*m+j.val)%m=j.val:=by
      simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega:j.val < m)]
    apply (Uf m b e f i.val j.val (by omega) (by omega) (by omega)).mpr
    exact h _ hp (by rw [hdiv]; omega) (by rw [hmod]; omega)
  · intro h p hp hr hc
    have hi:p/m < m-1:=by omega
    have hj:p%m < m-1:=by omega
    have hh:=h ⟨p/m,hi⟩ ⟨p%m,hj⟩
    have he:p/m*m+p%m=p:=by simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div p m
    have hs:=(Uf m b e f (p/m) (p%m) (by omega) hr hc).mp hh
    rwa [he] at hs
theorem Ub (m b e f:ℕ) (hm:2 ≤ m) :
    V8 m (ZL m b (m-2)) (ZL m b (m-1)) e f=true ↔
      (∀ i:Fin (m-1),TopPoint m b e f i.val (m-1)) ∧
      (∀ i:Fin (m-1),TopPoint m b e f i.val m) ∧
      (∀ i:Fin (m-1),TopPoint m b e f i.val (m+1)):=by
  dsimp only [V8]
  simp only [Bool.and_eq_true,beq_iff_eq,Nat.shiftLeft_eq,Nat.one_mul]
  rw [WO m (m-1) _ _ _ (by omega),
    WO m (m-1) _ _ _ (by omega),XC m (m-1) _ _ (by omega)]
  have h0:(∀ j:Fin (m-1),
      Horiz m (ZL m b (m-1)) (j.castLE (by omega)) ∨
      (ZL m b (m-1)).testBit j.val=(ZL m b (m-2)).testBit j.val ∨
      (ZL m b (m-1)).testBit j.val=e.testBit j.val) ↔
      ∀ i:Fin (m-1),TopPoint m b e f i.val (m-1):=by
    apply forall_congr'; intro i
    exact (Ug m b e f hm i).symm
  have h1:(∀ j:Fin (m-1),Horiz m e (j.castLE (by omega)) ∨
      e.testBit j.val=(ZL m b (m-1)).testBit j.val ∨ e.testBit j.val=f.testBit j.val) ↔
      ∀ i:Fin (m-1),TopPoint m b e f i.val m:=by
    apply forall_congr'; intro i
    exact (Ud m b e f hm i).symm
  have h2:(∀ j:Fin (m-1),Horiz m f (j.castLE (by omega)) ∨ f.testBit j.val=e.testBit j.val) ↔
      ∀ i:Fin (m-1),TopPoint m b e f i.val (m+1):=by
    apply forall_congr'; intro i
    exact (Ue m b e f hm i).symm
  rw [h0,h1,h2]
  tauto
theorem V9 (m b e f:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    topOK (m+2) m b e f =
      (innerOK m b && V8 m (ZL m b (m-2)) (ZL m b (m-1)) e f):=by
  apply Bool.eq_iff_iff.mpr
  rw [Uc m b e f (by omega),Bool.and_eq_true,
    Wz m b e f hm hm',Ub m b e f (by omega)]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i j; exact h i ⟨j.val,by have:=j.isLt; omega⟩
    · intro i; exact h i ⟨m-1,by omega⟩
    · intro i; exact h i ⟨m,by omega⟩
    · intro i; exact h i ⟨m+1,by omega⟩
  · rintro ⟨h,h0,h1,h2⟩ i j
    by_cases hj:j.val < m-1
    · exact h i ⟨j.val,hj⟩
    · have hjcases:j.val=m-1 ∨ j.val=m ∨ j.val=m+1:=by have:=j.isLt; omega
      rcases hjcases with hj | hj | hj
      · simpa only [hj] using h0 i
      · simpa only [hj] using h1 i
      · simpa only [hj] using h2 i
end A146126Cert
-- MEMOIZATION CORRECTNESS START
namespace A146126Cert
def Z9 (n m b e f:ℕ):ℕ :=
  fullRow m b e f (m-2) + (fullRow m b e f (m-1) <<< n) +
  (weight m (row m b 0) <<< (2*n)) + (weight m (row m b 1) <<< (2*n+3)) +
  ((row m b 0 &&& 3) <<< (2*n+6)) + ((row m b 1 &&& 3) <<< (2*n+8)) +
  ((e &&& 3) <<< (2*n+10)) + ((f &&& 3) <<< (2*n+12))
def ZY (n m aLow bLow c₀ c₁ e₀ e₁ x y:ℕ) (table:List (List ℕ)):ℕ :=
  sumList (table.getD c₀ []) fun s =>
    if cornerOK aLow e₀ s then
      let z:=lowerRow m aLow e₀ s
      if middleOK n x y z then
        sumList (table.getD c₁ []) fun t =>
          if cornerOK bLow e₁ t then
            let w:=lowerRow m bLow e₁ t
            (middleOK n y z w && edgeOK n w z).toNat
          else 0
      else 0
    else 0
def ZU (n key:ℕ) (table:List (List ℕ)):ℕ :=
  let m:=n-2
  let mask:=(1 <<< n)-1
  let eraw:=(key >>> (2*n+10)) &&& 3
  let fraw:=(key >>> (2*n+12)) &&& 3
  ZY n m ((key >>> (2*n+6)) &&& 3) ((key >>> (2*n+8)) &&& 3)
    ((key >>> (2*n)) &&& 7) ((key >>> (2*n+3)) &&& 7)
    (one eraw 0 + 2*one fraw 0) (one eraw 1 + 2*one fraw 1)
    (key &&& mask) ((key >>> n) &&& mask) table
end A146126Cert
namespace A146126Cert
def field (key off width:ℕ):ℕ:=(key >>> off) &&& ((1 <<< width)-1)
def keyPack (n x y c0 c1 a b e f:ℕ):ℕ :=
  x + (y <<< n) + (c0 <<< (2*n)) + (c1 <<< (2*n+3)) +
  (a <<< (2*n+6)) + (b <<< (2*n+8)) + (e <<< (2*n+10)) + (f <<< (2*n+12))
theorem field_eq (key off width:ℕ) :
    field key off width=key / 2^off % 2^width:=by
  simp [field,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod]
theorem XO (n x y c0 c1 a b e f:ℕ) (hn0:7 ≤ n) (hn1:n ≤ 12)
    (hx:x < 2^n) (hy:y < 2^n) (hc0:c0 ≤ 5) (hc1:c1 ≤ 5)
    (ha:a < 4) (hb:b < 4) (he:e < 4) (hf:f < 4) :
    let key:=keyPack n x y c0 c1 a b e f
    field key 0 n=x ∧ field key n n=y ∧
    field key (2*n) 3=c0 ∧ field key (2*n+3) 3=c1 ∧
    field key (2*n+6) 2=a ∧ field key (2*n+8) 2=b ∧
    field key (2*n+10) 2=e ∧ field key (2*n+12) 2=f:=by
  dsimp only
  simp only [field_eq,keyPack,Nat.shiftLeft_eq]
  interval_cases n <;> norm_num at * <;> omega
theorem Wl (m b e f i:ℕ):fullRow m b e f i < 2^(m+2):=by
  have hr:=row_lt m b i
  have he:one e i ≤ 1:=Nat.and_le_right
  have hf:one f i ≤ 1:=Nat.and_le_right
  rw [Wk]
  simp only [pair,pow_add]
  norm_num
  nlinarith
theorem one_mask3 (v:ℕ) (j:Fin 2):one (v &&& 3) j.val=one v j.val:=by
  have h3:(3:ℕ).testBit j.val=true:=by fin_cases j <;> decide
  simp only [one_eq,Nat.testBit_and,h3,Bool.and_true]
theorem Xx (a e s:ℕ):cornerOK (a &&& 3) e s=cornerOK a e s:=by
  apply Bool.eq_iff_iff.mpr
  simp only [Xw,one_mask3]
theorem WD (m a e s:ℕ):lowerRow m (a &&& 3) e s=lowerRow m a e s:=by
  have h:(((a &&& 3) ^^^ e ^^^ s) &&& 3)=((a ^^^ e ^^^ s) &&& 3):=by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.testBit_xor]
    cases a.testBit j <;> cases e.testBit j <;> cases s.testBit j <;> cases (3:ℕ).testBit j <;> decide
  simp only [lowerRow,h]
theorem W7 (e f:ℕ) (j:Fin 2):pair (e &&& 3) (f &&& 3) j.val=pair e f j.val:=by
  simp only [pair,one_mask3]
end A146126Cert
namespace A146126Cert
theorem ZX (n x y c0 c1 a b e f:ℕ) (table:List (List ℕ))
    (hn0:7 ≤ n) (hn1:n ≤ 12)
    (hx:x < 2^n) (hy:y < 2^n) (hc0:c0 ≤ 5) (hc1:c1 ≤ 5)
    (ha:a < 4) (hb:b < 4) (he:e < 4) (hf:f < 4) :
    ZU n (keyPack n x y c0 c1 a b e f) table =
    ZY n (n-2) a b c0 c1 (pair e f 0) (pair e f 1) x y table:=by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=XO n x y c0 c1 a b e f hn0 hn1
    hx hy hc0 hc1 ha hb he hf
  let key:=keyPack n x y c0 c1 a b e f
  change ZY n (n-2) (field key (2*n+6) 2) (field key (2*n+8) 2)
    (field key (2*n) 3) (field key (2*n+3) 3)
    (pair (field key (2*n+10) 2) (field key (2*n+12) 2) 0)
    (pair (field key (2*n+10) 2) (field key (2*n+12) 2) 1)
    (field key 0 n) (field key n n) table=_
  dsimp only [key]
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
theorem ZW (n b e f:ℕ) (table:List (List ℕ))
    (hn0:7 ≤ n) (hn1:n ≤ 12)
    (ha:weight (n-2) (row (n-2) b 0) ≤ 5)
    (hb:weight (n-2) (row (n-2) b 1) ≤ 5) :
    ZU n (Z9 n (n-2) b e f) table=complete n (n-2) b e f table:=by
  have hm:n-2+2=n:=by omega
  have hx:fullRow (n-2) b e f (n-2-2) < 2^n:=by
    simpa only [hm] using Wl (n-2) b e f (n-2-2)
  have hy:fullRow (n-2) b e f (n-2-1) < 2^n:=by
    simpa only [hm] using Wl (n-2) b e f (n-2-1)
  have low (v:ℕ):v &&& 3 < 4:=lt_of_le_of_lt Nat.and_le_right (by decide)
  change ZU n (keyPack n
    (fullRow (n-2) b e f (n-2-2)) (fullRow (n-2) b e f (n-2-1))
    (weight (n-2) (row (n-2) b 0)) (weight (n-2) (row (n-2) b 1))
    (row (n-2) b 0 &&& 3) (row (n-2) b 1 &&& 3) (e &&& 3) (f &&& 3)) table=_
  rw [ZX _ _ _ _ _ _ _ _ _ table hn0 hn1 hx hy ha hb (low _) (low _) (low e) (low f)]
  have h0:pair (e &&& 3) (f &&& 3) 0=pair e f 0:=by simpa using W7 e f (0:Fin 2)
  have h1:pair (e &&& 3) (f &&& 3) 1=pair e f 1:=by simpa using W7 e f (1:Fin 2)
  rw [h0,h1]
  simp only [ZY,complete,Xx,WD,pair]
end A146126Cert
namespace A146126Cert
inductive Cache where
  | nil:Cache
  | nd:ℕ→ℕ→Cache→Cache→Cache
def Cache.lookup:Cache→ℕ→Option ℕ
  | .nil,_ => none
  | .nd k v l r,key => if key=k then some v else if key < k then l.lookup key else r.lookup key
def Cache.Valid (f:ℕ→ℕ):Cache→Prop
  | .nil => True
  | .nd k v l r => f k=v ∧ l.Valid f ∧ r.Valid f
def Cache.check (f:ℕ→ℕ):Cache→Bool
  | .nil => true
  | .nd k v l r => (f k == v) && l.check f && r.check f
theorem Cache.check_iff (f:ℕ→ℕ) (cache:Cache) :
    cache.check f=true ↔ cache.Valid f:=by
  induction cache with
  | nil => simp [check,Valid]
  | nd k v l r hl hr => simp [check,Valid,hl,hr,and_assoc]
theorem Cache.WC (f:ℕ→ℕ) (cache:Cache) (h:cache.Valid f)
    {key v:ℕ} (hv:cache.lookup key=some v):f key=v:=by
  induction cache with
  | nil => simp [lookup] at hv
  | nd k w l r hl hr =>
    obtain ⟨hk,hleft,hright⟩:=h
    simp only [lookup] at hv
    split at hv
    · rename_i hkey
      simpa [hkey,Option.some.inj hv] using hk
    · split at hv
      · exact hl hleft hv
      · exact hr hright hv
end A146126Cert
namespace A146126Cert
def Yf (n m b:ℕ) (table:List (List ℕ)):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    sumList (table.getD (colWeight m m b 0) []) fun e =>
      sumList (table.getD (colWeight m m b 1) []) fun f =>
        if V8 m h g e f then complete n m b e f table else 0
  else 0
def YY (n m:ℕ) (table:List (List ℕ)):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yf n m b table
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      YY n m table k (p+1) (b + (1 <<< p)) (p::ps)
def maskData (m:ℕ) (table:List (List ℕ)):List (List (ℕ × ℕ)) :=
  table.map (fun vs => vs.map (fun v => (v,bad m v &&& ((1 <<< (m-1))-1))))
def VG (s:List (ℕ × ℕ)) (f:ℕ × ℕ→ℕ):ℕ :=
  s.foldl (fun acc x => acc + f x) 0
def Yl (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            complete n m b e fv.1 table
          else 0
      else 0
  else 0
def Y2 (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yl n m b table data
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Y2 n m table data k (p+1) (b + (1 <<< p)) (p::ps)
theorem Ua (m h g e f:ℕ) :
    V8 m h g e f =
      ((((bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)) &&& (g ^^^ e)) == 0) &&
      (((((bad m e &&& ((1 <<< (m-1))-1)) &&& (e ^^^ g)) |||
        (bad m f &&& ((1 <<< (m-1))-1))) &&& (e ^^^ f)) == 0)):=by
  apply Bool.eq_iff_iff.mpr
  simp only [V8,Bool.and_eq_true,beq_iff_eq,
    Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
  have h0:bad m g &&& (g ^^^ h) &&& (g ^^^ e) &&& ((1 <<< (m-1))-1) =
      bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1) &&& (g ^^^ e):=by ac_rfl
  have h1:bad m e &&& (e ^^^ g) &&& (e ^^^ f) &&& ((1 <<< (m-1))-1) =
      bad m e &&& ((1 <<< (m-1))-1) &&& (e ^^^ g) &&& (e ^^^ f):=by ac_rfl
  have h2:bad m f &&& (f ^^^ e) &&& ((1 <<< (m-1))-1) =
      bad m f &&& ((1 <<< (m-1))-1) &&& (e ^^^ f):=by rw [Nat.xor_comm f e]; ac_rfl
  constructor
  · rintro ⟨⟨h0',h1'⟩,h2'⟩
    exact ⟨h0 ▸ h0',h1 ▸ h1',h2 ▸ h2'⟩
  · rintro ⟨h0',h1',h2'⟩
    exact ⟨⟨h0.symm ▸ h0',h1.symm ▸ h1'⟩,h2.symm ▸ h2'⟩
theorem VK (s:List ℕ) (g:ℕ→ℕ × ℕ) (F:ℕ × ℕ→ℕ) :
    VG (s.map g) F=sumList s (fun v => F (g v)):=by
  simp only [VG,sumList,List.foldl_map]
theorem WH (m:ℕ) (table:List (List ℕ)) (k:ℕ) :
    (maskData m table).getD k [] =
      (table.getD k []).map (fun v => (v,bad m v &&& ((1 <<< (m-1))-1))):=by
  simpa only [maskData,List.map_nil] using
    (List.getD_map (l:=table) (d:=[]) (n:=k)
      (fun vs:List ℕ => vs.map (fun v => (v,bad m v &&& ((1 <<< (m-1))-1)))))
theorem VF (s:List ℕ):sumList s (fun _ => 0)=0:=by
  simp [sumList]
theorem Yq (n m b:ℕ) (table:List (List ℕ)) :
    Yl n m b table (maskData m table) =
      Yf n m b table:=by
  simp only [Yl,Yf,WH,VK]
  split
  · apply congrArg (sumList (table.getD (colWeight m m b 0) []))
    funext e
    simp only [Ua]
    split_ifs with he
    · congr 1
      funext f
      simp [he]
    · simp [he,VF]
  · rfl
end A146126Cert
namespace A146126Cert
def Ym (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            match cache.lookup (Z9 n m b e fv.1) with
            | some value => value
            | none => complete n m b e fv.1 table
          else 0
      else 0
  else 0
end A146126Cert
namespace A146126Cert
theorem Yk (m b:ℕ) (table:List (List ℕ))
    (hm:5 ≤ m) (hm':m ≤ 10) :
    Yf (m+2) m b table=Ye (m+2) m b table:=by
  simp only [Yf,Ye,Xr,V9 m b _ _ hm hm']
  by_cases hn:W1 m b=true
  · by_cases hc:W1 m (((1 <<< (m*m))-1) ^^^ b)=true
    · simp [innerOK,hn,hc]
    · simp [innerOK,hn,hc,VF]
  · simp [innerOK,hn]
theorem Yp (m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (hd:data=maskData m table)
    (hm:5 ≤ m) (hm':m ≤ 10) :
    Yl (m+2) m b table data=Ye (m+2) m b table:=by
  subst data
  rw [Yq]
  exact Yk m b table hm hm'
end A146126Cert
namespace A146126
open Finset A146126NW A146126Cert
theorem Yo (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr0:3 ≤ r) (hr1:r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ))) (cache:Cache)
    (hcache:cache.Valid (fun key => ZU (r+4) key table)) :
    Ym (r+4) (r+2) b.val table data cache =
      Yl (r+4) (r+2) b.val table data:=by
  let X:RawFlat r:=(b,(0,0),(0,0))
  have ha0:weight (r+2) (row (r+2) b.val 0) ≤ 5:=Wd X hb 0
  have ha1:weight (r+2) (row (r+2) b.val 1) ≤ 5:=Wd X hb 1
  have heq (e f:ℕ):ZU (r+4) (Z9 (r+4) (r+2) b.val e f) table =
      complete (r+4) (r+2) b.val e f table:=by
    have hm:r+4-2=r+2:=by omega
    simpa only [hm] using ZW (r+4) b.val e f table (by omega) (by omega)
      (by simpa only [hm] using ha0) (by simpa only [hm] using ha1)
  dsimp only [Ym,Yl]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · cases hl:cache.lookup (Z9 (r+4) (r+2) b.val ev.1 fv.1) with
        | none => rfl
        | some v =>
          have hv:=Cache.WC (fun key => ZU (r+4) key table) cache hcache hl
          exact hv.symm.trans (heq ev.1 fv.1)
      · rfl
    · rfl
  · rfl
theorem Yn (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr0:3 ≤ r) (hr1:r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ))) (cache:Cache)
    (hd:data=maskData (r+2) table)
    (hcache:cache.Valid (fun key => ZU (r+4) key table)) :
    Ym (r+4) (r+2) b.val table data cache =
      Ye (r+4) (r+2) b.val table:=by
  rw [Yo r b hr0 hr1 hb table data cache hcache]
  exact Yp (r+2) b.val table data hd (by omega) (by omega)
end A146126
namespace A146126Cert
open Finset
theorem VS (M start k:ℕ) (F:Finset ℕ→ℕ) :
    (∑ s ∈ (Ico start M).powersetCard (k+1),F s) =
      ∑ p ∈ Ico start M,∑ s ∈ (Ico (p+1) M).powersetCard k,F (insert p s):=by
  symm
  rw [Finset.sum_sigma' (Ico start M)
    (fun p => (Ico (p+1) M).powersetCard k) (fun p s => F (insert p s))]
  apply Finset.sum_bij (fun p _ => insert p.1 p.2)
  · rintro ⟨p,s⟩ hp
    obtain ⟨hp,hs⟩:=mem_sigma.mp hp
    dsimp only at hp hs
    obtain ⟨hs,hcard⟩:=mem_powersetCard.mp hs
    have hn:p ∉ s:=by
      intro h
      have:=mem_Ico.mp (hs h)
      omega
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hp (fun x hx => ?_),?_⟩
    · have:=mem_Ico.mp (hs hx)
      have:=mem_Ico.mp hp
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · rw [card_insert_of_notMem hn,hcard]
  · rintro ⟨p,s⟩ hp ⟨q,t⟩ hq heq
    obtain ⟨hp,hs⟩:=mem_sigma.mp hp
    obtain ⟨hq,ht⟩:=mem_sigma.mp hq
    dsimp only at hp hs hq ht heq
    have hs':=(mem_powersetCard.mp hs).1
    have ht':=(mem_powersetCard.mp ht).1
    have hpq:p=q:=by
      have hp_in:p ∈ insert q t:=heq ▸ mem_insert_self p s
      have hq_in:q ∈ insert p s:=heq.symm ▸ mem_insert_self q t
      simp only [mem_insert] at hp_in hq_in
      rcases hp_in with hpq | hpq
      · exact hpq
      · have h1:=(mem_Ico.mp (ht' hpq)).1
        rcases hq_in with hqp | hqp
        · exact hqp.symm
        · have h2:=(mem_Ico.mp (hs' hqp)).1
          omega
    subst q
    have hps:p ∉ s:=by intro h; have:=(mem_Ico.mp (hs' h)).1; omega
    have hpt:p ∉ t:=by intro h; have:=(mem_Ico.mp (ht' h)).1; omega
    have hst:s=t:=by
      have h:=congrArg (fun S:Finset ℕ => S.erase p) heq
      simpa [hps,hpt] using h
    subst t
    rfl
  · intro s hs
    obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp hs
    have hne:s.Nonempty:=by rw [← card_pos,hcard]; omega
    let p:=s.min' hne
    have hp:p∈s:=min'_mem s hne
    refine ⟨⟨p,s.erase p⟩,?_,?_⟩
    · apply mem_sigma.mpr
      dsimp only
      refine ⟨hsub hp,mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro x hx
        obtain ⟨hxp,hxs⟩:=mem_erase.mp hx
        have hle:p≤x:=min'_le s x hxs
        have hxM:=(mem_Ico.mp (hsub hxs)).2
        exact mem_Ico.mpr ⟨by omega,hxM⟩
      · rw [card_erase_of_mem hp,hcard]; omega
    · exact insert_erase hp
  · intros; rfl
theorem VL (M start:ℕ) (F:ℕ→ℕ) :
    sumRange (M-start) start F=∑ p ∈ Ico start M,F p:=by
  by_cases h:start ≤ M
  · simpa [Nat.add_sub_of_le h] using VN (M-start) start F
  · have h':M ≤ start:=by omega
    simp [Nat.sub_eq_zero_of_le h',sumRange,Finset.Ico_eq_empty_of_le h']
def enumSum (M:ℕ):ℕ→ℕ→ℕ→(ℕ→ℕ)→ℕ
  | 0,_,b,F => F b
  | k+1,start,b,F =>
    sumRange (M-start) start fun p => enumSum M k (p+1) (b+2^p) F
theorem XH (M k start b:ℕ) (F:ℕ→ℕ) :
    enumSum M k start b F =
      ∑ s ∈ (Ico start M).powersetCard k,F (b+∑p∈s,2^p):=by
  induction k generalizing start b with
  | zero => simp [enumSum]
  | succ k ih =>
    rw [enumSum,VL,VS]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ih]
    apply Finset.sum_congr rfl
    intro s hs
    have hn:p ∉ s:=by
      intro h
      have h':=(Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hs).1 h)).1
      omega
    rw [Finset.sum_insert hn]
    congr 1
    omega
theorem XJ (M k:ℕ) (F:ℕ→ℕ) :
    enumSum M k 0 0 F=∑ s ∈ (range M).powersetCard k,F (∑p∈s,2^p):=by
  simpa using XH M k 0 0 F
theorem Zn {M b:ℕ} (hb:b < 2^M) :
    b.bitIndices.toFinset ⊆ range M:=by
  intro p hp
  have hp':b.testBit p=true:=by simpa using hp
  apply Finset.mem_range.mpr
  by_contra h
  have hpow:2^M ≤ 2^p:=Nat.pow_le_pow_right (by decide) (by omega)
  have he:=Nat.testBit_lt_two_pow (hb.trans_le hpow)
  rw [hp'] at he
  contradiction
theorem Zm {M b:ℕ} (hb:b < 2^M) :
    b.bitIndices.toFinset=(range M).filter (fun p => b.testBit p=true):=by
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨Zn hb hp,by simpa using hp⟩
  · intro hp
    simpa using (mem_filter.mp hp).2
theorem Zl {M b:ℕ} (hb:b < 2^M) :
    b.bitIndices.toFinset.card=weight M b:=by
  rw [Zm hb,Finset.card_filter,UI]
theorem VT {M:ℕ} {s:Finset ℕ} (hs:s ⊆ range M) :
    (∑p∈s,2^p) < 2^M :=
  Nat.geomSum_lt (by decide) (fun p hp => mem_range.mp (hs hp))
theorem XI (M k:ℕ) (F:ℕ→ℕ) :
    enumSum M k 0 0 F =
      ∑ b:Fin (2^M),if weight M b.val=k then F b.val else 0:=by
  rw [XJ]
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun b _ => b.val.bitIndices.toFinset)
  · intro b hb
    obtain ⟨_,hb⟩:=mem_filter.mp hb
    apply mem_powersetCard.mpr
    exact ⟨Zn b.isLt,(Zl b.isLt).trans hb⟩
  · intro b hb c hc he
    apply Fin.ext
    simpa only [Finset.sum_toFinset_bitIndices_two_pow] using
      congrArg (fun s:Finset ℕ => ∑p∈s,(2:ℕ)^p) he
  · intro s hs
    obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp hs
    let b:Fin (2^M):=⟨∑p∈s,2^p,VT hsub⟩
    refine ⟨b,?_,?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [←Zl b.isLt]
      simpa [b] using hcard
    · simp [b]
  · intro b hb
    simp
end A146126Cert
open Finset
namespace A146126Cert
def YZ (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => F b
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      YZ m F k (p+1) (b + (1 <<< p)) (p::ps)
theorem Vd (m b upper:ℕ) (ps:List ℕ) :
    Vb m b ps upper ≤ upper:=by
  by_contra h
  have hh:=(Vc m b upper upper ps).mp (by omega)
  omega
theorem VX (s:Finset ℕ) (j:ℕ) :
    (∑ p ∈ s,2^p).testBit j=decide (j ∈ s):=by
  apply Bool.eq_iff_iff.mpr
  have hh:=congrArg (fun t:Finset ℕ => j ∈ t)
    (Finset.toFinset_bitIndices_sum_two_pow s)
  simpa only [List.mem_toFinset,Nat.mem_bitIndices,decide_eq_true_eq] using Iff.of_eq hh
theorem Zq (P T:Finset ℕ) (q:ℕ)
    (hT:∀ t ∈ T,q ≤ t) :
    ∀ j < q,(∑p ∈ P ∪ T,2^p).testBit j=(∑p ∈ P,2^p).testBit j:=by
  intro j hj
  have hn:j ∉ T:=by intro ht; have:=hT j ht; omega
  simp [VX,hn]
theorem W3 (m k start q:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P)
    (hq:q ∈ Ico start (m*m))
    (hout:Vb m (∑p∈P,2^p) ps (m*m-k) ≤ q) :
    enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F=0:=by
  rw [XH]
  apply sum_eq_zero
  intro T hT
  obtain ⟨hT,hc⟩:=mem_powersetCard.mp hT
  have hq':=mem_Ico.mp hq
  have hfuture:∀ t ∈ insert q T,q ≤ t:=by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact le_rfl
    · have:=(mem_Ico.mp (hT ht)).1; omega
  have hqT:q ∉ T:=by
    intro ht
    have:=(mem_Ico.mp (hT ht)).1
    omega
  have hdis:Disjoint P (insert q T):=by
    apply disjoint_left.mpr
    intro t ht ht'
    have hlt:=mem_range.mp (hP ht)
    have hle:=hfuture t ht'
    omega
  have hsum:(∑p∈P,2^p)+2^q+(∑p∈T,2^p)=∑p∈P ∪ insert q T,2^p:=by
    rw [sum_union hdis,sum_insert hqT]
    omega
  rw [hsum]
  by_contra hf
  have hfinal:=hF _ hf
  have hcard:=card_le_card hT
  rw [Nat.card_Ico,hc] at hcard
  have hqmax:q < m*m-k:=by omega
  have hprefix:=Ve m (∑p∈P,2^p) (∑p∈P ∪ insert q T,2^p)
    q (m*m-k) ps hm hm' hfinal (Zq P (insert q T) q hfuture)
    (fun p hp => ⟨mem_range.mp (hPM (hps p hp)),by
      simp [VX,hps p hp]⟩) hqmax
  omega
theorem Y0 (m k start:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P) :
    YZ m F k start (∑p∈P,2^p) ps =
      enumSum (m*m) k start (∑p∈P,2^p) F:=by
  induction k generalizing start P ps with
  | zero => rfl
  | succ k ih =>
    let bound:=Vb m (∑p∈P,2^p) ps (m*m-k)
    have hbound:bound ≤ m*m:=(Vd m _ _ ps).trans (Nat.sub_le _ _)
    change (sumRange (bound-start) start fun q =>
      YZ m F k (q+1) ((∑p∈P,2^p)+(1 <<< q)) (q::ps)) =
      sumRange (m*m-start) start (fun q => enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F)
    rw [VL,VL]
    calc
      (∑ q ∈ Ico start bound,
          YZ m F k (q+1) ((∑p∈P,2^p)+(1 <<< q)) (q::ps)) =
          ∑ q ∈ Ico start bound,enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F:=by
        apply sum_congr rfl
        intro q hq
        have hq':=mem_Ico.mp hq
        have hqM:q < m*m:=by omega
        have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
        have hsum:(∑p∈insert q P,2^p)=(∑p∈P,2^p)+2^q:=by
          rw [sum_insert hn]; omega
        simp only [Nat.shiftLeft_eq,Nat.one_mul]
        rw [← hsum]
        apply ih
        · intro p hp
          rcases mem_insert.mp hp with rfl | hp
          · exact mem_range.mpr (by omega)
          · have:=mem_range.mp (hP hp)
            exact mem_range.mpr (by omega)
        · exact insert_subset (mem_range.mpr hqM) hPM
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (hps p hp)
      _=∑ q ∈ Ico start (m*m),enumSum (m*m) k (q+1) ((∑p∈P,2^p)+2^q) F:=by
        apply sum_subset
        · intro q hq
          have:=mem_Ico.mp hq
          exact mem_Ico.mpr ⟨by omega,by omega⟩
        · intro q hq hout
          apply W3 m k start q P ps F hm hm' hF hP hPM hps hq
          have:=mem_Ico.mp hq
          have hb:¬ q < bound:=by intro hh; exact hout (mem_Ico.mpr ⟨this.1,hh⟩)
          exact le_of_not_gt hb
theorem Y1 (m k:ℕ) (F:ℕ→ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true) :
    YZ m F k 0 0 []=enumSum (m*m) k 0 0 F:=by
  simpa using Y0 m k 0 ∅ [] F hm hm' hF
    (empty_subset _) (empty_subset _) (by simp)
def YX (n m:ℕ) (table:List (List ℕ)):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Ye n m b table
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      YX n m table k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126
open Finset A146126Cert
end A146126
namespace A146126Cert
def Y3 (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Ym n m b table data cache
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Y3 n m table data cache k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Zw (n m a e:ℕ) (vs:List ℕ):List (ℕ × ℕ) :=
  (vs.filter (fun s => cornerOK a e s)).map (fun s =>
    let w:=lowerRow m a e s
    (w,bad n w))
def Zu (n m:ℕ) (table:List (List ℕ)):List (List (List (ℕ × ℕ))) :=
  table.map (fun vs => (List.range 16).map (fun ae => Zw n m (ae % 4) (ae / 4) vs))
def ZZ (n aLow bLow c₀ c₁ e₀ e₁ x y:ℕ)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let qy:=bad n y &&& (y ^^^ x)
  VG ((bottom.getD c₀ []).getD (aLow+4*e₀) []) fun zv =>
    let z:=zv.1
    if (qy &&& (y ^^^ z)) == 0 then
      let qz:=zv.2 &&& (z ^^^ y)
      VG ((bottom.getD c₁ []).getD (bLow+4*e₁) []) fun wv =>
        (((qz ||| wv.2) &&& (z ^^^ wv.1)) == 0).toNat
    else 0
def ckr (n key:ℕ) (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let mask:=(1 <<< n)-1
  let eraw:=(key >>> (2*n+10)) &&& 3
  let fraw:=(key >>> (2*n+12)) &&& 3
  ZZ n ((key >>> (2*n+6)) &&& 3) ((key >>> (2*n+8)) &&& 3)
    ((key >>> (2*n)) &&& 7) ((key >>> (2*n+3)) &&& 7)
    (one eraw 0 + 2*one fraw 0) (one eraw 1 + 2*one fraw 1)
    (key &&& mask) ((key >>> n) &&& mask) bottom
def Yt (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            let key:=Z9 n m b e fv.1
            match cache.lookup key with
            | some value => value
            | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xn (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yt n m b table data cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xn n m table data cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
theorem Zv (n m c a e:ℕ) (table:List (List ℕ))
    (ha:a<4) (he:e<4) :
    ((Zu n m table).getD c []).getD (a+4*e) [] =
      Zw n m a e (table.getD c []):=by
  have hi:a+4*e<16:=by omega
  have ha':(a+4*e)%4=a:=by omega
  have he':(a+4*e)/4=e:=by omega
  induction table generalizing c with
  | nil => simp [Zu,Zw]
  | cons vs table ih =>
    cases c with
    | zero =>
      simp [Zu,List.getD,hi,ha',he']
    | succ c => simpa [Zu,List.getD] using ih c
theorem VH (n m a e:ℕ) (vs:List ℕ) (F:ℕ × ℕ→ℕ) :
    VG (Zw n m a e vs) F =
      sumList vs (fun s => if cornerOK a e s then
        F (lowerRow m a e s,bad n (lowerRow m a e s)) else 0):=by
  rw [Zw,VK]
  rw [VE,VE]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases h:cornerOK a e v <;> simp [h,ih]
theorem Zx (n y z w:ℕ) :
    (middleOK n y z w && edgeOK n w z) =
      ((((bad n z &&& (z ^^^ y)) ||| bad n w) &&& (z ^^^ w)) == 0):=by
  apply Bool.eq_iff_iff.mpr
  simp only [middleOK,edgeOK,Bool.and_eq_true,beq_iff_eq,
    Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
  rw [Nat.xor_comm w z]
theorem Z0 (n m a b c₀ c₁ e₀ e₁ x y:ℕ)
    (table:List (List ℕ)) (ha:a<4) (hb:b<4) (he₀:e₀<4) (he₁:e₁<4) :
    ZZ n a b c₀ c₁ e₀ e₁ x y (Zu n m table) =
      ZY n m a b c₀ c₁ e₀ e₁ x y table:=by
  simp only [ZZ,Zv n m c₀ a e₀ table ha he₀,
    Zv n m c₁ b e₁ table hb he₁,VH,ZY]
  apply congrArg (sumList _)
  funext s
  split
  · change (if middleOK n x y (lowerRow m a e₀ s) then _ else _)=_
    split
    · apply congrArg (sumList _)
      funext t
      split
      · simp only [Zx]
      · rfl
    · rfl
  · rfl
theorem ZV (n key:ℕ) (table:List (List ℕ)) :
    ckr n key (Zu n (n-2) table)=ZU n key table:=by
  unfold ckr ZU
  apply Z0
  · exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · have h0:one ((key >>> (2*n+10)) &&& 3) 0 ≤ 1:=Nat.and_le_right
    have h1:one ((key >>> (2*n+12)) &&& 3) 0 ≤ 1:=Nat.and_le_right
    omega
  · have h0:one ((key >>> (2*n+10)) &&& 3) 1 ≤ 1:=Nat.and_le_right
    have h1:one ((key >>> (2*n+12)) &&& 3) 1 ≤ 1:=Nat.and_le_right
    omega
end A146126Cert
namespace A146126
open A146126Cert
theorem Yw (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hd:bottom=Zu (r+4) (r+2) table) :
    Yt (r+4) (r+2) b.val table data cache bottom =
      Ym (r+4) (r+2) b.val table data cache:=by
  subst bottom
  let X:RawFlat r:=(b,(0,0),(0,0))
  have ha0:weight (r+2) (row (r+2) b.val 0) ≤ 5:=Wd X hb 0
  have ha1:weight (r+2) (row (r+2) b.val 1) ≤ 5:=Wd X hb 1
  have heq (e f:ℕ):ckr (r+4) (Z9 (r+4) (r+2) b.val e f)
      (Zu (r+4) (r+2) table)=complete (r+4) (r+2) b.val e f table:=by
    have hm:r+4-2=r+2:=by omega
    have hrows:=ZV (r+4) (Z9 (r+4) (r+2) b.val e f) table
    simp only [hm] at hrows
    rw [hrows]
    simpa only [hm] using ZW (r+4) b.val e f table (by omega) (by omega)
      (by simpa only [hm] using ha0) (by simpa only [hm] using ha1)
  dsimp only [Yt,Ym]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · cases hl:cache.lookup (Z9 (r+4) (r+2) b.val ev.1 fv.1) with
        | none => exact heq ev.1 fv.1
        | some v => rfl
      · rfl
    · rfl
  · rfl
end A146126
namespace A146126Cert
def coreKey (n m b:ℕ):ℕ :=
  row m b (m-2) + (row m b (m-1) <<< n) +
  (weight m (row m b 0) <<< (2*n)) + (weight m (row m b 1) <<< (2*n+3)) +
  ((row m b 0 &&& 3) <<< (2*n+6)) + ((row m b 1 &&& 3) <<< (2*n+8))
def XL (n m e f:ℕ):ℕ :=
  (one e (m-2) <<< m) + (one f (m-2) <<< (m+1)) +
  (((one e (m-1) <<< m) + (one f (m-1) <<< (m+1))) <<< n) +
  ((e &&& 3) <<< (2*n+10)) + ((f &&& 3) <<< (2*n+12))
def Yu (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=coreKey n m b
    let cheap:=weight m (row m b 0) + weight m (row m b 1) <= 1
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VG (data.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2 &&& (e ^^^ g)
        VG (data.getD (colWeight m m b 1) []) fun fv =>
          if ((qe ||| fv.2) &&& (e ^^^ fv.1)) == 0 then
            let key:=base + XL n m e fv.1
            if cheap then ckr n key bottom else
              match cache.lookup key with
              | some value => value
              | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xo (n m:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yu n m b table data cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xo n m table data cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
theorem Ya (n m b e f:ℕ) :
    Z9 n m b e f=coreKey n m b + XL n m e f:=by
  unfold Z9 coreKey XL fullRow
  simp only [Nat.shiftLeft_eq]
  ring
theorem Yv (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (hc:cache.Valid (fun key => ckr n key bottom)) :
    Yu n m b table data cache bottom =
      Yt n m b table data cache bottom:=by
  simp only [Yu,Yt,←Ya]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · split
        · cases hl:cache.lookup (Z9 n m b ev.1 fv.1) with
          | none => rfl
          | some v => exact Cache.WC _ cache hc hl
        · rfl
      · rfl
    · rfl
  · rfl
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Uk (data:List (List (ℕ × ℕ))):List (List (ℕ × ℕ × List (List (ℕ × ℕ)))) :=
  data.map (fun es => es.map (fun ev =>
    (ev.1,ev.2,data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (ev.1 ^^^ fv.1)) == 0)))))
def VP (s:List (ℕ × ℕ × List (List (ℕ × ℕ))))
    (f:ℕ × ℕ × List (List (ℕ × ℕ))→ℕ):ℕ :=
  s.foldl (fun acc x => acc + f x) 0
def YA (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=coreKey n m b
    let cheap:=weight m (row m b 0) + weight m (row m b 1) <= 1
    let g:=ZL m b (m-1)
    let h:=ZL m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VP (trans.getD (colWeight m m b 0) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD (colWeight m m b 1) []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            let key:=base + XL n m e fv.1
            if cheap then ckr n key bottom else
              match cache.lookup key with
              | some value => value
              | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xp (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => YA n m b table trans cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xp n m table trans cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
theorem VQ (s:List (ℕ × ℕ))
    (g:ℕ × ℕ→ℕ × ℕ × List (List (ℕ × ℕ)))
    (F:ℕ × ℕ × List (List (ℕ × ℕ))→ℕ) :
    VP (s.map g) F=VG s (fun v => F (g v)):=by
  simp only [VP,VG,List.foldl_map]
theorem VI (s:List (ℕ × ℕ)) (F:ℕ × ℕ→ℕ) :
    VG s F=(s.map F).sum:=by
  have h (xs:List (ℕ × ℕ)) (a:ℕ) :
      xs.foldl (fun acc x => acc+F x) a=a+(xs.map F).sum:=by
    induction xs generalizing a with
    | nil => simp
    | cons v xs ih => simp [ih,Nat.add_assoc]
  simpa only [VG,Nat.zero_add] using h s 0
theorem VJ (s:List (ℕ × ℕ)) (P:ℕ × ℕ→Bool) (F:ℕ × ℕ→ℕ) :
    VG (s.filter P) F=VG s (fun v => if P v then F v else 0):=by
  rw [VI,VI]
  induction s with
  | nil => rfl
  | cons v s ih => cases hp:P v <;> simp [hp,ih]
theorem Ul (data:List (List (ℕ × ℕ))) (k:ℕ) :
    (Uk data).getD k [] =
      (data.getD k []).map (fun ev =>
        (ev.1,ev.2,data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (ev.1 ^^^ fv.1)) == 0)))):=by
  simpa only [Uk,List.map_nil] using
    (List.getD_map (l:=data) (d:=[]) (n:=k) (fun es:List (ℕ × ℕ) => es.map
      (fun ev => (ev.1,ev.2,data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (ev.1 ^^^ fv.1)) == 0))))))
theorem XP (data:List (List (ℕ × ℕ))) (k e:ℕ) :
    (data.map (fun fs => fs.filter (fun fv => (fv.2 &&& (e ^^^ fv.1)) == 0))).getD k [] =
      (data.getD k []).filter (fun fv => (fv.2 &&& (e ^^^ fv.1)) == 0):=by
  simpa only [List.filter_nil] using
    (List.getD_map (l:=data) (d:=[]) (n:=k)
      (fun fs:List (ℕ × ℕ) => fs.filter (fun fv => (fv.2 &&& (e ^^^ fv.1)) == 0)))
theorem YB (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) :
    YA n m b table (Uk data) cache bottom =
      Yu n m b table data cache bottom:=by
  simp only [YA,Yu,Ul,
    VQ,XP,VJ]
  split
  · apply congrArg (VG _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      simp only [Nat.and_or_distrib_right,beq_iff_eq,Nat.or_eq_zero_iff]
      split_ifs <;> simp_all <;> rfl
    · rfl
  · rfl
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
open Finset
def gatherC:ℕ→ℕ
  | 5 => 33825 | 6 => 17043521 | 7 => 34630287489
  | 8 => 282578800148737 | 9 => 9241421688590303745 | 10 => 1210107565283851686118401
  | _ => 0
def gatherP:ℕ→ℕ
  | 5 => 4369 | 6 => 1082401 | 7 => 1090785345
  | 8 => 4432676798593 | 9 => 72340172838076673 | 10 => 4731607904558235517441
  | _ => 0
def Vz (m q:ℕ):ℕ :=
  sumRange (m-1) 0 (fun i => one q i <<< (i*m))
def gatherLow (m x:ℕ):ℕ :=
  ((x * gatherP m) >>> ((m-2)*(m-1))) &&& ((1 <<< (m-1))-1)
def ZM (m b j:ℕ):ℕ :=
  gatherLow m ((b >>> j) &&& gatherC m) + (one b ((m-1)*m+j) <<< (m-1))
theorem VC (m q:ℕ) (hm:0 < m) :
    Vz m q=∑ p ∈ ((range (m-1)).filter (fun i => q.testBit i)).image (fun i => i*m),2^p:=by
  rw [Finset.sum_image]
  · rw [Vz,VN]
    simp only [Nat.zero_add,Nat.Ico_zero_eq_range,Finset.sum_filter,one_eq,Nat.shiftLeft_eq]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hm h
theorem VA (m q p:ℕ) (hm:0 < m) :
    (Vz m q).testBit p=decide (∃ i < m-1,q.testBit i=true ∧ i*m=p):=by
  rw [VC m q hm,VX]
  congr 1
  simp [Finset.mem_image,Finset.mem_filter,and_assoc]
theorem Wm (m p:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    (gatherC m).testBit p=decide (∃ i < m-1,i*m=p):=by
  have h:gatherC m=∑ i ∈ (range (m-1)).image (fun i => i*m),2^i:=by
    interval_cases m <;> decide +kernel
  rw [h,VX]
  congr 1
  simp [Finset.mem_image]
theorem VB (m b j:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    Vz m (ZL m b j % 2^(m-1))=(b >>> j) &&& gatherC m:=by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [VA m _ p (by omega),Nat.testBit_and,Nat.testBit_shiftRight,Wm m p hm hm']
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true,Nat.testBit_mod_two_pow,ZO,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,⟨hi',him,hb⟩,he⟩
    subst p
    exact ⟨by simpa [Nat.add_comm] using hb,i,hi,rfl⟩
  · rintro ⟨hb,i,hi,rfl⟩
    exact ⟨i,hi,⟨hi,by omega,by simpa [Nat.add_comm] using hb⟩,rfl⟩
private theorem Wo:∀ q:Fin 16,gatherLow 5 (Vz 5 q.val)=q.val:=by decide +kernel
private theorem Wp:∀ q:Fin 32,gatherLow 6 (Vz 6 q.val)=q.val:=by decide +kernel
private theorem Wq:∀ q:Fin 64,gatherLow 7 (Vz 7 q.val)=q.val:=by decide +kernel
private theorem Wr:∀ q:Fin 128,gatherLow 8 (Vz 8 q.val)=q.val:=by decide +kernel
private theorem Ws:∀ q:Fin 256,gatherLow 9 (Vz 9 q.val)=q.val:=by decide +kernel
private theorem Wn:∀ q:Fin 512,gatherLow 10 (Vz 10 q.val)=q.val:=by decide +kernel
theorem Wt (m q:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) (hq:q < 2^(m-1)) :
    gatherLow m (Vz m q)=q:=by
  interval_cases m
  · exact Wo ⟨q,hq⟩
  · exact Wp ⟨q,hq⟩
  · exact Wq ⟨q,hq⟩
  · exact Wr ⟨q,hq⟩
  · exact Ws ⟨q,hq⟩
  · exact Wn ⟨q,hq⟩
theorem ZQ (m b j:ℕ) (hm:0 < m) :
    ZL m b j >>> (m-1)=one b ((m-1)*m+j):=by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,ZO,one_eq]
  cases i with
  | zero =>
    simp only [Nat.add_zero,show m-1 < m by omega,decide_true,Bool.true_and]
    cases b.testBit ((m-1)*m+j) <;> decide
  | succ i =>
    have hi:¬m-1+(i+1) < m:=by omega
    simp only [hi,decide_false,Bool.false_and]
    cases b.testBit ((m-1)*m+j) <;> simp
    exact Nat.testBit_two_pow_of_ne (by omega:0 ≠ i+1)
theorem ZN (m b j:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    ZM m b j=ZL m b j:=by
  unfold ZM
  rw [← VB m b j hm hm',
    Wt m _ hm hm' (Nat.mod_lt _ (by positivity))]
  have h:=Nat.mod_add_div (ZL m b j) (2^(m-1))
  rw [← Nat.shiftRight_eq_div_pow,ZQ m b j (by omega)] at h
  simpa only [Nat.shiftLeft_eq,Nat.mul_comm] using h
end A146126Cert
namespace A146126Cert
open Finset
def popWord:ℕ→ℕ
  | 5 => 0x54434332433232214332322132212110
  | 6 => 0x6554544354434332544343324332322154434332433232214332322132212110
  | 7 => 0x76656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | 8 => 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | 9 => 0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | 10 => 0xa998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343328776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322198878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  | _ => 0
def popFast (m v:ℕ):ℕ:=(popWord m >>> (4*v)) &&& 15
set_option maxRecDepth 10000 in
private def popFast_5:∀ v:Fin 32,popFast 5 v=weight 5 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_6:∀ v:Fin 64,popFast 6 v=weight 6 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_7:∀ v:Fin 128,popFast 7 v=weight 7 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_8:∀ v:Fin 256,popFast 8 v=weight 8 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def popFast_9:∀ v:Fin 512,popFast 9 v=weight 9 v:=by decide +kernel
set_option maxRecDepth 10000 in
private def W9:∀ v:Fin 1024,popFast 10 v=weight 10 v:=by decide +kernel
theorem Va (m v:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) (hv:v < 2^m) :
    popFast m v=weight m v:=by
  interval_cases m
  · exact popFast_5 ⟨v,hv⟩
  · exact popFast_6 ⟨v,hv⟩
  · exact popFast_7 ⟨v,hv⟩
  · exact popFast_8 ⟨v,hv⟩
  · exact popFast_9 ⟨v,hv⟩
  · exact W9 ⟨v,hv⟩
theorem ZK (m b j:ℕ) :
    colWeight m m b j=weight m (ZL m b j):=by
  rw [ZJ,UI]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ZO]
  simp only [Finset.mem_range.mp hi,decide_true,Bool.true_and]
theorem ZR (m b j:ℕ):ZL m b j < 2^m:=by
  rw [ZS]
  apply Nat.geomSum_lt (by decide)
  intro i hi
  exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
end A146126Cert
namespace A146126Cert
def YG (n m b:ℕ):ℕ :=
  row m b (m-2) + (row m b (m-1) <<< n) +
  (popFast m (row m b 0) <<< (2*n)) + (popFast m (row m b 1) <<< (2*n+3)) +
  ((row m b 0 &&& 3) <<< (2*n+6)) + ((row m b 1 &&& 3) <<< (2*n+8))
def Yr (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=YG n m b
    let cheap:=popFast m (row m b 0) + popFast m (row m b 1) <= 1
    let g:=ZM m b (m-1)
    let h:=ZM m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VP (trans.getD (popFast m (ZM m b 0)) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD (popFast m (ZM m b 1)) []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            let key:=base + XL n m e fv.1
            if cheap then ckr n key bottom else
              match cache.lookup key with
              | some value => value
              | none => ckr n key bottom
          else 0
      else 0
  else 0
def Y4 (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => Yr n m b table trans cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Y4 n m table trans cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126Cert
theorem YH (n m b:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    YG n m b=coreKey n m b:=by
  have hp (i:ℕ):=Va m (row m b i) hm hm' (row_lt m b i)
  simp only [YG,coreKey,hp]
theorem Ys (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hm:5 ≤ m) (hm':m ≤ 10) :
    Yr n m b table trans cache bottom =
      YA n m b table trans cache bottom:=by
  have hp (i:ℕ):=Va m (row m b i) hm hm' (row_lt m b i)
  have hg (j:ℕ):=ZN m b j hm hm'
  have hc (j:ℕ):popFast m (ZL m b j)=colWeight m m b j:=by
    rw [Va m _ hm hm' (ZR m b j),ZK]
  simp only [Yr,YA,YH n m b hm hm',
    hc,hg,hp]
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Z2 (n m e₀ e₁ x y:ℕ):ℕ :=
  let z:=e₀ <<< m
  let w:=e₁ <<< m
  let qy:=bad n y &&& (y ^^^ x)
  let qz:=bad n z &&& (z ^^^ y)
  (((qy &&& (y ^^^ z)) == 0) && (((qz ||| bad n w) &&& (z ^^^ w)) == 0)).toNat
theorem Z6 (n m e₀ e₁ x y:ℕ) :
    Z2 n m e₀ e₁ x y =
      (middleOK n x y (e₀ <<< m) &&
        (middleOK n y (e₀ <<< m) (e₁ <<< m) && edgeOK n (e₁ <<< m) (e₀ <<< m))).toNat:=by
  rw [Zx]
  rfl
theorem Z1 (n m e₀ e₁ x y:ℕ) (table:List (List ℕ))
    (ht:table.getD 0 []=[0]) (he₀:e₀ < 4) (he₁:e₁ < 4) :
    ZY n m 0 0 0 0 e₀ e₁ x y table=Z2 n m e₀ e₁ x y:=by
  have h₀:e₀ &&& 3=e₀:=by
    simpa using (Nat.and_two_pow_sub_one_eq_mod e₀ 2).trans (Nat.mod_eq_of_lt he₀)
  have h₁:e₁ &&& 3=e₁:=by
    simpa using (Nat.and_two_pow_sub_one_eq_mod e₁ 2).trans (Nat.mod_eq_of_lt he₁)
  rw [Z6]
  simp only [ZY,ht,sumList,List.foldl_cons,List.foldl_nil,Nat.zero_add,
    cornerOK,Nat.zero_xor,Nat.xor_zero,Nat.and_zero,beq_self_eq_true,↓reduceIte,
    lowerRow,h₀,h₁]
  cases middleOK n x y (e₀ <<< m) <;> rfl
theorem Z8 (n m b e f:ℕ) (table:List (List ℕ))
    (ht:table.getD 0 []=[0]) (h₀:row m b 0=0) (h₁:row m b 1=0) :
    complete n m b e f table =
      Z2 n m (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
        (fullRow m b e f (m-2)) (fullRow m b e f (m-1)):=by
  have hw:weight m 0=0:=by simp [UI]
  change ZY n m (row m b 0) (row m b 1)
    (weight m (row m b 0)) (weight m (row m b 1))
    (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
    (fullRow m b e f (m-2)) (fullRow m b e f (m-1)) table=_
  rw [h₀,h₁,hw]
  apply Z1 _ _ _ _ _ _ table ht
  · have h0:one e 0 ≤ 1:=Nat.and_le_right
    have h1:one f 0 ≤ 1:=Nat.and_le_right
    omega
  · have h0:one e 1 ≤ 1:=Nat.and_le_right
    have h1:one f 1 ≤ 1:=Nat.and_le_right
    omega
theorem ZG (m:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    ((List.range 6).map (masks m)).getD 0 []=[0]:=by
  change masks m 0=[0]
  interval_cases m <;> decide +kernel
end A146126Cert
namespace A146126Cert
def Z3 (n m b e f:ℕ):ℕ :=
  Z2 n m (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
    (fullRow m b e f (m-2)) (fullRow m b e f (m-1))
def YC (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=YG n m b
    let zero:=popFast m (row m b 0) + popFast m (row m b 1) == 0
    let cheap:=popFast m (row m b 0) + popFast m (row m b 1) <= 1
    let g:=ZM m b (m-1)
    let h:=ZM m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    VP (trans.getD (popFast m (ZM m b 0)) []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD (popFast m (ZM m b 1)) []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            if zero then Z3 n m b e fv.1 else
              let key:=base + XL n m e fv.1
              if cheap then ckr n key bottom else
                match cache.lookup key with
                | some value => value
                | none => ckr n key bottom
          else 0
      else 0
  else 0
def Xq (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => YC n m b table trans cache bottom
  | k+1,start,b,ps =>
    let bound:=Vb m b ps (m*m-k)
    sumRange (bound-start) start fun p =>
      Xq n m table trans cache bottom k (p+1) (b + (1 <<< p)) (p::ps)
end A146126Cert
namespace A146126Cert
theorem XK {m v:ℕ} (hv:v < 2^m) (h:weight m v=0):v=0:=by
  have hs:=Finset.card_eq_zero.mp ((Zl hv).trans h)
  apply Nat.zero_of_testBit_eq_false
  intro i
  have hi:i ∉ v.bitIndices.toFinset:=by rw [hs]; simp
  simpa using hi
theorem Z4 (n b e f:ℕ) (table:List (List ℕ))
    (hn:7 ≤ n) (hn':n ≤ 12) (ht:table.getD 0 []=[0])
    (h₀:row (n-2) b 0=0) (h₁:row (n-2) b 1=0) :
    Z3 n (n-2) b e f =
      ckr n (YG n (n-2) b + XL n (n-2) e f)
        (Zu n (n-2) table):=by
  have ha:weight (n-2) (row (n-2) b 0) ≤ 5:=by simp [h₀,UI]
  have hb:weight (n-2) (row (n-2) b 1) ≤ 5:=by simp [h₁,UI]
  rw [YH _ _ _ (by omega) (by omega),←Ya,
    ZV,ZW n b e f table hn hn' ha hb]
  exact (Z8 n (n-2) b e f table ht h₀ h₁).symm
theorem YD (n b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (hn:7 ≤ n) (hn':n ≤ 12) (ht:table.getD 0 []=[0]) :
    YC n (n-2) b table trans cache (Zu n (n-2) table) =
      Yr n (n-2) b table trans cache (Zu n (n-2) table):=by
  simp only [YC,Yr]
  split
  · apply congrArg (VP _)
    funext ev
    split
    · apply congrArg (VG _)
      funext fv
      split
      · split
        · rename_i hz
          have hsum:popFast (n-2) (row (n-2) b 0) + popFast (n-2) (row (n-2) b 1)=0:=by
            simpa using hz
          have hw:=hsum
          rw [Va _ _ (by omega) (by omega) (row_lt _ _ _),
            Va _ _ (by omega) (by omega) (row_lt _ _ _)] at hw
          have h₀:=XK (row_lt (n-2) b 0) (show weight (n-2) (row (n-2) b 0)=0 by omega)
          have h₁:=XK (row_lt (n-2) b 1) (show weight (n-2) (row (n-2) b 1)=0 by omega)
          simp only [hsum,Nat.zero_le,↓reduceIte]
          exact Z4 n b ev.1 fv.1 table hn hn' ht h₀ h₁
        · rfl
      · rfl
    · rfl
  · rfl
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
open Finset
def firstNeed (m b:ℕ):List ℕ→Option ℕ
  | [] => none
  | p :: ps =>
    if p / m + 1 < m && p % m + 1 < m && !Zg m b p
    then some p else firstNeed m b ps
theorem XY (m b:ℕ) (ps:List ℕ) (p:ℕ)
    (h:firstNeed m b ps=some p) :
    p ∈ ps ∧ p / m + 1 < m ∧ p % m + 1 < m ∧ Zg m b p=false:=by
  induction ps with
  | nil => simp [firstNeed] at h
  | cons a ps ih =>
    simp only [firstNeed] at h
    split at h
    · rename_i ha
      have he:a=p:=Option.some.inj h
      subst a
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ha
      exact ⟨by simp,ha.1.1,ha.1.2,ha.2⟩
    · obtain ⟨hp,hr,hc,hn⟩:=ih h
      exact ⟨by simp [hp],hr,hc,hn⟩
def finalTwo (m:ℕ) (F:ℕ→ℕ) (start bound b:ℕ) (ps:List ℕ):ℕ :=
  match firstNeed m b ps with
  | none => sumRange (bound-start) start (fun q => F (b+(1 <<< q)))
  | some p =>
    (if start ≤ p+1 ∧ p+1 < bound then F (b+(1 <<< (p+1))) else 0) +
    (if start ≤ p+m ∧ p+m < bound then F (b+(1 <<< (p+m))) else 0)
theorem XW (m start q p:ℕ) (P:Finset ℕ) (F:ℕ→ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hp:p ∈ P) (hpM:p < m*m)
    (hr:p/m+1 < m) (hc:p%m+1 < m)
    (ha:Zg m (∑i∈P,2^i) p=false)
    (hq:start ≤ q) (hv:F ((∑i∈P,2^i)+2^q) ≠ 0) :
    q=p+1 ∨ q=p+m:=by
  have hpq:p<q:=lt_of_lt_of_le (mem_range.mp (hP hp)) hq
  have hn:q ∉ P:=by intro h; have:=mem_range.mp (hP h); omega
  have hsum:(∑i∈insert q P,2^i)=(∑i∈P,2^i)+2^q:=by
    rw [sum_insert hn]; omega
  have hagree (j:ℕ) (hj:j ≠ q) :
      ((∑i∈P,2^i)+2^q).testBit j=(∑i∈P,2^i).testBit j:=by
    rw [←hsum,VX,VX]
    simp [hj]
  have hpbit:((∑i∈P,2^i)+2^q).testBit p=true:=by
    rw [hagree p (by omega)]
    simp [VX,hp]
  have hnew:=(W2 m _ hm hm').mp (hF _ hv) p hpM hr hc hpbit
  by_contra h
  have hright:p+1 ≠ q:=by omega
  have hdown:p+m ≠ q:=by omega
  have he:Zg m ((∑i∈P,2^i)+2^q) p=Zg m (∑i∈P,2^i) p:=by
    simp only [Zg,hagree (p-1) (by omega),hagree (p+1) hright,
      hagree (p-m) (by omega),hagree (p+m) hdown]
  rw [he,ha] at hnew
  contradiction
theorem VO (start bound u v:ℕ) (G:ℕ→ℕ) (huv:u ≠ v)
    (hG:∀ q ∈ Ico start bound,q ≠ u→q ≠ v→G q=0) :
    sumRange (bound-start) start G =
      (if start ≤ u ∧ u < bound then G u else 0) +
      (if start ≤ v ∧ v < bound then G v else 0):=by
  rw [VL]
  calc
    (∑ q ∈ Ico start bound,G q) =
      ∑ q ∈ Ico start bound,
        ((if q=u then G u else 0) + (if q=v then G v else 0)):=by
      apply sum_congr rfl
      intro q hq
      by_cases hu:q=u
      · subst q; simp [huv]
      · by_cases hv:q=v
        · subst q; simp [huv.symm]
        · simp [hu,hv,hG q hq hu hv]
    _=_:=by rw [sum_add_distrib]; simp
theorem XV (m start bound:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P) :
    finalTwo m F start bound (∑i∈P,2^i) ps =
      sumRange (bound-start) start (fun q => F ((∑i∈P,2^i)+(1 <<< q))):=by
  unfold finalTwo
  cases he:firstNeed m (∑i∈P,2^i) ps with
  | none => rfl
  | some p =>
    obtain ⟨hp,hr,hc,ha⟩:=XY m _ ps p he
    have hh:=VO start bound (p+1) (p+m)
      (fun q => F ((∑i∈P,2^i)+2^q)) (by omega)
      (fun q hq hqu hqv => by
        by_contra hv
        have hchoice:=XW m start q p P F hm hm' hF hP (hps p hp)
          (mem_range.mp (hPM (hps p hp))) hr hc ha (mem_Ico.mp hq).1 hv
        tauto)
    simpa only [Nat.shiftLeft_eq,Nat.one_mul] using hh.symm
def Y5 (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,_ => F b
  | 1,start,b,ps => finalTwo m F start (Vb m b ps (m*m)) b ps
  | k+2,start,b,ps =>
    let bound:=Vb m b ps (m*m-(k+1))
    sumRange (bound-start) start fun q =>
      Y5 m F (k+1) (q+1) (b+(1 <<< q)) (q::ps)
theorem Y6 (m k start:ℕ) (P:Finset ℕ) (ps:List ℕ)
    (F:ℕ→ℕ) (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true)
    (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hps:∀ p ∈ ps,p ∈ P) :
    Y5 m F k start (∑i∈P,2^i) ps =
      YZ m F k start (∑i∈P,2^i) ps:=by
  induction k generalizing start P ps with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      simpa only [Y5,YZ,Nat.sub_zero] using
        XV m start (Vb m (∑i∈P,2^i) ps (m*m)) P ps F
          hm hm' hF hP hPM hps
    | succ k =>
      let bound:=Vb m (∑i∈P,2^i) ps (m*m-(k+1))
      have hbound:bound ≤ m*m:=(Vd m _ _ ps).trans (Nat.sub_le _ _)
      change (sumRange (bound-start) start fun q =>
        Y5 m F (k+1) (q+1) ((∑i∈P,2^i)+(1 <<< q)) (q::ps)) =
        sumRange (bound-start) start (fun q =>
          YZ m F (k+1) (q+1) ((∑i∈P,2^i)+(1 <<< q)) (q::ps))
      rw [VL,VL]
      apply sum_congr rfl
      intro q hq
      have hq':=mem_Ico.mp hq
      have hqM:q < m*m:=by omega
      have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
      have hsum:(∑i∈insert q P,2^i)=(∑i∈P,2^i)+(1 <<< q):=by
        rw [sum_insert hn]
        simp only [Nat.shiftLeft_eq,Nat.one_mul]
        omega
      rw [←hsum]
      apply ih
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_range.mpr (by omega)
        · have:=mem_range.mp (hP hp)
          exact mem_range.mpr (by omega)
      · exact insert_subset (mem_range.mpr hqM) hPM
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hps p hp)
theorem Y7 (m k:ℕ) (F:ℕ→ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10)
    (hF:∀ b,F b ≠ 0→W1 m b=true) :
    Y5 m F k 0 0 []=YZ m F k 0 0 []:=by
  simpa using Y6 m k 0 ∅ [] F hm hm' hF
    (empty_subset _) (empty_subset _) (by simp)
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Yg (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  if innerOK m b then
    let base:=YG n m b
    let zero:=popFast m (row m b 0) + popFast m (row m b 1) == 0
    let cheap:=popFast m (row m b 0) + popFast m (row m b 1) <= 1
    let g:=ZM m b (m-1)
    let h:=ZM m b (m-2)
    let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
    let c₀:=popFast m (ZM m b 0)
    let c₁:=popFast m (ZM m b 1)
    if c₀+c₁ == 0 then
      if (qg &&& g) == 0 then
        if zero then Z3 n m b 0 0 else
          if cheap then ckr n base bottom else
            match cache.lookup base with
            | some value => value
            | none => ckr n base bottom
      else 0
    else
      VP (trans.getD c₀ []) fun ev =>
        let e:=ev.1
        if (qg &&& (g ^^^ e)) == 0 then
          let qe:=ev.2.1 &&& (e ^^^ g)
          VG (ev.2.2.getD c₁ []) fun fv =>
            if (qe &&& (e ^^^ fv.1)) == 0 then
              if zero then Z3 n m b e fv.1 else
                let key:=base + XL n m e fv.1
                if cheap then ckr n key bottom else
                  match cache.lookup key with
                  | some value => value
                  | none => ckr n key bottom
            else 0
        else 0
  else 0
theorem ZF (m:ℕ) (hm:5 ≤ m) (hm':m ≤ 10) :
    (maskData m ((List.range 6).map (masks m))).getD 0 []=[(0,0)]:=by
  rw [WH,ZG m hm hm']
  have hb:bad m 0=0:=by interval_cases m <;> decide
  simp [hb]
theorem Yh (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (hdata:data.getD 0 []=[(0,0)]) (htrans:trans=Uk data) :
    Yg n m b table trans cache bottom =
      YC n m b table trans cache bottom:=by
  simp only [Yg,YC]
  split
  · split
    · rename_i hz
      have hcols:popFast m (ZM m b 0)=0 ∧
          popFast m (ZM m b 1)=0:=by
        simpa only [beq_iff_eq,Nat.add_eq_zero_iff] using hz
      rw [hcols.1,hcols.2,htrans,Ul,hdata]
      simp only [List.map_cons,List.map_nil,VP,List.foldl_cons,
        List.foldl_nil,Nat.zero_add]
      rw [XP,hdata]
      simp [VG,XL,one] <;> rfl
    · rfl
  · rfl
theorem Yi (n m b:ℕ) (table:List (List ℕ))
    (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hm:5 ≤ m) (hm':m ≤ 10)
    (ht:table=(List.range 6).map (masks m))
    (hd:data=maskData m table) (htrans:trans=Uk data) :
    Yg n m b table trans cache bottom =
      YC n m b table trans cache bottom:=by
  apply Yh n m b table data trans cache bottom _ htrans
  rw [hd,ht]
  exact ZF m hm hm'
end A146126Cert
namespace A146126NW
open Finset OMA.S_oeis_a146126
def Un {r c:ℕ} (S:Grid r c):Grid c r :=
  S.map (Equiv.prodComm (Fin r) (Fin c)).toEmbedding
@[simp] theorem mem_transposeGrid {r c:ℕ} (S:Grid r c) (i:Fin c) (j:Fin r) :
    (i,j) ∈ Un S ↔ (j,i) ∈ S:=by
  simp [Un]
@[simp] theorem transposeGrid_invol {r c:ℕ} (S:Grid r c) :
    Un (Un S)=S:=by
  ext ⟨i,j⟩
  simp
def Um {r c:ℕ} (d:Data r c):Data c r where
  core:=Un d.core
  east:=d.south
  south:=d.east
@[simp] theorem corner_transpose {r c:ℕ} (d:Data r c) (i j:Fin 2) :
    corner (Um d) i j=corner d j i:=by
  simp [corner,Um,bit,Int.add_comm]
  rfl
@[simp] theorem coreColumn_transpose {r c:ℕ} (d:Data r c) (j:Fin 2) :
    Yc (Um d) j=coreRow d j:=by
  ext i
  simp [Yc,coreRow,Um]
@[simp] theorem coreRow_transpose {r c:ℕ} (d:Data r c) (i:Fin 2) :
    coreRow (Um d) i=Yc d i:=by
  ext j
  simp [Yc,coreRow,Um]
theorem Zk {r c:ℕ} (d:Data r c) :
    Za (Um d) ↔ Za d:=by
  simp only [Za]
  simp only [coreColumn_transpose,coreRow_transpose,corner_transpose]
  simp only [Um,mem_powersetCard,subset_univ,true_and,Un,card_map]
  constructor
  · rintro ⟨hcore,hs,he,hcorn⟩
    exact ⟨hcore,he,hs,fun i j => hcorn j i⟩
  · rintro ⟨hcore,he,hs,hcorn⟩
    exact ⟨hcore,hs,he,fun i j => hcorn j i⟩
theorem XG {r c:ℕ} (d:Data r c) (i:Fin (c+4)) (j:Fin (r+4)) :
    entry (Um d) i j=entry d j i:=by
  induction i using (Fin.addCases (m:=c+2) (n:=2)) with
  | left i =>
    induction j using (Fin.addCases (m:=r+2) (n:=2)) with
    | left j => simp [entry,Um,bit]
    | right j => simp [entry,Um]
  | right i =>
    induction j using (Fin.addCases (m:=r+2) (n:=2)) with
    | left j => simp [entry,Um]
    | right j => simp [entry,corner_transpose]
theorem XB {r c:ℕ} (d:Data r c) :
    decode (Um d)=Un (decode d):=by
  ext ⟨i,j⟩
  simp only [mem_transposeGrid,WM,XG]
theorem Zf {n:ℕ} (p q:Fin n × Fin n) :
    Adj p.swap q.swap ↔ Adj p q:=by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  simp only [Adj,Prod.swap_prod_mk]
  tauto
theorem W0 {n:ℕ} (S:Grid n n) :
    Wu (Un S) ↔ Wu S:=by
  have forward (T:Grid n n) (h:Wu T):Wu (Un T):=by
    rintro ⟨i,j⟩
    obtain ⟨⟨u,v⟩,ha,hq⟩:=h (j,i)
    refine ⟨(v,u),(Zf (i,j) (v,u)).mp ha,?_⟩
    simpa using hq
  constructor
  · intro h
    simpa using forward (Un S) h
  · exact forward S
theorem UH {r:ℕ} (d:Data r r) :
    (Za (Um d) ∧ Wu (decode (Um d))) ↔
      (Za d ∧ Wu (decode d)):=by
  rw [Zk,XB,W0]
end A146126NW
namespace A146126NW
open A146126 A146126Cert
noncomputable def Uv (m:ℕ) (b:Mask (m*m)):Mask (m*m) :=
  Classical.choose ((Wv m).2 (Un (gridSlice m b)))
theorem Wx (m:ℕ) (b:Mask (m*m)) :
    gridSlice m (Uv m b)=Un (gridSlice m b) :=
  Classical.choose_spec ((Wv m).2 (Un (gridSlice m b)))
theorem UE {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (i j:ℕ) (hi:i < m) (hj:j < m) :
    t.val.testBit (i*m+j)=b.val.testBit (j*m+i):=by
  apply Bool.eq_iff_iff.mpr
  change t.val.testBit ((⟨i,hi⟩:Fin m).val*m+(⟨j,hj⟩:Fin m).val)=true ↔ _
  rw [←mem_gridSlice,ht,mem_transposeGrid,mem_gridSlice]
theorem UG {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b)) (i:ℕ) (hi:i < m) :
    row m t.val i=ZL m b.val i:=by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj:j < m
  · rw [row_bit hj,ZP hj]
    exact UE b t ht i j hi hj
  · have hr:(row m t.val i).testBit j=false:=by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (row_lt m t.val i)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hr,ZO,hj]
theorem UB {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b)) (j:ℕ) (hj:j < m) :
    ZL m t.val j=row m b.val j:=by
  have he:gridSlice m b=Un (gridSlice m t):=by rw [ht,transposeGrid_invol]
  exact (UG t b he j hj).symm
theorem UD {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (hm:5 ≤ m) (hm':m ≤ 10) (i:ℕ) (hi:i < m) :
    row m t.val i=ZM m b.val i:=by
  rw [ZN m b.val i hm hm']
  exact UG b t ht i hi
theorem UC {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (hm:5 ≤ m) (hm':m ≤ 10) (j:ℕ) (hj:j < m) :
    ZM m t.val j=row m b.val j:=by
  rw [ZN m t.val j hm hm']
  exact UB b t ht j hj
end A146126NW
namespace A146126
open Finset A146126NW A146126Cert
theorem UF {m:ℕ} (b t:Mask (m*m))
    (h:gridSlice m t=Un (gridSlice m b)) :
    weight (m*m) t.val=weight (m*m) b.val:=by
  rw [← Ww m t,h,Un,Finset.card_map,Ww]
theorem X1 {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (ef st:Mask (r+2) × Mask (r+2)) :
    flatData (t,st,ef)=Um (flatData (b,ef,st)):=by
  simp only [flatData,Um,h]
theorem X5 {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (ef st:Mask (r+2) × Mask (r+2)) :
    FlatWin (t,st,ef) ↔ FlatWin (b,ef,st):=by
  unfold FlatWin
  rw [X1 b t h ef st,UH]
open Classical in
theorem Xs (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) =
      ∑ ef:Mask (r+2) × Mask (r+2),∑ st:Mask (r+2) × Mask (r+2),
        if FlatWin (b,ef,st) then 1 else 0:=by
  rw [Xt r b hc]
  simp only [Fintype.sum_prod_type]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  rw [eachCell]
  simp only [hc,↓reduceIte]
open Classical in
theorem Xu {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Xr (r+4) (r+2) t.val ((List.range 6).map (masks (r+2))) =
      Xr (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  have ht:weight ((r+2)*(r+2)) t.val=5:=(UF b t h).trans hc
  rw [Xs r t ht,Xs r b hc,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ef _
  apply Finset.sum_congr rfl
  intro st _
  rw [X5 b t h]
theorem YF {r:ℕ} (b t:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8)
    (h:gridSlice (r+2) t=Un (gridSlice (r+2) b))
    (hc:weight ((r+2)*(r+2)) b.val=5) :
    Ye (r+4) (r+2) t.val ((List.range 6).map (masks (r+2))) =
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  rw [YE r t hr hr' ((UF b t h).trans hc),
    YE r b hr hr' hc,Xu b t h hc]
end A146126
namespace A146126
open Finset A146126NW A146126Cert
theorem Uh {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (i j:ℕ) (hi:i+1 < m) (hj:j+1 < m) :
    TopPoint m t.val 0 0 i j ↔ TopPoint m b.val 0 0 j i:=by
  simp only [TopPoint,
    Wg (show j-1 < m by omega),
    Wg (show j < m by omega),
    Wg (show j+1 < m by omega),
    Wg (show i-1 < m by omega),
    Wg (show i < m by omega),
    Wg (show i+1 < m by omega),
    show j+1 < m+2 by omega,show i+1 < m+2 by omega,true_and]
  rw [UE b t ht i (j-1) (by omega) (by omega),
    UE b t ht i j (by omega) (by omega),
    UE b t ht i (j+1) (by omega) (by omega),
    UE b t ht (i-1) j (by omega) (by omega),
    UE b t ht (i+1) j (by omega) (by omega)]
  tauto
theorem WA {m:ℕ} (b t:Mask (m*m))
    (ht:gridSlice m t=Un (gridSlice m b))
    (hm:5 ≤ m) (hm':m ≤ 10) :
    innerOK m t.val=innerOK m b.val:=by
  apply Bool.eq_iff_iff.mpr
  rw [Wz m t.val 0 0 hm hm',Wz m b.val 0 0 hm hm']
  constructor
  · intro h i j
    exact (Uh b t ht j.val i.val (by omega) (by omega)).mp (h j i)
  · intro h i j
    exact (Uh b t ht i.val j.val (by omega) (by omega)).mpr (h j i)
end A146126
namespace A146126Cert
def Z5 (n m x y e f:ℕ):ℕ :=
  Z2 n m (one e 0 + 2*one f 0) (one e 1 + 2*one f 1)
    (x + (one e (m-2) <<< m) + (one f (m-2) <<< (m+1)))
    (y + (one e (m-1) <<< m) + (one f (m-1) <<< (m+1)))
def YI (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let base:=x + (y <<< n) + (ca <<< (2*n)) + (cb <<< (2*n+3)) +
    (aLow <<< (2*n+6)) + (bLow <<< (2*n+8))
  let zero:=ca+cb == 0
  let cheap:=ca+cb <= 1
  let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
  if c₀+c₁ == 0 then
    if (qg &&& g) == 0 then
      if zero then Z5 n m x y 0 0 else
        if cheap then ckr n base bottom else
          match cache.lookup base with
          | some value => value
          | none => ckr n base bottom
    else 0
  else
    VP (trans.getD c₀ []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD c₁ []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            if zero then Z5 n m x y e fv.1 else
              let key:=base + XL n m e fv.1
              if cheap then ckr n key bottom else
                match cache.lookup key with
                | some value => value
                | none => ckr n key bottom
          else 0
      else 0
def YP (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  YI n m (row m b 0 &&& 3) (row m b 1 &&& 3)
    (popFast m (row m b 0)) (popFast m (row m b 1))
    (popFast m (ZM m b 0)) (popFast m (ZM m b 1))
    (row m b (m-2)) (row m b (m-1))
    (ZM m b (m-2)) (ZM m b (m-1)) table trans cache bottom
theorem Yj (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) :
    Yg n m b table trans cache bottom =
      if innerOK m b then YP n m b table trans cache bottom else 0:=by
  rfl
theorem YQ (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (hb:innerOK m b=true) :
    YP n m b table trans cache bottom =
      Yg n m b table trans cache bottom:=by
  rw [Yj,hb]
  rfl
end A146126Cert
namespace A146126Cert
def WG:ℕ→ℕ
  | 5 => 0x1050a0a0501
  | 6 => 0x60f140f0601
  | 7 => 0x152323150701
  | 8 => 0x3846381c0801
  | 9 => 0x7e7e54240901
  | 10 => 0xfcd2782d0a01
  | _ => 0
def maskCount (m k:ℕ):ℕ:=(WG m >>> (8*k)) &&& 255
end A146126Cert
namespace A146126
open A146126Cert A146126NW
theorem ZT (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (ht:table=(List.range 6).map (masks (r+2))) (hd:data=maskData (r+2) table)
    (htrans:trans=Uk data) (hbottom:bottom=Zu (r+4) (r+2) table)
    (hc:cache.check (fun key => ckr (r+4) key bottom)=true) :
    Yg (r+4) (r+2) b.val table trans cache bottom =
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  have hm:r+4-2=r+2:=by omega
  have hv:=(Cache.check_iff _ _).mp hc
  have htab:table.getD 0 []=[0]:=by rw [ht]; exact ZG _ (by omega) (by omega)
  rw [Yi _ _ _ table data trans cache bottom
    (by omega) (by omega) ht hd htrans]
  have hz:=YD (r+4) b.val table trans cache (by omega) (by omega) htab
  simp only [hm,←hbottom] at hz
  rw [hz,Ys _ _ _ _ _ _ _ (by omega) (by omega),htrans,
    YB,Yv _ _ _ _ _ _ _ hv]
  rw [Yw r b hr hr' hb table data cache bottom hbottom]
  have heq (key:ℕ):ckr (r+4) key bottom=ZU (r+4) key table:=by
    rw [hbottom]
    simpa only [hm] using ZV (r+4) key table
  have hcache:cache.Valid (fun key => ZU (r+4) key table):=by simpa only [heq] using hv
  simpa only [ht] using Yn r b hr hr' hb table data cache hd hcache
theorem YR (n m:ℕ) (b t:Mask (m*m))
    (htr:gridSlice m t=Un (gridSlice m b)) (hm:5 ≤ m) (hm':m ≤ 10)
    (table:List (List ℕ)) (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ)))))
    (cache:Cache) (bottom:List (List (List (ℕ × ℕ)))) :
    YP n m t.val table trans cache bottom =
      YI n m (ZM m b.val 0 &&& 3) (ZM m b.val 1 &&& 3)
        (popFast m (ZM m b.val 0)) (popFast m (ZM m b.val 1))
        (popFast m (row m b.val 0)) (popFast m (row m b.val 1))
        (ZM m b.val (m-2)) (ZM m b.val (m-1))
        (row m b.val (m-2)) (row m b.val (m-1)) table trans cache bottom:=by
  simp only [YP,
    UD b t htr hm hm' 0 (by omega),
    UD b t htr hm hm' 1 (by omega),
    UD b t htr hm hm' (m-2) (by omega),
    UD b t htr hm hm' (m-1) (by omega),
    UC b t htr hm hm' 0 (by omega),
    UC b t htr hm hm' 1 (by omega),
    UC b t htr hm hm' (m-2) (by omega),
    UC b t htr hm hm' (m-1) (by omega)]
end A146126
namespace A146126Cert
def forceNat (v:ℕ) (f:ℕ→ℕ):ℕ :=
  match v with
  | 0 => f 0
  | k+1 => f (k+1)
def YN (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  let base:=x + (y <<< n) + (ca <<< (2*n)) + (cb <<< (2*n+3)) +
    (aLow <<< (2*n+6)) + (bLow <<< (2*n+8))
  let zero:=ca+cb == 0
  let cheap:=ca+cb <= 1
  let qg:=bad m g &&& (g ^^^ h) &&& ((1 <<< (m-1))-1)
  if c₀+c₁ == 0 then
    if (qg &&& g) == 0 then
      if zero then Z5 n m x y 0 0 else
        forceNat base fun key =>
          if cheap then ckr n key bottom else
            match cache.lookup key with
            | some value => value
            | none => ckr n key bottom
    else 0
  else
    VP (trans.getD c₀ []) fun ev =>
      let e:=ev.1
      if (qg &&& (g ^^^ e)) == 0 then
        let qe:=ev.2.1 &&& (e ^^^ g)
        VG (ev.2.2.getD c₁ []) fun fv =>
          if (qe &&& (e ^^^ fv.1)) == 0 then
            if zero then Z5 n m x y e fv.1 else
              forceNat (base + XL n m e fv.1) fun key =>
                if cheap then ckr n key bottom else
                  match cache.lookup key with
                  | some value => value
                  | none => ckr n key bottom
          else 0
      else 0
def YU (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  forceNat aLow fun aLow =>
  forceNat bLow fun bLow =>
  forceNat ca fun ca =>
  forceNat cb fun cb =>
  forceNat c₀ fun c₀ =>
  forceNat c₁ fun c₁ =>
  forceNat x fun x =>
  forceNat y fun y =>
  forceNat h fun h =>
  forceNat g fun g =>
    YN n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom
end A146126Cert
namespace A146126Cert
end A146126Cert
namespace A146126Cert
theorem Wf (v:ℕ) (f:ℕ→ℕ):forceNat v f=f v:=by
  cases v <;> rfl
theorem YO (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ)) (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ)))))
    (cache:Cache) (bottom:List (List (List (ℕ × ℕ)))) :
    YN n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom =
      YI n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YN,YI,Wf]
  all_goals rfl
theorem YV (n m aLow bLow ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ)) (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ)))))
    (cache:Cache) (bottom:List (List (List (ℕ × ℕ)))) :
    YU n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom =
      YI n m aLow bLow ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YU,Wf,YO]
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Zy (m a b ca cb c₀ c₁ x y h g:ℕ):ℕ :=
  a + (b <<< 2) + (ca <<< 4) + (cb <<< 8) + (c₀ <<< 12) + (c₁ <<< 16) +
  (x <<< 20) + (y <<< (20+m)) + (h <<< (20+2*m)) + (g <<< (20+3*m))
theorem XN (m a b ca cb c₀ c₁ x y h g:ℕ)
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    let key:=Zy m a b ca cb c₀ c₁ x y h g
    field key 0 2=a ∧ field key 2 2=b ∧
    field key 4 4=ca ∧ field key 8 4=cb ∧
    field key 12 4=c₀ ∧ field key 16 4=c₁ ∧
    field key 20 m=x ∧ field key (20+m) m=y ∧
    field key (20+2*m) m=h ∧ field key (20+3*m) m=g:=by
  dsimp only
  simp only [field_eq,Zy,Nat.shiftLeft_eq]
  interval_cases m <;> norm_num at * <;> omega
def YS (n m key:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))):ℕ :=
  YU n m (field key 0 2) (field key 2 2)
    (field key 4 4) (field key 8 4) (field key 12 4) (field key 16 4)
    (field key 20 m) (field key (20+m) m)
    (field key (20+2*m) m) (field key (20+3*m) m) table trans cache bottom
theorem YT (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ))))
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    YS n m (Zy m a b ca cb c₀ c₁ x y h g) table trans cache bottom =
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom:=by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    XN m a b ca cb c₀ c₁ x y h g hm hm' ha hb hca hcb hc₀ hc₁ hx hy hh hg
  simp only [YS,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
def YL (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache):ℕ :=
  forceNat (Zy m a b ca cb c₀ c₁ x y h g) fun key =>
    match boundaryCache.lookup key with
    | some v => v
    | none => YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom
theorem YM (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (hcache:boundaryCache.Valid (fun key => YS n m key table trans cache bottom))
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    YL n m a b ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache =
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YL,Wf]
  cases he:boundaryCache.lookup (Zy m a b ca cb c₀ c₁ x y h g) with
  | none => rfl
  | some v =>
    have hv:=boundaryCache.WC _ hcache he
    rw [YT n m a b ca cb c₀ c₁ x y h g table trans cache bottom
      hm hm' ha hb hca hcb hc₀ hc₁ hx hy hh hg] at hv
    exact hv.symm
end A146126Cert
namespace A146126Cert
def YJ (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache):ℕ :=
  if c₀+c₁ == 0 || ca+cb <= 1 then
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom
  else YL n m a b ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache
theorem YK (n m a b ca cb c₀ c₁ x y h g:ℕ)
    (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (hcache:boundaryCache.Valid (fun key => YS n m key table trans cache bottom))
    (hm:5 ≤ m) (hm':m ≤ 10) (ha:a < 4) (hb:b < 4)
    (hca:ca < 16) (hcb:cb < 16) (hc₀:c₀ < 16) (hc₁:c₁ < 16)
    (hx:x < 2^m) (hy:y < 2^m) (hh:h < 2^m) (hg:g < 2^m) :
    YJ n m a b ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache =
    YU n m a b ca cb c₀ c₁ x y h g table trans cache bottom:=by
  simp only [YJ]
  split
  · rfl
  · exact YM n m a b ca cb c₀ c₁ x y h g table trans cache bottom
      boundaryCache hcache hm hm' ha hb hca hcb hc₀ hc₁ hx hy hh hg
theorem UJ (m v:ℕ):weight m v ≤ m:=by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h:one v m ≤ 1:=Nat.and_le_right
    simp only [weight]
    omega
end A146126Cert
namespace A146126
open A146126Cert
end A146126
namespace A146126Cert
def Yx (n m b:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache):ℕ :=
  if innerOK m b then
    let a:=row m b 0
    let b₁:=row m b 1
    let u:=ZM m b 0
    let v:=ZM m b 1
    let ca:=popFast m a
    let cb:=popFast m b₁
    let c₀:=popFast m u
    let c₁:=popFast m v
    let x:=row m b (m-2)
    let y:=row m b (m-1)
    let h:=ZM m b (m-2)
    let g:=ZM m b (m-1)
    let rowCost:=maskCount m ca * maskCount m cb
    let colCost:=maskCount m c₀ * maskCount m c₁
    if rowCost < colCost ||
        (rowCost == colCost && 1 < ca+cb && 1 < c₀+c₁ &&
          Zy m (a &&& 3) (b₁ &&& 3) ca cb c₀ c₁ x y h g <
          Zy m (u &&& 3) (v &&& 3) c₀ c₁ ca cb h g x y) then
      YJ n m (u &&& 3) (v &&& 3) c₀ c₁ ca cb h g x y table trans cache bottom boundaryCache
    else
      YJ n m (a &&& 3) (b₁ &&& 3) ca cb c₀ c₁ x y h g table trans cache bottom boundaryCache
  else 0
end A146126Cert
namespace A146126
open A146126Cert A146126NW
theorem Yy (r:ℕ) (b:Mask ((r+2)*(r+2)))
    (hr:3 ≤ r) (hr':r ≤ 8) (hb:weight ((r+2)*(r+2)) b.val=5)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (ht:table=(List.range 6).map (masks (r+2))) (hd:data=maskData (r+2) table)
    (htrans:trans=Uk data) (hbottom:bottom=Zu (r+4) (r+2) table)
    (hc:cache.check (fun key => ckr (r+4) key bottom)=true)
    (hboundary:boundaryCache.check
      (fun key => YS (r+4) (r+2) key table trans cache bottom)=true) :
    Yx (r+4) (r+2) b.val table trans cache bottom boundaryCache =
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))):=by
  have hv:=(Cache.check_iff _ _).mp hboundary
  have hm:5 ≤ r+2:=by omega
  have hm':r+2 ≤ 10:=by omega
  have hrow (i:ℕ):row (r+2) b.val i < 2^(r+2):=row_lt _ _ _
  have hcol (i:ℕ):ZM (r+2) b.val i < 2^(r+2):=by
    rw [ZN _ _ _ hm hm']
    exact ZR _ _ _
  have hp (v:ℕ) (hv:v < 2^(r+2)):popFast (r+2) v < 16:=by
    rw [Va _ _ hm hm' hv]
    have:=UJ (r+2) v
    omega
  have low (v:ℕ):v &&& 3 < 4:=Nat.lt_succ_of_le Nat.and_le_right
  have hbcore:=ZT r b hr hr' hb table data trans cache bottom ht hd htrans hbottom hc
  by_cases hi:innerOK (r+2) b.val=true
  · simp only [Yx,hi,↓reduceIte]
    split
    · rw [YK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hm hm'
        (low _) (low _) (hp _ (hcol _)) (hp _ (hcol _)) (hp _ (hrow _)) (hp _ (hrow _))
        (hcol _) (hcol _) (hrow _) (hrow _),YV]
      let t:=Uv (r+2) b
      have htr:gridSlice (r+2) t=Un (gridSlice (r+2) b):=Wx _ b
      rw [←YR (r+4) (r+2) b t htr hm hm']
      have hti:innerOK (r+2) t.val=true:=(WA b t htr hm hm').trans hi
      rw [YQ _ _ _ _ _ _ _ hti]
      have htw:weight ((r+2)*(r+2)) t.val=5:=(UF b t htr).trans hb
      rw [ZT r t hr hr' htw table data trans cache bottom ht hd htrans hbottom hc]
      exact YF b t hr hr' htr hb
    · rw [YK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hm hm'
        (low _) (low _) (hp _ (hrow _)) (hp _ (hrow _)) (hp _ (hcol _)) (hp _ (hcol _))
        (hrow _) (hrow _) (hcol _) (hcol _),YV]
      change YP (r+4) (r+2) b.val table trans cache bottom=_
      rw [YQ _ _ _ _ _ _ _ hi]
      exact hbcore
  · rw [←hbcore,Yj]
    simp only [Yx,hi,↓reduceIte]
    rfl
theorem Yz (n m:ℕ) (table:List (List ℕ))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache) :
    ∀ b,Yx n m b table trans cache bottom boundaryCache ≠ 0→W1 m b=true:=by
  intro b hb
  unfold Yx at hb
  split at hb
  · rename_i hi
    simp only [innerOK,Bool.and_eq_true] at hi
    exact hi.1
  · exact False.elim (hb rfl)
end A146126
namespace A146126Cert
open Finset A146126 A146126NW
def Uq (m p:ℕ):ℕ:=p%m*m+p/m
def W4 (F:ℕ→ℕ) (b t:ℕ):ℕ :=
  if b < t then 2*F b else if b=t then F b else 0
theorem Uw (m:ℕ):Function.Involutive (Uv m):=by
  intro b
  apply (Wv m).injective
  simp only [Wx,transposeGrid_invol]
theorem Uu {m p:ℕ} (hm:0 < m) (hp:p < m*m) :
    Uq m p < m*m:=by
  have hq:p/m < m:=(Nat.div_lt_iff_lt_mul hm).mpr hp
  have hr:=Nat.mod_lt p hm
  unfold Uq
  nlinarith
theorem Ut {m p:ℕ} (hm:0 < m) (hp:p < m*m) :
    Uq m (Uq m p)=p:=by
  have hq:p/m < m:=(Nat.div_lt_iff_lt_mul hm).mpr hp
  have hr:=Nat.mod_lt p hm
  have hd:(p%m*m+p/m)/m=p%m:=by
    rw [Nat.mul_comm (p%m) m,Nat.mul_add_div hm,Nat.div_eq_of_lt hq,Nat.add_zero]
  simp only [Uq,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,
    Nat.mod_eq_of_lt hq,hd]
  exact Nat.div_add_mod' p m
theorem Us {m p q:ℕ} (hm:0 < m) (hp:p < m*m) (hq:q < m*m)
    (h:Uq m p=Uq m q):p=q:=by
  have:=congrArg (Uq m) h
  simpa only [Ut hm hp,Ut hm hq] using this
def Ux (m:ℕ) (P:Finset ℕ):ℕ:=∑p∈P,2^(Uq m p)
theorem Uy (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    Ux m P=∑p∈P.image (Uq m),2^p:=by
  unfold Ux
  symm
  apply sum_image
  intro p hp q hq h
  exact Us hm (mem_range.mp (hP hp)) (mem_range.mp (hP hq)) h
theorem Up (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)):P.image (Uq m) ⊆ range (m*m):=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
  exact mem_range.mpr (Uu hm (mem_range.mp (hP hq)))
theorem Uz (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)):Ux m P < 2^(m*m):=by
  rw [Uy m P hm hP]
  exact VT (Up m P hm hP)
theorem Ur {m i j:ℕ} (hm:0 < m) (_hi:i < m) (hj:j < m) :
    Uq m (i*m+j)=j*m+i:=by
  have hd:(i*m+j)/m=i:=by
    rw [Nat.mul_comm i m,Nat.mul_add_div hm,Nat.div_eq_of_lt hj,Nat.add_zero]
  simp only [Uq,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,
    Nat.mod_eq_of_lt hj,hd]
theorem Uo (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) (p:ℕ) (hp:p < m*m) :
    p ∈ P.image (Uq m) ↔ Uq m p ∈ P:=by
  constructor
  · intro h
    obtain ⟨q,hq,h⟩:=mem_image.mp h
    rw [←h,Ut hm (mem_range.mp (hP hq))]
    exact hq
  · intro h
    exact mem_image.mpr ⟨Uq m p,h,Ut hm hp⟩
theorem UA (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    (Uv m ⟨∑p∈P,2^p,VT hP⟩).val=Ux m P:=by
  let b:Mask (m*m):=⟨∑p∈P,2^p,VT hP⟩
  let t:Mask (m*m):=⟨Ux m P,Uz m P hm hP⟩
  have hg:gridSlice m t=Un (gridSlice m b):=by
    ext ⟨i,j⟩
    simp only [mem_gridSlice,mem_transposeGrid]
    change (Ux m P).testBit (i.val*m+j.val)=true ↔
      (∑p∈P,2^p).testBit (j.val*m+i.val)=true
    rw [Uy m P hm hP,VX,VX]
    simp only [decide_eq_true_eq]
    rw [Uo m P hm hP _ (by nlinarith [i.isLt,j.isLt]),
      Ur hm i.isLt j.isLt]
  have he:Uv m b=t:=(Wv m).injective (by
    rw [Wx,hg])
  exact congrArg Fin.val he
def Vn (m:ℕ):List ℕ→ℕ
  | [] => 0
  | p::ps => Vn m ps+(1 <<< Uq m p)
end A146126Cert
namespace A146126Cert
def WT (F:ℕ→ℕ) (b t lo hi:ℕ):ℕ :=
  if lo < hi then 2*F b else if hi < lo then 0 else W4 F b t
def XQ (m:ℕ) (F:ℕ→ℕ) (start bound b t lo hi:ℕ) (ps:List ℕ):ℕ :=
  let value:=fun q => WT F (b+(1 <<< q)) (t+(1 <<< Uq m q))
    (min q lo) (min (Uq m q) hi)
  match firstNeed m b ps with
  | none => sumRange (bound-start) start value
  | some p =>
    (if start ≤ p+1 ∧ p+1 < bound then value (p+1) else 0) +
    (if start ≤ p+m ∧ p+m < bound then value (p+m) else 0)
def Xe (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,t,lo,hi,_ => WT F b t lo hi
  | 1,start,b,t,lo,hi,ps =>
    if lo ≤ start && hi < lo then 0 else
      XQ m F start (Vb m b ps (m*m)) b t lo hi ps
  | k+2,start,b,t,lo,hi,ps =>
    if lo ≤ start && hi < lo then 0 else
      let bound:=Vb m b ps (m*m-(k+1))
      sumRange (bound-start) start fun q =>
        Xe m F (k+1) (q+1) (b+(1 <<< q))
          (t+(1 <<< Uq m q)) (min q lo) (min (Uq m q) hi) (q::ps)
def prefixMin (m:ℕ) (ps:List ℕ):ℕ:=ps.foldr min (m*m)
def Vl (m:ℕ) (ps:List ℕ):ℕ :=
  ps.foldr (fun p acc => min (Uq m p) acc) (m*m)
def Xf (m:ℕ) (F:ℕ→ℕ) (k start b:ℕ) (ps:List ℕ):ℕ :=
  Xe m F k start b (Vn m ps) (prefixMin m ps) (Vl m ps) ps
end A146126Cert
namespace A146126Cert
open Finset A146126 A146126NW
def minSet (M:ℕ) (P:Finset ℕ):ℕ:=P.fold min M id
def Uj (m:ℕ) (P:Finset ℕ):ℕ:=P.fold min (m*m) (Uq m)
def maskRank (M b:ℕ):ℕ:=minSet M b.bitIndices.toFinset
theorem WI (M:ℕ) (P:Finset ℕ) :
    maskRank M (∑p∈P,2^p)=minSet M P:=by
  simp only [maskRank,toFinset_bitIndices_sum_two_pow]
theorem WJ (m:ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    maskRank (m*m) (Ux m P)=Uj m P:=by
  rw [Uy m P hm hP,WI]
  simp only [minSet,fold_image_idem,Uj,Function.id_comp]
noncomputable def WP (m:ℕ) (F:ℕ→ℕ) (b:ℕ):ℕ :=
  if hb:b < 2^(m*m) then
    WT F b (Uv m ⟨b,hb⟩).val
      (maskRank (m*m) b) (maskRank (m*m) (Uv m ⟨b,hb⟩).val)
  else 0
theorem WR (m:ℕ) (F:ℕ→ℕ) (P:Finset ℕ) (hm:0 < m)
    (hP:P ⊆ range (m*m)) :
    WP m F (∑p∈P,2^p)=WT F (∑p∈P,2^p) (Ux m P)
      (minSet (m*m) P) (Uj m P):=by
  simp only [WP,dif_pos (VT hP),UA m P hm hP,
    WI,WJ m P hm hP]
theorem WS (m:ℕ) (F:ℕ→ℕ)
    (hF:∀b,F b≠0→W1 m b=true) :
    ∀b,WP m F b≠0→W1 m b=true:=by
  intro b hb
  apply hF b
  intro hz
  simp [WP,WT,W4,hz] at hb
def Y8 (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,t,lo,hi,_ => WT F b t lo hi
  | 1,start,b,t,lo,hi,ps =>
      XQ m F start (Vb m b ps (m*m)) b t lo hi ps
  | k+2,start,b,t,lo,hi,ps =>
      let bound:=Vb m b ps (m*m-(k+1))
      sumRange (bound-start) start fun q =>
        Y8 m F (k+1) (q+1) (b+(1 <<< q))
          (t+(1 <<< Uq m q)) (min q lo) (min (Uq m q) hi) (q::ps)
theorem WU (F:ℕ→ℕ) (b t lo hi:ℕ) (hh:hi < lo) :
    WT F b t lo hi=0:=by
  simp [WT,hh,not_lt.mpr (le_of_lt hh)]
theorem XS (m:ℕ) (F:ℕ→ℕ) (start bound b t lo hi:ℕ)
    (ps:List ℕ) (hl:lo ≤ start) (hh:hi < lo) :
    XQ m F start bound b t lo hi ps=0:=by
  have hz (q:ℕ) (hq:start ≤ q) :
      WT F (b+(1 <<< q)) (t+(1 <<< Uq m q))
        (min q lo) (min (Uq m q) hi)=0:=by
    apply WU
    rw [min_eq_right (hl.trans hq)]
    exact lt_of_le_of_lt (min_le_right _ _) hh
  unfold XQ
  cases h:firstNeed m b ps with
  | none =>
    dsimp only
    rw [VL]
    apply sum_eq_zero
    intro q hq
    exact hz q (mem_Ico.mp hq).1
  | some p =>
    dsimp only
    have h1:(if start ≤ p+1 ∧ p+1 < bound then
      WT F (b+(1 <<< (p+1))) (t+(1 <<< Uq m (p+1)))
        (min (p+1) lo) (min (Uq m (p+1)) hi) else 0)=0:=by
      split <;> rename_i hq
      · exact hz (p+1) hq.1
      · rfl
    have h2:(if start ≤ p+m ∧ p+m < bound then
      WT F (b+(1 <<< (p+m))) (t+(1 <<< Uq m (p+m)))
        (min (p+m) lo) (min (Uq m (p+m)) hi) else 0)=0:=by
      split <;> rename_i hq
      · exact hz (p+m) hq.1
      · rfl
    rw [h1,h2]
theorem Xa (m k:ℕ) (F:ℕ→ℕ) (start b t lo hi:ℕ)
    (ps:List ℕ) (hl:lo ≤ start) (hh:hi < lo) :
    Y8 m F k start b t lo hi ps=0:=by
  induction k generalizing start b t lo hi ps with
  | zero => exact WU F b t lo hi hh
  | succ k ih =>
    cases k with
    | zero => exact XS m F start _ b t lo hi ps hl hh
    | succ k =>
      simp only [Y8]
      rw [VL]
      apply sum_eq_zero
      intro q hq
      apply ih
      · exact (min_le_left _ _).trans (Nat.le_succ q)
      · rw [min_eq_right (hl.trans (mem_Ico.mp hq).1)]
        exact lt_of_le_of_lt (min_le_right _ _) hh
theorem Xh (m k:ℕ) (F:ℕ→ℕ) (start b t lo hi:ℕ)
    (ps:List ℕ) :
    Xe m F k start b t lo hi ps=Y8 m F k start b t lo hi ps:=by
  induction k generalizing start b t lo hi ps with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      unfold Xe
      split
      · rename_i h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        exact (Xa m 1 F start b t lo hi ps h.1 h.2).symm
      · rfl
    | succ k =>
      unfold Xe
      split
      · rename_i h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        exact (Xa m (k+2) F start b t lo hi ps h.1 h.2).symm
      · simp only [Y8]
        rw [VL,VL]
        apply sum_congr rfl
        intro q _
        exact ih _ _ _ _ _ _
theorem Xi (m:ℕ) (F:ℕ→ℕ) (k start b t lo hi:ℕ) (ps:List ℕ) :
    Xe m F (k+2) start b t lo hi ps=
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun q => Xe m F (k+1) (q+1) (b+(1 <<< q))
          (t+(1 <<< Uq m q)) (min q lo) (min (Uq m q) hi) (q::ps)):=by
  rw [Xh,Y8,VL,VL]
  apply sum_congr rfl
  intro q _
  exact (Xh _ _ _ _ _ _ _ _ _).symm
theorem Xg (m:ℕ) (F:ℕ→ℕ)
    (k start b:ℕ) (ps:List ℕ) :
    Xf m F (k+2) start b ps=
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun q => Xf m F (k+1) (q+1) (b+(1 <<< q)) (q::ps)):=by
  exact Xi m F k start b (Vn m ps)
    (prefixMin m ps) (Vl m ps) ps
theorem WQ (m start q:ℕ) (F:ℕ→ℕ) (P:Finset ℕ)
    (hm:0 < m) (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hq:start ≤ q) (hqM:q < m*m) :
    WP m F ((∑p∈P,2^p)+(1 <<< q))=
      WT F ((∑p∈P,2^p)+(1 <<< q))
        (Ux m P+(1 <<< Uq m q))
        (min q (minSet (m*m) P)) (min (Uq m q) (Uj m P)):=by
  have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
  have hsum:(∑p∈insert q P,2^p)=(∑p∈P,2^p)+(1 <<< q):=by
    simp only [sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
  have htrans:Ux m (insert q P)=Ux m P+(1 <<< Uq m q):=by
    simp only [Ux,sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
  have hlo:minSet (m*m) (insert q P)=min q (minSet (m*m) P):=fold_insert_idem
  have hhi:Uj m (insert q P)=min (Uq m q) (Uj m P):=fold_insert_idem
  rw [←hsum,←htrans,←hlo,←hhi]
  exact WR m F (insert q P) hm (insert_subset (mem_range.mpr hqM) hPM)
theorem XR (m start bound:ℕ) (F:ℕ→ℕ) (P:Finset ℕ) (ps:List ℕ)
    (hm:0 < m) (hP:P ⊆ range start) (hPM:P ⊆ range (m*m))
    (hbound:bound ≤ m*m) :
    XQ m F start bound (∑p∈P,2^p) (Ux m P)
      (minSet (m*m) P) (Uj m P) ps=
      finalTwo m (WP m F) start bound (∑p∈P,2^p) ps:=by
  unfold XQ finalTwo
  cases h:firstNeed m (∑p∈P,2^p) ps with
  | none =>
    dsimp only
    rw [VL,VL]
    apply sum_congr rfl
    intro q hq
    exact (WQ m start q F P hm hP hPM (mem_Ico.mp hq).1
      (lt_of_lt_of_le (mem_Ico.mp hq).2 hbound)).symm
  | some p =>
    dsimp only
    congr 1
    · split
      · rename_i hq
        exact (WQ m start (p+1) F P hm hP hPM hq.1
          (lt_of_lt_of_le hq.2 hbound)).symm
      · rfl
    · split
      · rename_i hq
        exact (WQ m start (p+m) F P hm hP hPM hq.1
          (lt_of_lt_of_le hq.2 hbound)).symm
      · rfl
theorem Y9 (m k start:ℕ) (F:ℕ→ℕ) (P:Finset ℕ) (ps:List ℕ)
    (hm:0 < m) (hP:P ⊆ range start) (hPM:P ⊆ range (m*m)) :
    Y8 m F k start (∑p∈P,2^p) (Ux m P)
      (minSet (m*m) P) (Uj m P) ps=
      Y5 m (WP m F) k start (∑p∈P,2^p) ps:=by
  induction k generalizing start P ps with
  | zero => exact (WR m F P hm hPM).symm
  | succ k ih =>
    cases k with
    | zero => exact XR m start _ F P ps hm hP hPM (Vd _ _ _ _)
    | succ k =>
      let bound:=Vb m (∑p∈P,2^p) ps (m*m-(k+1))
      have hbound:bound ≤ m*m:=(Vd m _ _ ps).trans (Nat.sub_le _ _)
      change (sumRange (bound-start) start fun q =>
        Y8 m F (k+1) (q+1) ((∑p∈P,2^p)+(1 <<< q))
          (Ux m P+(1 <<< Uq m q))
          (min q (minSet (m*m) P)) (min (Uq m q) (Uj m P)) (q::ps))=
        sumRange (bound-start) start (fun q =>
          Y5 m (WP m F) (k+1) (q+1) ((∑p∈P,2^p)+(1 <<< q)) (q::ps))
      rw [VL,VL]
      apply sum_congr rfl
      intro q hq
      have hq':=mem_Ico.mp hq
      have hqM:q < m*m:=by omega
      have hn:q ∉ P:=by intro hp; have:=mem_range.mp (hP hp); omega
      have hsum:(∑p∈insert q P,2^p)=(∑p∈P,2^p)+(1 <<< q):=by
        simp only [sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
      have htrans:Ux m (insert q P)=Ux m P+(1 <<< Uq m q):=by
        simp only [Ux,sum_insert hn,Nat.shiftLeft_eq,Nat.one_mul]; omega
      have hlo:minSet (m*m) (insert q P)=min q (minSet (m*m) P):=fold_insert_idem
      have hhi:Uj m (insert q P)=min (Uq m q) (Uj m P):=fold_insert_idem
      rw [←hsum,←htrans,←hlo,←hhi]
      apply ih
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_range.mpr (by omega)
        · have:=mem_range.mp (hP hp)
          exact mem_range.mpr (by omega)
      · exact insert_subset (mem_range.mpr hqM) hPM
theorem Xk (m k:ℕ) (F:ℕ→ℕ) (hm:0 < m) :
    Xf m F k 0 0 []=Y5 m (WP m F) k 0 0 []:=by
  unfold Xf
  rw [Xh]
  simpa [Ux,minSet,Uj,prefixMin,Vl,Vn]
    using Y9 m k 0 F ∅ [] hm (empty_subset _) (empty_subset _)
theorem VR {α:Type*} [Fintype α] [LinearOrder α]
    (τ:α→α) (hτ:Function.Involutive τ) (F:α→ℕ)
    (hF:∀ b,F (τ b)=F b) (R:α→ℕ) :
    (∑ b,if R b < R (τ b) then 2*F b else if R (τ b) < R b then 0 else
      if b < τ b then 2*F b else if b=τ b then F b else 0)=∑ b,F b:=by
  classical
  let G:=fun b => if R b < R (τ b) then 2*F b else if R (τ b) < R b then 0 else
    if b < τ b then 2*F b else if b=τ b then F b else 0
  have he (b:α):G b+G (τ b)=2*F b:=by
    dsimp [G]
    rw [hτ b,hF b]
    rcases lt_trichotomy (R b) (R (τ b)) with h | h | h
    · simp [h,not_lt.mpr (le_of_lt h)]
    · simp only [←h,lt_self_iff_false,↓reduceIte]
      rcases lt_trichotomy b (τ b) with hb | hb | hb
      · simp [hb,not_lt.mpr (le_of_lt hb),ne_of_gt hb]
      · simp only [←hb,lt_self_iff_false,↓reduceIte]
        omega
      · simp [hb,not_lt.mpr (le_of_lt hb),ne_of_gt hb]
    · simp [h,not_lt.mpr (le_of_lt h)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun b _ => he b)
  rw [Finset.sum_add_distrib,hτ.bijective.sum_comp G,←Finset.mul_sum] at hs
  change ∑b,G b=∑b,F b
  omega
end A146126Cert
namespace A146126
open Finset A146126Cert A146126NW
theorem source_searchMinOrbit_of_core_eq (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8)
    (F:ℕ→ℕ)
    (hF:∀ b,F b≠0→W1 (r+2) b=true)
    (hcore:∀b:Mask ((r+2)*(r+2)),weight ((r+2)*(r+2)) b.val=5 →
      F b.val=Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2)))) :
    OMA.S_oeis_a146126.a (r+4)=Xf (r+2) F 5 0 0 []:=by
  classical
  let τ:=Uv (r+2)
  let G:Mask ((r+2)*(r+2))→ℕ:=fun b =>
    if weight ((r+2)*(r+2)) b.val=5 then F b.val else 0
  have hw (b:Mask ((r+2)*(r+2))) :
      weight ((r+2)*(r+2)) (τ b).val=weight ((r+2)*(r+2)) b.val :=
    UF b (τ b) (Wx (r+2) b)
  have hG (b:Mask ((r+2)*(r+2))):G (τ b)=G b:=by
    unfold G
    rw [hw b]
    by_cases hc:weight ((r+2)*(r+2)) b.val=5
    · simp only [hc,↓reduceIte]
      rw [hcore b hc,hcore (τ b) ((hw b).trans hc)]
      exact YF b (τ b) hr hr' (Wx (r+2) b) hc
    · simp [hc]
  have hs:=VR τ (Uw (r+2)) G hG (fun b => maskRank ((r+2)*(r+2)) b.val)
  rw [Xk (r+2) 5 F (by omega),
    Y7 (r+2) 5 _ (by omega) (by omega) (WS (r+2) F hF),
    Y1 (r+2) 5 _ (by omega) (by omega) (WS (r+2) F hF),
    XI,source_pruned_sum r hr hr']
  calc
    (∑ b:Mask ((r+2)*(r+2)),if weight ((r+2)*(r+2)) b.val=5 then
      Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2))) else 0)=∑b,G b:=by
      apply sum_congr rfl
      intro b _
      by_cases hc:weight ((r+2)*(r+2)) b.val=5
      · simp only [hc,↓reduceIte,G,hcore b hc]
      · simp [G,hc]
    _=∑b,if maskRank ((r+2)*(r+2)) b.val < maskRank ((r+2)*(r+2)) (τ b).val then 2*G b else
      if maskRank ((r+2)*(r+2)) (τ b).val < maskRank ((r+2)*(r+2)) b.val then 0 else
      if b < τ b then 2*G b else if b=τ b then G b else 0:=hs.symm
    _=_:=by
      apply sum_congr rfl
      intro b _
      by_cases hc:weight ((r+2)*(r+2)) b.val=5
      · simp only [G,hc,↓reduceIte,WP,dif_pos b.isLt,WT,W4]
        simp only [Fin.lt_def,Fin.ext_iff,τ]
      · simp [G,hc]
end A146126
namespace A146126Cert
def XU (m:ℕ) (F:ℕ→ℕ) (start bound b t:ℕ) (ps:List ℕ):ℕ :=
  let value:=fun q => W4 F (b+(1 <<< q)) (t+(1 <<< Uq m q))
  match firstNeed m b ps with
  | none => sumRange (bound-start) start value
  | some p =>
    (if start ≤ p+1 ∧ p+1 < bound then value (p+1) else 0) +
    (if start ≤ p+m ∧ p+m < bound then value (p+m) else 0)
def Xl (m:ℕ) (F:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→List ℕ→ℕ
  | 0,_,b,t,_ => W4 F b t
  | 1,start,b,t,ps => XU m F start (Vb m b ps (m*m)) b t ps
  | k+2,start,b,t,ps =>
    let bound:=Vb m b ps (m*m-(k+1))
    sumRange (bound-start) start fun q =>
      Xl m F (k+1) (q+1) (b+(1 <<< q))
        (t+(1 <<< Uq m q)) (q::ps)
def Xm (m:ℕ) (F:ℕ→ℕ) (k start b:ℕ) (ps:List ℕ):ℕ :=
  Xl m F k start b (Vn m ps) ps
end A146126Cert
namespace A146126Cert
def Xb (m:ℕ) (F:ℕ→ℕ) (k start b:ℕ) (ps:List ℕ):ℕ :=
  if 0 ∈ ps then Xm m F k start b ps
  else Xf m F k start b ps
end A146126Cert
namespace A146126Cert
open Finset A146126 A146126NW
theorem XT (m:ℕ) (F:ℕ→ℕ) (start bound b t:ℕ) (ps:List ℕ) :
    XQ m F start bound b t 0 0 ps=XU m F start bound b t ps:=by
  simp only [XQ,XU,WT,Nat.min_zero,lt_self_iff_false,↓reduceIte]
  all_goals rfl
theorem Xj (m k:ℕ) (F:ℕ→ℕ) (start b t:ℕ) (ps:List ℕ) :
    Xe m F k start b t 0 0 ps=Xl m F k start b t ps:=by
  induction k generalizing start b t ps with
  | zero => simp [Xe,Xl,WT]
  | succ k ih =>
    cases k with
    | zero => simp [Xe,Xl,XT]
    | succ k =>
      simp only [Xe,Xl,Nat.min_zero,Nat.not_lt_zero,
        decide_false,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      rw [VL,VL]
      apply sum_congr rfl
      intro q _
      exact ih _ _ _ _
theorem Vg (m:ℕ) (ps:List ℕ) (h:0 ∈ ps):prefixMin m ps=0:=by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with h | h
    · subst p
      simp [prefixMin]
    · change min p (prefixMin m ps)=0
      simp [ih h]
theorem Vm (m:ℕ) (ps:List ℕ) (h:0 ∈ ps):Vl m ps=0:=by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with h | h
    · subst p
      simp [Vl,Uq]
    · change min (Uq m p) (Vl m ps)=0
      simp [ih h]
theorem Xc (m:ℕ) (F:ℕ→ℕ)
    (k start b:ℕ) (ps:List ℕ) :
    Xb m F k start b ps=Xf m F k start b ps:=by
  unfold Xb
  split
  · rename_i h
    unfold Xm Xf
    rw [Vg m ps h,Vm m ps h,Xj]
  · rfl
theorem Xd (m:ℕ) (F:ℕ→ℕ)
    (k start b:ℕ) (ps:List ℕ) :
    Xb m F (k+2) start b ps=
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun q => Xb m F (k+1) (q+1) (b+(1 <<< q)) (q::ps)):=by
  simp only [Xc]
  exact Xg m F k start b ps
end A146126Cert
namespace A146126
open Finset A146126Cert A146126NW
theorem source_searchMinFastOrbit_of_core_eq (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8)
    (F:ℕ→ℕ)
    (hF:∀ b,F b≠0→W1 (r+2) b=true)
    (hcore:∀b:Mask ((r+2)*(r+2)),weight ((r+2)*(r+2)) b.val=5 →
      F b.val=Ye (r+4) (r+2) b.val ((List.range 6).map (masks (r+2)))) :
    OMA.S_oeis_a146126.a (r+4)=Xb (r+2) F 5 0 0 []:=by
  rw [Xc]
  exact source_searchMinOrbit_of_core_eq r hr hr' F hF hcore
end A146126
namespace A146126
open A146126Cert
theorem source_tieMinFastOrbit (r:ℕ) (hr:3 ≤ r) (hr':r ≤ 8)
    (table:List (List ℕ)) (data:List (List (ℕ × ℕ)))
    (trans:List (List (ℕ × ℕ × List (List (ℕ × ℕ))))) (cache:Cache)
    (bottom:List (List (List (ℕ × ℕ)))) (boundaryCache:Cache)
    (ht:table=(List.range 6).map (masks (r+2))) (hd:data=maskData (r+2) table)
    (htrans:trans=Uk data) (hbottom:bottom=Zu (r+4) (r+2) table)
    (hc:cache.check (fun key => ckr (r+4) key bottom)=true)
    (hboundary:boundaryCache.check
      (fun key => YS (r+4) (r+2) key table trans cache bottom)=true) :
    OMA.S_oeis_a146126.a (r+4) =
      Xb (r+2)
        (fun b => Yx (r+4) (r+2) b table trans cache bottom boundaryCache)
        5 0 0 []:=by
  apply source_searchMinFastOrbit_of_core_eq r hr hr'
  · exact Yz _ _ _ _ _ _ _
  · intro b hb
    exact Yy r b hr hr' hb table data trans cache bottom boundaryCache
      ht hd htrans hbottom hc hboundary
end A146126
namespace A146126Cert
def bcb:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Cache
  | 0,_,_,_,_,_ => .nil
  | fuel+1,bits,valueBits,base,count,packed =>
    if count == 0 then .nil else
    let mid:=count / 2
    let shift:=bits * mid
    let kv:=(packed >>> shift) &&& ((1 <<< bits)-1)
    .nd (base + (kv >>> valueBits)) (kv &&& ((1 <<< valueBits)-1))
      (bcb fuel bits valueBits base mid (packed &&& ((1 <<< shift)-1)))
      (bcb fuel bits valueBits base (count-mid-1) (packed >>> (shift+bits)))
def table7:List (List ℕ):=[[0],[1,2,4,8,16],[3,5,6,9,10,12,17,18,20,24],[7,11,13,14,19,21,22,25,26,28],[15,23,27,29,30],[31]]
def data7:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,1),(18,3),(20,12),(24,0)],[(7,0),(11,12),(13,3),(14,1),(19,0),(21,15),(22,9),(25,1),(26,7),(28,0)],[(15,0),(23,8),(27,4),(29,3),(30,1)],[(31,0)]]
def bottom7:=Zu 7 5 table7
def c7_1:Cache:=bcb 9 29 5 32776 235 0x52301c1e9100e0f4842704a42038252001c128f80e034780701861ff82c2f01c22177fe050b80706842038342001c0e0f84e0307c074383e0381c1e01c0a0800e00ac203055600182aae80c095700604a8a03055440182aa0c0c115042608a82050454101822a0014115000608a7a030053c018022e80c0d170060288203054400181a1ec0c050f40a0287a032143d0180a1e7fc010f00a02878030142001811a37fc20d101610687ff08342ff821a002c10cfffe0864dff033240581991ffc0cc80160063fff002421383920ffc009004e1044e0f05226138411209c2089036064480f032221382110ffc008804e084400f0105fff8e02dffc3810ffe320841f0c04107860203fc28100fe180803f0a03fff8901f8bc280fbfece07dff0703e2f8201f09d240f83e0807c074703dffe101effc080f61e0807a132903d078201e80ca00f2fe16079010a03c7f8181e2fc2c0f100120787f0303c1fc501e0fc0c0f0760e0782f0703c13a401e054080f0264e0780f0203c05b401e02c200f00e90078032803c010401e004200f00110078000803bffc401dffda00effe100717f03038808181c2fc0c0e100060703f83038010181c0040c0e001060700003037ffc181307c280941e14048ff070243f840120fc1c08ffe140462f0c022ffb38117fc1c08a3e040449f020222f8201109d240883e080440747021ffe1010ffc080861e080428f02021278101084ca40841e080420326020bf850104fc080820210040ff050205f8501020020080fe0c0403f880201f828100ec1c0805e0e04027460200a8101004c9c0801e040400b66020058301001d18080064c0400206020008301000218080000c03fff8601fffb300fffc1807bfe0a03c674501e13e280f09d140783e0203c07c501e03a280efff04077fe0203b132501d819280e85494074264a03a0f0101d029280e80c940737e0a039810501cc00280e5fc14072040a039010501c7f8080e300140717f0a038bf0501c410280e20214071000a0387f0101c33a280e102140707f0a0383f0101c178280e09f140704e8a038152501c0a8080e04c940701e020380b0501c03e280e01d140700a4a038032501c014280e00814070020a038008501c000280dffe1406ffeca037ff050020f8100083c08001fe020007f020001f808000080c00001060000003
def c7_2:Cache:=bcb 9 33 5 10903616 234 0x38407f001c1cbf800e0e1fc006ff1020174407f039a1cbf819d0e1fc096070fe00b0007f0397ffbf80ebfe5fc0cdff206032ff8ff0137fc6080cbfe27c055ff11e032ff8870157fc41807bfe1fc095ff006012ff79f0077fbc7803bfde1c01dfeefe822ff77f2117fbbf808bfc5fc055fe0fe01afef7f60b7f7bf985bfbdfc82dfdefe016f7f7f0117bc3f805bddffc235eeefe10af777f0056f8c1809b7c20c025aef06116d777f08b6b841845b5c1fc22dae006112d6f8b0896b7c18c4b5be0c225adefe312d6f7f089443bf80ea201fc0e50fefe03a8790301943c7f809a1e3040650f17e01e8789f01543c4780ca1e21c0550f10601e8788101343c3f812a0e5fc024ff10200a77f8100339cbf80398e5fc034c70fe00a6317f0093183f80197c604024aef0a0265777f0cb2bbbf80595c214064ae0fe19e5707f00f03c3f80380e5fc044070fe0120007f010fffbf8027fe5fc06bff108021ff88000affc3f8057fddfc00befefe039f788300efbc3f8127dde00243eeefe021f708008cfb83f80677c60c013be106005d7783086ebbbf84175c20c22bae0fe10dd6f8b082eb7c204175be0c60badf06105d6f7f182eb7bf8417301fc003680fe071b397f032d9c3f8125201fc02a8fefe011439ff00aa1c7f8034ce6fc04a6717e0112397f03291c8180c48e3040624713e0292388f01891c4380a48e1fc092464fe0212319f00e918c780848c61c03a462fe0292309f00a9184780648c21c02a460fe019177850108bbbf86845ddfc0422e10a0151707f0ca8b83f80545bdfc019981fe014ac07f03855fbf80e2ae5fc0c957206030ab8c101855c5f8072ae27c0515711e030ab88701455c408092ae1fc09156f82010ab79f00655bc78032ade1c01956efe420ab77f11055bbf8082ac5fc051560fe018aaf7f60a557bf9852abdfc82955efe014a7f7f01053c3f80d29defc1414eefe094a777f00a4bbc082925ddfc1492e10209c9707f04e4b7e082425be041212defe0908787f00639cbf8081b01fc040d7efe00c6b97f00a35c40c061ae1fe010d70fe0086b7bf00035bbf80219fdfc070cf17e01c6787f02433bbfc2819ddfc040ce0ff0986707f00c2bc4080515de04140aef020085777f04c2b84082615c1fc118adf8208456f818462b7c082315bdfc110901fe0102b9bf01215c5f8040ac2fc0104f17e008277bf0020bbe082705defc1402ef020001710500a0b87f86305c3fc0182e1820a0170bf0500b7e082405befc1202df020000813f018040404070201fc038100be0180803f00a03fff80101fe030180ff0100c07f7f00603c7f80201e202020002000240008001200000003
def c7_0:Cache:=.nd 10895424 3 c7_1 c7_2
def cache7:=c7_0
def table8:List (List ℕ):=[[0],[1,2,4,8,16,32],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60],[31,47,55,59,61,62]]
def data8:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,1),(34,3),(36,4),(40,24),(48,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,0),(37,7),(38,1),(41,25),(42,31),(44,16),(49,1),(50,3),(52,12),(56,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,0),(43,28),(45,19),(46,17),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0)],[(31,0),(47,16),(55,8),(59,4),(61,3),(62,1)]]
def bottom8:=Zu 8 6 table8
def c8_2:Cache:=bcb 9 25 5 131072 202 0x3c00415e0018af00085780022bc000d5e0004af00015780002ba08001d00000e410007101013880001c20204e100007040413820001c08084e040007008003800c09c00404e001827000813800309c00104e00042700001280002930400f941007c90002e44001b21000d904005c80004a30c0211800698c0004c51000a248005114002886002c41413220800b101049880804c40030a2000050c2005851001424800a11400508282c841002c2020a210101106000e828001412000a08081704000681800740a000a04041702000780c007404042e02000f00808b804003401e02600c013005048802024400b00a00505300202980100140061a200301100104880080440020a20010110006088002044000c2200041100018880008440002220000d10000488000144000021f8000cf800067868233c14319e0a08cf05001782000bc04319e0208cf01006780060bc00005d8504cec08267604033a0b099d0504ce82021741000ba03099d0180ce808267404033a00085d00002e700067302033980819cc000ce406067202033900005c7000ce3020671808338c0019c40c0ce203067101033880005c3020ce1808670c0033840c19c2030ce10106708000b838019c1a08ce0c0467040c33820219c10002e060067028633814119c0a002e040c67020233810005c0584ce02c017014133808099c04002e01c06700c033804319c0208ce010067006133803019c0104ce008067003833801819c0080ce003867001833800819c0030ce001067000733800319c0010ce000667000233800099c0000c2000040820010400008104004040001010001004000801000200200200030200010100006080002040000c20000410000108000004
def c8_3:Cache:=bcb 9 32 6 1114144 202 0x9e1ff8009e0818009e0418009e0218009e01f8009e0118009e00f8009e0098019e0018019dfff801841ff803825ff8098220180a821ff803820038028200180781fff80781e0180281dff80081c0180281bff802809ff809806018088040380180401804803ff80480201803801ff80180003801800018027ffff8027fe7f8007fe3f8007fe1f8007fe0f8007fe018017fdff8007fc018017fbff8017e6018017e5ff8017e4018007e3ff800707ff8036e4ff8006e3ff8015250080752400807523ff807521008035200080351fff8035090080750800807507ff80750500805504ff8005040780150400805503ff80550100800500ff800500008004ffff8004e8ff8004e8008034e7ff8034e1808014e1408004e1208004e1108004e1048014e1038004e1010014e1008014e0ff8004e0808004e07f8004e0408004e03f8004e0208004e01f8004e0108004e00f8004e0048014e0010014e0008014dfff801421008044200080141fff80141d0080041c0080041bff8004050080640400803403ff80340100801400ff800400008013ffff8013e4ff8023e4008023e3ff80230aff80b3080280b307ff80b303ff8052eeff8082ec028082ebff8082eaff8042e9ff8002e87f8012e83f8012e81f8012e80f8012e8078042e8038042e8028042e7ff8042e6ff8002e5ff8002e4028002e3ff8002060980a2040980b2040780b204038021ea0980b1e80980b1e80780b1e8038031e5ff8001e4038011e3ff8021c9ff8001c67f8001c63f8001c61f8001c60f8001c5ff80003fff81c023ff83402207807021038070207f8050203f8050201f8050200f80501fff81601bff804007ff83200607811005038110047f80e0043f8100041f8100040f80e003ff81d0030b80e002ff8c9002ff809002178050020988c002078050020188900201809001ff982001ff802001838050010484c001038050010084a0010080a000bf80f0008000d0007f8040005f80e0003fc0c0003f8040002f80f0001fa0c0001f8040000f90d0000f8040000e8090000b8090000988a0000788a00005002000048490000384900003802000028ca0000280a0000188a0000180a0000084a0000080a0000040a0000000a
def c8_1:Cache:=.nd 1114136 10 c8_2 c8_3
def c8_5:Cache:=bcb 9 35 6 42566272 202 0x230efb065c61df600b8c04040111807d8322300fb00445fdf60046687ec012cc87d80115aefb00e2b41f6034567bec02cac97d80c9591ff008ab22fa0115645ec012ac89d80395911b0082b221601056440c01cac87e8031590fb00eab1dfa002563bec014ac27d8051583ff007ab06fa00f560dec00eac19d802d5831b006ab061600d560c0c016ac17e802d582fb0092b01f600855fdf608cabfbe800557f7b000aafe7600155fc6c002abf85800557f03000aafdfa00155fbed00cabf7d901957efb1032afdf6006547bec018a8e7d8009510fb00a2a1ef600b543bec00ca867d8005502fb0082a02f600b5403ec00ea7f7d800930efd026a61df604d4c3bec01a9807e812d300fb025a601f600b4bfbf408a97f7d81152fefb002a341f6001467bec002890fd802511efb003a221f60043a4bec0167487d8014da0fb0051b3df6003364bec00e6c87e8020d90fb0011b1ef6000363bec0046c17e8018d82fb0001afefa00035fdec0006bf9d8000d7f1b0001afe1600035fc0c0006bf7e8000d7efb0001a3df60163473ec008688bd8024d10fb00e9a1df600a3433ec0086817d8048d00fb0041905fa0022c7bf40065887e8024b0ffb001161dfa04a2c3bf40065877d811cb0efb0039619fa0002c0bf4012580fd8004b00fd0241601f60442c03ec00857f7e810cafefd00095fdf60422bfbec0044d07d8028990fb0029243f6005247bec006487fd80045a17b0058b26f600d1645ec00a2c87d800c5817b0010b01f60021445ec00427fbd800030ffb001061efa04a0c3dec096187bd802c301fb0018602fa04b0c05ec096180bd802c2fefd00005e1fa0000683ec0080cfbd800019efb000831df600104c1ec01c0977e402012efb0040244f60110483f20140907d802811fff000823ff6001047df400208fbd800411f3b001023e36002047c2c00408f81800411eff000023dfa000047bf200808f7d8010112fb0028223fe0020447ec004088be80081117b00102227600204446c004088858008111030008221fe0010443f40040887e4014110fb0028125f60000247ec0000487e0000090fb0000101f60000087f001a0107e0034020fb006803ff8004007bf000800f7d8010013fc0058025f800b004bec016008fe0014010fd0008021f80050043ec00a007fe000400efc000801df60010007f00020007e0004000fb00080007800000007000000006000000004000000000001
def c8_6:Cache:=bcb 9 36 6 348782592 202 0xac4000034ac2400032993c0000a992000007984000000982400000982000000980000000972004009893c0000488400003488240003288200001d880000008851c0000b80200800b80040800d782000002780400000775c0001c774000034773c0001677240003277220801177220000c77210401177208000e77204001077202001077201000e77200800977200001d771e00002771c0000a77080001477060800f77060000b77050400f77048000b77044000d77042000d77041000b77040800777040001277000000876fe0a08676fe0800176fe0000176fc8000176fc4000176fc2000176fc1000176fc0800176fc0040676fc0020676fc0010676fc00006753c0000a753800003752000007751e00008751c000027518000027502000067500000006f200800b6f040800d6f00080056f00000036ee0080026d1c080876d1c000876d1c000076d00080876d00000876d00000076cfc080856cfc080006cfc000856cfc000055a400000a5a3c000035a2400007595c0001c594000034593c0001659240003259220801159220000c59210401159210000959208000e59204001059202001059201000e59200800959200400c59200001d582400005552004009551c0000754240000450240000a5020000035008000095004000055000000014f04040054d1c0c00e4d1c000c84d1c000084d000c0114d00000ca4d000000a4cfc00004393c0000139200000338240000b38200000537400000c373c0000237240001437200800b372000006371c0000137080001037040800b37040000737000000236fe0800036fe0000036fc8000036fc4000036fc2000036fc1000036fc0800036fc00000353c0001635380000435200800935200001d351c0000a3518000043504000123500000082f04080022d1c080842d1c000812d1c000012d00080862d00000832d00000032cfc080812cfc080002cfc000812cfc000012a40000002a3c000002a1c00000293c0000524400003424240003224200001d2400000082020040092004040090c2400005095c0000a094000009093c00005091c0000108420000908260000908220000408020000104410000b04250000d04210000504040000304010000200400003400240003200220801100210401100208000e00204001000202001000201000e00200001d00080001400060800f00050400f00048000b00044000d00042000d00041000b000400012000080006000040007000020007000010006000000008
def c8_4:Cache:=.nd 336659200 11 c8_5 c8_6
def c8_0:Cache:=.nd 42565760 1 c8_1 c8_4
def cache8:=c8_0
def table9:List (List ℕ):=[[0],[1,2,4,8,16,32,64],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124]]
def data9:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,1),(66,3),(68,4),(72,8),(80,48),(96,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,0),(69,7),(70,1),(73,9),(74,15),(76,0),(81,49),(82,51),(84,60),(88,32),(97,1),(98,3),(100,4),(104,24),(112,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,0),(75,12),(77,3),(78,1),(83,48),(85,63),(86,57),(89,33),(90,39),(92,32),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,0),(87,56),(91,36),(93,35),(94,33),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0)]]
def bottom9:=Zu 9 7 table9
def c9_3:Cache:=bcb 9 24 3 524288 156 0xe70007e60207e60107e60007e42011e41009e41000e40801e40401e40307e40207e40011e40009e40001e38007e30107e30087e30007e22011e21009e21000e20801e20401e20307e20187e20107e20011e20009e20001e1c007e18087e18047e18007e12011e11009e11000e10801e10401e10187e100c7e10087e10011e10009e10001e0c047e0c027e0c007e0a011e09009e09000e08801e08401e080c7e08067e08047e08011e08009e08001e07007e06817e06017e05009e05000e04801e04401e04067e04027e04011e04009e04001e03007e02837e02817e02801e02037e02017e02001e0160fe01601e0140fe01401e0100fe01001e00e07e00c07e00837e00817e00807e0060fe00607e0040fe00407e00387e00307e00207e001c7e00187e00107e000e7e000c7e00087e00067e00047e0003fe00037e00027e0001fe00017e0000fe0000730080630000328040520201520100e20100320080520040520001520000d20000514000012000011000010800010400110200210080610000208100208000104100104000102100002000201100001000200900000800200500000400100200100100e0010020008050003050002050001850001050000c500008500006500004500002500000d000005
def c9_4:Cache:=bcb 9 27 6 2424833 155 0x1d00ff179fffe07007fc0e003f8bbbfff177007e2edfffc0dafff8bb401f1767ffe06cbffc5d90078bb1fff0362ffe2ec401c5d87ff81b08031760ffe06c10045d81000bb01ff03601fe2ec01fc5d802f8bb003f176005e2ec007c5d800b8bb000f17600162ec001c5d80018bb000117600002ebfffc557fffcc903ff51003fea1dfffcf39fffa471fff48e1ffe91c1ffcf37fffb8605ff50c0004597fffcb2c1ff84543ff08a47fe1144ffc2285ff8c505013ca07fe3140404b2807f9650005089fffe11207fc6220ff84421ff08823fe11027fc2201401e401ff188010051001fca1dfffa439fff0871ffe10e1ffc21c01f9c37fff1c6bffe90d3ffc21a3ff843401f3867ffe40cbffd2193ff843200f3863ffe40c5ffd2188039c30fff206100670c1ffc7183bf96305ff2c60a0250c1004a1815f84302802c6040058c07fc2180c1143017f286020250c03fca18040143007f28600be50c00fca18017943001f286002e50c003ca180059430007286000650c0008a180009430000285fffe509fffc70ffff8e180ff042fffe00503fc109fff80120ff0423ffe00443fc1087ff8010d011c211fe0841ffc0082828e105011c209fe08410041081ff82101051c2020238403fc7080028210001041fffe0820a007040400e0807f1c080fe08081fc10083f820087f04005803800a0070013f820020004003fe080030070005f8e000801c000fe38000001
def c9_2:Cache:=.nd 2424832 1 c9_3 c9_4
def c9_6:Cache:=bcb 9 33 7 4456448 155 0x61000003b0700000d82020006c100800360803001b0400000d7780000bbb006005dd800002eeb00000b75020000ba8000005d2040002e880000374200001ba080000dd0200006e808000374020005ba008002dd0030016e800000b73800000b98000005c9000002e440000172100000b90400005c8100002e4018001720000008280000040c0a00360405001d0202000e810080013dc000001eb02000ef502800e7a0140073d0080039e8038006f4010003798140033cc020009e6000000f2028006790100033c8040005e4010004f200000273010003b94000001c8000004e34000007190000038c400001c6100000e304000071814000b8c000001c4050002e202000110000018078000020240000ac110200090840800484100001c2040000e101000060804000384010001c200000400f0200000780400283a0400001d00800a0e400000071000000384000001c1000000e040000070100828380402141c01000a0e004005070000828380002141c00000a040000550181000b00a04005804800024022000150108000a008200054040800240200002b00c1800900600062c030000160106000600814087804080018020102160100800b008001810040000080182000c0081408f00408003002010230010080180060001300201008001000014006000240020100f001000028006000480020101e001000050006000980020103c0010000a00040210000200028000f002c000600160002810c00010086000058008000281160001008b00008001000030630000180180000810c00004006000010230000080180000300c000010060000060300000201800000c0c00000406000001830000008180000020c000000c6000000430000001180000000c
def c9_7:Cache:=bcb 9 31 4 55508992 155 0x14440000a7f80006cfb0100a9f2080013e4080067c80802cf9000059ee080033dc0400e7b80000cf6000019eb000033d5000067a90000cf5100019ea100033d4080067a808014f5000029e7000013cd0000279900004f3100009e6100013cc0400679800004f1040009e2020033c4000066e800004db040019b60200336c000066cc00004d9400009b240001364400026c840004d9020009b202001364000020c80001bfe000007fa00008fe800001fc800003e2000007c200008f7400005ed800003da000007b203002f64000050d00404a190080943200012858020110b000002150400042a0100885400010ff004049fd008093fa000127ec10004fd020001fa008063f4000007e600004fca00009f9200013f2200027e420004fc820009f9008063f20000c7d802000fb000001f5008003ea000007840000cef820009de040003bc0000077600004eea00011dd200023ba2000477420004ee820001dd008043ba0000875a02004eb204001d6208003ac2100075822000eb014009d6020003ac0180275802004eb000001d5808003ab0000075502000eaa00001d5208003aa4000075442000ea880001d5088003aa100007540a004ea810009d500c013aa01002754000048b004029150080122a0000244802000890000011100800222000003e80201c7c804018f9000031ed010023d8080007b006008f6008011ec000003d6000007aa00000f5200001ea200003d4200007a820008f500c011ea010023d40000478800000dd000031b404004368000086cc00008d9400001b240000364400006c840000d9040011b201004364000080c800030000000e
def c9_5:Cache:=.nd 55312768 14 c9_6 c9_7
def c9_1:Cache:=.nd 4326400 0 c9_2 c9_5
def c9_10:Cache:=bcb 9 33 5 140640256 155 0x5e3000002f0c00001784000007e6020003f2000009f8c0805afc60002e7e3000073e5010001f201800ef90000637c800001be38100b9f1c0005cf8e0000e7c3020133e1800099f0c0000cf84040227c2020003e1000089f0800004f56000077a60200029100001141c00000a0c0000550400000281800001408000029d6000004ea0000227200000138c000009c4030014e200000a1280004d088060168440000b4090000b20300c0350180001a8080800140400000a0181000500c0000280500002402400012011000090084000480410001402040002010100010080600a804000053ea000031f4020008fa0080027d0000023e7040009f3810008f9c000047cd000023e6400011f3100008f98400047cc100013e6040009f3010008f980600c7cc0000630600000976000000ba8000005d0000002e601000173000000b400000059c000002c800000163800000b180400058c00000222000039040080448180402240c00011204010029010100008080400a404000051ec010078f500803c7a80001e3d0040001e8010030f381000479a000043cc800021e6200010f3080008798200023cc040011e6010030f3000018790040023c8000001e2010008f10000047380000a398040001cb020000e540000872900006394400031ca100010e504000472808000390020011c6010008e300000471204000388820001c4210000e2088000710240003880a0011c4040000e200800471000000385020001c2800000e120800070900000384420001c2200000e108800070840000384120001c2080000e102800470810002384020011c2000008120000140780000a0100000d004010060020000100081000000404002002010040010000200000400400000000
def c9_11:Cache:=bcb 9 36 6 340328448 155 0x839000009838e0000f838d00012838c80012838c40012838c2000f838c0800e838c0001c83800200a837c0804b837c08002837c0200a837c0004a837c0000a837008001837000001836e00001836d00001836c80001836c40001836c20001836c0a047836c08047836c08001836c03007836c02047836c00047836c00007806c00010805c000027ffc0001b7ff00000e7fec000077fdc000017f8c000167f800000e7f7c000087f6c00002705c000076fec080516fec000516fec000116fdc000056f7c0804f6f7c0004f6f7c0000f6f6e000016f6d000026f6c800026f6c400026f6c200026f6c080466f6c000466f6c000066f0c0000564ec00002647c00001646c00001640c0000063ec0000060840000d606c000085ffc000054c7c000064c0c0000e4bfc000064b9c0000b4b7c00000447c0000c446c00003440c0000943fc1000143fc0800a43fc0000243f00000043ec0800643ec00002439c00000438c08008438c00000437008000437000000436e00000436d00000436c80000436c40000436c20000436c08000436c00000406c00020405c0000540000000b3ffc0002b3fec0000c3fdc000053f8c0001c3f80080063f80000013f7e000073f7d000083f7c800083f7c400083f7c200073f7c080023f7c0000a3b8c080023b8400000377c00003306c08005305c000052ffc0800d2ff4000022ff0000002fec0804c2fec080042fec000482fec000082fdc080002fdc000022f8c0800d2f84000012f80000002f7c0804a2f7c000452f7c000052f70080012f6e000012f6d000012f6c800012f6c400012f6c200012f6c080432f6c080012f6c000422f6c000022f0c00000247c0000d24040000223fc00006208400006206c000031ff4000011c0c0000f0fec000030c0c000010b9c0000204800000f04100001104000000603fc00003038c00003038000002037c00002007000001000000002
def c9_9:Cache:=.nd 340000768 1 c9_10 c9_11
def c9_13:Cache:=bcb 9 38 7 892208128 155 0x2afcfe0000aa73f80042a9afe0002aa3bf8006ea8d00000eaa33f8001ea8afe0001aa03f8005aa7f00000ea9fbf80022a7cfe0002a9f0000002a7bfe0000a9ecf80002a7b1e0000a9ec380002a7b060000a9ec080002a7b000000a9ebf8000299afe0020a663f8001698d00000ba633f800ae98afe000ca623f8001697efe001ca5f800001a97dfe0002a5f4f8001e97d1e0008a5f438002297d060008a5f408001e97d000001a5f3f8002a68d00000199fc00000a67cfe000199b400000258b000105962bf8040658afe00019623f8000257d00010795f3f8040e57cfe000395f000000257b3e000095ec78000257b0e000095ec18000257b04010195ec08000257b00030195ec00040657b00000095ebf80c0657afe010195ebf8000656efe000395b3f8000a42afe00009073f8000241afe0000903bf8000240afe00008e6bf8001a38cfe00058473f8015a10efe00558433f800ae100fe002683f3f80029f0cff000d7bfbfc003551cfe000d543bf8001940cfe0001502df800053aafe000e4e73f8003539afe00064e2bf8000531dfe000d4c3ff8003530dfe00054c07f800152fdfe00014475f8003d10f7e00114435f800191017e000a43fbf8000d0fd7e00023c73f80158f0efe00553c38000058f0d7f00163c34f80048f0d1e00153c34380050f0d0600153c34080048f0cfe002b3c03f80098f000000143bfdfc0050eff3e000f3bfc780048eff0e00123bfc180048eff02000f3bfbf80070efd3e00073bf4780020efd0e00083bf4180020efd0200073bf3f80028d8b01000e362bf80638d8afe000e35f404002cd7cfe018b35f3f8002cd7afe00051473f8004450efe000f1077f8003441afe0008103ff8003440cfe0005102ff8000410cfe000703fbf8002002afe00300073f8015801afe0020003bf8015400e0000160035fc005800d7e000b0034f8004800d1e0015003438005000d060015003408004800cff000f0033f800ac00b7e0002002bfc000800afe000c0003f80098000000014
def c9_14:Cache:=bcb 9 38 7 2336751616 155 0x3a10000056e80800015721000000cc238000033080000009c040000003002000000c000000002ff4000000bfc0000002f8001000dbdc8040036e7e000001adc000003688e000005a200000012810000056a00800015680000002b9fd000009a7f000000a99f800003a40002000f8fc80800460000000027fc8000001f9e0000307e40000159f8e0000207e08000155f810200167e0400003df808100167e01000049f802000157e00400051f800800157e00100049f8002000b7e000000adf7f0000027df8080009f7e00000c7dd0000099f730200147dcc000039f728100147dc900003df722000127dc8400049f720800127dc810003df720200097dc8000071f710000027dc0080429f7000800a7dc0000429f7000000a7dbc080005f6f0081077dbc02001df6f0000017db9000005f6e2000017db8400005f6e0800017db8100005f6e0200017db802041df6e0080077db8000c1df6e0000077a38000031e8c0000037a00000025e7f00000a79f8000009e7c00000279c8000001e7100000879c0000001b8002000f6dc8080045b700200066dc000000db620000036d80080009a7e02010969f8000425a7e00000969f0000011a7002010969c0000425a7000000969b9000005a6e20000169b8400005a6e08000169b8100005a6e02010669b8080001a6e00010669b8000019a620000036980000011210000006480800003911000000c443800000d10200000943f800000909e000030424000015908e0000204208000155081020016420400003d080810016420200002d08040001242008000550801000144200200055080040012420008002d08001000f42000000ad0020000064000000004ff40000053fc0000004e8001000d39f8000020e020000053800000004df400000437c0000004c0200000e3000000010bf400000d2fc8000018bf00000012dc8040018a7e03001329f800062ca7e00000b29c00c0058a7000018d29c0000034a6e00000502380000040800000030008000038000000006
def c9_12:Cache:=.nd 2335178752 11 c9_13 c9_14
def c9_8:Cache:=.nd 892142080 20 c9_9 c9_12
def c9_0:Cache:=.nd 140509440 2 c9_1 c9_8
def cache9:=c9_0
end A146126Cert
namespace A146126Cert
theorem Cache.ZI {f:ℕ→ℕ} {k v:ℕ} {l r:Cache}
    (hv:(f k == v)=true) (hl:l.check f=true) (hr:r.check f=true) :
    (Cache.nd k v l r).check f=true:=by simp only [Cache.check,hv,hl,hr,Bool.and_self]
private def table7_eq:table7=(List.range 6).map (masks 5):=by decide +kernel
private def data7_eq:data7=maskData 5 table7:=by decide +kernel
private def v7_1:c7_1.check (fun key => ckr 7 key bottom7)=true:=by decide +kernel
private def v7_2:c7_2.check (fun key => ckr 7 key bottom7)=true:=by decide +kernel
private def v7_0:c7_0.check (fun key => ckr 7 key bottom7)=true:=by
  exact Cache.ZI (by decide +kernel) v7_1 v7_2
private def ZC:cache7.check (fun key => ckr 7 key bottom7)=true:=v7_0
private def table8_eq:table8=(List.range 6).map (masks 6):=by decide +kernel
private def data8_eq:data8=maskData 6 table8:=by decide +kernel
private def v8_2:c8_2.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_3:c8_3.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_1:c8_1.check (fun key => ckr 8 key bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) v8_2 v8_3
private def v8_5:c8_5.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_6:c8_6.check (fun key => ckr 8 key bottom8)=true:=by decide +kernel
private def v8_4:c8_4.check (fun key => ckr 8 key bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) v8_5 v8_6
private def v8_0:c8_0.check (fun key => ckr 8 key bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) v8_1 v8_4
private def ZD:cache8.check (fun key => ckr 8 key bottom8)=true:=v8_0
private def table9_eq:table9=(List.range 6).map (masks 7):=by decide +kernel
private def data9_eq:data9=maskData 7 table9:=by decide +kernel
private def v9_3:c9_3.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_4:c9_4.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_2:c9_2.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_3 v9_4
private def v9_6:c9_6.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_7:c9_7.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_5:c9_5.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_6 v9_7
private def v9_1:c9_1.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_2 v9_5
private def v9_10:c9_10.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_11:c9_11.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_9:c9_9.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_10 v9_11
private def v9_13:c9_13.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_14:c9_14.check (fun key => ckr 9 key bottom9)=true:=by decide +kernel
private def v9_12:c9_12.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_13 v9_14
private def v9_8:c9_8.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_9 v9_12
private def v9_0:c9_0.check (fun key => ckr 9 key bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) v9_1 v9_8
private def ZE:cache9.check (fun key => ckr 9 key bottom9)=true:=v9_0
end A146126Cert
namespace A146126Cert
end A146126Cert
namespace A146126Cert
def Vk:List ℕ→ℕ
  | [] => 0
  | p::_ => p+1
def Vf (ps:List ℕ):ℕ:=sumList ps (fun p => 1 <<< p)
theorem VD (p:ℕ) (ps:List ℕ) (f:ℕ→ℕ) :
    sumList (p::ps) f=f p + sumList ps f:=by
  have h (xs:List ℕ) (a:ℕ):xs.foldl (fun acc x => acc + f x) a =
      a + (xs.map f).sum:=by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  simp only [sumList,h,List.map_cons,List.sum_cons,Nat.zero_add]
end A146126Cert
namespace A146126Cert
def prefixRun (S:ℕ→ℕ→ℕ→List ℕ→ℕ) (ps:List ℕ):ℕ :=
  S (5-ps.length) (Vk ps) (Vf ps) ps
theorem Vi (S:ℕ→ℕ→ℕ→List ℕ→ℕ) (ps:List ℕ) (p:ℕ) :
    prefixRun S (p::ps)=S (4-ps.length) (p+1) (Vf ps+(1 <<< p)) (p::ps):=by
  simp only [prefixRun,Vk,Vf,VD,List.length_cons]
  rw [show 5-(ps.length+1)=4-ps.length by omega,Nat.add_comm (1 <<< p)]
end A146126Cert
namespace A146126Cert
theorem VM (a b start:ℕ) (f:ℕ→ℕ) :
    sumRange (a+b) start f=sumRange a start f + sumRange b (start+a) f:=by
  induction a generalizing start with
  | zero => simp only [Nat.zero_add,sumRange,Nat.add_zero]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,sumRange,sumRange,ih]
    rw [show start+1+a=start+(a+1) by omega,Nat.add_assoc]
def Vh (S:ℕ→ℕ→ℕ→List ℕ→ℕ) (ps:List ℕ) (start len:ℕ):ℕ :=
  sumRange len start (fun p => prefixRun S (p::ps))
theorem rangeJoin {S:ℕ→ℕ→ℕ→List ℕ→ℕ} {ps:List ℕ}
    {start a b x y:ℕ} (ha:Vh S ps start a=x)
    (hb:Vh S ps (start+a) b=y):Vh S ps start (a+b)=x+y:=by
  unfold Vh at *
  rw [VM,ha,hb]
theorem Vp {S:ℕ→ℕ→ℕ→List ℕ→ℕ} {ps:List ℕ} {p v:ℕ}
    (h:prefixRun S (p::ps)=v):Vh S ps p 1=v:=by
  simpa only [Vh,sumRange,Nat.add_zero] using h
end A146126Cert
namespace A146126Cert
theorem Vj (m:ℕ) (S:ℕ→ℕ→ℕ→List ℕ→ℕ)
    (step:∀ k start b ps,S (k+2) start b ps =
      sumRange (Vb m b ps (m*m-(k+1))-start) start
        (fun p => S (k+1) (p+1) (b+(1 <<< p)) (p::ps)))
    (ps:List ℕ) (hp:ps.length < 4) :
    prefixRun S ps=Vh S ps (Vk ps)
      (Vb m (Vf ps) ps (m*m-(4-ps.length))-Vk ps):=by
  conv_lhs => rw [prefixRun,show 5-ps.length=(3-ps.length)+2 by omega,step]
  simp only [show 3-ps.length+1=4-ps.length by omega,Vh,Vi]
end A146126Cert
namespace A146126Cert
def trans7:=Uk data7
def trans8:=Uk data8
def trans9:=Uk data9
end A146126Cert
namespace A146126Cert
def tc7_1:Cache:=bcb 8 43 7 131362 104 0x841ff210a41083fe220c22107f8c04cfc20ff1801088402100061b0801c60045e100040060d420000885458400000161907ffe4236960fffc842a341fff90011f83fff111a5907ffc6026620fff8808c741fff10091b807ff210b0f0041c80065a007fcc42c7c00ff20018c8005f2003130006220103a000bcc00d0c0007987d1b8000f20f6190001c80063e000044064b4000088040e80000210b5cffffe621695ffffcc00d0bffff9105a37ffff21fa2affffe40062513ff8804c6227ff10010a4100011091c700fe20021cc0200402441803f907d88180001109342fffe43f62c400004024407fff907d880c3ff21032e184002210783000047e9c06000088caa0bfff220b4017ffe43f4d42fffc83c8d842000880a8081ff210148100002412a811ff8804c4823ff10010a0440100183208800221478107fc84290020ff888308041fe301330083fc60042010084001868200718011704001001834080002215100fffc8429e01fff90011f03ffe301322018020010440300003d890060000000f00800110916008442012540108803e0c002110004170042100f62e0084200003801008402458020100040d00401110952007fe42065c0083d03ec98010008841e001ff40fb16000c200102c0018003d87800300000080003f10010e000442012440008803e0900011000411000210000100001e81f644000044425d00000887c38000011019480000220122c000044021a80000088caa0000011093400000200220000004000d80000000008
def tc7_2:Cache:=bcb 8 47 7 35467170106 104 0xc7defe10db217fbdfc1fd632df7bffffc45dbef7f88718eb7defe1fdb211fc01c1fac3e3f78bbff584c7ef0707eb0e8fddfeffd6131fbbfc21d66a3f77f84368943eeff88f18487ddfe20db23003bfc1ff63a0077f83fa863feeff88798d7fddfe1feb20f7dbfc3fb62de077f83fec53c0eff07f50c77de00fff10eefbc0001e24ddf78000004733df7f7ff48767befe10db18bf7dfc1fd6315efbffffc442bdf7f88718d57befe1fdb189f7dfc21d634fefbf87fac51cdfbffff88839bf7f10e3166f81fe41c638defbfc838c617df177feb182fbe0e0fd62e5f7bfc21d68c9f07ffffa4713e0ff886d8427c00000e0104f7ffe1fd2349ef80003c4e13deff88f18f18bdfffff110317bfe21c6285efffc838c50bdeff90718a17bdff11e310279bfc21b41040f7fc0b89507feff80049c0fc5fe10da081f840003c4443f07ffffe5c07e0ff8875a10fc1ff10da321f801c3fac683f000003c0c87dfff88f1120fbfff0ff9601f7ffc41d6ac3efff88368507df377feb170fbe0e20da441f7c0003c5103ef8000405c07df00006f2f0fbdff11f3781f7bfe23c5383ef7fc4369687deff81712a0fbdff0009381f7bfc41d6a421080003a550420ff88ed8508400001e00c107ffe21d29820f80007c55041eff80f4a907c00f1fe9320f801e1fd0501f0038c36cc03e00008788b07bfff21e3260f7ffe1ff23c1ef97c436c583df17fff41007be2f20db500f7c1e3fd24c1ef83c3fa0a03df07186d9407bdffffe8200f7bfe43c6841ef7fc836d403deff886d8b040dfe0ffb1e081bfc1fd4280f37fc43cc58002ff07fd8c0005fe0fea14000401e0006400080003c91000000000016
def tc7_0:Cache:=.nd 35467170088 12 tc7_1 tc7_2
def tieCache7:=tc7_0
def tc8_3:Cache:=bcb 8 35 8 8464 79 0x104000006a00f90505401f11a2c803e0544d00408304a00808e17c0101133c80200466f003c8202e00788c06c00120517800222a5f00044143200088203c0010252680020281b00040001460f085070c1e01a0d180200a1220784283840f00d06863e00a140c5c2141e18b80683830f08409861e0120a0c3c000301877c882420f08507041e01a0d080200a120c3c400e812700509823e10a22047c0344008f8028501170840e022e0120a045c00030040c0144c0808000c803f01b20007c2144400f80688001f0050a002f11b5b005e0567400b84207001700905002df220a004025fbe007c86d2800f9062a801f12b4b003e238d4007c46c9c00f8841b001f03b23003e03614007c04c2000f80911801df2209003be2024004805ce000810e9a001020d0e0020418a2004049d8000808e3000100142b001e4185a003c040cc0008820f80010142100004085000004104c00008019000000019
def tc8_4:Cache:=bcb 8 36 7 68170000 78 0xe38e80d13e38000289e08e80004e00080283df9680d0adf8f08d92df8f01591df8e88409df8e80c08df8e80004df8790680df8781399df871060fdf8080283df7f88205df7f81293df7f80a0bdf7f80006a09e80514a08e800189f9e805149f96885189f9680d179f8e884179f8e809179f8e791118180002848000802837fff800067f8080280618e88511618e80d10618000289608e800046000802835f9680d0b5f8f08d8f5f8f0158e5f8e884095f8e80c075f8e800045f87906805f87813965f871060a5f80802835f7f882055f7f8128e5f7f80a0b5f7f80006229e80514228e80018209e8852e209e80d2c20968841f2096809162096800181f9e885171f9e80d171f9708dbc1f96905181f96884091f9680c081f96800031f8f106111f8f08e2a1f8f089c11f8f011bf1f8e904081f8e88c0d1f8e809151f8e800031f87902871f8788aa11f878129b05800028403800028401800028400000001b
def tc8_2:Cache:=.nd 68166160 53 tc8_3 tc8_4
def tc8_6:Cache:=bcb 8 41 7 603996437 79 0x7b801c2102afbffe0ff0b75fff07f85b900b040c4dc803a40e46e401d01e7f7200708821b803fbfecddc003a22ab2e000e207257000700f37b7fffc4417dbfffe1fe1edfffeffb0b6e07f7fd99b7007481eadb803a24d2edc01d1036d6e00710c34b7003881e8db801c24582dc00e0ff476e00687dbab70033fed03c805840a61e401d10e82f2007100077803f87acabc003a40a29e000e10e78effff900177703f87acabb81fc1d649dc01d21694ee0071842077003483a5bb7ffc5de24fc01c013107dfff010133efff803c59d80380261cebffe0201c75fff0078b39086fc6cb1c805802620e401d117547200e0898d390038080d9c01fbe365ce001d0254c7000708baf38003444c69bfffe04098dffff00f1a6e10df8d923703f7c6c79b803a22fa8dc01d036466e00e8099a37007008ca9b8037e3648dc01bf0b246e0070942837003845f01b801c064e0dc00e00f566e006893ce36fffc03d09b7ffc06068dbffe01f5a07fff80004030070414981803802a580bfff000120210dffd84001ffc00020002000000c000fdffb0c0000000000
def tc8_7:Cache:=bcb 8 46 8 25769878301 78 0xe83ffff8683fa0fff0e0808e8103c7820a7a040f1df70ee810003c4063a03ff1e0814e802fbf8202ba007efe080ae8017ff8202fa003efe080ae800c3bbec5ba000ffefb0fe8003c78207fa000f1df70ee80007b8789ba0000ff229fe80003fc4137a0000ef1e5ce80003bbec5ba0000ee2e20e800003c4107a000000103de7fffffffc739fffffefb0fe7fffff8a8979fffffe080be7fffc78207ea44ff0df804a904037bf442a4100de0d13a903fc37e025d3ffefef7056d0003782c21b3ffefe18136cfffbf81c2da63ff0df8046980037bf449a6000de0d19697ffc37e025a4820ddf30469103c77e00da440efdf306690ffc77e001a4020ddf30469003c77e00da4001de0d0a690003bc3849a4000ee1e126900037bec25a4000de0b0869000377cc11a400000000068fffff86861a3fffefff0f68fffc77e00da3ffefef70568fffbf8604da3ffefe070b68fffbf7cc19204ff0df804480403b8382920100defd0e480403783435200ffff000a2815fc37e010a0180defd0e280603783434a017f0df809180003b838285ffffff000a080003b838281ffffff000a03ffffb7cc8000800de0515000ffc3be0300000efee312000003bc389c0000000000e
def tc8_5:Cache:=.nd 17180004651 10 tc8_6 tc8_7
def tc8_1:Cache:=.nd 545391130 16 tc8_2 tc8_5
def tc8_10:Cache:=bcb 8 45 7 275146477883 79 0x7fe0fc21b433ff05f10da1bff81f086d0cffc0bfff9cb7fe01e1fce6fff00e30da4dff807186496ffc038431437fe00201e00ffefffffe72dff7ff90f133ffbffc83b35ffdffe25c447fefff10fcc5ff7ff886d0dffbffc3f9cdffdffc61b49bfeffe11d94fff7ff086286c0c3f83fa87425fffdfda2212ffe0ffa2d097ff07f48b813ff83fa894067fc3fd41203000000033017ff88790d80bffc3ff08c05ffc3fd4257f0fe0fea147f8bf07f50a0bbffbff95b021fffdfda2010ffe0ffa2e087ff07f48b03ffffbfb4381fffc1ff4440fffe0fe91607c0ff77a9603e003bfb4401f00001e2c00f7fff0ed1a07bff87fd2303d0383bd4e01e7fffffe740f3ffffed1e079ff8878af03cffc03b4681e7fc3ff4c40f3fe1fe91a0782ff7729203c07fbbd4901e03fddca480f00000f1d80780000082c03bfffffb5001dfffdffa540efffeef524077fff7729203bffc440a081dffe21e3b80efff100c84077ff87f4ab03bffc0406901dffc3ff4a80effe1fe942077ff08052103bff83fe5681dffc1dea5001ffe0fea24009ff0ff5040041f83fa8700200000005400fff10f21a007ff87fe12003ff87fa848007fc3fd4100003e0fea1c0000000000f
def tc8_11:Cache:=bcb 8 47 8 549822939669 78 0x207e0067859bc0200fdefb0780381fbdf60f007003441c3e00dfff0080b401bffdfff058037ffbdf60f00403f7bec1e00607ef7d83c00c00d1070a8017ffc02029002fff7ffc16005ffef7d83c00402c00309800803a20e2f0010073c798600200700817c00400dfff2380001fddf65500000740548e0000070838c400000df1e4c8000019e3a28ffffffc04121ffffff7ff873fffffeefb077fffffa01634fff1c33bec89ffe07f77d933ffc01d1076c7ff803a04cd8fff007400cf9ffe00708c333ffc00e107787ff801c0450efff0037ffd11ffe00677d913ffbfff010427ff7ffdffe6cc0f3ff80003902dfff00008203c00e108002ff9ffc000183ff5ff80003030007eff58905fc0fdfeb12040805820a300810074039101020070800382000fe0eb15040003a20a140800038038fc0fffff8801081fffff0ef0003f81fc1d62a07f0074459280fe0071041301fc00d10e4b03f7ffe2005407efffc3bc480fdfff0f78481fbffe0eb150057ffc000220071ff80003800e00708400000c3fe0000f001801c2100000100b40580c00200e78f08000010df0d1b00002000006400003fffbc5800007eff583000001e01611000001e2103e000003c04948000006f8f0b00000000001d
def tc8_9:Cache:=.nd 549768405525 12 tc8_10 tc8_11
def tc8_13:Cache:=bcb 8 49 6 833223664404 79 0x53e06000e011a9f02fff6fe074f80807b85caa7c0403be0c753e0201de16369f01007f84a54f80800380557fc03fffe227bfe01ffff0035e7017fff809cef808003c05071c05fffc22637e06000e1119bf0100070898d381c003804569c0dffdbf8134e0301ee1729a70180ef831cd380c077858d69c0601fe12734e03000e013d9f070076fe0ecf818407805367c0461dbf83b3e02101e014d9f0100f78b8ecf80807b89c467c040200124b3e0200fe23259f01000f00a6cf807fffc00247c0003dc2e523e0000ff0944bf8007fe86165f810003844828c0003dc2e51460000ff09389f08007f84804f810407804e27c0803dc2c193e00101e01389f00008004924f80003f88c91fc081ffbf918fe0030edfc8c7f0007fefe423f80003c02321fc0001dbf918fdffffff005c7efffffefe42300103ffbb12180001ffdd890bffffffeec485f0400f707a22f820077839517c1001fe0228be0401ef06285f02007f07a02f810003c05617c0003de2f48be00010009505f00000780a41fc003ff43070fc08001c2230420001ee17282100007f849a0f810407804807c0803dc2c183e00101e01201f00008004920f80003f88cc03c881ffbf8381e400ffdfc1c0f200078041e078fffffc45603c7ffffe00281e3ffffdfc1c000000777e7c00000000002e
def tc8_14:Cache:=bcb 8 49 6 6871981236517 78 0x3e03ffffff815902000003c13c01000000007dc084000ff01ae041fff7f5857020007c018eb810003c1ea8dc08001e0054ee04000807c2570200003fc15780fc0201f013407e0000f019603f00807c04a02083fffad2500fc61dfd65a807e0fffeb45403f0078fba8a01f803c0393500fc01dfd65a807e00010085403f000077aea01f7ffffad14c17c0001e09a427e0001f02d2041007fff06902080043c0f480fc0203f022407e0010f055105f00000022805f83ffbecb402fc03c0063a017e00f1077500bf0000082a805f7fffffcf402fbfffdf65a00820010002d003f00f80b26801f80404210400fc0201ee3a007e01001255003f0008002a801f8003fbc63c184001fe029e0be01e0f54cf05f00f002b2782f8003fc0f386fc01dfd659c37e0001005ce1bf00007792705f807800c7382fc00002081c17dffffff3ce0beffff7d8e70278003fc013811c001fe009c08621dfeb10e041080ff81e702083fffaca38104003fe019c07e21dfeb10e03f080ff81e701f80b80149380fc03e20cc1c07e01f0164ce03f00f07992701f807800c7380fc03bfd621c07e0101f820e03f00800940701f803c7dd4380fc003fe079c07e0001005ce03f00007792701f80000410380fbfffffe79c07dffffeb2820000000782000000000000e
def tc8_12:Cache:=.nd 6665839583509 9 tc8_13 tc8_14
def tc8_8:Cache:=.nd 829130084640 75 tc8_9 tc8_12
def tc8_0:Cache:=.nd 275146416685 8 tc8_1 tc8_8
def tieCache8:=tc8_0
def tc9_4:Cache:=bcb 8 30 9 8464 78 0x80000091ffe40191f0850dc7c034341788da0c5e056541708d14c5c21023170150f85c03017170000905be440c10097db43e436740f9061e03e256760f88e25c3e236370f8841083e0763b0f80d8303e030210f8098203e0242b0f1041403c2344a0f08405c3c200390f0140803c020350f00008c3be24060ef8806c2061a330810e9302041a11081061cc2025a3e08093a64202388b0801b97c2002837079861f41e438ad079099e41e41841078961fc1e20054078118ec1e0260b0780812c1e0002d018028980240a350088a9280220a10008820980204a310080a0ac0200a0b008000940060a440017a0340042a86001028cc0040838000fa01c003e02000092a080022a450008a1580020a0e0008205c00200490001a8c800048410000282c0000024
def tc9_5:Cache:=bcb 8 35 7 1057296 77 0x40000004d7ffff1092ffffe0095ffff88123f8f8850e7f1f01a74fe3de54c5fc40430b3f8800e3e7f10013b0fe1fe4745fc3c4207bf8780c127f0f01222fe05e0a21fc044150bf8080ac17f010051cfe0200821fc03c95b3f8078a127f00f050afe01e001c6bffc1458b96f850b171e00a222e3be34405c03c1458b7ff828b0f2df0a161e3c014443c77c688078ef850b0f00f05161dffe0a2c34b7c2858596f850b0b1e00a22163be34402c77c28585807828b0afff05160e5be142c1c780288838ef8d10071df0a160e01e0a2c1bffc145829ef8520052e00a240a5be34441478020b828ef890c051df00460a3bc442c0cb7c285818f00511031df1a200601e0a2c0bffc145810780054020ef1096029be149804f8029b809ef8d34013df0a40025c0108c04b7c4860096f8024011e0f02e023c000e40477c011808ef101b0002f054c0001e009400003c10000000049
def tc9_3:Cache:=.nd 1057056 60 tc9_4 tc9_5
def tc9_7:Cache:=bcb 8 36 7 135278864 77 0xc08e80005c00080284bfff80007bf9e80504bf9680d0dbf8f08d93bf8f01592bf8e88d1bbf8e8840bbf8e81519bf8e80c08bf8e80005bf8790680bf878139cbf871060dbf8708e1bbf8080284bf7f90287bf7f8fa00bf7f88a98bf7f88285bf7f88206bf7f81293bf7f80a0cbf7f80281bf7f800077f870805f7f8700861429e80520428e8002340a680526409e8854b409e80d48409688427409680920409680024408e8f817408e88041408e80023408e790213fa6805083f9e885243f9e80d243f9e805083f9708dd13f96905233f9688d413f96885103f968840b3f96815373f9680c0a3f96805053f96800053f8f106153f8f08e363f8f089de3f8f011da3f8e9040a3f8e88c103f8e800043f8e799263f87902893f8788aab3f87812a30b80002850b7f000010b7ef8802078000285077f00001077ef8802058000285038000285037f00001037ef88020180002850001002a6000000027
def tc9_8:Cache:=bcb 8 37 6 541073685 77 0x13f0b8014b8f8020002c04000002e000000016ff0b8014b7f83c20ac3fc1e01571fe0080016bf8f801445fc3bff62afc3e005017e1700a8ebf077c74b508020002a83feffb0541ff785869f40800044f9ffff63a7c02000010a000001682000000b4085c00a5a041e10551020f00ab081004000b4080000059fe3e00510ff0effd8a7f40800043f9ffff639fc3e00510fe1700a987f07c45973f83e04cb1fc1e11578fe0f0828a7f07840cb3f83c04ae9fc1e01324fe0f002827f077fec53f82041001fc1002280fe07903a67f03c45e43f81e03cc9fc0f00e20fe01000087f00080073f8003de01fc001106cfe000800a7f0003fc63f800040d1fc0000f30fe00000027effffec72005c00a58fe3e005807f0effdc63f0f801601f85c20af0fc2e015747e0f081b83f07803611f83be3ad08001000143e81000081f3fffec70f8040000008000002c011700296000b8014b0003c20aa8001e0155000008001600000000b
def tc9_6:Cache:=.nd 539230490 4 tc9_7 tc9_8
def tc9_2:Cache:=.nd 135275264 32 tc9_3 tc9_6
def tc9_11:Cache:=bcb 8 42 8 2147492117 77 0x3800fff1b19e000b8094fb8001f11797e0007c0d8ef8001f01321e000780d5438001e02320e000404a0fb800101178be000400c97f8001000f37e0003c49dff8000f00b4be00004080c78000100f2be000000c0cb8000001f41e0000002cf0600000000b1200040001447ffeffb0111fffbc2c10410000000b1020000002c4002e0050b1000784145c4001e015201000040002c2800100000080004000001023e00504040877fec141003e005000400b80541c1001df1d100240040001408ffeffb01023ffbc2c0c08102000040203fffec1c08002000000060000002c0102e0050b004078414500101e015180040040002c010000000b0008f8014100021dffb0500040800010000ffffb070000f8014100002e0150c00007c458580001f02617000078454740001e1050500007840c2c0001e0252100007804c240001e00501000077fec140001020800000040088800000f2071200003c45c8c0000f01e1900003c03820000020000400000080018000001ef000000004406800000100050000003fc18000000201a00000003c300000000001
def tc9_12:Cache:=bcb 8 44 8 17314099492 77 0x80800f1012b8000fffec2780001e1063a80000f1f81680000f00f5180000e1f40f800000101418000000f0087ffffffec077f80fffec257f801e1f8787f801e117767f801e0f4427f801d116ac7f800f2094c7f800f1f8737f800f113997f800f0f02b7f800e0ec547f800e01f6a7f800dffc4b7f800dfec2d7f80001014a7f80000f0267f7ffffec257f7fff0ec497f7ffeffc3c477fff1f106437fff1f107417fff1f10740821d1dc1740802d1f62340801e0ff5e40800f1f1094000ff1dc2040001e1f60e40000f0ff5840000e0fe114000001f1213f821d1dc173f80ff1dc203f80ff0dc1b3f801e207743f801d206aa3f800f2f9333f800e1ff793f800e10fa93f800e0ec543f80001f1353f80001e00c3f7fff2f1443f7fff2e00d3f7fff1dc203f7fff0ec493f7fff0dc1b07801d00409077fff0111a077fff0000c03801d00409037fff0111a037fff0000c01801d00408017fff01113017fff0000c00821cf0c2100802d0163700802d0040a00801e1083600801d1041000801cf1e2600800f011230000fef0c2400001e0163100000f1083e00000e104120000000113600000000012
def tc9_10:Cache:=.nd 17182097456 27 tc9_11 tc9_12
def tc9_14:Cache:=bcb 8 47 7 51808178483 77 0x7a77ff07f101f4effe0fdd0fa7e3fc1fc42ecfe7f87f882d9fcfeffee81b3f9fdfeed0567e5fc1fc42ecfc803bf9c5d9f8fffffc0cb3f1fff0e72367e3ffdfee42cfc7fc43a8659f8ff0ff10bb3f1fe0fe216e8e5fc1fc42dcfebf87f882b9fd7effee8173fafdfeed04e7e6fc1fc42dcfcc03bf9c5b9f97ff8739173f2ffeff720e7e5fc3fc42dcfcbf83f885a9fbff0ff10553effffff818a7dffe21d4314fbff87f88599fbff0ff10533f0fe0fe21667dffffff030cfbfffbf9c599f7ff88750c33effe1fe21667dffc1fc42c8fdff87f88291f7fffffc0c23efff10ea1847dffc3fc42c4fdff87f88289f7fffffc0c13efff10ea1827dffc3fc42c3fbffbff75687f7ff07eea40c0000f0e72017effc41c4382fc0384334d85f800007c370befff11ea2217dffc41c4402fbff84334d81fbff0ff10503effffff81807dffe21d4300fbff87f885803c0707ee8700700e0fdd0e00dffc21e46801bff8438430037ff07ee8700380e0fdd0e00601c1fba1c00bff843c8d8017ff087086002ffe0fdd0e00301c1fba1c0040383f7438007ff80f48d000ffe10f230001ffc21c218003ff83f743800000787bc1000000f0e516000001dfba1400000007a4a80000000005a
def tc9_15:Cache:=bcb 8 46 6 1103806603573 77 0x3fc0003ffc0dff0000f1072bfc0003bfaceff00001ff0cffc00007f7d2ff000000ef77fc0000037c8ff00000010c3fbfffffffd6c001ffffe02e0207ffff80b800a000fe0160027ffbf6c18009ffeeeb0e000bffff80b800202dfe52e00080783954800201dff5620008003f80b0c080fffdb1c30003fff6c70c000000f06c300000037c60bffffffdb1c20000007807040001dff3241000000001a03ffffffef3002ffffff80b0088000fe014021fffbf6c10087ffeeeb100203ffff80b008002dfe52c02000783957008001dff5800200003f80b0048000fe0000100003f8000028000fe0000080003f800001023dfe5100040877f6c5001003dfe50000400b7fd47001001defd400020407f80400080fffdb1c0020007f800000023dfe5100000877f6c50000101fe01000003fff6c7000003dfe51000000b7fd4c000001f0f65c000007c0197000001e0f57800000783945000001e0e32c00000780161000001dff3240000077f941000001dfdb1400000407a0000000100027c000003c79d3000000f0f78c000003bff99000000efee200000007f80400000001e01c000000073c000000000f06c0000000380500000000df180000000001a
def tc9_13:Cache:=.nd 1103806603556 12 tc9_14 tc9_15
def tc9_9:Cache:=.nd 51808174352 4 tc9_10 tc9_13
def tc9_1:Cache:=.nd 2147492112 7 tc9_2 tc9_9
def tc9_19:Cache:=bcb 8 44 9 2199023329816 77 0x80041bc301b80041bc101b80003be443e80001e0289a80001de664f80001de202980001be645080001be402080000004a638000000289d7fffffe5e6c7fffffe18377ffffe048847fffe1e3a407fffe1e182b7fffdfe5a3c7fffdfe38417fffdfc302017ffdfe1a1610ffe1e1a0410ffe1df800101fdfe1a1110001de462110000002a0f0fffffe3e170fffe1e1a0a0fffe1df8010bffdfe1a1608ffe1e1a0408ffe1df800080fdfe1a1108001de461c08000002a0f07ffffe3e1707ffe1e1a0a07ffe1df80104ffe1e1a0404ffe1df8000407dfe1a1104001de461404000002a0903ffffe3e1303ffe1e1a0903ffe1df8010101e3e1a400101e3df8120101dfe101d0101dfc300c01000202a210100002080000ffe3e1a1c00ffe3df800002fdfe1a0c001fdfe1a0c0017dfe1a0c000fdfe1a0c000c1e0080a000bffe1a0d0007dfe1a0c00061e0001c000200000120001e3e1a330001e3df8120001dfc300c00003de463a00002004f0300002002a7200001e2081700001e0469e00001e0080a00001e0001c00001de663f00000202a63000001e3e7000000022a5d0000002082300000000012
def tc9_20:Cache:=bcb 8 49 8 2216337346624 77 0x1fbf90011d50efdfc6008ea877efe20047543bf7f0c223aa1ffbf84011d50efdfc1900710e7efe0c4074037f7f06201c01dfbf81110e222fdfc0818ea9e7efe0404b0033f7f02023a033fbf81011c007fdfc0808700a7efe00c07ac13f7f00403f60dfbf80200e21cfdfc00916ea3fefe004879e8bf7f00227ba2ffbf80111f7a0fdfc0088ea87fefe00443888bf7f00207b86bfbf80031d53cfdfc0009ea9c7efe0004f1037f7f00025a86dfbf80012c00cfdfc0008faaf7efe000479147f7f00023a033fbf80011c007be7d00087288c03e007c3a02601f00203d84900f80010f51d807c000872063f5e000439459fa000041ca08fd000020d4007e7c01007d90bf3e00447b43df9f00221ee2cfcf80020e50a7e7c00106a00aefe800439430f7f60021ca1807f80100e04e03fc00087025001e007c3a02400f00203d84800780010f51e003c00087206000e007c3a02400700203d84a00380010f51e001c000872060006007c3a02000300203d83800180010f516000c000872060002087bfc084001005e1f46e000802f0e80a00040100f61f0002007c7a040001003e0044c00080110f52d00000807f815800000803e89000000401d02400000111ec3e00000080f409000000083d51400000041c82400000000000a
def tc9_18:Cache:=.nd 2216209547296 27 tc9_19 tc9_20
def tc9_22:Cache:=bcb 8 49 8 4398180745749 77 0x1fff800e1189afffc007083d57ffe003808b67fff001bffebffff800cefb2ffffbfff808307ffdfffbffd3bffefffddf66f80f9ffe00011847bfff08003c05dfff80005201ffffe0000100f800e10800807bfff80002affe7ff800038fff5ffc0001c18000fdfeb1b0bfc07eff58d85fdfff7fac6c17f0019ff6900bf7ffdffb38043bfff08003020dfff84001c102fffc2000e080821c0eb1704040160829182020074039881010037fd600080800e10009040007f075900200007441438100001c01cb8080000d00d1103fffff8801981fffffc3bc000fffffa1d60007f861bfeb1803fc07f0759001fe0074459d00ff003840aa207f801c0eb1703fc0071041d81fe0034439e40fefffe2007c07f7fff0ef1b03fbfff1002201fdfff87bc340fefffc1d64000b7ffe00014003ffff80000001e3ff80004400f001c210000077fff00005002bfff0000a800ffffc000000070ffc00022003800e10800001bfff800028007fffc0000000307fc00024001800e10800000bfff8000280040033fec540020019e162e000802d01604000400e78f0a00000437c34880000200000a800000fe0eb0c000007effd90800003f7fac1c00001fbe163c000001e016170000007884168000003c049e0000001be3c3a000000000030
def tc9_23:Cache:=bcb 8 50 8 6597069902395 77 0x20ffffffef00c83ffffc3f88420ffffe1eda0d80ffff837941a0087fe1eda008011ff87b68020027fe1eda008002038bb682e00080e0fc50780020383b542e00080e0de5098001ffffbbc0e0007fe2eda058000038bb682e00000e0fc50780000383b542a00000e0de5067fffffffc0015ffffff10e20a7fffffc3bf039fffffe2eda0b7fffff83f6435fffffe0fc5077fffff83ba439fffffe0ed50a40420383b542101000e0ed508403fffc03844d00fffe0fea1c403fff83f641900fffe0ed50801ffffbff556007fffe10d93f01ffff83f555c04000e0ee54a00ffffbfb953c03fffe0ee54a00220383b542000800e0ed508001fffc038448007ffe0fea1b001fff83f6418007ffe0ed50800120383b542000400e0ed508000fffc03844c003ffe0fea1c000fff83f6418003ffe0ed508000a0383b542000200e0ed5080007ffc038434001ffe0fea190007ff83f6418001ffe0ed5080004003bfbd04001000efdd0b0004003bb541400100000e11d0003ffffbe250000fffeed5040003ffc3fa8f4000fff0fd92d000217bfb541800080e1ed53c0001fffffbcb40007ff10e11e0001ffc3be1b00007fefed5060001ff87fa9ac0007fe1fd9120001ff87b54280007fdffe52300001bbfb54bc00000e1ed53700000000386700000000000b2
def tc9_21:Cache:=.nd 6597069902360 77 tc9_22 tc9_23
def tc9_17:Cache:=.nd 4398071685653 14 tc9_18 tc9_21
def tc9_26:Cache:=bcb 8 52 7 9900033847573 77 0xb7f8000080006b7f7c08080018b7f7c07f8758ab7f7c07f7fd8fb7f7c07f7858bb7f7c00f01305b7f7c0079040ab7f7c0078110ab7f7c00080018b7f7bfff87f82b7f7bfff87780b7f7bfff8758ab7f7bfff80786b7f7bfff7fd8f97f7bfff8778b77f800000000977f7fffeffd8377f7c00f00b0c77f7c0078841577f7c0000001567f7bfff7fd935837bfff8758c4817bfff7858d47f8000000808400000000000038f800000000738f7c00f00b0c38f7c0078841138f7c0000001337fc00000000037fa00000000037f900000000037f8c0078840037f800808001237f8007f7fd8f37f8007f7858e37f8000f00a8337f800008000637f7c0808001237f7c07f7fd8f37f7c07f7858b37f7c00f0130537f7c0079040a37f7c0078110a37f7c0008001237f7bfff87f8237f7bfff8758a37f7bfff8078637f7bfff7fd8f27f7c186ffdb027f7c007103c727f7c006ffdb027f7bfff87f9b27f7bfff7fdad1fffbfff880051838007f8759b1837c07f8759b1837bfff8759b17fbbfff8800517f9bfff8800517f8bfff8800517f840168829017f8400f0071417f840078800617f8000f0828c17f800078071317f800070068617f800000802017f7ffff07d8c17f7ffff0758017f7ffff0058d17f7c00f08b3917f7c0079041917f7c000080160817c07f785880817bfff785880000000000000
def tc9_27:Cache:=bcb 8 51 5 35184507363360 77 0x4407f8000000c880fefc004557101fdf8008212203fbf000006440007e0220a687ffefc4083530fffdf8808b921fffbf01105743fff7e021e828603f7c003d5705ffef8007aae08005f010f53c1000bdfe1e02820017bfc000903fff78007aae07ffdf2e0fa5c0fffbe3e216c81fff7c787ea303ffef8f0854207ffdf101fd8c0fffbe021eb3801fefc007815001fdf800002a0007bf101fd0400077e203fa080006fc407f4100009f8787822000040020f5c4000080003c0a8000100003c1d000020000003200003f1f10a1c00007e041ea67ffff083c3c10ffffe00107ae1ffffc0001e053ffff80001e0e7ffff00000014ffffdf8f905a1ffffbf1f11b2bffff7e205faa7fffefc4045d4ffffdf8797e19ffffbf0f20c43ffff7e041eb87fffefc00bd50ffffdf8017201ffffbf0020563ffff7e003ea07fffefc007d04ffffdf800f201ffffbf001e053ffff7e0022a87fffefc004108ffffdf8007838ffffff010f541fffffdfe1e033fffdfc7c42d87fffbf880fed8ffff7f010f5d0bffefe001e13101fdfc007818101fc00000034203f7f00000683ffffe0220a802ffe7c003d5601ffff8087a9803ff7f1f10b6007fefe203fb100ffdfc043d64001fbf800002c00037f101fd000002fe203fa00000000083d70000000000f028000000000f07800000000000e
def tc9_25:Cache:=.nd 35184506442026 3 tc9_26 tc9_27
def tc9_29:Cache:=bcb 8 52 6 74766857810453 77 0xf017efffbc3d2f017efffb82c9f00a0ffffc000f009effffc001f0090ffffc000f008effffc001f0088ffffc000f0086ffffc001f008308f3c144f00830873bec5f008300f3c140f008300b3c547f00830073874ff00810403c014f008103fbbeccf00810003c005f0080fff7bec1f007f08f3c144f007f0873bec5f007f0403c014f007f03fbbeccf007f00f3c144f007f00b3c54bf007f0078059df007f0077c998f007f0074055bf007f00740145f007f007400cbf007f0073c95bf007f0073c4c8f007f0073c141f007f0073bec5f007f00738340f007f007382c5f007f003c4209f007f003bc8a9f007f003841d9f007f003805e3f007f0037c799f007f0037c387f007f0037becdf007f0003c014f007efffc400bf007efffc3bc0f007efffc041df007efffc0005f007efffbffcbf007efffbc816f007efffbc3d2f007efffbc002f007efffbbeccf007efffb82c9afffffffbc00c7fffffffc00127fffffffbfbd077ffffffbc41077ffffffbbfc2720007ffbc00b70ffffffbc00b70001ffffc00870001fff7bec370001fff782c67000000b3c14b700000077c58c7000000740151700000073c55070000003c02166ffffffffc01a0800203fbbed30800003fbbed207ffffffc041107ffffffbffcf07ffffffbbed2020007ffc0010001fffffbfacc00002000000140000000000012
def tc9_30:Cache:=bcb 8 53 6 140763258229292 77 0x17ff00ffc3ba4c87f807fe1fd2b43fc03ff0fd8420fe01ff877ca503f40ffc3ba4b80f80bfe1dd25bffc0bff1ee925ffe05ff7f7204fff02ffbf7d047ff80803dddc5bffc0400feff45ffe020077f72afff01003bbf987ff808001fe2b3ffc03ff1ee96cffe000007f8843ff01ffc7ba431ff800001fe210bfbffff0fe91c5fdffff87ec0a1ff01ffc7ba420ff800001fe2105fc080f0ee4542fe0017ff721a17f0003c3b9140bf8000001e0c85fbffffff07642fdffffff721a17effffc3fe680bf7fffe1fd0e05fbffff0ee45027e7fff87f4ae1010203c3f5070808001e1fa838403ffff10e938201ffff886c0a100ffffc3f50707f810001dee183fc07ff1fe9481fe00000878880feffffc7fa5905f9fffe1df2a82000020edf414100000786fa1c08000003bbf0804000001dbe82820000000000900ffffff8784b807fffffc3be1203fffffe1be8701fc07ff1ef9340fe03ff8f740007f00003fc3d903f800002002981fc00000ff0200fe00000785b607effffc7be5a03f7fffe3dd03817d01ff0ee92c07ebfff87749603f41ffc7ba4701fa0ffdfdc8080fd07fefdf40c07e8000f7771603f40003bfb9801fa0001ddfd000fcffff1ee94c0040000007832001ffffffb90d000ffffe1ff2e8007ffff0fe82c003ffff877218000ffffc43a4b0007fffe1fa8280000000eefc20000000076fa0a0000000000023
def tc9_28:Cache:=.nd 140763258167605 22 tc9_29 tc9_30
def tc9_24:Cache:=.nd 73117623918885 14 tc9_25 tc9_28
def tc9_16:Cache:=.nd 8864946729237 7 tc9_17 tc9_24
def tc9_0:Cache:=.nd 2199023329607 61 tc9_1 tc9_16
def tieCache9:=tc9_0
end A146126Cert
namespace A146126Cert
private def tv7_1:tc7_1.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=by decide +kernel
private def tv7_2:tc7_2.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=by decide +kernel
private def tv7_0:tc7_0.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=by
  exact Cache.ZI (by decide +kernel) tv7_1 tv7_2
private def V4:tieCache7.check (fun key => YS 7 5 key table7 trans7 cache7 bottom7)=true:=tv7_0
private def tv8_3:tc8_3.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_4:tc8_4.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_2:tc8_2.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_3 tv8_4
private def tv8_6:tc8_6.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_7:tc8_7.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_5:tc8_5.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_6 tv8_7
private def tv8_1:tc8_1.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_2 tv8_5
private def tv8_10:tc8_10.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_11:tc8_11.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_9:tc8_9.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_10 tv8_11
private def tv8_13:tc8_13.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_14:tc8_14.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by decide +kernel
private def tv8_12:tc8_12.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_13 tv8_14
private def tv8_8:tc8_8.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_9 tv8_12
private def tv8_0:tc8_0.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=by
  exact Cache.ZI (by decide +kernel) tv8_1 tv8_8
private def V5:tieCache8.check (fun key => YS 8 6 key table8 trans8 cache8 bottom8)=true:=tv8_0
private def tv9_4:tc9_4.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_5:tc9_5.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_3:tc9_3.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_4 tv9_5
private def tv9_7:tc9_7.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_8:tc9_8.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_6:tc9_6.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_7 tv9_8
private def tv9_2:tc9_2.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_3 tv9_6
private def tv9_11:tc9_11.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_12:tc9_12.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_10:tc9_10.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_11 tv9_12
private def tv9_14:tc9_14.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_15:tc9_15.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_13:tc9_13.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_14 tv9_15
private def tv9_9:tc9_9.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_10 tv9_13
private def tv9_1:tc9_1.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_2 tv9_9
private def tv9_19:tc9_19.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_20:tc9_20.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_18:tc9_18.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_19 tv9_20
private def tv9_22:tc9_22.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_23:tc9_23.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_21:tc9_21.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_22 tv9_23
private def tv9_17:tc9_17.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_18 tv9_21
private def tv9_26:tc9_26.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_27:tc9_27.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_25:tc9_25.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_26 tv9_27
private def tv9_29:tc9_29.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_30:tc9_30.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by decide +kernel
private def tv9_28:tc9_28.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_29 tv9_30
private def tv9_24:tc9_24.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_25 tv9_28
private def tv9_16:tc9_16.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_17 tv9_24
private def tv9_0:tc9_0.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=by
  exact Cache.ZI (by decide +kernel) tv9_1 tv9_16
private def V6:tieCache9.check (fun key => YS 9 7 key table9 trans9 cache9 bottom9)=true:=tv9_0
end A146126Cert
-- Each numerical interval is independently checked by the Lean kernel.
namespace A146126Cert
abbrev q7:=prefixRun (Xb 5 (fun b => Yx 7 5 b table7 trans7 cache7 bottom7 tieCache7))
abbrev r7:=Vh (Xb 5 (fun b => Yx 7 5 b table7 trans7 cache7 bottom7 tieCache7))
private theorem a7 (ps:List ℕ) (hp:ps.length < 4):q7 ps =
    r7 ps (Vk ps) (Vb 5 (Vf ps) ps (25-(4-ps.length))-Vk ps) :=
  Vj 5 (Xb 5 (fun b => Yx 7 5 b table7 trans7 cache7 bottom7 tieCache7)) (by intros; apply Xd) ps hp
private def c1:r7 [] 0 1=13952:=by decide +kernel
private def c2:r7 [] 1 1=12436:=by decide +kernel
private def c3:r7 [] 2 19=16813:=by decide +kernel
theorem count7:q7 []=43201:=
  (a7 [] (by decide)).trans ((rangeJoin c1 (rangeJoin c2 c3)).trans (by decide +kernel))
abbrev q8:=prefixRun (Xb 6 (fun b => Yx 8 6 b table8 trans8 cache8 bottom8 tieCache8))
abbrev r8:=Vh (Xb 6 (fun b => Yx 8 6 b table8 trans8 cache8 bottom8 tieCache8))
private theorem a8 (ps:List ℕ) (hp:ps.length < 4):q8 ps =
    r8 ps (Vk ps) (Vb 6 (Vf ps) ps (36-(4-ps.length))-Vk ps) :=
  Vj 6 (Xb 6 (fun b => Yx 8 6 b table8 trans8 cache8 bottom8 tieCache8)) (by intros; apply Xd) ps hp
private def c6:r8 [1,0] 2 14=16980:=by decide +kernel
private def c7:r8 [1,0] 16 18=1612:=by decide +kernel
private def c5:q8 [1,0]=18592:=
  (a8 [1,0] (by decide)).trans ((rangeJoin c6 c7).trans (by decide +kernel))
private def c8:r8 [0] 2 5=14574:=by decide +kernel
private def c4:q8 [0]=33166:=
  (a8 [0] (by decide)).trans ((rangeJoin (Vp c5) c8).trans (by decide +kernel))
private def c10:r8 [1] 2 5=17890:=by decide +kernel
private def c11:r8 [1] 7 1=13114:=by decide +kernel
private def c9:q8 [1]=31004:=
  (a8 [1] (by decide)).trans ((rangeJoin c10 c11).trans (by decide +kernel))
private def c12:r8 [] 2 1=21194:=by decide +kernel
private def c13:r8 [] 3 1=17522:=by decide +kernel
private def c14:r8 [] 4 1=12902:=by decide +kernel
private def c15:r8 [] 5 4=6784:=by decide +kernel
private def c16:r8 [] 9 23=2492:=by decide +kernel
theorem count8:q8 []=125064:=
  (a8 [] (by decide)).trans ((rangeJoin (Vp c4) (rangeJoin (Vp c9) (rangeJoin c12 (rangeJoin c13 (rangeJoin c14 (rangeJoin c15 c16)))))).trans (by decide +kernel))
abbrev q9:=prefixRun (Xb 7 (fun b => Yx 9 7 b table9 trans9 cache9 bottom9 tieCache9))
abbrev r9:=Vh (Xb 7 (fun b => Yx 9 7 b table9 trans9 cache9 bottom9 tieCache9))
private theorem a9 (ps:List ℕ) (hp:ps.length < 4):q9 ps =
    r9 ps (Vk ps) (Vb 7 (Vf ps) ps (49-(4-ps.length))-Vk ps) :=
  Vj 7 (Xb 7 (fun b => Yx 9 7 b table9 trans9 cache9 bottom9 tieCache9)) (by intros; apply Xd) ps hp
private def c19:r9 [1,0] 2 5=19234:=by decide +kernel
private def c20:r9 [1,0] 7 13=13428:=by decide +kernel
private def c21:r9 [1,0] 20 27=3310:=by decide +kernel
private def c18:q9 [1,0]=35972:=
  (a9 [1,0] (by decide)).trans ((rangeJoin c19 (rangeJoin c20 c21)).trans (by decide +kernel))
private def c22:r9 [0] 2 5=15432:=by decide +kernel
private def c24:r9 [7,0] 8 19=12202:=by decide +kernel
private def c25:r9 [7,0] 27 20=1684:=by decide +kernel
private def c23:q9 [7,0]=13886:=
  (a9 [7,0] (by decide)).trans ((rangeJoin c24 c25).trans (by decide +kernel))
private def c17:q9 [0]=65290:=
  (a9 [0] (by decide)).trans ((rangeJoin (Vp c18) (rangeJoin c22 (Vp c23))).trans (by decide +kernel))
private def c28:r9 [2,1] 3 17=18152:=by decide +kernel
private def c29:r9 [2,1] 20 27=5054:=by decide +kernel
private def c27:q9 [2,1]=23206:=
  (a9 [2,1] (by decide)).trans ((rangeJoin c28 c29).trans (by decide +kernel))
private def c30:r9 [1] 3 5=12074:=by decide +kernel
private def c32:r9 [8,1] 9 22=23470:=by decide +kernel
private def c33:r9 [8,1] 31 16=3696:=by decide +kernel
private def c31:q9 [8,1]=27166:=
  (a9 [8,1] (by decide)).trans ((rangeJoin c32 c33).trans (by decide +kernel))
private def c26:q9 [1]=62446:=
  (a9 [1] (by decide)).trans ((rangeJoin (Vp c27) (rangeJoin c30 (Vp c31))).trans (by decide +kernel))
private def c35:r9 [2] 3 5=28635:=by decide +kernel
private def c36:r9 [2] 8 2=15762:=by decide +kernel
private def c34:q9 [2]=44397:=
  (a9 [2] (by decide)).trans ((rangeJoin c35 c36).trans (by decide +kernel))
private def c38:r9 [3] 4 6=27543:=by decide +kernel
private def c39:r9 [3] 10 1=11375:=by decide +kernel
private def c37:q9 [3]=38918:=
  (a9 [3] (by decide)).trans ((rangeJoin c38 c39).trans (by decide +kernel))
private def c41:r9 [4] 5 6=22707:=by decide +kernel
private def c42:r9 [4] 11 1=8947:=by decide +kernel
private def c40:q9 [4]=31654:=
  (a9 [4] (by decide)).trans ((rangeJoin c41 c42).trans (by decide +kernel))
private def c43:r9 [] 5 1=24488:=by decide +kernel
private def c45:r9 [6] 7 20=8551:=by decide +kernel
private def c46:r9 [6] 27 19=20:=by decide +kernel
private def c44:q9 [6]=8571:=
  (a9 [6] (by decide)).trans ((rangeJoin c45 c46).trans (by decide +kernel))
private def c47:r9 [] 7 3=5224:=by decide +kernel
private def c48:r9 [] 10 3=6944:=by decide +kernel
private def c49:r9 [] 13 32=2495:=by decide +kernel
theorem count9:q9 []=290427:=
  (a9 [] (by decide)).trans ((rangeJoin (Vp c17) (rangeJoin (Vp c26) (rangeJoin (Vp c34) (rangeJoin (Vp c37) (rangeJoin (Vp c40) (rangeJoin c43 (rangeJoin (Vp c44) (rangeJoin c47 (rangeJoin c48 c49))))))))).trans (by decide +kernel))
end A146126Cert
namespace A146126Cert
private theorem source_count7:OMA.S_oeis_a146126.a 7=43201:=by
  have h:=A146126.source_tieMinFastOrbit 3 (by decide) (by decide)
    table7 data7 trans7 cache7 bottom7 tieCache7 table7_eq data7_eq rfl rfl ZC V4
  exact h.trans count7
private theorem source_count8:OMA.S_oeis_a146126.a 8=125064:=by
  have h:=A146126.source_tieMinFastOrbit 4 (by decide) (by decide)
    table8 data8 trans8 cache8 bottom8 tieCache8 table8_eq data8_eq rfl rfl ZD V5
  exact h.trans count8
private theorem source_count9:OMA.S_oeis_a146126.a 9=290427:=by
  have h:=A146126.source_tieMinFastOrbit 5 (by decide) (by decide)
    table9 data9 trans9 cache9 bottom9 tieCache9 table9_eq data9_eq rfl rfl ZE V6
  exact h.trans count9
end A146126Cert
theorem OMA.solution : OMA.R_oeis_a146126_R1_H1_R1.H1 :=
  ⟨A146126Cert.source_count7, A146126Cert.source_count8, A146126Cert.source_count9⟩
