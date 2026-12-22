import OMAReductions.R_oeis_a146126_R1_H1_R1

-- Step oeis-a146126.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a146126.R1.H1.R1
-- Credit: @circular-reference-101
-- The certificate below is the width-10 part of @galgantar's direct proof in PR #139330,
-- pruned to the declarations needed for a 10 = 583948.
-- H2 := a 10 = 583948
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
def table10:List (List ℕ):=[[0],[1,2,4,8,16,32,64,128],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248]]
def data10:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,64),(128,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,65),(66,67),(68,68),(72,72),(80,112),(96,0),(129,1),(130,3),(132,4),(136,8),(144,16),(160,96),(192,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,64),(69,71),(70,65),(73,73),(74,79),(76,64),(81,113),(82,115),(84,124),(88,96),(97,1),(98,3),(100,4),(104,24),(112,0),(131,0),(133,7),(134,1),(137,9),(138,15),(140,0),(145,17),(146,19),(148,28),(152,0),(161,97),(162,99),(164,100),(168,120),(176,64),(193,1),(194,3),(196,4),(200,8),(208,48),(224,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,64),(75,76),(77,67),(78,65),(83,112),(85,127),(86,121),(89,97),(90,103),(92,96),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0),(135,0),(139,12),(141,3),(142,1),(147,16),(149,31),(150,25),(153,1),(154,7),(156,0),(163,96),(165,103),(166,97),(169,121),(170,127),(172,112),(177,65),(178,67),(180,76),(184,64),(195,0),(197,7),(198,1),(201,9),(202,15),(204,0),(209,49),(210,51),(212,60),(216,32),(225,1),(226,3),(228,4),(232,24),(240,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,64),(87,120),(91,100),(93,99),(94,97),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0),(143,0),(151,24),(155,4),(157,3),(158,1),(167,96),(171,124),(173,115),(174,113),(179,64),(181,79),(182,73),(185,65),(186,71),(188,64),(199,0),(203,12),(205,3),(206,1),(211,48),(213,63),(214,57),(217,33),(218,39),(220,32),(227,0),(229,7),(230,1),(233,25),(234,31),(236,16),(241,1),(242,3),(244,12),(248,0)]]
def bottom10:=Zu 10 8 table10
def c10_3:Cache:=bcb 9 27 4 2097152 203 0x1c2018238401847080208e100063c200087840008f080001e0e0011c1804238300447060008e098003c120087822008f044000e086003c108007820800f040308e080311c100423820018f040021e080023c1000078180447030048e060011c0b0007814010f024011e048001c08c007811000f021001e040311c0803238100447020031e040043c080047810000f01c008e034051c0600a380a008f014000e026003c048007808800f0100c8e020091c0400c7808010f010011e020003c030023805034700a028e014003c0201a38040147008001e00e003c016063802c00f005018e00a003c01018780200c7004001e007011c00c0238010347002028e004011c006063800c047001018e002011c0038238006047000808e000e11c0018238002047000388e000611c0008238000e47000188e000211c0003238000447000078e0000d1c00012380001c7000028e000031c000021800007280800d480801a880001d080004a08000840800108080025008003980a02b300404e600801cc00001940501b280202c5004018980006120080923000164401024860005108020820c001641004208180061020089202009240280988040131005017200802e401000c8010131002006200202c400401880060310008062000c0c40010188001831000206200030c40004188000631000086200008c400009880000b1000006140000024000004400000840000104000020400044050010808002100400e200000830080304040120808004100601820000884000010408002080000408200001000020108000020000802200000400020048000008000800c0130014000002000200280040040330008001000802e00100080010030001806000200c00030180004030000606000080c0000c180001030000186000020c00003180000430000066000008c000009800000b0000006
def c10_4:Cache:=bcb 9 29 6 9470464 202 0x37bf300dbdf9006defc6036f7e201b7bf0c0dbdf8406defc1836f7e081b7bf020dbdf8086defc0236f7e00197bf007c9e18019470400ca17e004d03f002e7ff80173f7c00b9f9e005cfc700267df8028371400c1b7e0334dbf001a6618002310c00118060008be300045e980022f2c00397880248bc3000e5e0008d2f00006977e0608bbf000456080072904001140200089e100044e880022724001138301489c1000e4dfc04c26fe006127e00588ff000446f8002233c001118e00088bf402245f800821fc00b10be000884f0004423800220fc808907e002481f002c4078002201c0010ffe20447ff00123f780161f9c0010fbe10447df00123eb80161f3c1088f9e00247c702223e380081f1a0068f8a00347c401183e1808c1f070010f8301347c1009a3e080021f020660f8100307c001183e0000c1efe0260f7f00307bf60183dfa00c1efcc060f7e40307bf18183df880c1efc3060f7e10307bf06183df820c1efc0860f7e03307bf01183df804c1efc0060d7e002063f00022ff8001177c0008b9e00045c700022e0800116fc004098000044bf0000220000110fc000080000043ff00001f000010f7c00007a000043cf00001e600880f20000878e00003c500021e201880f10044078800043c301021e180010f000c4078002203c000101dfe0010efc0c0877e03043bf01021df80010b06024057f01202bf801011fc00107fe00083bf00041cf80020e3c0010707024038301201c180020e080410704000837f81201bfc0100dfc04806fe004037e01041bf00020bf800804fd004027e402013f00100628001030c040818201040c1000006040010300000817f00040bf601005fa00802fc060817e02040bf008205f8001027c00400fe402007f101003f80080114000808602040410082020800001020008080000403f800201fb00800fcc04007e402003f018201f808100fc020807e000402f001000f8808007c204003e00200050002001808100040208002000000080020000001
def c10_2:Cache:=.nd 9470208 1 c10_3 c10_4
def c10_6:Cache:=bcb 9 36 8 16777408 203 0xbb01f4001bb00f4001bb0074006bb0034006bb0024006bafff4006babff4000ba7ff4000ba1ff4000ba0ff4000ba07f4000ba03f4000ba01f4000ba00f4000ba0074000ba0034000ba0024000b9fff4000b47ff4000b41ff4002b40ff4003b407f4003b403f4003b401f4002b400f4001b3fff4005837ff40008280940108200940118200740118200340027c7ff40007bc0340087b80940117b00940117b00740117b00640037b00340037a80940077a80140027a7ff40007a00940077a00740077a00340017a001400279fff4002740074009740034002737ff400072fff4002729ff4000728ff40007287f40007283f40007281f40007280f4000728094001727ff400072009400172007400171fff400110fff404a0ffff400c09fff408209807400b09403400b091ff4009090ff40090907f40080903f40080901f40090900f400908fff402c088074000088014006084034000084004006081ff4000080ff40000807f40000803f40000801f40000800f400008007420608003410608001400608000400607fff420607fff410607fff400602fff408202807401b02403401b021ff4016020ff401a0207f40190203f40190201f401a0200f401601fff403c01c0b401601bff430d01bff400d01817400701809421201807400701801420d01801400d017ff4602017ff400201603400701404411201403400701400410e01400400e012ff4017011ffc013011ff40060117f4016010ff8012010ff4006010bf40160107f60120107f40060105f40160103f50120103f40060102f40170101f48120101f40060100f44130100f40060100e400d0100b400d01009420e01007420e01004c00201004410d01003410d01003400201002430e01002400e01001420e01001400e01000410e01000400e01000000e00fffc00e00fffa00e00fff800e00fff700e00fff600e00fff580e00fff500e00fff4c0e00fff480e00fff440e00fff430e00fff420e00fff410e00fff400e009ff4000008ff40000087f40000083f40000081f40000080f4000008074000008014006007ff4000004034000004004006003ff4000002ff4006002034000001ffc006001ff40000017f4006001034000000ff8006000ff4000000bf40060008340000007f60060007f40000005f40060004340000003f50060003f40000002f40060002340000001f48060001f40000001340000000f44060000f4000000074206000074000000034106000034000000014006000004006000000006
def c10_7:Cache:=bcb 9 34 5 212893696 202 0xa2fc800068bf10000a2fc200068bf06002a2fc1000a8bf00002a2cc000028b100000a2c0000028af80000a2bd000028af20000a2bc100068af00000a27c4000289f04001a27c0000680f040059ffc100027ff000009fbc400067ef080009fbc100067ef000019f8c000027e1000009f80000027df800009f7d000027df200009f7c400027df080009f7c100027df00000879c000021df00004843c000021070000083fc000160e700000837c0000202f00000809c0000201f000057ffc00005fef000007f9c00001fdf060017f7c000052bf00004479c0802d1df0200b477c0002d1c710000471c080151c70000046fc400011bf0200546fc000151070200b43fc0802d0ff0000b43bc400050eb02007439c400010e70a007439c200010e703007439c0801d0e700000438c000050e1000014380000050df80001437d000050df20001437c400050df0a007437c2001d0df03007437c0801d0df00007431c080010c70000042fc080010bf00000407c0001100f10001401c4000100708000401c0000100300001400400009000000023ffe00008fff400023ffc80004fff100003ffc20014fff020053ffc00014fcb020013f2408000fc8020003f1e08000fc7420003f1c88000fc70a0013f1c20000fc7030013f1c08004fc7000003f0c08000fc3000003f0408000fc1000003f0008000fc0000003efe08000fbf800003efd08000fbf400003efc88000fbf200003efc28004fbf080013efc0c004fbf020013efc00004a9f00000271c080189bf0200126fc000049a702000269c0000099f02000267c000008e702008237c0800c8df00003232c080048c708000231c0c0048c702001231c000008c3000002304000008c00000022fe000008bf4000022fc800008bf1000122fc0c0048bf0200122fc0000489f00000201c0801c7ff020031ffc0000c7e7100011f9c200087e7000021f8c000047e1000001f80000007df800001f7d000007df200001f7c400047df080021f7c080087df00002077c0001c1170001103fc180440ff0001103dc0001c0ef1000003bc000000e708000038c000000e1000000380000000df80000037d000000df20000037c4001c0df08007037c1801c0df0000700dc0003801f0600e007c0003801700006003c4000000f08000003c0000000710000001c200000030000100040000400000001
def c10_5:Cache:=.nd 212877312 1 c10_6 c10_7
def c10_1:Cache:=.nd 16777344 6 c10_2 c10_5
def c10_10:Cache:=bcb 9 34 5 554713088 203 0x29ff80005a4be0000692780000a47e0001a90f80000a41e000028ff80001a13e0000684780000a0fe0001680f80000a01e000027ff860019ffe000062178001887fe1803a1ff8000e87de000161ef80000877e180161df8000584de0006e11f86010847e0004211b80009845e1002211782008845e0002210f90001843e2000210f86007843e0000610790000841e2000610780001840e0000a1018000284020000a1000000283ff0000a0ffa000183fe400020ff8800083fe1c01a0ff8600683fe1001a0ff8200683fe0001a0578001080fe1801e03f8000780be4000a02f8800180be0000a02790001809e2000a02780002808e0000a0218000280820000a02000002807f0000a01fa0001807e4000601f88002807e1801e01f80007647e0000584f80000611e0000183f8000060be0000182780000607e0000176f800005d9e0000175f800005cfe0000172f800005c9e0000171f840005c7e000011ff8000944be1005511f84015447e0005510f88000443e100190ff8800043fe100190ff80006413e1004d03f8401340fe0004d02f9400740be4000102f8800040be1001d02f80000409e20005023800024086000090208000240800000901fc0002407e8000501f94007407e4001d01f88001407e1001d01f80007403e4000100f84001403e000010038000040060000100080000400000000fffc00003ffe80000fff880003ffe10004fff800013dbe1001cf5f840073d7e0001cf4f900003d3e20000f4f800003d1e20000f43800023d060000cf40800033d000000cf3fc00023cfe80004f3f900053cfe20000f3f800053cbe10004f2f800003c7e10004f1f800013c4e10000f11840003c4210000f10040003c3f10000f0fa40003c3e50004f0f900003c3e10004f0f800003c0e10000f03800003c0610000f01800003c0210000f00800003c0010000f00000003bff10000effc00003bfe90000effa00003bfe50004eff900013bfe10004eff80001083e0001c1df8000604be0004410f8400e043e000140ff9000003fe200080ff8400903fe000240ef8400203be000000df90000037e100080df80002013e000440378800100be5001802f8400c00be0001801f94000007e4000001f8e001007e2000401f84006007e0001800f90001003e2000000f84003003e0000400780001000e000040018000100020000400000001
def c10_11:Cache:=bcb 9 38 6 1077149696 202 0x9460000006517800001945d000006517200001945c400006517080001945c100006517010048945c040006517004008945c00012251700000891cc00001a457000014914c00000a43b00002290e000004643700000890cc00000641f00001c907000004641b000009905c00000a05300000980dc04015603700005580dc000056033000006806c04014e01b000053806c00004e0180100478060040002018000047806000001e017800001805d00000a017200002805c40000a017080002805c10000a017010047805c040002017000047805c00001dfff0100477ffc00011dfff0000077d6c000005d77000002756c000005d5700000174fc000001d370000007174000045c57010002715c000025c3d00000670ec040005c3b0000065d6c00001d73f0000115cec00001d72300000e5c6c00000157700000a556c000039557010007555c00000d53f00000b54ec08000553b01000c54ec00000953800000054dc04001d537000002548c00000151f01000a547c0000015180100005460000001517800000545d000001517200000545c400001517080000545c100001517010000545c00000147300000c516000001d45700002c514c00001943c00000d50ec0000f143701000250dc000039433000006507c0000a141c010007507000000541b800008506d00002541b200009506c40002541b080009506c10002141b010002506c00003131f0100024c7400000121b000003415c04001d05300000640ec04004503900000240e000000103701004e40dc04001503700004940dc00002503301004240cc04000103300004240cc00000901f01001140740c000501d0000c1407400000501c010046407000010101c000000406c04013101b010006406c00011901b0000064060040005018000000405e000005017400001405c800005017100001405c200005017040001405c04010d017010001405c0001090170000023ffc040114fff0000403ffc000000ffb000000356c000040d3f00000734f4000008d3b000007317400001cc5700000330e4000004b3f0000132c8c00001c8370000031cfc000004723000002157000004c54000001514f000001c53b000003149000003451f000003147000000851b010002146c00000845800000110f000000843800000110dc00000441b00000010600000004170000000c7c08004403b01000000e400000803801005000e0000144038000011007c04000001d030008007400030c01d000003007004014401c0000510070000044019000001006004011c018000047006000001c017010042005c040000017000042005c000008000000009
def c10_9:Cache:=.nd 1075840000 0 c10_10 c10_11
def c10_13:Cache:=bcb 9 41 8 3566470144 202 0x2a937f80045548c040011aa45fe0004551eff00006a857f80039541c040011aa0dfe0004d502ff0000aa8080800015403fc0000a9fefe000054ff3f00002a7f8f8000153fc3c0000a9fe0e000054ff0300002a7f808000153fbfc0000a6b5fe0006533f010001e99f7f800594cebfc0006a646020006d322ff000f29907f800054c7bfc000ea635fe00035306ff000a2982808000f4c13fc0002a606fe000453033f000269818f800134c0c3c0009a6060e0004d303030002298180800034c0bfc000c9a46020000cd07010000a6818080003340bfc000199c60200004b3aff0000258f808040d2c7bfc0201963dfe0000cb1aff0000258180804112c0bfc02039605fe0001cb01010000257fbf800012bfcfc000095fe3e00004aff0f0000257f83800012bfc14020195fe0600004aff010180657f80804032bfc04000095fdfe0300cafeff0080657f7f800032b9c04020795cdfe0101cae6ff0000e57180800052b8bfc000290bdfe00004842ff0000241f7f80001209bfc0000903dfe0000473eff0001e3917f8000d090bfc0082844dfe00414222ff000f21057f8007d080bfc000c803dfe00013f1eff00045f118000022f81c0000117a05fe0009aa42ff000415137f8000ea10ffc0007507dfe0000a822ff0000540fff800029d7bfc00124eb5fe0002a742ff0004539f7f8000e9c7bfc00014c89fe0008a628ff000453127f8000c988bfc00064c19fe0003a604ff00005121ff80026889ffc00154447fe0003a20bff000351037f80006880ffc00023c85fe00411e26ff00208f128080036789000001b3c46fe000b1e233f00068f118f80032788c3c00193c460e000d1e230300058f117f80078782bfc003e3c1202000c9e080000064f03bf80026781cfc00173c0e3e000b9e070f0005cf03838002e781c0c00133c0dfe00141e037f00020f019f80012780c7c00093c061e00049e030700024f018180010780bfc000c3bd6fe00039deb3f00024ef58f8001077ac3c00083bd60e00049deb030001cd8f81000226c7bfc0311363dfe00089b030200038d817f8061c6c0bfc000e35fdfe00030a42ff000545137f800262113fc0011107dfe00048828ff000444117f8000c2083fc00010445fe00040206ff000241027f80000017bfc004a0085fe0041003eff000b00137f80104009404001b004800000d8023ff00034011bf8002c008cfc001a00463e000c80230f000640118380034008c0c001600460000090022ff000f000fffa001c007ffc0002003e000086801f000000800f7fa001c007bfc010e003dfe0007000aff000f800480800320020000019000ffe000580077f0004c0039f8002e001c7c0017000e1e000b8007070005c0038180026001c000011000dfe00140003ff40030001800021a000c0000020005fe80060002ff004300017f800180000000001
def c10_14:Cache:=bcb 9 41 8 9288286208 202 0x3a800000105d390000082ca0000000761fc000003b0f000000178400000000c1c800000060e0000000306400000018300000000bfc0020008dfc40100046eee00000036310080007af8000000851fc000001a8f0000000b4400000082a1c800004150e000000f2864000007d430000000c9bb8000008c8e0020004e462010002b140000000b89c8000005c0e0000000a06200000010304000000803800002540000000209ffe0000058ff900000827fc404000dbfe20000049ff08080036ff820000167fc080000d3fe02000065ff00800032ff8020001a7fc008000b3fe00200035ff00000078ff7802000d7fbc0000013fdc0200839fee0100004ff7002000e7fb80001073fdc0000039fe4000007cff180800197f8c000008bfc50100065fe24000026ff110000177f8840000bbfc4100005dfe2040002eff101000137f88040005bfc400000a1fe1004001aff080000027f800401063fc00080031fe00000418ff0000000c7f7c040000bfbe0080021fdf0000002fef20000017f78800000bfbc2000005fde0800002fef02000017f78080000bfbc0200821fde0100002fef00200087f780001043fbc0000021f0c0000014f7f000000e7bf0000001bde0000002deef0000018f7700000027bb00000013dc40000001ee10000014f7000000006fc0040009b7c40200055be0010000edf000000036f50040006b7a4000000dbd00100004d7e00000046bb8040105b5dc000082daee0000016d7600000056b80040105b5c0000082dae00000016d6f80802076b7c04000035be000081dadf000000ed6f20000016b78800000b5bc2000005ade0800002d6f02000016b780c0103b5bc0400005ade0100c0ed6f00802076b7804000035bc000181dade000040ed6f00000076b4800000235a00000015280000000e939000001146380000052300000003917e00000068b9000000b45b8000001221c000012910c0000018880000008243fc040005a1fe000001d0fe808001687f400000743f9000004a1fc40000250fe100001087f040000843f8100004a1fc04000250fe010000e87f004000743f800001621e400002090f10100036878800001243c202000da1e100000350f0400002c878100001a43c040000ca1e010000650f00400034878010001643c0040006a1e001000490f00000078839000000741c0000000a0c80000019060000000277800400113bb80000049dc00000018e72000000c738000000139900000029cc00000004cee0000002670000000331c800000918e00000014c6400000226310000007318000000097c4010001cbe0000000657700c00182bb800018715dc0000038ae0018003657000003102b8000000815bc00000180fe0000002078400000703c004000101e0000000c07200000220380000007019000000700c0000000000e000000c0000000014
def c10_12:Cache:=.nd 9287237632 2 c10_13 c10_14
def c10_8:Cache:=.nd 3566469376 8 c10_9 c10_12
def c10_0:Cache:=.nd 554704896 1 c10_1 c10_8
def cache10:=c10_0
end A146126Cert
namespace A146126Cert
theorem Cache.ZI {f:ℕ→ℕ} {k v:ℕ} {l r:Cache}
    (hv:(f k == v)=true) (hl:l.check f=true) (hr:r.check f=true) :
    (Cache.nd k v l r).check f=true:=by simp only [Cache.check,hv,hl,hr,Bool.and_self]
private def VU:table10=(List.range 6).map (masks 8):=by decide +kernel
private def data10_eq:data10=maskData 8 table10:=by decide +kernel
private def v10_3:c10_3.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_4:c10_4.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_2:c10_2.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_3 v10_4
private def v10_6:c10_6.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_7:c10_7.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_5:c10_5.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_6 v10_7
private def v10_1:c10_1.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_2 v10_5
private def v10_10:c10_10.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_11:c10_11.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_9:c10_9.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_10 v10_11
private def v10_13:c10_13.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_14:c10_14.check (fun key => ckr 10 key bottom10)=true:=by decide +kernel
private def v10_12:c10_12.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_13 v10_14
private def v10_8:c10_8.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_9 v10_12
private def v10_0:c10_0.check (fun key => ckr 10 key bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) v10_1 v10_8
private def Zz:cache10.check (fun key => ckr 10 key bottom10)=true:=v10_0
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
def trans10:=Uk data10
end A146126Cert
namespace A146126Cert
def tc10_4:Cache:=bcb 8 33 10 8240 118 0x3070000070b83a80d83c3d40a41e0fa04e06ff80050043940d8001ca06b0f1e01c9878780ce9383a83f47c3d428a3e0fa135170f40548b83c80e45c1c01921e2d00890f0f00a28783c04b43c1c01821e0000988187287e404380332005a0169001e0190800780aa400380312000001284e0ea0fc1f0f50a20f83e84d05e3f65902f10b1c81717509a0b87e87205c3d01502e10a1581707c0380b83c80e05c1d40682e0e00c81700101c08083e1e03e5f65401f2ec2840f90595607c7f0cb03e3f62501f1e81380f88d8b207c3ec0e03e1f01401f0f30200f879066078be8ff03c5d03601e20a40c0f0fd0ce0787e06b03c3d00d81e1e01440f08d0fa0783e00d03c1e02581e0e00c00f00101a0780002603bfe40381dff0098081f6894040bf4680205da0a0102ec26c081068b004081ce00203f85e8101172400807a08603cfb0ba01e7b81780f2fc3f80797996603cbb05901e4185e00f2033e8078f98d603c7807201e2265180f10314c0787981a03c3c06701e1c01e0030e50fc009728940047d4670023ca090011e40b40088288e0043d0350021ca068010e00cc001f28d0000f50120005ea638002e512000172094000b402d00040a620001f5184000fa0e4000794100003c80d8001e01900008a8a4000410570001e02a8000e50340007006200000025
def tc10_5:Cache:=bcb 8 36 7 6422800 118 0xfe0000030fdfff902efd180050efd1008534fd1000d34fd0888de8fd0810530fd0808d55fd0808513fd080840dfd0801549fd0800c0cfd0800506fd0800007fd0090619fd0088e42fd00889fffd00811f9fd001040cfd0008c13fd0000005fcfff993afcf91028bfcf908ab5fcf9012ab94f18028694f08000194f0788028cf1802868cf0800018cf07880288f18028688f08000188f07880284f18028684f08000184f07880282f18028682f08000182f07880280f18028680f08000180f0788027ef1802867ef0800017ef0788027d72802bf7d71800357d710f82d7d71080697d71008657d71000327d70f90337d00905127d0088d487d008153c7cf91061a7cf908e4d7cf9089f87cf9011ef7cf8904137cf888c177cf8889157cf8799167cf28028e7cf1902ad7cf188ad57cf1882907cf1882097cf1812c87cf180a177cf1802867cf1800097cf09000b7cf08881b7cf0880077cf0800017cf07880218f10028d15080050d150008514150000d1314f18028d14f10028d0d080050d0d00085140d0000d130cf18028d0cf10028d0af10028d09080050d090008514090000d1308f18028d08f10028d05080050d050008514050000d1304f18028d04f10028d04080050d03080050d030008514030000d1302f18028d02f10028d01080050d010008514010000d1300f18028d00f10028d000808515000800d1400080050d00000fc1300000841b00000090e000000030
def tc10_3:Cache:=.nd 6422578 13 tc10_4 tc10_5
def tc10_7:Cache:=bcb 8 39 8 539099664 118 0x382f070801efee1f0008dfbe1e2401bf784000037ef0780006fde0e2004c5bc3e0a0387787c14070af0f8286e0de1f0501c13c3e0a1b8183fc283703000050c605fff1a1dc0bc5e0a1b81787c143700f0f8280dfffff0006bfdc3e00117f83fc683aff07f8500dfe0101b1cbfc01e56377f80006896ff0000406dfdfff2a24bfbffe30157f7ffc001afef9086805fdf1f2727bfbe23f8017f7c44305efef880e15dfdf10131abfbe1e463f7f7c3c4c26fef87198bdfde210509bfbc402a437f7880141afef100203dfde1f2521bfbc3e281b7f787c1406fef0f80044020ff0a0d7ffffe0060ff84002891ff07f8d11bfe000f8137fc0001042ff7ffc48b5fefff1112bfdefe2007603c5e0a0cc0783c000580f070801afee1f00085fbe1e2400bf784000017ef0780002fde0e200345bc3e0a0287787c14050af0f8280a0de1f0501413c3e0a1a81787c14050207f8506a020ff0a0d4040001432807ffc686100f178286a01e1f050d3ffffe000c7fb87c0020ff07f8d079fe0ff0a013fc020362e7f803cac58ff0000d109fe000080d3fbffe543e7f7ffc6024fefff80031fdf210d003fbe3e4e447f7c47f000fef8886081fdf101c203fbe20262c7f7c3c8c6cfef8789841fdf0e330e3fbc420a127f78805474fef1002831fde2004073fbc3e4a307f787c5034fef0f82809fde1f00081fbe2001003f7c3c420816f7f080101defe100202bdfc2004037bf8400802f7f0801003fff00300005fe147e00080029bc000ff8d35800100082f0001fe24580003fc00c8000007811000000005b
def tc10_8:Cache:=bcb 8 39 6 2424320277 118 0x2e1ffe0000dc1ffc0001b81ff800036ffff00006df7fe0000dbe873fec6b7c7f7fd916f82d0153adf05a00a0dbe078459bb7c0f013396f81d11592df03a2066dbe0740969b7c0e809956f81cffb1adf01e41005be03c08a7b7c0717b816f80e2075adf01c22f55be0384399b7c0700f3f6f80e00e26df01be5cedbdffc8008b7bff888416f7ff1001adeffe1fe3dbdffc0821b7bff8079b6f7ff00006deffdff644bdffc000d87c0678588ff80000019feffbff60bfdff7c2c4783ff8001aeffff00035df05a00a6bbe074415c77c0e80aceef800000357f00000002fdff7fec05fbfef8580b07ff000055f7fe0000abe000000048406785868fa1cffb191f05a02a423e074034647c0e78ea6808000001900ffbff60a01ff7c2c33fc7f7fd907f80e00d00feffc1f601fdff7fec03fbfef8d88727ff00034e2ffe00009c3ffc000d384168029a7081d10560e103a02ae9c2000000d383ff8001a703ff00004dfffe00009beffc000137d0e7fd8c6f8feffb20df05a02a71be0b4014137c0f08b366f81e02670df03a22b21be07440cd37c0e812d26f81d01328df039ff631be03c820037c078114e6f80e2f700df01c40eb1be03845ea37c07087326f80e01e7cdf01c01c49be037cb9d37bff900106f7ff11080deffe20031bdffc3fc737bff810426f7ff00f34deffe00009bdffbfec827c168029a3f800000187effbff608fdff7c2c417fff8001a2fbff000345f05a00a68be074415d17c0e80ac42f8000003420019e16183e873fec607c1680a900f81d00d181f039e3a68000000006
def tc10_6:Cache:=.nd 2424312080 1 tc10_7 tc10_8
def tc10_2:Cache:=.nd 539099424 85 tc10_3 tc10_6
def tc10_11:Cache:=bcb 8 45 8 8623501589 118 0x3c3c01e40017e0e0ff1eb2df0700f10289783803c439e3c1c01c21a2be0e0002002df06fff0fd85f7f88747ac8bbfc1fe3d65bdfe0ff0eb26eff016902a6f7f807885aa3bfc03a42bffdfe01d0fb51eff00e87591f7f803cc212bbfc01c41d67dfe00e11efaeff00707db977f80008012bbfc0003de1ddfdfff30068efefff9778977f7ffc7acb7bfbffe1f6c9dfdfff0eb267ff00e81294bff807404c29ffc01c22e54ffdfff020217fefff80786bbf8074094a5dfc03a02614efe00e1172a77efff81010bbf7ffc03c35cfc03a04a48e7e01d0130a73f00708b95b9f7ffc08085cfbffe01e1ae3e01d0251f71f00e80984b8f803845c81c7bffe04030e3dfff00f0d70f016812a4b8780b404c31c3c03c22e84e1e01cf2d3a70f00781015b838078094f1c1c01e22e9ae0e00df2d1670700001024383800003c5dbfc05a04aacdfe01e117cb6ff00f01b2cb7f807804ca1bfc03a06afadfe01d00b4b6ff00e78d9337f8073c2c99bfc01e250b0dfe00f117bd6ff0078194837f803c03d0dbfc01c42ffcdfe00e00b676ff00001023b7f800003cd5bfbffe060a4dfdfff00b556fefff78d9285f7ffc0003427bffe0000211e00cf0b04087000000030437ff7fec0421bffbe16080fffff0000d07f7ff8000683f80b4014341fc03a20a380fe01d0152707f0000000682f7ffc0000411c0000000008dffdffb00046ffef858001ffffc000040fcffe0000207e00000000027000000000137ff7fec0009bffbe160003ffff0000101f1ff8000080f800000000040019e160601e21cffb0600f01680a8400780740341803c039e3a2601000000006007ffeffd80803fff7c2c0c01c1fdff61000e00e00d00006fff07d800037ff7fec0001bffbe3608000fff0000d0000168028680000744146000003a02a3a0000000000d
def tc10_12:Cache:=bcb 8 50 9 137976021786 118 0xefeffe8efd836bfdffa5bf606aff7fe86fb006bfbffe1c220eafefff0f8183abfbffc3c1a19afeffe96fd835bfdffa5bf6066ff7fe86fb005bfbffe1c220e6fefff0f81839bfbffa5bf60d6feffe8efd8353fdffa5bf6064ff7fe86fb0053fbffe1c220e4fefff0f818393fbffc3c1a194feffe96fd834bfdffa5bf6062ff7fe86fb004bfbffe1c220e2fefff0f81838bfbffa5bf60d2feffe8efd8349fbffdfbec3027efff06fb0f09fbffa3bec3120effe8f7d81881bffa3df606202ffe8f7d818803ffa3df6061fffffff8004c7fdffa5df6101ff7fe877b01c7fdffa1dcc001ff0068f730987fbffe1e224a1fefff7f7308c7fbffc4006141fefff0f8692c7fbffc21e42f1feffe977d8487fbffa3dcc260ff7fe96fd8183fdffa1bec010fefff87088383fbffc3e060e0feffe96fd8343fbffa3bf60d08f8068efb02023c01a3bec0808efff7efb01823bffa3e162008effe8f7d01c23bffa3bec080878068efb02021c01a3bec08086fff7efb01821bffa3e1620086ffe8f7d01c21bffa3bec080838068efb02020c01a3bec08082fff7efb01820bffa3e1621082ffe8f7d01c20bffa3bec080818068efb02020401a3bec08080fff7efb018203ffa3e161d080ffe8f7d01c203ffa3bec0807ffffff7f0341ffffffbec0707ffff88010641ffffe1c327907ffff7efb0141ffffc3e163507f80696fb0d41fdffe1e204807f7ff10010681fdffc3c326f07f7ff07ff04c1fdffa5e165507f7fe977d0241fdffa5bec0907f7fe878306c1fc01a5bec3307effffefb0c81fbffe2004a107efff8790aac1fbffe1dfc4e07efff7f9040c1fbffdfdec5107efff7f0312c1fbffdfbec3007efff10099a01fbffc40049b07efff0f8eb801fbffc3df43307efff08812e81fbffc1dec7207efff0714a8c1fbffc1c0c6707efff06fb0f01fbffa5e166707effe977d0b41fbffa5bec3307effe8f7b1901fbffa3c0c5500effe8ffd82001bffa3ff608002ffe8ffd824003ffa3ff60900000f7ff3088000000000030
def tc10_10:Cache:=.nd 137975960099 127 tc10_11 tc10_12
def tc10_14:Cache:=bcb 8 49 6 2199023329821 118 0x309ffff7f8c4384ffffbfc1cdc0dfffdfdf06e067ffefef807031fff7f7c038187fff780c4c0c1ffe1df036060ffeeef3070307ff77018981807fbfbe0dc0c0003bdfa6e060000dffd730300006f86cf817fffc3be0dc0afffdfdf00e050fff0ef8030287ff7779818143ffbb80c0c0a01fdfdf00e04ffff0ef803025fff7f7c038123ffc3be00c091ffddde606048ffeee030302403f7f7c03811fffc3be00c089ffe1df006044ffeeef3030227ff77018181100fbfbe01c087ffe1df006042020def31b021000ef869181080037c146c084001bc2a9e04100efef3230207fff782818103ffbbfcc0c081ffddde606040ffeee130f02017f7f7c0381007fbfbe01c0802fdfdf00e0400fefef80702005f7f7c0381001fbfbe01c08007dfdf00e040020def31b0200077f799181000077c34ec080003bdfa0e040000f00e73020000778f39810000380365c080001bff66e040000df1da70200006f859581000037bcc6c08000002000603ffffff1a9b01fffff8f78180fffffc3fd7c07ffffe01f5603fffff0066b01fffff78b3f80fffffbc189c07ffffdc4cf603ffff00f82701ffff80044380ffffbffe06c07fffdffee3e03fffeff188701ffff7f839b80ffffbfbe01c07fffdfde6450003fefef8360101ff7f7c030040ffbfbe0180107fdfdf00c0043fefef8060011ffef01850004ffc3be0680027fddde60c0013feee030a0002ff7f7c1b00010077bf4d8000801de1c74000400dffd520002006f86a700010000000e80007fffe14cc0003ff0ef8360001ff7f7c1a80817fbfbe0d4020bfdfdf00a0085fefef8050022ff7f7c0280097ff780c24002bfe1df0320015feeef305000aff7701848001bfbfbe0d4000c03bdfa6a000600dffd510003006f86a680017fc3be0d4000bfdfdf069000fff0ef8188007ff7779824000003bc38e2000000000070ffffffff0a647fffff877c1a0003ffc3be060001ffddde6080001fefef83400000077871c00000000000e
def tc10_15:Cache:=bcb 8 52 9 8881992499496 117 0xfdc03fc3ffa14fdc0000202629fdbfffe420a11fdbfffe401e1cfdbfffc5ffa0bfdbfffc5fd801fdafffc3ffa1afda1ffc5ffa04fda1ffc5fd800fda1ffc1ff000fda1ffc1e1000fda01fc3ffa14fda0000202629fd9fffe420a11fd9fffe401e1cfd9fffc5ffa0bfd9fffc5fd801fd97ffc3ffa1afd91ffc5ffa04fd91ffc5fd800fd91ffc1ff000fd91ffc1e1000fd900fc3ffa14fd90000202623fd8fffe420a11fd8fffe401e1cfd8fffc5ffa0bfd8fffc5fd801fd89ffc5ffa04fd89ffc5fd800fd89ffc1ff000fd89ffc1e1000fd8807c3ffa14fd88000202619fd87ffe420a0afd87ffe401e17fd87ffc5ffa0afd87ffc5fd801fd8201c7ffa5bfd8201c3ff024fd8201c3e1010fd82000202400fd81ffe620a2afd81ffe43e800fd81ffc7ffa24fd81ffc1ff000fd81ffc1e3000fd805fc3ffa0efd803fc3ffa0efd802fc3ffa0efd801fc3ffa0efd8017c3ffa0efd800fc3ffa0efd800c021e80cfd800be3ffa0ffd8007c3ffa0efd8006021e022fd8005e1fd007fd8001e41e015fd8001c7ffa4bfd8001c3ff024fd8001c3fd00efd8001c3e1010fd80002202652fd80000422f7ffd80000420a9dfd8000023e81cfd800002226f2fd8000021e80cfd8000021e022fd80000204668fd7fffe620a8bfd7fffe601e95fd7fffe440a83fd7fffe43e82afd7fffe41e015fd7fffe403e5bfd7fffe3ffa0ffd7fffe240818fd7fffe22280dfd7fffe21d013fd7fffe20363efd7fffe1ff011fd7fffe1fd007fd7fffc7ffa4bfd7fffc421a97fd7fffc41fa43fd7fffc41f824fd7fffc41d026fd7fffc40181cfd7fffc3ffa0efd7fffc3ff024fd7fffc3fd00ebe007fc3fda0d7e407fc3fda0d7e207fc3fda017e107fc3fda017e087fc3fda017e047fdfdf0037e027fc5fda067e027fc1fd0017e027fc1df0037e00bfc3fda0d7e00801ffe40d7e0080001e4187e0080000041d7e007fc5fda0d09ffffc41da06040201c3fd008040001c3fd00803fffffffd00603ffffc41fa2103ffffc41d80703ffffc3fd00801ffffc43da090000000002429000000000000a
def tc10_13:Cache:=.nd 8881992438316 42 tc10_14 tc10_15
def tc10_9:Cache:=.nd 2199023268117 13 tc10_10 tc10_13
def tc10_1:Cache:=.nd 8623497493 13 tc10_2 tc10_9
def tc10_19:Cache:=bcb 8 52 8 17601044418848 118 0xffdf01011e00fffdf01010f01effdf01010e008ffdf010100019ffdf003010b05ffdf002020b04ffdf002011b07ffdf002000307ffdf002000222ffdf00121fd5dffdf0012107e4ffdf00112fd1dffdf0011117eeffdf00110f511ffdf001100229ffdf00102fc51ffdf001020307ffdf001000011ffdf00030f556ffdf000120590ffdf00011f52fffdf00011f447ffdf00011e408ffdf00011e00fffdf00011158dffdf00011046bffdf00010f510ffdf00010f01effdf00010e407ffdf00010e008ffdf000100019c01f400100514811f001f01a29811f001f0080a811f001010c2b811f000ff231e811f000101524811f00010040d803f00010051a802000020050480200001ff4008020000000000801ffffff1000801f002001b29801f001110d11801f00110171b801f00020050b801f0001ff4015fdf40010050e3fdf60010050e05df0000ff00e02df001f0004b02df00100006a02df00010006601df00010f02600ff001f01a2900ff001f0080a00ff001010c2b00ff000ff231d00ff00010152500ff00010040d00ef001f01a2900ef001f0080a00ef001010c2b00ef000ff231d00ef00010152500ef00010040d00e7001f01a2400e7001f0080a00e7001010c2c00e7000ff231700e700010152500e700010040d00e3001f01a1f00e3001f0080900e3001010c2100e3000ff230e00e300010151b00e300010040d00e1002f01a4900e1002f0080c00e1002010c4c00e1001ef223a00e100110153700e00100f103c00e0002001a2b00e000200081500e0001110c4d00e0000ff221600e000020155b00e000020041700e000000101900e000000000700dffffff200d00df061ef002600df021ef002600df0100f102e00df002f01a5600df002010ccf00df002002b7c00df00200083200df001f02a7d00df001ef102600df001ef002600df001111d8b00df001110cd300df0011027a000df00110044300df001011cc200df00020155a00df00020043500df00010255f00df00010145700df0000f102e000f00010051a000000020050400000001ff4000000000000000
def tc10_20:Cache:=bcb 8 53 9 35184373211426 118 0x3fffffc37fb861fffffe00416d8ffffff001fa727fffff8008acfffffffc003c8fdfffffdfe5f4c6fffffefefee1f7fffff78881a0ffffffbc43c8d5fffffde1fdc4ac0403ef00f30a411fff780f9826017ffbc03cc310081fde21e6008040feef0ee0040207f777ff00a00fffc007ec01007ffe0020a1a803ffef10f30330001f7807984100017bc03cc200c01ffe01bc2605fffff00de1302ffff8706f08c17fffbc03784c05fffe1c1dc5102fffeff0ee31817fff7807713c087ffbc07cc10041ffde03e6080207fef01f3048101ff780f982408080438778440403fe3c3f0300201ff0f101420100ff8706f0000807fc007cc160401ffe03bc2d0200ff0f1f80901007f800809f40803fbfc4002a0401fde23e6490200fef11e20001007f7796f0000803fbbc7b8240401fdde3bc000200feef0fe160100028706f08c07ffffc07785a03fffe3c3f04d01ffff0f2095400ffff870ef08807fffc383784603fffe005f65401ffff002057580ffff7f900acc07fffbc47ccac03fffde23c42601fffef02f33400ffff7817104807fffbc07785a01fffddfffc06002ffef00f30c00107f788798000083fbbc3b8000041fdddffc0200201ef00f30a000fff800fd800007ffbc43cc0c002ffde01e6180010fef10f30000087f778770000043fbbbff80400201de01e614000fff001fb000007ff78879818002ffbc03cc320011fde21e6000008feef0ee0000047f777ff00800201bc03cc28000ffe003f6000007fef10f30300027f788798000013fbbc3b8000009fdddffc02000402f00f30a8001ff800fd800000ffbc43cc0c0005fdfe1dc1a0001ff1f109028000ff8780886000040000000520001ffe41e67e0000fff01de0780007ff80770a00003ffc0378100001ffdfffc250000ff101090e80007f878840580003fc047ec7a0001fe0220aa40000ff000111200007f7907991c0003fbbc7b80e0001fdde1dc0500002ef00f30800000f7807984000005bc03cc2000001de01e61000000af00f308000003780798400000143c0040e00000a001e611000002f00f30800000107800088000007fc3b8200000000000029
def tc10_18:Cache:=.nd 35184373154325 86 tc10_19 tc10_20
def tc10_22:Cache:=bcb 8 54 9 52776558268987 118 0x81fffffff7803a07ffffe1fc41381fffff877607e07ffffc3db410817ffff076a82e03ffffc1f8a08807ffff06f281e0041ffc3db40080107feff6a802003fffc3db40180087ff0f6d0020021ffbfdaa008007fff0f6d0060011ffc3db4008003fff0f6d0060009ffc3db4008001fff0f6d006000201c1f8a088000807076a832000201c1bca0a80007ffff7780e0001ffbffaa0280007feff6a806000001c1f8a088000007076a82e000001c1bca077ffffffff80019ffffffe21c40b7ffffff877e041ffffffe01c2077ffffff086d021ffffffc1fd4097ffffff07ed009ffffffc1fb20f7ffffff07e4819ffffffc1f8a087ffffff077d015ffffffc1dd2107ffffff076d005ffffffc1daa0b7ffffff06f281d008201c1daa094020007076a825007ffffddaa06401ffff807085d007fffdfdf01f401ffff07f5089007fffc1fb207401ffff076a8240405ffdffaa88010080707ea9f8040005dffaa76010000707ea9d403fffffdfaa5100fffff80f0b1803ffffdffaa7600fffff07ea9d401fffffddca4b007ffff7f729ac01ffffc1ff4d9007ffff0772998004201c1daa090010007076a824003ffffddaa06000ffff8070858003fffdfdf01f000ffff07f5084003fffc1fb207000ffff076a824002201c1daa090008007076a824001ffffddaa060007fff8070858001fffdfdf01f0007fff07f5084001fffc1fb2070007fff076a824001201c1daa090004007076a824000ffffddaa060003fff807085c000fffdfdf01f0003fff07f5088000fffc1fb2070003fff076a824000a01c1daa090002007076a8240007fffddaa060001fff80708400007ffdfdf01b0001fff07f50780007ffc1fb2070001fff076a8240004001dfba0d0001000776a81c000400001c2230000fffff7c3440003fffddaa050000fff87f512c0003ffe1fb237000082f7f6a81c000201c3daa5000007fffff78dc0001ffe21c22400007ff877c2400001ffdfdee1e00007ff7f6a81c0001ffc3fd49400007ff0fec8580001ffc3daa0d00007fefff28b00001ffbffaa0c00007feff7a8a800000ddfdaa3e00000070f6a9280000001ddaa3200000000070b50000000000010a
def tc10_23:Cache:=bcb 8 55 7 70643890524432 118 0x2feffc00040008dfdff80007880d9fbff0001105253f7fe00021e8361f0fc00040140bfe0f8000802817fc0f000100502ff80e000200a05ff00c00040140bfe0000010028c7fc0000000f000ff80000000000dfefffffffc4033fdff801000d8e7fbff001110d32ff7fe002202e95feffc0008014d37dff8000800155fdff00010f01c9f9fe0001e203d3f0040044054127e00000100a884fc000002004008f880000400a011f1000000000023e1f800100281404000002005128080000001e0010100000000001201fffffff8804403ff002001b1c807fe002221a5100ffc004405cfa01ff8001002973feff0001000227fbfe00021e030ff3fc0003c4069fe100001002803fc200000000007f83e000400a04ff040000801401fe080000000003fc0f0002005027f810000400a00ff01c000801409fe020001002803fc03001110d007f806000400a04ff00004043c061fe000080800113fc000100f10207f80000400340cff000000040011fe000000000013fbff01010f0187f7fe020200044feffc0403c4069fdff8010015863fbff001120d167f7fe002204e2cfeffc004083039fdff80009028a3fbff00011151c7f7fe000220a00feffc000441011fdff800087a003fbff00010f0187f7fe000204a28feffc000405031fdff8000802823fbff0001000227f7fe0001e2034bf0000404001e97dff81880003f2fbff0101000765f7fe003e000c0beffc0040001f97dff800088aeb2fbff00011043e5f7fe0002000ec9f0fc000441430ffff800087a071fe0001010f04c3fbfe02021e0987f7fc007c3c118feff8000878261fc1f00011050c3f81e000220a187f01c000441430fe018000882861fc0300010f4003f802005e2144c7f004008004cb8fe008008882871fc00002010a1c3f8000022026587f000004004838fe000001082ac1fc0000001f0003f8000000200387f00000003c000fe0000000080f1fbff002011b983f7fe002241a787effc004445f88fdff80010829a0fd000100f10181f9fe0201e20243f3fc0003c40487e00800880a820fc0000020150c0f880000400a001f1000000000003e1f800100281001ff00010f40e00000000400a240000000003c0000000000000002
def tc10_21:Cache:=.nd 70643890524192 4 tc10_22 tc10_23
def tc10_17:Cache:=.nd 52776558268952 92 tc10_18 tc10_21
def tc10_26:Cache:=bcb 8 55 6 281474976719140 118 0x210081fffdfd804201000003fc41830001fffff89b020010000ff12204001fffe1b80408003fffbfb02810007fff77e0902000001f0073a0400000201f2a408000004000df8100000007f8ad002fffffffec460040000001b864003ffffffbf0d8001080007f88100020fffefec02000400001fe20c000440003fc40800087fff7f6010001000100f902000200001fe20c000240003fc4080004000807c81000080000ff1060000a0001fe2040001000403e408000200007f8830000101000dc320000201fffd88c0000403ffbf1080000800f8030700000ffff0ec0a00001fffdfd80c000000400370c80000007fff6230000000ffefc3600000003e02e340000000407e4b8000000080099700000000f1f81e0000000003e254000000000404e800000000078810000000000f00a0000000001c004000000000370c8000000000089500000000000019ffffffffffe213ffffffffffb117fffffffff7e1abffffffffff1391007ffffffe20a0007ffffffc4140007ffffff88280007ffffff10500007fffffe20a000040003fc4b400007fff86e0080000fffefec0d00001fffddf83200000007c01ce40000000807cb480000001000395000000001fe300bfffffffffb1510100000006e1c100ffffffefc3c2000400200021040004000400480800080007f800080410000ff10010081fffdfd800201000003fc410080080007f89001000ffff0dc0002001fffdfd81004003fffbbf0400800000f8039c0100000100f950020000020006f8040000003fc560017fffffff6220020000000dc30001ffffffdf868000840003fc40000107fff7f600000200000ff104000220001fe20000043fffbfb000000800007f882000090000ff1000001000201f200000200003fc410000280007f8800000400100f900000080001fe208000040400370c00000807fff6220000100ffefc4000002003e00c1800003fffc3b02000007fff7f6020000001000dc300000001fffd8880000003ffbf0d00000000f80b8c0000000101f92c0000000200265800000003c7e070000000000f894000000000101380000000001e2000000000003c02000000000070000000000000dc30000000000022500000000000006
def tc10_27:Cache:=bcb 8 56 6 580542139478309 118 0x810002fffbfbc280040203fbbece800401fffc040d800401fffbffc4800401fffbbece80000a003c000280000600000006800002003c420a800002003c048480000200000010800001fffffbc27f0102fffbfc0d7e0105fffffc007e0105fff7fac07e0105fff7bec07e0101fffffc017d8002fffbfc0d7d0082fffbfc017d0042fffbfc017d0022fffbfc017d0012fffbfc017d000b0073bf477d000b0033bec27d0006fffffc097d0006fff836c07d0006fff7fac27d0006fff7bec47d00037ffbfc0d7d000300b3fd4d7d00030078018e7d000300743d547d0003007401537d0003003c3e147d0002fffffc177c0c01fffbfad07c0801fffc36cc7c040603fbbece7c0401fffbffc47c0401fffbbecc7c0085fffffc007c0085fff7fac07c0085fff7bec07c0082003c3e007c0082003c00807c0081fffffc017c0045fffffc007c0045fff7fac07c0045fff7bec07c0042003c3e007c0042003c00807c0041fffffc017c0025fffffc007c0025fff7fac07c0025fff7bec07c0022003c3e007c0022003c00807c0021fffffc017c0015fffffc007c0015fff7fac07c0015fff7bec07c0012003c3e007c0012003c00807c0011fffffc017c000e0037fac97c000603fc36cc7c000603fbfad07c000603fbbece7c0006007801437c0005fff83ac27c0005fff7fac17c0005fff7c2c37c00020c37fac97c000203fc36cc7c000203fbfad07c000203fbbecc7c0002007841897c0002007805867c0002003c7e0b7c0002003c048b7c000200387dc77c0002003841c97c000200383f877c0002003803867c00020037c7857c0001fffc7c0a7c0001fffc400e7c0001fffc3c007c0001fffc3bc27c0001fffc37c07c0001fffc36cc7c0001fffc040a7c0001fffbffc47c0001fffbfc027c0001fffbfad05bfffffffbfc0e3e00fffffbfc013c007ffffbfc013c003ffffbfc013c001ffffbfc013c000ffffbfc013c0003fffffc0a3c0003fff836c03c0003fff7fac33c0003fff7bec63c00000078018e3c0000003c3e1a3c0000003c00a53bfffffffffc1f07fffffffbfad50407fffffc36ce04000400003c1704000000003c1400040003fbbecf0003fffffbbecf000008003c000200000400000008000003fffffbc000000000000012
def tc10_25:Cache:=.nd 571763494760725 0 tc10_26 tc10_27
def tc10_29:Cache:=bcb 8 56 6 1161084413162005 118 0xf805fe0073c961f805fe0073c4c9f805fe007382c6f805fe003805eaf805fdfffbc81cf805fdfffbc3d5f805fdfffb82cbf802bdfffbc002f80281ffffc000f80281fff7bec0f80281fff782c1f8027e7ffbc002f8027dffffc001f8025dfffbc002f80241ffffc000f80241fff7bec0f80241fff782c1f8023e3ffbc002f8023dffffc001f8022dfffbc002f80221ffffc000f80221fff7bec0f80221fff782c1f8021e1ffbc002f8021dffffc001f80211ffffc000f80211fff7bec0f80211fff782c1f8020e0ffbc002f8020dffffc001f802060873bec6f8020600b3c548f802060073c346f8020600738752f8020203fbbecef80202003800c1f802020037c341f80201fff7fec7f80201fff7bec1f80201fff786c7f801febffbc002f801fe7ffbc002f801fe5ffbc002f801fe3ffbc002f801fe2ffbc002f801fe1ffbc002f801fe0ffbc002f801fe0873bec6f801fe03fbbecef801fe00b3c54df801fe00b3c141f801fe007805a2f801fe0077c99df801fe00740561f801fe007400cdf801fe0073c961f801fe0073c4c9f801fe0073bec6f801fe00738340f801fe007382c6f801fe003c420af801fe003bc8b2f801fe00387dc5f801fe003841def801fe003805eaf801fe0038039df801fe0037c79ff801fe0037c388f801fe0037becff801fe00378b99f801fdfffc400ef801fdfffc3bc0f801fdfffc0423f801fdfffc0006f801fdfffbffcdf801fdfffbc81cf801fdfffbc3d5f801fdfffbc002f801fdfffbbecef801fdfffb82cbb7fffffffbc00e7ffffffffc00147ffffffffbfbd37c0403fff782c67bfffffffbc4127bfffffffbbfc27a00fffffbc001790000fffbc00d787ffffffbc00d78007ffffbc00178003ffffbc00178001ffffbc00178000ffffbc00178000800738347780008003382c2780003ffffc00b780003fff7fac0780003fff7bec3780003fff782c678000000b3c14d7800000077c58e780000007401547800000073c553780000003c021a780000003bc4a577ffffffffc02004000403fbbed504000003fbbed403fffffffc041303fffffffbffd103fffffffbbed4010000fffc0012010000fffbfbcd0007fffffc400d0007fffffc3bc60007fffffbface0000040000001700000000000014
def tc10_30:Cache:=bcb 8 57 6 2251971612386052 117 0x17ff801ffff844e83fc00ffffe22cc1fe007ffff004e07f003ffff10ab03f801ffff840280fc80ffffc226c03e00bfffe1135fff103ffff0882fff841ffff84417ffc10ffffc220bffe047fffe1105fff01400ee8f1afff80a003747037ffc030001c2263ffe017ffeefc01fff00bfff70604fff805fffb47047ffc01005bc2c6bffe00801ee2751fff00400ef8b32fff8020077899d7ffc01001fe32d3ffe008000e1184fff008000708847ff803fffb83003ffc00001fe3211ffe00000fe230cfff000000708863ff804000384431ffc01fffdc1800ffe00000ff19087ff000007f11863ff800000384440ffc020001c22187fe00fffee0c003ff000007f8c841ff800003f88c30ffc000001c22205fdfffffff11202fefffffff800c0ff8040003844207fc01fffdc18003fe00000ff19081ff000007f11860ff8000003844305fc0201ffc18c02fe00030ee0c3c17f00007ff062e0bf8000077830605fc00001dc5ef82fe00000ee0c3c17efffffff90de0bf7ffffffc42105fbffffffc18b827e3ffffff116c10000807ff7e1008000003ffbf08040000003bdf800200000000011441000000000000c07ffffffffbf0803fc02001fc3e181fe010000f11540ff007fff7860007f803fffb870103fc000020032201fe00000ff23780ff000000788ba05f8ffffff885901fe00043ba38300ff0000ffd1c4407f80000ef1b4203fc000077890901fe00003ba38300ff00000ef28ac07f80000769fb203fbffffff8c6301fdffffffc40a80feffffffd1c4407f0080007109e03f8040003840001fc01fffdc38000fe00fffed2c0007f00000f71bbe03f800003fca5601fc00001fe30480fe00000fe338407f000000710be03f80000038408017c807fffc226807e5fffffe113403f27fffff088201f91fffff844100fc87ffffc220807e42000dd1c1003f2080007089201f903fffb830100fc81fffda381807e40002de163403f20000ef8b3a01f900007789a700fc800001c22b805e003fffe110801f002ffff0884000fffffffc44600020201ffc18700010000ffe0c3800080000ef060c000400003b8bdf000200001dc1878000fffffff218c0007ffffff881a0003ffffff830e00000001ffdf83000000001defc000000000000089c00000000000000
def tc10_28:Cache:=.nd 2251971612385792 6 tc10_29 tc10_30
def tc10_24:Cache:=.nd 1147890340733221 16 tc10_25 tc10_28
def tc10_16:Cache:=.nd 281474976719125 2 tc10_17 tc10_24
def tc10_0:Cache:=.nd 17601044418608 0 tc10_1 tc10_16
def VY:=tc10_0
end A146126Cert
namespace A146126Cert
private def tv10_4:tc10_4.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_5:tc10_5.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_3:tc10_3.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_4 tv10_5
private def tv10_7:tc10_7.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_8:tc10_8.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_6:tc10_6.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_7 tv10_8
private def tv10_2:tc10_2.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_3 tv10_6
private def tv10_11:tc10_11.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_12:tc10_12.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_10:tc10_10.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_11 tv10_12
private def tv10_14:tc10_14.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_15:tc10_15.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_13:tc10_13.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_14 tv10_15
private def tv10_9:tc10_9.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_10 tv10_13
private def tv10_1:tc10_1.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_2 tv10_9
private def tv10_19:tc10_19.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_20:tc10_20.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_18:tc10_18.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_19 tv10_20
private def tv10_22:tc10_22.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_23:tc10_23.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_21:tc10_21.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_22 tv10_23
private def tv10_17:tc10_17.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_18 tv10_21
private def tv10_26:tc10_26.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_27:tc10_27.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_25:tc10_25.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_26 tv10_27
private def tv10_29:tc10_29.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_30:tc10_30.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by decide +kernel
private def tv10_28:tc10_28.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_29 tv10_30
private def tv10_24:tc10_24.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_25 tv10_28
private def tv10_16:tc10_16.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_17 tv10_24
private def tv10_0:tc10_0.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=by
  exact Cache.ZI (by decide +kernel) tv10_1 tv10_16
private def VZ:VY.check (fun key => YS 10 8 key table10 trans10 cache10 bottom10)=true:=tv10_0
end A146126Cert
-- Each numerical interval is independently checked by the Lean kernel.
namespace A146126Cert
abbrev q10:=prefixRun (Xb 8 (fun b => Yx 10 8 b table10 trans10 cache10 bottom10 VY))
abbrev r10:=Vh (Xb 8 (fun b => Yx 10 8 b table10 trans10 cache10 bottom10 VY))
private theorem a10 (ps:List ℕ) (hp:ps.length < 4):q10 ps =
    r10 ps (Vk ps) (Vb 8 (Vf ps) ps (64-(4-ps.length))-Vk ps) :=
  Vj 8 (Xb 8 (fun b => Yx 10 8 b table10 trans10 cache10 bottom10 VY)) (by intros; apply Xd) ps hp
private def c52:r10 [1,0] 2 5=25090:=by decide +kernel
private def c53:r10 [1,0] 7 1=8782:=by decide +kernel
private def c54:r10 [1,0] 8 3=14414:=by decide +kernel
private def c55:r10 [1,0] 11 20=9548:=by decide +kernel
private def c56:r10 [1,0] 31 31=4124:=by decide +kernel
private def c51:q10 [1,0]=61958:=
  (a10 [1,0] (by decide)).trans ((rangeJoin c52 (rangeJoin c53 (rangeJoin c54 (rangeJoin c55 c56)))).trans (by decide +kernel))
private def c57:r10 [0] 2 6=27544:=by decide +kernel
private def c59:r10 [8,0] 9 7=15096:=by decide +kernel
private def c60:r10 [8,0] 16 31=8380:=by decide +kernel
private def c61:r10 [8,0] 47 15=822:=by decide +kernel
private def c58:q10 [8,0]=24298:=
  (a10 [8,0] (by decide)).trans ((rangeJoin c59 (rangeJoin c60 c61)).trans (by decide +kernel))
private def c50:q10 [0]=113800:=
  (a10 [0] (by decide)).trans ((rangeJoin (Vp c51) (rangeJoin c57 (Vp c58))).trans (by decide +kernel))
private def c64:r10 [2,1] 3 7=22452:=by decide +kernel
private def c65:r10 [2,1] 10 27=11646:=by decide +kernel
private def c66:r10 [2,1] 37 25=4236:=by decide +kernel
private def c63:q10 [2,1]=38334:=
  (a10 [2,1] (by decide)).trans ((rangeJoin c64 (rangeJoin c65 c66)).trans (by decide +kernel))
private def c67:r10 [1] 3 6=22998:=by decide +kernel
private def c69:r10 [9,1] 10 10=27036:=by decide +kernel
private def c70:r10 [9,1] 20 37=21630:=by decide +kernel
private def c71:r10 [9,1] 57 5=210:=by decide +kernel
private def c68:q10 [9,1]=48876:=
  (a10 [9,1] (by decide)).trans ((rangeJoin c69 (rangeJoin c70 c71)).trans (by decide +kernel))
private def c62:q10 [1]=110208:=
  (a10 [1] (by decide)).trans ((rangeJoin (Vp c63) (rangeJoin c67 (Vp c68))).trans (by decide +kernel))
private def c74:r10 [3,2] 4 37=39659:=by decide +kernel
private def c75:r10 [3,2] 41 21=4192:=by decide +kernel
private def c73:q10 [3,2]=43851:=
  (a10 [3,2] (by decide)).trans ((rangeJoin c74 c75).trans (by decide +kernel))
private def c76:r10 [2] 4 6=12204:=by decide +kernel
private def c77:r10 [2] 10 1=24293:=by decide +kernel
private def c72:q10 [2]=80348:=
  (a10 [2] (by decide)).trans ((rangeJoin (Vp c73) (rangeJoin c76 c77)).trans (by decide +kernel))
private def c80:r10 [4,3] 5 43=35785:=by decide +kernel
private def c81:r10 [4,3] 48 14=2764:=by decide +kernel
private def c79:q10 [4,3]=38549:=
  (a10 [4,3] (by decide)).trans ((rangeJoin c80 c81).trans (by decide +kernel))
private def c82:r10 [3] 5 7=35357:=by decide +kernel
private def c78:q10 [3]=73906:=
  (a10 [3] (by decide)).trans ((rangeJoin (Vp c79) c82).trans (by decide +kernel))
private def c85:r10 [5,4] 6 48=32611:=by decide +kernel
private def c86:r10 [5,4] 54 8=730:=by decide +kernel
private def c84:q10 [5,4]=33341:=
  (a10 [5,4] (by decide)).trans ((rangeJoin c85 c86).trans (by decide +kernel))
private def c87:r10 [4] 6 7=28927:=by decide +kernel
private def c83:q10 [4]=62268:=
  (a10 [4] (by decide)).trans ((rangeJoin (Vp c84) c87).trans (by decide +kernel))
private def c89:r10 [5] 6 3=30319:=by decide +kernel
private def c90:r10 [5] 9 5=21897:=by decide +kernel
private def c88:q10 [5]=52216:=
  (a10 [5] (by decide)).trans ((rangeJoin c89 c90).trans (by decide +kernel))
private def c92:r10 [6] 7 7=30549:=by decide +kernel
private def c93:r10 [6] 14 1=11211:=by decide +kernel
private def c91:q10 [6]=41760:=
  (a10 [6] (by decide)).trans ((rangeJoin c92 c93).trans (by decide +kernel))
private def c95:r10 [7] 8 9=14751:=by decide +kernel
private def c96:r10 [7] 17 14=12:=by decide +kernel
private def c97:r10 [7] 31 30=28:=by decide +kernel
private def c94:q10 [7]=14791:=
  (a10 [7] (by decide)).trans ((rangeJoin c95 (rangeJoin c96 c97)).trans (by decide +kernel))
private def c98:r10 [] 8 2=3066:=by decide +kernel
private def c99:r10 [] 10 1=6533:=by decide +kernel
private def c100:r10 [] 11 1=5796:=by decide +kernel
private def c101:r10 [] 12 1=5004:=by decide +kernel
private def c102:r10 [] 13 1=4324:=by decide +kernel
private def c103:r10 [] 14 1=3176:=by decide +kernel
private def c104:r10 [] 15 3=0:=by decide +kernel
private def c105:r10 [] 18 3=2411:=by decide +kernel
private def c106:r10 [] 21 8=2691:=by decide +kernel
private def c107:r10 [] 29 31=1650:=by decide +kernel
theorem count10:q10 []=583948:=
  (a10 [] (by decide)).trans ((rangeJoin (Vp c50) (rangeJoin (Vp c62) (rangeJoin (Vp c72) (rangeJoin (Vp c78) (rangeJoin (Vp c83) (rangeJoin (Vp c88) (rangeJoin (Vp c91) (rangeJoin (Vp c94) (rangeJoin c98 (rangeJoin c99 (rangeJoin c100 (rangeJoin c101 (rangeJoin c102 (rangeJoin c103 (rangeJoin c104 (rangeJoin c105 (rangeJoin c106 c107))))))))))))))))).trans (by decide +kernel))
end A146126Cert
namespace A146126Cert
private theorem source_count10:OMA.S_oeis_a146126.a 10=583948:=by
  have h:=A146126.source_tieMinFastOrbit 6 (by decide) (by decide)
    table10 data10 trans10 cache10 bottom10 VY VU data10_eq rfl rfl Zz VZ
  exact h.trans count10
end A146126Cert
theorem OMA.solution : OMA.R_oeis_a146126_R1_H1_R1.H2 := A146126Cert.source_count10
