import OMAReductions.R_oeis_a146126_R1_H1_R1

-- Step oeis-a146126.R1.H1.R1.H4: hypothesis H4 of reduction oeis-a146126.R1.H1.R1
-- Credit: @circular-reference-101
-- The certificate below is the width-12 part of @galgantar's direct proof in PR #139330,
-- pruned to the declarations needed for a 12.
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
def table12:List (List ℕ):=[[0],[1,2,4,8,16,32,64,128,256,512],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,519,523,525,526,531,533,534,537,538,540,547,549,550,553,554,556,561,562,564,568,579,581,582,585,586,588,593,594,596,600,609,610,612,616,624,643,645,646,649,650,652,657,658,660,664,673,674,676,680,688,705,706,708,712,720,736,771,773,774,777,778,780,785,786,788,792,801,802,804,808,816,833,834,836,840,848,864,897,898,900,904,912,928,960],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496,527,535,539,541,542,551,555,557,558,563,565,566,569,570,572,583,587,589,590,595,597,598,601,602,604,611,613,614,617,618,620,625,626,628,632,647,651,653,654,659,661,662,665,666,668,675,677,678,681,682,684,689,690,692,696,707,709,710,713,714,716,721,722,724,728,737,738,740,744,752,775,779,781,782,787,789,790,793,794,796,803,805,806,809,810,812,817,818,820,824,835,837,838,841,842,844,849,850,852,856,865,866,868,872,880,899,901,902,905,906,908,913,914,916,920,929,930,932,936,944,961,962,964,968,976,992]]
def data12:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,64),(128,128),(256,256),(512,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,65),(66,67),(68,68),(72,72),(80,112),(96,0),(129,129),(130,131),(132,132),(136,136),(144,144),(160,224),(192,0),(257,257),(258,259),(260,260),(264,264),(272,272),(288,288),(320,448),(384,0),(513,1),(514,3),(516,4),(520,8),(528,16),(544,32),(576,64),(640,384),(768,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,64),(69,71),(70,65),(73,73),(74,79),(76,64),(81,113),(82,115),(84,124),(88,96),(97,1),(98,3),(100,4),(104,24),(112,0),(131,128),(133,135),(134,129),(137,137),(138,143),(140,128),(145,145),(146,147),(148,156),(152,128),(161,225),(162,227),(164,228),(168,248),(176,192),(193,1),(194,3),(196,4),(200,8),(208,48),(224,0),(259,256),(261,263),(262,257),(265,265),(266,271),(268,256),(273,273),(274,275),(276,284),(280,256),(289,289),(290,291),(292,292),(296,312),(304,256),(321,449),(322,451),(324,452),(328,456),(336,496),(352,384),(385,1),(386,3),(388,4),(392,8),(400,16),(416,96),(448,0),(515,0),(517,7),(518,1),(521,9),(522,15),(524,0),(529,17),(530,19),(532,28),(536,0),(545,33),(546,35),(548,36),(552,56),(560,0),(577,65),(578,67),(580,68),(584,72),(592,112),(608,0),(641,385),(642,387),(644,388),(648,392),(656,400),(672,480),(704,256),(769,1),(770,3),(772,4),(776,8),(784,16),(800,32),(832,192),(896,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,64),(75,76),(77,67),(78,65),(83,112),(85,127),(86,121),(89,97),(90,103),(92,96),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0),(135,128),(139,140),(141,131),(142,129),(147,144),(149,159),(150,153),(153,129),(154,135),(156,128),(163,224),(165,231),(166,225),(169,249),(170,255),(172,240),(177,193),(178,195),(180,204),(184,192),(195,0),(197,7),(198,1),(201,9),(202,15),(204,0),(209,49),(210,51),(212,60),(216,32),(225,1),(226,3),(228,4),(232,24),(240,0),(263,256),(267,268),(269,259),(270,257),(275,272),(277,287),(278,281),(281,257),(282,263),(284,256),(291,288),(293,295),(294,289),(297,313),(298,319),(300,304),(305,257),(306,259),(308,268),(312,256),(323,448),(325,455),(326,449),(329,457),(330,463),(332,448),(337,497),(338,499),(340,508),(344,480),(353,385),(354,387),(356,388),(360,408),(368,384),(387,0),(389,7),(390,1),(393,9),(394,15),(396,0),(401,17),(402,19),(404,28),(408,0),(417,97),(418,99),(420,100),(424,120),(432,64),(449,1),(450,3),(452,4),(456,8),(464,48),(480,0),(519,0),(523,12),(525,3),(526,1),(531,16),(533,31),(534,25),(537,1),(538,7),(540,0),(547,32),(549,39),(550,33),(553,57),(554,63),(556,48),(561,1),(562,3),(564,12),(568,0),(579,64),(581,71),(582,65),(585,73),(586,79),(588,64),(593,113),(594,115),(596,124),(600,96),(609,1),(610,3),(612,4),(616,24),(624,0),(643,384),(645,391),(646,385),(649,393),(650,399),(652,384),(657,401),(658,403),(660,412),(664,384),(673,481),(674,483),(676,484),(680,504),(688,448),(705,257),(706,259),(708,260),(712,264),(720,304),(736,256),(771,0),(773,7),(774,1),(777,9),(778,15),(780,0),(785,17),(786,19),(788,28),(792,0),(801,33),(802,35),(804,36),(808,56),(816,0),(833,193),(834,195),(836,196),(840,200),(848,240),(864,128),(897,1),(898,3),(900,4),(904,8),(912,16),(928,96),(960,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,64),(87,120),(91,100),(93,99),(94,97),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0),(143,128),(151,152),(155,132),(157,131),(158,129),(167,224),(171,252),(173,243),(174,241),(179,192),(181,207),(182,201),(185,193),(186,199),(188,192),(199,0),(203,12),(205,3),(206,1),(211,48),(213,63),(214,57),(217,33),(218,39),(220,32),(227,0),(229,7),(230,1),(233,25),(234,31),(236,16),(241,1),(242,3),(244,12),(248,0),(271,256),(279,280),(283,260),(285,259),(286,257),(295,288),(299,316),(301,307),(302,305),(307,256),(309,271),(310,265),(313,257),(314,263),(316,256),(327,448),(331,460),(333,451),(334,449),(339,496),(341,511),(342,505),(345,481),(346,487),(348,480),(355,384),(357,391),(358,385),(361,409),(362,415),(364,400),(369,385),(370,387),(372,396),(376,384),(391,0),(395,12),(397,3),(398,1),(403,16),(405,31),(406,25),(409,1),(410,7),(412,0),(419,96),(421,103),(422,97),(425,121),(426,127),(428,112),(433,65),(434,67),(436,76),(440,64),(451,0),(453,7),(454,1),(457,9),(458,15),(460,0),(465,49),(466,51),(468,60),(472,32),(481,1),(482,3),(484,4),(488,24),(496,0),(527,0),(535,24),(539,4),(541,3),(542,1),(551,32),(555,60),(557,51),(558,49),(563,0),(565,15),(566,9),(569,1),(570,7),(572,0),(583,64),(587,76),(589,67),(590,65),(595,112),(597,127),(598,121),(601,97),(602,103),(604,96),(611,0),(613,7),(614,1),(617,25),(618,31),(620,16),(625,1),(626,3),(628,12),(632,0),(647,384),(651,396),(653,387),(654,385),(659,400),(661,415),(662,409),(665,385),(666,391),(668,384),(675,480),(677,487),(678,481),(681,505),(682,511),(684,496),(689,449),(690,451),(692,460),(696,448),(707,256),(709,263),(710,257),(713,265),(714,271),(716,256),(721,305),(722,307),(724,316),(728,288),(737,257),(738,259),(740,260),(744,280),(752,256),(775,0),(779,12),(781,3),(782,1),(787,16),(789,31),(790,25),(793,1),(794,7),(796,0),(803,32),(805,39),(806,33),(809,57),(810,63),(812,48),(817,1),(818,3),(820,12),(824,0),(835,192),(837,199),(838,193),(841,201),(842,207),(844,192),(849,241),(850,243),(852,252),(856,224),(865,129),(866,131),(868,132),(872,152),(880,128),(899,0),(901,7),(902,1),(905,9),(906,15),(908,0),(913,17),(914,19),(916,28),(920,0),(929,97),(930,99),(932,100),(936,120),(944,64),(961,1),(962,3),(964,4),(968,8),(976,48),(992,0)]]
def bottom12:=Zu 12 10 table12
def c12_4:Cache:=bcb 9 25 4 33554432 254 0x2003011001008800601400200a000c05000402800181400080a000305000102800061400020a0000850000228000094000009c00012d00004640002310000d801010c004085800022a00001480000a00803500101a600011280000900803480081a300011101006880083420401210010d040044816000408009204000101000480400240180120080090030108010024006042002021000c04800402400181200080900030480010240006120002090000848000224000092000008e000126800043200019801020c004105800042a0000140100ca002064c0004240201920020c88080444004321001110580008200244100002040011010008806004402002200c01100400880181040080220030410010208006044002022000c1100040880018440008220002110000888000244000021c00048d0000c6004103001081600020a0080c500106240202120021888008842c00021001210800008200084080042030021010010806008402004200c02100401080182040080420030810010408006084002042000c2100041080010840004420001210000107000243002101800880a0081050010c240044116000088009044000021000410400208180104080082030041010020806010402008200c041004020801840400808200310100108080061040020820008410002208000904000081801100c004805001102580001200240900000440010210008106004082002040c01020400810180408080204030102010081006040802020400c40200408100190080088040021020008810002408000203401401800a00ac00005001102800001200040880020430010210008106004082002040c01020400810180408080204030102010081006040802020400c8020040810012008004204001102000080a01a0050002020068010000805c00802c03201600200a00c804800802003201000200403400200a001001000601800300400100600080100038080018040008020003810001808000804000382000181000080800038400018200008100003880001840000820000390000188000084000032000011000006800002400000a0000030000008
def c12_5:Cache:=bcb 9 28 4 34603776 254 0xeffd0c8effd088effd048effd038effd028effd018effd008a01d004981d000941d000921d000911d000909d000905d001901f00390050018ffd0608ffd000881d004841d000821d000811d000809d000805d001801e00380050027ffd0607ffd0007c1d0047a1d000791d000789d000785d001781d803780500277fd06077fd000761d004751d000749d000745d001741d403740500273fd06073fd000731d004729d000725d001721d203720500271fd06071fd000719d004715d001711d103710500270fd06070fd00070dd003709d0837085002707d060707d0007065029705d0427045002703d062703d001702506970250027020002701f002701e802701e002701dc02701d802701d602701d402701d302701d202701d182701d102701d0c2701d082701d042701d0027005069700502970050096ffd0e26ffd0626ffd0426ffd002600d003580d001540d001520d001510d001508d001504d0015011019500f00250010185001008480d004440d000420d000410d000408d000404d000400e00340010023c0d0043a0d000390d000388d000384d000380d8033801002360d004350d000348d000344d000340d4033401002330d004328d000324d000320d2033201002318d004314d000310d103310100230cd004308d0833081002304d043304100130130193010002300f002300e802300e002300dc02300d802300d602300d402300d302300d202300d182300d102300d0c2300d082300d042300d012300d002300301830030082ffd0112ffd00127fd00923fd00421fd00420fd004207d004203d0031fff0081ffe0081bfd00319fd00018fd000187d000183d00017ff00317fd80215fd00314fd000147d000143d00013ff00313fd40212fd003127d000123d00011ff00311fd202117d003113d00010ff00310fd10210bd003107f003107d082103f002103d042101d0211013002100d012100d0011005001100100110000080fff0080ffe8010ffe0010ffdc010ffd8010ffd6010ffd4010ffd3010ffd2010ffd1810ffd1010ffd0c10ffd0810ffd0410ffd0210ffd0110ffd0010bfd00909fd00408fd004087d004083d00307fe00807fd80805fd00404fd000047d000043d00003fe00303fd40302fd004027d000023d00001fe00301fd203017d004013d00000fe00300fd10300bd004007e003007d083003e002003d043001d0220013000000d012000d000000500200010020000008
def c12_3:Cache:=.nd 34603520 2 c12_4 c12_5
def c12_7:Cache:=bcb 9 33 6 50331672 254 0x300bff815805ffa0ac027ff00e013fec070097f4038049fa81c023fd40e0113e9070087f4838043fa00c0217d00e0107ea070083f4038040fa41c0207d00e0102e8070080f40380405a01c0201d00e0100a8070080340380401201c0200500e0100182b008004038040000ac01fff05600fff407007ff803803ffb01c01ffd60e00ffea07007ff483803ffa01c017fe05600bfec2b005ff415802bfa01c014fd40e009fea070049f4838023fa41c011fd006008be8070043f5038021fa01c0107d20e0083e8070041740380207a01c0102d00e0080e8070040540380201a01c0100900e0080280700400c0380200201c01000056007ff807003ffa15801ffc0ac00ffd80e007feb07003ff503801ffa41c00ffd00e007be82b0037f4158019fa8ac00bfd4560053e9070027f4838013fa00c0097d00e0047ea070023f4038010fa41c0087d00e0042e8070020f40380105a01c0081d00e0040a8070020340380101201c0080500e004018070020040380100001c007ff00e003ff42b001ff803800ffb0ac007fd60e003fea07001ff483800ffa01c007bd056003be82b0017f4158009fb8ac004fd4560027e807000ff7158007fa8ac003fd00e001be807000b740380057a4ac002bd00e0013e92b0008f4038003fb81c001fd256000fe8070006f59580037a0ac0017de56000beb2b0005f4158001fb8ac000fd4560007e82b0002f49580017a0ac0007d2560003e82b0001b4158000ba0ac0003d0560001a82b0000b41580003a0ac000190560000a82b000034158000160ac000090560000282b000010158000060ac000010560000042b000000157ffffe0abffffe855fffff02afffff7957ffffb8abffffd855ffffeb2afffff5157ffffa4abffffd051ffffe880c00ff4265003fa1323fffd0590fffe83c83fff41c40fffa0d203ffd06900ffe838803ff41e400ffa0b1805fd0b0bfffeb245ffff4122807fa031203fd020881fe810420ff4082087fa041023fd020809fe80c402ff4122009fa8f1000fd4488007e8243ffff7061ffffa030c01fd048500fe80c2407f4081103fa040841fd020410fe8102047f4081013fa0308027d2784003e9202001f4100bfffa1204fffd01023ffe80c10fff406083ffa03040ffd018203fe8081000f41a05fffa11027ffd01811ffe810087ff408041ffa040207fd0181000e83405fff420027ffa03011ffd020087fe810041ff40602001a0c00bffd08004ffe80c023ff408010ffa0300800506002ffe840013ff406008ffa03004001060017fe844009ff404003ffe0c0017fd090007ff034001ff61a000efa090005fd0480027ea20000ff51000057a0300027d248000fe9240007f4060002fac800017d0400007ea200003f4100000fa4800007d0400002e8200000f41000005a0800001d0400000a8200000341000001208000005040000018200000041000000008
def c12_8:Cache:=bcb 9 26 4 151109632 253 0x3e500c1f940207e50041f940047e50001f91806be4600af91006be4400af900047e40001d90002b240001c100006f40001bb00006e80001b90802ae4100ab90002aa4000199080066408019100006242001890100614000181080060402017f00005f420017d00405f000017b08005ec00817a08005e8004179c0005e680217980085e560017950045e500117940001e4c0017920085e480017910045e44001790c029e4200a7906005e410017903005e408017901805e404017900c05e402017900605e401017900305e400817900105e400317900085e400117900005a4000a61000057400015b00005680001590402964080a5900029440001490400524040145000050410014100804fc00013d04004f401013c00004ec10013b00204e810013a00104e7000139a0084e600213950044e500113940000e4c0013920084e480013910044e44001390c028e420013906028e4100a3903004e408013901804e404013900c04e402013900604e401013900304e400813900104e400313900084e400113900004c4000a2d00004ac00012a00004a4080a2901028a4000a250000484080121008047c00011d020047401011c000046c08011b002046808011a0010467000119a00846600211950044650011194000064c00119200846480011910044644001190c0046420011906028641001190302864080a19018046404011900c046402011900604640101190030464008119001046400311900084640011190000454000a1300004480001110102844020a11000283c00010d010043401010c000042c04010b002042804010a0010427000109a00842600210950044250011094000024c00109200842480010910044244001090c00424200109060042410010903028240801090182824040a0900c04240201090060424010109003042400810900104240031090008424001109000041c000a060000414020a050042814000a04000040c02010300204080201020010407000101a00840600210150044050011014000004c00101200840480010110044044001010c0040420010106004041001010300404080101018280404010100c2804020a0100604040101010030404008101001040400310100084040011010000400000a
def c12_6:Cache:=.nd 151093264 10 c12_7 c12_8
def c12_2:Cache:=.nd 50331664 8 c12_3 c12_6
def c12_11:Cache:=bcb 9 32 7 155193368 254 0xdff7f446c00ff420bff7f591bff7f411b007f402a807f402a407f402a207f402a107f402a087f402a047f402a027f409a00bf518a007f4099ffbf5119ffbf4119ff7f7029ff7f4028ffff40987fff40283fff40281fff40280fff402807ff402803ff402801ff4028001f4987ffff4097ff9f4907ff9f41077f7f41e73f7f40271f7f40270f7f4027077f4027037f4027017f4026ff8f4176ff7f40a6bf7f41e69f7f40268f7f4026877f4026837f4026817f40267f8741767f7f40b65f7f41e64f7f4026477f4026437f4026417f40263f8341763f7f40b62f7f41e6277f4026237f4026217f40261f8141761f7f40b6177f41e6137f4026117f40260f8041760f7f40b60b7f41e6097f4026077fc176077f40b6057f41e6037f8176037f40b6017f6176017f40a6015f411600ff411600bf5106007f5106002f4026001f4915ffff4915ffff4025ffdf5905ffdf4105ffbf5105ffbf4105ff9f4905ff9f4105ff974105ff8f4105ff8b4105ff874105ff854105ff834105ff824105ff814105ff80c105ff804105ff800105ff7fc105ff7fa105ff7f8105ff7f6105ff7f5905ff7f5105ff7f4905ff7f410500ff40a4ff7f58a4ff7f40a47f7f40143f7f40141f7f40140f7f4014077f4014037f401402ff40a4017f401400ff40a3ffff4013ff7f78a3ff7f58a3ff7f40a3807f401300bf5013008f4012ffbf5012ffbf4012ff7f4002c07f401280bf5012808740127fbf50127fbf40127f7f4002607f401240bf5012408340123fbf50123fbf40123f7f4002307f401220bf5012208140121fbf50121fbf40121f7f4002187f401210bf5012108040120fbf50120fbf40120f7f40020c7f401208bf5012087fc01207bf501207bf4012077f4002067f401204bf5012047f801203bf501203bf4012037f400202bf50a2027f6012027f401201bf501201bf4012017f7012017f400200ff401200bf70a200bf50a200bf401200974012008f4012008b401200874012008540120083401200824012008140120080c0120080401200800012007fc012007fa012007f8012007f6012007f4011ffbf70a1ffbf50a1ffbf40a1ffaf4011ff7fb011ff7f7011ff7f6011ff7f5811ff7f40117fff4011001f48a1000f4010ffff4010ff9f48a0ff9f40a0bfff4010801f4810800740107f9f48107f9f40105fff4010401f4810400340103f9f48103f9f40102fff4010201f4810200140101f9f48101f9f401017ff4010101f4810100040100f9f48100f9f40100bff4010081f481007ffc010079f4810079f401005ff4010041f481003ff8010039f4810039f4010021f481001ff6010019f4810019f4010002f48a0001f48a000174010000f4010000b401000074010000540100003401000024010000140100000c010000040100000001
def c12_12:Cache:=bcb 9 35 8 184582144 254 0x302c0000f604800000c0800000180f00000301c0200c603800008c0500003d80800000300e00000601802018c0300001180400007b00600000600801018c0100001180100007f0000040c600000008bff8008337ff000022ffde0008dffb00011bff5004257fe80084affcb00015ff940111bff2002237fe40000affc601895ff8c0012bff1004257fe20004affc200895ff840012bff0600257fe08004affc0c0095ff810012bff0180257fe02004affc030095ff804012bff0060257fe00804affc00c095ff801012bff0018257fe00204affc002095ff800312bff0004257fe00044affc0000959f880000b3f00000163e200002c7c00000587880000b0f00000160e200002c1c00000581880000b03000001602200002c0400000580080000b000000015ff200002bfe0000057fa80208aff5000015fe800002bfc4010457f880008aff000c015fe000002afc2000454f840000a8f08000150e100002a0c20000540840000a800800014ff1000029fca008453f900100a7f2000014fe1800229fc2008453f840008a7f0002014fe0000029bc0000452f820008a5f0200114be0000228fd0010051f900100a3f20000147e2000028fc2000051f830008a3f04001147e0008028fc0008051f800000a3700001145e0400228bc04004517800008a1f40040143e40040287c8000050f880000a1f08000143e0c002287c0c00450f810008a1f00040143e00040287c0000050d800008a1701001142e01002285c00004507a00200a0f20020141e40000283c40000507840000a0f03001141e03002283c04004507800200a0f00020141e00000283400004505804008a0b00401141600002281d00100503900100a0720000140e20000281c2000050380c008a0700c01140e01002281c00100503800100a0700000140c00002281401004502801008a0500001140680080280c80080501900000a0310000140610000280c03004501803008a0300401140600080280c00080501800000a0280001140400402280800404501000008a0140040140240040280480000500880000a0108000140200c02280400c04500801008a0100040140200040280400000500400808a0080081140100002280100100500100100a0020000140020000280020000500001808a0000181140000202280000100500000100a000000013ff8008227fe800804ffd000009ff9000013ff1000027fe006044ffc004089ff8004013ff0004027fe000004ffa802089ff5000013fe8018227fd001044ffa000009ff2c00013fe5004227fc800844ff9000009ff1004113fe2000227fc300044ff8401089ff0800113fe0e00227fc180044ff8200089ff0380113fe0600227fc080044ff80e0089ff0180113fe0200227fc038044ff8060089ff0080113fe00e0227fc018044ff8020089ff0038113fe0060227fc008044ff800c089ff0010113fe0018227fc002044ff8002089ff0002113fe0000207fc0004007fa0002307f20004607e00006c07c0001080780002100700004200600008400400010800000021
def c12_10:Cache:=.nd 184565760 27 c12_11 c12_12
def c12_14:Cache:=bcb 9 40 8 285737088 254 0x8277ff800081b80f800881782780168177ff800080f827801780f81f801780f81b800280f80f80027b77ff80007ab80f800a7a97ff80007a87ff80007a7fff80007a7bff80007a79ff80007a78ff80007a787f80007a783f80007a782780177a77ff800079f827801779f81f801779f81b800379f80f800379b80f800179b8078002797827800979780b800279780780027977ff80007937ff800178f85f800978f82f800978f827800978f81f820978f81f800978f81b800178f80f810278f80f800178f80b800278f807800278f7ff860278f7ff830278f7ff820278f7ff810278f7ff80027477ff800073b80f80087397ff80007387ff8000737fff8000737bff80007379ff80007378ff800073787f800073783f8000737827800d72f827800d72f81f800d72f81b800272f80f800272780f800072780780027277ff800072180f800172080f800072000f800071fc0f800071fa0f800071f90f800071f88f800071f85f800871f84f800071f80f800171f807800271f7ff860271f7ff80027197ff80007187ff8000717fff8000717bff80007179ff80007178ff800071787f800071783f800071782780017177ff80007117ff80007107ff800070ffff800070fbff800070f9ff800070f8ff800070f87f800070f83f800170f827800170f81f800170f7ff800116f7ff80200ff7ff80900f781f80000f380f80000f17ff80000f07ff80000effff80000efbff80000ef9ff80000ef8ff80000ef87f80000ef83f80000ef7ff801708f7ff80f808781f800f08380f800f0817ff800d0807ff800d07ffff800c07fbff800c07f9ff800c07f8ff800c07f87f800d07f83f800d07f7ff804a07b82f800807b7ff830807b7ff8008077827820807781f8000077807820807780780080777ff8000073813810807380f8000073803810807380380080727ff800807180180080717ff8000070fff800807080080080707ff80000703ff8008070000000806ffff800006fdff800806fbffc00806fbff800006faff800806f9ffa00806f9ff800006f97f800806f8ff900806f8ff800006f8bf800806f87f880806f87f800006f83f840806f83f800006f83b800806f82f800806f827820806f81f820806f813810806f80f810806f80f800006f80b830806f80b800806f807820806f807800806f803810806f803800806f802800806f801800806f801000806f800800806f800400806f800000806f7ffe00806f7ffc00806f7ffb00806f7ffa00806f7ff980806f7ff900806f7ff8c0806f7ff880806f7ff840806f7ff830806f7ff820806f7ff810806f7ff800801f7ff80fa01781f802501380f80250117ff801e0107ff802400ffff802300fbff802300f9ff802300f8ff802300f87f802400f83f801e00f7ff806700b82f801e00b7ff831100b7ff801100981f800000881f800000801f8000007c1f8000007a1f800000791f800000789f800000785f8009007827821800781f8009007807821100780780110077ff86020077ff800200580f800900480f800000400f8000003c0f8000003a0f800000390f800000388f800000384f8000003813811800380f8009003803811200380380120027ff801f001fff8000001bff80000019ff80000018ff800000187f800000183f800000180180190017ff8008000fff801e000bff80000009ff80000008ff800000087f800000083f800000080080180007ff80080003ff801e0001ff80000000ff800000007f800000003f80000000000018
def c12_15:Cache:=bcb 9 37 5 3271557120 253 0x10c040000086010400043008008061804000010c0108000860080080c3004000021801100010c008008186004000043000300061800100030c0006001860002000c30000c0061800040030c0001801860000800c3000030061800010030c0000601860000200c300000c061800004030c0000181860000080c300000206180000002ba80080005d00040002e80000001590010010ac0008001560000000aab0020001550040000aa800c0005540040002aa0000001548000000aa20000005508000002a82000001540800000aa02000005500800002a80200001540018000aa000800055000000027a00200293c00100069e00000034ec004000a7401000053a00000029cc0080014e402000027200800013900300009c800c0014e4004000a7200000013880000009c20000004e080000027020000013808000009c02000004e008000027002200013801000009c00400014e001400027000800013800300029c000c0014e0004000a7000000053500100009a80000004d200000026880000013420000009a08000004d020000026808000013402000009a00800004d00040002680000001210010012900008003480000001a3e00200091e00800028f000000147600400123a80200051d20100028e8808001474204000a3a08200051d02100028e8088001474020000a3a00a00091d00400048e801800147400600123a00200091d00000048e4008001472000000a3880200011c40000008e100800047080000023820200011c10000008e040800047020000023808200011c04000008e010800047008000023802200011c01000008e004000147001400123800800091c00300048e000c00247000400123800000085f00000122e0018009170000004886000005c40003002e2000000170fe00000487e01400243f00500121f80000090f802c00487c01000003e00400001f00000000f402000007a00e00243d00400001e40000000f100000007840000003c10000001e04000000f010000007804000003c01000001e00580090f002800487801000243c00700121e00280090f001000487800700243c00300121e000000909c00000a048006005024000002811c00000808c02800404600a0020230000010110058008088020000044008000022000000010804000008401c0040420080000208000002102000001080800000840200000420080000210020000108008000084002000042000b001010005000808002000404000e002020005001010002000808000e00404000600202000000100f800000007802000003c00800001e00000000e804000007401000003900000001c40000000e100000007040000003810000001c04000000e010000007004000003801000001c00400000e0018000070000000016000002c08003001604000000b01e00000400e800000c07200000603880000301c20000180e080000c07020000403808000101800600000c000000004803000402400000201100c001808800000c04203000602100000301040c001808200000c04083000602040000301010c001808080000c04023000402010000201004c000808020000404003800e02000000700c0000008040000000000030002000000001
def c12_13:Cache:=.nd 2592079872 0 c12_14 c12_15
def c12_9:Cache:=.nd 285736960 8 c12_10 c12_13
def c12_1:Cache:=.nd 155193360 1 c12_2 c12_9
def c12_19:Cache:=bcb 9 36 4 5519836160 254 0xc781fc000c77ffc000c77efc000c77e7c000c77e3c000c77e24000c77e04001c77dfc000c71dfc000c70dfc000c705fc000c701fc000c6fffc000c6fefc000c6fe7c000c6fe3c000c6fe24000c6fe1c000c6fe04001c6fdfc001c27e04007c1fe04000c1fdfc000c1be04001c19e04001c18e04001c18604001c18204001c18004001c17f04001c17e84001c17e44001c17e24001c17e1c001c17e0c000c17e08001c17e04001c17dfc001c13e0c000c13dfc000c11e04000c11dfc000c10e04000c10dfc000c10604000c105fc000c10204000c101fc000c10004000c0fffc000c0ff04000c0fefc000c0fe84000c0fe7c000c0fe44000c0fe3c000c0fe24000c0fe1c000c0fe0c000c0fe08000c0fe04000c0fdfc00091be00006917dfc000913e08006913dfc00090fe0800690fe0000690fdfc0068abe000078a7dfc0008a3e080078a3dfc00089fe0800789fe0000789fdfc007897dfc000893dfc00088fdfc00083be00007837e00000837dfc000833e08007833dfc00082fe0800782fe0000782fdfc007827dfc000823dfc00081fe0c00181fdfc00181be00001817e00000817dfc000813e08001813dfc000811dfc000810dfc0008105fc0008101fc00080fffc00080fefc00080fe7c00080fe3c00080fe0800180fe0000180fdfc001183e0000617fe0000617fdfc006113e0000f10fe0000f10fdfc00f107e1c000105e00007103e1c000103e10007103e0c000103e02007103e00007103dfc000101dfc000100dfc0001005fc0001001fc0000ffffc0000ffefc0000ffe7c0000ffe3c0000ffe1c0000ffe100070ffe0c0070ffe020070ffe000070ffdfc0070a3e0000f09fe0000f09fdfc00f097e1c001095e00009093e1c000093e10009093e0c000093e02009093e00009093dfc000091dfc001090dfc0010905fc0010901fc00108fffc00108fefc00108fe7c00108fe3c00108fe1c00108fe1000908fe0c00908fe0200908fe0000908fdfc009087e1c000083e1c000083e0c000083e00000083dfc000081dfc000080dfc0000805fc0000801fc00007fffc00007fefc00007fe7c00007fe3c00007fe1c00007fe0c00007fe0000007fdfc000033e0000602fe0000602fdfc00602be20001027e20001027e1c001025e00007024e00002024600002024200002024000002023f00002023e80002023e40001023e28000023e1c000023e10007023e0c000023e02007023e00007023dfc000021e00001021dfc001020e00002020dfc0020206000020205fc0020202000020201fc00202000000201fffc00201ff0000201fefc00201fe8000201fe7c00201fe4000101fe3c00101fe2800001fe2000001fe1c00001fe1000701fe0c00701fe0200701fe0000701fdfc007005e00001005dfc001004e00000004dfc0000046000000045fc0000042000000041fc000004000000003ffc000003f00000003efc000003e80000003e7c000003e40000003e3c000003e02001003e00001003dfc000001e00000001dfe001001dfc000000e00000000dfd001000dfc0000006000000005fc8010005fc0000002000000001fc4010001fc000000000000
def c12_20:Cache:=bcb 9 37 5 8867807232 254 0x2edc00000175e010000baf0000005d38100002e9c02000174e000000ba30080005cf8060002e7c000001736010000b9b0000005cc8000002e6000000172f000000b974000005cb9000002e5c40000172e100000b970400005cb8060002e5c02000172e00000090f008006c83804003641c00001b13e01001d89700800ec4b800007623c0a001111e04000088f010000447804002223c000001116020000889000000444000000221e00000110e800000887200000443880000221c20000110e080000887028004443810002221c04000110e010008887000004417804006e09c02003704e00001b81f028004c0f810000207c04000103e01000981f00000040d808000606400000503000000281780000140ba00000a05c80000502e20000281708000140b820000605c0a001302e040009817010000c0b804002605c00001301e05000180f020000407808000203c02000301e00000080b010000404800000202000000100f000000807400000403900000201c40000100e100000807040000403814000601c08000300e020000807008000c038000005efc020016f6e01000b7b7000005bd980c0001ec4020004f600100037af808001bd7a04000debc820006f5e2100037af0880013d78240005ebc0a000ef5e0400007af01c0003d78080001ebc02000ef5e0000007ab0180003d58080001ea4020004f520000027a8008001bd4000000de9e020006f4f0000037a7408001bd3a00000de9c820006f4e4000037a7108001bd3880000de9c220004f4e1000027a7048000bd38200005e9c0a000ef4e0400077a701c0003d380c0001e9c040000f4e0100077a7000003bcf8040005e7c000000f2e020000797008000bcb8000005e44020000f2001000078f8080003c7a040001e3c820000f1e21000078f0880003c78240001e3c020002f120100007890000003c40040001e20000000f0f0100007878000003c3a040001e1d000000f0e4100007872000003c38840001e1c400000f0e1100007870800003c38240001e1c100000f0e010001787001000bc38004005e1c001002f0e000401787000100bc38000405e1c00000221e00000b0ff00800407f80000003dc0800001ee0200000f700800407b800002027c00003212602000208f028003847804004823c00000e10e05000008702000004380e000821c04000410e01000b08700000583f81000001fc0200040fe00000007900000003c00000001de0000000ee80000007720000003b88000001dc2000000ee08000007702000003b80800001dc0200040ee00000202f00000c811808000408400000404000000201f80000100fa00000807c80000403e20000201f08000100f820000407c0a001003e01001001f00000400b814000005c08000002e03800101701000080b804002005c00001002601000300f028000807810000403c04000001e01800300f008001807800000402c040002016000001009000000804000000401e00000200e800001007200000803880000401c20000200e0c0002007040000803818000801c0a000000e040042007020000003808008801c04000200e018002007008001003800030801c0000c400e0000420070000110038000008004000000000000000
def c12_18:Cache:=.nd 8867282944 0 c12_19 c12_20
def c12_22:Cache:=bcb 9 39 6 12012489728 254 0x28b0048004515ffd00c2a2bffa0005454004015a8a7fe802bd14ffd0017a2800200013f000400027d00480054f9ffd00c39f3ffa00073e4004015e7c7fe802bcf8ffd00179f100200013e100400027c10080004f810100009f010200013e010400027c01080004f801100009f000200013d7ff400067abfe8004cf500100499e9ffa00933d3ff400267a00080214f400100009e7ffd00053cfff4010a79ffe80014e000100009bc0120011377ff4030a6effe80014dd001004d9b9ffa009b373ff400366e40080004dc40100009b8402000137040400026e04080004dc04100009b8042000137004400026c00080004d7ffd000286fffa000306fff400060cffe8000418ffd0000830ffa0001060ff400020c0fe80004180fd00008300fa00010600f400020c00e800041800d000082fffa000295bff8001d2affe800025500000074a9ffa0000950000001d29fff0003a53ffd0007475ffc00128e7ff400051c8000004238ffd000047000000108dfff800211bffe8004235ffd0000469ffa00008d000400051a0000000a33ffe0001467ffa000287bff800210efff0000a1dffd000143a000000e873ff400010e0000003a1bffe0007437ffa000e85bff800050afff0000215ffd000042a0000002853ff400010a3fe80002143fd00004283fa00008503f400010a03e800021403d000042803a000085003400010a0000000a13ffe0001427ffa00025cbff4002cb8000000596fffd000b2adffa00445500000050a9ffe800a1537fd00072a5ffa000e547ff40000a83fe80001503fd00002a03fa00005403f40000a803e800015003d00002a003a00005400340000a80004003950000000729fffa000e4ebff400949c000000b137ffd001626effa00164dbffc00289b7ff0005136ffd000a26c00a00024d800400009b0000004935ffd000126a00a00004d400400049a8000004934ffd0001268ffa00044d0ff400089a0fe80011340fd00022680fa00044d00f400089a00e800113400d000126800a00004d000400009a00040041340000008267ffe00104cfff8002099ffe8004132ffd0001263ffa00004c1ff40000981fe80001301fd00002601fa00004c01f400009801e800013001d000026001a00004c0000000497ffe800091effd0016238000001246fff400248dbfe800591b3fd00042363fa000846c3f400108d83e800211b03d000423603a000846c034000c8d803800111b0020002235ffe001446bff800288d004000111a0050002234004000246800400048d0000005119ffe8002233ffc0004467ff400088c80380001190050001232008000246400400088c8000004118fff0001231ffa000446200000088c3fe800111840000022307fa000446080000088c0fe800111810000022301fa000446020000088c03e8001118040000223007a000446008000088c00e8001118010000123001a000246002000048c00380009180050001230008000446000800088c00080011180008009230000001245fffc00248bfff0004917ffd0009075ffe00020e800000041cffe8000038ffd000007000000020dfffc00041bffe800081efff000003c0000000077ff400000e7fe800001c0000000037ffe000006fff400000cfff8000019ffd0000031ffa000006001400000c0008000018000000002fffe000005fff40000017ff80000020000000003ffa0000003ffc0000007fe80000000000000
def c12_23:Cache:=bcb 9 42 7 17599303680 253 0x29bfff80082a6fffe0000a997ff80000a65002000229920000000a647fe00002990ff80000a641fe000029903f80000a6407e000029900f80000a6401e000029900380000a64006000029900080000a640000003a98fff80000a603fe000029807f80000a600fe000029801f80000a6003e000029800780000a6000e000029800180000a5fffe00002837ff80017a007fe000267ffff8004a9fdffe000227c9ff800119f1ffe0019e7c200000099f07fe0000a7c0ff800089f01fe000227c03f800089f007e000227c00f800089f001e000227c003800089f0006000227c000800029f00000000a7bfff800129ee7fe000027b7ff800089e3ffe0011a78c00800099e2ffe0000a78a00000099e27fe00006788ff8000a9e21fe0002e7883f8000b9e207e0002e7880f8000b9e201e0002e788038000b9e20060002a78800800019e20000000a787ff800109720000000659bff800009640020000a5900000002962ffe00002587ff800018e20000020e387ff800838e1ffe0000e000000000b7feffe00001ff9ff800007fe00000221ff800000007fdffe00221ff7ff800087f200000065fc401000027f0ffe00609fc3ff800027f08000021dfc1ff800807f07fe00001fc000000927f00000001dfbfff8008b7efffe0002dfb9ff800007ee3fe00001fb87f800007ee0fe00001fb81f800007ee03e00001fb807800007ee00e00001fb801800007ee00000209fb800000007edffe00209fb7ff800027e400000065f8c01000017e2ffe00605f8bff800017e280000221f89ff800807e27fe00001f8900000017e220000009f8840000027e208000009f8810000027e202000009f8804000027e200800009f8800000907e200000021f87ff800887e1ffe00021f82ff800027e03fe00005f807f800017e00fe00005f801f800017e003e00005f8007800017e000e00005f8001800017e00000020df8000000017dfffec0009f7fff800827dfffe00009f5000000877d3ffe00201f4fff800007d23fe00001f487f800007d20fe00001f481f800007d203e00001f4807800007d200e00001f4801800007d200000205f47ff800807d1ffe00001dd3ff80000773ffe00021a0dff80025681fff80059a07ff80016673ffe000259cc0000001672ffe000099ca00000026727fe000099c8ff800026721fe000099c83f8000267207e000099c80f8000267201e000099c80380002672006000059c80080001672000000099c7ff80009610ffe0001d80bff800096000020000580000000005ffffe0000d7d3ff800085f2000000017c7ff800035f0ffe000057bfff80002574fff0006d5cfffc001b573ffe0006d597ff8000b4e400000000fc3ffc00033effff0000cfbfff80003373ffe00004d97ff80002364ffe00000d90ff800013641fe00000d903f8000036407e00000d900f8000036401e00000d90038000036400600000d8fff800012827fe0006c9d1ff8001d2727fe000249c80080002272000000089c7ff800032667fe0004c99000800022640000000c98fff800032628000020898a00000022627fe80008989ff800822627fe0000898900000012623fe0000498880000002621fe0000098840000002620fe00000988200000026207e00000988100000026203e00000988080000026201e00000988040000026200e00000988020000026200600000988000008226200000008987ffa0002261ffe00208987ff800022007fe000047c9ff800021f07fe000047bfff800011e47fe00000787ff800001e07fe0000077fff80000174ffe0000059bff80000164ffe0000059000800171640000000c563ff80000154ffe000000000000000
def c12_21:Cache:=.nd 17481863168 0 c12_22 c12_23
def c12_17:Cache:=.nd 12012488704 0 c12_18 c12_21
def c12_26:Cache:=bcb 9 43 8 40013664256 254 0x3447ffc000ee88fff0001dd04fff00037a07ffe0006f40fff8000de107ff0000bc12ffe00033821ffc0001f0400000001607fff0000bc04ffe0003380400000007007ff800046007ff00001b90ffe0000f70600000002e0bff80004c827ff000009020020002f2040000000a407ff8000547b7ff000008f4000000071e7ffc0002e3cbff8000040ffff00090811ffe001f10220040003e0420000007c083ff000098103fe0001b0203fc000360403f8000640803f0000c81003e0001902003c000320400380006c080030000d8100000001301fffc0012a00fff8007d401801000258028000004b004ffc00046008ff8000f4010ff000248020fe000470040fc0008e0080f80011c0100f0002380200e0004900400c0007a008000000c400fff0006780080000013000ffd0004a001ff800014001ff000088001fe000110001fc000220001f8000440001f0000880001e0001100001c0002200001800044000000011180000000004fffffd00049fffff800893fffff000127f5ffe00100fea0040008dfd20000011bfa3ff0000f7f43fe00036fe83fc00085fd03f80010bfa03f000217f403e00042fe803c00085fd00380010bfa0030001b7f40000002efe7ffc00119fcbff800013f93ff400107f27fe00002fe400000445fc800000013f8fff400107f1ffe00220fe3ffc00041fc0ff80000bf80ff000017f00fe00002fe00fc00005fc00f80000bf800f000017f000e00002fe000c00005fbfff880053f7fff0800a7efffe08014fdfffc08029fbfff808053f7fff0080a7efffe00014f3bffc00021e3fff8000e3c73ff0000878dffe00004f03ffc000c1e01ff8000bbc01ff000087801fe00002f001fc00005e001f80000bc001f0000178001e00002f0001c00005e000180000bbffff0000a77dffe00002ee7ffc000a1dcc00800053b97ff0000377280000000ee4ffc0005ddc8ff80004bb90ff000037720fe00006ee40fc0000ddc80f80001bb900f0000377200e00006ee400c00011dc800000003b8fff0000b76fffe00004dea000000016380000086ac6fff0010d58dffe0001ab00000004755ffff8008eabffff0001d57e3fe00000afc3fc000015f83f800002bf03f0000057e03e00000afc03c000015f803800002bf0030000057e00000210afbffc004215f7ff800042b90000011b571ffe00236ae3ffc0006d5c0ff80000ab80ff000025700fe00004ae00fc000095c00f800012b800f0000257000e00004ae000c000095c00000084ab7fff0010956fffe00012ac80000042d58fff80085ab1fff0000b5623fe00002ac43fc000095883f80001ab103f0000356203e00006ac403c0000d5880380001ab100300002511ffe00002a07ffc0000107fff800012097ff00000411ffe00002821ffc000010400000000a07fff00001404ffe00000807ffc00001003ff800001fffff000003a0ffe00016725ffc00064e43ff800039c8001000003900000000471fffc0002ce3bff800001c180000000382ffe0001070400000004e07ff80004188fff00000303ffe00000504000000005ffff80000088fff000091057fe0002e207fff0005c40fff8000b8817ff000001020020001220400000024407ff8000487b7ff000000f5ffe000281e7ffc000203cbff80000078fff0000001fffe0001c023ffc00048041ff800000080000000900fffe00006008ffc0000000fff80007801801000080023fe000040043fc000080083f8000100103f0000200203e0000400403c000080080380001001003000020020020000200400000040007ff80001000400000000007fe80004000ffc00000000ff800000000ff000000000fe000000000fc000000000f8000000000f0000000000e0000000000c00000000000008480000000009
def c12_27:Cache:=bcb 9 44 8 85949677568 253 0xc0d01000000c0d00800000c0d00400000c0d00200200c0d00200000c0d00000200c0d00000000c070020020ac0700000203c0700000003c0620000000c0610000000c0608000000c0604000000c0602000000c0601000000c0600800000c0600600201c0600400000c0600200601c0600200201c0600200000c0600000601c0600000201c0600000001c0000200209c0000000203c0000000003bff20000000bff10000000bff08000000bff04000000bff02000000bff01000000bff00800000bff00600202bff00400001bff00200602bff00200002bff00000602bff00000202bff00000002bd780000019bd080000019b5e00000000b5700000000b5600000000b5000000000b4e00000000b1600000009b0f00100000b0f00000008a0e000000009d7000000f89d0000000fa9cf000000679c9000000809c82000001b9c8100000219c8080000219c8040000219c8020000219c8010000219c8008000219c80040001b9c8000000469c70000001094f0020000094e00000002948002000009470000000090e00000017907000000148cf001000198c8001000198c7001000088870000001b3d7000000163d0c00000163d0000c00093d00000000935e4000000735740000009356000000013504000000734f0000000134e400000013250000000b31e0000001a31d00000007317000000193168000000931640000009316200000023161000000231608000002316040000023160200000231601000002316008000023160040000131600000009315000000013100000000b30f8020000030f8000000730f4010000030f4000000730f2000000130f1000000230f0800000330f0400000330f0200000330f0100000330f0080000330f0040000230e000000012d7800000192d0800000192cf800000082cf002000002cf001000012cf000000082c98000000b2c8002000002c8000000002c78000000128f801000002888010000020f0010000020e8000000220e400000021d74000001b1d04000001d1cf400000091c9400000131c8600000091c8001000031c8000600031c8000000031c7400000021c70000000214f402000001484020000010e400000010d7000000f80d0000000fa0cf802000250cf401000250cf2000001e0cf100000240cf080000230cf040000230cf020000230cf010000230cf008000240cf0040001e0cf000000670c9000000800c8802000230c8401000230c82000001b0c8100000210c8080000210c8040000210c8020000210c8010000210c8008000210c80040001b0c8000000460c7802000090c7401000090c72000000a0c71000000b0c70800000b0c70400000b0c70200000b0c70100000b0c70080000b0c70040000a0c7000000100c2000000200c12000000b0c11000000f0c10800000e0c10400000d0c10200000d0c10100000e0c10080000f0c10040000b0c0300000120c02002000d0c0180000110c01001000d0c00c0000100c00800800c0c0060000100c00400400c0c0030000100c00200200c0c0018000110c00100100c0c000c000120c00080080d0c00040040d0c0000300080c0000200080c0000180080c0000100080c00000c0080c0000080080c0000060080c0000040080c0000030080c0000020080c0000018080c0000010080c000000c080c0000008080c0000004080c00000000808f00100000088001000000878000000308740000017087001000000810010000001500300009015000003090150000000900e0030001700e0000031700e0000001700700300014007000003140070000001400620000001006100000010060800000100604000001006020000010060100000100600800001006007000080060040000100600300008006001000000060000070800600000308006000000080000030000b0000000030b0000000000b
def c12_25:Cache:=.nd 68090333184 29 c12_26 c12_27
def c12_29:Cache:=bcb 9 44 8 137707651072 254 0xb10fc000090b0ffc000017b09fc0000f8b097c20000fb097c000009b093c10000fb093c000009b091c00000db090c00000db090400000cb090000000cb08fe00000cb08fd00000cb08fc80000db08fc40000db08fc200009b08fc100009b08fc00004ab07fc000008b02fc0000fab027c200025b027c000018b023c100025b023c000011b021c00001eb020c000024b0204000023b0200000023b01fe000023b01fd000023b01fc800024b01fc40001eb01fc200011b01fc100018b01fc000067ac9fc000006ac2fc000009ac1fc200001ac1fc100001ac1fc000001abc7c000000abbfc000008aba7c000000ab9fc000001a81fc100007a7b7c100000a7afc100009a08fc10000ba01fc100019a017c000002a00fc100007a00fc00000b9fa7c0000019f9fc1000089f9fc0000089c9fc0000069c2fc0000089c1fc0000019bc3c0000009bbfc0000079bafc0000019ba3c0000009b9fc000001941fc20000893b3c20000093afc200009900fc0000018fa3c0000028f9fc2000098f9fc0000038c9fc00000b8c2fc00001a8c1fc2000078c1fc1000078c1fc0000078bbfc0000198bb1c0000018bb0c0000028bb040000028bb000000028bafe0000028bafd0000028bafc8000028bafc4000028bafc2000098bafc1000098bafc0000098b9fc0000018b4fc00000b8b41c0000028b40c0000038b4040000038b4000000038b3fe0000038b3fd0000038b3fc8000028b3fc4000018b2fc000001881fc10000787afc100009879fc000003873fc100008807fc30000b807fc00030b807fc00000b800fc300022800fc000314800fc0000147f9fc3000257f9fc0003167f9fc0000167f91c0000017f90c0000027f9040000027f9000000027f8fe0000027f8fd0000027f8fc8000027f8fc70000b7f8fc4000027f8fc30000a7f8fc1000017f8fc0007087f8fc0003087f8fc0000087f2fc3000167f2fc0003097f2fc0000093c2fc0000073093c000007308fc200001308fc0000013023c2000013023c000009301fc200002301fc0000032c9fc0000092c2fc0000172c1fc2000092c1fc0000092bc3c0000002bbfc0000142bafc0000082ba3c0000002b9fc000000290fc000008289fc00001c288fc200008288fc000002282fc0000302823c1000092821c0000012820c0000012820400000128200000001281fe000001281fd000001281fc800001281fc400008281fc200017281fc100002281fc00000a2817c0800012817c000000280fc200008280fc080001280fc00000127bfc00002827b7c20000027b7c00000027b3c10000a27b1c00000427b0c00000327b0400000327b0000000327afe00000327afd00000327afc80000327afc40000927afc20001727afc10000327afc00000b27a7c08000227a7c000000279fc200209279fc200009279fc080002279fc000202279fc0000022791c0000002790c0000002790400000027900000000278fe000000278fd000000278fc800000278fc400000278fc00000020ffc000017208fc200009208fc00004a207fc000008201fc200011201fc0000672017c2000092017c0000022013c0000022011c0000082010c0000082010400000820100000008200fe000008200fd000008200fc800008200fc400008200fc200002200fc0000121fffc2000001fffc0000081fafc0000461fa7c2000091fa7c0000021fa3c1000091fa3c0000011fa1c00000a1fa0c00000b1fa0400000b1fa0000000b1f9fe00000b1f9fd00000b1f9fc80000b1f9fc40000a1f9fc2000011f9fc1000021f9fc0000100c1fc2000010bafc200001081fc20000107afc200002079fc200001079fc000001073fc200000072fc000000071fc200000007fc200200007fc000200007fc000000000fc200208000fc000201000fc0000010001c0000000000c0000000000400000000000000000
def c12_30:Cache:=bcb 9 45 8 186042548224 253 0x1489000000f8a410000007d42240000004a1040000001f081000000027e4000000093f0400800001f820000001ef89000000007c1000000003e0400000001ef600000000f79000000007a400080005bd0400400065e7400200032ec00000000175c800800003ae400000001b020040000ed7a002000096bc80000000b4e4000000599048000003ac81000000035e4000000042f04008000017820000000eb89000000f85c10000007d2e040000019d6f600000100b7a2000001b5bd08000010ade8200000856f408000042b7a020000215bd00800010ade8020000856f400800036b7a000000465bc800000082d040040000167400200000ac00000001755c8000000a26040080006d2f40040003a9790020000949c80000000a2240000003d1040000001e881000000093e4200000041f0500800000f8280000012782400000003c0801000009e0400400040f020000000477b400000003bd001000001de800000000ef280000000779000000003a8000000481d24000003e0e910040001e748800000093a4200800079d2080000034e902000001a7480800000c3a4020000061d2008000030e90020000187480080000d3a4002000069d2000800024e9000000094742000000fa3a0c01000129d0600000060e828020004a7412000001e3a0880000121d042000008ce8208000046741020000233a0808000119d0402000090e820080003c741002000113a0800000339d0200800024e8100100022740800000023a0100000041d0040000020e8010000010740040000083a0010000041d0004000020e8001000010740004000083a0001001091d0000800008e8000100024740000002123a0000000091cec00000200e750040004673a8000001739d200800119ce88000006ce742000004273a0800002139d020000109ce808000084e740200004273a0080002139d0020000d9ce80080003ce740000008c7398008001139cc00000011ce400800840e72004000027390010000239c800400081ce400000840e72000000207382000000139c080000009ce020000004e70080000027380200000139c008000009ce002000004e70008000027380001000a39c000040051ce000010028e70000040147380000100a39c000004051ce000000028d9e0000001c6c800000012363c00000049b1c0000000cd82004000006c10000000f360400000081b0100000004d80400000046c010000002360040000011b0010000008d80040000046c001000002360004000011b0001000008d80000000046bf0020000035f800000011ae800000000d73004000006b98000000e35ca00800041ae500000000d72400000006b91000000035c840000001ae410000000d72040000006b90100000035c804000001ae401000000d72004000006b9000000002bd2010000015040080006ca740040003a5398000000229ca000000114e400800024a7200000006533002000132994000000194c80000000ca62004000045310000000226380100103131c0000081898e0000000c4c00020020f2600000010793000000003c97e400000004bf1000000025f8400000012fc1000000097e040000004bf0100000025f8040000012fc0100000097e0040040e4bf0020000025f8000010392fc0000001c9720040041e4b90000020f25c8000000792e080000004970200000024b80800000125c0200000092e008000004970020000024b80080000125c0030010492e00100000497000400c124b80020020925c0010000012e000001824970000004124b8000000092590010010312c8000008189640000000c4b1200000012588800000112c420000008962080000044b1020000022588080000112c402000008962008000024b100200000258800000038224000000241040000002e081000000090080000000700240000004801000200012008000000030012000000000080000003c0008000000000000000002
def c12_28:Cache:=.nd 185354682368 32 c12_29 c12_30
def c12_24:Cache:=.nd 137707520000 0 c12_25 c12_28
def c12_16:Cache:=.nd 40013661184 2 c12_17 c12_24
def c12_0:Cache:=.nd 5519835168 1 c12_1 c12_16
def cache12:=c12_0
end A146126Cert
namespace A146126Cert
theorem Cache.ZI {f:ℕ→ℕ} {k v:ℕ} {l r:Cache}
    (hv:(f k == v)=true) (hl:l.check f=true) (hr:r.check f=true) :
    (Cache.nd k v l r).check f=true:=by simp only [Cache.check,hv,hl,hr,Bool.and_self]
private def VW:table12=(List.range 6).map (masks 10):=by decide +kernel
private def data12_eq:data12=maskData 10 table12:=by decide +kernel
private def v12_4:c12_4.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_5:c12_5.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_3:c12_3.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_4 v12_5
private def v12_7:c12_7.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_8:c12_8.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_6:c12_6.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_7 v12_8
private def v12_2:c12_2.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_3 v12_6
private def v12_11:c12_11.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_12:c12_12.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_10:c12_10.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_11 v12_12
private def v12_14:c12_14.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_15:c12_15.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_13:c12_13.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_14 v12_15
private def v12_9:c12_9.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_10 v12_13
private def v12_1:c12_1.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_2 v12_9
private def v12_19:c12_19.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_20:c12_20.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_18:c12_18.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_19 v12_20
private def v12_22:c12_22.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_23:c12_23.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_21:c12_21.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_22 v12_23
private def v12_17:c12_17.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_18 v12_21
private def v12_26:c12_26.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_27:c12_27.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_25:c12_25.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_26 v12_27
private def v12_29:c12_29.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_30:c12_30.check (fun key => ckr 12 key bottom12)=true:=by decide +kernel
private def v12_28:c12_28.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_29 v12_30
private def v12_24:c12_24.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_25 v12_28
private def v12_16:c12_16.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_17 v12_24
private def v12_0:c12_0.check (fun key => ckr 12 key bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) v12_1 v12_16
private def ZB:cache12.check (fun key => ckr 12 key bottom12)=true:=v12_0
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
def trans12:=Uk data12
end A146126Cert
namespace A146126Cert
def tc12_5:Cache:=bcb 8 28 10 8240 97 0xb87a038b842892b83e0268083fe97cbed2e7cbb1057c82d337c7f1487c7ec797c7a0667c46ca77c3ec127c3e0367c3cc087c3c84378be9df78ba88478ba0b078b403e78829e7787e8b0787e0b6787a81a787a023787808d787403f78468f5784204d783e011783c083783a8117838050780004277fc80977fc04240fb48440bf4ac40bdd7640bb41a40bb0fd40834984081d98407f136407dc7a4045d10403dc21403d05b3d370833cfb1583cf70563cbf1d03cbcd4b3cbb0953cb70113cb40543c8315a3c80dcc3c7ccb63c780ba3c44d393c40c8f3c3cc113c3c0ab3c380603c08c833c00c113c0005538780023874000383c002383800137fc00204b9480047d4b00479416047903b044147f043d04900f94c800f501f00bd57300b947e00b907400b500a00b404d0081572007d4a8007d0b30079414007902300780a600454aa0041089003c093003941100380510000043
def tc12_6:Cache:=bcb 8 37 9 201019 97 0x17fddfde19bfeefdf08dff00e8846ff7fbe0237fa1fb4117fef0df0d3ff77f7865ff8074422ffbfdf0117fd0fda08b7f77ef845bf43f6822bfde1be1a5feefef0caff77ef8457f8074422bfbfdf0115fd0fda089ff786f868ffbbfbc327fddfbe113fe01d1089feff7c044ff43f68226fddfbe1137d0fda0897f786f868bfbbfbc325fddfbe112fe01d10897eff7c044bf43f68223fde1be1a1feefef0c8ff00e88447f7fbe0223fa1fb4111beefdf088de87ed0445fbc37c342fddfde1917eefdf088bf00e88445f7fbe0222fa1fb4110fef0df0d07f77f78643f80744221fbfdf0110fd0fda0885f786f8682fbbfbc3217ddfbe110be01d10885eff7c0442f43f68220fde1be1a07eefef0c83f77ef8441f80744220fbfdf01107d0fda0882ff86f86c17fbfbc340bde39a1905ef0dd1182f77f384817bbf54a00bdddee1103ef0df0d01f77f78640fbbf7c2207c03a21103dfef80881e87ed0440b80714a805c01aaba02dffe555816ff7a954083c37d28041dfde8e01ff0dd1c00ff7f384807bc7147c03de1aa8d01eefe54180f77ea94007bbbd48401a238a4d00d10d55300687f2a4c0343f54a201a1dea43000f0df4a00077f7a3800003c24a0000000ba
def tc12_4:Cache:=.nd 197162 191 tc12_5 tc12_6
def tc12_8:Cache:=bcb 8 40 8 234889493 97 0xb200f00bd0b200ef1b767261dffb507223e105cc7223e015c67222e1033f7222e00d4a7221e1eb3e7221e0fb9b7221e00b917221dffb507221df1b4e7203e1055d7203e0155d7202f1169c7202e115837202e103117202e025737202e013107201f207217201f1175a7201f10ecd7201f01ec37201e203107201e113197201dffb07720102000f7201011049720100203b7200e0eb007200dffb017200df0b023dfff0eb003dffeffb013dffef0b0239fff0eb0039ffeffb0139ffef0b0237fff0eb0037ffeffb0137ffef0b0235fff0eb0035ffeffb0135ffef0b0234fff0eb0034ffeffb0134ffef0b0233fff0eb0033ffeffb0133ffef0b02337ff0eb00337feffb01337fef0b0232fff0eb0032ffeffb0132ffef0b0232bff0eb0032bfeffb0132bfef0b02327ff0eb00327feffb01327fef0b02323ff0eb00323feffb01323fef0b02321001eb4d321000fbad3210000ba9320ffffb52320fff1b573201f2051a3201f115643201f025523201020722320101176b3201010ec43201001eb73200f2031b3200f11321320012004b32001110833200110014320010ff0b32001020723200100f2131fff2eb0031fff1fb0f31fff1eb0031fff10b2531fff0fb0931fff0eb0031fff01b2331fff00b0931ffeffb0131ffef0b020001e005110000000011
def tc12_9:Cache:=bcb 8 40 7 3221295872 97 0xa00077140ca000770d01a000770808a000080e80a000071bb5a000008600a000000e1fa0000006009fffff96399fffff91a49fffff19ab9fffff118b9ffffea1a19ffff780009ffff708009ffff690009fff880a8d9fff8802009fff8792ad9fff878a889fff878a099fff871aaf9fff87120f9fff870a819fff87080a60107708506000f78d306000f7152f60007804196000778c2b600077114b6000769941401f7f8000401f7f0801401f7e9003400787080a3fffff8c003fffff11003ffffe99023fff8000003fff7f88003fff7f80003fff7f10023fff7f08003fff7e980325ff870a8123ff870a8122ff870a8121ff870a81217f870a8120ff870a8120bf870a81207f870a812060770d11205f870a91203f870a812020778d2120207715202020770d112020000611201ffe9996201f870a912010770808200787080a2000f7151320007f959f20007f1d9e2000780400200077952d2000778c112000771d2b200077140b2000770d0120007708082000080e802000071bae20000086002000000e1620000006001fffff962a1fffff919e1fffff19a51fffff118a1ffffea1941ffff780001ffff708001ffff690011fff880a8d1fff8802001fff8792a71fff878a881fff878a091fff871aa21fff87120f1fff870a811fff87080a0000000054
def tc12_7:Cache:=.nd 3221295632 206 tc12_8 tc12_9
def tc12_3:Cache:=.nd 201458202 26 tc12_4 tc12_7
def tc12_12:Cache:=bcb 8 40 6 8590066200 97 0x803f87bf51802f87bf41801f87bf41800f87bf418007ffbe08800387be0a80003fc49280000404e5800003c8e6800000408c8000003c0080000004b2800000008880000000117fffffc8b97fffffc40c7fffffc0817fffffbe087fffc841407fffc7c7f57fffc47d007fffc4411e7fffc43d007fffc405387fffc402e37fffc3c6eb7fffc3c2cb7fffc38ae97fffbffa007fffbfbe007fffbf82007fff883f4c7fff883b007fff88036c7fff87ff487fff87ff097fff87c76f7fff87c30f7fff87bf417fff87be0a4fff83fa004fff83be014fff838204401fffc091401f87bf51400fffc091400f87bf5140000000a73fffffc4ae3fffc43d113fffc386e42007ffbe08200040008020003fc48a1fffffc2881fffff8691101f83fa00101f83be01101f838203100387be0a0fffc400000fffc3c2800fffc386820fff843a000fff83fe000fff83fa000fff83c2020fff83be000fff83860402ff87bf4101ff87bf41017f87bf4100ff87bf4100bf87bf41007f87bf41005fffc091005f87bf51003f87bf41002fffc091002f87bf5100200000a0001fffc4a7001fffc091001fc43d11001fc386df001f87bf51000f87bf410007ffbe08000387be0a00003fc49200000404e6000003c8e5000000408d0000003c0000000004b300000000880000000011
def tc12_13:Cache:=bcb 8 41 6 17196716812 97 0x100403b83918020000008c00fffd277a007f8704a3001fc382417fffe1c120bffbf0e0905ffbf870482ffcfc382417fe41dc0843ff0f0e0429ff80f70f24ffc03fc7e57fe01fc5f33ff00f00e31ff8077fe00ffc03bc7b27fe01de1c43ff00ef0c45ff80771772ffc03b870c7fe01dc1c0bff00ee0421ff80080880ffc0038af57fe00020003ff00001079ff80000000ffbfffc8387fdfffe2f1bfefffe27adff7fff0b96ffbfff4de87fdffdde803feffee0401ff7ff68a00ffbfc4024c7fdfe1ff003feff0f19b1ff7f878490ffbfc3c2097fdfe1c537bfeff0e183dff7f870482ffbfc3810a5fe01dc1c8afeff0e09451f7f7f7a008fbfbf810147dfdfa28220000ee0e44ffff8704a27fe03b83913fefe1c1289ff00ef0e98ff80770f6a7fc00000113fdfffa4f613efefef4009f7f7f02004fbfbf45001fffe1c1208ff3f0e09047f80770f043fbfff49c20fe41dc08407f01ef0e003f80f70f141fc03b85880fe01da4cc87effee04001fff7f7a000fffbf810107ffdfa28183f0f0e04281f7fff86000fbfff858007dfffa4c103efefff4001f7f7f82000fbfbfbd0007dfdfc28103efefe04001f7f7e920802bfc3824100dfe1c120804ff0e0904017f87048200803b8391003fe1c128800ff0e09040040770722001fc3825100001de1d000000ee1e9c00007707220000000011
def tc12_11:Cache:=.nd 17196716083 30 tc12_12 tc12_13
def tc12_15:Cache:=bcb 8 41 6 34393424410 97 0x1ffdf87bec1ffdfc3df60ffebe1efb07ff3f0f7d83ff8f87bec1ffc3ffdec47fe0e1ef62bff007f8825ff80040465ffc001e4337fe00010033ff00007701ff80000432ffc00000047fdfffffe47feffff9073ff7fffc38cffbfffe000ffdfffef623feff908181ff7fc7c775ffbfe23e407fdff11027bfeff887901ff7fc404b8ffbfe20131ffdff0f19affeff878497ff7fc38a68ffbfdffcc07fdfefef603feff7f0301ff7f883eccffbfc41d407fdfe200bb3feff0ffd91ff7f87fe89ffbfc3e377ffdfe1f0a3ffeff0f7d83ff7f87bd8abfbfffe008dfdfe1efb467eff0f7d830f7f83f98087bfc1dec0c3dfe0e0611ffffff8022ffff87bed17fdfffe008bfefe1efb45ff0000004cff7fffc4357fbfe21e48bfdff0e19ad7eff0f7d828f7f83f98047bfc1dec023dfe0e0600ffff0f7d827f9f87bec13fbfffe2011fdff0e190c9eff07f3004f7f83bd8027bfc1c0c00fffe1efb047f1f0f7d823f7fffc4021fbfe1c32187e1ffef6203f008000001f803fc40a0fbfffe10407dfffe18643eff7f7b000fff83f98007ffc1dec083ffe0e060c1f070f7b140f7fc3ff8007bfe1e10003dff0e18081eff0873000f7f83fd8007bfc1fcc003dfe0f06081eff077b000f7f838584013fc3df60805fe1efb0401ffff802200ff87bed1003fc3df60800ffff0044007f0f7da20000000020
def tc12_16:Cache:=bcb 8 42 6 68769816853 96 0xffd01e01333ff40780141ffd01dffb23ff40408200ffd010022d7ff403cbdc0ffd00f2077bff403c7dc0ffd00f117e3ff403c43a3ffd00f01eafff403c038bffd00ef2ea7ff40383ac0ffd00dffb03ff4037c2c0ffd00020033ff40007bc0ffd000110b3ff40004008ffd0000ff27ff4000082fffd00000f3fff40000001ffcfffffb2aff40780151bfd000000467f400000018fd000000060f3ffc3ac083cffeffb060f3ffbc2c480101e0054600400000117ff01e00545ffc00000117fd01e10599ff407805757fd00f1f745ff403bc7ab5fd000000053f4000000047d00dffb010f3ffc3ac043cffeffb010f3ffbc2c040100000004ff800000013fd01e01508ff403bc7832fd000000048f3ffc3ac023cffeffb008f3ffbc2c0201000000047f600000011fd01e015087f403bc78413cfff0eb004f3ffbfec013cffef0b0040400000010fd400000043f407805420fd00ef1e0c1f4877fec807d02e105001f40b8054a07d01e00d201f4077c75907d00dffb00103ffc3ac0040ffeffb04103ffbc2c303d0ffffb280f403c40c003d00f00d000f403bc74203cfff1eb000f3ffc3ec003cfff0eb000f3ffc02c203cffeffb000f3ffbc6c400901e0054402400000110050000000400c078015100300000044004078416000101e0159c004078015100100f1f74400403bc79e001000000440000000001
def tc12_14:Cache:=.nd 68753039637 1 tc12_15 tc12_16
def tc12_10:Cache:=.nd 34393424170 39 tc12_11 tc12_14
def tc12_2:Cache:=.nd 8590065978 50 tc12_3 tc12_10
def tc12_20:Cache:=bcb 8 43 6 137439085080 97 0x5ffff87bf519ffff0f7e831fffe1efd061fffc3dfa0c0fff83fa0081fff077c0303ffe0e081200ffffe048c01ff87bf51801ffff8123003fe1efd4600000000533ffffffc4b57ffff887a22fffff0e1bad7fffc3dfa0a7fff87bf4047fff0f7e8087ffefef80107ffc1fd0020fff83be0041fff070400807fe1efd05003fc3dfa09ffffffc4823ffff870d865fffe1efd049fffc3dfa011fffbfbe0021fff07f40043ffe0ef80087ffc1c100101ff87bf412007f0f7e823ffffff12087fffe1c3620bfff87bf4111fff07f40023ffe0ef80047ffc1c100081ff87bf411003f0f7e821ffffff12083fffe1c36204fff83fa0009fff077c0013ffe0e080020ffc3dfa08400f87bf4107fffff89040ffff0e1b0c1003ffdf0402000400080040007f891407fffff0a200fffffc34c81fffbfbe00023ff07f400047fe0ef80408ffc1c1018100387be0a01fff88000003fff0f0a0007ffe1c34100fff843a0001fff07fc0003ffe0fe80007ffc1e10100fff83be0001fff070c0800bffff0244017fc3dfa8802000000a0003ffff894e007ffff024400ffe21e88801ffc386de003ff0f7ea2005fe1efd04007fc3dfa0800bf87bf41000ff0f7e820017e1efd04001fc3dfa08002f87bf410003f0f7e820003e1efd040003ffdf040000387be0a000007f892400000101394000001e4730000000408c00000007800000000012c8000000004400000000011
def tc12_21:Cache:=bcb 8 50 9 1099511636016 97 0x240000005a800880000017283220000005a800840000017283210000005a800820000017283208000005a800810000017283604000005a800808000017283602000005a800804000f8f9b3601000205ca0f802008016813600802003c0ad802000f97506a00800203e6c4802000097292e007fffe7a000801ffff97003e007fffe5a000801ffff8f8096007fffe3a000800008016813600002003c0a680000800e810a000003e5f72e800000f17d77e000003c5a03e800000f0f0236000003c3a03f80000081f6a1200000205ef768000007a6e20e000001e5a0548000007901f32000001e3c0ba8000000972a0200000025a81280000001f2b2200000007a81f800000017adce00000005ca7e80000001721d200000005a80a800000016813600000003c0a680000000e8108400000020a2f100000007a03c200000020a2f080000007a03c100000020a2f040000007a03c080000020a2f020000007a03c040000020a2f010000007a03c020000020a22008000007a03c010003e3f85a00400080828ec00802001e0a9002008000015c008003e2145200200080fe1ac008000220a72002000087a084007fffe20023001ffff878024007fffe02013001ffff7f800800002001e093000008000010c000003e3f948000000f88da9c000003e1f036000000f08d3d4000003c1e083000000f000108000003bfe0420000008106a6000000203f936000000808bc4000000201e85b000000797e740000001e1e0ab0000007811a0c000001e0005500000008829fc00000021e8490000000102dc800000003e8b3000000008aaa8000000020889000000007824c000000000043
def tc12_19:Cache:=.nd 240518299930 17 tc12_20 tc12_21
def tc12_23:Cache:=bcb 8 51 9 3298534891808 97 0x600000003ea7ec000000079015800000007a85300000000e404e00000001c04247fffffffd40287fffffffa80507fffffff500a07ffffffea01407ffffffd402807ffffffa805003ffff0e0002007fffdfe001400ffffbc0004800000f80584900000100fd092000001e3d811400000003d4288000000072024fffffffff508840801fffe00a080003fffc014100000eff8020200000010516040000001e80907fffffffc014082007fff802810000ffff0050200003bfe0080400000041458080000007a0240ffffffff005010801fffe00a020003fffc014040000eff8020080000010516010000001e80901fffffffc014022007fff802804000ffff0050080003bfe0080100000041458020000007a02403fffffff005004801fffe00a008003fffc014010000eff8020020000010516804000001e809007ffffffc01400a007fff802801000ffff0050020003bfe008004000004144e008000007a02400fffffff0050010003e3f8210020007c04d86004000eff801c008001010524800802001e0ad0010040000152002000f88519000400101fc1100080020026b70010000441506002000087a02c003ffff100128007fffe1e009000ffffc04046001ffff7f800400001000f05300000200000930000007c7f20a000000f88dccc000001f0f8330000003c235e7000000783c11a000000f00020c000001dff0280000002041aac000000407f1fa000000808be6000000100f4218000001e5f9580000003c3c1740000007811ce4000000f000558000001dfe0600000000441560000000087a0ec0000000205b9800000003e87400000000456e400000000822cc00000000f0530000000000093
def tc12_24:Cache:=bcb 8 54 8 6597069837324 97 0x2a07ffff0d0901a80ffffc342406a01ffff0d0901a803fffc342406a003ffefdf400a800fffbf41006a003ffefc1402a8000003f47c4aa0000000e1112a7fffffc342445a1fffff0d0901683ffffc342405a07ffff0d0901680ffffc342405a01ffff0d09016803fffc342405a003ffefdf4006800fffbf41005a003ffefc140268000003f47c49a0000000e111267fffffc3424455ffffff0d0911487ffffc34240520fffff0d0901481ffffc342405203ffff0d09014807fffc342405200ffff0d09014800fffbf7d0012003ffefd04014800fffbf050092000000fd1f12480000003844491ffffff0d0911287ffffc342404a0fffff0d0901281ffffc342404a03ffff0d09012807fffc342404a00ffff0d09012800fffbf7d000a003ffefd04012800fffbf05008a000000fd1f12280000003844489ffffff0d09111ffffffc3824507ffffff0df809187ffffc34240460fffff0d0901181ffffc342404603ffff0d09011807fffc342404600ffff0d09011800fffbf7d0006003ffefd04011800fffbf050086000000fd1f12180000003844485ffffff0d0911087ffffc34240420fffff0d0901081ffffc342404203ffff0d09010807fffc342404200ffff0d09010800fffbf7d0002003ffefd04010800fffbf050082000000fd1f12080000003844481ffffff0d09110401003c341148100000f0d045104000003b411400fffffffd046003fffffc3866a00ffffff0e082303fffffc34114401fffff0e0908003ffffc382420007ffff0e0908000ffffc382420001ffff0e09080003fffc3824200003fff1e09140000fffbfbd0000003ffefe04090000fffbf7d0000003ffefd14090000003c37d1080000000fe1f7900000003b7d0fc00000000f111a00000000386de80000000000056
def tc12_22:Cache:=.nd 6597069779477 22 tc12_23 tc12_24
def tc12_18:Cache:=.nd 2336462218005 12 tc12_19 tc12_22
def tc12_27:Cache:=bcb 8 55 6 52913997095189 97 0x7408000000082fe810000000079fd0200000000007a03ffffffff6563f80400000011a80008000000034ff010000000069fd0200000000d3f90400000001a7f108000000034fe110000000069fc09fffe1d6053f813fffbfec1a7f027fff785854fe01801e005469fc0300000008d3f804007c0592a7f00800f082b54fe01001e015669fc020020210953f804004004a1a7f0080078fba34fe01000ef1e469fc0200000008b400060078015168000c00000022cff018000000059fd0300000000b3f9060000000167f10c00000002cfe118000000059fc0afffe1d6033f815fffbfec167f02bfff78584cfe01c01e005459fc0380000008b3f8060078415a67f00c00f00ab2cfe01801e005459fc03001e3ee8b3f806003bc79167f00c00000022afe000000000452000000000000a3fc000000000147f400000000028fe400000000051fc4000000000a3f8400000000147f01ffff875808fe03fffeffb051fc07fffde16123f800007c059247f000008084248fe000010012851fc00000000089400000000000127f800000000024fe800000000049fc800000000093f8800000000127f080000000024fe03ffff0eb009fc07fffdff6093f80ffffbc2c227f004000000224fe00001f016489fc000020210913f800000000111ff00000000022300000000000045fe00000000008bfa000000000117f200000000022fe200000000045fc20000000008bf80ffffc3ac017f01ffff7fd822fe03fffef0b085fc00003e02c90bf8000040421217f000008009422fe00000000044200000000000083fc000000000107f400000000020fe400000000041fc400000000083f8400000000107f01ffff875800fe03fffeffb041fc07fffde16103f800007c059207f000008084240fe000000000440fc000000000880000000000001
def tc12_28:Cache:=bcb 8 43 6 563224831336981 97 0x4200037bec081ffff7f58103fffeefb0207fffdc160400ffffc00180000ef8a8500000ee1e0d7fffffe000a7fffffc00047fffff800088000defb0107fffdfd6020ffffbbec041ffff70580801ffff000500003be2a1200003b87842ffffff80024ffffff000090001bdf6010ffffbfac021ffff77d8043fffee0b00801fffe0009000077c54220000770f082ffffff000447fffdfd6008ffffbbec011ffff705802007fff000440003be2a1080003b878409ffff7f58013fffeefb0027fffdc1600400fffc00108000ef8a8410000ee1e0c10043bdf6402000b80140040016f8a9408001df0d2010003bc3ac8200037bec002007ff7d9404000f0030008001de1a0010003b874201ffff8758003fffeffb0007fffdfd6000ffffbc2c201ffff77d8003fffee1b0c017fffe000801ffffc001002ffff8002003ffff0004005fffe0008007fffc001000bfff8002000ffff00040017ffe0008001fffc0010001fff800200021defb200001ffdf6500000b7c55200000f80b4c00001ef269800003c20a680000783cc000000f00ae600001e0052000003c00688000077c97900000ef899800001df050400003bdf6400000404200000007f916800000f1f70000001e20ef800003c3dc000000780bf000000f00e9000001de3d5800003bc38b0000077175400000dfeb0000001bdf60000003782c00000000801a0000000ef00000000021680000000008
def tc12_26:Cache:=.nd 563224831336980 9 tc12_27 tc12_28
def tc12_30:Cache:=bcb 8 59 10 563302140748053 97 0x7feb8003ffc6c18ffd70001781311dffae0002012aaffff5c0004023082ffeb80007c81c26ffd70000f883821ffae0001f1030bbff5c0003e06c6c7feb800044460edffd7000088111d7ffae00010218387ff5c0002040e1c7feb80004040c1bffd700008019153ffae0001001004fff5c0001e42e117feb80003c49c13ffd70000787d833ffae0000f02e203ff5c0001e0160bffeb80003bfec09ffd70000779f041ffae0000ef1e023ff5c0001de3606ffeb80000804087ffd700000108227ffae000001ff077ff5c000002408bffeb80000044070ffd700000087865ffae000000ff02fff5c000001f61a7feb8000000c093ffd70000000f851ffae0000001004bff5c00000016197feb7fffffffc02ffd6fffffffd825ffadffffff1b062ffdc2003c00a08dffb8400000001180070800f002823000e10000000045fffc2000000000bffd840000000017ff908000000002fff010000000005ffde2000000000bffb93fffc3ac007ff727fff7fd802ffee4fffef0b00dffdc3003c00a08bffb860000000117ff70800f082840ffee1001e01509dffdc2001e3ee08bffb84003bc781f5ff7000000000027fee00000000004bfdc00000000008ffb8000000000117f7000000000021fee000000000042fdc000000000083fb8000000000105f70000000000207ee000000000040bdc000002000400fb8000000000101772007fffd81402ee000ffffb02805dc0003bff60400bb8000004402d01770000007f81202edfffffffb02803dc0000040006807b8000007bc0000770000001005e00ee0000000f03c003c0003c00a08800780000000011000b00000000002001200000000004002000000000008003c000000000100071ffff875800000e3fffeffb004001c7fffde1602000382007801411000704000000022000e0001e105098001c0003c02a1a800380003c7dc1100070000778f05800060000000000400040000000000000000000000000
def tc12_31:Cache:=bcb 8 44 8 1125899907899680 96 0xbffeffff4029fff0ef13039fff00005028fff0ef13038fff000050283ff010050483feff0f00083feff0000083fefeff00083fefef1000801f000051a801effff4027fff1f01b397fff1010d157fff10017267fff010050d5fff00005225ffeffff4024fff0ef13024fff000050243ff010050443feff0f00043feff0000043fefeff00043fefef1000400f000051a400effff4023fff1f01b393fff1010d153fff10017263fff010050d2fff00005222ffeffff40223ff010050423feff0000023fefef10002007000051a2006ffff4021fff1f01b311fff1010d151fff10017261fff010050d13ff010050413feff000001003000051a1002ffff4020fff1f01b230fff1010d0c0fff100171f0fff010050c0bff0f0001e0bff0ef10130400020059d0400000f0330400000003203ffffff01203fffff101803ff1110d3c03ff101fc0003ff020053403feff1000003feff0100003feff0000003fefeff00003fefef200000bf000051200beffff402007f0000512007effff402005f0000512005effff402003f0000512003effff402002f0000512002effff402001f0000512001effff402001700005120016ffff402000f0000512000effff402000b0000512000affff402000700005120006ffff40200051f0fc1000051000513000300005120002ffff40200021f0f82e00020f0001700020ef100d0000100f81b000002005870000000f03400000000032
def tc12_29:Cache:=.nd 1125899907899664 18 tc12_30 tc12_31
def tc12_25:Cache:=.nd 563297845780757 0 tc12_26 tc12_29
def tc12_17:Cache:=.nd 52845277618453 1 tc12_18 tc12_25
def tc12_1:Cache:=.nd 137439084858 57 tc12_2 tc12_17
def tc12_36:Cache:=bcb 8 51 9 1125968626331941 97 0x5e0001fdff6aabc000073fed077800006ffdabaeffffff110c7ddfffffe1feb5bbfffffbfed54f800007075865effffff0eb1a2200001be3c2943fffffc0406687fffff7ff83d000000df1e141ffffffe020333ffffffbffc1e7c00006f8f0a0f7fffff010199efffffdffe0f3d000037c785279fffff8080ccf3ffffefff079e40001be3c213c7ffffc0406678fffff7ff83cf10000df1e0a1e1ffffe020253c3ffffbffc1e784000f0839a0f08000f010259e0801fde16643c10007805472782000f00186cf04000f107359e0800000208d3c0fffffffc42781ffff07d894f03fffe00b119e07fffbff6093c0ffff7c6c26781fffef7d808f0000fef0b281e00003c20f4e3c000078099e8780000f001910f00001d0257a9e000039e16423c000073bec84780000788c3b4f00000f107aa1e00001e045263c00003bffcb67800006f9720cf00000df0b2b9e0000000209a3bffffffffc9277fffff8102f4effffff00f449dfffffde165007fffffc000440ffffff7f7808180000df0e0182fffffe0000205000037c380809fffff800008120000df0e02023ffffe0000204400037c3806087ffff8000081040000000020207fffc1d600040ffff7fec00081fffeff5800103fffdf0b000200fffe0001a0401fffbfbc04080000f00b0e4100000f1080a8200001e02426040000000001a03fffff80008807ffffefef010080001be1c0300fffffc000040100006f8701001fffff000010020001be1c03003ffffc000040020000000010003fffe0eb000007fffbff600000ffff7fac00001fffef858000003fff0000d00007ffdfde0200000078058720000007884054000000f01213000000000000d
def tc12_37:Cache:=bcb 8 59 9 1132496976617744 97 0x7f400100001e809fe8001800041429fd000300007a027fa00040001050a7f400080001e809fe8000c00041429fd000180007a027fa00020001050a7f400040001e809fe8000600041429fd0000c0007a027fa00010001050a7f400020001e809fe8000300041429fd000060007a027fa00008001050a7f400010001e809fe8000187c04c13fd0000308082857fa00004001050a7f400008001e809fe80000c7c0485dfd00001878f802ffa000030f1000b7f4000061e02017fe800004400486ffd0000081082a5bfa00001001f00aff4000020020028fe800004003c015fd000008000808ffa000002f11b03ff4000003e25609fe8000007c0485dfd0000008906a3ffa0000011117c4ff4000002061a29fe8000004049f75fd0000008082857fa00000100121bff4000001e6189bfe8000003c87223fd000000790982ffa000000f1f005ff4000001e2461afe8000003c44c0ffd000000788005bfa000000f0330cff4000001e02601fe8000003c0402ffd0000001082a5bfa00000003054f7f400000005e81ffe8000000085615fd0000000102937fa000000020437ff400000003e80afe800000007c02bfd0000000092c27fa0000000114547f4000000020a14fe8000000040051fd000000007a027fa00000000f0057f4000000002023be90040000054357d2008000002009fb400000ef33153f6800000004a327ed00000000501efd300000000a889fa6000000004013f4a00001de46037e9400000005404fd2400007791811fa4800000015013f4880001de46047e9100000005404fd2100007791811fa4200000015013f4820001de46037e9040000005404fd202000080a811fa403ffff100003f4807fffe020007e900ffffc00000fd201ffff790001fa400001f02b1cbf4800002023a157e9000004009c4afd200000080a8357a0010000015092f40020000008023e80060000054247d000c00000200800000000f00004800000000000012
def tc12_35:Cache:=.nd 1129199516524832 192 tc12_36 tc12_37
def tc12_39:Cache:=bcb 8 50 9 2251800015020548 97 0x3ffe82001f84dfffa00f893cbbffe803c1f83efffa00effe0ffffe802043292fffa008091ed7ffe801e61083fffa00787e153ffe800222292fffa00088010bffe8000422c8fffa00010007fffe80001f84d7ffa00778e05dffe7fffe380817fa0000088804068002022001019fff87e0004067ffe018001019fff7fe0004067ffde38020ffe0000088683fe8020232000ffa00801188c3fe8002022080bfa0000088802068002022000819fff87e0002067ffe018000819fff7fe0002067ffde380207fc0000088681fe80202320007fa00801188c1fe80020220805fa0000088801068002022000419fff87e0001067ffe018000419fff7fe0001067ffde380203fb0000088680fe80202320003fa00801188c0fe80020220802fa0000088800868002022000219fff87e0000867ffe018000219fff7fe0000867ffde380201fa80000886807e80202320001fa00801188c07e800202208017a0000088840468002022000119fff87e0000467ffe018000119fff7fe0000467ffde380200fa40000886803e80202320000fa00801189003e800202208009a0008088000267ffe018000099fff7fe00001e88000221b007a00808c80001e80200461e007a000808820016801e1f80b005a007806090016801de3826003a01781381c00e803de5e20001a087f8f0dc0068204022ea001a08007e054006820001836001a07fffe02800681ffe3833001a0100138a4006802223263001a008811c38006801fe5e32001a001008a040067ffe3f8000019fff88602c0067ffe1f8000019fff80e0640067ffe018070019fff7fe0000067ffde58190000000008850000000000009
def tc12_40:Cache:=bcb 8 60 10 2253999910687232 97 0xff80800403c400bff80700403c400bff8070007bc4008ff807000404701fff8070003fccc2bff807000040942eff8070000405009ff80700003c400bff80400403c400bff80300403c400bff8030007bc4008ff8030004047016ff8030003fccc25ff8030000409428ff8030000405009ff80300003c400bff801000804702fff8010007fccd69ff8010007bc4007ff8010004409467ff801000440504bff8000183fc4009ff800000800a84bff8000004447030ff80000043ccce4ff8000003fcc828ff8000003fc4009ff80000008094f8ff800000080501eff800000004401aff800000000803eff8000000004010ff7fffffffcc03cff7fffffffc4002ff7ff000804715cff7ff000800edf0ff7ff000800607aff7ff0007bc4050ff7ff000444b572ff7ff0004447170ff7ff000440de47ff7ff00044050c8ff7ff0003fc4062ff7ff00008094d8ff7ff00008050aebf8ff400040541a800ff000044540d800ff00004410007f97f00004054207f90000008054007f90000000400007f90000000040007f90000000000007f8fffffffc80027f8ff00044474007f8ff0004409c247f8ff00008054085f7ff40004054145f7ff40004010093f7ff60004054143f7ff600040100901000004040004200fff004040004200fff0007c0003f00fff000044547e00fff000044100a00fff0000400042003ff0007c0408d003ff00040040a5003ff000044947b003ff0000445061003ff00004040890007f000044540c0007f00004410000003f000044540c0003f00004410000001f000044540c0001f00004410000000f000044540c0000f000044100000007000044540d00007000044100000003000044540d000030000441000000010008008cd4000010007c0000000001000444540f00000004044004d00000000804681a000000004408ccb00000000084548100000000084100000000000008000000000000004401a00000000004000000000000000803e000000000000000
def tc12_38:Cache:=.nd 2253998843363840 63 tc12_39 tc12_40
def tc12_34:Cache:=.nd 2251799947911701 20 tc12_35 tc12_38
def tc12_43:Cache:=bcb 8 60 9 3377716900405780 97 0x800087fffddf800800087fffdc1800800007fffdfd800800007fffddf800800007fffdc18007fffc7fffdfd8007fffc7fffddf8007fffc7fffdc18007fffa7fffddf8007fff98001ddf80b7fff8801fffd80a7fff8801ffdf80e7fff8801ffc180c7fff87fffe1d8007fff87fffdff8027fff87fffdfd8007fff87fffde18027fff87fffddf8017fff87fffdc38037fff80061ddf80b7fff8001fffd80a7fff8001ffdf80d7fff8001ffc18097fff8000202120d7fff80001fe46147fff80001e210097fff80001e0300b7fff80001e01e097fff80001de3e087fff80001de1e007fff80001ddf80b7fff80001dc5e077fff8000002020a7fff8000001e0087fff8000000220b7fff800000002027fff800000000137fff7ffffffe0087fff7ffffffd80a7fff7fffffe42077fff7fffffe20147fff7fffffe02017fff7fffffdf80d7fff7fffffc180940078801ffdf80b40078001ffdf80b400780003bdf808400780001e2101f400780001de3e2b40078000000222e40078000000000940077fffffdf80b003f8801ffff8ca003f8001ffff8bd003f80003bff88d003f80001dff8be003f8000002238e003f8000002007e003f7fffffff8bd001f8801ffe18c8001f8001ffe18aa001f80003be1883001f80001de18af001f8000000438f001f800000020c6001f7fffffe18aa00038801ffdf80b00038001ffdf80b000380003bdf808000380001e2101e000380001de3e2b00038000000222d00038000000000900037fffffdf80b00018801ffdf80b00018001ffdf80b000180003bdf808000180001e2101e000180001de3e2b00018000000222d00018000000000900017fffffdf80b00008801ffdf80b00008001ffdf80b000080003bdf808000080001e2101e000080001de3e2b00008000000222d00008000000000900007fffffdf80b00000801ffdf80b00000001ffdf80b000000003bdf808000000001e2101e000000001de3e2b00000000000222d000000000000009
def tc12_44:Cache:=bcb 8 60 8 4503669420593184 97 0xfffefc03100f00bfffefc01011e010fffefc01010f015fffefc010100011fffefc00112fd0dfffefc00111170dfffefc00102fc09fffefc001020c0bfffefc001020309fffefc001011308fffefc001010300fffefc00100f00bfffefc001002307fffefc00012f50efffefc00012e400fffefc000120512fffefc00011f500fffefc00011f402fffefc00011e400fffefc00011e010fffefc00011150efffefc000110406fffefc00010f502fffefc00010f015fffefc000100011bfff0001010f05fbffefc01010f05dbffefc001f0f050bffefc00100f063bffefc0001205b4bffefc00011f427bffefc00010f05da002fc00011f508803efc00011f514803efc00011e409801f0001011e042801efc01011e042801efc001f1e03f801efc00012f57e801efc00012e40a801efc00011e0428000fc00011f5087ffffc00011f5087fff7c00011f5087fff3c00011f5087fff1c00011f5087fff0c00011f5087fff0c00011e4007fff0400201031d7fff0400111f5097fff0000201fa127fff0000111031c7fff0000021f54a7fff0000002e0007fff0000001f0127fff0000001e0007fff000000100137ffefc002020b7b7ffefc00112fd287ffefc0011207bc7ffefc00021f522400f0001010000e400efc01010000b400efc00010000b3fff040011105023fff000002105063fff000000100003ffefc0002105142042fc00010f50120030000001e00020030000000f00020030000000000000befc00010f511005efc00011f514005efc00011e4090040fc00010f501003ffc00010f501003f7c00010f501003f3c00010f501003f1c00010f501003f0c00010f501003f0000001e000003f0000000f002003f00000000004003efc002010b12003efc00111fd19003efc00010f511002efc00100f00b002efc00010f00d001efc00011e00a000efc00010000900010000001e00000010000000f00000010000000000000000000001e00000000000000f000000000000000000
def tc12_42:Cache:=.nd 4503635060855296 0 tc12_43 tc12_44
def tc12_46:Cache:=bcb 8 59 6 9007200328487184 97 0x7fffff00040470bfffffe000808993fffffc001002323fffff8002002607fffff00040000bfffffe0007f998ffffffc00012053bfffff800023e807fffff000044552fffffe000088281fffffc00011040bfffff800021e807fffff000043c10fffffe00008129dfffffc00010141bfffff8000200a17fffff000040015fffffe0000788237ffffc00011055afffff800021e88c800ff000040141803ffe0000802a3003ffc0001005460003f8000200a0c0003f00004014180003e00008028300003c000100506000038000200a0c0000300004014180000000000780100000000000000dffffffffffe2033fffff0008006d27ffffe0008886c2fffffc0011017c57ffff800200005afffff000040019400ffe00008782480000000021055100000000002000200000000003c003ffffe0001082ac4010000100f1058801ff80201e2099003ff00003c413200002000880a84400000000201520800000000002000fffff0000805561041fe00008028220040000000f000400800000000000800fffffffc40000bffe0000802a200bffc0001005440103f8000200a080203f00004014100403e00008028200803c000100504010038000200a080200300004014100400000000780000800000000000800ffffffffe202001fff0008006d2003ffe0008886b4007ffc000100544005ff800200005800bff000040015000ffe000087820000ffc0000f104400040000001e000000800000000000000fffffff880000010000000f0000002000000000000003ffffffc4000000400000078000000800000000000000ffffffe200000010000003c0000002000000000000003ffffff100000004000001e0000000800000000000000ffffff8800000010000000000000018002221a000000200040000b0000000080878200000000101000540000000201e20a000000000007c0000000000000800400000000000f00000000000000201000000000000001
def tc12_47:Cache:=bcb 8 60 6 18014398509556023 96 0xfffffffffc03780fffffffffc03742fffffffffc03340fffffffffc03250fffffffffbfff8efffffffffbffb46fffffffffbff782fffffffffbff655fffffffffbfba51bffffffffbff7928800fffffbff781803ffffffbff791801ffffffbff79180007ffffbff78180003ffffbff78180001ffffbff78180000ffffbff781800007fffbff781800003fffbff781800000fffbc3240800000fffbbf643800000fffbbba468000000003bfd128000000000039a27fffffffffffc31400000fffbbf6402fffffffffbf64b2ffffffffbff6592007fffffc03252200000fffc4379d200000fffbc3640200000fffbc32401ffffffffc43798100401003bfba56100400003bfba531003fffffbfba53100001ffffffb82100000fffc3fb88100000fffbbfa400ffffffffc3fb960840fffffbff781080100fffbc3240080100fffbbf640080100fffbbba4000bffffffbff791005ffffffbff79100407ffffbff78100403ffffbff78100401ffffbff78100400ffffbff781004007fffbff781004003fffbff781004000fffbc3240004000fffbbf642004000fffbbba440040000003bfd1200400000000399a003ffffffbff791000bffffffbf64b000bfffffbff6550007fffffc032500003fffffbfba51000080fffbc3240000080fffbbf640000080fffbbba40000040fffbc3240000040fffbbf640000040fffbbba40000020fffbc3240000020fffbbf640000020fffbbba40000010fffbc3240000010fffbbf640000010fffbbba40000008fffbc3240000008fffbbf640000008fffbbba40000008000003980000004fffbbf640000004000003980000002ffffbf64b000001003c03250000001003bff655000001003bfba54000000fffbc7240000000fffbc3642000000fffbc3240000000fffbbfa42000000fffbbf641000000fffbbbe4300000000bfbf64b000000003c03250000000003bff655000000003bfba5100000000000798d00000000000000d
def tc12_45:Cache:=.nd 18014398509552412 9 tc12_46 tc12_47
def tc12_41:Cache:=.nd 9007200328486960 3 tc12_42 tc12_45
def tc12_33:Cache:=.nd 3377716900405520 11 tc12_34 tc12_41
def tc12_51:Cache:=bcb 8 61 6 36028797018972932 97 0x1007ffffffff8451801ffffffffc228c0001ffffffe110600007ffffff088300001ffffff8441800007fffffc220c00001fffffe1106000007fffff0883000000ffffbbf008000007fffdc181c000003fffed1c1a000000000f713a50000000003fc6628000000001fc478a000003fffee0c00800001ffff706003000000003b830b17fffffffffc18c8801fffffffefc484000020000788ba200000ffffbc3001000007fffddf8008000000000f1160200802007fe8e2c100400003ff47130801fffffffa3898400008000fe2108200002000071090100000ffffb870008000000001c42b02203ffffffe1104100201ffff77e00080100ffffb83000400807fffda380005ffffffffe1144017ffffffff08a200807ffffff844100401ffffffc220802007fffffe110401001ffffff0882008007fffff8441004001fffffc2208020003fffeefc00010001ffff70604008000ffffb47040040000003dc4e90020000000ff19680100000007f11d2007ffffffff84510006000001dc1858002fffffffe0c54000ffffffff7e200003fffffff47110000407fffddf800000203fffee0c00000101ffff68e00000040ffffbbf000000207fffdc1800000103fffed1c00000041ffff77e00000020ffffb83000000107fffda3800000043fffeefc00000021ffff70600000010ffffb47000000080001fe3200000023fffeefc00000011ffff70600000008ffffb47000000040001fe3200000013fffee0c000000080007f8c800000030003b830b000000801ffdf88000000400ffe0c54000002007fe8e28000000ffffbff000000007fffde1810000003fffeefc00000001ffff70e04000000ffffb83010000007fffda5818000000030ee0c2c000000007ff7e20000000003ff8315000000001ffa38880000000010019340000000007f199a0000000003c06090000000001de5058000000000ef1f240000000007717900000000003b87c00000000001dc1858000000000ed3f1c00000000000089c000000000000000
def tc12_52:Cache:=bcb 8 62 6 63050394783195413 97 0x28000000004004b16000003fffeffb01000000ffffbfec03000003fffeffb00b000000003bfecb2bfffffffffffb64a00800000003ad22800004000110074a00000ffffc3ec02800003ffff0eb00a00000000044018240100400fff0b58900400003ffc2d32400ffffffff0b4c9000020004004022400004000101020900000ffffc02c024000000001010588901000000000012200403ffff0eb00880100ffffbfec02200403fffef0b008300000000000112060000000000044810080000000001204010000000000481002000000000120400400000000048100080000000012040010000000004810000ffffc3ac02040003fffeffb08810000ffffbc2c42040000001f0164881000000040421a20400000010012a48100000000000112003000000effb2c800bffffffffed5200200000000eb408003fffffffc2d12000203ffff0eb00800080ffffbfec02000203fffef0b00800040ffffc3ac02000103fffeffb00800040ffffbc2c02000083ffff0eb00800020ffffbfec02000083fffef0b008000200004042002000043ffff0eb00800010ffffbfec02000043fffef0b008000100004042002000023ffff0eb00800008ffffbfec02000023fffef0b008000080004042002000013fffeffb00800004000404200200000c000effb2c800001004003ad0200000400ffffb54800001003ffc2d42000003ffff1eb00800000ffffc3ec22000003ffff0eb00800000ffffc02c22000003fffeffb04800000ffffbc6c32000000030effb2c800000004003ad0200000000ffffb54800000003ffc2d1200000000102083480000000040088d2000000000f207248000000003c45cb2000000000f10e248000000003c07882000000000f00e008000000003bfecb2000000000ef2e1c80000000000800e200000000001ef008000000000044122000000000010000800000000003fc2200000000000ef00800000000003ad020000000000020388000000000003c620000000000000087fffffffffffed51fffffffffff0b44000000000000012
def tc12_50:Cache:=.nd 54606420359782677 1 tc12_51 tc12_52
def tc12_54:Cache:=bcb 8 62 6 108086391057027371 97 0x2100001fffc3fe828400003ffe1ffa22100000fff7ffd4083fffffffe1ffa5a0a00fffff83fa818200403ffe00d502080100fff7ff9408200403ffdfef5020600003ff83fa9180bffffffe0fea4602007ffff83fa8180800ffffe0fea0602001ffff83fa81808003fffe0fea06020007fff83fa81808000fffe0fea06020000fff8035408080003ffdffe50a020000fff7fbd44808000000000004a01fffffffc43c9a807fffffff0ffca601fffffff83fa918002fffffeffe52e000bfffff83f9558001fffffe10d5420003fffff83bd518000203ffe00d502000080fff7ff9408000203ffdfef502000040fff8035408000103ffdffe502000040fff7fbd4080000fffff10f202000020fff8035408000083ffdffe502000020fff7fbd40800007ffff10f202000010fff8035408000043ffdffe502000010fff7fbd40800003ffff10f202000008fff8035408000023ffdffe502000008fff7fbd40800001ffff10f202000004fff7ff940800000ffff10f202000002fffbff94b800000400e10d54200000100383f955800000400e0ef552000000fff8075408000003ffe00e50a000000fff8035408000003ffdfff50a000000fff7ff9418000003ffdff050e00000000bbff94b800000000e10d54200000000383f955800000000e0ef545fffffffffc47c8d7fffffffff100c35fffffffffc07c497fffffffff01012dfffffffffc03e097fffffffff000821fffffffffbffe007ffffffffeffe52dfffffffffbfc6077ffffffffe11ea39fffffffff8476407ffffffffe10fa49fffffffff843a807ffffffffe10e909fffffffff8436407ffffffffe10d541fffffffff84028e7ffffffffe0ff919fffffffff83fa827ffffffffe0fe555fffffffff83bd513ffffffffe0fea480800fffff83fa81003ffffffe0fea44007ffffff83fa9100001ffffe0fea0400003ffff83fa81000007fffe0fea0400000ffff83fa81000001fffe0fea04000003fff83fa810000003ffe00d500000000fff7ff9430000003ffdfef518000000000000012
def tc12_55:Cache:=bcb 8 63 6 145242187495383072 96 0xfe00800ff800f021fc00001ff0000043f7fe40bfdfe3c007effc817fbfc3c00fdff902ff7f80001fbff201ff101fd03f7fe403fe2020e07effc417fbfc7800fdff882ff7f87801fbff105feff00003f7fe203fe203fa07effc407fc4041c0fdff842ff7f8f001fbff085feff0f003f7fe10bfdfe00007effc207fc407f40fdff840ff8808381fbff045feff1e003f7fe08bfdfe1e007effc117fbfc0000fdff820ff880fe81fbff041ff1010703f7fe04bfdfe3c007effc097fbfc3c00fdff812ff7f80001fbff021ff101fd03f7fe043fe2020e07effc057fbfc3c00fdff808ff880fe81fbff011ff1010703f7fe01bfe1e1e05feffc01800007810fdff803000007829fbff00600000004bf7fe00bfe3e2141feffc017fbfcb800fdff802ff7f8f805fbff005feff1e003f7fe00bfdfe20017effc017fbfc3c01fdff802ff7f80807fbff002020f0f02ff7fe00400003c087effc00800003c14fdff801000000021fbff001ff1f20b2ff7fe003fe3e23647effc007fc40bf4dfdff800ff8808b9bfbff001ff0f2fc27f7fe003fe1e4185feffc007fc3c80c9fdff800ff8788991fbff001ff0f10303f7fe003fe1e1e05feffc007fc3c08c7fdff800ff8017a9dfbff001ff002e403f7fe003fe0040a97effc007fc007d40fdff800ff800fa05fbff001ff001e403f7fe003fe003c087effc007fc00454efdff800ff8008209fbff001ff000f50bf7fe003fe001e0a7effc007fc000010bdff7ffff8007aa4fdff3ffff000f505f8fdffffe001ea8bf0fbffffc003d517dff8ffff8007a82fbff0ffff000f505f7fe0fffe001ea0beffc0fffc003d417dff80fff8007a82fbff00fff000f505f7fe007fdfe3c003effc00ffbfc3c037dff801ff7f8000cfbfefffff1f10b49f7fdffffe203fb13effbffffc4041f13dff801ff7f878003bff003feff0f00037fe007fdfe1e0002ffc00ffbfc3c0003ff7ffff878781607fefffff000f0640801ffffe003c0900ffc00ffc047d5d01ff801ff7f8f80003ff003feff1e00007fdffffe023eac0000000000000013
def tc12_53:Cache:=.nd 145242187494334496 19 tc12_54 tc12_55
def tc12_49:Cache:=.nd 108086391056966173 34 tc12_50 tc12_53
def tc12_58:Cache:=bcb 8 64 6 288232576786637312 97 0xffff9fe7fbffcd68ffff9fe7fbffc91bffff9fe7fbffc542ffff9fe7fbffc412ffff9fe7fbff880fbfff7feffc77c691bfff7feffbffc55281ff7feffc00055881ff7feffc00011980ff7feffbffc95680ff7feffbffc502807f8feffbffc541803f7ff3fc77c691803f7ff3fbffc551801f7feffc77c691801f7feffbffc5517fff87effbffc5417fff83effbffc5417fff81effbffc5417fff80effbffc5417fff806ffbffc5417fff802ffbffc5417fff800ffc7788897fff7ffffbfc00007fff7ffffbfbc4037fff7ffffbfb88067fff7feffc7bcad27fff7feffc78069a7fff7feffc77ca997fff7feffc4007627fff7feffc3fc9f17fff7feffc3c43117fff7feffc3b8cd13fff7ffffbfbc4001fff7ffffbfbc4000fff7ffffbfbc40007ff7ffffbfbc40005ff7feffc00054205ff7feffc00010803ff7ffffbfbc40002ff7fffffffc41902ff7fefffffc41802ff7feffc3bc40b02ff7feffc00095702ff7feffc00051502ff7feffbffc418023f7ff3fc000556023f7ff3fc000111020000000000001201fffff00000001201ffffeffc00455101ffffeffc00410801ffffeffc00001201ff7ffffc04055d01ff7ffffbfc040001ff7ffffbfc000001ff7feffc40474401ff7feffc4009ca01ff7feffc040558013f7ff3fbffc954013f7ff3fbffc50200ffbfeffbffcd5100ffbfeffbff881200ff800ffc3fc94200ff7ffffc03c94600ff7ffffbfbc80000ff7feffc400b4c00ff7feffc3fcdc400ff7feffc03c95400bf8ff3fc77c69100bf8ff3fbffc551007f8ffffbfc0000007f8ffffbfbc400007f8ffffbfb8800005f7ff3fc77c691005f7ff3fbffc551003f87f3fbffc541003f83f3fbffc541003f81f3fbffc541003f80f3fbffc541003f8073fbffc541003f8033fbffc541003f8013fc778889003f8003fbfc0000003f8003fbfbc402003f8003fbfb8804003f7ff5fc77c691003f7ff5fbffc551003f7ff3fc7bcad2003f7ff3fc78069a003f7ff3fc77ca99003f7ff3fc40075a003f7ff3fc3c4311003f7ff3fc3b8cd100003feffc3bc40b00003feffbffc4140000000000000010
def tc12_59:Cache:=bcb 8 44 7 576461302059246101 97 0x80000ef8a8280000770f045ffffff80024ffffff800047fffff8000440006f7d8041ffff7f58041ffff77d8041ffff70581400ffff800240000ef8a8240000770f042ffffff800227fffff8000240006f7d8021ffff7f58021ffff77d8021ffff705812007fff800220000ef8a8220000770f0417fffff800211ffff7f58011ffff77d8011ffff705811003fff800210000ef8a8210000770f0409ffff7f58009ffff77d8009ffff705810801fff800208000ef8a8208000770f0304010ef7d8804001700280040016f8a8a04000ef868804000ef0e98040006f7d8002007ff7d92020007801810200077868102000770e8a01ffff8758001ffff7fd8901ffff7f58001ffff7858901ffff77d8101ffff70d89005ffff8002003ffff8002002ffff8002001ffff80020017fff8002000ffff8002000bfff80020007fff80020005fff80020003fff80020001fff800200010ef7d8800007ff7d92000016f8a9100000f80b2c00000f7932700000f0828d00000f0798000000f00aad00000f0028800000f0019100000eff98000000eff58000000ef92ad00000ef898b00000ef828100000ef7d8800000ef068000000ef05880000080840c000007f91440000078fb87000007883a800000787b8100000780bb80000078072700000778f2b0000077870a00000777d9300000771723000006ff580000006f7d80000006f058000000008014000000077800000000082f00000000008
def tc12_57:Cache:=.nd 576461302059246100 17 tc12_58 tc12_59
def tc12_61:Cache:=bcb 8 57 6 576461371852460064 97 0x1003bf004040017801df8003e0004400efc00100238e0077e000088ae3003bf00004411b801df80002000bc000fc00100130a0007e000088286fffff0004004c37ffff8000220a1bfff7c00100130dfffbe000088286fffcf0004004c37ffe78000220a1bfff1c00100130dfff8e000088286fffc30004004c27ffe18000220a1bfff00002010a01fff800001082a6fffc0000007c007ffe00000020003fff0000000f001fff80000000800fffbf000807f097ffdf800402375bffefc001120d71fff7e00088fe16fffbf0004445ed7ffdf8000420b4b002fd001f0fa458017e800087aa28013f0007c3e914009f800021ea8a003fc00010f505001be000087a82800cf000043d4140063800021ea0a0030c00010f5050018000000f000800c0000003c0140060000000001a002fc001f1fa9d0017e000f8856a800bf00040bb114005f80020027697fefd00010f5087ff7ec00087a842ffbf000043d420ffdf800021ea105fefc00010f5081ff7e000087a840bfbf000043d4203fdf800021ea1017efc00010f50807f7e000087a8402fbf000043d4200fdf800021ea1005efc00011f52002f7e00008f20000fbf000043d42005e0002021e09002efc01010f0480177e000f8781000bbf000403c13005df8000240b7802efc00011f4440177e000087824007bf004047808003df8003e3c00001efc00012f55000f7e000097200007bf000047808001df8003e0004000efc0001115a00077e000088236003bf00004000f0003f800021ea100017c00010f5000009e000087a8000047000043d4000021800021ea0000104000f0f0000008000000f00000040000003c00000200000000008000fc80010f5080007e000f885040003f0004004c30000f800021ea100003c00010f5000000e000087a8000003000043d40000008001e1e0000000000001e0000000000000780000000000000001
def tc12_62:Cache:=bcb 8 65 6 578150426797416724 96 0xbf3ff804003c00c8df9ffc0200000014a00ffe010000080bf007ff00800003c197fbff8040000022dbfdffc02000000009fe00001000f00322ff000008000000517f5ff806003c00c8bfaffc03000000145fcfff01000000082fe7ff408000000417f3ff90400000020bf9ffc42000000105fcffe11000000082fe7ff048000000417f3ff814003be1c8bf9ffc05ffff0ec01fcffe02ffff7fe04fe7ff017fffbc3047f3ff804003e02ed3f9ffc02001e10685fcffe01000f00b4efe7ff008004042627f3ff804001e3f08bf9ffc02000ef1f7d7cffe000000000887e9ff000000000433f3ff807fffe1d801f9ffc03fffeffc00fcffe01ffff786027e7ff000004042423f3ff80000200261979ffc000000001107d1fe000000000863e7ff00ffffc3b001f3ff807fffdff800f9ffc03fffef0c047cffe000008084843e7ff000004004c3173ff8000000002207a1fc0000000010c3cffe01ffff876001e7ff00ffffbff000f3ff807fffde180879ffc000010109083cffe00000800986167ff000000000440741f80000000021839ffc03ffff0ec001cffe01ffff7fe000e7ff00ffffbc301073ff80000202121039ffc0000100130c14ffe000000000880681f00000000043033ff807fffe1d80019ffc03fffeffc000cffe01ffff78602067ff00000404242033ff80000200261811ffc0000001012808ffe000000078100280f00000000043013ff807fffe1d80009ffc03fffeffc0004ffe01ffff78602027ff00000404242013ff80000200261805ffc0400ffffc7802ffe0001877fe26017ff00003ffff1d00bff800003bff84005ffc00000f01fac02ffe0000077fe26017ff0000000447d00bff80000002015805ffbffffffffc7402000000000080c60080701004003b0a0040380002001d8500201c00001e0ec000100e000000100ae0080700000007c080040380000001d85001ffc04001000f0c00ffe020000880b6007ff00ffffc7b00003ff807fffe1f80001ffc03ffff0ec0000ffe01ffff80602007ff00000408244003ff80000202274001ffc0000011019400000000000008c20000000000000002
def tc12_60:Cache:=.nd 577588301479936032 8 tc12_61 tc12_62
def tc12_56:Cache:=.nd 576461370845831445 2 tc12_57 tc12_60
def tc12_48:Cache:=.nd 288232575712895488 16 tc12_49 tc12_56
def tc12_32:Cache:=.nd 36028797018972709 18 tc12_33 tc12_48
def tc12_0:Cache:=.nd 1125951446458661 34 tc12_1 tc12_32
def V2:=tc12_0
end A146126Cert
namespace A146126Cert
private def tv12_5:tc12_5.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_6:tc12_6.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_4:tc12_4.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_5 tv12_6
private def tv12_8:tc12_8.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_9:tc12_9.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_7:tc12_7.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_8 tv12_9
private def tv12_3:tc12_3.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_4 tv12_7
private def tv12_12:tc12_12.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_13:tc12_13.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_11:tc12_11.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_12 tv12_13
private def tv12_15:tc12_15.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_16:tc12_16.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_14:tc12_14.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_15 tv12_16
private def tv12_10:tc12_10.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_11 tv12_14
private def tv12_2:tc12_2.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_3 tv12_10
private def tv12_20:tc12_20.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_21:tc12_21.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_19:tc12_19.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_20 tv12_21
private def tv12_23:tc12_23.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_24:tc12_24.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_22:tc12_22.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_23 tv12_24
private def tv12_18:tc12_18.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_19 tv12_22
private def tv12_27:tc12_27.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_28:tc12_28.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_26:tc12_26.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_27 tv12_28
private def tv12_30:tc12_30.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_31:tc12_31.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_29:tc12_29.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_30 tv12_31
private def tv12_25:tc12_25.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_26 tv12_29
private def tv12_17:tc12_17.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_18 tv12_25
private def tv12_1:tc12_1.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_2 tv12_17
private def tv12_36:tc12_36.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_37:tc12_37.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_35:tc12_35.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_36 tv12_37
private def tv12_39:tc12_39.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_40:tc12_40.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_38:tc12_38.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_39 tv12_40
private def tv12_34:tc12_34.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_35 tv12_38
private def tv12_43:tc12_43.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_44:tc12_44.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_42:tc12_42.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_43 tv12_44
private def tv12_46:tc12_46.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_47:tc12_47.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_45:tc12_45.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_46 tv12_47
private def tv12_41:tc12_41.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_42 tv12_45
private def tv12_33:tc12_33.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_34 tv12_41
private def tv12_51:tc12_51.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_52:tc12_52.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_50:tc12_50.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_51 tv12_52
private def tv12_54:tc12_54.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_55:tc12_55.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_53:tc12_53.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_54 tv12_55
private def tv12_49:tc12_49.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_50 tv12_53
private def tv12_58:tc12_58.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_59:tc12_59.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_57:tc12_57.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_58 tv12_59
private def tv12_61:tc12_61.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_62:tc12_62.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by decide +kernel
private def tv12_60:tc12_60.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_61 tv12_62
private def tv12_56:tc12_56.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_57 tv12_60
private def tv12_48:tc12_48.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_49 tv12_56
private def tv12_32:tc12_32.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_33 tv12_48
private def tv12_0:tc12_0.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=by
  exact Cache.ZI (by decide +kernel) tv12_1 tv12_32
private def V3:V2.check (fun key => YS 12 10 key table12 trans12 cache12 bottom12)=true:=tv12_0
end A146126Cert
-- Each numerical interval is independently checked by the Lean kernel.
namespace A146126Cert
abbrev q12:=prefixRun (Xb 10 (fun b => Yx 12 10 b table12 trans12 cache12 bottom12 V2))
abbrev r12:=Vh (Xb 10 (fun b => Yx 12 10 b table12 trans12 cache12 bottom12 V2))
private theorem a12 (ps:List ℕ) (hp:ps.length < 4):q12 ps =
    r12 ps (Vk ps) (Vb 10 (Vf ps) ps (100-(4-ps.length))-Vk ps) :=
  Vj 10 (Xb 10 (fun b => Yx 12 10 b table12 trans12 cache12 bottom12 V2)) (by intros; apply Xd) ps hp
private def c212:r12 [1,0] 2 7=64270:=by decide +kernel
private def c213:r12 [1,0] 9 1=18342:=by decide +kernel
private def c215:r12 [10,1,0] 11 68=19070:=by decide +kernel
private def c216:r12 [10,1,0] 79 20=588:=by decide +kernel
private def c214:q12 [10,1,0]=19658:=
  (a12 [10,1,0] (by decide)).trans ((rangeJoin c215 c216).trans (by decide +kernel))
private def c217:r12 [1,0] 11 8=21730:=by decide +kernel
private def c218:r12 [1,0] 19 10=5802:=by decide +kernel
private def c219:r12 [1,0] 29 10=4362:=by decide +kernel
private def c220:r12 [1,0] 39 10=3900:=by decide +kernel
private def c221:r12 [1,0] 49 18=5140:=by decide +kernel
private def c222:r12 [1,0] 67 31=3648:=by decide +kernel
private def c211:q12 [1,0]=146852:=
  (a12 [1,0] (by decide)).trans ((rangeJoin c212 (rangeJoin c213 (rangeJoin (Vp c214) (rangeJoin c217 (rangeJoin c218 (rangeJoin c219 (rangeJoin c220 (rangeJoin c221 c222)))))))).trans (by decide +kernel))
private def c223:r12 [0] 2 7=47600:=by decide +kernel
private def c224:r12 [0] 9 1=20914:=by decide +kernel
private def c226:r12 [10,0] 11 2=9988:=by decide +kernel
private def c227:r12 [10,0] 13 7=24460:=by decide +kernel
private def c228:r12 [10,0] 20 12=9404:=by decide +kernel
private def c229:r12 [10,0] 32 19=7900:=by decide +kernel
private def c230:r12 [10,0] 51 47=6756:=by decide +kernel
private def c225:q12 [10,0]=58508:=
  (a12 [10,0] (by decide)).trans ((rangeJoin c226 (rangeJoin c227 (rangeJoin c228 (rangeJoin c229 c230)))).trans (by decide +kernel))
private def c210:q12 [0]=273874:=
  (a12 [0] (by decide)).trans ((rangeJoin (Vp c211) (rangeJoin c223 (rangeJoin c224 (Vp c225)))).trans (by decide +kernel))
private def c233:r12 [2,1] 3 8=21656:=by decide +kernel
private def c234:r12 [2,1] 11 1=29568:=by decide +kernel
private def c235:r12 [2,1] 12 17=12948:=by decide +kernel
private def c236:r12 [2,1] 29 24=10830:=by decide +kernel
private def c237:r12 [2,1] 53 38=9724:=by decide +kernel
private def c238:r12 [2,1] 91 7=430:=by decide +kernel
private def c232:q12 [2,1]=85156:=
  (a12 [2,1] (by decide)).trans ((rangeJoin c233 (rangeJoin c234 (rangeJoin c235 (rangeJoin c236 (rangeJoin c237 c238))))).trans (by decide +kernel))
private def c239:r12 [1] 3 8=61274:=by decide +kernel
private def c241:r12 [11,1] 12 6=34642:=by decide +kernel
private def c242:r12 [11,1] 18 11=29438:=by decide +kernel
private def c243:r12 [11,1] 29 22=27498:=by decide +kernel
private def c244:r12 [11,1] 51 28=22658:=by decide +kernel
private def c245:r12 [11,1] 79 19=7802:=by decide +kernel
private def c240:q12 [11,1]=122038:=
  (a12 [11,1] (by decide)).trans ((rangeJoin c241 (rangeJoin c242 (rangeJoin c243 (rangeJoin c244 c245)))).trans (by decide +kernel))
private def c231:q12 [1]=268468:=
  (a12 [1] (by decide)).trans ((rangeJoin (Vp c232) (rangeJoin c239 (Vp c240))).trans (by decide +kernel))
private def c248:r12 [3,2] 4 24=81309:=by decide +kernel
private def c249:r12 [3,2] 28 41=20092:=by decide +kernel
private def c250:r12 [3,2] 69 29=9548:=by decide +kernel
private def c247:q12 [3,2]=110949:=
  (a12 [3,2] (by decide)).trans ((rangeJoin c248 (rangeJoin c249 c250)).trans (by decide +kernel))
private def c251:r12 [2] 4 8=32688:=by decide +kernel
private def c253:r12 [12,2] 13 30=39443:=by decide +kernel
private def c254:r12 [12,2] 43 55=18814:=by decide +kernel
private def c252:q12 [12,2]=58257:=
  (a12 [12,2] (by decide)).trans ((rangeJoin c253 c254).trans (by decide +kernel))
private def c246:q12 [2]=201894:=
  (a12 [2] (by decide)).trans ((rangeJoin (Vp c247) (rangeJoin c251 (Vp c252))).trans (by decide +kernel))
private def c257:r12 [4,3] 5 25=74060:=by decide +kernel
private def c258:r12 [4,3] 30 41=20059:=by decide +kernel
private def c259:r12 [4,3] 71 27=7228:=by decide +kernel
private def c256:q12 [4,3]=101347:=
  (a12 [4,3] (by decide)).trans ((rangeJoin c257 (rangeJoin c258 c259)).trans (by decide +kernel))
private def c260:r12 [3] 5 8=41782:=by decide +kernel
private def c262:r12 [13,3] 14 35=34915:=by decide +kernel
private def c263:r12 [13,3] 49 49=17872:=by decide +kernel
private def c261:q12 [13,3]=52787:=
  (a12 [13,3] (by decide)).trans ((rangeJoin c262 c263).trans (by decide +kernel))
private def c255:q12 [3]=195916:=
  (a12 [3] (by decide)).trans ((rangeJoin (Vp c256) (rangeJoin c260 (Vp c261))).trans (by decide +kernel))
private def c266:r12 [5,4] 6 27=68344:=by decide +kernel
private def c267:r12 [5,4] 33 47=18747:=by decide +kernel
private def c268:r12 [5,4] 80 18=4796:=by decide +kernel
private def c265:q12 [5,4]=91887:=
  (a12 [5,4] (by decide)).trans ((rangeJoin c266 (rangeJoin c267 c268)).trans (by decide +kernel))
private def c269:r12 [4] 6 8=36158:=by decide +kernel
private def c271:r12 [14,4] 15 37=32869:=by decide +kernel
private def c272:r12 [14,4] 52 46=14232:=by decide +kernel
private def c270:q12 [14,4]=47101:=
  (a12 [14,4] (by decide)).trans ((rangeJoin c271 c272).trans (by decide +kernel))
private def c264:q12 [4]=175146:=
  (a12 [4] (by decide)).trans ((rangeJoin (Vp c265) (rangeJoin c269 (Vp c270))).trans (by decide +kernel))
private def c275:r12 [6,5] 7 29=62232:=by decide +kernel
private def c276:r12 [6,5] 36 57=20399:=by decide +kernel
private def c277:r12 [6,5] 93 5=242:=by decide +kernel
private def c274:q12 [6,5]=82873:=
  (a12 [6,5] (by decide)).trans ((rangeJoin c275 (rangeJoin c276 c277)).trans (by decide +kernel))
private def c278:r12 [5] 7 8=30650:=by decide +kernel
private def c280:r12 [15,5] 16 43=28285:=by decide +kernel
private def c281:r12 [15,5] 59 39=13148:=by decide +kernel
private def c279:q12 [15,5]=41433:=
  (a12 [15,5] (by decide)).trans ((rangeJoin c280 c281).trans (by decide +kernel))
private def c273:q12 [5]=154956:=
  (a12 [5] (by decide)).trans ((rangeJoin (Vp c274) (rangeJoin c278 (Vp c279))).trans (by decide +kernel))
private def c284:r12 [7,6] 8 31=56504:=by decide +kernel
private def c285:r12 [7,6] 39 59=17419:=by decide +kernel
private def c283:q12 [7,6]=73923:=
  (a12 [7,6] (by decide)).trans ((rangeJoin c284 c285).trans (by decide +kernel))
private def c286:r12 [6] 8 8=25408:=by decide +kernel
private def c288:r12 [16,6] 17 46=26271:=by decide +kernel
private def c289:r12 [16,6] 63 35=9494:=by decide +kernel
private def c287:q12 [16,6]=35765:=
  (a12 [16,6] (by decide)).trans ((rangeJoin c288 c289).trans (by decide +kernel))
private def c282:q12 [6]=135096:=
  (a12 [6] (by decide)).trans ((rangeJoin (Vp c283) (rangeJoin c286 (Vp c287))).trans (by decide +kernel))
private def c292:r12 [8,7] 9 38=53682:=by decide +kernel
private def c293:r12 [8,7] 47 51=12865:=by decide +kernel
private def c291:q12 [8,7]=66547:=
  (a12 [8,7] (by decide)).trans ((rangeJoin c292 c293).trans (by decide +kernel))
private def c294:r12 [7] 9 8=20922:=by decide +kernel
private def c296:r12 [17,7] 18 51=23740:=by decide +kernel
private def c297:r12 [17,7] 69 29=6645:=by decide +kernel
private def c295:q12 [17,7]=30385:=
  (a12 [17,7] (by decide)).trans ((rangeJoin c296 c297).trans (by decide +kernel))
private def c290:q12 [7]=117854:=
  (a12 [7] (by decide)).trans ((rangeJoin (Vp c291) (rangeJoin c294 (Vp c295))).trans (by decide +kernel))
private def c300:r12 [9,8] 10 49=44366:=by decide +kernel
private def c301:r12 [9,8] 59 39=8137:=by decide +kernel
private def c299:q12 [9,8]=52503:=
  (a12 [9,8] (by decide)).trans ((rangeJoin c300 c301).trans (by decide +kernel))
private def c302:r12 [8] 10 8=19938:=by decide +kernel
private def c304:r12 [18,8] 19 62=23131:=by decide +kernel
private def c305:r12 [18,8] 81 17=2344:=by decide +kernel
private def c303:q12 [18,8]=25475:=
  (a12 [18,8] (by decide)).trans ((rangeJoin c304 c305).trans (by decide +kernel))
private def c298:q12 [8]=97916:=
  (a12 [8] (by decide)).trans ((rangeJoin (Vp c299) (rangeJoin c302 (Vp c303))).trans (by decide +kernel))
private def c307:r12 [9] 10 7=10052:=by decide +kernel
private def c308:r12 [9] 17 2=8234:=by decide +kernel
private def c309:r12 [9] 19 2=16629:=by decide +kernel
private def c310:r12 [9] 21 7=0:=by decide +kernel
private def c311:r12 [9] 28 5=8:=by decide +kernel
private def c312:r12 [9] 33 8=8:=by decide +kernel
private def c313:r12 [9] 41 10=8:=by decide +kernel
private def c314:r12 [9] 51 14=8:=by decide +kernel
private def c315:r12 [9] 65 32=24:=by decide +kernel
private def c306:q12 [9]=34971:=
  (a12 [9] (by decide)).trans ((rangeJoin c307 (rangeJoin c308 (rangeJoin c309 (rangeJoin c310 (rangeJoin c311 (rangeJoin c312 (rangeJoin c313 (rangeJoin c314 c315)))))))).trans (by decide +kernel))
private def c316:r12 [] 10 1=0:=by decide +kernel
private def c319:r12 [12,11] 13 61=3452:=by decide +kernel
private def c320:r12 [12,11] 74 24=0:=by decide +kernel
private def c318:q12 [12,11]=3452:=
  (a12 [12,11] (by decide)).trans ((rangeJoin c319 c320).trans (by decide +kernel))
private def c321:r12 [11] 13 8=3448:=by decide +kernel
private def c322:r12 [11] 21 1=0:=by decide +kernel
private def c317:q12 [11]=6900:=
  (a12 [11] (by decide)).trans ((rangeJoin (Vp c318) (rangeJoin c321 c322)).trans (by decide +kernel))
private def c325:r12 [13,12] 14 57=14521:=by decide +kernel
private def c326:r12 [13,12] 71 27=1940:=by decide +kernel
private def c324:q12 [13,12]=16461:=
  (a12 [13,12] (by decide)).trans ((rangeJoin c325 c326).trans (by decide +kernel))
private def c327:r12 [12] 14 9=952:=by decide +kernel
private def c323:q12 [12]=17413:=
  (a12 [12] (by decide)).trans ((rangeJoin (Vp c324) c327).trans (by decide +kernel))
private def c330:r12 [14,13] 15 64=14346:=by decide +kernel
private def c331:r12 [14,13] 79 19=924:=by decide +kernel
private def c329:q12 [14,13]=15270:=
  (a12 [14,13] (by decide)).trans ((rangeJoin c330 c331).trans (by decide +kernel))
private def c332:r12 [13] 15 9=906:=by decide +kernel
private def c328:q12 [13]=16176:=
  (a12 [13] (by decide)).trans ((rangeJoin (Vp c329) c332).trans (by decide +kernel))
private def c335:r12 [15,14] 16 73=13952:=by decide +kernel
private def c336:r12 [15,14] 89 9=112:=by decide +kernel
private def c334:q12 [15,14]=14064:=
  (a12 [15,14] (by decide)).trans ((rangeJoin c335 c336).trans (by decide +kernel))
private def c337:r12 [14] 16 9=684:=by decide +kernel
private def c333:q12 [14]=14748:=
  (a12 [14] (by decide)).trans ((rangeJoin (Vp c334) c337).trans (by decide +kernel))
private def c339:r12 [15] 16 2=13080:=by decide +kernel
private def c340:r12 [15] 18 8=256:=by decide +kernel
private def c338:q12 [15]=13336:=
  (a12 [15] (by decide)).trans ((rangeJoin c339 c340).trans (by decide +kernel))
private def c342:r12 [16] 17 5=11988:=by decide +kernel
private def c343:r12 [16] 22 5=0:=by decide +kernel
private def c341:q12 [16]=11988:=
  (a12 [16] (by decide)).trans ((rangeJoin c342 c343).trans (by decide +kernel))
private def c345:r12 [17] 18 9=10828:=by decide +kernel
private def c346:r12 [17] 27 1=0:=by decide +kernel
private def c344:q12 [17]=10828:=
  (a12 [17] (by decide)).trans ((rangeJoin c345 c346).trans (by decide +kernel))
private def c348:r12 [18] 19 9=8268:=by decide +kernel
private def c349:r12 [18] 28 1=0:=by decide +kernel
private def c347:q12 [18]=8268:=
  (a12 [18] (by decide)).trans ((rangeJoin c348 c349).trans (by decide +kernel))
private def c351:r12 [19] 20 9=0:=by decide +kernel
private def c352:r12 [19] 29 10=0:=by decide +kernel
private def c353:r12 [19] 39 15=0:=by decide +kernel
private def c354:r12 [19] 54 43=0:=by decide +kernel
private def c350:q12 [19]=0:=
  (a12 [19] (by decide)).trans ((rangeJoin c351 (rangeJoin c352 (rangeJoin c353 c354))).trans (by decide +kernel))
private def c355:r12 [] 20 3=1055:=by decide +kernel
private def c356:r12 [] 23 1=2128:=by decide +kernel
private def c357:r12 [] 24 1=2122:=by decide +kernel
private def c358:r12 [] 25 1=2016:=by decide +kernel
private def c359:r12 [] 26 1=1920:=by decide +kernel
private def c360:r12 [] 27 1=1838:=by decide +kernel
private def c361:r12 [] 28 1=1628:=by decide +kernel
private def c363:r12 [29] 30 19=722:=by decide +kernel
private def c364:r12 [29] 49 48=0:=by decide +kernel
private def c362:q12 [29]=722:=
  (a12 [29] (by decide)).trans ((rangeJoin c363 c364).trans (by decide +kernel))
private def c365:r12 [] 30 4=759:=by decide +kernel
private def c366:r12 [] 34 1=1508:=by decide +kernel
private def c367:r12 [] 35 1=1474:=by decide +kernel
private def c368:r12 [] 36 2=2656:=by decide +kernel
private def c369:r12 [] 38 1=1124:=by decide +kernel
private def c370:r12 [] 39 5=494:=by decide +kernel
private def c371:r12 [] 44 3=2411:=by decide +kernel
private def c372:r12 [] 47 10=2691:=by decide +kernel
private def c373:r12 [] 57 39=1650:=by decide +kernel
theorem count12:q12 []=1783944:=
  (a12 [] (by decide)).trans ((rangeJoin (Vp c210) (rangeJoin (Vp c231) (rangeJoin (Vp c246) (rangeJoin (Vp c255) (rangeJoin (Vp c264) (rangeJoin (Vp c273) (rangeJoin (Vp c282) (rangeJoin (Vp c290) (rangeJoin (Vp c298) (rangeJoin (Vp c306) (rangeJoin c316 (rangeJoin (Vp c317) (rangeJoin (Vp c323) (rangeJoin (Vp c328) (rangeJoin (Vp c333) (rangeJoin (Vp c338) (rangeJoin (Vp c341) (rangeJoin (Vp c344) (rangeJoin (Vp c347) (rangeJoin (Vp c350) (rangeJoin c355 (rangeJoin c356 (rangeJoin c357 (rangeJoin c358 (rangeJoin c359 (rangeJoin c360 (rangeJoin c361 (rangeJoin (Vp c362) (rangeJoin c365 (rangeJoin c366 (rangeJoin c367 (rangeJoin c368 (rangeJoin c369 (rangeJoin c370 (rangeJoin c371 (rangeJoin c372 c373)))))))))))))))))))))))))))))))))))).trans (by decide +kernel))
end A146126Cert
namespace A146126Cert
private theorem source_count12:OMA.S_oeis_a146126.a 12=1783944:=by
  have h:=A146126.source_tieMinFastOrbit 8 (by decide) (by decide)
    table12 data12 trans12 cache12 bottom12 V2 VW data12_eq rfl rfl ZB V3
  exact h.trans count12
end A146126Cert
theorem OMA.solution : OMA.R_oeis_a146126_R1_H1_R1.H4 := A146126Cert.source_count12
