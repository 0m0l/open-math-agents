import OMAReductions.R_oeis_a146126_R1_H1_R1

-- Step oeis-a146126.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a146126.R1.H1.R1
-- Credit: @circular-reference-101
-- The certificate below is the width-11 part of @galgantar's direct proof in PR #139330,
-- pruned to the declarations needed for a 11.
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
def table11:List (List ℕ):=[[0],[1,2,4,8,16,32,64,128,256],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384],[7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448],[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480],[31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496]]
def data11:List (List (ℕ × ℕ)):=[[(0,0)],[(1,1),(2,3),(4,4),(8,8),(16,16),(32,32),(64,64),(128,128),(256,0)],[(3,0),(5,7),(6,1),(9,9),(10,15),(12,0),(17,17),(18,19),(20,28),(24,0),(33,33),(34,35),(36,36),(40,56),(48,0),(65,65),(66,67),(68,68),(72,72),(80,112),(96,0),(129,129),(130,131),(132,132),(136,136),(144,144),(160,224),(192,0),(257,1),(258,3),(260,4),(264,8),(272,16),(288,32),(320,192),(384,0)],[(7,0),(11,12),(13,3),(14,1),(19,16),(21,31),(22,25),(25,1),(26,7),(28,0),(35,32),(37,39),(38,33),(41,57),(42,63),(44,48),(49,1),(50,3),(52,12),(56,0),(67,64),(69,71),(70,65),(73,73),(74,79),(76,64),(81,113),(82,115),(84,124),(88,96),(97,1),(98,3),(100,4),(104,24),(112,0),(131,128),(133,135),(134,129),(137,137),(138,143),(140,128),(145,145),(146,147),(148,156),(152,128),(161,225),(162,227),(164,228),(168,248),(176,192),(193,1),(194,3),(196,4),(200,8),(208,48),(224,0),(259,0),(261,7),(262,1),(265,9),(266,15),(268,0),(273,17),(274,19),(276,28),(280,0),(289,33),(290,35),(292,36),(296,56),(304,0),(321,193),(322,195),(324,196),(328,200),(336,240),(352,128),(385,1),(386,3),(388,4),(392,8),(400,16),(416,96),(448,0)],[(15,0),(23,24),(27,4),(29,3),(30,1),(39,32),(43,60),(45,51),(46,49),(51,0),(53,15),(54,9),(57,1),(58,7),(60,0),(71,64),(75,76),(77,67),(78,65),(83,112),(85,127),(86,121),(89,97),(90,103),(92,96),(99,0),(101,7),(102,1),(105,25),(106,31),(108,16),(113,1),(114,3),(116,12),(120,0),(135,128),(139,140),(141,131),(142,129),(147,144),(149,159),(150,153),(153,129),(154,135),(156,128),(163,224),(165,231),(166,225),(169,249),(170,255),(172,240),(177,193),(178,195),(180,204),(184,192),(195,0),(197,7),(198,1),(201,9),(202,15),(204,0),(209,49),(210,51),(212,60),(216,32),(225,1),(226,3),(228,4),(232,24),(240,0),(263,0),(267,12),(269,3),(270,1),(275,16),(277,31),(278,25),(281,1),(282,7),(284,0),(291,32),(293,39),(294,33),(297,57),(298,63),(300,48),(305,1),(306,3),(308,12),(312,0),(323,192),(325,199),(326,193),(329,201),(330,207),(332,192),(337,241),(338,243),(340,252),(344,224),(353,129),(354,131),(356,132),(360,152),(368,128),(387,0),(389,7),(390,1),(393,9),(394,15),(396,0),(401,17),(402,19),(404,28),(408,0),(417,97),(418,99),(420,100),(424,120),(432,64),(449,1),(450,3),(452,4),(456,8),(464,48),(480,0)],[(31,0),(47,48),(55,8),(59,4),(61,3),(62,1),(79,64),(87,120),(91,100),(93,99),(94,97),(103,0),(107,28),(109,19),(110,17),(115,0),(117,15),(118,9),(121,1),(122,7),(124,0),(143,128),(151,152),(155,132),(157,131),(158,129),(167,224),(171,252),(173,243),(174,241),(179,192),(181,207),(182,201),(185,193),(186,199),(188,192),(199,0),(203,12),(205,3),(206,1),(211,48),(213,63),(214,57),(217,33),(218,39),(220,32),(227,0),(229,7),(230,1),(233,25),(234,31),(236,16),(241,1),(242,3),(244,12),(248,0),(271,0),(279,24),(283,4),(285,3),(286,1),(295,32),(299,60),(301,51),(302,49),(307,0),(309,15),(310,9),(313,1),(314,7),(316,0),(327,192),(331,204),(333,195),(334,193),(339,240),(341,255),(342,249),(345,225),(346,231),(348,224),(355,128),(357,135),(358,129),(361,153),(362,159),(364,144),(369,129),(370,131),(372,140),(376,128),(391,0),(395,12),(397,3),(398,1),(403,16),(405,31),(406,25),(409,1),(410,7),(412,0),(419,96),(421,103),(422,97),(425,121),(426,127),(428,112),(433,65),(434,67),(436,76),(440,64),(451,0),(453,7),(454,1),(457,9),(458,15),(460,0),(465,49),(466,51),(468,60),(472,32),(481,1),(482,3),(484,4),(488,24),(496,0)]]
def bottom11:=Zu 11 9 table11
def c11_4:Cache:=bcb 9 23 4 8388608 179 0x100040a0006140008280008500008a00009400002700010d0001190001b0040760040eb0001140201a801034c000890100d20041a20402440086840089058002080124100008100090100120180240200480301d0040120060740080e800c090010120018240020480030900041200042400044800049000011c000834000660081cc008396000428040650020c9010112004322004442c0008400910800020800440800880c011010022018044020088030390040220060e40081c800c110010220018440020880021100022200024400008700040c010718010e280408500218900221160002200484400008400210400420600840801080c021010042018084020108030710040420061c400838800c21001042001084001108001210000418021c300238500220960001200482400004400208400410600820801040c020810041018082020104030208040410061c200810400c708010e100108200110400120800040c009c158000280110500000900041100082180104200208300410400820601040802080c041010082018104020208031c10040820047040042080044100008140010200ce04000405c0100b0020120040200600400100400700600e00801c00e0380180700200e00381c00603800807000e0e00181c0020380038700060e00081c000e380018700020e00031c0004380006700008e00009c0000b800007
def c11_5:Cache:=bcb 9 26 4 8650784 178 0xefff85fbffe07a03f81242fe01904380e403e018fff9823ffe00883f81202fe01804180e003e027fff981fffe007c3f811e2fe01784080de03e0277ff981dffe00763f811d2fe01744000dd03e0273ff981cffe00733f811cafe01723fc0dc83e0271ff981c7fe0071bf80dc4fe83710f809c3fe6070ff801c2fe42708f809c1fe62707f805c13e027045809c10e027042809c106027041009c102027040409c10002703fe09c0ff02703fb09c0fe82703f909c0fe02700f821bffee26fff989bffe426fff809807e03581f805507e01521f805447e01509f805408e02500781d207e04402180d001e023c1f810e082033807808d87e04342000cd01e02331f810c87f033207808c67e04311fa0cc41e02309f90cc21e013025808c08e023022808c086023021008c082023020408c08002301fe08c07f02301fb08c07e82301f908c07e12301f808c02e072fff844bffe0127ff8208ffe0421ff81083fe04207f80c800e07200181c6ffe03180380c60020215ff80c500e0314000084bfe03120380c47ff02117f80c440e0310ffa08420e02107f90840fe21102b808407e12101f804403e011007804401607100381c400a011001804400401100080440010110000043fff810fffc043ffec10fffa043ffe410fff8843ffe110fff8042ffe0809ff81023fe04087f80c200607080081c17fe04040180c10000302ff81008060301ffc0c05fe04010180c03fe83008180801fe43003f88800ae00001f848007e00000f808001e02000581c000e02000281c00060700010080002020000408000002
def c11_3:Cache:=.nd 8650776 2 c11_4 c11_5
def c11_7:Cache:=bcb 9 30 5 12582915 178 0xc03fff8700fffc1c03ffe8700c00a9c03000a700bffa9c02bfe87009ffe1c023ff07008ffa0c022fe870087fa1c020fe8700802a9c02004a700800a9c0200007007ffe1c01fff07007ffa1c01efea7006ffa9c019ffa7005ffe9c013ff07004ffa0c012fe870047fa1c010fe870040129c01000a70040001c00fff87003ffc1c00ffe87003dfa9c00efea7002ffa9c00a01a70027fe9c009fe870020069c007ffa7001ffa1c006fe870015fc9c0057e870013fc9c0040187000ffc9c003fe87000e009c0037ea7000c089c0030027000bfa9c00201a70007fe9c001fea70005fc9c0017ea70003fc9c000fea700037a9c000bea70001fa9c0006ea700017a9c0003ea70000da9c0002ea700007a9c0001aa700005a9c0000ea70000329c0000aa700001a9c00004a700000a9c00002270000069c00000a70000009bfffffa6fffffc9bffffea4fffffb63007fec0a00ffb023fffea487fffac20fffeac81fffaa203ffeac807ffac200ffea4602ffb3180000205ffffa81407fe8c481ffa41107fe90421ffa41047fe90409ffa31017fea04027fed1001ffa04007fa81000018c3ffffa30c03fea0280ffa30903fe90220ffa40843fe90208ffa40813fe8c2013fcd0800ff1c2003fa705fffebc13fffa2047ffe8c10fffa3041ffe8c103ffa204007eac0bfffae027ffe8c08fffa4021ffe90083ffa302003eac05fffad013ffe8c047ffa4010ffe8c04007aa00bffeb4027ffa3008ffe8c02003aa005ffeb8013ffa2004006a800bffaf002002ac004002b000efea0002ffa80009ff9c001ffe700057e8c0013fc80003ff20000ffa30003001c000bfa70001ff9c0007fa70000ff1c0003fa70000be9c0001fa700005e9c0000fa700002e9c00007a70000169c00003a700000a9c00001a70000049c00000a70000009c0000007
def c11_8:Cache:=bcb 9 26 4 37781520 178 0xfe7fc27f9df0ffe5fc3ff93f2efe3fcbbf8af02fe27c7ff87f1ffe1fc0bf85f3efe17c3bf83f2efe0fc3bf81f1efe07c3bf8170efe03c3bf80b0efe01c3bf8050efe00c3bf8020efe0043bf8008efe0003bf7ffcefdffe3bf7ff4efdffcfbf7ff2efdffc7bf7ff0ede5fc2777ff39ddffc2737ff01c5ffc0707ff01bfffc06fbff01bedfc26f9ff01be5fc26f87f01bdffde6f7ff39bdffc26783f019dffc02383f018dffc02183f0185ffc02083f0181ffc02003f017fffc01fc3f017effc01fb3f297e8fc05f9ff007e5fc05f93f697e4fca5f93f017e3fc05f83f697e0fca5f83f097e0bc05f7ff617dffcc5f7ff015e27c65781f195e07c25381f014607c05081f014007c04fc1f013e87c04f8af193e27c64f87f113e1fc04f82f193e0bc24f81f193e07c24f7ff113dffc04d7ff092e03c24b807092dffc24797f011e3fc84787f111e1fc00785f011e0fc04781f011e05c24780f091dffcc477ff211dffc4477ff0119ffc245807091600c2457ff090e5fc0438ff210e1fc44387f000e17c04383f010e07c043817090e02c243807090dffcc437ff210dffc4437ff010bffc242803090a0042427ff09065fc0418ff21061fc44187f000617c04183f010607c04180b09060142418030905ffcc417ff2105ffc4417ff0104ffc2410010904000240fff09025fc0408ff21021fc44087f000217c04083f010207c04080509020082408010901ffcc407ff2101ffc4407ff01017fc2404000900ffe2403ff09005fc0400ff21001fc44007f000017c04003f010007c040002090000224000009
def c11_6:Cache:=.nd 37781507 1 c11_7 c11_8
def c11_2:Cache:=.nd 12582914 7 c11_3 c11_6
def c11_11:Cache:=bcb 9 32 7 41959424 179 0xdfe00210dfe00190dfe00110dfe00090dfe00010d3e00000d1e00000d0e00000d0600000d0200000d0000000cff00000cfe80000cfe20107cfe20007cfe00300cfe00000cbe10007c7e40000c7e18007c7e10007c7e00000c5e00007c3e40000c3e08007c3e00000c2e02007c2e00007c1e40000c1e0c007c1e06007c1e04007c1e00000c1a00007c1602007c1601007c1600007c0e40000c0e06007c0e03007c0e02007c0e00000c0c00007c0a01007c0a00807c0a00007c0640000c0603007c0601807c0601007c0600000c0500007c0400807c0400407c0400007c0240000c0201807c0200c07c0200807c0200000c0100407c0100207c0100007c0040000c0000c07c0000607c0000407c0000000bff80107bff40000bff00607bff00207bff00000bfea0107bfe80307bfe80107bfe80000bfe58000bfe50087bfe40087bfe40000bfe20107bfe20007bfe18007bfe10087bfe10007bfe0e007bfe0c007bfe08007bfe07007bfe06007bfe04007bfe03807bfe03007bfe02007bfe01c07bfe01807bfe01007bfe00e07bfe00c07bfe00807bfe00607bfe00407bfe00307bfe00207bfe00107bfe00087bfe000073fe0005c2fe8001e27e4001e23e0001721e0001c20e0001c2060001c2020001c2000001c1ff000171fe0003617ec001c17e0018f17e0000f13e8000211e8000210e800021068000210280002100800020ff800080fea01150fe800080fe2010f0fe2000f0fe003020fe000020be4000809e4000208e4000208640002082400020804000207f4000207e5009507e4000807e1008e07e1000e05e0001a04e0000204600002042000020400000203f0000203e0801403e0000902e0001a02600002022000020200000201f0000201e0401401e0000a0160001a012000020100000200f0000200e0201400e0000a00a0001a0080000200700002006010140060000a0040001a00300002002008140020000a0010001a000004140000000a
def c11_12:Cache:=bcb 9 37 8 71303180 178 0x38bfffe801c4013f401e2007fa00f0ffffd004b7fffe82c3fffff46a1dffffa0888ffffd2e04401fe81a21007f40d103fffa05880fffd02c403ffe814200fff40a1003ffa050800ffd02c4003fe8161fffff43a0f80bfa0387bfffdc1c3dfffe80e1e013f6070f007fa0007800fd81c3c007e80e1dffff4000e804fa8387401fd0003a003ea0e1d001f4070e5fffa03872003d01c38fffe8001c5fff4070e2003a03870fffd000385ffe80e1c20034070e0fffa000705ffd01c38200280e1c0fff4000e05ffa03870200101c380ffe8001c05ff4070e01ffe038700ffd0003803ff00e1c01ff4000e00efa0387005fd01c38027ec0e1c00ff6070e004fa8387001fd41c3800fe8001c005f7070e002fa0387000fd81c38007e80e1c001f5070e000fa03870005d01c38001e80e1c000b4070e0003a03870001501c38000680e1c00024070e0000a03870000301c38000080e1c00000070dffffe0386ffffe01c37fffee0e1bffff6070dffffa8386ffffd01c0ffffe9720600ff42002803fa10011fffd068087ffe83e041fff41e0207ffa0f0101ffd0780807fe83e0401ff41a01ffffa2800c05fd06805fffee1e02ffff40f01407fa0000903fd0000441fe8000210ff40001047fa0000813fd0000405fe81002013f61501007fa0400800fd83c04007e81e01ffffa0200ffffa0100601fd0200280fe80001207f40000883fa0000421fd0000208fe80001027f40000804fa8a80401fd02002003ea2001001f410005fffa0d8027ffd000011ffe8000087ff4000041ffa0000207fd00001001e82c007fff407002fffa0d0013ffd000008ffe8000043ff4000020ffa00001001d054007ffe80e002fff41a0013ffa000008ffd0000043fe800002003415000fffa038005ffd0680027fe8000011ff400000800a0a8003ffd01c0017fe8340009ff40000040020a8001ffd01c000bfe8360003ffc150001ffa0380007fe0580003fe80e0001df40f0000bfa0780004fd8400001fec200000af40200004fa8780001fd43c0000fe80400005f71000002fa0800000fd84000007e82000001f51000000fa08000005d04000001e82000000b410000003a080000015040000006820000002410000000a080000003040000000820000000010
def c11_10:Cache:=.nd 71303176 16 c11_11 c11_12
def c11_14:Cache:=bcb 9 35 5 547364864 178 0x21fff0000c3ffc000187df880050f9f100061f1e2000c3e1c400187c1880030f81100061f002000c3dfe000187bfa80050f7f4000a1efe300143dfc400287bf800050f3f100061e7e0000c3c7c4000878f800010f0f100021e1e000043c1c40008783800010f03100021e06000043c0440008780800010f00100021e00000043bfe0001877fa80050eff4000a1dfe300143bfc4002877f80004b07f000215dfe60042bbfc0008513f80028a0ff3005141fe000a281fc00084fffc00009fff400013ffe000027dfe00004fbfa00009f3f000013e3e000027c3c00004f83800009f03000013e02000027c0000004f7fc00109eff400213dfe600427bfc00084a3f8002292ff3004525fe0008a4afc0007493fd000e927f5001d24fe0003a47fec00748ffc000091ff4000123fe0000245fe000048bfb800e917f40001227e0000a447c000148878000291070000522060000a4404000148800000290ffb001d21ff4003a43fe0007487fb800e90ff5001d21fe8003a43fce007487f9800e90ff0001d20fe000023ffe000047ff800008f7f400011e7e000023c7c00004787800008f07000011e06000023c0400004780000008eff800011dfe800023bfcc000477f80000867f0002509fe6004a13fc0009425f8000e83ff00001067e000120c7c000341878000683070000d06060001a0c04000241800000282ff3801905fe0003209fc000140ff8000080ff3000501fe0000887fc0000103fa000e1fffa004c3ffe000007bfe80140f7fc00281eff700083dfe800104ffc0000093fa001211ffa005023fe0000043fe8014087fc002810ff7000c21fe800183ffe800807ff900040fff000001efe000083c020008077fe00100effa00201dff000403bfd0022077fa00020eff300081dfe400103bfc00c2077f800c40eff000881dfe0001017fc0000023fa000e043f00000083e00000103c00000203800000403000000802000001000000001ffd001602ffa002c05ff000580bfdc002017fa000401ff2000803fe0000003fc8002007f80004003f00000003e00000003c000000038000000030000000020000000000000
def c11_15:Cache:=bcb 9 34 4 1119879680 178 0xbfc000006fe000000bf7ff8002fd004001bf3ff8002fc004001bf0000006fbffe0015640000155800000555fff80153d00000d4f00000353bffe00d4e80380013900e0004e4018001390000064e3ff8001387fe0004e0ff8001381fe0004e03f80013807e0004e00f80013801e0004e0038001380060064e000001937ffe0064840000352000000d47fff80351e00e0014760000211d00e0004740200211d0060004740040211d000008473ff80011c7fe001470ff80051c1fe0014703f80051c07e0014700f80051c01e0014700380051c0080084700180211c0010084700000211bffe0084640380011900600046400000118ffe000461ff8001183fe0004607f8001180fe0004601f80011803e0004600780011800e0004600180011800000045fff80010500000541000001503ffe00540803800501800006404038001010080064040180010100100640400001900ffe000401ff8005003fe0024007f8009000fe0024001f80090003e0024000780050000e00040002001900006006400004019000000063ffff8018f98000013e5000000f92000003e4400000f90800003e4100000f90200003e4004004f90000013e3ff8000f88000003e1ff8000f84000003e0ff8000f82000003e07f8000f81000003e03f8000f80800003e01f8000f80400003e00f8000f80200003e0078000f80010013e0000004f7fff8013dfffc004f7ffec013dfffa004f7ffe6013dfff9004f7ffe3013dfff8804f7ffe1813dfff8404f7ffe0c13dfff8204f7ffe0413dfff80045500000015000000053ffe0000e400001c380000010dfff8004350000000d3ff8000347fe0000d0ff8000341fe0000d03f80003407e0000d00f80003401e0000d000000033ffe0000740000241c00000306fff800c1a00e001067ff8004198000010640380001900600006400400419000001063ff8000187fe000060ff8000181fe0000603f80001807e0000600f80001801e000060038004180060000600040041800000105fff800414ffe00005000000013ffe00000400002000000003
def c11_13:Cache:=.nd 1119879168 3 c11_14 c11_15
def c11_9:Cache:=.nd 547361792 1 c11_10 c11_13
def c11_1:Cache:=.nd 41951236 20 c11_2 c11_9
def c11_19:Cache:=bcb 9 35 5 1929379840 179 0x17d0000002f8004000df0000001bda0100017b2020002f62040005ec208000bd82100017b0220002f60240005ec008001bd20100017a4000002f44040005e8800000bd08100017a1000002f41040005e8200000bd02100017a0400002f40440005e8080000bd00900017a0100002f4004000de8000001558000012a9002001d520000002a0020000540020000a8002001d50000003a740000154dc0200049b00a00193600400826c0000064d00500009a00800013400e0012680100024d00100149a0000029320040012640000004c2000000982000001302000002602000004c0200000980200001300200002600200004c00200009800200093000000123c00001546c0200028d40000091a4000012344000024684000048d04000091a04000123404000146805000e8d00200391a000003a300280004600400008c007000518008000a3000800746000000e8b802000d16010000a2c0100004580180068b002000d16000000a2a0100014540000028a400000514400000a284000014504000028a040000514040000a280600024500800028a00c0009140100002280100224500200028a0030009140040012280000c24500000c48a0000089140000012250000004490000008910000011210000022410000044810000089010000112014000224008001448000000884000001104000002204000004404000008804000011004000022004000044005000088008000110004000a200000013f801000c7e0020000fc0000001f50080013e90100027d1020004fa1040009f41080013e81100027d0120004fa0140009f40200013e80200007d0020004fa0000009f20100003e40000007c4020000f88000001f08080003e10000007c1020000f82000001f02080003e04000007c0420000f80800001f00880003e01000007c0120000f80200001f00280003e00400007c0040000f80040001f00000000e80000001c80000003800000283e0040060780000000e80300181d00000003800c00607000800c0e00000181a0000000320000000600000000180100180200000000200c00600400000000003001800002003000000006
def c11_20:Cache:=bcb 9 35 5 2730491904 178 0x238007003c7000c0078e001000f1c001001e38000003c6e0000018d80000011a4000002344000004684000008d04000011a0400002340400004680400008d00180031a000000623000009c4000c0088800000110fc00002a1f40000243e40000487c4000090f84000121f04000243e04000387c0500050f805000a1f004004c3e0040098780580050f008000a1e008000c3c00c00987800c0050f001000a1e00000143a0200018740380030e804000a1d006003c3a0080018740000050e403000a1c80000143880c0028710000050e103000a1c20000143820c0028704000050e043000a1c08000143808c0028701000050e01300061c020000c3802c0018700500030e00800061c00e0014380140028700200050e00380221c0060044380080088700080110e00000213e00000027a0000004f000000291802000122006000244000000484000000900030001200040002400000004780000008e80000011c0100002380080004700000008380200010600600020c000000414000000820030001040040002080000004000000007f8020000fe0060001fc0000003f40100007e8000000fc0060001f80080003f00000002d002002c580040058b000000b0f80100321e00200643c00000c8740200000e80200001d002001c3a0000000720100000e20000001c2000000382000000702000000e02000001c0200000380200000700200070e00200001c002001c3800000384400801708001002e10000005c1e01400403c0200000780200000f00200201e00000003a0100010720000040e20000081c2000010382000020702000040e02000081c0200008380280080700400100e00400041c0040040380000080680400000d00400001a0040008340000000620000000c2000000182000000302000000602000000c0200000180200000300200010600200000c00200041800000080c008009010010012020000024020140030040200000080200000100200180200000000201000000200000400200000c002000018002000030002000060002000080002000080002800600004000c00004000000004003000000006
def c11_18:Cache:=.nd 2728395776 1 c11_19 c11_20
def c11_22:Cache:=bcb 9 39 6 3326087168 178 0x27481e00004e901c00009d201800013a40100002747fe00004b9ffc00078837f80041103ff6004e207fe0009c39ffc0008872ff800050e4ff0000a1c7ff0001438ffc0008810ff8000d005ff00021ffffe0001bfa7fc00077f1ff80006fe1ff00005fbffe00013ba7fd0017773ffa002eee7ff0005dd97fe0004af7ffc0003573ff80002acbff0000958ffe0000a413fc00174747f800328e4ff000211c8000001238ffe0002471ff800068ccff00041190000001231ffe0003463ff800068c4ff80009189fe40012313fc00024623f800028c43f000011883e000023103c000046203800008c40300001188020000230ffe0002461ff900048c3ff00009001fe00009f93fc00023f07f800027dfff00004f91fe00001f0ffc00003e07f800007bfff00000d9bfe00001b20000014363ffc00066b1ff00000d53fe00000f8ffe00001f1004000e3e1ff003087c3fe00010f83fe00531f07f800a83e0ff000507bfff00000f1ffe00001e300400123c5ff0030c78bfe00018f13fe00541e27f800a83c4ff00050787ff00000f07fc00011e0bf800103c0ff80120781fe00240f03fc00081dfffc00843bfff8000077ffe60010efffc00421dfff800043abff800007540100038ea7fc00c21d4ff800043a8ff8012c751fe00258ea3fc000b1d43fc00003a83f800007503f00000ea03e00001d403c00003a803800007500300000e8ffe00001d1ff80004303ff000045cffe00008b8ffc0001090ff80000120ff0000023ffe0003041bfc8008082ff80002104ff6001c209fe0000040ffd8007081ff9000e103ff0001c203fe00000403fc000007fffb00020ffff000041d5fe400383a7fc00010747f800000e7ff600181cffe4003039ffc00060717f900020e1ff200001c3fe00000383fd80010707f800000dfff600041bffe4000837ffc000101f7f8001203bff60024077fe0004808bfc001d00fffb002201fff0004403dfe00030077fc000000e3f8000001c3f000000383e000000703c000000e038000001c0300000038020000006ffd800600dff8000c006ff00080007fec009800ffc0013001bf80014002ff40024005fe4004800bfc00090010000002001ff80000003fec0040007fc00010008000000000ff80004001fec0040003fc00010003f800040003f000080003e000100003c0002000038000400003000080000200008000000000
def c11_23:Cache:=bcb 9 40 7 8598585344 178 0x801e000009800200000180000000027fff0000037ffe8000037ffe4000037ffe2000037ffe1000027afe0000016bde0000026afe0000016ade0400016ade0000016a2e0000006a1e00000069ee00000069de00000063ee000009630e00001562ee00000662de04000262de00000a62ce000000620e040000620e00000761fe04000161fe0000075afe0000005a1e00000041de0000003afe0000083a360000143a1e0300143a1e00001439fe04000839fe000008393e000011390e00000038fe0000002bde00000c2afe0000102ade0400082ade0000032a1e00000d2a0e0800072a020000022a0000000229ff00000229fe80000229fe40000229fe20000229fe10000229fe08000129fe04000e29fe00000229e601000229e600000029de04000829de01000229de000002293e000000292e08000729220000002920000000291f000000291e800000291e400000291e200000291e100000291e080000291e04000c291e00000028e200000028e000000028df00000028de80000028de40000028de20000028de10000028de00000023be00001122e600000822de00003a22be000007220600000f21fe00005021e604000821e600000221e200000721e000000721df00000721de80000721de40000721de20000721de10000721de08000221de04000221de00001021c600000021be000007211e000036210e080008210e000002210604000821060000012102000009210000000a20ff00000a20fe80000a20fe40000a20fe20000a20fe10000920fe08000120fe04000220fe00000e19fe040001191e080002191e040002190e00000010fe00000302de04000902ce00000002c600000002be04008702be04000002be00008702be00000701fe04001501ee0c000201ee00018201ee00000201e604008601e600008001e600000001de04009001de04000601de00008a01de00000a01be04008201be04000001be00008201be000002011e040015010e0c0001010e000181010e0000010106040087010600008001060000000102040001010004000200ff04000200fe84000200fe44000200fe24000200fe14000200fe04008e00fe04000700fe00008700fe00000700ea00000200e200000100e000000100df00000100de80000100de40000100de20000100de10000100de04008300de04000100de01800200de00008200de000002001e040086001e000080001e00000000020000000000000000
def c11_21:Cache:=.nd 8598454272 0 c11_22 c11_23
def c11_17:Cache:=.nd 3326085120 0 c11_18 c11_21
def c11_26:Cache:=bcb 9 42 8 12897486849 179 0x231c017ff098c6ffdffc3a307ff7ff168c11fdffc263043f7ff0c8c107dffc2e3040f7ff0a8c101dffc2e304037ff0c8c1005ffc262ffff7ff07887fffffc0221cff7ff14880fffffc0205400fff08814ffe00822053ff7ff0880e003ffc52037ff8021480dffdffc5201c00fff11806ffe0084601bff7ff118061fdffc060183f7ff0180607dffc060180f7ff0180601dffc06018037ff01806005ffc0601800fff07805fffffc02017ff80207805ffdffc1e00000fff097ffffe00825fffff7ff093d77feffc64f5bffbff193d6ffdffc64f41ffbff173cfffeffc5cf3fff7ff1735e7fdffc24d5dff7ff153567fdffc18d57ff7ff0a3507fdffc54d3bfffff0134effdffc1cd39ff7ff013167fdffc18c3dff7ff081d07fdffc0073c007ff141ceffdffc24725ff7ff001c7fffffc0c71fff7ff0a1c77fdffc00577ff7ff6a156ffdffee055a007ff0d1563ffffc34558ff7ff081561fdffc2c5583f7ff0b15607dffc285580f7ff0a15601dffc28558037ff0b156005ffc2c557fffff08155ffdffce853fff7ffb914f801ffc8053cfffff2014f3fdffc3c53c7f7ff1a14f0fdffc7c53c1f7ff1e14f03dffc7853c077ff1e14f00dffc7c53c017ff1a14efffffc5453bff7ff5014e3ffffc20538ff9ff1014e3fdffc085387f7ff0714e0fdffc1c5381f7ff0714e03dffc1c538077ff0714e00dffc1c538017ff0714e0000003c537fffff0214dffe7fc40537ff8001014dffdffc40523ff7ff5c148801ffc78520fffff1e1483fdffc345207f7ff171480fdffc705201f7ff1c14803dffc70520077ff1c14800dffc70520017ff17147fffffc5051fff7ff361473fe7fc3851cff7ff011470000003c51bfffff02146ffe7fc3851bff8000e146ffdffc385187f7ff011460fdffc045181f7ff0114603dffc04518077ff0114600dffc04518017ff01145ffdffc24473ff7ff07115ffdffc60453ff7ff0210effdffca4438ff7ff1410e1fdffc1c4383f7ff0110e07dffc044380f7ff0110e01dffc04438037ff0110e005ffc04437ff7ff0910cffdffc0441fff7ff221073fdffc5041c7f7ff081070fdffc0c41c1f7ff0310703dffc0c41c077ff0310700dffc0c41c017ff04106ffdffc28417ff7ff020c87ffffc00054000000b014ffe0002c053ff7ff0b00e00000064037ff8001900dffdffc64034000000700cffe0001c033ff7ff070070000005c01bff80017006ffdffc5c0187f7ff010060fdffc080181f7ff0200603dffc08018077ff0200600dffc08018017ff0200600000020017ff80008005ffdffc200000000009
def c11_27:Cache:=bcb 9 42 8 22322118656 178 0xd4dfe00001f51ff90000fd47fe00014351df900008d477e00000b51cf800002d471e00001f51c3800007d470600001f51c0800007d470000001f51bfc00007d46fe80001f51bf900002d46fe000043517f900000d45fe00001f503f800036d407e400023501f800002d403e200023500f800001d401e000027500380000ad400600002b500080000ad400000002b4fffc0000ad3ffe8000274fff900001d3ffe20000b4fff80000ec00fe400006f1ff900001bc0fe40000aefff900001bbffe000006ee7f900000bb8fe000002edff900000b4dfe400802d37f800200b4dfe000002d1bf900207b46fe000806d1bf800001b45fe000802d17f800000b3ffe400826cfff800203b3ffe00000ecfc7800000b3f0e000002cfc1800000b3f02000002cfc0000000b3eff000002cfbfb00201b3efe800002cfbf900601b3efe400806cfbf900000b3efe001806cfbf800201b3efe000006ce3f900208b38fe00080ece3f800003b381e000002ce03800000b3806000002ce00800000b3800000002cdffc00000b37fe800006cdff900002b37fe00000ac41f800015b097e000056a5bf800000a8ffe000002a3bf800000a88fe000002a1bf800000a4efe00002291ff80000790ffe0002e2423f8000b9907fe000142407f80005c9011e00005e404380001c90106000072404080001c90100000072403fc0001c900fe80005e403f8000368fffe00003a21bf800002880fe4000021fff800000846fe0000520fff800011807fe200056003f8800157fffe20001defff80001730ffe00004cc23f8000082903e000020a3bf8000012893e000018a1ff8000012873e000004977f800009256fe000058957f80000624ffe00005493df80000824f3e00002093bf80000824dfe000004923f8000092487e000018920f800006246fe000004841f8000152097e000054821f800007207fe40000081ff8000072027e000024803f900000200fe000000801f8000011c87e200000705f8800001477e000008440f8000171093e000064420f8000081023e000040403f880003100fe00000c400f8000020fffe000008204f90000000ffe0002e0023f8000b90087e400080020f8800200081e000068020380001f00806000078020080001e0080000007801ffc0001f007fe80006801ff800050001fe000170005f90001e0013e20007800478000170010e000070004180001c00102000070004000001c000ff000070003fa00017000fe0000d8001f9000080003e20002000078000090000e000028000180000a00002000028000000000a
def c11_25:Cache:=.nd 22322102272 10 c11_26 c11_27
def c11_29:Cache:=bcb 9 42 8 36612083712 178 0xdf0004000077c00000608df0000008237c00000000defffc018237bfff00208defffc000237a80000205de9ffc008177a7ff00005de91fc000077a43f00002de907c0000b7a40f00002de901c0000b7a40300002de9004000077a40000000de8ffc0001a703ff000089b9ffc0005251fff0000c940ffc000424ffff8000893fffc0000e4e7ff0000d9383fc000024dfff0000290effc0005a41fff0006a906ffc00046403ff000b890080000036401ff000089003fe00036400ff000089001fc0002e4003f0000b90007c0002a4000f0000a90001c0002a400030000b9000040002e40000000088ffffe000223ffff0003a8feffc0001e3e7ff000b98f9800000823e5ff000158f93fe000823e4ff0000f8f91fc0006a3e43f0001f8f907c0007a3e40f0001e8f901c0007a3e4030001f8f90040006a3e4000000f8f8ffe000563e3ff000508c0ffc000162e7ff000088b9000000062e3ff000018b2ffc0001e2c5ff000008b0ffc000061e3ff80006871ffe00021fffff800097f8ffe00055fdfff0000a7f0ffc0001df03ff000057b9ffc0001dee3ff000017b2ffc00019ec7ff000017b13fc00001ec3ff000017390000001dcc800000086f7ffc00005bc3ff000036c0ffc00025ae7ff000166b8ffc00019acbff000156b200000021ac7ff800086b1ffc00021ac3ff000016abffc00025aa7ff00001678ffe000199c7ff80008670ffc0000d9abff800075ff002000257fbff003095feffc000257e0008001d5f7ffc00c457dfff000115f1002000817c3ff003135f0ffc0004d7c07f000015f00fc000097c01f000025f003c000097c007000025f000c000097c001000025efffe000057bfff000075ea0020004d7a7ff003085e9ffc00020400ff00006100000000043ffff000010f9400000043e4ff000080f9000000083e3ff000030c0ffc000202e7ff000140b8ffc000202cbff000110b1ffc0001c2c4ff000000b0ffc0000021fff00007080ffc00060200000000707fffc000081e7ff000290793fe000201e47f000010790fc000041e41f0000107903c000041e4070000107900c000041e40100007079000000501e3ff80002078ffc000241e00000007077ffc000041cbff000220723fe000241c87f000040720fc0000c1c81f0000307203c0000c1c8070000307200c0000c1c80100008072000000501c7ff80003071ffc000281c5ff40002070ffd000081c3ff000020701fc000001c03f0000007007c000001c00f0000007001c000001c00300000070004000001bfff00000006ffc000440000000008
def c11_30:Cache:=bcb 9 42 8 51577372672 178 0xfd0ff0002e3f27fc000b9bd0ff000042f27fc0000dbc8ff00000ac3ffc00010b08ff000036b43fc00000ac9ff000002b23fc00000ac2ff000002b03fc00000a8fff200026a23fc80015a81ff20005681ffc00001a00ff000002307fd00008880ff00004df28fc000197c8ff00000dc3ffc00007708ff000019b43fc000b86c9ff0002e5b23fc000506c2ff000171b087c000176c20f000071b081c0001c6c203000071b08040001c6c200000071b07fe000176c1ff0000d9b03fc0000e688ff200001a07fc80000607ff000051803fc000114c8ff40005d307fd000194c0ff400021203fc000013d0ff000034f27fc0000d3c8ff000020c40fc000073093f000020b23fc8000e2c8ff000008b0cfc000002c1ff000000b04fc000002c0ff000000a5ffc0006a290ff0002e0a41fd0000d2907f000020a40fc8000d2901f00002ca403c0000b29007000028a400c0000a29001000028a40000000b28fff80002ca3ffd0000828fff0000e8a27fc000b92897f400080a25fc000152893f200080a247c0001a2890f00007ca241c0001e28903000078a24040001e2890000007ca23fe0001a288ff40003ca23fc000502887f400020a21fc4000f2887f000008a207c000072880f00001ca201c000072880300001ca2004000072880000001ca1ffe00007287ff400840a1ffd00002287ff100040a1ffc00210287ff000040a0bfc0005c2827f400078a09fc000142823f200078a087c000172820f000070a081c0001c28203000070a08040001c28200000070a07fe00017281ff400034a07fc000362817f10003ca05fc00002280ff400838a03fd00001280ff100038a03fc0020e280ff000038a007c000012800f000004a001c0000128003000004a000400001280000000049fffe0000127fff00002485bfc0000c20fff00004083dfc0000820eff00000c823fc0000d2087f000038820fc000012081f0000088203c00002208070000088200c00002208010000088200000002207ff80000881ffc00002206ff40000081bfc00002201ff000000805fc0000c2011f0000008043c00000201070000008040c00000201010000008040000000200ff800000803fc00000088ff40005c207fd000190817f000008203fd00008080ff00000c1ebfd00010079ff00000c1e3fd00002078ff00000803bfd0020500eff00081403bfc00005007ff40083401ffc0020d007ff00003401bfc00206006ff000018003fd0020d000ff000834003fc0000d0001f0000040003c00001000070000040000c00001000010000040000000001
def c11_28:Cache:=.nd 51577368578 8 c11_29 c11_30
def c11_24:Cache:=.nd 36612079616 58 c11_25 c11_28
def c11_16:Cache:=.nd 12897484801 9 c11_17 c11_24
def c11_0:Cache:=.nd 1925185536 1 c11_1 c11_16
def cache11:=c11_0
end A146126Cert
namespace A146126Cert
theorem Cache.ZI {f:ℕ→ℕ} {k v:ℕ} {l r:Cache}
    (hv:(f k == v)=true) (hl:l.check f=true) (hr:r.check f=true) :
    (Cache.nd k v l r).check f=true:=by simp only [Cache.check,hv,hl,hr,Bool.and_self]
private def VV:table11=(List.range 6).map (masks 9):=by decide +kernel
private def data11_eq:data11=maskData 9 table11:=by decide +kernel
private def v11_4:c11_4.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_5:c11_5.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_3:c11_3.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_4 v11_5
private def v11_7:c11_7.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_8:c11_8.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_6:c11_6.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_7 v11_8
private def v11_2:c11_2.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_3 v11_6
private def v11_11:c11_11.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_12:c11_12.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_10:c11_10.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_11 v11_12
private def v11_14:c11_14.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_15:c11_15.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_13:c11_13.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_14 v11_15
private def v11_9:c11_9.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_10 v11_13
private def v11_1:c11_1.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_2 v11_9
private def v11_19:c11_19.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_20:c11_20.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_18:c11_18.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_19 v11_20
private def v11_22:c11_22.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_23:c11_23.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_21:c11_21.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_22 v11_23
private def v11_17:c11_17.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_18 v11_21
private def v11_26:c11_26.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_27:c11_27.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_25:c11_25.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_26 v11_27
private def v11_29:c11_29.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_30:c11_30.check (fun key => ckr 11 key bottom11)=true:=by decide +kernel
private def v11_28:c11_28.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_29 v11_30
private def v11_24:c11_24.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_25 v11_28
private def v11_16:c11_16.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_17 v11_24
private def v11_0:c11_0.check (fun key => ckr 11 key bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) v11_1 v11_16
private def ZA:cache11.check (fun key => ckr 11 key bottom11)=true:=v11_0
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
def trans11:=Uk data11
end A146126Cert
namespace A146126Cert
def tc11_5:Cache:=bcb 8 26 9 8240 76 0xf87d843e1f02ff879823e1e43bf17d59bc5d08cf1680bfc4156cf0fd227c3f08ef0f407fc3c06df0e80c3c234b4f0840f3c1f00ff078197c1d40ff0700ffc00033eff9023bfe03381f699605fa88817bc6205da178176326041a768103cd603f8f680fb986022ecb807b87601e84f79f640de7b841797e57de5e6f979761d5e5b80f7968109e419057901d6de3e68e78f0251e226e878819bde1e60f787821de1c04d7811979e00043097298c23ea8908f285023c834088298421e83f01f2a5005eb16017298405c85e016a02405a03c0102c5003ea8200fa24403ca1200f207c03c083008a9e802086f00781c801ca0f0070100000033
def tc11_6:Cache:=bcb 8 35 10 135704 75 0x1fe0efd03f7fde0407ef83bf40fbff80102f7fef1205affde0407dfc03d00fbf7f0d81f7e0efd03dffe0040bbffbc48167ff78101eff00f403dfdfc3607bf83bf40f6f777c002bff00205d7fde240b2ffbc080f5f807a01ebefe1b03d7c1dfa079ffc008173ff78902c7fef0203cfe01e8079fbf86c0f3f077e81e60f002060c1de240b97fc3c0162ff80003e5fef0a040bfddf01f97fb8680f1ff80102e3fef120587fde04078fc03d00f1f7f0d81e3e0efd03c5e01d0210bbffe094177f8410e2efe1810c43e00438087bc486b10780006220ef0a0403fe1d01787fbfe06d0ff7840ca1feef80fc3fdc301983843a03c0707fc1060e0f081c81c1df02003838603300f8010e001ef121ac02002674003fc8c9400780912c00f0000c401de4439003bc402100770d020001027bc8000226730000410d00000119d40000144180000263000000005a
def tc11_4:Cache:=.nd 135499 125 tc11_5 tc11_6
def tc11_8:Cache:=bcb 8 38 8 33624844 76 0x83fbfbd0020fefe040183fbf45009ffefef4007ffbf81005ffefd14027dfbfbd001f7efe04017dfbf45009efefef4007bfbf81005efefd14027afbfbd001ebefe040179fbfbd001e7efe040179fbf45009e3efef40078fbf81005e0f0ff43c783c3c1225e0f0e1485783c381105e0f0d24447804003859e00ff1e567803f8b91de0010101e78003c8171e000f179c7800389e45e00000c1777fffc7071dffff0c0d77fff85821dff20093b77fc7c65addff1f091277fc7c2029dff1e295c77fc786071dff00040d77fbffd001dfeff142077fbfc1021dfefef40077fbf89079dfefe140877fbf81005dfefd14021403b8383c4ff0e090f1003bc385c400ee1e161003b8383c40000000f0ffff49c3c3ff0e090f0803bc385c200ee1e160803b8383c20000000f07fff49c3c1ff0e090f0603b8383c17f0e090f0403bc385c100ee1e160403b8383c10000000f03fff49c3c0ff0e090f0003bc385c000ee1e160003b8383c00000000f
def tc11_9:Cache:=bcb 8 39 8 603984144 75 0x17107c42876e20f80d0e5c41f00a0fb88203f81f7103fc8c4ee20080287dc21f00007b820200013700bc06846e01008d8ddc02002b1ab803e2344f7007c4203ee00f81512dc01f0180ab803e0000f7004483402e008813945c01020c13b80202384b7004008c82e007f9988dc0012050bb80023e801700044548ae00088283dc00110408b800204a3b700040503ae00080280dc00100009780203e084f004040295e00800853bc00ff205f4401e000028003c00004f807800009e00f000013b01e000027403c00004e407800009c61f0003f3847e21534708fc06a54e1178841b9c22f0123a3843e3e05e7087c401e4e10f808389c21f0003f3843de407a700fc4291ce01f80d239c03011b813805e4147e700bc469ace017884079c02f02a5d3805e0301c7008083074e01008e271c020113a438040047387007c82038e00f88c0b1c01f000063802240a1a70044454fce00881299820000f000040000000207fffc40080000078000000000001
def tc11_7:Cache:=.nd 603983904 2 tc11_8 tc11_9
def tc11_3:Cache:=.nd 33624115 15 tc11_4 tc11_7
def tc11_12:Cache:=bcb 8 38 6 2155880725 76 0x9f80f00d027e03bc7429f7ff0fb027dffc3ac09f7ff00b0a7dffbfec085800000060e000000182800000060600000018101e0053e04000000f808000000601078014f804000003e00078415c8001e0158a00078014f8000f1f73e0003bc79b800000003dff00000017fa1dffb1dfe3fffec97f82e01541fe07c45a17f81f02681fe078456c7f81e1033dfe078096b7f81e0132dfe07801417f81dffb1dfe04082007f810022b9fe03c81db7f80f117c9fe03c439f7f80f01e95fe03c038a7f80ef2e71fe000800b7f8001ef01fe00044277f8001001dfe0003fc87f800020a1fe00003ce7f80000005fdffffec93fa1dffbfcfe0b8416a3f82e015a4fe0787cd63f81e10398fe078037b3f81df1dc8fe037fec11fbff0eb007effbfec11f8ffffb247e03c40c01f80f00d007e03bc7421f7ff0fb007dffc3ac01f7feffb0016000000103800000040a00000010180000004040000001008000000401078014f004000003c000000001
def tc11_13:Cache:=bcb 8 38 6 4832895248 75 0x3ffc3c4200fff0f01203ffc3bc882ffeff1f003ffbfc4000ffeff0f003ffbfc0402ffeff0000397c000141e3f00005078bc78028fe2f000053f87c000141e171e00a3f85c00014fe0f1e10a7383c7806a2e0f1e00a3f83c3c7f0fe0f0ef236b83c00014fe0b000050781c000141e030000507804780007e0000000277fcb80690dff1f11b837fc7c0ae1dff1e1f8037fc7846abdff1e1083f7fc780ab1dff1e0182f7fc780281dff1e0001f7fc408340dff10027bb7fc3cbf00dff0f20c6b7fc3c7f00dff0f11cc77fc3c44dedff0f023977fc3c04cadff0ef338f7fc00814adff001f4037fc004566dff001051f7fc004108dff00025a37fc00050edff00005077fc0000099ff0e00005ffbfc3c007feff0000581c78028f607000053d80c78028f603000053d7fc7842a25ff1e01aa17fc3c7f0f5ff0ef237c81c3800012011e0001c7fcb806891ff1e0121c7fc77c88f006ff0f00001bfc0001006fef100c000000009
def tc11_11:Cache:=.nd 4831908376 0 tc11_12 tc11_13
def tc11_15:Cache:=bcb 8 39 6 9143586848 75 0x1e50010f53fc60021ea0f8807c3e8ff100087a9fe101f1fa73c203e215178407c3e8ff08081761fe10100136bc20021ea7f820043d41f000087a83dfc010f507bf0021ea0f7d0043d41ef90f8780fdf1010f027be05e214877c08082e0ef81008dc3df01f2e803be03e4155f7c07c7e0fef80f88d63df01f1082fbe03e1f40f7c07c3c07ef80897e81df011117bbbe0207d8077c040bf1aef80817601df01020cc7be020406f77c04044e5ef80808195df0100238bbe0025ea577c004b900ef800902cddf0011f51fbe0023e8477c0044568ef8008821ddf0010f507be0021e04d7c07c3e8faf80087a9f1f00f0f005fe0003c003fc0003c017f80000008e001f0fa3dc00021ea7b7e07c3e8f6fc0087a9edf01f1fa85be03e215737c040bb0f6f808009cc7f0001e000fe0001e001fc00000003000087a825f4010f504be03e214117c04004c210007878021f21f0f01c3e05e214487c07c40870f80f8092c000001e000000001e008000000003
def tc11_16:Cache:=bcb 8 40 6 17716744464 75 0xf800800ae1f8007c7e00f8007c46abf8007c420ff8007c0ab1f8007c060bf8007c0281f8007c0007f800448340f8004409eef80040bf00f80040831af800407f00f800404731f8004044def8004008e5f8004004caf8003fcce3f80004814af800047d00f800044566f800044147f800044108f800040968f80004050ef800040141f800040009b8007c028fb80004014f980004014188003c00018000003c0080000000017fffffc40478807c028f788004014f78407c028f784004014f78007c42a178007c06ae7800407f0f78003fc8e5580004014148003bc4004000003c0040000000003fffffc4003880040141382004014138007c068238003fc8c32000003c0020000000001fffffc4001880040141181004014118007c068218003fc8c308803c000108087c00070800bc068908007c048708007bc8960080003c000080000001007fffc40300040400090000404200000040048000003fc8820000007c0000000040000000003c0000000004020000000000
def tc11_14:Cache:=.nd 17280663834 15 tc11_15 tc11_16
def tc11_10:Cache:=.nd 9127862544 9 tc11_11 tc11_14
def tc11_2:Cache:=.nd 2153840912 1 tc11_3 tc11_10
def tc11_20:Cache:=bcb 8 41 6 34359935274 76 0xbfffa3fd67cfffd1feb063ffe8ff5830fff7ff98183ffa21ac041ffd0fe6060ffe877b0900ffbffc0f807fa3fd67c01fefff03e00fe8ff59effffc03c217fffe000173fffe11e23dffff0784cabfff47fac14fffa3fd6023ffdfef6010ffe886b0087ff43f98043ffa1dec0203fd1feb05007e8ff5827fffc000023fffc1e12197ffd1feb049ffeff7b0047ff44358023ffa1fcc011ffd0ef60081fe8ff582401f47fac11fffe000010fffe0f09104ffe886b0027ff43f98013ffa1dec0083fd1feb04401e8ff5821fffc000020fffc1e121843fdffe604200f7ff30e100000000907ffdfff0383ffeff085811fe886b0008ff43f981047fa1dec18200d1fe6240fff08770007ff83fe0003ffc1e10101ffd11d6000ffe88730007ff44358003ffa1fec101ffd0fe60002ff7ff81e017f47facf007fe01e0e003ff00008801ff7ff81e00ff84788f007fc1e12d003fd1feb3c017e8ff582007f47fac1002fa3fd60800fd1feb04005e8ff582001f47fac10007a3fd608001effe61c00068ff3120000000010
def tc11_21:Cache:=bcb 8 49 9 274877915184 75 0x400000787013600000047d51300000023c83480000001e041c0000000781c92000000b500088000005a80042000002d400208000016a0010200000b5000808005c5d43f404001f1f3522020008172835008007cba82c80400203e69c40200012e51da00ffff9e8001007fffcb801a803fffe5a000401ffff1f01020000800e80cd000007cbedcc800003c5f566400001e2d017a00000f0f01b500000787406080000207da6540000102f78c2000007a6e179000003cb4084800001e4075b400000f1e04a200000097298d0000004b502080000005a03c40000001e041a0000000e80cc200003c04c46100000020a28040000f0131102000000828a0080003c04c46040000020a28010000f0130e00800000828a0020003c04c22010000020a1d004002e0f807002000f8fe138010004041466004003e2144700200101fc2e001000088297000800043d038003fffe2001e001fffeff001000000f8fe418000007c46cfa000003e1f02f000001e11a5a000000f078194000007800066000003bfe033000001020d3b00000080fe3d8000004045d9600000201e84f000000f2fcaf800000787821c000003c08cbc000001e00043000000110530800000087a0fc00000003c0e4000000000033
def tc11_19:Cache:=.nd 60129673498 15 tc11_20 tc11_21
def tc11_23:Cache:=bcb 8 49 9 824633790787 75 0x60000008ed05f0000004390c3800000059241bfffff20d20a5fffff8860822fffffc42f4668ffffe1fa40143ffff0fd200a0ffff87e900503fffc3f480280fffe1fa401401fff00bd00200fff7fe6805007ffbfb7404800001ffd01040000010da0820000007f207500000007241e7ffffe21820808200f0fcd0484000787e6824200003bf340e0ffffe21c42607ffff10d10403ffff87e682410803c3f341208001e1f9a09040000efcd0381ffff88710980ffffc43441007fffe1f9a0902200f0fcd0481000787e6824080003bf340e03fffe21c42601ffff10d10400ffff87e682404803c3f341202001e1f9a09010000efcd03807fff887109c03fffc43441001fffe1f9a0900a00f0fcd0480400787e6824020003bf340e00fffe21c422007fff10d104003fff87e6824010007c3541e00800203b21d004000fff04e00200077e681801000043887e00400201ce5600200011d90f00100007f8244007ffc8388d6003ffe41a20a001fff00dd10000fff7ff68780000040765a000000201f0ea00000100d52d000000787bdb0000003c334da000001dfba65000000efcd1f80000008f522000000047659200000021e93500000010d11d800000016cc0c0000000335280000000000e8
def tc11_24:Cache:=bcb 8 51 7 1649267577387 75 0x14fffffe1fe441a1ffff83ba80b41ffff077501681fffe0eea02d01fffc1dd405a01fff83ba80b400ffeffea806801ffdfee502d003ffbfbea099fffffffc00833fffff87f91067ffffe0eea1e90ffffc1dd40520ffff83ba80a40ffff077501480fffe0eea02900fffc1dd4052007ff7ff5402400ffeff72814801ffdfdf5048fffffffe00411fffffc3fc8823fffff877e1d47ffffe0eea1e50ffffc1dd404a0ffff83ba80940ffff077501280fffe0eea02500fffc1dd404a007ff7ff5401400ffeff72812801ffdfdf5044fffffffe00409fffffc3fc8813fffff07750f1fffffe0fd91030ffffc1dd40460ffff83ba808c0ffff077501180fffe0eea02300fffc1dd4046007ff7ff5400c00ffeff72811801ffdfdf5042fffffffe00405fffffc3fc880bfffff877e1d087fffe0eea02107fffc1dd404207fff83ba808407fff0775010807ffe0eea021003ffbffaa002007ff7fb9408400ffefefa8207fffffff00200fffffe1fe4401fffffc3bf0e83fffff07750f03fffffeee57e07ffffdfdcb340fffff83b960003ffff07f507003fffe0fea0e003fffc1fd41c003fff83fa838003fff07f5070001ffefef7100003ffc3fd4480007ff8035400000ffefff2880001ffdffd5000003ffbfdea2000000383f5598000000000060
def tc11_22:Cache:=.nd 1649267573248 48 tc11_23 tc11_24
def tc11_18:Cache:=.nd 824633790752 135 tc11_19 tc11_22
def tc11_27:Cache:=bcb 8 52 6 13194676408352 76 0xd03f800047d47d03f800047d08d03f800044568d03f80004410ed03f800043d41d03f800043c09afffa007c3e8fafffa00043d4f901fa00043d41900fa00043d419007a00043d419003a00043d419001a00043d419000a003c3c0190002000078009000200003c0190002000000028fffb007c3e8f8fffb00043d4f8fffa008042d08fffa007c7e978fffa007c42968fffa007c3e8f8fffa00447f508fffa0040bb0f8fffa004004cf8fffa00043d4f501fb007c3e8f501fb00043d4f500fb00043d415007b00043d415003b00043d415001b00043d415000b003c3c0150003000078005000300003c0150003000000024fffb807c3e8f4fffb80043d4f4fffb007c7e974fffb007c42964fffb007c3e8f4fffb0040bb0f4fffb004004cf4fffb00043d4f301f800043d41300f800043d413007800043d413003800043d413001800043d4130000000078003000000003c0130000000000022fff8008042d02fff800447f50101f800043d41100f800043d411007800043d411003800043d411001800043d4110000000078001000000003c0110000000000020fff9007c3e8f0fff900043d4f0fff8008042d00fff800447f500fff800043d4f001f800043d41000f800043d410007800043d410003800043d410001800043d4100000000078000000000003c010000000000002
def tc11_28:Cache:=bcb 8 41 6 70437463663364 75 0x41fffeefc020ffff7060107fffb4700803fffc220c0001de260a0000769786bfffff84414fffffc22024000dd1c010ffff77e0087fffb830043fffda380200fffe11050000ef130480003b4bc42fffffc22094000dd1c008ffff77e0047fffb830023fffda3801007ffe11048000ef130440003b4bc413fffddf8009fffee0c004ffff68e00200fff844110003bc4c108000ed2f0c2010ef060e1000b7898908003bc3c384001dd2e581007ff061208003bc50004001dc3c002000ed2e080ffff7fe0007fffbc30003fffddf8001fffee1c080ffff70600017fff8441007fffc220802fffe110400ffff0882005fff8441001fffc220800bffe1104003fff0882000fff844100043bc1838000ffe0c2400016f132000007bc9e100003dc6f080001e004000000ef9358000077c50f00003bc6d880001de242c0000ef0b020000778307000020032000000fe33b4000078840000003c061b00001e010000000ef28c40000778fbe00003b8be500001dc3e500000ed3f9000000008960000000000
def tc11_26:Cache:=.nd 70437463663141 39 tc11_27 tc11_28
def tc11_30:Cache:=bcb 8 54 8 70456791015701 75 0x3feb8000f0fb16ffae0003c078dbfeb8000f00b14ffae0003bfec23feb8000ef1b0bffae000080419ffeb80000210cfffae000007fc67feb80000120d2ffae0000044163feb8000010f2bffae000003fc2bfeb800000fb2dffae000000c1b3feb8000001f22ffae0000004043feb8000000b2bffadfffffffc0bfeb7ffffffb10ffadfffffc6c52ffb8801e0050fbfee200000003e0038801e0050f800e200000003dfff88000000017ff62000000005ffc88000000017ff02000000005ffbc800dffb017fee9fffc3ac01ffba7ffeffb017fee9fffbc2c0dffb8c01e0050f7fee300000003dffb8801e1051c7fee2007805489ffb8800f1f70f7fee2003bc786d7fb80000000013fee0000000004bfb80000000011fee00000000045fb80000000010fee00000000042fb800000000107ee000000000417b800001000703ee00000000040bba00ffffb0902ee003fffec240bb8001dffb0702ee000004409c0bb800000ff0802edffffffec2407b800001ef0000ee0003bcb89003b8000002028001e000780143c007800000000f00160000000004004800000000100100000000004003c000dffb01000e7fffc3ac000039fffeffb01000e7fffbc2c100038401e0050f000e100000003c0038001e10521000e00078054b80038000f1f70f000e0003bc78980018000000001000200000000000000000000000
def tc11_31:Cache:=bcb 8 42 10 140737488425772 75 0x3fffc77e40c9fff1df90127ffbf7d000803ffd0702e00fc37e417803f0de800a0003f83c1e80000f0102e0000382c1b7fff1df902d7ffff7d01a4000fff0018803cb7e47a200f0ee40b0803c37d02b200f0de4040803c3410142000fe0e00080007c043320000ff00007ffcb7e42c1ffefef40007ffbf810001ffefdf400017fff41c0705ff0df904017fc37a00203fffd0701c0ffc37e41003ff0de80080bfff41c0702ff0df90400bfc37a00201fffd0701c07fc37e41001ff0de800805fff41c07017f0df904005fc37a00200fffd0701c03fc37e41000ff0de800802fff41c0700bf0df904002fc37a002007ffd0701c01fc37e410007f0de80080183fbc00e00600df904400fff41c07003f0df904000fc37a0020030feec0a000bff7d01400100eec060003cb7e467000f0ee40b4003c37d02b000f0de4040003c3410140001fe0f1b800043c4e1300010f013380003ffc0210000fef00380003fbb0280000fe1f26c00007c04b900001e0b2f800003fc03100000eec0600000386c7f00000df9044000000001d
def tc11_29:Cache:=.nd 140737488425532 16 tc11_30 tc11_31
def tc11_25:Cache:=.nd 70455717330976 0 tc11_26 tc11_29
def tc11_17:Cache:=.nd 13194139668779 16 tc11_18 tc11_25
def tc11_1:Cache:=.nd 34359874091 32 tc11_2 tc11_17
def tc11_36:Cache:=bcb 8 47 9 140741783396909 76 0xfd00077bec1dfa00077ff96bf3fffff0820fe4001de1a32fc8003bbec31f8fffffff973f1fff0f0839fe3ffe1dee1cfc7ffbbc0c3df8fff7709843f1ffeedf3017e00c1bbe633fc008377cc67f800077ffc2ff0000ef1e59fe0001ddf63bfc00037c7569f80006f018cff0000ddf319fe00000020b9fbfffffffe21f7fffff8d37befffffef727fdffffdc4c5efbffffb80c8bf7fff87841e3effff0ef71ffdfffdfc063e2bffffb8181a57fff7f7c078afffefee7010e3ffe1df0041c7ffbbbcc0038fff7701800703ffee06050e07fdfdf0171c0ffbfb9c043800077870c4700000000098dfffffe14211bfffc3be01827ffff7030344fffefef80f09fffdfdce020c7ffc3be00818fff777980031ffeee03000603ffdc0c0a0c07fbfbe02e180ff7f7380830000ef0e188600000000130bfffffc284217fff877c0301ffffee060703fffdfdf01e07fffbfb9c0408fff877c01011ffeeef3000201ffdc0c0a0403fbfbe02e0807f7f7380810000ef0e1882000000001303fffffc284207fff877c03007fffee060780fffdfdf01e01fffbfb9c0400fff877c01001ffeeef3000000ffdc0c0b0001fbfbe02e0003f7f7380800000ef0e15000000000013
def tc11_37:Cache:=bcb 8 56 9 141014513754421 75 0xff7f001fffd61eff7f0005e1ec06ff7f0003e20c08ff7f0003dfdc08ff7f0003dfda28ff7f000223d075ff7f000221e531ff7f000205d023ff7f000202054cff7f000201c013ff7f0001ffda30ff7f0001e5ce73ff7f0001e3eecdff7f0001e39609ff7f0001e1fc16ff7f0001e01c15ff7f0001dfd614ff7f000041c074ff7f000005c076ff7f0000059e18ff7f000003e0c8ff7f000003c03dff7f000003be5aff7f0000039e09ff7f0000039612ff7f00000200c6ff7f000001de88ff7f000001c012ff7f000001b623ff7f0000019e08ff7f0000019609ff7effffffd61ebf9f1001ddfc0bbf9f0fffffe017bf9f0fffffbe02801f0001de1c24801f000000002b801effffffde0e7faf0001ddfc0e7faeffffffe01e7faeffffffbe027f9f40001fe0047f9f3fffdfd6007f9f3fffddf6007f9f0003e00c317f9f000201f0137f9f00020004207f9f00001fe00c5f7f1001ddfc075f7f0fffffe0105f7f0fffffbe023f7f1801ddfc073f7f17ffffe0103f7f17ffffbe02027f0001dfb608027effffffb61000ff0003bfd66500ff0001dfd68a00feffffffd686007f0001e1b616007f000001b62d000f0001de1c23000f000000002c000effffffde0e00070001de1c220007000000002c0006ffffffde0e00030001de1c230003000000002c0002ffffffde0e00010001de1c1c0001000000002c0000ffffffde0e00000001de1c1100000000000020
def tc11_35:Cache:=.nd 141014513754404 14 tc11_36 tc11_37
def tc11_39:Cache:=bcb 8 44 8 281474977767952 76 0xbfff000051c81ff010050081feff0f00081feff0000081fefeff00081fefef1002803f00005177fff1010d007fff100171e7fff01005075fff000051c41ff010050041feff0f00041feff0000041fefeff00041fefef1002401f00005173fff1010d003fff100171e3fff01005072fff000051c21ff010050021feff0000021fefeff000200f00005171fff1010d001fff100171e1fff010050717ff000051d11ff010050011feff00000100700005170fff1010d000fff010050709ff010050009feff000000803000051807ff1010d0007ff010050705ff0f0001f03ff2f01b0603ff1ef231c02000ff1230020002005b00200000f0120200000002f01ffffff00901fffff102c01ff2001b2301ff1f01a1b01ff1110d4f01ff11017d601ff0ff232b01ff020056201feff1000901feff0f00001feff0101501feff0000601fefeff000005f0000512003f0000512002f0000512001f000051200170000512000f0000512000b00005120007000051200051ef1308000510005130003000051200021ef122800020f0001300000ff1230000002005740000000f01200000000023
def tc11_40:Cache:=bcb 8 56 9 281749854687520 75 0xff803ffe03e016ff803ffe020035ff803ffe01e00eff803ffe002033ff803ffdffe002ff8000dfffe04fff80000203f914ff800002023774ff80000201f06bff800001dfe03fff800000241b20ff80000023f926ff800000222fb9ff80000021e8a1ff7fffffffe04fff7ffffe420aabff7ffffe41e88abfa00ffe21ea17809ffffe23ea0b809ffffe23c8007faffffe21ea1c7fa03ffe41ea007fa03ffe03c0007fa03ffe01e0007fa03ffe01c0007fa03ffe0000027fa0000023fa007fa00000220e1f7f9ffffe41ea075f800ffe21ea123f8017fe21ea120280401e21c0330280001e21c03302800001e1c030027ffffe23c809027ffffe21c03301000001e1e06d0100000001e08200fffffe21e06a008ffffe23ea0a008ffffe23c8000087fffe23ea0a0087fffe23c8000083fffe23ea0a0083fffe23c8000081fffe23ea0b0081fffe23c8000080fffe23ea0b0080fffe23c80000808003e3f43f008080020206aa00808001e1c0000080800023ea0d0080400203f416008040002206a200803ffe43ea6300803ffe43c80000803ffe05c00000803ffe03e01600803ffe03c00000803ffe02003500803ffe01c000008000c1e1c030008000020416e600800001e3c02f00800001e1c0300080000025fa7100800000240f480080000007d85e0080000003c042007ffffe43ea72007ffffe43c833007ffffe25c818007ffffe23c03c00000000000014
def tc11_38:Cache:=.nd 281749854626080 7 tc11_39 tc11_40
def tc11_34:Cache:=.nd 281474977767936 9 tc11_35 tc11_38
def tc11_43:Cache:=bcb 8 56 9 422213001949733 76 0xffffbfffddd60cffffbfffdbf6088020001fddd60a801fc01fddd60a801fc0039dd607801fc001c1ee1b801fc001be1c25801fbfffe00028801fbfffdfde08801fbfffddd60a0100001fdfd6a200ffc01fdfd69700ffc0039fd66d00ffc001bfd69800ffbfffe2012d00ffbfffe1de6700ffbfffdfd6970080001fddf6a0007fc01fddf686007fc0039df665007fc001bdf68b007fbfffe0212d007fbfffdffea2007fbfffddf6860010001fddd60a000fc01fddd60a000fc0039dd607000fc001c1ee1a000fc001be1c25000fbfffe00027000fbfffdfde08000fbfffddd60a0008001fddd60a0007c01fddd60a0007c0039dd6070007c001c1ee1a0007c001be1c250007bfffe000270007bfffdfde080007bfffddd60a0004001fddd60a0003c01fddd60a0003c0039dd6070003c001c1ee1a0003c001be1c250003bfffe000270003bfffdfde080003bfffddd60a0002001fddd60a0001c01fddd60a0001c0039dd6070001c001c1ee1b0001c001be1c250001bfffe000280001bfffdfde080001bfffddd60a0001001fddd60a0000c01fddd60a0000c0039dd6070000c001c1ee130000c001be1c200000bfffe000230000bfffdfde080000bfffddd60a000040059fe60f00004003c1ee2900004003be1d18000040039dd60600004001e0005900004001dfde41000000c1bdd60800000003c00a4100000001e1ee2a00000001de1cb800000001bdd608000000000000c3
def tc11_44:Cache:=bcb 8 57 8 562949953429796 75 0x400008003fffc6600004001dffc110000200010f13a80000ffff8ee00400007fffc3b04200003fffe1b80100001fffeffc1180000000f883b140000000407e48e000000020207290000000010f11e40201007ff7e06a0100003ffbf029007ffffffdf8148000400100010240001000080083200000000400448821fffffffe20240101ffff0dc0020080ffff7f600100407fffbbf00005ffffffffe21e0180000000f11200c000000070040041fffffffc4040207ffffffe2020101fffffff10100807ffffff88080401ffffffc40402003fffe1b80001001fffefec0200800ffff77e02004000007c01c400200000201f22c01000001000324007ffffffff887803000003bfb028017fffffffd8180080000000dc09001fffffff7e04000207fffc3700000103fffdfd80000081fffeefc0000020ffff86e00000107fffbfb00000083fffddf80000021fffefec0000008ffff7f600000018003bfb0280000402001b8120000200fffec0d00001007ff7e05800008007c0180c00003fffe1d80400001ffff0dc0000000ffff7fe01000007fffbfb00400000061dfd8140000001000dc0900000007fff60600000003ffbf0200000000203f218000000010013120000000078fc04000000003c4202800000001e01e0e0000000001f1090000000000f0038000000000404280000000001e2040000000000f011000000000070038000000000370240000000000220c00000000000012
def tc11_42:Cache:=.nd 562949953429781 1 tc11_43 tc11_44
def tc11_46:Cache:=bcb 8 57 8 844426003948053 75 0x407ff7ffbbbec0a03ffbffddc160901ffc000ef161080ffe00000040bc07fefffffc489203ff7ffdfe001f00bfbfffeefb0a805fdfff7f7d89c01fefffbffac3a007f7ffdfc161f0007dffeefeb008003efff777d804001f7ffbb82c020007bffddfd6010003dffeeefb008001efff770580400077ffbbbec020001bffdddf6010000400000080080000ffff77d853ffff803bffac39ffffc01dfdf626ffffe00efe0b127ffff000778a81bffff7ffbbfec09ffffbffddfd600ffffdffeef0b027fffefff777d80bffff00bfbbec29ffff801dffd61cffffc00efefb137fffe0077f0587bffff0000042031ffff7ffffe4418ffffbffff107087fffdffff80b853fffeffffbc781dffff7ffe020018ffffbfff00ef007fffdfff8008083fffefffc000001ffff7ffdfffe04ffffbffeffef007fffdfff7ff5873fffefffbfc8031ffff7ffdfe1e0cffffbffeff00027fffdfff7f7d89bfffefffbf82c3d00003fffddf6a47fffe00efefb4d3fffe017f77da81ffff003bfbed2cffff8001bdf67e7fffbfffeefb503fffdfff8008469fffefffbfffc8cffff7ffdfdf696400fbfff000007007fdfff800009003fefffbffbc2000ffc01dffd666007fc00effeb33003fe0006ff598001fefffc04018400ff7ffe01de12007fbffeffeb330003dfff8000038000efffc00001c00037ffe00000e0000bfff00000700001fff80000380000fffbffbc0000000001de1c3400000000000008
def tc11_47:Cache:=bcb 8 56 6 1128101077590293 75 0xff80e7fffc3ac0ff80e7fffbfec0ff80e7fffbc2c0ff8067fffbfec0ff8027fffbfec0ff802000404200ff802000400480ff800000404200ff800000400480ff7ff8003bfecaff7fe804003aceff7fe803fffed3ff7fe803ffc2d2ff7fe8007c0543ff7fe7fffc3ec2ff7fe7fffc3ac0ff7fe7fffc02c2ff7fe7fffbfec1ff7fe00c3bfecaff7fe004003aceff7fe003fffed3ff7fe003ffc2cfff7fe00040820cff7fe00040088cff7fe0003c81c8ff7fe0003c45caff7fe0003c0787ff7fe00000800cff7fe000007bc0ff7fe000004410ff7fe000004000ff7fe000003fc2ff7fe000003bc0ff7fe000003aceff7fe00000080cff7fe0000003c6ff7fe000000002ff7fdffffffed3ff7fdfffffc2cfbf7fe000004014bf7fe000003bcf8f83e0000000017fffe00000000f7fbfe00000000f7f81e0000000017f80e0000000017f8060000000017f8020000000017f8000000000017f7fe7fffc3ac07f7fe7fffbfec37f7fe7fffbc2c67f7fe0007c05907f7fe00040421d7f7fe0004004ab5f7fe0003bfeca5f7fdffffffed73f9fe000003ad03f7fe8000440123f7fe0000440141f8fdfffffc2d11f7ff0004004021f7fe8000404081f7fe0000404141003e0000000010f83e7fffc3ac00f83e7fffbfec00f83e7fffbc2c000ffe00000000f003fe00000000f0001e0000000010000e000000001000060000000010000200000000100000000000001
def tc11_45:Cache:=.nd 1128099466973696 0 tc11_46 tc11_47
def tc11_41:Cache:=.nd 844425467138586 16 tc11_42 tc11_45
def tc11_33:Cache:=.nd 422213001949716 26 tc11_34 tc11_41
def tc11_51:Cache:=bcb 8 57 6 2251834710298896 76 0xffff0002021e077fff8001010004ffffc0008078825fffe0000800683ffff00000020017fff8000000f003fffc0000000805fffe0000000001fffefc062000057fff7e01010f03bfffbf008080027fffdf80403c40ffffefc002241a67fff7e001102733fffbf000810611fffdf80040470afffefc00200463ffff7e000120533fffbf00008fa01fffdf800044550fffefc000220a07fff7e00011040bfffbf000087a01fffdf800043c0efffefc000204a67fff7e00010141bfffbf000080285fffdf800040013fffefc0001e207dfff7e0001005422003f00008028300fdf80004014f803efc000200a7bffffe000100505fffdf000080282fffe78000401417fff1c000200a0bfff86000100505fffc0000007800fffe00000000037ffeffffffe2033fff7e002001b41fffbf0008886bcfffdf8004405eb2ffefc0020000517ff7e00010005c803bf0000878203ffe000008415a1ffefc000420ab08037e0000f10443ffc1000880a841ffe00000805480ffefc000402aa04407e00010050420040000007800100200000000000800ffffffe20000bf7e00010053c02fbf00008029e00fff800040141007f7c000200a0803f9e00010050401fc700008028200fe1800040141007f0000001e00003f8000000000801fbffffff880800fdf8008006d0007efc002221ab803f7e00010053c005bf000800014002df800040013000efc00021e0700037e0000f103c0000000000780000000000000000
def tc11_52:Cache:=bcb 8 57 5 4503601774928167 75 0x7ffffc0077f7cbfffffe000007d99fffff00000020cfffff7ffff1f547ffffbffff882abffffdffffc030fffffefffe03dccfffff7fff01dd07ffffbfff807f43ffffdfffc03b81ffffefffe01da2fffff7fff00dd07ffffbfff806cbbffffdfffc00399ffffefffdfffa6fffff7ffeffee17ffffbfff7ff4cfffffdfffbfbe5f7fffefffdffdd08400f7ffeffee0c03ffbfff7ff73e00ffdfffbffb9f0000efffdffdc1800037ffeffee0c0000bfff7ff70600001fffbffb82ffffffffdffdc17ffff9ffef0d903ffffcfff77f48dffffe7ffbbbe4cfffff0001e00907ffff800000f6f0bfffbffff7f4a85fffdfffbffa6e200fefffe01b300ffff9fff10eed07fffbfff887758200fdfffbfbe620ffff7ffffffc207fff9fff0ffe403fffbfff87ff501203dfffbffb820801f3ffde1b200400f9ffeefe9002007cfff777c8005ffdfffbffb9e017fefffdffdcf008077ffeffee080401bfff7ff70402005fffbffb8201000fffdffdc1007fffffeffee0803ffcfff786c8001ffe7ffbbfa4400fff3ffdddf24007ff8000f0048003ffc000007b5c01ffdfffbffb9e0017effffdfd2a000bf7ffeffe998003fbfff806cb8000fdfffbfbe5e0000f3ffde1b20000079ffeefe9000003cfff777c800000e7ffbc3640000073ffddfd20000039ffeeef9000000cfff77f48000006000003d80000013ffddfd2000000800000f6000000400000000000000000003d8000000000000000
def tc11_50:Cache:=.nd 4503601238053136 10 tc11_51 tc11_52
def tc11_54:Cache:=bcb 8 59 5 9007199255798272 75 0x10000007f7ff9212000000fefff1514000001fdffe2128000003fbff881cbfffffff7ff8ac10400fffefff150a01fffffdffe2af401fffffbffc55e80003fff7ff8a8500003ffefff150a00003ffdffe2a1400003ffbffc542800003ff7ff8a85000001feff00002000003fdfde2034000007fbfb880c7fffffff8f795c0ffffffff1001df02ffffffe1de20a05ffffffbffc42e0803ffff8000040100001ff01015d01ffffffe0202b60200fffffff88220401ffff7ff1044080003ff0ff2510100003fe01e4a801ffffffc03c96802807fff7ff8a84040101feff00000080203fdfde2000100407fbfb88000180003f8ef8d3c0300007efff157802fffffdffe2af00401fffbffc54200801fff7ff8a8401001ffefff150802001ffdffe2a1004001ffbffc542008000ff7f80000010001fefef1010020003fdfdc404003fffffc7bcae0007fffff8800edc00fffffefff15780017fffe1de20a0002ffffbffc4260003ffff80000380003fffeffe2078000103fdfe00000000207fbfbc400000040ff7f71000000041feff00000000083fdfde2000000107fbfb880000001fff8800e80000021fefef100000003ffe2003a00000047fbfbc400000007ff8800e8000000fff0ff270000000ffe2003a0000001ffc3fc9c0000002ff8778828000002000000070000003ffffe2130000007ffff8824000000ff8f7950c000001feff01010000003fdfe00000000007fbfbc804000000ff7f78804000000020ef10500000000000000e
def tc11_55:Cache:=bcb 8 53 5 18014398777926144 75 0x400000000792c9804020077c69ec0200ffffe2af40101ffff000020080ffff7880100407fffb880060001003be34f300007ffff157900403ffff8a8480101ffffc54240040ffffe2a1200107ffff150900043ffff8a84800120077889040009001be201200027fff0000100013fff7880880009fffb880840001803be34f20000bffff15790000400f795c080002007806ae40001003be55620000801001db9000040078863c80002003b8cde01800001de20a00bfffffff109004000000000380100803ff8820007ffffffc40e00081ffff000000040ffff7880000207fffb880000100002003a000041ffff000000020ffff7880000107fffb880000080002003a000021fffef10000010000800e8000047fffbc40000020002003a000010000ff27000004ffff78800000200040074000010001fe4e000006000ef105000010080000380000803ffc4240000401ffc41000002001ef2a180000ffff8080800007fffc000000003fffde40200001fffef10080000018778828000000400001c0000001ffe2120000000ffe20700000000f815a800000007bcece00000002023ac00000000ff37600000000788e2000000003c0b1400000001de66700000000ee43300000000008ab0000000000410000000000004b0000000000015000000000000a080000000000100000000000000e
def tc11_53:Cache:=.nd 18014398777925941 12 tc11_54 tc11_55
def tc11_49:Cache:=.nd 9007199255798032 19 tc11_50 tc11_53
def tc11_58:Cache:=bcb 8 60 6 18155136266347053 76 0xfe007fc00377d40fe007fc00377cc7fe007fc00003c0bfe007fbffffc2bbfe007fbfffc77c6fe007fbfffc3be3fe007fbfffc37c1fe007fbfffbfff1fe007fbfffbfda2fe007fbfffbc1a5fe007fbfffbbd89fe007fbfffbb8d1fe007fbfffb859efe007fbffc03a11fe007fbffc035c0fe007fbffbffe29fe007fbffbffa07fe007fbffbff9cffe007fbffbfc222fe007fbffbfbdd8fe007fbffbfba02fe007fbffbfb8d0fe007fbffbf7ccdbe000000037bb4fbdfffffffbfba1081fffffffbffa1681fffffffbff5d67fffffffffb81877ffffffffbfbe147ffffffffbfb9c27f003ffffbfba017e800020037bb4f7e80001ffbfba0f7e400000037bb4f7e3ffffffbfba0f7e001ffffbfba017e000ffffbfba017e0007fffbfba017e0003fffbfba017e0001fffbfba017e0001000377d487e0000ffff7b8c17e00007ffbbf4c07e00007ffbbb8c37e00007ffbb7cc67e00000003bbf907e000000037fb577e000000037bf567dffffffffffc1e7dffffffffc37cf7dffffffffb818f040000803bfb8d7040000003bfb8d603ffffffffbb8ca03fffffffbffe1503fffffffbff9d303fffffffbfb8d60280001ffbffa140280001ffbff5cf020200803bff4d0020200003bff4d00201fffffc03a0f0201fffffc035c70201fffffbff4d00200007ffc3fa1a020000000003c0401fffffffc3fa160080001fffb81870080001ffbfbe120080001ffbfb9c2000100003bf7cd00000fffffbfc20f0000fffffbf7cd0000000fffffbe020000007ffc3be0600000000000000b
def tc11_59:Cache:=bcb 8 42 6 36028934458048794 75 0x21fff87fec083ffeff060207ff84398081ffe0ff60207ff83c181803fe1ffb0a00000004027ffff0f190d7fff87fec24fffe1ffb011fff87fec043ffeff060107ff84398041ffe0ff60107ff83c181401fe1ffb0900000004023ffff0f1910bfff87fec227ffe1ffb008fffbfc18021ffe10e60087ff83fd8021ffe0f0604803f87fec2200000010087fffc3c64417ffe1ffb084fffbfc18011ffe10e60047ff83fd8011ffe0f0604401f87fec2100000010083fffc3c64409ffe10e60027ff83fd800803e1ffb08200000040207fff0f190c1007fffd8704001001024100000020703fffff1854080387fd9001fff10fe0407ffc4020101fff0f182407ff84798001ffe10f62007ff84398001ffe10062007ff83fd81005fe1ffb0800ff87fec2002fe1ffb08007f87fec20017e1ffb08003f87fec2000be1ffb08001f87fec20003e1ffb080007fffd870000e1ff640000040040f0000011119c00000408620000001ee0000000044270000000fe3c0000003b800000000e600000000082700000000e280000000001
def tc11_57:Cache:=.nd 36028934458048784 7 tc11_58 tc11_59
def tc11_61:Cache:=bcb 8 54 6 36028977407598869 75 0x3ffd8800400383fff62000110063ffd87fffc7ac0fff61ffff0fb03ffd87fffc3ac0fff61ffff00b07ffd8000408204fff6000101128fffd8000044021c0060000ef1e3f001800000041dc005ffffffff0a00d800877c2c78036000fff0b5200d800077c2c780360000ef2e7a00d800000082a80360000000f6200d7fffffc2d47ffe000000100dffe80000004037ff8000000100dffdc0000004037ff6800000100dffd88007c05407ff62000101045ffd87fffc02c07ff61fffef1b01ffd80007c09a57ff60001011865ffd80004041ca7ff6000100229dffd800004042460060801e0053d801820000000f400e0001e0053d003800000000f400a0000000005002000000000140070000000005001a00000000140064000dffb0500187fffc3ac040061fffeffb0500187fffbc2c340060001e10589001800078056e40060000f1f73d00180003bc7a72ff608000000087fd830000000205f600000000080fd800000000202f6000000000807d80000000020176000001001c05d8000003bc000f6000000000802d8803fffed000b6000ffffb4002d800077fec700b60000effb4402d800000442900b6000000ff3c02d7ffffffed00076001000eb1c01d8000783ac00076000002004401d8000007bc00076000000eb1c00d800077c2c70036000000208800d7fffffc2cd000200000000080000000000000
def tc11_62:Cache:=bcb 8 61 6 36310959190450948 75 0x5eff801001de163ef7fc007ffff08a0fffe003ffffc45c7fff001ffffe00b3f7f801000ed2f2dfbfc007ffff10b0fdfe003ffff84027e7f202003bc2c7bf3f900ffffe113df8fc00c00ef0b1efc7e005ffff844f7dff101ffffc220beff840ffffe1105f7fc107ffff0882fbfe043ffff84417dff011ffffc220beff805001dd1e3df7fc028006f0602fbfe00bfffbbf007dff005fffdc1813eff802fffed1c11f7fc00800f713aefbfe0040077c59d7dff002003bc4d13eff801000ff1979f7fc0080078041efbfe004003b4bdb5dfefffffffc2221f0f7ffffffe110cf7fc00ffff77e007bfe007fffb83003dff003fffda3809eff800000ff1908b7fbfffffff08883c1dfffffff84431dff003fffddf800eff801fffee0c0077fc00ffff68e023bfe000003fc64215fefffffffc22207037ffffffe110c37fc00ffff77e001bfe007fffb83000dff003fffda38086ff800000ff190827fbfffffff08880c05fffffff844305ff003fffddf8002ff801fffee0c0017fc00ffff68e020bfe000003fc64205ff000001fc46181ff7fffffff11240ffbfffffff800e0401fffffff844301ff003fffddf8000ff801fffee0c0007fc00ffff68e0203fe000003fc64201ff000001fc461807f80200ffe0c6c03fc0001877062201fe00003ff831a00ff000003bc183807f800000ee2f9403fc0000077062201fdfffffffc87600fefffffffe213007f7ffffffe0c6801fc7ffffff88be000000803ffbf09000000001ffdf848000000001defc000000000000008a8000000000000007
def tc11_60:Cache:=.nd 36310959190450688 9 tc11_61 tc11_62
def tc11_56:Cache:=.nd 36028973112631573 0 tc11_57 tc11_60
def tc11_48:Cache:=.nd 18155136266346807 4 tc11_49 tc11_56
def tc11_32:Cache:=.nd 2251834710298656 0 tc11_33 tc11_48
def tc11_0:Cache:=.nd 140741783396663 33 tc11_1 tc11_32
def V0:=tc11_0
end A146126Cert
namespace A146126Cert
private def tv11_5:tc11_5.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_6:tc11_6.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_4:tc11_4.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_5 tv11_6
private def tv11_8:tc11_8.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_9:tc11_9.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_7:tc11_7.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_8 tv11_9
private def tv11_3:tc11_3.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_4 tv11_7
private def tv11_12:tc11_12.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_13:tc11_13.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_11:tc11_11.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_12 tv11_13
private def tv11_15:tc11_15.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_16:tc11_16.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_14:tc11_14.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_15 tv11_16
private def tv11_10:tc11_10.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_11 tv11_14
private def tv11_2:tc11_2.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_3 tv11_10
private def tv11_20:tc11_20.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_21:tc11_21.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_19:tc11_19.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_20 tv11_21
private def tv11_23:tc11_23.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_24:tc11_24.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_22:tc11_22.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_23 tv11_24
private def tv11_18:tc11_18.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_19 tv11_22
private def tv11_27:tc11_27.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_28:tc11_28.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_26:tc11_26.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_27 tv11_28
private def tv11_30:tc11_30.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_31:tc11_31.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_29:tc11_29.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_30 tv11_31
private def tv11_25:tc11_25.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_26 tv11_29
private def tv11_17:tc11_17.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_18 tv11_25
private def tv11_1:tc11_1.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_2 tv11_17
private def tv11_36:tc11_36.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_37:tc11_37.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_35:tc11_35.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_36 tv11_37
private def tv11_39:tc11_39.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_40:tc11_40.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_38:tc11_38.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_39 tv11_40
private def tv11_34:tc11_34.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_35 tv11_38
private def tv11_43:tc11_43.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_44:tc11_44.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_42:tc11_42.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_43 tv11_44
private def tv11_46:tc11_46.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_47:tc11_47.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_45:tc11_45.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_46 tv11_47
private def tv11_41:tc11_41.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_42 tv11_45
private def tv11_33:tc11_33.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_34 tv11_41
private def tv11_51:tc11_51.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_52:tc11_52.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_50:tc11_50.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_51 tv11_52
private def tv11_54:tc11_54.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_55:tc11_55.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_53:tc11_53.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_54 tv11_55
private def tv11_49:tc11_49.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_50 tv11_53
private def tv11_58:tc11_58.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_59:tc11_59.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_57:tc11_57.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_58 tv11_59
private def tv11_61:tc11_61.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_62:tc11_62.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by decide +kernel
private def tv11_60:tc11_60.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_61 tv11_62
private def tv11_56:tc11_56.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_57 tv11_60
private def tv11_48:tc11_48.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_49 tv11_56
private def tv11_32:tc11_32.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_33 tv11_48
private def tv11_0:tc11_0.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=by
  exact Cache.ZI (by decide +kernel) tv11_1 tv11_32
private def V1:V0.check (fun key => YS 11 9 key table11 trans11 cache11 bottom11)=true:=tv11_0
end A146126Cert
-- Each numerical interval is independently checked by the Lean kernel.
namespace A146126Cert
abbrev q11:=prefixRun (Xb 9 (fun b => Yx 11 9 b table11 trans11 cache11 bottom11 V0))
abbrev r11:=Vh (Xb 9 (fun b => Yx 11 9 b table11 trans11 cache11 bottom11 V0))
private theorem a11 (ps:List ℕ) (hp:ps.length < 4):q11 ps =
    r11 ps (Vk ps) (Vb 9 (Vf ps) ps (81-(4-ps.length))-Vk ps) :=
  Vj 9 (Xb 9 (fun b => Yx 11 9 b table11 trans11 cache11 bottom11 V0)) (by intros; apply Xd) ps hp
private def c110:r11 [1,0] 2 6=41638:=by decide +kernel
private def c111:r11 [1,0] 8 1=12996:=by decide +kernel
private def c112:r11 [1,0] 9 1=13814:=by decide +kernel
private def c113:r11 [1,0] 10 9=17606:=by decide +kernel
private def c114:r11 [1,0] 19 16=4648:=by decide +kernel
private def c115:r11 [1,0] 35 22=6016:=by decide +kernel
private def c116:r11 [1,0] 57 22=1608:=by decide +kernel
private def c109:q11 [1,0]=98326:=
  (a11 [1,0] (by decide)).trans ((rangeJoin c110 (rangeJoin c111 (rangeJoin c112 (rangeJoin c113 (rangeJoin c114 (rangeJoin c115 c116)))))).trans (by decide +kernel))
private def c117:r11 [0] 2 7=44912:=by decide +kernel
private def c119:r11 [9,0] 10 7=14532:=by decide +kernel
private def c120:r11 [9,0] 17 9=13364:=by decide +kernel
private def c121:r11 [9,0] 26 27=8542:=by decide +kernel
private def c122:r11 [9,0] 53 26=2494:=by decide +kernel
private def c118:q11 [9,0]=38932:=
  (a11 [9,0] (by decide)).trans ((rangeJoin c119 (rangeJoin c120 (rangeJoin c121 c122))).trans (by decide +kernel))
private def c108:q11 [0]=182170:=
  (a11 [0] (by decide)).trans ((rangeJoin (Vp c109) (rangeJoin c117 (Vp c118))).trans (by decide +kernel))
private def c125:r11 [2,1] 3 7=14734:=by decide +kernel
private def c126:r11 [2,1] 10 6=25142:=by decide +kernel
private def c127:r11 [2,1] 16 29=10896:=by decide +kernel
private def c128:r11 [2,1] 45 34=7960:=by decide +kernel
private def c124:q11 [2,1]=58732:=
  (a11 [2,1] (by decide)).trans ((rangeJoin c125 (rangeJoin c126 (rangeJoin c127 c128))).trans (by decide +kernel))
private def c129:r11 [1] 3 7=39066:=by decide +kernel
private def c131:r11 [10,1] 11 8=30588:=by decide +kernel
private def c132:r11 [10,1] 19 20=27384:=by decide +kernel
private def c133:r11 [10,1] 39 38=21900:=by decide +kernel
private def c134:r11 [10,1] 77 2=64:=by decide +kernel
private def c130:q11 [10,1]=79936:=
  (a11 [10,1] (by decide)).trans ((rangeJoin c131 (rangeJoin c132 (rangeJoin c133 c134))).trans (by decide +kernel))
private def c123:q11 [1]=177734:=
  (a11 [1] (by decide)).trans ((rangeJoin (Vp c124) (rangeJoin c129 (Vp c130))).trans (by decide +kernel))
private def c137:r11 [3,2] 4 32=57297:=by decide +kernel
private def c138:r11 [3,2] 36 43=14938:=by decide +kernel
private def c136:q11 [3,2]=72235:=
  (a11 [3,2] (by decide)).trans ((rangeJoin c137 c138).trans (by decide +kernel))
private def c139:r11 [2] 4 7=20772:=by decide +kernel
private def c141:r11 [11,2] 12 44=34790:=by decide +kernel
private def c142:r11 [11,2] 56 23=4098:=by decide +kernel
private def c140:q11 [11,2]=38888:=
  (a11 [11,2] (by decide)).trans ((rangeJoin c141 c142).trans (by decide +kernel))
private def c135:q11 [2]=131895:=
  (a11 [2] (by decide)).trans ((rangeJoin (Vp c136) (rangeJoin c139 (Vp c140))).trans (by decide +kernel))
private def c145:r11 [4,3] 5 35=53063:=by decide +kernel
private def c146:r11 [4,3] 40 39=11880:=by decide +kernel
private def c144:q11 [4,3]=64943:=
  (a11 [4,3] (by decide)).trans ((rangeJoin c145 c146).trans (by decide +kernel))
private def c147:r11 [3] 5 7=25694:=by decide +kernel
private def c149:r11 [12,3] 13 50=31415:=by decide +kernel
private def c150:r11 [12,3] 63 16=3144:=by decide +kernel
private def c148:q11 [12,3]=34559:=
  (a11 [12,3] (by decide)).trans ((rangeJoin c149 c150).trans (by decide +kernel))
private def c143:q11 [3]=125196:=
  (a11 [3] (by decide)).trans ((rangeJoin (Vp c144) (rangeJoin c147 (Vp c148))).trans (by decide +kernel))
private def c153:r11 [5,4] 6 39=46693:=by decide +kernel
private def c154:r11 [5,4] 45 34=11058:=by decide +kernel
private def c152:q11 [5,4]=57751:=
  (a11 [5,4] (by decide)).trans ((rangeJoin c153 c154).trans (by decide +kernel))
private def c155:r11 [4] 6 7=21494:=by decide +kernel
private def c157:r11 [13,4] 14 56=29461:=by decide +kernel
private def c158:r11 [13,4] 70 9=602:=by decide +kernel
private def c156:q11 [13,4]=30063:=
  (a11 [13,4] (by decide)).trans ((rangeJoin c157 c158).trans (by decide +kernel))
private def c151:q11 [4]=109308:=
  (a11 [4] (by decide)).trans ((rangeJoin (Vp c152) (rangeJoin c155 (Vp c156))).trans (by decide +kernel))
private def c161:r11 [6,5] 7 46=43463:=by decide +kernel
private def c162:r11 [6,5] 53 26=7466:=by decide +kernel
private def c160:q11 [6,5]=50929:=
  (a11 [6,5] (by decide)).trans ((rangeJoin c161 c162).trans (by decide +kernel))
private def c163:r11 [5] 7 7=17370:=by decide +kernel
private def c164:r11 [5] 14 1=25583:=by decide +kernel
private def c159:q11 [5]=93882:=
  (a11 [5] (by decide)).trans ((rangeJoin (Vp c160) (rangeJoin c163 c164)).trans (by decide +kernel))
private def c167:r11 [7,6] 8 55=41531:=by decide +kernel
private def c168:r11 [7,6] 63 16=3710:=by decide +kernel
private def c166:q11 [7,6]=45241:=
  (a11 [7,6] (by decide)).trans ((rangeJoin c167 c168).trans (by decide +kernel))
private def c169:r11 [6] 8 7=13994:=by decide +kernel
private def c170:r11 [6] 15 1=21315:=by decide +kernel
private def c165:q11 [6]=80550:=
  (a11 [6] (by decide)).trans ((rangeJoin (Vp c166) (rangeJoin c169 c170)).trans (by decide +kernel))
private def c172:r11 [7] 8 2=35253:=by decide +kernel
private def c173:r11 [7] 10 7=30591:=by decide +kernel
private def c171:q11 [7]=65844:=
  (a11 [7] (by decide)).trans ((rangeJoin c172 c173).trans (by decide +kernel))
private def c175:r11 [8] 9 8=12266:=by decide +kernel
private def c176:r11 [8] 17 5=11141:=by decide +kernel
private def c177:r11 [8] 22 9=8:=by decide +kernel
private def c178:r11 [8] 31 13=12:=by decide +kernel
private def c179:r11 [8] 44 34=28:=by decide +kernel
private def c174:q11 [8]=23455:=
  (a11 [8] (by decide)).trans ((rangeJoin c175 (rangeJoin c176 (rangeJoin c177 (rangeJoin c178 c179)))).trans (by decide +kernel))
private def c180:r11 [] 9 1=0:=by decide +kernel
private def c182:r11 [10] 11 8=4738:=by decide +kernel
private def c183:r11 [10] 19 1=0:=by decide +kernel
private def c181:q11 [10]=4738:=
  (a11 [10] (by decide)).trans ((rangeJoin c182 c183).trans (by decide +kernel))
private def c185:r11 [11] 12 8=11112:=by decide +kernel
private def c186:r11 [11] 20 1=0:=by decide +kernel
private def c184:q11 [11]=11112:=
  (a11 [11] (by decide)).trans ((rangeJoin c185 c186).trans (by decide +kernel))
private def c188:r11 [12] 13 8=10142:=by decide +kernel
private def c189:r11 [12] 21 1=0:=by decide +kernel
private def c187:q11 [12]=10142:=
  (a11 [12] (by decide)).trans ((rangeJoin c188 c189).trans (by decide +kernel))
private def c191:r11 [13] 14 8=9040:=by decide +kernel
private def c192:r11 [13] 22 1=0:=by decide +kernel
private def c190:q11 [13]=9040:=
  (a11 [13] (by decide)).trans ((rangeJoin c191 c192).trans (by decide +kernel))
private def c194:r11 [14] 15 8=7996:=by decide +kernel
private def c195:r11 [14] 23 1=0:=by decide +kernel
private def c193:q11 [14]=7996:=
  (a11 [14] (by decide)).trans ((rangeJoin c194 c195).trans (by decide +kernel))
private def c196:r11 [] 15 1=7092:=by decide +kernel
private def c197:r11 [] 16 1=5330:=by decide +kernel
private def c199:r11 [17] 18 17=0:=by decide +kernel
private def c200:r11 [17] 35 43=0:=by decide +kernel
private def c198:q11 [17]=0:=
  (a11 [17] (by decide)).trans ((rangeJoin c199 c200).trans (by decide +kernel))
private def c201:r11 [] 18 3=759:=by decide +kernel
private def c202:r11 [] 21 1=1508:=by decide +kernel
private def c203:r11 [] 22 1=1474:=by decide +kernel
private def c204:r11 [] 23 2=2656:=by decide +kernel
private def c205:r11 [] 25 1=1124:=by decide +kernel
private def c206:r11 [] 26 4=494:=by decide +kernel
private def c207:r11 [] 30 3=2411:=by decide +kernel
private def c208:r11 [] 33 9=2691:=by decide +kernel
private def c209:r11 [] 42 35=1650:=by decide +kernel
theorem count11:q11 []=1060251:=
  (a11 [] (by decide)).trans ((rangeJoin (Vp c108) (rangeJoin (Vp c123) (rangeJoin (Vp c135) (rangeJoin (Vp c143) (rangeJoin (Vp c151) (rangeJoin (Vp c159) (rangeJoin (Vp c165) (rangeJoin (Vp c171) (rangeJoin (Vp c174) (rangeJoin c180 (rangeJoin (Vp c181) (rangeJoin (Vp c184) (rangeJoin (Vp c187) (rangeJoin (Vp c190) (rangeJoin (Vp c193) (rangeJoin c196 (rangeJoin c197 (rangeJoin (Vp c198) (rangeJoin c201 (rangeJoin c202 (rangeJoin c203 (rangeJoin c204 (rangeJoin c205 (rangeJoin c206 (rangeJoin c207 (rangeJoin c208 c209)))))))))))))))))))))))))).trans (by decide +kernel))
end A146126Cert
namespace A146126Cert
private theorem source_count11:OMA.S_oeis_a146126.a 11=1060251:=by
  have h:=A146126.source_tieMinFastOrbit 7 (by decide) (by decide)
    table11 data11 trans11 cache11 bottom11 V0 VV data11_eq rfl rfl ZA V1
  exact h.trans count11
end A146126Cert
theorem OMA.solution : OMA.R_oeis_a146126_R1_H1_R1.H3 := A146126Cert.source_count11
