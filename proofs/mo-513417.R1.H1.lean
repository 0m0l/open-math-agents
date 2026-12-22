import OMAReductions.R_mo_513417_R1
-- Step mo-513417.R1.H1: hypothesis H1 of reduction mo-513417.R1 (@Sebaci)
open scoped BigOperators
namespace OMA_H1_Work
open AddMonoidAlgebra (single single_mul_single coeff_injective coeff_single coeff_add coeff_zero mapDomain_single mapDomain single_zero mapDomain_add coeff_sum induction_linear single_add coeff_mul)
open Finset (mem_singleton mem_insert mem_union mem_image card_pair sum_pair sum_insert sum_congr card_pos card_insert_of_notMem mem_filter card_singleton mem_union_left mem_union_right sum_eq_zero card_eq_zero card_eq_one card_le_card notMem_empty sum_singleton sum_empty card_empty card_union_of_disjoint min'_le le_max' image_insert image_singleton)
open Finsupp (mem_support_iff notMem_support_iff single_apply support_add mapDomain_support support_eq_empty finsetSum_apply single_eq_of_ne single_eq_same support_nonempty_iff support_zero)
open List (mem_cons mem_map map_cons map_nil not_mem_nil)
open Int (emod_two_eq_zero_or_one)
open Equiv (swap_apply_def)
noncomputable abbrev zS {G R : Type*} [Semiring R] (g : G) (r : R) : AddMonoidAlgebra R G := single g r
lemma zS0 {G R : Type*} [Semiring R] (g : G) : zS g (0 : R) = 0 := single_zero g
lemma zA {α M : Type*} [AddZeroClass M] (f g : α →₀ M) (a : α) : (f + g) a = f a + g a := Finsupp.add_apply f g a
abbrev R3:=AddMonoidAlgebra (ZMod 2) (Fin 3→ℤ)
abbrev R1:=AddMonoidAlgebra (ZMod 2) ℤ
def D (i:Fin 4) (x:Fin 3→ℤ) (k:Fin 3) : ℤ :=
  if i=0∨i.val=k.val+1 then x k else -x k
def B : Fin 4→Fin 3→ℤ :=
  ![![0,0,0],![1,0,0],![0,1,1],![1,1,1]]
noncomputable def M (f:Fin 4→R3) : Matrix (Fin 4) (Fin 4) R3 :=
  Matrix.of (fun i j↦mapDomain (D i) (f (i ^^^ j)))
def zjs (f:Fin 4→R3) : Prop :=
  (∀ i x,x ∈ (f i).coeff.support→∀ k,x k % 2=B i k) ∧
  (M f).det=1
def zh3 (i:Fin 4) : (Fin 3→ℤ) →+ (Fin 3→ℤ) where
  toFun:=D i
  map_zero':=by
    funext k
    simp[D]
  map_add' x y:=by
    funext k
    by_cases h : i=0∨i.val=k.val+1<;>simp[D,h,add_comm]
noncomputable def zhh (i:Fin 4) : R3 →+* R3 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (zh3 i)
lemma zdr (i:Fin 4) (f:R3) :
    zhh i f=mapDomain (D i) f:=rfl
lemma mapDomain_comp' {α β γ : Type*} (g:β→ γ) (h:α→ β)
    (x:AddMonoidAlgebra (ZMod 2) α) :
    mapDomain g (mapDomain h x) =
      mapDomain (g ∘ h) x:=by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp[mapDomain_add,hx,hy]
  | single a r => simp[mapDomain_single]
lemma zjf (i j : Fin 4) (x:Fin 3→ℤ) : D i (D j x)=D (i ^^^ j) x:=by
  funext k
  fin_cases i<;>fin_cases j<;>fin_cases k<;>simp (disch:=decide) [D]
lemma zfy (x:Fin 3→ℤ) : D 0 x=x:=by
  funext k
  simp[D]
lemma zea (i j : Fin 4) (f:R3) :
    zhh i (zhh j f)=zhh (i ^^^ j) f:=by
  simp only[zdr,mapDomain_comp']
  congr 1
  funext x
  exact zjf i j x
lemma za2 : ∀ i j : Fin 4,i ^^^ (i ^^^ j)=j:=by decide
lemma zaz : ∀ k i j : Fin 4,(k ^^^ i) ^^^ (k ^^^ j)=i ^^^ j:=by decide
def zht (k:Fin 4) : Equiv.Perm (Fin 4) where
  toFun i:=k ^^^ i
  invFun i:=k ^^^ i
  left_inv:=za2 k
  right_inv:=za2 k
lemma zd7 (k:Fin 4) (f:Fin 4→R3) :
    zhh k (M f).det=(M f).det:=by
  rw[RingHom.map_det]
  have hsub:(zhh k).mapMatrix (M f)=(M f).submatrix (zht k) (zht k):=by
    ext i j
    simp only[RingHom.mapMatrix_apply,Matrix.map_apply,M,Matrix.of_apply,
      Matrix.submatrix_apply,zht,Equiv.coe_fn_mk]
    rw[←zdr,←zdr,zea,zaz]
  rw[hsub]
  exact Matrix.det_submatrix_equiv_self (zht k) (M f)
lemma zx {r : ZMod 2} (hr:r≠0) : r=1:=by
  fin_cases r
  · exact (hr rfl).elim
  · rfl
lemma zv (f:Fin 4→R3)
    (h:(M f).det.coeff.support.card=1) : (M f).det=1:=by
  obtain ⟨x,r,hr,hfr⟩:=Finsupp.card_support_eq_one'.mp h
  have hr1:r=1:=zx hr
  subst hr1
  have hdet:(M f).det=zS x 1 :=
    coeff_injective (by simpa only [coeff_single] using hfr)
  have hfix:∀ k : Fin 4,D k x=x:=by
    intro k
    have hk:=zd7 k f
    rw[hdet,zdr,mapDomain_single] at hk
    have hcoeff:=congrArg (fun g : R3↦g.coeff (D k x)) hk
    simp only[coeff_single,single_eq_same] at hcoeff
    by_contra hne
    rw[single_eq_of_ne hne] at hcoeff
    exact one_ne_zero hcoeff
  have hx0:x=0:=by
    funext c
    fin_cases c
    · have h2:=congrFun (hfix 2) 0
      simp (disch:=decide) [D] at h2
      change x 0=0
      omega
    · have h1:=congrFun (hfix 1) 1
      simp (disch:=decide) [D] at h1
      change x 1=0
      omega
    · have h1:=congrFun (hfix 1) 2
      simp (disch:=decide) [D] at h1
      change x 2=0
      omega
  rw[hdet,hx0]
  rfl
def zhk (k:Fin 3) : (Fin 3→ℤ) →+ ℤ where
  toFun x:=x k
  map_zero':=rfl
  map_add' _ _:=rfl
def zhj : ℤ →+ ℤ where
  toFun n:=-n
  map_zero':=neg_zero
  map_add':=neg_add
noncomputable def zjc (k:Fin 3) : R3 →+* R1 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (zhk k)
noncomputable def zjj : R1 →+* R1 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) zhj
lemma zc9 (k:Fin 3) (i:Fin 4) (g:R3) :
    zjc k (zhh i g) =
      if i=0∨i.val=k.val+1 then zjc k g else zjj (zjc k g):=by
  by_cases h : i=0∨i.val=k.val+1
  · rw[if_pos h]
    change mapDomain (zhk k) (mapDomain (D i) g)=_
    rw[mapDomain_comp']
    congr 1
    funext x
    simp[zhk,D,h]
  · rw[if_neg h]
    change mapDomain (zhk k) (mapDomain (D i) g) =
      mapDomain zhj (mapDomain (zhk k) g)
    rw[mapDomain_comp',mapDomain_comp']
    congr 1
    funext x
    simp[zhk,zhj,D,h]
lemma zex : (2:R1)=0:=by
  have h:(2:R1)=zS 0 (2:ZMod 2):=by
    rw[show (2:R1)=1+1 from one_add_one_eq_two.symm]
    change zS (0:ℤ) (1:ZMod 2) +
      zS (0:ℤ) (1:ZMod 2)=_
    rw[←single_add]
    rfl
  rw[h,show (2:ZMod 2)=0 by decide,zS0]
lemma za0 {R : Type*} [CommRing R] (h2:(2:R)=0)
    (a b c d a' b' c' d' : R) :
    (Matrix.of ![![a,b,c,d],![b,a,d,c],![c',d',a',b'],![d',c',b',a']]).det =
      ((a+b)*(a'+b')+(c+d)*(c'+d')) ^ 2:=by
  set M0:Matrix (Fin 4) (Fin 4) R :=
    Matrix.of ![![a,b,c,d],![b,a,d,c],![c',d',a',b'],![d',c',b',a']]
  set M1:=M0.updateRow 0 (M0 0+(1:R) • M0 1)
  set M2:=M1.updateRow 2 (M1 2+(1:R) • M1 3)
  set M3:=M2.updateCol 1 (M2.col 1+(1:R) • M2.col 0)
  set M4:=M3.updateCol 3 (M3.col 3+(1:R) • M3.col 2)
  have hd1:M0.det=M1.det :=
    (Matrix.det_updateRow_add_smul_self M0 (by decide : (0:Fin 4)≠1) 1).symm
  have hd2:M1.det=M2.det :=
    (Matrix.det_updateRow_add_smul_self M1 (by decide : (2:Fin 4)≠3) 1).symm
  have hd3:M2.det=M3.det :=
    (Matrix.det_updateCol_add_smul_self M2 (by decide : (1:Fin 4)≠0) 1).symm
  have hd4:M3.det=M4.det :=
    (Matrix.det_updateCol_add_smul_self M3 (by decide : (3:Fin 4)≠2) 1).symm
  rw[hd1,hd2,hd3,hd4]
  let e:Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun:=fun s↦match s with
        | .inl 0 => 0
        | .inl 1 => 2
        | .inr 0 => 1
        | .inr 1 => 3
      invFun:=fun i↦match i with
        | 0 => .inl 0
        | 1 => .inr 0
        | 2 => .inl 1
        | 3 => .inr 1
      left_inv:=fun s↦by rcases s with i|i<;>fin_cases i<;>rfl
      right_inv:=fun i↦by fin_cases i<;>rfl }
  rw[←Matrix.det_submatrix_equiv_self e M4]
  let X:Matrix (Fin 2) (Fin 2) R:=Matrix.of ![![a+b,c+d],![c'+d',a'+b']]
  let Y:Matrix (Fin 2) (Fin 2) R:=Matrix.of ![![b,d],![d',b']]
  have hself:∀ x : R,x+x=0:=fun x↦by
    calc x+x=2*x:=(two_mul x).symm
      _=0:=by rw[h2,zero_mul]
  have hmul2:∀ x : R,x*2=0:=fun x↦by rw[h2,mul_zero]
  have hblock:M4.submatrix e e=Matrix.fromBlocks X 0 Y X:=by
    ext s t
    rcases s with i|i<;>rcases t with j|j<;>fin_cases i<;>fin_cases j <;>
      simp (disch:=decide) [e,X,Y,M4,M3,M2,M1,M0,Matrix.updateRow_apply,Matrix.col] <;>
      (ring_nf;simp[hmul2])
  rw[hblock,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_two]
  simp only[X,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hneg:∀ x : R,-x=x:=fun x↦by
    exact eq_of_sub_eq_zero (by rw[sub_eq_add_neg];calc -x+-x=-(x+x):=by ring
      _=0:=by rw[hself x,neg_zero])
  rw[sub_eq_add_neg,hneg,sq]
lemma zfl (k:Fin 3) (f:Fin 4→R3) :
    let g:=fun i↦zjc k (f i)
    let pk:Fin 4:=⟨k.val+1,by omega⟩
    let q1:Fin 4:=if k=0 then 2 else 1
    let q2:Fin 4:=q1 ^^^ pk
    zjc k (M f).det =
      ((g 0+g pk)*zjj (g 0+g pk)+(g q1+g q2)*zjj (g q1+g q2)) ^ 2:=by
  dsimp only
  rw[RingHom.map_det]
  have hM:∀ i j : Fin 4,((zjc k).mapMatrix (M f)) i j =
      if i=0∨i.val=k.val+1 then zjc k (f (i ^^^ j))
      else zjj (zjc k (f (i ^^^ j))):=by
    intro i j
    simp only[RingHom.mapMatrix_apply,Matrix.map_apply,M,Matrix.of_apply]
    rw[←zdr,zc9]
  match k with
  | 0 =>
    have hmat:(zjc 0).mapMatrix (M f) =
        Matrix.of ![![zjc 0 (f 0),zjc 0 (f 1),zjc 0 (f 2),zjc 0 (f 3)],
                    ![zjc 0 (f 1),zjc 0 (f 0),zjc 0 (f 3),zjc 0 (f 2)],
                    ![zjj (zjc 0 (f 2)),zjj (zjc 0 (f 3)),
                      zjj (zjc 0 (f 0)),zjj (zjc 0 (f 1))],
                    ![zjj (zjc 0 (f 3)),zjj (zjc 0 (f 2)),
                      zjj (zjc 0 (f 1)),zjj (zjc 0 (f 0))]]:=by
      ext i j
      rw[hM]
      fin_cases i<;>fin_cases j<;>simp (disch:=decide)
    rw[hmat,za0 zex]
    simp only[map_add]
    rfl
  | 1 =>
    let e:Equiv.Perm (Fin 4):=Equiv.swap (1:Fin 4) (2:Fin 4)
    rw[←Matrix.det_submatrix_equiv_self e]
    have hmat:((zjc 1).mapMatrix (M f)).submatrix e e =
        Matrix.of ![![zjc 1 (f 0),zjc 1 (f 2),zjc 1 (f 1),zjc 1 (f 3)],
                    ![zjc 1 (f 2),zjc 1 (f 0),zjc 1 (f 3),zjc 1 (f 1)],
                    ![zjj (zjc 1 (f 1)),zjj (zjc 1 (f 3)),
                      zjj (zjc 1 (f 0)),zjj (zjc 1 (f 2))],
                    ![zjj (zjc 1 (f 3)),zjj (zjc 1 (f 1)),
                      zjj (zjc 1 (f 2)),zjj (zjc 1 (f 0))]]:=by
      ext i j
      simp only[Matrix.submatrix_apply,hM,e]
      fin_cases i<;>fin_cases j<;>simp (disch:=decide) [swap_apply_def]
    rw[hmat,za0 zex]
    simp only[map_add]
    rfl
  | 2 =>
    let e:Equiv.Perm (Fin 4):=Equiv.swap (1:Fin 4) (3:Fin 4)
    rw[←Matrix.det_submatrix_equiv_self e]
    have hmat:((zjc 2).mapMatrix (M f)).submatrix e e =
        Matrix.of ![![zjc 2 (f 0),zjc 2 (f 3),zjc 2 (f 2),zjc 2 (f 1)],
                    ![zjc 2 (f 3),zjc 2 (f 0),zjc 2 (f 1),zjc 2 (f 2)],
                    ![zjj (zjc 2 (f 2)),zjj (zjc 2 (f 1)),
                      zjj (zjc 2 (f 0)),zjj (zjc 2 (f 3))],
                    ![zjj (zjc 2 (f 1)),zjj (zjc 2 (f 2)),
                      zjj (zjc 2 (f 3)),zjj (zjc 2 (f 0))]]:=by
      ext i j
      simp only[Matrix.submatrix_apply,hM,e]
      fin_cases i<;>fin_cases j<;>simp (disch:=decide) [swap_apply_def]
    rw[hmat,za0 zex]
    simp only[map_add]
    have hcomm:zjc 2 (f 2)+zjc 2 (f 1)=zjc 2 (f 1)+zjc 2 (f 2):=add_comm _ _
    have hcomm':zjj (zjc 2 (f 2))+zjj (zjc 2 (f 1)) =
        zjj (zjc 2 (f 1))+zjj (zjc 2 (f 2)):=add_comm _ _
    rw[hcomm,hcomm']
    rfl
lemma zdm {f g : R1} {a b : ℤ}
    (ha:a ∈ f.coeff.support) (hb:b ∈ g.coeff.support)
    (hmaxf:∀ x ∈ f.coeff.support,x≤ a) (hmaxg:∀ y ∈ g.coeff.support,y≤ b) :
    a+b ∈ (f*g).coeff.support:=by
  classical
  rw[mem_support_iff,coeff_mul]
  simp only[Finsupp.sum]
  rw[Finset.sum_eq_single a]
  · rw[Finset.sum_eq_single b,if_pos rfl]
    · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
    · intro y _ hne
      exact if_neg fun h↦hne (add_left_cancel h)
    · exact fun h↦(h hb).elim
  · intro x hx hne
    refine sum_eq_zero fun y hy↦if_neg ?_
    intro h
    have hlt:x < a:=lt_of_le_of_ne (hmaxf x hx) hne
    have hle:y≤ b:=hmaxg y hy
    omega
  · exact fun h↦(h ha).elim
lemma zgx {f g : R1} {a b : ℤ}
    (ha:a ∈ f.coeff.support) (hb:b ∈ g.coeff.support)
    (hminf:∀ x ∈ f.coeff.support,a≤ x) (hming:∀ y ∈ g.coeff.support,b≤ y) :
    a+b ∈ (f*g).coeff.support:=by
  classical
  rw[mem_support_iff,coeff_mul]
  simp only[Finsupp.sum]
  rw[Finset.sum_eq_single a]
  · rw[Finset.sum_eq_single b,if_pos rfl]
    · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
    · intro y _ hne
      exact if_neg fun h↦hne (add_left_cancel h)
    · exact fun h↦(h hb).elim
  · intro x hx hne
    refine sum_eq_zero fun y hy↦if_neg ?_
    intro h
    have hlt:a < x:=lt_of_le_of_ne (hminf x hx) (Ne.symm hne)
    have hle:b≤ y:=hming y hy
    omega
  · exact fun h↦(h ha).elim
lemma zf8 {P : R1} (hP:P ^ 2=1) : P=1:=by
  classical
  have hne:P.coeff.support.Nonempty:=by
    rw[support_nonempty_iff]
    intro h0
    have hP0:P=0:=coeff_injective h0
    rw[hP0,zero_pow (by decide : 2≠0)] at hP
    exact zero_ne_one hP
  obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image P.coeff.support id hne
  obtain ⟨c,hc,hmin⟩:=Finset.exists_min_image P.coeff.support id hne
  have hhi:=zdm ha ha hmax hmax
  have hlo:=zgx hc hc hmin hmin
  rw[←sq,hP,AddMonoidAlgebra.support_coeff_one] at hhi hlo
  have ha0:a+a=0:=by simpa using hhi
  have hc0:c+c=0:=by simpa using hlo
  have hsup:P.coeff.support={0}:=by
    apply Finset.Subset.antisymm
    · intro x hx
      have h1:x≤ a:=hmax x hx
      have h2:c≤ x:=hmin x hx
      have hx0:x=0:=by omega
      simp[hx0]
    · intro x hx
      have hx0:x=0:=by simpa using hx
      subst hx0
      have : a=0:=by omega
      simpa [this] using ha
  apply coeff_injective
  ext x
  by_cases hx : x=0
  · subst hx
    have hmem:(0:ℤ) ∈ P.coeff.support:=by simp[hsup]
    have hnz:P.coeff 0≠0:=mem_support_iff.mp hmem
    rw[zx hnz]
    change (1:ZMod 2)=(zS (0:ℤ) (1:ZMod 2)).coeff 0
    rw[coeff_single,single_eq_same]
  · have hnm:x ∉ P.coeff.support:=by simp[hsup,hx]
    have hz:P.coeff x=0:=notMem_support_iff.mp hnm
    rw[hz]
    change (0:ZMod 2)=(zS (0:ℤ) (1:ZMod 2)).coeff x
    rw[coeff_single,single_eq_of_ne hx]
lemma zbl (k:Fin 3) (f:Fin 4→R3) (hdet:(M f).det=1) :
    let g:=fun i↦zjc k (f i)
    let pk:Fin 4:=⟨k.val+1,by omega⟩
    let q1:Fin 4:=if k=0 then 2 else 1
    let q2:Fin 4:=q1 ^^^ pk
    (g 0+g pk)*zjj (g 0+g pk)+(g q1+g q2)*zjj (g q1+g q2)=1:=by
  dsimp only
  apply zf8
  rw[←zfl k f,hdet,map_one]
lemma zfu (g:R1) (n:ℤ) : (zjj g).coeff n=g.coeff (-n):=by
  change (Finsupp.mapDomain zhj g.coeff) n=g.coeff (-n)
  have hbij:Function.Bijective zhj :=
    ⟨fun a b h↦neg_injective h,fun b↦⟨-b,neg_neg b⟩⟩
  have h:=Finsupp.mapDomain_apply hbij.1 g.coeff (-n)
  simpa [zhj] using h
lemma zc6 (A B : R1) (d:ℤ) :
    (A*zjj B).coeff d =
      ∑ a ∈ A.coeff.support,∑ b ∈ B.coeff.support,if a - b=d then (1:ZMod 2) else 0:=by
  classical
  rw[coeff_mul]
  simp only[Finsupp.sum]
  refine sum_congr rfl fun a ha↦?_
  have hsupp:(zjj B).coeff.support=B.coeff.support.image (fun b↦-b):=by
    ext x
    simp only[mem_support_iff,zfu,mem_image]
    constructor
    · intro hx
      exact ⟨-x,by simpa using hx,neg_neg x⟩
    · rintro ⟨b,hb,rfl⟩
      simpa using hb
  rw[hsupp,Finset.sum_image (fun x _ y _ h↦neg_injective h)]
  refine sum_congr rfl fun b hb↦?_
  have ha1:A.coeff a=1:=zx (mem_support_iff.mp ha)
  have hb1:(zjj B).coeff (-b)=1:=by
    rw[zfu,neg_neg]
    exact zx (mem_support_iff.mp hb)
  rw[ha1,hb1,mul_one,←sub_eq_add_neg]
lemma zw (A B : R1) {T : Finset ℤ}
    (hT:∀ a ∈ A.coeff.support,∀ b ∈ B.coeff.support,0 < a - b→ a - b ∈ T)
    (hTpos:∀ d ∈ T,0 < d) :
    ∑ d ∈ T,(A*zjj B).coeff d =
      ∑ a ∈ A.coeff.support,∑ b ∈ B.coeff.support,if b < a then (1:ZMod 2) else 0:=by
  classical
  simp_rw[zc6]
  rw[Finset.sum_comm]
  refine sum_congr rfl fun a ha↦?_
  rw[Finset.sum_comm]
  refine sum_congr rfl fun b hb↦?_
  by_cases hlt : b < a
  · rw[if_pos hlt]
    have hmem:a - b ∈ T:=hT a ha b hb (by omega)
    rw[Finset.sum_eq_single (a - b),if_pos rfl]
    · intro d _ hne;exact if_neg (Ne.symm hne)
    · exact fun h↦(h hmem).elim
  · rw[if_neg hlt]
    refine sum_eq_zero fun d hd↦if_neg ?_
    have hdpos:=hTpos d hd
    omega
lemma zb8 (S:Finset ℤ) :
    (∑ a ∈ S,∑ b ∈ S,if b < a then (1:ZMod 2) else 0)=((S.card.choose 2 : ℕ) : ZMod 2):=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hstep :
        (∑ a ∈ insert x s,∑ b ∈ insert x s,if b < a then (1:ZMod 2) else 0) =
        (∑ a ∈ s,∑ b ∈ s,if b < a then (1:ZMod 2) else 0) +
        (∑ b ∈ s,if b < x then (1:ZMod 2) else 0) +
        (∑ a ∈ s,if x < a then (1:ZMod 2) else 0):=by
      rw[sum_insert hx]
      simp_rw[sum_insert hx]
      rw[if_neg (lt_irrefl x),zero_add,Finset.sum_add_distrib]
      ring
    rw[hstep,ih,add_assoc,←Finset.sum_add_distrib]
    have hsum:(∑ y ∈ s,((if y < x then (1:ZMod 2) else 0) +
        (if x < y then (1:ZMod 2) else 0)))=(s.card : ZMod 2):=by
      calc (∑ y ∈ s,((if y < x then (1:ZMod 2) else 0) +
            (if x < y then (1:ZMod 2) else 0)))
          = ∑ y ∈ s,(1:ZMod 2):=by
            refine sum_congr rfl fun y hy↦?_
            have hne:y≠x:=fun h↦hx (h ▸ hy)
            rcases lt_or_gt_of_ne hne with hlt|hgt
            · simp[hlt,not_lt.mpr hlt.le]
            · simp[hgt,not_lt.mpr hgt.le]
        _=(s.card : ZMod 2):=by simp
    rw[hsum,card_insert_of_notMem hx,Nat.choose_succ_succ,Nat.choose_one_right,
      Nat.cast_add,add_comm]
lemma zct : (1:R1).coeff 0=1:=by
  change (zS (0:ℤ) (1:ZMod 2)).coeff 0=1
  rw[coeff_single,single_eq_same]
lemma zb6 {d : ℤ} (hd:d≠0) : (1:R1).coeff d=0:=by
  change (zS (0:ℤ) (1:ZMod 2)).coeff d=0
  rw[coeff_single,single_eq_of_ne hd]
lemma z8 {A B : R1} (h:A*zjj A+B*zjj B=1) :
    (A.coeff.support.card+B.coeff.support.card) % 2=1 ∧
    (A.coeff.support.card.choose 2) % 2=(B.coeff.support.card.choose 2) % 2:=by
  classical
  have h0:(A*zjj A+B*zjj B).coeff 0=(1:R1).coeff 0:=congrArg (fun p : R1↦p.coeff 0) h
  have hconst:∀ P : R1,(P*zjj P).coeff 0=(P.coeff.support.card : ZMod 2):=by
    intro P
    rw[zc6]
    calc (∑ a ∈ P.coeff.support,∑ b ∈ P.coeff.support,if a - b=0 then (1:ZMod 2) else 0)
        = ∑ a ∈ P.coeff.support,(1:ZMod 2):=by
          refine sum_congr rfl fun a ha↦?_
          rw[Finset.sum_eq_single a,if_pos (sub_self a)]
          · intro b _ hne;exact if_neg fun hsub↦hne (sub_eq_zero.mp hsub).symm
          · exact fun hn↦(hn ha).elim
      _=(P.coeff.support.card : ZMod 2):=by simp
  simp only[coeff_add,zA,hconst,zct] at h0
  have hodd:(A.coeff.support.card+B.coeff.support.card) % 2=1:=by
    rw[←Nat.cast_add] at h0
    have hm:=ZMod.val_natCast (n:=2) (A.coeff.support.card+B.coeff.support.card)
    rw[←hm,h0]
    rfl
  refine ⟨hodd,?_⟩
  let TA:=((A.coeff.support ×ˢ A.coeff.support).image (fun p↦p.1 - p.2)).filter (0 < ·)
  let TB:=((B.coeff.support ×ˢ B.coeff.support).image (fun p↦p.1 - p.2)).filter (0 < ·)
  let T:=TA ∪ TB
  have hTpos:∀ d ∈ T,0 < d:=by
    intro d hd
    rcases mem_union.mp hd with hA|hB
    · exact (mem_filter.mp hA).2
    · exact (mem_filter.mp hB).2
  have hTA:∀ a ∈ A.coeff.support,∀ b ∈ A.coeff.support,0 < a - b→ a - b ∈ T:=by
    intro a ha b hb hpos
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,hpos⟩)
  have hTB:∀ a ∈ B.coeff.support,∀ b ∈ B.coeff.support,0 < a - b→ a - b ∈ T:=by
    intro a ha b hb hpos
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,hpos⟩)
  have hsum_zero:∑ d ∈ T,(A*zjj A+B*zjj B).coeff d=0:=by
    rw[h]
    exact sum_eq_zero fun d hd↦zb6 (ne_of_gt (hTpos d hd))
  simp only[coeff_add,zA,Finset.sum_add_distrib] at hsum_zero
  rw[zw A A hTA hTpos,zw B B hTB hTpos,
    zb8,zb8] at hsum_zero
  have heq_z2:((A.coeff.support.card.choose 2 : ℕ) : ZMod 2) =
      ((B.coeff.support.card.choose 2 : ℕ) : ZMod 2):=by
    have hself:∀ x : ZMod 2,x+x=0:=by decide
    calc ((A.coeff.support.card.choose 2 : ℕ) : ZMod 2)
        = (((A.coeff.support.card.choose 2 : ℕ) : ZMod 2) +
            ((B.coeff.support.card.choose 2 : ℕ) : ZMod 2)) +
          ((B.coeff.support.card.choose 2 : ℕ) : ZMod 2):=by
            rw[add_assoc,hself,add_zero]
      _=((B.coeff.support.card.choose 2 : ℕ) : ZMod 2):=by rw[hsum_zero,zero_add]
  have h01:∀ m n : ℕ,(m:ZMod 2)=(n:ZMod 2)→ m % 2=n % 2:=by
    intro m n hmn
    have hm:((m:ZMod 2)).val=m % 2:=ZMod.val_natCast (n:=2) m
    have hn:((n:ZMod 2)).val=n % 2:=ZMod.val_natCast (n:=2) n
    rw[←hm,←hn,hmn]
  exact h01 _ _ heq_z2
lemma za9 {Ae Ao Be Bo : R1}
    (hAe:∀ x ∈ Ae.coeff.support,x % 2=0)
    (hAo:∀ x ∈ Ao.coeff.support,x % 2=1)
    (hBe:∀ x ∈ Be.coeff.support,x % 2=0)
    (hBo:∀ x ∈ Bo.coeff.support,x % 2=1)
    (h:(Ae+Ao)*zjj (Ae+Ao)+(Be+Bo)*zjj (Be+Bo)=1) :
    (Ae.coeff.support.card*Ao.coeff.support.card) % 2 =
      (Be.coeff.support.card*Bo.coeff.support.card) % 2:=by
  classical
  let S_A1:=(Ae.coeff.support ×ˢ Ao.coeff.support).image (fun p↦p.1 - p.2)
  let S_A2:=(Ao.coeff.support ×ˢ Ae.coeff.support).image (fun p↦p.1 - p.2)
  let S_B1:=(Be.coeff.support ×ˢ Bo.coeff.support).image (fun p↦p.1 - p.2)
  let S_B2:=(Bo.coeff.support ×ˢ Be.coeff.support).image (fun p↦p.1 - p.2)
  let T:=(S_A1 ∪ S_A2 ∪ S_B1 ∪ S_B2).filter (fun d↦0 < d∧d % 2=1)
  have hTpos:∀ d ∈ T,0 < d:=fun d hd↦(mem_filter.mp hd).2.1
  have hTodd:∀ d ∈ T,d % 2=1:=fun d hd↦(mem_filter.mp hd).2.2
  have h_even_zero:∀ P Q : R1,∀ p : ℤ,
      (∀ x ∈ P.coeff.support,x % 2=p) →
      (∀ y ∈ Q.coeff.support,y % 2=p) →
      ∀ d ∈ T,(P*zjj Q).coeff d=0:=by
    intro P Q p hP hQ d hd
    rw[zc6]
    refine sum_eq_zero fun a ha↦sum_eq_zero fun b hb↦if_neg ?_
    have ha':=hP a ha
    have hb':=hQ b hb
    have hd':=hTodd d hd
    omega
  have hsum_zero:∑ d ∈ T,((Ae+Ao)*zjj (Ae+Ao)+(Be+Bo)*zjj (Be+Bo)).coeff d=0:=by
    rw[h]
    exact sum_eq_zero fun d hd↦zb6 (ne_of_gt (hTpos d hd))
  have hexpand:(Ae+Ao)*zjj (Ae+Ao)+(Be+Bo)*zjj (Be+Bo) =
      (Ae*zjj Ae+Ao*zjj Ao+Be*zjj Be+Bo*zjj Bo) +
      (Ae*zjj Ao+Ao*zjj Ae)+(Be*zjj Bo+Bo*zjj Be):=by
    simp only[map_add]
    ring
  rw[hexpand] at hsum_zero
  simp only[coeff_add,zA,Finset.sum_add_distrib] at hsum_zero
  have hz1:∑ d ∈ T,(Ae*zjj Ae).coeff d=0:=sum_eq_zero (h_even_zero Ae Ae 0 hAe hAe)
  have hz2:∑ d ∈ T,(Ao*zjj Ao).coeff d=0:=sum_eq_zero (h_even_zero Ao Ao 1 hAo hAo)
  have hz3:∑ d ∈ T,(Be*zjj Be).coeff d=0:=sum_eq_zero (h_even_zero Be Be 0 hBe hBe)
  have hz4:∑ d ∈ T,(Bo*zjj Bo).coeff d=0:=sum_eq_zero (h_even_zero Bo Bo 1 hBo hBo)
  rw[hz1,hz2,hz3,hz4,add_zero,add_zero,add_zero,zero_add] at hsum_zero
  have hcross:∀ P Q : R1,
      (∀ x ∈ P.coeff.support,x % 2=0)→(∀ y ∈ Q.coeff.support,y % 2=1) →
      (∀ a ∈ P.coeff.support,∀ b ∈ Q.coeff.support,0 < a - b→ a - b ∈ T) →
      (∀ a ∈ Q.coeff.support,∀ b ∈ P.coeff.support,0 < a - b→ a - b ∈ T) →
      (∑ d ∈ T,(P*zjj Q).coeff d)+(∑ d ∈ T,(Q*zjj P).coeff d) =
        ((P.coeff.support.card*Q.coeff.support.card : ℕ) : ZMod 2):=by
    intro P Q hP hQ hT1 hT2
    rw[zw P Q hT1 hTpos,zw Q P hT2 hTpos]
    rw[Finset.sum_comm (s:=Q.coeff.support),←Finset.sum_add_distrib]
    calc (∑ a ∈ P.coeff.support,
            ((∑ b ∈ Q.coeff.support,if b < a then (1:ZMod 2) else 0) +
             (∑ b ∈ Q.coeff.support,if a < b then (1:ZMod 2) else 0)))
        = ∑ a ∈ P.coeff.support,∑ b ∈ Q.coeff.support,(1:ZMod 2):=by
          refine sum_congr rfl fun a ha↦?_
          rw[←Finset.sum_add_distrib]
          refine sum_congr rfl fun b hb↦?_
          have hne:a≠b:=by
            have:=hP a ha;have:=hQ b hb;omega
          rcases lt_or_gt_of_ne hne with hlt|hgt
          · simp[hlt,not_lt.mpr hlt.le]
          · simp[hgt,not_lt.mpr hgt.le]
      _=((P.coeff.support.card*Q.coeff.support.card : ℕ) : ZMod 2):=by
          simp[Nat.cast_mul]
  have hmemA1:∀ a ∈ Ae.coeff.support,∀ b ∈ Ao.coeff.support,0 < a - b→ a - b ∈ T:=by
    intro a ha b hb hpos
    refine mem_filter.mpr ⟨?_,hpos,by have:=hAe a ha;have:=hAo b hb;omega⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)))
  have hmemA2:∀ a ∈ Ao.coeff.support,∀ b ∈ Ae.coeff.support,0 < a - b→ a - b ∈ T:=by
    intro a ha b hb hpos
    refine mem_filter.mpr ⟨?_,hpos,by have:=hAo a ha;have:=hAe b hb;omega⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)))
  have hmemB1:∀ a ∈ Be.coeff.support,∀ b ∈ Bo.coeff.support,0 < a - b→ a - b ∈ T:=by
    intro a ha b hb hpos
    refine mem_filter.mpr ⟨?_,hpos,by have:=hBe a ha;have:=hBo b hb;omega⟩
    exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))
  have hmemB2:∀ a ∈ Bo.coeff.support,∀ b ∈ Be.coeff.support,0 < a - b→ a - b ∈ T:=by
    intro a ha b hb hpos
    refine mem_filter.mpr ⟨?_,hpos,by have:=hBo a ha;have:=hBe b hb;omega⟩
    exact mem_union_right _
      (mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)
  rw[hcross Ae Ao hAe hAo hmemA1 hmemA2,hcross Be Bo hBe hBo hmemB1 hmemB2] at hsum_zero
  have heq_z2:((Ae.coeff.support.card*Ao.coeff.support.card : ℕ) : ZMod 2) =
      ((Be.coeff.support.card*Bo.coeff.support.card : ℕ) : ZMod 2):=by
    have hself:∀ x : ZMod 2,x+x=0:=by decide
    calc ((Ae.coeff.support.card*Ao.coeff.support.card : ℕ) : ZMod 2)
        = (((Ae.coeff.support.card*Ao.coeff.support.card : ℕ) : ZMod 2) +
            ((Be.coeff.support.card*Bo.coeff.support.card : ℕ) : ZMod 2)) +
          ((Be.coeff.support.card*Bo.coeff.support.card : ℕ) : ZMod 2):=by
            rw[add_assoc,hself,add_zero]
      _=((Be.coeff.support.card*Bo.coeff.support.card : ℕ) : ZMod 2):=by
            rw[hsum_zero,zero_add]
  have h01:∀ m n : ℕ,(m:ZMod 2)=(n:ZMod 2)→ m % 2=n % 2:=by
    intro m n hmn
    have hm:((m:ZMod 2)).val=m % 2:=ZMod.val_natCast (n:=2) m
    have hn:((n:ZMod 2)).val=n % 2:=ZMod.val_natCast (n:=2) n
    rw[←hm,←hn,hmn]
  exact h01 _ _ heq_z2
lemma zdi (k:Fin 3) (g:R3) :
    (zjc k g).coeff.support.card % 2=g.coeff.support.card % 2:=by
  classical
  have hsum:((zjc k g).coeff.support.card : ZMod 2)=(g.coeff.support.card : ZMod 2):=by
    have haug:∀ (α : Type) [AddCommMonoid α] (p:AddMonoidAlgebra (ZMod 2) α),
        (p.coeff.sum fun _ r↦r)=(p.coeff.support.card : ZMod 2):=by
      intro α _ p
      simp only[Finsupp.sum]
      calc (∑ a ∈ p.coeff.support,p.coeff a)
          = ∑ _a ∈ p.coeff.support,(1:ZMod 2):=by
            refine sum_congr rfl fun a ha ↦
              zx (mem_support_iff.mp ha)
        _=(p.coeff.support.card : ZMod 2):=by simp
    rw[←haug ℤ (zjc k g),←haug (Fin 3→ℤ) g]
    change ((Finsupp.mapDomain (zhk k) g.coeff).sum fun _ r↦r)=_
    rw[Finsupp.sum_mapDomain_index (by simp) (by intros;rfl)]
  have h01:∀ m n : ℕ,(m:ZMod 2)=(n:ZMod 2)→ m % 2=n % 2:=by
    intro m n hmn
    have hm:((m:ZMod 2)).val=m % 2:=ZMod.val_natCast (n:=2) m
    have hn:((n:ZMod 2)).val=n % 2:=ZMod.val_natCast (n:=2) n
    rw[←hm,←hn,hmn]
  exact h01 _ _ hsum
lemma zfe (k:Fin 3) (f:Fin 4→R3)
    (hpar:∀ i x,x ∈ (f i).coeff.support→∀ c,x c % 2=B i c) (i:Fin 4) :
    ∀ x ∈ (zjc k (f i)).coeff.support,x % 2=B i k:=by
  intro x hx
  have hmem:x ∈ (Finsupp.mapDomain (zhk k) (f i).coeff).support:=hx
  have hsub:=mapDomain_support hmem
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hsub
  exact hpar i v hv k
lemma zcd (f:Fin 4→R3) (hf:zjs f) :
    (∑ i : Fin 4,(f i).coeff.support.card) % 2=1 ∧
    ∃! i : Fin 4,(f i).coeff.support.card % 2=1:=by
  have h0:(zjc 0 (f 0)+zjc 0 (f 1))*zjj (zjc 0 (f 0)+zjc 0 (f 1)) +
      (zjc 0 (f 2)+zjc 0 (f 3))*zjj (zjc 0 (f 2)+zjc 0 (f 3))=1 :=
    zbl 0 f hf.2
  have h1:(zjc 1 (f 0)+zjc 1 (f 2))*zjj (zjc 1 (f 0)+zjc 1 (f 2)) +
      (zjc 1 (f 1)+zjc 1 (f 3))*zjj (zjc 1 (f 1)+zjc 1 (f 3))=1 :=
    zbl 1 f hf.2
  have h2:(zjc 2 (f 0)+zjc 2 (f 3))*zjj (zjc 2 (f 0)+zjc 2 (f 3)) +
      (zjc 2 (f 1)+zjc 2 (f 2))*zjj (zjc 2 (f 1)+zjc 2 (f 2))=1 :=
    zbl 2 f hf.2
  have hp0:∀ i,∀ x ∈ (zjc 0 (f i)).coeff.support,x % 2=B i 0:=zfe 0 f hf.1
  have hp1:∀ i,∀ x ∈ (zjc 1 (f i)).coeff.support,x % 2=B i 1:=zfe 1 f hf.1
  have hp2:∀ i,∀ x ∈ (zjc 2 (f i)).coeff.support,x % 2=B i 2:=zfe 2 f hf.1
  have hmul0:=za9 (hp0 0) (hp0 1) (hp0 2) (hp0 3) h0
  have hmul1:=za9 (hp1 0) (hp1 2) (hp1 1) (hp1 3) h1
  have hmul2:=za9 (hp2 0) (hp2 3) (hp2 1) (hp2 2) h2
  have hcard0:=(z8 h0).1
  have hdisj:∀ (P Q : R1),
      (∀ x ∈ P.coeff.support,x % 2=0)→(∀ x ∈ Q.coeff.support,x % 2=1) →
      (P+Q).coeff.support.card=P.coeff.support.card+Q.coeff.support.card:=by
    intro P Q hP hQ
    have hd:Disjoint P.coeff.support Q.coeff.support:=by
      rw[Finset.disjoint_left]
      intro x hxP hxQ
      have:=hP x hxP;have:=hQ x hxQ;omega
    have hsup:(P+Q).coeff.support=P.coeff.support ∪ Q.coeff.support:=by
      ext x
      simp only[mem_support_iff,coeff_add,zA,
        mem_union]
      constructor
      · intro hne
        by_contra hboth
        rw[not_or,not_ne_iff,not_ne_iff] at hboth
        rw[hboth.1,hboth.2,add_zero] at hne
        exact hne rfl
      · rintro (hP'|hQ')
        · have hQ0:Q.coeff x=0:=notMem_support_iff.mp
            (Finset.disjoint_left.mp hd (mem_support_iff.mpr hP'))
          rw[hQ0,add_zero];exact hP'
        · have hP0:P.coeff x=0:=notMem_support_iff.mp
            (Finset.disjoint_right.mp hd (mem_support_iff.mpr hQ'))
          rw[hP0,zero_add];exact hQ'
    rw[hsup,card_union_of_disjoint hd]
  rw[hdisj _ _ (hp0 0) (hp0 1),hdisj _ _ (hp0 2) (hp0 3)] at hcard0
  have hc:=fun k i↦zdi k (f i)
  have hmul_tr:∀ {a b c d a' b' c' d' : ℕ},
      a % 2=a' % 2→ b % 2=b' % 2→ c % 2=c' % 2→ d % 2=d' % 2 →
      (a*b) % 2=(c*d) % 2→(a'*b') % 2=(c'*d') % 2:=by
    intro a b c d a' b' c' d' ha hb hc' hd h
    rw[Nat.mul_mod a b,ha,hb,←Nat.mul_mod] at h
    rw[Nat.mul_mod c d,hc',hd,←Nat.mul_mod] at h
    exact h
  have hm0:=hmul_tr (hc 0 0) (hc 0 1) (hc 0 2) (hc 0 3) hmul0
  have hm1:=hmul_tr (hc 1 0) (hc 1 2) (hc 1 1) (hc 1 3) hmul1
  have hm2:=hmul_tr (hc 2 0) (hc 2 3) (hc 2 1) (hc 2 2) hmul2
  have hsum_odd:(∑ i : Fin 4,(f i).coeff.support.card) % 2=1:=by
    rw[Fin.sum_univ_four]
    have c0:=hc 0 0;have c1:=hc 0 1;have c2:=hc 0 2;have c3:=hc 0 3
    omega
  refine ⟨hsum_odd,?_⟩
  have haux:∀ n : Fin 4→ℕ,
      (n 0+n 1+n 2+n 3) % 2=1 →
      (n 0*n 1) % 2=(n 2*n 3) % 2 →
      (n 0*n 2) % 2=(n 1*n 3) % 2 →
      (n 0*n 3) % 2=(n 1*n 2) % 2 →
      ∃! i : Fin 4,n i % 2=1:=by
    intro n hs e0 e1 e2
    rw[Nat.mul_mod (n 0),Nat.mul_mod (n 2)] at e0
    rw[Nat.mul_mod (n 0),Nat.mul_mod (n 1)] at e1 e2
    rcases Nat.mod_two_eq_zero_or_one (n 0) with h0'|h0' <;>
      rcases Nat.mod_two_eq_zero_or_one (n 1) with h1'|h1' <;>
      rcases Nat.mod_two_eq_zero_or_one (n 2) with h2'|h2' <;>
      rcases Nat.mod_two_eq_zero_or_one (n 3) with h3'|h3'
    all_goals first
      | (exfalso;omega)
      | (exfalso;rw[h0',h1',h2',h3'] at e0 e1 e2;omega)
      | (refine ⟨0,h0',fun j hj↦?_⟩;match j with|0 => rfl|1 => omega|2 => omega|3 => omega)
      | (refine ⟨1,h1',fun j hj↦?_⟩;match j with|0 => omega|1 => rfl|2 => omega|3 => omega)
      | (refine ⟨2,h2',fun j hj↦?_⟩;match j with|0 => omega|1 => omega|2 => rfl|3 => omega)
      | (refine ⟨3,h3',fun j hj↦?_⟩;match j with|0 => omega|1 => omega|2 => omega|3 => rfl)
  rw[Fin.sum_univ_four] at hsum_odd
  exact haux (fun i↦(f i).coeff.support.card) hsum_odd hm0 hm1 hm2
lemma zer : (2:R3)=0:=by
  have h:(2:R3)=zS 0 (2:ZMod 2):=by
    rw[show (2:R3)=1+1 from one_add_one_eq_two.symm]
    change zS (0:Fin 3→ℤ) (1:ZMod 2) +
      zS (0:Fin 3→ℤ) (1:ZMod 2)=_
    rw[←single_add]
    rfl
  rw[h,show (2:ZMod 2)=0 by decide,zS0]
lemma zcl : (-1 : R3)=1:=by
  have hself:(1:R3)+1=0:=by
    rw[one_add_one_eq_two,zer]
  exact eq_neg_of_add_eq_zero_left hself |>.symm
lemma zbh (σ : Equiv.Perm (Fin 4)) : ((Equiv.Perm.sign σ : ℤ) : R3)=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · rw[h];simp
  · rw[h];simp[zcl]
lemma zbt (v:Fin 3→ℤ) (g:R3) :
    mapDomain (fun x↦x+v) g=g*zS v 1:=by
  induction g using induction_linear with
  | zero => simp
  | add x y hx hy => simp[mapDomain_add,add_mul,hx,hy]
  | single a r =>
    simp only[mapDomain_single,single_mul_single,mul_one]
lemma zh {α β : Type} {ϕ : α→ β} (hϕ : Function.Injective ϕ)
    (g:AddMonoidAlgebra (ZMod 2) α) :
    (mapDomain ϕ g).coeff.support.card=g.coeff.support.card:=by
  classical
  have hsup:(mapDomain ϕ g).coeff.support=g.coeff.support.image ϕ:=by
    ext y
    simp only[mem_support_iff,mem_image]
    constructor
    · intro hy
      have hmem:=mapDomain_support (mem_support_iff.mpr hy)
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
      exact ⟨x,mem_support_iff.mp hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      change (Finsupp.mapDomain ϕ g.coeff) (ϕ x)≠0
      rw[Finsupp.mapDomain_apply hϕ]
      exact hx
  rw[hsup,Finset.card_image_of_injective _ hϕ]
lemma zff (v:Fin 3→ℤ) : ∑ j : Fin 4,D j v=0:=by
  funext k
  rw[Finset.sum_apply,Fin.sum_univ_four]
  fin_cases k<;>simp (disch:=decide) [D]
lemma zee (u:Fin 4→(Fin 3→ℤ)) :
    (∏ i : Fin 4,zS (u i) (1:ZMod 2)) =
      zS (∑ i : Fin 4,u i) 1:=by
  rw[Fin.prod_univ_four,Fin.sum_univ_four]
  simp only[single_mul_single,mul_one]
lemma zgr (c:Fin 4) (f:Fin 4→R3) (hf:zjs f) :
    ∃ g : Fin 4→R3,zjs g ∧
      ∀ i,(g i).coeff.support.card=(f (i ^^^ c)).coeff.support.card:=by
  let g:Fin 4→R3:=fun i ↦
    mapDomain (fun x↦x+D (i ^^^ c) (B c)) (f (i ^^^ c))
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i y hy k
    have hmem:=mapDomain_support hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
    have hxk:=hf.1 (i ^^^ c) x hx k
    change (x k+D (i ^^^ c) (B c) k) % 2=B i k
    rw[Int.add_emod,hxk]
    fin_cases i<;>fin_cases c<;>fin_cases k<;>simp (disch:=decide) [D,B]
  · let diag:Matrix (Fin 4) (Fin 4) R3 :=
      Matrix.diagonal (fun j↦zS (D (c ^^^ j) (B c)) 1)
    have hmat:M g=(M f).submatrix id (zht c)*diag:=by
      ext i j
      simp only[M,Matrix.of_apply,Matrix.mul_diagonal,Matrix.submatrix_apply,id_eq,
        zht,Equiv.coe_fn_mk,diag,g]
      rw[mapDomain_comp']
      have hfn:(D i ∘ fun x↦x+D ((i ^^^ j) ^^^ c) (B c)) =
          fun x↦D i x+D (c ^^^ j) (B c):=by
        funext x
        simp only[Function.comp_apply]
        change zh3 i (x+D ((i ^^^ j) ^^^ c) (B c))=_
        rw[map_add]
        congr 1
        change D i (D ((i ^^^ j) ^^^ c) (B c))=D (c ^^^ j) (B c)
        rw[zjf]
        have hidx:i ^^^ ((i ^^^ j) ^^^ c)=c ^^^ j:=by
          fin_cases i<;>fin_cases j<;>fin_cases c<;>decide
        rw[hidx]
      rw[hfn]
      have hcomp:(fun x↦D i x+D (c ^^^ j) (B c)) =
          (fun y↦y+D (c ^^^ j) (B c)) ∘ D i:=rfl
      rw[hcomp,←mapDomain_comp',zbt]
      have hidx2:i ^^^ (c ^^^ j)=(i ^^^ j) ^^^ c:=by
        fin_cases i<;>fin_cases j<;>fin_cases c<;>decide
      rw[hidx2]
    rw[hmat,Matrix.det_mul,Matrix.det_permute',Matrix.det_diagonal,hf.2,
      zbh,one_mul,one_mul,zee]
    have hsum:(∑ j : Fin 4,D (c ^^^ j) (B c))=0:=by
      have:=Equiv.sum_comp (zht c) (fun j↦D j (B c))
      simpa [zht] using this.trans (zff (B c))
    rw[hsum]
    rfl
  · intro i
    exact zh (add_left_injective _) (f (i ^^^ c))
def zg1 : (Fin 3→ℤ) →+ (Fin 3→ℤ) where
  toFun x:=![x 0,-x 2,-x 1]
  map_zero':=by funext k;fin_cases k<;>simp
  map_add' x y:=by funext k;fin_cases k<;>simp[add_comm]
lemma ze8 : Function.Injective zg1:=by
  intro x y h
  funext k
  have h0:=congrFun h 0
  have h1:=congrFun h 1
  have h2:=congrFun h 2
  simp[zg1] at h0 h1 h2
  fin_cases k<;>first|exact h0|exact h2|exact h1
lemma zf3 (f:Fin 4→R3) (hf:zjs f) :
    ∃ g : Fin 4→R3,zjs g ∧
      (g 0).coeff.support.card=(f 0).coeff.support.card ∧
      (g 1).coeff.support.card=(f 1).coeff.support.card ∧
      (g 2).coeff.support.card=(f 3).coeff.support.card ∧
      (g 3).coeff.support.card=(f 2).coeff.support.card:=by
  let σ : Equiv.Perm (Fin 4):=Equiv.swap 2 3
  let sh:Fin 4→(Fin 3→ℤ):=fun i↦if i=2∨i=3 then ![1,0,0] else 0
  let rvec:Fin 4→(Fin 3→ℤ):=fun i↦if i=2∨i=3 then ![-1,0,0] else 0
  let qvec:Fin 4→(Fin 3→ℤ):=fun j↦if j=2∨j=3 then ![1,0,0] else 0
  let g:Fin 4→R3:=fun i ↦
    mapDomain (fun x↦zg1 x+sh i) (f (σ i))
  have hT_D:∀ i : Fin 4,∀ x : Fin 3→ℤ,D i (zg1 x)=zg1 (D (σ i) x):=by
    intro i x
    funext k
    fin_cases i<;>fin_cases k<;>simp (disch:=decide) [D,zg1,σ,swap_apply_def]
  have hsh:∀ i j : Fin 4,D i (sh (i ^^^ j))=rvec i+qvec j:=by
    intro i j
    funext k
    fin_cases i<;>fin_cases j<;>fin_cases k<;>simp (disch:=decide) [D,sh,rvec,qvec]
  have hσxor : ∀ i j : Fin 4,σ (i ^^^ j)=σ i ^^^ σ j:=by decide
  refine ⟨g,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i y hy k
    have hmem:=mapDomain_support hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
    have h0:=hf.1 (σ i) x hx 0
    have h1:=hf.1 (σ i) x hx 1
    have h2:=hf.1 (σ i) x hx 2
    fin_cases i<;>fin_cases k <;>
      simp (disch:=decide) [zg1,sh,σ,swap_apply_def,B] at h0 h1 h2 ⊢<;>omega
  · let Tring:R3 →+* R3:=AddMonoidAlgebra.mapDomainRingHom (ZMod 2) zg1
    let dR:Matrix (Fin 4) (Fin 4) R3 :=
      Matrix.diagonal (fun i↦zS (rvec i) 1)
    let dQ:Matrix (Fin 4) (Fin 4) R3 :=
      Matrix.diagonal (fun j↦zS (qvec j) 1)
    have hmat:M g=dR*((Tring.mapMatrix (M f)).submatrix σ σ)*dQ:=by
      apply Matrix.ext
      intro i j
      simp only[M,Matrix.of_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.submatrix_apply,RingHom.mapMatrix_apply,Matrix.map_apply,dR,dQ,g]
      rw[mapDomain_comp']
      have hfn:(D i ∘ fun x↦zg1 x+sh (i ^^^ j)) =
          (fun y↦y+(rvec i+qvec j)) ∘ (zg1 ∘ D (σ i)):=by
        funext x
        simp only[Function.comp_apply]
        change zh3 i (zg1 x+sh (i ^^^ j))=_
        rw[map_add]
        change D i (zg1 x)+D i (sh (i ^^^ j))=_
        rw[hT_D,hsh]
      rw[hfn,←mapDomain_comp',zbt,←mapDomain_comp',hσxor]
      change mapDomain zg1 (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (rvec i+qvec j) 1 =
        zS (rvec i) 1 *
          mapDomain zg1 (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (qvec j) 1
      have hsp:zS (rvec i+qvec j) (1:ZMod 2) =
          zS (rvec i) 1*zS (qvec j) 1:=by
        simp[single_mul_single]
      rw[hsp]
      ring
    rw[hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
      Matrix.det_submatrix_equiv_self σ,←RingHom.map_det,hf.2,map_one,
      zee,zee,mul_one,single_mul_single,mul_one]
    have hsum:(∑ i : Fin 4,rvec i)+(∑ j : Fin 4,qvec j)=0:=by
      funext k
      simp only[Pi.add_apply,Fin.sum_univ_four,Pi.zero_apply]
      fin_cases k<;>simp (disch:=decide) [rvec,qvec]
    rw[hsum]
    rfl
  · exact zh ((add_left_injective _).comp ze8) (f 0)
  · exact zh ((add_left_injective _).comp ze8) (f 1)
  · exact zh ((add_left_injective _).comp ze8) (f 3)
  · exact zh ((add_left_injective _).comp ze8) (f 2)
def zgu : (Fin 3→ℤ) →+ (Fin 3→ℤ) where
  toFun x:=![x 1,x 0,-x 2]
  map_zero':=by funext k;fin_cases k<;>simp
  map_add' x y:=by funext k;fin_cases k<;>simp[add_comm]
lemma ze5 : Function.Injective zgu:=by
  intro x y h
  funext k
  have h0:=congrFun h 0
  have h1:=congrFun h 1
  have h2:=congrFun h 2
  simp[zgu] at h0 h1 h2
  fin_cases k<;>first|exact h1|exact h0|exact h2
lemma zf5 (f:Fin 4→R3) (hf:zjs f) :
    ∃ g : Fin 4→R3,zjs g ∧
      (g 0).coeff.support.card=(f 0).coeff.support.card ∧
      (g 1).coeff.support.card=(f 2).coeff.support.card ∧
      (g 2).coeff.support.card=(f 1).coeff.support.card ∧
      (g 3).coeff.support.card=(f 3).coeff.support.card:=by
  let σ : Equiv.Perm (Fin 4):=Equiv.swap 1 2
  let sh:Fin 4→(Fin 3→ℤ):=fun i↦if i=1∨i=2 then ![0,0,1] else 0
  let rvec:Fin 4→(Fin 3→ℤ):=fun i↦if i=1∨i=2 then ![0,0,-1] else 0
  let qvec:Fin 4→(Fin 3→ℤ):=fun j↦if j=1∨j=2 then ![0,0,1] else 0
  let g:Fin 4→R3:=fun i ↦
    mapDomain (fun x↦zgu x+sh i) (f (σ i))
  have hT_D:∀ i : Fin 4,∀ x : Fin 3→ℤ,D i (zgu x)=zgu (D (σ i) x):=by
    intro i x
    funext k
    fin_cases i<;>fin_cases k<;>simp (disch:=decide) [D,zgu,σ,swap_apply_def]
  have hsh:∀ i j : Fin 4,D i (sh (i ^^^ j))=rvec i+qvec j:=by
    intro i j
    funext k
    fin_cases i<;>fin_cases j<;>fin_cases k<;>simp (disch:=decide) [D,sh,rvec,qvec]
  have hσxor : ∀ i j : Fin 4,σ (i ^^^ j)=σ i ^^^ σ j:=by decide
  refine ⟨g,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i y hy k
    have hmem:=mapDomain_support hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
    have h0:=hf.1 (σ i) x hx 0
    have h1:=hf.1 (σ i) x hx 1
    have h2:=hf.1 (σ i) x hx 2
    fin_cases i<;>fin_cases k <;>
      simp (disch:=decide) [zgu,sh,σ,swap_apply_def,B] at h0 h1 h2 ⊢<;>omega
  · let Tring:R3 →+* R3:=AddMonoidAlgebra.mapDomainRingHom (ZMod 2) zgu
    let dR:Matrix (Fin 4) (Fin 4) R3 :=
      Matrix.diagonal (fun i↦zS (rvec i) 1)
    let dQ:Matrix (Fin 4) (Fin 4) R3 :=
      Matrix.diagonal (fun j↦zS (qvec j) 1)
    have hmat:M g=dR*((Tring.mapMatrix (M f)).submatrix σ σ)*dQ:=by
      apply Matrix.ext
      intro i j
      simp only[M,Matrix.of_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.submatrix_apply,RingHom.mapMatrix_apply,Matrix.map_apply,dR,dQ,g]
      rw[mapDomain_comp']
      have hfn:(D i ∘ fun x↦zgu x+sh (i ^^^ j)) =
          (fun y↦y+(rvec i+qvec j)) ∘ (zgu ∘ D (σ i)):=by
        funext x
        simp only[Function.comp_apply]
        change zh3 i (zgu x+sh (i ^^^ j))=_
        rw[map_add]
        change D i (zgu x)+D i (sh (i ^^^ j))=_
        rw[hT_D,hsh]
      rw[hfn,←mapDomain_comp',zbt,←mapDomain_comp',hσxor]
      change mapDomain zgu (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (rvec i+qvec j) 1 =
        zS (rvec i) 1 *
          mapDomain zgu (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (qvec j) 1
      have hsp:zS (rvec i+qvec j) (1:ZMod 2) =
          zS (rvec i) 1*zS (qvec j) 1:=by
        simp[single_mul_single]
      rw[hsp]
      ring
    rw[hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
      Matrix.det_submatrix_equiv_self σ,←RingHom.map_det,hf.2,map_one,
      zee,zee,mul_one,single_mul_single,mul_one]
    have hsum:(∑ i : Fin 4,rvec i)+(∑ j : Fin 4,qvec j)=0:=by
      funext k
      simp only[Pi.add_apply,Fin.sum_univ_four,Pi.zero_apply]
      fin_cases k<;>simp (disch:=decide) [rvec,qvec]
    rw[hsum]
    rfl
  · exact zh ((add_left_injective _).comp ze5) (f 0)
  · exact zh ((add_left_injective _).comp ze5) (f 2)
  · exact zh ((add_left_injective _).comp ze5) (f 1)
  · exact zh ((add_left_injective _).comp ze5) (f 3)
lemma zd1 (f:Fin 4→R3) (hf:zjs f) :
    ∃ g : Fin 4→R3,zjs g ∧
      (∑ i : Fin 4,(g i).coeff.support.card)=(∑ i : Fin 4,(f i).coeff.support.card) ∧
      (g 0).coeff.support.card % 2=1 ∧
      (g 1).coeff.support.card % 2=0 ∧
      (g 2).coeff.support.card % 2=0 ∧
      (g 3).coeff.support.card % 2=0 ∧
      (g 3).coeff.support.card≤(g 2).coeff.support.card ∧
      (g 2).coeff.support.card≤(g 1).coeff.support.card:=by
  obtain ⟨_,c,hc_odd,hc_uniq⟩:=zcd f hf
  obtain ⟨f1,hf1,hcard1⟩:=zgr c f hf
  have hsum1:(∑ i : Fin 4,(f1 i).coeff.support.card)=∑ i : Fin 4,(f i).coeff.support.card:=by
    simp only[hcard1]
    have hcomm:∀ i j : Fin 4,i ^^^ j=j ^^^ i:=by decide
    simp_rw[hcomm _ c]
    exact Equiv.sum_comp (zht c) (fun i↦(f i).coeff.support.card)
  have hodd1:(f1 0).coeff.support.card % 2=1:=by
    rw[hcard1 0,show (0:Fin 4) ^^^ c=c by fin_cases c<;>decide]
    exact hc_odd
  have heven1:∀ i : Fin 4,i≠0→(f1 i).coeff.support.card % 2=0:=by
    intro i hi
    rw[hcard1 i]
    have hne:i ^^^ c≠c:=by
      have haux:∀ a b : Fin 4,a≠0→ a ^^^ b≠b:=by decide
      exact haux i c hi
    have hnot1:(f (i ^^^ c)).coeff.support.card % 2≠1:=fun h1↦hne (hc_uniq _ h1)
    omega
  have hstep1:∃ f2 : Fin 4→R3,zjs f2 ∧
      (∑ i : Fin 4,(f2 i).coeff.support.card)=(∑ i : Fin 4,(f1 i).coeff.support.card) ∧
      (f2 0).coeff.support.card % 2=1 ∧
      (f2 1).coeff.support.card % 2=0∧(f2 2).coeff.support.card % 2=0 ∧
      (f2 3).coeff.support.card % 2=0 ∧
      (f2 3).coeff.support.card≤(f2 2).coeff.support.card:=by
    by_cases hle : (f1 3).coeff.support.card≤(f1 2).coeff.support.card
    · exact ⟨f1,hf1,rfl,hodd1,heven1 1 (by decide),heven1 2 (by decide),heven1 3 (by decide),hle⟩
    · obtain ⟨f2,hf2,c0,c1,c2,c3⟩:=zf3 f1 hf1
      refine ⟨f2,hf2,?_,?_,?_,?_,?_,?_⟩
      · simp only[Fin.sum_univ_four,c0,c1,c2,c3];omega
      · rw[c0];exact hodd1
      · rw[c1];exact heven1 1 (by decide)
      · rw[c2];exact heven1 3 (by decide)
      · rw[c3];exact heven1 2 (by decide)
      · rw[c2,c3];omega
  obtain ⟨f2,hf2,hsum2,o0,e1,e2,e3,h32⟩:=hstep1
  have hstep2:∃ f3 : Fin 4→R3,zjs f3 ∧
      (∑ i : Fin 4,(f3 i).coeff.support.card)=(∑ i : Fin 4,(f2 i).coeff.support.card) ∧
      (f3 0).coeff.support.card % 2=1 ∧
      (f3 1).coeff.support.card % 2=0∧(f3 2).coeff.support.card % 2=0 ∧
      (f3 3).coeff.support.card % 2=0 ∧
      (f3 3).coeff.support.card≤(f3 1).coeff.support.card ∧
      (f3 2).coeff.support.card≤(f3 1).coeff.support.card:=by
    by_cases hle : (f2 2).coeff.support.card≤(f2 1).coeff.support.card
    · exact ⟨f2,hf2,rfl,o0,e1,e2,e3,le_trans h32 hle,hle⟩
    · obtain ⟨f3,hf3,c0,c1,c2,c3⟩:=zf5 f2 hf2
      refine ⟨f3,hf3,?_,?_,?_,?_,?_,?_,?_⟩
      · simp only[Fin.sum_univ_four,c0,c1,c2,c3];omega
      · rw[c0];exact o0
      · rw[c1];exact e2
      · rw[c2];exact e1
      · rw[c3];exact e3
      · rw[c3,c1];exact h32
      · rw[c2,c1];omega
  obtain ⟨f3,hf3,hsum3,o0',e1',e2',e3',h31,h21⟩:=hstep2
  by_cases hle : (f3 3).coeff.support.card≤(f3 2).coeff.support.card
  · exact ⟨f3,hf3,by omega,o0',e1',e2',e3',hle,h21⟩
  · obtain ⟨f4,hf4,c0,c1,c2,c3⟩:=zf3 f3 hf3
    refine ⟨f4,hf4,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only[Fin.sum_univ_four,c0,c1,c2,c3] at *;omega
    · rw[c0];exact o0'
    · rw[c1];exact e1'
    · rw[c2];exact e3'
    · rw[c3];exact e2'
    · rw[c2,c3];omega
    · rw[c2,c1];exact h31
lemma zdl {L : Type} [AddCommGroup L] [LinearOrder L]
    [IsOrderedAddMonoid L] [AddLeftStrictMono L] [AddRightStrictMono L]
    (φ : (Fin 3→ℤ) →+ L) (hφ : Function.Injective φ)
    {f g : R3} {a b : Fin 3→ℤ}
    (ha:a ∈ f.coeff.support) (hb:b ∈ g.coeff.support)
    (hmaxf:∀ x ∈ f.coeff.support,φ x≤ φ a)
    (hmaxg:∀ y ∈ g.coeff.support,φ y≤ φ b) :
    a+b ∈ (f*g).coeff.support:=by
  classical
  rw[mem_support_iff,coeff_mul]
  simp only[Finsupp.sum]
  rw[Finset.sum_eq_single a]
  · rw[Finset.sum_eq_single b,if_pos rfl]
    · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
    · intro y _ hne
      exact if_neg fun h↦hne (add_left_cancel h)
    · exact fun h↦(h hb).elim
  · intro x hx hne
    refine sum_eq_zero fun y hy↦if_neg ?_
    intro h
    have hlt:φ x < φ a:=(hmaxf x hx).lt_of_ne (fun h'↦hne (hφ h'))
    have hh:φ x+φ y < φ a+φ b:=add_lt_add_of_lt_of_le hlt (hmaxg y hy)
    exact hh.ne (by simpa only [map_add] using congrArg φ h)
  · exact fun h↦(h ha).elim
lemma zdd {f : R3} (h:IsUnit f) : f.coeff.support.card=1:=by
  classical
  obtain ⟨g,hfg,_⟩:=isUnit_iff_exists.mp h
  have hneF:f.coeff.support.Nonempty:=by
    rw[support_nonempty_iff]
    intro hzero
    have hf:f=0:=coeff_injective hzero
    simp[hf] at hfg
  have hneG:g.coeff.support.Nonempty:=by
    rw[support_nonempty_iff]
    intro hzero
    have hg:g=0:=coeff_injective hzero
    simp[hg] at hfg
  let φ : (Fin 3→ℤ) →+ Lex (Fin 3→ℤ) :=
    { toFun:=toLex,map_zero':=rfl,map_add':=fun _ _↦rfl }
  have hφ : Function.Injective φ:=fun _ _ e↦toLex.injective e
  obtain ⟨a,ha,hmaxF⟩:=Finset.exists_max_image f.coeff.support φ hneF
  obtain ⟨b,hb,hmaxG⟩:=Finset.exists_max_image g.coeff.support φ hneG
  obtain ⟨c,hc,hminF⟩:=Finset.exists_min_image f.coeff.support φ hneF
  obtain ⟨d,hd,hminG⟩:=Finset.exists_min_image g.coeff.support φ hneG
  have hhigh:=zdl φ hφ ha hb hmaxF hmaxG
  have hlow:=zdl (-φ) (fun _ _ h'↦hφ (neg_injective h')) hc hd
    (fun x hx↦neg_le_neg (hminF x hx)) (fun y hy↦neg_le_neg (hminG y hy))
  rw[hfg,AddMonoidAlgebra.support_coeff_one] at hhigh hlow
  have hab:a+b=0:=by simpa using hhigh
  have hcd:c+d=0:=by simpa using hlow
  have heq:φ a=φ c:=by
    refine le_antisymm (le_of_not_gt fun hlt↦?_) (hminF a ha)
    have h':=add_lt_add_of_lt_of_le hlt (hminG b hb)
    rw[←map_add,←map_add,hab,hcd] at h'
    exact (lt_irrefl _) h'
  have hsingleton:f.coeff.support={a}:=by
    apply Finset.Subset.antisymm
    · intro x hx
      have hxd:φ x=φ a:=le_antisymm (hmaxF x hx) (heq.symm ▸ hminF x hx)
      simpa using hφ hxd
    · simp[ha]
  simp[hsingleton]
lemma zcp {g : R3} (hg:g.coeff.support.Nonempty) :
    let u:=(g.coeff.support.image (fun x↦x 0)).max' (hg.image _)
    let l:=(g.coeff.support.image (fun x↦x 0)).min' (hg.image _)
    (∃ v ∈ (g*zhh 1 g).coeff.support,v 0=2*u) ∧
    (∃ v ∈ (g*zhh 1 g).coeff.support,v 0=2*l) ∧
    (∀ v ∈ (g*zhh 1 g).coeff.support,2*l≤ v 0∧v 0≤2*u):=by
  classical
  dsimp only
  let φ : (Fin 3→ℤ) →+ Lex (Fin 3→ℤ) :=
    { toFun:=toLex,map_zero':=rfl,map_add':=fun _ _↦rfl }
  have hφ : Function.Injective φ:=fun _ _ e↦toLex.injective e
  have hinj1:Function.Injective (D 1):=by
    intro a b h
    have:=congrArg (D 1) h
    simpa only [zjf,show (1:Fin 4) ^^^ 1=0 by decide,zfy] using this
  have hD1_supp:(zhh 1 g).coeff.support=g.coeff.support.image (D 1):=by
    ext y
    simp only[zdr,mem_support_iff,mem_image]
    constructor
    · intro hy
      have hmem:=mapDomain_support (mem_support_iff.mpr hy)
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
      exact ⟨x,mem_support_iff.mp hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      change (Finsupp.mapDomain (D 1) g.coeff) (D 1 x)≠0
      rw[Finsupp.mapDomain_apply hinj1]
      exact hx
  have hD1_0:∀ x : Fin 3→ℤ,D 1 x 0=x 0:=fun x↦by simp[D]
  have hne1:(zhh 1 g).coeff.support.Nonempty:=by
    rw[hD1_supp];exact hg.image _
  have hlex_lt:∀ x y : Fin 3→ℤ,x 0 < y 0→ φ x < φ y:=fun x y hxy ↦
    ⟨0,fun j hj↦(Fin.not_lt_zero j hj).elim,hxy⟩
  let Sx:=g.coeff.support.image (fun x↦x 0)
  have hSx:Sx.Nonempty:=hg.image _
  let u:=Sx.max' hSx
  let l:=Sx.min' hSx
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha,hmaxa⟩:=Finset.exists_max_image g.coeff.support φ hg
    obtain ⟨b,hb,hmaxb⟩:=Finset.exists_max_image (zhh 1 g).coeff.support φ hne1
    refine ⟨a+b,zdl φ hφ ha hb hmaxa hmaxb,?_⟩
    have ha0:a 0=u:=by
      apply le_antisymm
      · exact Finset.le_max' Sx (a 0) (mem_image.mpr ⟨a,ha,rfl⟩)
      · obtain ⟨w,hw,hwu⟩:=mem_image.mp (Finset.max'_mem Sx hSx)
        change Sx.max' hSx≤ a 0
        rw[←hwu]
        by_contra hlt
        exact not_lt.mpr (hmaxa w hw) (hlex_lt a w (by omega))
    have hb0:b 0=u:=by
      apply le_antisymm
      · obtain ⟨x,hx,rfl⟩:=mem_image.mp (hD1_supp ▸ hb)
        rw[hD1_0]
        exact Finset.le_max' Sx (x 0) (mem_image.mpr ⟨x,hx,rfl⟩)
      · obtain ⟨w,hw,hwu⟩:=mem_image.mp (Finset.max'_mem Sx hSx)
        have hw1:D 1 w ∈ (zhh 1 g).coeff.support :=
          hD1_supp ▸ mem_image.mpr ⟨w,hw,rfl⟩
        change Sx.max' hSx≤ b 0
        rw[←hwu,←hD1_0 w]
        by_contra hlt
        exact not_lt.mpr (hmaxb (D 1 w) hw1) (hlex_lt b (D 1 w) (by omega))
    change a 0+b 0=2*u
    omega
  · obtain ⟨a,ha,hmina⟩:=Finset.exists_min_image g.coeff.support φ hg
    obtain ⟨b,hb,hminb⟩:=Finset.exists_min_image (zhh 1 g).coeff.support φ hne1
    refine ⟨a+b,zdl (-φ) (fun _ _ h↦hφ (neg_injective h)) ha hb
      (fun x hx↦neg_le_neg (hmina x hx)) (fun y hy↦neg_le_neg (hminb y hy)),?_⟩
    have ha0:a 0=l:=by
      apply le_antisymm
      · obtain ⟨w,hw,hwl⟩:=mem_image.mp (Finset.min'_mem Sx hSx)
        change a 0≤Sx.min' hSx
        rw[←hwl]
        by_contra hlt
        exact not_lt.mpr (hmina w hw) (hlex_lt w a (by omega))
      · exact min'_le Sx (a 0) (mem_image.mpr ⟨a,ha,rfl⟩)
    have hb0:b 0=l:=by
      apply le_antisymm
      · obtain ⟨w,hw,hwl⟩:=mem_image.mp (Finset.min'_mem Sx hSx)
        have hw1:D 1 w ∈ (zhh 1 g).coeff.support :=
          hD1_supp ▸ mem_image.mpr ⟨w,hw,rfl⟩
        change b 0≤Sx.min' hSx
        rw[←hwl,←hD1_0 w]
        by_contra hlt
        exact not_lt.mpr (hminb (D 1 w) hw1) (hlex_lt (D 1 w) b (by omega))
      · obtain ⟨x,hx,rfl⟩:=mem_image.mp (hD1_supp ▸ hb)
        rw[hD1_0]
        exact min'_le Sx (x 0) (mem_image.mpr ⟨x,hx,rfl⟩)
    change a 0+b 0=2*l
    omega
  · intro v hv
    have hmem:∃ x ∈ g.coeff.support,∃ y ∈ (zhh 1 g).coeff.support,x+y=v:=by
      by_contra hnone
      push Not at hnone
      have hz:(g*zhh 1 g).coeff v=0:=by
        rw[coeff_mul]
        simp only[Finsupp.sum]
        refine sum_eq_zero fun x hx↦sum_eq_zero fun y hy↦if_neg (hnone x hx y hy)
      exact mem_support_iff.mp hv hz
    obtain ⟨x,hx,y,hy,rfl⟩:=hmem
    obtain ⟨z,hz,rfl⟩:=mem_image.mp (hD1_supp ▸ hy)
    have hx_le:x 0≤ u:=Finset.le_max' Sx (x 0) (mem_image.mpr ⟨x,hx,rfl⟩)
    have hx_ge:l≤ x 0:=min'_le Sx (x 0) (mem_image.mpr ⟨x,hx,rfl⟩)
    have hz_le:z 0≤ u:=Finset.le_max' Sx (z 0) (mem_image.mpr ⟨z,hz,rfl⟩)
    have hz_ge:l≤ z 0:=min'_le Sx (z 0) (mem_image.mpr ⟨z,hz,rfl⟩)
    change 2*l≤ x 0+D 1 z 0∧x 0+D 1 z 0≤2*u
    rw[hD1_0]
    omega
lemma zbn (f:Fin 4→R3) (hf:zjs f) (h2:f 2=0) (h3:f 3=0) :
    (f 0).coeff.support.card+(f 1).coeff.support.card=1:=by
  classical
  let e:Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun:=fun s↦match s with
        | .inl 0 => 0|.inl 1 => 1|.inr 0 => 2|.inr 1 => 3
      invFun:=fun i↦match i with
        | 0 => .inl 0|1 => .inl 1|2 => .inr 0|3 => .inr 1
      left_inv:=fun s↦by rcases s with i|i<;>fin_cases i<;>rfl
      right_inv:=fun i↦by fin_cases i<;>rfl }
  let A:Matrix (Fin 2) (Fin 2) R3 :=
    Matrix.of ![![f 0,f 1],![zhh 1 (f 1),zhh 1 (f 0)]]
  have hblock:(M f).submatrix e e=Matrix.fromBlocks A 0 0 ((zhh 2).mapMatrix A):=by
    apply Matrix.ext
    intro s t
    rcases s with i|i<;>rcases t with j|j<;>fin_cases i<;>fin_cases j <;>
      simp (disch:=decide) [e,A,M,h2,h3,zdr]
    all_goals first
      | (have h0:D 0=id:=funext zfy;rw[h0];apply coeff_injective;exact Finsupp.mapDomain_id)
      | (rw[mapDomain_comp'];congr 1;funext x;exact (zjf 2 1 x).symm)
  have hdet1:(M f).det=A.det*zhh 2 A.det:=by
    rw[←Matrix.det_submatrix_equiv_self e (M f),hblock,Matrix.det_fromBlocks_zero₁₂,
      ←RingHom.map_det]
  have hunitA:IsUnit A.det :=
    isUnit_iff_exists.mpr ⟨zhh 2 A.det,hdet1.symm.trans hf.2,
      (mul_comm _ _).trans (hdet1.symm.trans hf.2)⟩
  have hcardA:A.det.coeff.support.card=1:=zdd hunitA
  have hAdet:A.det=f 0*zhh 1 (f 0)+f 1*zhh 1 (f 1):=by
    rw[Matrix.det_fin_two]
    simp only[A,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_eq_add_neg]
    have hneg:∀ x : R3,-x=x:=fun x↦by
      have : x+x=0:=by calc x+x=2*x:=(two_mul x).symm
        _=0:=by rw[zer,zero_mul]
      exact (eq_neg_of_add_eq_zero_left this).symm
    rw[hneg]
  by_cases h0z : f 0=0
  · rw[h0z,zero_mul,zero_add] at hAdet
    rw[hAdet] at hunitA
    have h1u:IsUnit (f 1):=isUnit_of_mul_isUnit_left hunitA
    rw[h0z,zdd h1u]
    simp
  · by_cases h1z : f 1=0
    · rw[h1z,zero_mul,add_zero] at hAdet
      rw[hAdet] at hunitA
      have h0u:IsUnit (f 0):=isUnit_of_mul_isUnit_left hunitA
      rw[h1z,zdd h0u]
      simp
    · exfalso
      have hne0:(f 0).coeff.support.Nonempty:=by
        rw[support_nonempty_iff]
        exact fun h↦h0z (coeff_injective h)
      have hne1:(f 1).coeff.support.Nonempty:=by
        rw[support_nonempty_iff]
        exact fun h↦h1z (coeff_injective h)
      obtain ⟨⟨v0hi,hv0hi,hv0hi_eq⟩,⟨v0lo,hv0lo,hv0lo_eq⟩,h0bnd⟩:=zcp hne0
      obtain ⟨⟨v1hi,hv1hi,hv1hi_eq⟩,⟨v1lo,hv1lo,hv1lo_eq⟩,h1bnd⟩:=zcp hne1
      let S0:=(f 0).coeff.support.image (fun x↦x 0)
      let S1:=(f 1).coeff.support.image (fun x↦x 0)
      have hS0:S0.Nonempty:=hne0.image _
      have hS1:S1.Nonempty:=hne1.image _
      set u0:=S0.max' hS0
      set l0:=S0.min' hS0
      set u1:=S1.max' hS1
      set l1:=S1.min' hS1
      have hu0_par:u0 % 2=0:=by
        obtain ⟨x,hx,hxu⟩:=mem_image.mp (Finset.max'_mem S0 hS0)
        change (S0.max' hS0) % 2=0;rw[←hxu];exact hf.1 0 x hx 0
      have hl0_par:l0 % 2=0:=by
        obtain ⟨x,hx,hxl⟩:=mem_image.mp (Finset.min'_mem S0 hS0)
        change (S0.min' hS0) % 2=0;rw[←hxl];exact hf.1 0 x hx 0
      have hu1_par:u1 % 2=1:=by
        obtain ⟨x,hx,hxu⟩:=mem_image.mp (Finset.max'_mem S1 hS1)
        change (S1.max' hS1) % 2=1;rw[←hxu];exact hf.1 1 x hx 0
      have hl1_par:l1 % 2=1:=by
        obtain ⟨x,hx,hxl⟩:=mem_image.mp (Finset.min'_mem S1 hS1)
        change (S1.min' hS1) % 2=1;rw[←hxl];exact hf.1 1 x hx 0
      have hle0:l0≤ u0:=min'_le S0 _ (Finset.max'_mem S0 hS0)
      have hle1:l1≤ u1:=min'_le S1 _ (Finset.max'_mem S1 hS1)
      have hmem_add:∀ {P Q : R3} {v : Fin 3→ℤ},
          v ∈ P.coeff.support→ v ∉ Q.coeff.support→ v ∈ (P+Q).coeff.support:=by
        intro P Q v hvP hvQ
        rw[mem_support_iff,coeff_add,zA,
          notMem_support_iff.mp hvQ,add_zero]
        exact mem_support_iff.mp hvP
      have hex_hi:∃ v ∈ A.det.coeff.support,v 0=max (2*u0) (2*u1):=by
        rw[hAdet]
        by_cases hgt : u1 < u0
        · refine ⟨v0hi,hmem_add hv0hi fun hmem↦?_,by omega⟩
          have:=(h1bnd v0hi hmem).2;omega
        · have hlt:u0 < u1:=by omega
          refine ⟨v1hi,?_,by omega⟩
          rw[add_comm]
          exact hmem_add hv1hi fun hmem↦by have:=(h0bnd v1hi hmem).2;omega
      have hex_lo:∃ v ∈ A.det.coeff.support,v 0=min (2*l0) (2*l1):=by
        rw[hAdet]
        by_cases hlt : l0 < l1
        · refine ⟨v0lo,hmem_add hv0lo fun hmem↦?_,by omega⟩
          have:=(h1bnd v0lo hmem).1;omega
        · have hgt:l1 < l0:=by omega
          refine ⟨v1lo,?_,by omega⟩
          rw[add_comm]
          exact hmem_add hv1lo fun hmem↦by have:=(h0bnd v1lo hmem).1;omega
      obtain ⟨vhi,hvhi,hvhi_eq⟩:=hex_hi
      obtain ⟨vlo,hvlo,hvlo_eq⟩:=hex_lo
      have hne:vlo≠vhi:=by
        intro heq
        have h0eq:=congrFun heq 0
        omega
      have h2le:2≤A.det.coeff.support.card:=by
        have hsub:({vlo,vhi} : Finset (Fin 3→ℤ)) ⊆ A.det.coeff.support:=by
          intro x hx;simp only[mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl<;>assumption
        calc 2=({vlo,vhi} : Finset (Fin 3→ℤ)).card:=(card_pair hne).symm
          _≤A.det.coeff.support.card:=card_le_card hsub
      omega
lemma zaa (f:Fin 4→R3) (hf:zjs f) :
    let n:=∑ i : Fin 4,(f i).coeff.support.card
    n≠2∧n≠3∧n≠4∧n≠6∧n≠8∧n≠10:=by
  dsimp only
  have hodd:=(zcd f hf).1
  refine ⟨by omega,?_,by omega,by omega,by omega,by omega⟩
  intro h3
  obtain ⟨g,hg,hsum,o0,e1,e2,e3,h32,h21⟩:=zd1 f hf
  rw[h3,Fin.sum_univ_four] at hsum
  have hg2:(g 2).coeff.support.card=0:=by omega
  have hg3:(g 3).coeff.support.card=0:=by omega
  have hf2:g 2=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp hg2))
  have hf3:g 3=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp hg3))
  have h1:=zbn g hg hf2 hf3
  omega
lemma zei {P Q : R3} (hP:P≠0) (hQ:Q≠0) : P*Q≠0:=by
  classical
  have hneP:P.coeff.support.Nonempty:=by
    rw[support_nonempty_iff]
    exact fun h↦hP (coeff_injective h)
  have hneQ:Q.coeff.support.Nonempty:=by
    rw[support_nonempty_iff]
    exact fun h↦hQ (coeff_injective h)
  let φ : (Fin 3→ℤ) →+ Lex (Fin 3→ℤ) :=
    { toFun:=toLex,map_zero':=rfl,map_add':=fun _ _↦rfl }
  have hφ : Function.Injective φ:=fun _ _ e↦toLex.injective e
  obtain ⟨a,ha,hmaxP⟩:=Finset.exists_max_image P.coeff.support φ hneP
  obtain ⟨b,hb,hmaxQ⟩:=Finset.exists_max_image Q.coeff.support φ hneQ
  have hab:=zdl φ hφ ha hb hmaxP hmaxQ
  intro h0
  rw[h0] at hab
  simp at hab
lemma zbf (i:Fin 4) : Function.Injective (zhh i):=by
  intro a b h
  have:=congrArg (zhh i) h
  simpa only [zea,show i ^^^ i=0 by fin_cases i<;>decide,
    zdr,show D 0=id from funext zfy] using
    (by
      have h0:∀ x : R3,zhh 0 x=x:=fun x↦by
        rw[zdr,show D 0=id from funext zfy]
        apply coeff_injective
        exact Finsupp.mapDomain_id
      rw[zea,zea,show i ^^^ i=0 by fin_cases i<;>decide,h0,h0] at this
      exact this)
lemma zcs (i:Fin 4) {g : R3} (hg:g≠0) : zhh i g≠0:=by
  intro h
  exact hg (zbf i (h.trans (map_zero (zhh i)).symm))
noncomputable def zjn (k:Fin 3) (m:ℤ) (g:R3) : R3 :=
  AddMonoidAlgebra.ofCoeff (g.coeff.filter (fun x↦x k=m))
lemma zgh (k:Fin 3) (m:ℤ) (g:R3) (x:Fin 3→ℤ) :
    (zjn k m g).coeff x=if x k=m then g.coeff x else 0:=by
  classical
  simp[zjn,Finsupp.filter_apply]
lemma zgz (k:Fin 3) (m:ℤ) : zjn k m 0=0:=by
  apply coeff_injective
  ext x
  simp[zgh]
lemma zhd (k:Fin 3) (m:ℤ) (P Q : R3) :
    zjn k m (P+Q)=zjn k m P+zjn k m Q:=by
  apply coeff_injective
  ext x
  by_cases h : x k=m<;>simp[zgh,h,coeff_add]
lemma zho {ι : Type*} (s:Finset ι) (k:Fin 3) (m:ℤ) (F:ι→R3) :
    zjn k m (∑ i ∈ s,F i)=∑ i ∈ s,zjn k m (F i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp[zgz]
  | insert a s ha ih => simp[sum_insert ha,zhd,ih]
lemma zaw (k:Fin 3) {m : ℤ} (hm:m≠0) : zjn k m 1=0:=by
  apply coeff_injective
  ext x
  rw[zgh]
  split_ifs with h
  · have hx0:x≠0:=fun h0↦hm (by rw[←h,h0];rfl)
    change (zS (0:Fin 3→ℤ) (1:ZMod 2)).coeff x=0
    rw[coeff_single,single_eq_of_ne hx0]
  · rfl
lemma zgp (k:Fin 3) {m : ℤ} {g : R3} (hlt:∀ x ∈ g.coeff.support,x k < m) :
    zjn k m g=0:=by
  apply coeff_injective
  ext x
  rw[zgh]
  split_ifs with h
  · by_contra hne
    have hmem:x ∈ g.coeff.support:=mem_support_iff.mpr hne
    have:=hlt x hmem
    omega
  · rfl
lemma zay (k:Fin 3) {m : ℤ} {g : R3} {x : Fin 3→ℤ}
    (hx:x ∈ g.coeff.support) (hxm:x k=m) : zjn k m g≠0:=by
  intro h0
  have hc:=congrArg (fun p : R3↦p.coeff x) h0
  rw[zgh,if_pos hxm] at hc
  exact mem_support_iff.mp hx hc
lemma zd8 (k:Fin 3) (r:Fin 4) (m:ℤ) (g:R3) :
    zjn k m (zhh r g) =
      zhh r (zjn k (if r=0∨r.val=k.val+1 then m else -m) g):=by
  apply coeff_injective
  ext x
  have hinj:Function.Injective (D r):=by
    intro a b h
    have:=congrArg (D r) h
    simpa only [zjf,show r ^^^ r=0 by fin_cases r<;>decide,zfy] using this
  have hD_coeff:∀ (p:R3) (y:Fin 3→ℤ),(zhh r p).coeff y=p.coeff (D r y):=by
    intro p y
    change (Finsupp.mapDomain (D r) p.coeff) y=p.coeff (D r y)
    have hy:y=D r (D r y):=by
      rw[zjf,show r ^^^ r=0 by fin_cases r<;>decide,zfy]
    conv_lhs => rw[hy]
    exact Finsupp.mapDomain_apply hinj p.coeff (D r y)
  rw[zgh,hD_coeff,hD_coeff,zgh]
  by_cases hr : r=0∨r.val=k.val+1
  · simp[D,hr]
  · simp only[hr,ite_false,D]
    have hiff:x k=m↔-x k=-m:=neg_inj.symm
    by_cases hxm : x k=m
    · rw[if_pos hxm,if_pos (hiff.mp hxm)]
    · rw[if_neg hxm,if_neg (mt hiff.mpr hxm)]
lemma zci {P Q : R3} {v : Fin 3→ℤ} (hv:v ∈ (P*Q).coeff.support) :
    ∃ x ∈ P.coeff.support,∃ y ∈ Q.coeff.support,x+y=v:=by
  classical
  by_contra hnone
  push Not at hnone
  have hz:(P*Q).coeff v=0:=by
    rw[coeff_mul]
    simp only[Finsupp.sum]
    exact sum_eq_zero fun x hx↦sum_eq_zero fun y hy↦if_neg (hnone x hx y hy)
  exact mem_support_iff.mp hv hz
lemma zej (k:Fin 3) {P Q : R3} {a b : ℤ}
    (hP:∀ x ∈ P.coeff.support,x k≤ a) (hQ:∀ y ∈ Q.coeff.support,y k≤ b) :
    ∀ v ∈ (P*Q).coeff.support,v k≤ a+b:=by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩:=zci hv
  have:=hP x hx;have:=hQ y hy
  change x k+y k≤ a+b
  omega
lemma zfk (k:Fin 3) {P Q : R3} {a b : ℤ}
    (hP:∀ x ∈ P.coeff.support,x k≤ a) (hQ:∀ y ∈ Q.coeff.support,y k≤ b) :
    zjn k (a+b) (P*Q)=zjn k a P*zjn k b Q:=by
  classical
  apply coeff_injective
  ext v
  rw[zgh,coeff_mul,coeff_mul]
  simp only[Finsupp.sum]
  by_cases hv : v k=a+b
  · rw[if_pos hv]
    have hsuppP:(zjn k a P).coeff.support=P.coeff.support.filter (fun x↦x k=a):=by
      ext x;simp only[mem_support_iff,zgh,mem_filter]
      by_cases h : x k=a<;>simp[h]
    have hsuppQ:(zjn k b Q).coeff.support=Q.coeff.support.filter (fun y↦y k=b):=by
      ext y;simp only[mem_support_iff,zgh,mem_filter]
      by_cases h : y k=b<;>simp[h]
    rw[hsuppP,hsuppQ,Finset.sum_filter]
    refine sum_congr rfl fun x hx↦?_
    by_cases hxa : x k=a
    · rw[if_pos hxa,Finset.sum_filter]
      refine sum_congr rfl fun y hy↦?_
      by_cases hyb : y k=b
      · rw[if_pos hyb,zgh,if_pos hxa,zgh,if_pos hyb]
      · rw[if_neg hyb]
        refine if_neg fun hxy↦hyb ?_
        have hsum:x k+y k=v k:=congrFun hxy k
        omega
    · rw[if_neg hxa]
      refine sum_eq_zero fun y hy↦if_neg fun hxy↦hxa ?_
      have h1:=hP x hx;have h2:=hQ y hy
      have hsum:x k+y k=v k:=congrFun hxy k
      omega
  · rw[if_neg hv]
    symm
    refine sum_eq_zero fun x hx↦sum_eq_zero fun y hy↦if_neg fun hxy↦hv ?_
    have hxa:x k=a:=by
      by_contra h
      have hz:(zjn k a P).coeff x=0:=by rw[zgh,if_neg h]
      exact mem_support_iff.mp hx hz
    have hyb:y k=b:=by
      by_contra h
      have hz:(zjn k b Q).coeff y=0:=by rw[zgh,if_neg h]
      exact mem_support_iff.mp hy hz
    have hsum:x k+y k=v k:=congrFun hxy k
    omega
lemma zbz (f:Fin 4→R3) :
    (M f).det=∑ σ : Equiv.Perm (Fin 4),∏ r : Fin 4,zhh r (f (r ^^^ σ r)):=by
  rw[Matrix.det_apply]
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 4))) _ _ fun σ↦?_).symm
  simp only[Equiv.inv_apply,Units.smul_def,zsmul_eq_mul,zbh,one_mul]
  exact Fintype.prod_equiv σ (fun r↦zhh r (f (r ^^^ σ r)))
    (fun i↦(M f) (σ⁻¹ i) i) fun r↦by
      simp[M,zdr]
lemma zf {R : Type*} [CommRing R] (h2:(2:R)=0)
    (a0 b0 c0 b1 a1 c1 c2 a2 b2 c3 b3 a3 : R) :
    (Matrix.of ![![a0,b0,c0,0],![b1,a1,0,c1],![c2,0,a2,b2],![0,c3,b3,a3]]).det =
      a0*a1*a2*a3+b0*b1*b2*b3+c0*c1*c2*c3 +
      a0*a1*b2*b3+b0*b1*a2*a3 +
      a0*a2*c1*c3+c0*c2*a1*a3 +
      b0*b3*c1*c2+c0*c3*b1*b2:=by
  have hneg:∀ x : R,-x=x:=fun x↦by
    have hself:x+x=0:=by calc x+x=2*x:=(two_mul x).symm
      _=0:=by rw[h2,zero_mul]
    exact (eq_neg_of_add_eq_zero_left hself).symm
  rw[Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp (disch:=decide) [Matrix.det_fin_three,Fin.succAbove,sub_eq_add_neg,hneg]
  ring
lemma zfs (f:Fin 4→R3) (h3:f 3=0) :
    (M f).det =
      zhh 0 (f 0)*zhh 1 (f 0)*zhh 2 (f 0)*zhh 3 (f 0) +
      zhh 0 (f 1)*zhh 1 (f 1)*zhh 2 (f 1)*zhh 3 (f 1) +
      zhh 0 (f 2)*zhh 1 (f 2)*zhh 2 (f 2)*zhh 3 (f 2) +
      zhh 0 (f 0)*zhh 1 (f 0)*zhh 2 (f 1)*zhh 3 (f 1) +
      zhh 0 (f 1)*zhh 1 (f 1)*zhh 2 (f 0)*zhh 3 (f 0) +
      zhh 0 (f 0)*zhh 2 (f 0)*zhh 1 (f 2)*zhh 3 (f 2) +
      zhh 0 (f 2)*zhh 2 (f 2)*zhh 1 (f 0)*zhh 3 (f 0) +
      zhh 0 (f 1)*zhh 3 (f 1)*zhh 1 (f 2)*zhh 2 (f 2) +
      zhh 0 (f 2)*zhh 3 (f 2)*zhh 1 (f 1)*zhh 2 (f 1):=by
  have hmat:M f=Matrix.of
      ![![zhh 0 (f 0),zhh 0 (f 1),zhh 0 (f 2),0],
        ![zhh 1 (f 1),zhh 1 (f 0),0,zhh 1 (f 2)],
        ![zhh 2 (f 2),0,zhh 2 (f 0),zhh 2 (f 1)],
        ![0,zhh 3 (f 2),zhh 3 (f 1),zhh 3 (f 0)]]:=by
    apply Matrix.ext
    intro i j
    fin_cases i<;>fin_cases j <;>
      simp (disch:=decide) [M,zdr,h3]
  rw[hmat]
  exact zf zer _ _ _ _ _ _ _ _ _ _ _ _
lemma zag (r:Fin 4) {g : R3} {U L : ℤ}
    (hU:∀ x ∈ g.coeff.support,x 2≤U) (hL:∀ x ∈ g.coeff.support,L≤ x 2) :
    ∀ x ∈ (zhh r g).coeff.support,
      x 2≤ if r=0∨r=3 then U else -L:=by
  intro x hx
  have hmem:=mapDomain_support hx
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hmem
  have hyU:=hU y hy;have hyL:=hL y hy
  fin_cases r<;>simp (disch:=decide) [zh3,D]<;>omega
lemma zdb (r:Fin 4) (m:ℤ) (g:R3) :
    zjn 2 m (zhh r g) =
      zhh r (zjn 2 (if r=0∨r=3 then m else -m) g):=by
  rw[zd8]
  have hiff:(r=0∨r.val=(2:Fin 3).val+1)↔(r=0∨r=3):=by
    fin_cases r<;>decide
  rw[if_congr hiff rfl rfl]
lemma zeh (k:Fin 3) {P1 P2 P3 P4 : R3} {a1 a2 a3 a4 : ℤ}
    (h1:∀ x ∈ P1.coeff.support,x k≤ a1)
    (h2:∀ x ∈ P2.coeff.support,x k≤ a2)
    (h3:∀ x ∈ P3.coeff.support,x k≤ a3)
    (h4:∀ x ∈ P4.coeff.support,x k≤ a4) :
    zjn k (a1+a2+a3+a4) (P1*P2*P3*P4) =
      zjn k a1 P1*zjn k a2 P2*zjn k a3 P3*zjn k a4 P4:=by
  have h12:=zej k h1 h2
  have h123:=zej k h12 h3
  rw[zfk k h123 h4,zfk k h12 h3,zfk k h1 h2]
lemma zd2 (k:Fin 3) {P1 P2 P3 P4 : R3} {a1 a2 a3 a4 : ℤ}
    (h1:∀ x ∈ P1.coeff.support,x k≤ a1)
    (h2:∀ x ∈ P2.coeff.support,x k≤ a2)
    (h3:∀ x ∈ P3.coeff.support,x k≤ a3)
    (h4:∀ x ∈ P4.coeff.support,x k≤ a4) :
    ∀ x ∈ (P1*P2*P3*P4).coeff.support,x k≤ a1+a2+a3+a4 :=
  zej k (zej k (zej k h1 h2) h3) h4
lemma zd4 {U1 L1 U2 L2 : ℤ}
    (hU1p:U1 % 2=0) (hL1p:L1 % 2=0) (hU2p:U2 % 2=1) (hL2p:L2 % 2=1)
    (hle1:L1≤U1) (hle2:L2≤U2) :
    let b1:=2*(U1 - L1)
    let b2:=2*(U2 - L2)
    let M1:=2*U1 - 2*L2
    let M2:=2*U2 - 2*L1
    let W:=max (max b1 b2) (max M1 M2)
    0 < W ∧
    ((W=b1∧b2 < W∧M1 < W∧M2 < W) ∨
     (W=b2∧b1 < W∧M1 < W∧M2 < W) ∨
     (W=M1∧b1 < W∧b2 < W∧M2 < W) ∨
     (W=M2∧b1 < W∧b2 < W∧M1 < W)):=by
  dsimp only
  omega
lemma zbe (f:Fin 4→R3) (hf:zjs f)
    (h3:f 3=0) (h1:f 1≠0) (h2:f 2≠0)
    (h0_card:(f 0).coeff.support.card=1) : False:=by
  classical
  have hne0:(f 0).coeff.support.Nonempty:=card_pos.mp (by omega)
  have hne1:(f 1).coeff.support.Nonempty:=by
    rw[support_nonempty_iff];exact fun h↦h1 (coeff_injective h)
  have hne2:(f 2).coeff.support.Nonempty:=by
    rw[support_nonempty_iff];exact fun h↦h2 (coeff_injective h)
  let S0:=(f 0).coeff.support.image (fun x↦x 2)
  let S1:=(f 1).coeff.support.image (fun x↦x 2)
  let S2:=(f 2).coeff.support.image (fun x↦x 2)
  have hS0:S0.Nonempty:=hne0.image _
  have hS1:S1.Nonempty:=hne1.image _
  have hS2:S2.Nonempty:=hne2.image _
  set U0:=S0.max' hS0;set L0:=S0.min' hS0
  set U1:=S1.max' hS1;set L1:=S1.min' hS1
  set U2:=S2.max' hS2;set L2:=S2.min' hS2
  have hU0:∀ x ∈ (f 0).coeff.support,x 2≤U0:=fun x hx ↦
    Finset.le_max' S0 (x 2) (mem_image.mpr ⟨x,hx,rfl⟩)
  have hL0:∀ x ∈ (f 0).coeff.support,L0≤ x 2:=fun x hx ↦
    min'_le S0 (x 2) (mem_image.mpr ⟨x,hx,rfl⟩)
  have hU1:∀ x ∈ (f 1).coeff.support,x 2≤U1:=fun x hx ↦
    Finset.le_max' S1 (x 2) (mem_image.mpr ⟨x,hx,rfl⟩)
  have hL1:∀ x ∈ (f 1).coeff.support,L1≤ x 2:=fun x hx ↦
    min'_le S1 (x 2) (mem_image.mpr ⟨x,hx,rfl⟩)
  have hU2:∀ x ∈ (f 2).coeff.support,x 2≤U2:=fun x hx ↦
    Finset.le_max' S2 (x 2) (mem_image.mpr ⟨x,hx,rfl⟩)
  have hL2:∀ x ∈ (f 2).coeff.support,L2≤ x 2:=fun x hx ↦
    min'_le S2 (x 2) (mem_image.mpr ⟨x,hx,rfl⟩)
  obtain ⟨x0,hx0⟩:=card_eq_one.mp h0_card
  have hw0:U0=L0:=by
    have hS0_eq:S0={x0 2}:=by simp[S0,hx0]
    have h1':U0=x0 2:=by
      have hm:=Finset.max'_mem S0 hS0
      change U0 ∈ S0 at hm;rw[hS0_eq,mem_singleton] at hm;exact hm
    have h2':L0=x0 2:=by
      have hm:=Finset.min'_mem S0 hS0
      change L0 ∈ S0 at hm;rw[hS0_eq,mem_singleton] at hm;exact hm
    omega
  obtain ⟨x1u,hx1u,hx1u_eq⟩:=mem_image.mp (Finset.max'_mem S1 hS1)
  obtain ⟨x1l,hx1l,hx1l_eq⟩:=mem_image.mp (Finset.min'_mem S1 hS1)
  obtain ⟨x2u,hx2u,hx2u_eq⟩:=mem_image.mp (Finset.max'_mem S2 hS2)
  obtain ⟨x2l,hx2l,hx2l_eq⟩:=mem_image.mp (Finset.min'_mem S2 hS2)
  have hU1p:U1 % 2=0:=by change (S1.max' hS1) % 2=0;rw[←hx1u_eq];exact hf.1 1 x1u hx1u 2
  have hL1p:L1 % 2=0:=by change (S1.min' hS1) % 2=0;rw[←hx1l_eq];exact hf.1 1 x1l hx1l 2
  have hU2p:U2 % 2=1:=by change (S2.max' hS2) % 2=1;rw[←hx2u_eq];exact hf.1 2 x2u hx2u 2
  have hL2p:L2 % 2=1:=by change (S2.min' hS2) % 2=1;rw[←hx2l_eq];exact hf.1 2 x2l hx2l 2
  have hle1:L1≤U1:=min'_le S1 _ (Finset.max'_mem S1 hS1)
  have hle2:L2≤U2:=min'_le S2 _ (Finset.max'_mem S2 hS2)
  obtain ⟨hWpos,h4cases⟩:=zd4 hU1p hL1p hU2p hL2p hle1 hle2
  set b1:=2*(U1 - L1)
  set b2:=2*(U2 - L2)
  set M1:=2*U1 - 2*L2
  set M2:=2*U2 - 2*L1
  set W:=max (max b1 b2) (max M1 M2)
  have hslice_det:zjn 2 W (M f).det=0:=by
    rw[hf.2]
    exact zaw 2 (ne_of_gt hWpos)
  rw[zfs f h3] at hslice_det
  simp only[zhd] at hslice_det
  have hbD0:=fun r↦zag r hU0 hL0
  have hbD1:=fun r↦zag r hU1 hL1
  have hbD2:=fun r↦zag r hU2 hL2
  have h0000:=zd2 2 (hbD0 0) (hbD0 1) (hbD0 2) (hbD0 3)
  have h1111:=zd2 2 (hbD1 0) (hbD1 1) (hbD1 2) (hbD1 3)
  have h2222:=zd2 2 (hbD2 0) (hbD2 1) (hbD2 2) (hbD2 3)
  have h0011a:=zd2 2 (hbD0 0) (hbD0 1) (hbD1 2) (hbD1 3)
  have h0011b:=zd2 2 (hbD1 0) (hbD1 1) (hbD0 2) (hbD0 3)
  have h0022a:=zd2 2 (hbD0 0) (hbD0 2) (hbD2 1) (hbD2 3)
  have h0022b:=zd2 2 (hbD2 0) (hbD2 2) (hbD0 1) (hbD0 3)
  have h1122a:=zd2 2 (hbD1 0) (hbD1 3) (hbD2 1) (hbD2 2)
  have h1122b:=zd2 2 (hbD2 0) (hbD2 3) (hbD1 1) (hbD1 2)
  have hz_0000:zjn 2 W (zhh 0 (f 0)*zhh 1 (f 0)*zhh 2 (f 0)*zhh 3 (f 0))=0 :=
    zgp 2 fun x hx↦by have:=h0000 x hx;simp at this;omega
  have hz_0011a:zjn 2 W (zhh 0 (f 0)*zhh 1 (f 0)*zhh 2 (f 1)*zhh 3 (f 1))=0 :=
    zgp 2 fun x hx↦by have:=h0011a x hx;simp at this;omega
  have hz_0011b:zjn 2 W (zhh 0 (f 1)*zhh 1 (f 1)*zhh 2 (f 0)*zhh 3 (f 0))=0 :=
    zgp 2 fun x hx↦by have:=h0011b x hx;simp at this;omega
  have hz_0022a:zjn 2 W (zhh 0 (f 0)*zhh 2 (f 0)*zhh 1 (f 2)*zhh 3 (f 2))=0 :=
    zgp 2 fun x hx↦by have:=h0022a x hx;simp at this;omega
  have hz_0022b:zjn 2 W (zhh 0 (f 2)*zhh 2 (f 2)*zhh 1 (f 0)*zhh 3 (f 0))=0 :=
    zgp 2 fun x hx↦by have:=h0022b x hx;simp at this;omega
  rw[hz_0000,hz_0011a,hz_0011b,hz_0022a,hz_0022b] at hslice_det
  simp only[zero_add,add_zero] at hslice_det
  have hs1u:zjn 2 U1 (f 1)≠0:=zay 2 hx1u hx1u_eq
  have hs1l:zjn 2 L1 (f 1)≠0:=zay 2 hx1l hx1l_eq
  have hs2u:zjn 2 U2 (f 2)≠0:=zay 2 hx2u hx2u_eq
  have hs2l:zjn 2 L2 (f 2)≠0:=zay 2 hx2l hx2l_eq
  have hb1_0:∀ x ∈ (zhh 0 (f 1)).coeff.support,x 2≤U1:=by simpa using hbD1 0
  have hb1_1:∀ x ∈ (zhh 1 (f 1)).coeff.support,x 2≤ -L1:=by simpa using hbD1 1
  have hb1_2:∀ x ∈ (zhh 2 (f 1)).coeff.support,x 2≤ -L1:=by simpa using hbD1 2
  have hb1_3:∀ x ∈ (zhh 3 (f 1)).coeff.support,x 2≤U1:=by simpa using hbD1 3
  have hb2_0:∀ x ∈ (zhh 0 (f 2)).coeff.support,x 2≤U2:=by simpa using hbD2 0
  have hb2_1:∀ x ∈ (zhh 1 (f 2)).coeff.support,x 2≤ -L2:=by simpa using hbD2 1
  have hb2_2:∀ x ∈ (zhh 2 (f 2)).coeff.support,x 2≤ -L2:=by simpa using hbD2 2
  have hb2_3:∀ x ∈ (zhh 3 (f 2)).coeff.support,x 2≤U2:=by simpa using hbD2 3
  rcases h4cases with ⟨hW,hlt1,hlt2,hlt3⟩|⟨hW,hlt1,hlt2,hlt3⟩|⟨hW,hlt1,hlt2,hlt3⟩|⟨hW,hlt1,hlt2,hlt3⟩
  · have z2:zjn 2 W (zhh 0 (f 2)*zhh 1 (f 2)*zhh 2 (f 2)*zhh 3 (f 2))=0 :=
      zgp 2 fun x hx↦by have:=h2222 x hx;simp at this;omega
    have z3:zjn 2 W (zhh 0 (f 1)*zhh 3 (f 1)*zhh 1 (f 2)*zhh 2 (f 2))=0 :=
      zgp 2 fun x hx↦by have:=h1122a x hx;simp at this;omega
    have z4:zjn 2 W (zhh 0 (f 2)*zhh 3 (f 2)*zhh 1 (f 1)*zhh 2 (f 1))=0 :=
      zgp 2 fun x hx↦by have:=h1122b x hx;simp at this;omega
    rw[z2,z3,z4,add_zero,add_zero,add_zero] at hslice_det
    have hWeq:W=U1+(-L1)+(-L1)+U1:=by omega
    rw[hWeq,zeh 2 hb1_0 hb1_1 hb1_2 hb1_3] at hslice_det
    simp only[zdb,ite_true,ite_false,neg_neg,show ¬((1:Fin 4)=0∨(1:Fin 4)=3) by decide,
      show ¬((2:Fin 4)=0∨(2:Fin 4)=3) by decide,true_or,or_true] at hslice_det
    exact zei (zei (zei (zcs 0 hs1u)
      (zcs 1 hs1l)) (zcs 2 hs1l)) (zcs 3 hs1u) hslice_det
  · have z1:zjn 2 W (zhh 0 (f 1)*zhh 1 (f 1)*zhh 2 (f 1)*zhh 3 (f 1))=0 :=
      zgp 2 fun x hx↦by have:=h1111 x hx;simp at this;omega
    have z3:zjn 2 W (zhh 0 (f 1)*zhh 3 (f 1)*zhh 1 (f 2)*zhh 2 (f 2))=0 :=
      zgp 2 fun x hx↦by have:=h1122a x hx;simp at this;omega
    have z4:zjn 2 W (zhh 0 (f 2)*zhh 3 (f 2)*zhh 1 (f 1)*zhh 2 (f 1))=0 :=
      zgp 2 fun x hx↦by have:=h1122b x hx;simp at this;omega
    rw[z1,z3,z4,zero_add,add_zero,add_zero] at hslice_det
    have hWeq:W=U2+(-L2)+(-L2)+U2:=by omega
    rw[hWeq,zeh 2 hb2_0 hb2_1 hb2_2 hb2_3] at hslice_det
    simp only[zdb,ite_true,ite_false,neg_neg,show ¬((1:Fin 4)=0∨(1:Fin 4)=3) by decide,
      show ¬((2:Fin 4)=0∨(2:Fin 4)=3) by decide,true_or,or_true] at hslice_det
    exact zei (zei (zei (zcs 0 hs2u)
      (zcs 1 hs2l)) (zcs 2 hs2l)) (zcs 3 hs2u) hslice_det
  · have z1:zjn 2 W (zhh 0 (f 1)*zhh 1 (f 1)*zhh 2 (f 1)*zhh 3 (f 1))=0 :=
      zgp 2 fun x hx↦by have:=h1111 x hx;simp at this;omega
    have z2:zjn 2 W (zhh 0 (f 2)*zhh 1 (f 2)*zhh 2 (f 2)*zhh 3 (f 2))=0 :=
      zgp 2 fun x hx↦by have:=h2222 x hx;simp at this;omega
    have z4:zjn 2 W (zhh 0 (f 2)*zhh 3 (f 2)*zhh 1 (f 1)*zhh 2 (f 1))=0 :=
      zgp 2 fun x hx↦by have:=h1122b x hx;simp at this;omega
    rw[z1,z2,z4,zero_add,zero_add,add_zero] at hslice_det
    have hWeq:W=U1+U1+(-L2)+(-L2):=by omega
    rw[hWeq,zeh 2 hb1_0 hb1_3 hb2_1 hb2_2] at hslice_det
    simp only[zdb,ite_true,ite_false,neg_neg,show ¬((1:Fin 4)=0∨(1:Fin 4)=3) by decide,
      show ¬((2:Fin 4)=0∨(2:Fin 4)=3) by decide,true_or,or_true] at hslice_det
    exact zei (zei (zei (zcs 0 hs1u)
      (zcs 3 hs1u)) (zcs 1 hs2l)) (zcs 2 hs2l) hslice_det
  · have z1:zjn 2 W (zhh 0 (f 1)*zhh 1 (f 1)*zhh 2 (f 1)*zhh 3 (f 1))=0 :=
      zgp 2 fun x hx↦by have:=h1111 x hx;simp at this;omega
    have z2:zjn 2 W (zhh 0 (f 2)*zhh 1 (f 2)*zhh 2 (f 2)*zhh 3 (f 2))=0 :=
      zgp 2 fun x hx↦by have:=h2222 x hx;simp at this;omega
    have z3:zjn 2 W (zhh 0 (f 1)*zhh 3 (f 1)*zhh 1 (f 2)*zhh 2 (f 2))=0 :=
      zgp 2 fun x hx↦by have:=h1122a x hx;simp at this;omega
    rw[z1,z2,z3,zero_add,zero_add,zero_add] at hslice_det
    have hWeq:W=U2+U2+(-L1)+(-L1):=by omega
    rw[hWeq,zeh 2 hb2_0 hb2_3 hb1_1 hb1_2] at hslice_det
    simp only[zdb,ite_true,ite_false,neg_neg,show ¬((1:Fin 4)=0∨(1:Fin 4)=3) by decide,
      show ¬((2:Fin 4)=0∨(2:Fin 4)=3) by decide,true_or,or_true] at hslice_det
    exact zei (zei (zei (zcs 0 hs2u)
      (zcs 3 hs2u)) (zcs 1 hs1l)) (zcs 2 hs1l) hslice_det
lemma zgt (f:Fin 4→R3) (hf:zjs f)
    (h5:∑ i : Fin 4,(f i).coeff.support.card=5) : False:=by
  obtain ⟨g,hg,hsum,o0,e1,e2,e3,h32,h21⟩:=zd1 f hf
  rw[h5,Fin.sum_univ_four] at hsum
  have hg3:(g 3).coeff.support.card=0:=by omega
  have hf3:g 3=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp hg3))
  by_cases hg2 : (g 2).coeff.support.card=0
  · have hf2:g 2=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp hg2))
    have h1:=zbn g hg hf2 hf3
    omega
  · have h0_eq:(g 0).coeff.support.card=1:=by omega
    have h1_ne:g 1≠0:=fun h↦by
      have : (g 1).coeff.support.card=0:=by simp[h]
      omega
    have h2_ne:g 2≠0:=fun h↦hg2 (by simp[h])
    exact zbe g hg hf3 h1_ne h2_ne h0_eq
def zjz (k:Fin 3) : Fin 4:=⟨k.val+1,by omega⟩
def zju (k:Fin 3) : Fin 4:=![2,1,1] k
def zjq (k:Fin 3) : Fin 4:=![3,3,2] k
def zi8 (k:Fin 3) (r:Fin 4) : Bool:=decide (r=0∨r=zjz k)
lemma zg9 (k:Fin 3) :
    B 0 k=0∧B (zjz k) k=1∧B (zju k) k=0∧B (zjq k) k=1:=by
  fin_cases k<;>decide
lemma zcy (k:Fin 3) (c:Fin 4) (hc:zi8 k c=false) :
    c=zju k∨c=zjq k:=by
  revert k c hc;decide
lemma zi1 (k:Fin 3) (r:Fin 4) (x:Fin 3→ℤ) :
    D r x k=if zi8 k r then x k else -x k:=by
  fin_cases k<;>fin_cases r<;>simp[D,zi8,zjz]
lemma zcr (k:Fin 3) (r:Fin 4) (m:ℤ) (g:R3) :
    zjn k m (zhh r g)=zhh r (zjn k (if zi8 k r then m else -m) g):=by
  rw[zd8]
  have hiff:(r=0∨r.val=k.val+1)↔zi8 k r=true:=by
    fin_cases k<;>fin_cases r<;>decide
  rw[if_congr hiff rfl rfl]
lemma zab (k:Fin 3) (r:Fin 4) {g : R3} {U L : ℤ}
    (hU:∀ x ∈ g.coeff.support,x k≤U) (hL:∀ x ∈ g.coeff.support,L≤ x k) :
    ∀ x ∈ (zhh r g).coeff.support,x k≤ if zi8 k r then U else -L:=by
  intro y hy
  have hmem:=mapDomain_support hy
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
  change D r x k≤ _
  rw[zi1]
  split_ifs
  · exact hU x hx
  · have:=hL x hx;omega
lemma zi (k:Fin 3) {g : R3} {b m : ℤ}
    (hp:∀ x ∈ g.coeff.support,x k % 2=b) (hne:m % 2≠b) :
    zjn k m g=0:=by
  apply coeff_injective
  ext x
  change (zjn k m g).coeff x=0
  rw[zgh]
  split_ifs with hx
  · by_cases hmem : x ∈ g.coeff.support
    · exfalso;exact hne (hx ▸ hp x hmem)
    · exact notMem_support_iff.mp hmem
  · rfl
lemma zca (k:Fin 3) {P : Fin 4→R3} {a : Fin 4→ℤ}
    (h:∀ r : Fin 4,∀ x ∈ (P r).coeff.support,x k≤ a r) :
    zjn k (∑ r : Fin 4,a r) (∏ r : Fin 4,P r)=∏ r : Fin 4,zjn k (a r) (P r):=by
  rw[Fin.sum_univ_four,Fin.prod_univ_four,Fin.prod_univ_four]
  exact zeh k (h 0) (h 1) (h 2) (h 3)
lemma za5 (k:Fin 3) {P : Fin 4→R3} {a : Fin 4→ℤ}
    (h:∀ r : Fin 4,∀ x ∈ (P r).coeff.support,x k≤ a r) :
    ∀ x ∈ (∏ r : Fin 4,P r).coeff.support,x k≤ ∑ r : Fin 4,a r:=by
  rw[Fin.sum_univ_four,Fin.prod_univ_four]
  exact zd2 k (h 0) (h 1) (h 2) (h 3)
lemma zbq (k:Fin 3) (σ : Equiv.Perm (Fin 4)) :
    (Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ r))).card =
      (Finset.univ.filter (fun r : Fin 4↦!zi8 k r && zi8 k (r ^^^ σ r))).card ∧
    (Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ r))).card =
      (Finset.univ.filter (fun r : Fin 4↦!zi8 k r && !zi8 k (r ^^^ σ r))).card ∧
    (Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ r))).card +
      (Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ r))).card=2:=by
  revert k σ;decide
lemma zdp (k:Fin 3) (UA LA UB LB : ℤ) (σ : Equiv.Perm (Fin 4)) :
    (∑ r : Fin 4,if zi8 k r then (if zi8 k (r ^^^ σ r) then UA else UB)
      else (if zi8 k (r ^^^ σ r) then -LA else -LB)) =
      ((Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ r))).card : ℤ)*(UA - LA) +
      ((Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ r))).card : ℤ)*(UB - LB):=by
  have ⟨h1,h2,_⟩:=zbq k σ
  have hsplit:∀ (b1 b2 : Fin 4→Bool) (v1 v2 v3 v4 : ℤ),
      (∑ r : Fin 4,if b1 r then (if b2 r then v1 else v2) else (if b2 r then v3 else v4)) =
      ((Finset.univ.filter (fun r↦b1 r && b2 r)).card : ℤ)*v1 +
      ((Finset.univ.filter (fun r↦b1 r && !b2 r)).card : ℤ)*v2 +
      ((Finset.univ.filter (fun r↦!b1 r && b2 r)).card : ℤ)*v3 +
      ((Finset.univ.filter (fun r↦!b1 r && !b2 r)).card : ℤ)*v4:=by
    intro b1 b2 v1 v2 v3 v4
    simp only[Fin.sum_univ_four,Finset.card_filter,Nat.cast_add]
    cases b1 0<;>cases b2 0<;>cases b1 1<;>cases b2 1 <;>
      cases b1 2<;>cases b2 2<;>cases b1 3<;>cases b2 3<;>simp<;>ring
  rw[hsplit,h1,h2]
  ring
lemma zc1 (k:Fin 3) (cAh cAl : Fin 4)
    (hAh:zi8 k cAh=true) (hAl:zi8 k cAl=true) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ r : Fin 4,r ^^^ σ r=if zi8 k r then cAh else cAl:=by
  revert k cAh cAl hAh hAl;decide
lemma zb1 (k:Fin 3) (cAh cAl : Fin 4)
    (σ1 σ2 : Equiv.Perm (Fin 4))
    (h1:∀ r : Fin 4,r ^^^ σ1 r=if zi8 k r then cAh else cAl)
    (h2:∀ r : Fin 4,r ^^^ σ2 r=if zi8 k r then cAh else cAl) :
    σ1=σ2:=by
  ext r
  have:=(h1 r).trans (h2 r).symm
  revert r;intro r h
  have hxor:∀ a b c : Fin 4,a ^^^ b=a ^^^ c→ b=c:=by decide
  exact congrArg Fin.val (hxor r (σ1 r) (σ2 r) h)
lemma zc3 (k:Fin 3) (cBh cBl : Fin 4)
    (hBh:zi8 k cBh=false) (hBl:zi8 k cBl=false) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ r : Fin 4,r ^^^ σ r=if zi8 k r then cBh else cBl:=by
  revert k cBh cBl hBh hBl;decide
lemma zen (k:Fin 3) (cAh cAl cBh cBl : Fin 4)
    (hAh:zi8 k cAh=true) (hAl:zi8 k cAl=true)
    (hBh:zi8 k cBh=false) (hBl:zi8 k cBl=false)
    (hpar:(cAh ^^^ cAl)=(cBh ^^^ cBl)) :
    let s:Fin 4:=cAh ^^^ cBl
    let p:Fin 4:=zjz k
    (Finset.univ : Finset (Fin 4))={0,s,p,p ^^^ s} ∧
    (0:Fin 4)≠s∧(0:Fin 4)≠p∧(0:Fin 4)≠p ^^^ s ∧
    s≠p∧s≠p ^^^ s∧p≠p ^^^ s ∧
    zi8 k 0=true∧zi8 k p=true∧zi8 k s=false∧zi8 k (p ^^^ s)=false ∧
    cAh≠cBh∧cAl≠cBl:=by
  revert k cAh cAl cBh cBl hAh hAl hBh hBl hpar;decide
def zhv (k:Fin 3) (cAh cAl cBh cBl : Fin 4) (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∀ r : Fin 4,if zi8 k r then (r ^^^ σ r=cAh∨r ^^^ σ r=cBh)
                       else (r ^^^ σ r=cAl∨r ^^^ σ r=cBl))
def zhn (k:Fin 3) (c0 c1 : Fin 4) (s:Fin 4) (cAh cAl _cBh cBl : Fin 4) (r:Fin 4) : Fin 4 :=
  if r=0 then c0
  else if r=s then s ^^^ (if c0=cAh then cAl else cBl)
  else if r=zjz k then zjz k ^^^ c1
  else (zjz k ^^^ s) ^^^ (if c1=cAh then cAl else cBl)
lemma ze0 (k:Fin 3) (cAh cAl cBh cBl : Fin 4)
    (hAh:zi8 k cAh=true) (hAl:zi8 k cAl=true)
    (hBh:zi8 k cBh=false) (hBl:zi8 k cBl=false)
    (hpar:(cAh ^^^ cAl)=(cBh ^^^ cBl)) (b0 b1 : Bool) :
    let s:Fin 4:=cAh ^^^ cBl
    let c0:=if b0 then cAh else cBh
    let c1:=if b1 then cAh else cBh
    Function.Bijective (zhn k c0 c1 s cAh cAl cBh cBl):=by
  revert k cAh cAl cBh cBl hAh hAl hBh hBl hpar b0 b1;decide
lemma zbm (k:Fin 3) (cAh cAl cBh cBl : Fin 4)
    (hAh:zi8 k cAh=true) (hAl:zi8 k cAl=true)
    (hBh:zi8 k cBh=false) (hBl:zi8 k cBl=false)
    (hpar:(cAh ^^^ cAl)=(cBh ^^^ cBl)) :
    let s:Fin 4:=cAh ^^^ cBl
    let mk:=fun (b0 b1 : Bool) ↦
      Equiv.ofBijective (zhn k (if b0 then cAh else cBh) (if b1 then cAh else cBh) s cAh cAl cBh cBl)
        (ze0 k cAh cAl cBh cBl hAh hAl hBh hBl hpar b0 b1)
    let σ1:=mk true true
    let σ2:=mk true false
    let σ3:=mk false true
    let σ4:=mk false false
    Finset.univ.filter (fun σ : Equiv.Perm (Fin 4)↦zhv k cAh cAl cBh cBl σ=true)={σ1,σ2,σ3,σ4} ∧
    σ1≠σ2∧σ1≠σ3∧σ1≠σ4∧σ2≠σ3∧σ2≠σ4∧σ3≠σ4:=by
  revert k cAh cAl cBh cBl hAh hAl hBh hBl hpar;decide
lemma ze7 (k:Fin 3) (cAh cAl cBh cBl : Fin 4)
    (hAh:zi8 k cAh=true) (hAl:zi8 k cAl=true)
    (hBh:zi8 k cBh=false) (hBl:zi8 k cBl=false)
    (hpar:(cAh ^^^ cAl)=(cBh ^^^ cBl))
    {R : Type} [CommRing R] (a0 a1 b0 b1 : Fin 4→R) :
    let s:Fin 4:=cAh ^^^ cBl
    let p:Fin 4:=zjz k
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4)↦zhv k cAh cAl cBh cBl σ=true),
      ∏ r : Fin 4,if zi8 k r then (if r ^^^ σ r=cAh then a0 r else b0 r)
                   else (if r ^^^ σ r=cAl then a1 r else b1 r)) =
    (a0 0*a1 s+b0 0*b1 s)*(a0 p*a1 (p ^^^ s)+b0 p*b1 (p ^^^ s)):=by
  intro s p
  obtain ⟨heq,h0s,h0p,h0ps,hsp,hsps,hpps,hp0,hpp,hps,hpps_f,hcne1,hcne2⟩ :=
    zen k cAh cAl cBh cBl hAh hAl hBh hBl hpar
  have hrows:∀ (g:Fin 4→R),∏ r : Fin 4,g r=g 0*g s*g p*g (p ^^^ s):=by
    intro g
    rw[heq,Finset.prod_insert (by simp[h0s,h0p,h0ps]),
      Finset.prod_insert (by simp[hsp,hsps]),
      Finset.prod_insert (by simp[hpps]),Finset.prod_singleton]
    ring
  obtain ⟨hfilt,h12,h13,h14,h23,h24,h34⟩ :=
    zbm k cAh cAl cBh cBl hAh hAl hBh hBl hpar
  simp only[ite_true,ite_false,Bool.false_eq_true] at hfilt h12 h13 h14 h23 h24 h34
  rw[hfilt,sum_insert (by simp[h12,h13,h14]),
    sum_insert (by simp[h23,h24]),
    sum_insert (by simp[h34]),sum_singleton]
  simp_rw[hrows]
  have hxor_inv:∀ x y : Fin 4,x ^^^ (x ^^^ y)=y:=by decide
  have h0xor:∀ y : Fin 4,(0:Fin 4) ^^^ y=y:=by decide
  simp only[s,p,Equiv.ofBijective_apply,zhn,
    h0s.symm,h0p.symm,h0ps.symm,hsp.symm,hsps.symm,hpps.symm,
    hp0,hpp,hps,hpps_f,hcne1.symm,hcne2.symm,
    hxor_inv,h0xor,ite_true,ite_false,Bool.false_eq_true]
  ring
theorem zco (k:Fin 3) (f:Fin 4→R3) (hf:zjs f)
    (hA:((f 0).coeff.support ∪ (f (zjz k)).coeff.support).Nonempty)
    (hB:((f (zju k)).coeff.support ∪ (f (zjq k)).coeff.support).Nonempty) :
    let SA:Finset ℤ:=((f 0).coeff.support ∪ (f (zjz k)).coeff.support).image (fun x↦x k)
    let SB:Finset ℤ:=((f (zju k)).coeff.support ∪ (f (zjq k)).coeff.support).image (fun x↦x k)
    let UA:ℤ:=SA.max' (hA.image _)
    let LA:ℤ:=SA.min' (hA.image _)
    let UB:ℤ:=SB.max' (hB.image _)
    let LB:ℤ:=SB.min' (hB.image _)
    let cAh:Fin 4:=if UA % 2=0 then 0 else zjz k
    let cAl:Fin 4:=if LA % 2=0 then 0 else zjz k
    let cBh:Fin 4:=if UB % 2=0 then zju k else zjq k
    let cBl:Fin 4:=if LB % 2=0 then zju k else zjq k
    let s:Fin 4:=cAh ^^^ cBl
    UA - LA=UB - LB ∧
    zjn k UA (f cAh)≠0∧zjn k LA (f cAl)≠0 ∧
    zjn k UB (f cBh)≠0∧zjn k LB (f cBl)≠0 ∧
    (0 < UA - LA →
      zhh 0 (zjn k UA (f cAh))*zhh s (zjn k LA (f cAl)) =
      zhh 0 (zjn k UB (f cBh))*zhh s (zjn k LB (f cBl))):=by
  classical
  dsimp only
  set SA:=((f 0).coeff.support ∪ (f (zjz k)).coeff.support).image (fun x↦x k)
  set SB:=((f (zju k)).coeff.support ∪ (f (zjq k)).coeff.support).image (fun x↦x k)
  have hSA:SA.Nonempty:=hA.image _
  have hSB:SB.Nonempty:=hB.image _
  set UA:=SA.max' hSA;set LA:=SA.min' hSA
  set UB:=SB.max' hSB;set LB:=SB.min' hSB
  set cAh:Fin 4:=if UA % 2=0 then 0 else zjz k
  set cAl:Fin 4:=if LA % 2=0 then 0 else zjz k
  set cBh:Fin 4:=if UB % 2=0 then zju k else zjq k
  set cBl:Fin 4:=if LB % 2=0 then zju k else zjq k
  set s:Fin 4:=cAh ^^^ cBl
  have hBpq:=zg9 k
  have hle_A:∀ c : Fin 4,zi8 k c=true→∀ x ∈ (f c).coeff.support,LA≤ x k∧x k≤UA:=by
    intro c hc x hx
    have hc':c=0∨c=zjz k:=by simpa [zi8] using hc
    have hmem:x k ∈ SA:=mem_image.mpr ⟨x,by
      rw[mem_union];rcases hc' with rfl|rfl;exact Or.inl hx;exact Or.inr hx,rfl⟩
    exact ⟨min'_le SA _ hmem,Finset.le_max' SA _ hmem⟩
  have hle_B:∀ c : Fin 4,zi8 k c=false→∀ x ∈ (f c).coeff.support,LB≤ x k∧x k≤UB:=by
    intro c hc x hx
    have hc':c=zju k∨c=zjq k:=zcy k c hc
    have hmem:x k ∈ SB:=mem_image.mpr ⟨x,by
      rw[mem_union];rcases hc' with rfl|rfl;exact Or.inl hx;exact Or.inr hx,rfl⟩
    exact ⟨min'_le SB _ hmem,Finset.le_max' SB _ hmem⟩
  have hne_Ah:zjn k UA (f cAh)≠0:=by
    obtain ⟨x,hx,hxk⟩:=mem_image.mp (Finset.max'_mem SA hSA)
    rw[mem_union] at hx
    rcases hx with h0|hp
    · have hpar:=hf.1 0 x h0 k;rw[hBpq.1] at hpar
      have hU0:UA % 2=0:=by change (SA.max' hSA) % 2=0;rw[←hxk];exact hpar
      have : cAh=0:=by simp[cAh,hU0]
      rw[this];exact zay k h0 hxk
    · have hpar:=hf.1 (zjz k) x hp k;rw[hBpq.2.1] at hpar
      have hU1:UA % 2=1:=by change (SA.max' hSA) % 2=1;rw[←hxk];exact hpar
      have : cAh=zjz k:=by simp[cAh,hU1]
      rw[this];exact zay k hp hxk
  have hne_Al:zjn k LA (f cAl)≠0:=by
    obtain ⟨x,hx,hxk⟩:=mem_image.mp (Finset.min'_mem SA hSA)
    rw[mem_union] at hx
    rcases hx with h0|hp
    · have hpar:=hf.1 0 x h0 k;rw[hBpq.1] at hpar
      have hL0:LA % 2=0:=by change (SA.min' hSA) % 2=0;rw[←hxk];exact hpar
      have : cAl=0:=by simp[cAl,hL0]
      rw[this];exact zay k h0 hxk
    · have hpar:=hf.1 (zjz k) x hp k;rw[hBpq.2.1] at hpar
      have hL1:LA % 2=1:=by change (SA.min' hSA) % 2=1;rw[←hxk];exact hpar
      have : cAl=zjz k:=by simp[cAl,hL1]
      rw[this];exact zay k hp hxk
  have hne_Bh:zjn k UB (f cBh)≠0:=by
    obtain ⟨x,hx,hxk⟩:=mem_image.mp (Finset.max'_mem SB hSB)
    rw[mem_union] at hx
    rcases hx with h1|h2
    · have hpar:=hf.1 (zju k) x h1 k;rw[hBpq.2.2.1] at hpar
      have hU0:UB % 2=0:=by change (SB.max' hSB) % 2=0;rw[←hxk];exact hpar
      have : cBh=zju k:=by simp[cBh,hU0]
      rw[this];exact zay k h1 hxk
    · have hpar:=hf.1 (zjq k) x h2 k;rw[hBpq.2.2.2] at hpar
      have hU1:UB % 2=1:=by change (SB.max' hSB) % 2=1;rw[←hxk];exact hpar
      have : cBh=zjq k:=by simp[cBh,hU1]
      rw[this];exact zay k h2 hxk
  have hne_Bl:zjn k LB (f cBl)≠0:=by
    obtain ⟨x,hx,hxk⟩:=mem_image.mp (Finset.min'_mem SB hSB)
    rw[mem_union] at hx
    rcases hx with h1|h2
    · have hpar:=hf.1 (zju k) x h1 k;rw[hBpq.2.2.1] at hpar
      have hL0:LB % 2=0:=by change (SB.min' hSB) % 2=0;rw[←hxk];exact hpar
      have : cBl=zju k:=by simp[cBl,hL0]
      rw[this];exact zay k h1 hxk
    · have hpar:=hf.1 (zjq k) x h2 k;rw[hBpq.2.2.2] at hpar
      have hL1:LB % 2=1:=by change (SB.min' hSB) % 2=1;rw[←hxk];exact hpar
      have : cBl=zjq k:=by simp[cBl,hL1]
      rw[this];exact zay k h2 hxk
  have hLAleUA:LA≤UA:=min'_le SA _ (Finset.max'_mem SA hSA)
  have hLBleUB:LB≤UB:=min'_le SB _ (Finset.max'_mem SB hSB)
  have hpos_Ah:zi8 k cAh=true:=by
    dsimp only[cAh];split_ifs<;>simp[zi8]
  have hpos_Al:zi8 k cAl=true:=by
    dsimp only[cAl];split_ifs<;>simp[zi8]
  have hpos_Bh:zi8 k cBh=false:=by
    dsimp only[cBh];split_ifs<;>(fin_cases k<;>decide)
  have hpos_Bl:zi8 k cBl=false:=by
    dsimp only[cBl];split_ifs<;>(fin_cases k<;>decide)
  let bound:Fin 4→Fin 4→ℤ:=fun r c ↦
    if zi8 k r then (if zi8 k c then UA else UB)
    else (if zi8 k c then -LA else -LB)
  have hbound_entry:∀ r c : Fin 4,∀ x ∈ (zhh r (f c)).coeff.support,x k≤ bound r c:=by
    intro r c
    cases hpc : zi8 k c
    · have hU:∀ x ∈ (f c).coeff.support,x k≤UB:=fun x hx↦(hle_B c hpc x hx).2
      have hL:∀ x ∈ (f c).coeff.support,LB≤ x k:=fun x hx↦(hle_B c hpc x hx).1
      have:=zab k r hU hL
      intro x hx;have:=this x hx;simp only[bound,hpc,Bool.false_eq_true,ite_false];exact this
    · have hU:∀ x ∈ (f c).coeff.support,x k≤UA:=fun x hx↦(hle_A c hpc x hx).2
      have hL:∀ x ∈ (f c).coeff.support,LA≤ x k:=fun x hx↦(hle_A c hpc x hx).1
      have:=zab k r hU hL
      intro x hx;have:=this x hx;simp only[bound,hpc,ite_true];exact this
  have hslice_zero_A_hi:∀ c : Fin 4,zi8 k c=true→ c≠cAh→ zjn k UA (f c)=0:=by
    intro c hc hne
    apply zi k (fun x hx↦hf.1 c x hx k)
    have hc':c=0∨c=zjz k:=by simpa [zi8] using hc
    rcases hc' with rfl|rfl
    · rw[hBpq.1];intro h0;apply hne;simp[cAh,h0]
    · rw[hBpq.2.1];intro h1;apply hne;simp[cAh,show UA % 2≠0 by omega]
  have hslice_zero_A_lo:∀ c : Fin 4,zi8 k c=true→ c≠cAl→ zjn k LA (f c)=0:=by
    intro c hc hne
    apply zi k (fun x hx↦hf.1 c x hx k)
    have hc':c=0∨c=zjz k:=by simpa [zi8] using hc
    rcases hc' with rfl|rfl
    · rw[hBpq.1];intro h0;apply hne;simp[cAl,h0]
    · rw[hBpq.2.1];intro h1;apply hne;simp[cAl,show LA % 2≠0 by omega]
  have hslice_zero_B_hi:∀ c : Fin 4,zi8 k c=false→ c≠cBh→ zjn k UB (f c)=0:=by
    intro c hc hne
    apply zi k (fun x hx↦hf.1 c x hx k)
    have hc':c=zju k∨c=zjq k:=zcy k c hc
    rcases hc' with rfl|rfl
    · rw[hBpq.2.2.1];intro h0;apply hne;simp[cBh,h0]
    · rw[hBpq.2.2.2];intro h1;apply hne;simp[cBh,show UB % 2≠0 by omega]
  have hslice_zero_B_lo:∀ c : Fin 4,zi8 k c=false→ c≠cBl→ zjn k LB (f c)=0:=by
    intro c hc hne
    apply zi k (fun x hx↦hf.1 c x hx k)
    have hc':c=zju k∨c=zjq k:=zcy k c hc
    rcases hc' with rfl|rfl
    · rw[hBpq.2.2.1];intro h0;apply hne;simp[cBl,h0]
    · rw[hBpq.2.2.2];intro h1;apply hne;simp[cBl,show LB % 2≠0 by omega]
  have hdet_slice:∀ W : ℤ,0 < W →
      (∑ σ : Equiv.Perm (Fin 4),zjn k W (∏ r : Fin 4,zhh r (f (r ^^^ σ r))))=0:=by
    intro W hW
    have h1:zjn k W (M f).det=0:=by rw[hf.2];exact zaw k (ne_of_gt hW)
    rw[zbz,zho] at h1
    exact h1
  have hspan_eq:UA - LA=UB - LB:=by
    by_contra hne_span
    rcases lt_or_gt_of_ne hne_span with hlt|hgt
    ·
      set W:=2*(UB - LB)
      have hWpos:0 < W:=by omega
      have hsum0:=hdet_slice W hWpos
      obtain ⟨σ0,hσ0⟩:=zc3 k cBh cBl hpos_Bh hpos_Bl
      have hσ0_uniq:=fun σ h↦zb1 k cBh cBl σ σ0 h hσ0
      have hother:∀ σ : Equiv.Perm (Fin 4),σ≠σ0 →
          zjn k W (∏ r : Fin 4,zhh r (f (r ^^^ σ r)))=0:=by
        intro σ hne
        have hub:=zdp k UA LA UB LB σ
        have ⟨_,_,hcnt⟩:=zbq k σ
        set cA:=(Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ r))).card
        set cB:=(Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ r))).card
        by_cases hcA0 : cA=0
        ·
          have hcB2:cB=2:=by omega
          have hWeq:W=∑ r : Fin 4,bound r (r ^^^ σ r):=by
            dsimp only[bound];rw[hub]
            rw[hcA0,hcB2];dsimp only[W];ring
          rw[hWeq,zca k (fun r↦hbound_entry r (r ^^^ σ r))]
          have hex_bad:∃ r : Fin 4,r ^^^ σ r≠if zi8 k r then cBh else cBl:=by
            by_contra hall;push Not at hall;exact hne (hσ0_uniq σ hall)
          obtain ⟨r0,hr0⟩:=hex_bad
          apply Finset.prod_eq_zero (Finset.mem_univ r0)
          rw[zcr]
          have hcB:zi8 k (r0 ^^^ σ r0)=false:=by
            by_contra hpos
            have hpos':zi8 k (r0 ^^^ σ r0)=true:=Bool.eq_true_of_not_eq_false hpos
            have ⟨h1,_,_⟩:=zbq k σ
            cases hr0p : zi8 k r0
            · have : 0 < (Finset.univ.filter (fun r : Fin 4↦!zi8 k r && zi8 k (r ^^^ σ r))).card :=
                card_pos.mpr ⟨r0,by simp[hr0p,hpos']⟩
              omega
            · have : 0 < cA:=card_pos.mpr ⟨r0,by simp[hr0p,hpos']⟩
              omega
          cases hr0p : zi8 k r0
          · simp only[bound,hr0p,hcB,Bool.false_eq_true,ite_false,neg_neg]
            rw[hslice_zero_B_lo _ hcB (by simpa [hr0p] using hr0),map_zero]
          · simp only[bound,hr0p,hcB,Bool.false_eq_true,ite_true,ite_false]
            rw[hslice_zero_B_hi _ hcB (by simpa [hr0p] using hr0),map_zero]
        · apply zgp k
          intro x hx
          have hle:=za5 k (fun r↦hbound_entry r (r ^^^ σ r)) x hx
          dsimp only[bound] at hle;rw[hub] at hle
          change x k≤(cA:ℤ)*(UA - LA)+(cB:ℤ)*(UB - LB) at hle
          have hcA_pos:(1:ℤ)≤ cA:=by omega
          have hsum2:(cA:ℤ)+cB=2:=by exact_mod_cast hcnt
          dsimp only[W];nlinarith
      rw[Finset.sum_eq_single σ0 (fun σ _ hne↦hother σ hne) (by simp)] at hsum0
      have hWeq:W=∑ r : Fin 4,bound r (r ^^^ σ0 r):=by
        dsimp only[bound];rw[zdp]
        have hcA:(Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ0 r))).card=0:=by
          rw[card_eq_zero,Finset.filter_eq_empty_iff]
          intro r _;rw[hσ0 r];cases hr : zi8 k r<;>simp[hpos_Bh,hpos_Bl]
        have ⟨_,_,hcnt⟩:=zbq k σ0
        have hcB:(Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ0 r))).card=2:=by omega
        rw[hcA,hcB];dsimp only[W];ring
      rw[hWeq,zca k (fun r↦hbound_entry r (r ^^^ σ0 r))] at hsum0
      have hfac_ne:∀ r : Fin 4,zjn k (bound r (r ^^^ σ0 r)) (zhh r (f (r ^^^ σ0 r)))≠0:=by
        intro r
        rw[zcr,hσ0 r]
        cases hr : zi8 k r
        · simp only[bound,hr,Bool.false_eq_true,ite_false,hpos_Bl,neg_neg]
          exact zcs r hne_Bl
        · simp only[bound,hr,ite_true,hpos_Bh,Bool.false_eq_true,ite_false]
          exact zcs r hne_Bh
      rw[Fin.prod_univ_four] at hsum0
      exact zei (zei (zei (hfac_ne 0) (hfac_ne 1)) (hfac_ne 2)) (hfac_ne 3) hsum0
    ·
      set W:=2*(UA - LA)
      have hWpos:0 < W:=by omega
      have hsum0:=hdet_slice W hWpos
      obtain ⟨σ0,hσ0⟩:=zc1 k cAh cAl hpos_Ah hpos_Al
      have hσ0_uniq:=fun σ h↦zb1 k cAh cAl σ σ0 h hσ0
      have hother:∀ σ : Equiv.Perm (Fin 4),σ≠σ0 →
          zjn k W (∏ r : Fin 4,zhh r (f (r ^^^ σ r)))=0:=by
        intro σ hne
        have hub:=zdp k UA LA UB LB σ
        have ⟨_,_,hcnt⟩:=zbq k σ
        set cA:=(Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ r))).card
        set cB:=(Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ r))).card
        by_cases hcB0 : cB=0
        · have hcA2:cA=2:=by omega
          have hWeq:W=∑ r : Fin 4,bound r (r ^^^ σ r):=by
            dsimp only[bound];rw[hub]
            rw[hcA2,hcB0];dsimp only[W];ring
          rw[hWeq,zca k (fun r↦hbound_entry r (r ^^^ σ r))]
          have hex_bad:∃ r : Fin 4,r ^^^ σ r≠if zi8 k r then cAh else cAl:=by
            by_contra hall;push Not at hall;exact hne (hσ0_uniq σ hall)
          obtain ⟨r0,hr0⟩:=hex_bad
          apply Finset.prod_eq_zero (Finset.mem_univ r0)
          rw[zcr]
          have hcA:zi8 k (r0 ^^^ σ r0)=true:=by
            by_contra hneg
            have hneg':zi8 k (r0 ^^^ σ r0)=false:=Bool.eq_false_iff.mpr hneg
            have ⟨_,h2,_⟩:=zbq k σ
            cases hr0p : zi8 k r0
            · have : 0 < (Finset.univ.filter (fun r : Fin 4↦!zi8 k r && !zi8 k (r ^^^ σ r))).card :=
                card_pos.mpr ⟨r0,by simp[hr0p,hneg']⟩
              omega
            · have : 0 < cB:=card_pos.mpr ⟨r0,by simp[hr0p,hneg']⟩
              omega
          cases hr0p : zi8 k r0
          · simp only[bound,hr0p,hcA,Bool.false_eq_true,ite_false,ite_true,neg_neg]
            rw[hslice_zero_A_lo _ hcA (by simpa [hr0p] using hr0),map_zero]
          · simp only[bound,hr0p,hcA,ite_true]
            rw[hslice_zero_A_hi _ hcA (by simpa [hr0p] using hr0),map_zero]
        · apply zgp k
          intro x hx
          have hle:=za5 k (fun r↦hbound_entry r (r ^^^ σ r)) x hx
          dsimp only[bound] at hle;rw[hub] at hle
          change x k≤(cA:ℤ)*(UA - LA)+(cB:ℤ)*(UB - LB) at hle
          have hcB_pos:(1:ℤ)≤ cB:=by omega
          have hsum2:(cA:ℤ)+cB=2:=by exact_mod_cast hcnt
          dsimp only[W];nlinarith
      rw[Finset.sum_eq_single σ0 (fun σ _ hne↦hother σ hne) (by simp)] at hsum0
      have hWeq:W=∑ r : Fin 4,bound r (r ^^^ σ0 r):=by
        dsimp only[bound];rw[zdp]
        have hcB:(Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ0 r))).card=0:=by
          rw[card_eq_zero,Finset.filter_eq_empty_iff]
          intro r _;rw[hσ0 r];cases hr : zi8 k r<;>simp[hpos_Ah,hpos_Al]
        have ⟨_,_,hcnt⟩:=zbq k σ0
        have hcA:(Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ0 r))).card=2:=by omega
        rw[hcA,hcB];dsimp only[W];ring
      rw[hWeq,zca k (fun r↦hbound_entry r (r ^^^ σ0 r))] at hsum0
      have hfac_ne:∀ r : Fin 4,zjn k (bound r (r ^^^ σ0 r)) (zhh r (f (r ^^^ σ0 r)))≠0:=by
        intro r
        rw[zcr,hσ0 r]
        cases hr : zi8 k r
        · simp only[bound,hr,Bool.false_eq_true,ite_false,hpos_Al,ite_true,neg_neg]
          exact zcs r hne_Al
        · simp only[bound,hr,ite_true,hpos_Ah]
          exact zcs r hne_Ah
      rw[Fin.prod_univ_four] at hsum0
      exact zei (zei (zei (hfac_ne 0) (hfac_ne 1)) (hfac_ne 2)) (hfac_ne 3) hsum0
  refine ⟨hspan_eq,hne_Ah,hne_Al,hne_Bh,hne_Bl,?_⟩
  intro hpos_span
  have hpar:cAh ^^^ cAl=cBh ^^^ cBl:=by
    have hmod:(UA - LA) % 2=(UB - LB) % 2:=by rw[hspan_eq]
    dsimp only[cAh,cAl,cBh,cBl]
    rcases emod_two_eq_zero_or_one UA with hU|hU <;>
      rcases emod_two_eq_zero_or_one LA with hL|hL <;>
      rcases emod_two_eq_zero_or_one UB with hU'|hU' <;>
      rcases emod_two_eq_zero_or_one LB with hL'|hL'
    all_goals first|omega|(simp only[hU,hL,hU',hL',
      ite_true,ite_false,show (1:ℤ)≠0 by decide];fin_cases k<;>decide)
  set W:=2*(UA - LA)
  have hsum0:=hdet_slice W (by omega)
  let good:Equiv.Perm (Fin 4)→Bool:=zhv k cAh cAl cBh cBl
  have hWeq_all:∀ σ : Equiv.Perm (Fin 4),W=∑ r : Fin 4,bound r (r ^^^ σ r):=by
    intro σ
    dsimp only[bound];rw[zdp,←hspan_eq]
    have ⟨_,_,hcnt⟩:=zbq k σ
    have hcnt':((Finset.univ.filter (fun r : Fin 4↦zi8 k r && zi8 k (r ^^^ σ r))).card : ℤ) +
      ((Finset.univ.filter (fun r : Fin 4↦zi8 k r && !zi8 k (r ^^^ σ r))).card : ℤ)=2:=by
      exact_mod_cast hcnt
    rw[←add_mul,hcnt']
  have hbad:∀ σ : Equiv.Perm (Fin 4),good σ=false →
      zjn k W (∏ r : Fin 4,zhh r (f (r ^^^ σ r)))=0:=by
    intro σ hng
    rw[hWeq_all σ,zca k (fun r↦hbound_entry r (r ^^^ σ r))]
    have hex:∃ r : Fin 4,¬(if zi8 k r then (r ^^^ σ r=cAh∨r ^^^ σ r=cBh)
                              else (r ^^^ σ r=cAl∨r ^^^ σ r=cBl)):=by
      have h':¬(∀ r : Fin 4,if zi8 k r then (r ^^^ σ r=cAh∨r ^^^ σ r=cBh)
                               else (r ^^^ σ r=cAl∨r ^^^ σ r=cBl)):=by
        intro hall;simp[good,zhv,hall] at hng
      push Not at h';exact h'
    obtain ⟨r0,hr0⟩:=hex
    apply Finset.prod_eq_zero (Finset.mem_univ r0)
    rw[zcr]
    cases hr0p : zi8 k r0<;>cases hc : zi8 k (r0 ^^^ σ r0)
    · simp only[bound,hr0p,hc,Bool.false_eq_true,ite_false,neg_neg]
      rw[hslice_zero_B_lo _ hc (fun heq↦hr0 (by simp[hr0p,heq])),map_zero]
    · simp only[bound,hr0p,hc,Bool.false_eq_true,ite_false,ite_true,neg_neg]
      rw[hslice_zero_A_lo _ hc (fun heq↦hr0 (by simp[hr0p,heq])),map_zero]
    · simp only[bound,hr0p,hc,Bool.false_eq_true,ite_true,ite_false]
      rw[hslice_zero_B_hi _ hc (fun heq↦hr0 (by simp[hr0p,heq])),map_zero]
    · simp only[bound,hr0p,hc,ite_true]
      rw[hslice_zero_A_hi _ hc (fun heq↦hr0 (by simp[hr0p,heq])),map_zero]
  rw[←Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ↦good σ=true)] at hsum0
  have hnot_zero:(∑ σ ∈ Finset.univ.filter (fun σ↦¬(good σ=true)),
      zjn k W (∏ r : Fin 4,zhh r (f (r ^^^ σ r))))=0 :=
    sum_eq_zero fun σ hσ↦hbad σ (Bool.eq_false_iff.mpr (mem_filter.mp hσ).2)
  rw[hnot_zero,add_zero] at hsum0
  have hgood_term:∀ σ ∈ Finset.univ.filter (fun σ↦good σ=true),
      zjn k W (∏ r : Fin 4,zhh r (f (r ^^^ σ r))) =
        ∏ r : Fin 4,if zi8 k r then
          (if r ^^^ σ r=cAh then zhh r (zjn k UA (f cAh)) else zhh r (zjn k UB (f cBh)))
        else
          (if r ^^^ σ r=cAl then zhh r (zjn k LA (f cAl)) else zhh r (zjn k LB (f cBl))):=by
    intro σ hσ
    have hg:∀ r : Fin 4,if zi8 k r then (r ^^^ σ r=cAh∨r ^^^ σ r=cBh)
                           else (r ^^^ σ r=cAl∨r ^^^ σ r=cBl):=by
      have:=(mem_filter.mp hσ).2
      simpa [good,zhv] using this
    rw[hWeq_all σ,zca k (fun r↦hbound_entry r (r ^^^ σ r))]
    apply Finset.prod_congr rfl
    intro r _
    rw[zcr]
    have hgr:=hg r
    cases hr : zi8 k r
    · simp only[hr,Bool.false_eq_true,ite_false] at hgr ⊢
      rcases hgr with h1|h2
      · simp only[h1,bound,hr,hpos_Al,Bool.false_eq_true,ite_false,ite_true,neg_neg]
      · have hne:cBl≠cAl:=fun heq↦by rw[heq,hpos_Al] at hpos_Bl;exact Bool.false_ne_true hpos_Bl.symm
        simp only[h2,hne,bound,hr,hpos_Bl,Bool.false_eq_true,ite_false,neg_neg]
    · simp only[hr,ite_true] at hgr ⊢
      rcases hgr with h1|h2
      · simp only[h1,bound,hr,hpos_Ah,ite_true]
      · have hne:cBh≠cAh:=fun heq↦by rw[heq,hpos_Ah] at hpos_Bh;exact Bool.false_ne_true hpos_Bh.symm
        simp only[h2,hne,bound,hr,hpos_Bh,Bool.false_eq_true,ite_true,ite_false]
  rw[sum_congr rfl hgood_term] at hsum0
  have hfac_inst:=ze7 k cAh cAl cBh cBl hpos_Ah hpos_Al hpos_Bh hpos_Bl hpar
    (fun r↦zhh r (zjn k UA (f cAh)))
    (fun r↦zhh r (zjn k LA (f cAl)))
    (fun r↦zhh r (zjn k UB (f cBh)))
    (fun r↦zhh r (zjn k LB (f cBl)))
  rw[hfac_inst] at hsum0
  set Q:=zhh 0 (zjn k UA (f cAh))*zhh s (zjn k LA (f cAl)) +
           zhh 0 (zjn k UB (f cBh))*zhh s (zjn k LB (f cBl))
  have hDpQ:zhh (zjz k) Q =
      zhh (zjz k) (zjn k UA (f cAh))*zhh (zjz k ^^^ s) (zjn k LA (f cAl)) +
      zhh (zjz k) (zjn k UB (f cBh))*zhh (zjz k ^^^ s) (zjn k LB (f cBl)):=by
    simp only[Q,map_add,map_mul]
    have hcomp_ring:∀ a b : Fin 4,∀ g : R3,zhh a (zhh b g)=zhh (a ^^^ b) g:=by
      intro a b g
      change mapDomain (D a) (mapDomain (D b) g)=_
      rw[mapDomain_comp'];congr 1;funext x;exact zjf a b x
    simp only[hcomp_ring]
    have hpx0:zjz k ^^^ (0:Fin 4)=zjz k:=by fin_cases k<;>decide
    rw[hpx0]
  rw[←hDpQ] at hsum0
  have hQ0:Q=0:=by
    by_contra hQne
    exact zei hQne (zcs (zjz k) hQne) hsum0
  have hadd_self:∀ x : R3,x+x=0:=fun x↦by
    have : x+x=(2:R3)*x:=by ring
    rw[this,zer,zero_mul]
  have heq:zhh 0 (zjn k UA (f cAh))*zhh s (zjn k LA (f cAl)) =
      zhh 0 (zjn k UB (f cBh))*zhh s (zjn k LB (f cBl)):=by
    have h1:=congrArg (· + zhh 0 (zjn k UB (f cBh))*zhh s (zjn k LB (f cBl))) hQ0
    dsimp only[Q] at h1
    rw[add_assoc,hadd_self,add_zero,zero_add] at h1
    exact h1
  exact heq
noncomputable def zh1 (f:Fin 4→R3) : Fin 4→R3:=fun i ↦
  let sh:Fin 4→(Fin 3→ℤ):=fun i↦if i=2∨i=3 then ![1,0,0] else 0
  mapDomain (fun x↦zg1 x+sh i) (f (Equiv.swap 2 3 i))
lemma zem (f:Fin 4→R3) (hf:zjs f) : zjs (zh1 f):=by
  let σ : Equiv.Perm (Fin 4):=Equiv.swap 2 3
  let sh:Fin 4→(Fin 3→ℤ):=fun i↦if i=2∨i=3 then ![1,0,0] else 0
  let rvec:Fin 4→(Fin 3→ℤ):=fun i↦if i=2∨i=3 then ![-1,0,0] else 0
  let qvec:Fin 4→(Fin 3→ℤ):=fun j↦if j=2∨j=3 then ![1,0,0] else 0
  have hT_D:∀ i : Fin 4,∀ x : Fin 3→ℤ,D i (zg1 x)=zg1 (D (σ i) x):=by
    intro i x;funext k
    fin_cases i<;>fin_cases k<;>simp (disch:=decide) [D,zg1,σ,swap_apply_def]
  have hsh:∀ i j : Fin 4,D i (sh (i ^^^ j))=rvec i+qvec j:=by
    intro i j;funext k
    fin_cases i<;>fin_cases j<;>fin_cases k<;>simp (disch:=decide) [D,sh,rvec,qvec]
  have hσxor : ∀ i j : Fin 4,σ (i ^^^ j)=σ i ^^^ σ j:=by decide
  refine ⟨?_,?_⟩
  · intro i y hy k
    have hmem:=mapDomain_support hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
    have h0:=hf.1 (σ i) x hx 0;have h1:=hf.1 (σ i) x hx 1;have h2:=hf.1 (σ i) x hx 2
    fin_cases i<;>fin_cases k <;>
      simp (disch:=decide) [zg1,σ,swap_apply_def,B] at h0 h1 h2 ⊢<;>omega
  · let Tring:R3 →+* R3:=AddMonoidAlgebra.mapDomainRingHom (ZMod 2) zg1
    let dR:Matrix (Fin 4) (Fin 4) R3:=Matrix.diagonal (fun i↦zS (rvec i) 1)
    let dQ:Matrix (Fin 4) (Fin 4) R3:=Matrix.diagonal (fun j↦zS (qvec j) 1)
    have hmat:M (zh1 f)=dR*((Tring.mapMatrix (M f)).submatrix σ σ)*dQ:=by
      apply Matrix.ext;intro i j
      simp only[M,Matrix.of_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.submatrix_apply,RingHom.mapMatrix_apply,Matrix.map_apply,dR,dQ,zh1]
      rw[mapDomain_comp']
      have hfn:(D i ∘ fun x↦zg1 x+sh (i ^^^ j)) =
          (fun y↦y+(rvec i+qvec j)) ∘ (zg1 ∘ D (σ i)):=by
        funext x;simp only[Function.comp_apply]
        change zh3 i (zg1 x+sh (i ^^^ j))=_
        rw[map_add];change D i (zg1 x)+D i (sh (i ^^^ j))=_;rw[hT_D,hsh]
      rw[hfn,←mapDomain_comp',zbt,←mapDomain_comp',hσxor]
      change mapDomain zg1 (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (rvec i+qvec j) 1 =
        zS (rvec i) 1 *
          mapDomain zg1 (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (qvec j) 1
      have hsp:zS (rvec i+qvec j) (1:ZMod 2) =
          zS (rvec i) 1*zS (qvec j) 1:=by
        simp[single_mul_single]
      rw[hsp];ring
    rw[hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
      Matrix.det_submatrix_equiv_self σ,←RingHom.map_det,hf.2,map_one,
      zee,zee,mul_one,single_mul_single,mul_one]
    have hsum:(∑ i : Fin 4,rvec i)+(∑ j : Fin 4,qvec j)=0:=by
      funext k;simp only[Pi.add_apply,Fin.sum_univ_four,Pi.zero_apply]
      fin_cases k<;>simp (disch:=decide) [rvec,qvec]
    rw[hsum];rfl
noncomputable def zhy (f:Fin 4→R3) : Fin 4→R3:=fun i ↦
  let sh:Fin 4→(Fin 3→ℤ):=fun i↦if i=1∨i=2 then ![0,0,1] else 0
  mapDomain (fun x↦zgu x+sh i) (f (Equiv.swap 1 2 i))
lemma zel (f:Fin 4→R3) (hf:zjs f) : zjs (zhy f):=by
  let σ : Equiv.Perm (Fin 4):=Equiv.swap 1 2
  let sh:Fin 4→(Fin 3→ℤ):=fun i↦if i=1∨i=2 then ![0,0,1] else 0
  let rvec:Fin 4→(Fin 3→ℤ):=fun i↦if i=1∨i=2 then ![0,0,-1] else 0
  let qvec:Fin 4→(Fin 3→ℤ):=fun j↦if j=1∨j=2 then ![0,0,1] else 0
  have hT_D:∀ i : Fin 4,∀ x : Fin 3→ℤ,D i (zgu x)=zgu (D (σ i) x):=by
    intro i x;funext k
    fin_cases i<;>fin_cases k<;>simp (disch:=decide) [D,zgu,σ,swap_apply_def]
  have hsh:∀ i j : Fin 4,D i (sh (i ^^^ j))=rvec i+qvec j:=by
    intro i j;funext k
    fin_cases i<;>fin_cases j<;>fin_cases k<;>simp (disch:=decide) [D,sh,rvec,qvec]
  have hσxor : ∀ i j : Fin 4,σ (i ^^^ j)=σ i ^^^ σ j:=by decide
  refine ⟨?_,?_⟩
  · intro i y hy k
    have hmem:=mapDomain_support hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hmem
    have h0:=hf.1 (σ i) x hx 0;have h1:=hf.1 (σ i) x hx 1;have h2:=hf.1 (σ i) x hx 2
    fin_cases i<;>fin_cases k <;>
      simp (disch:=decide) [zgu,σ,swap_apply_def,B] at h0 h1 h2 ⊢<;>omega
  · let Tring:R3 →+* R3:=AddMonoidAlgebra.mapDomainRingHom (ZMod 2) zgu
    let dR:Matrix (Fin 4) (Fin 4) R3:=Matrix.diagonal (fun i↦zS (rvec i) 1)
    let dQ:Matrix (Fin 4) (Fin 4) R3:=Matrix.diagonal (fun j↦zS (qvec j) 1)
    have hmat:M (zhy f)=dR*((Tring.mapMatrix (M f)).submatrix σ σ)*dQ:=by
      apply Matrix.ext;intro i j
      simp only[M,Matrix.of_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.submatrix_apply,RingHom.mapMatrix_apply,Matrix.map_apply,dR,dQ,zhy]
      rw[mapDomain_comp']
      have hfn:(D i ∘ fun x↦zgu x+sh (i ^^^ j)) =
          (fun y↦y+(rvec i+qvec j)) ∘ (zgu ∘ D (σ i)):=by
        funext x;simp only[Function.comp_apply]
        change zh3 i (zgu x+sh (i ^^^ j))=_
        rw[map_add];change D i (zgu x)+D i (sh (i ^^^ j))=_;rw[hT_D,hsh]
      rw[hfn,←mapDomain_comp',zbt,←mapDomain_comp',hσxor]
      change mapDomain zgu (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (rvec i+qvec j) 1 =
        zS (rvec i) 1 *
          mapDomain zgu (mapDomain (D (σ i)) (f (σ i ^^^ σ j))) *
          zS (qvec j) 1
      have hsp:zS (rvec i+qvec j) (1:ZMod 2) =
          zS (rvec i) 1*zS (qvec j) 1:=by
        simp[single_mul_single]
      rw[hsp];ring
    rw[hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
      Matrix.det_submatrix_equiv_self σ,←RingHom.map_det,hf.2,map_one,
      zee,zee,mul_one,single_mul_single,mul_one]
    have hsum:(∑ i : Fin 4,rvec i)+(∑ j : Fin 4,qvec j)=0:=by
      funext k;simp only[Pi.add_apply,Fin.sum_univ_four,Pi.zero_apply]
      fin_cases k<;>simp (disch:=decide) [rvec,qvec]
    rw[hsum];rfl
abbrev R18:=AddMonoidAlgebra (ZMod 2) (ℤ × ZMod 8)
lemma zd3 : (2:R18)=0:=by
  have h:(2:R18)=zS (0,0) (2:ZMod 2):=by
    rw[show (2:R18)=1+1 from one_add_one_eq_two.symm]
    change zS ((0:ℤ),(0:ZMod 8)) (1:ZMod 2) +
      zS ((0:ℤ),(0:ZMod 8)) (1:ZMod 2)=_
    rw[←single_add];rfl
  rw[h,show (2:ZMod 2)=0 by decide,zS0]
lemma zcb : (-1 : R18)=1:=by
  have hself:(1:R18)+1=0:=by rw[one_add_one_eq_two,zd3]
  exact eq_neg_of_add_eq_zero_left hself |>.symm
lemma za6 (σ : Equiv.Perm (Fin 4)) : ((Equiv.Perm.sign σ : ℤ) : R18)=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · rw[h];simp
  · rw[h];simp[zcb]
lemma zf0 (a:R18) : a+a=0:=by
  have : a+a=(2:R18)*a:=by ring
  rw[this,zd3,zero_mul]
def zfd (j:Fin 3) : (Fin 3→ℤ) →+ (ℤ × ZMod 8) where
  toFun x:=(x 0,(x j : ZMod 8))
  map_zero':=by simp
  map_add' x y:=by simp
noncomputable def zgl (j:Fin 3) : R3 →+* R18 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (zfd j)
def zgw (sx sy : Bool) : (ℤ × ZMod 8) →+ (ℤ × ZMod 8) where
  toFun p:=(if sx then p.1 else -p.1,if sy then p.2 else -p.2)
  map_zero':=by ext<;>simp
  map_add' p q:=by
    ext
    · cases sx<;>simp;ring
    · cases sy<;>simp;ring
noncomputable def zgk (sx sy : Bool) : R18 →+* R18 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (zgw sx sy)
noncomputable def M18 (j:Fin 3) (g:Fin 4→R18) : Matrix (Fin 4) (Fin 4) R18 :=
  Matrix.of (fun r c↦zgk (zi8 0 r) (zi8 j r) (g (r ^^^ c)))
lemma zfh (j:Fin 3) (r:Fin 4) (g:R3) :
    zgl j (zhh r g)=zgk (zi8 0 r) (zi8 j r) (zgl j g):=by
  change mapDomain (zfd j) (mapDomain (D r) g) =
    mapDomain (zgw (zi8 0 r) (zi8 j r))
      (mapDomain (zfd j) g)
  rw[mapDomain_comp',mapDomain_comp']
  congr 1;funext x
  simp only[Function.comp_apply,zfd,zgw,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  ext
  · exact zi1 0 r x
  · rw[zi1 j r x];split_ifs<;>simp
lemma zeo (j:Fin 3) (f:Fin 4→R3) (hf:zjs f) :
    (M18 j (fun c↦zgl j (f c))).det=1:=by
  have hmat:M18 j (fun c↦zgl j (f c))=(zgl j).mapMatrix (M f):=by
    apply Matrix.ext;intro r c
    simp only[M18,M,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    exact (zfh j r (f (r ^^^ c))).symm
  rw[hmat,←RingHom.map_det,hf.2,map_one]
lemma za8 (j:Fin 3) (g:Fin 4→R18) :
    (M18 j g).det=∑ σ : Equiv.Perm (Fin 4),∏ r : Fin 4,M18 j g r (σ r):=by
  rw[Matrix.det_apply]
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 4))) _ _ fun σ↦?_).symm
  simp only[Equiv.inv_apply,Units.smul_def,zsmul_eq_mul,za6,one_mul]
  exact Fintype.prod_equiv σ (fun r↦M18 j g r (σ r))
    (fun i↦(M18 j g) (σ⁻¹ i) i) fun r↦by simp
noncomputable def zjw (m:ZMod 8) : R18:=zS (0,m) 1
noncomputable def ziq : R1 →+* R18 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.inl ℤ (ZMod 8))
noncomputable def zib (j:Fin 3) (b:ℤ) (g:R3) : R1 :=
  g.coeff.sum (fun x r↦if ((x j - b) / 2) % 2=1 then zS (x 0) r else 0)
noncomputable def zhi (j:Fin 3) (b:ℤ) (g:R3) : ZMod 2 :=
  g.coeff.sum (fun x r↦if ((x j - b) / 2) % 2=1 then r else 0)
noncomputable def zjk (j:Fin 3) (f:Fin 4→R3) (c:Fin 4) : R18 :=
  ziq (zjc 0 (f c))*zjw (B c j : ZMod 8) +
  ziq (zib j (B c j) (f c))*(zjw (B c j : ZMod 8)+zjw ((B c j+2) : ZMod 8))
lemma zh7 (a b : ZMod 8) : zjw a*zjw b=zjw (a+b):=by
  simp[zjw,single_mul_single]
lemma zgm : ((1:R18)+zjw 4)*((1:R18)+zjw 4)=0:=by
  have h1:((1:R18)+zjw 4)*((1:R18)+zjw 4) =
      1+(zjw 4+zjw 4)+zjw 4*zjw 4:=by ring
  rw[h1,zf0,add_zero,zh7,show (4:ZMod 8)+4=0 by decide]
  exact zf0 1
lemma zip (sx sy : Bool) : zgk sx sy ((1:R18)+zjw 4)=1+zjw 4:=by
  rw[map_add,map_one]
  congr 1
  change mapDomain (zgw sx sy) (zS (0,4) 1)=_
  rw[mapDomain_single]
  congr 1
  ext
  · simp[zgw]
  · simp only[zgw,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    cases sy<;>decide
lemma zez (c:Fin 4) (j:Fin 3) : B c j=0∨B c j=1:=by
  revert c j;decide
lemma zc5 (y:ZMod 8) (hy:y.val % 2=0) :
    y=0∨y=2∨y=4∨y=6:=by
  revert y hy;decide
lemma zcz (y:ZMod 8) : ((-y).val : ℤ) % 2=(y.val : ℤ) % 2:=by
  revert y;decide
lemma zdk (j:Fin 3) (hj:j=1∨j=2) (σ : Equiv.Perm (Fin 4)) :
    (B (0 ^^^ σ 0) j+B (1 ^^^ σ 1) j+B (2 ^^^ σ 2) j+B (3 ^^^ σ 3) j) % 2=0:=by
  revert j hj σ;decide
lemma zd {G : Type*} (u:AddMonoidAlgebra (ZMod 2) G) :
    u=u.coeff.sum (fun p r↦zS p r):=by
  classical
  apply coeff_injective;ext p
  rw[Finsupp.sum,coeff_sum,finsetSum_apply]
  by_cases hp : p ∈ u.coeff.support
  · rw[Finset.sum_eq_single p
      (fun b _ hb↦by rw[coeff_single,single_eq_of_ne (Ne.symm hb)])
      (fun h↦(h hp).elim),coeff_single,single_eq_same]
  · rw[sum_eq_zero (fun b hb↦by
      rw[coeff_single,single_eq_of_ne (fun h↦hp (by rwa [h]))])]
    exact notMem_support_iff.mp hp
lemma zcw {u : R18} (heven:∀ p ∈ u.coeff.support,p.2.val % 2=0) :
    ((1:R18)+zjw 4)*(u+zgk true false u)=0:=by
  have hsingle:∀ (x:ℤ) (y:ZMod 8) (r:ZMod 2),y.val % 2=0 →
      ((1:R18)+zjw 4)*(zS (x,y) r +
        zgk true false (zS (x,y) r))=0:=by
    intro x y r hy
    change ((1:R18)+zjw 4)*(zS (x,y) r +
      mapDomain (zgw true false) (zS (x,y) r))=0
    rw[mapDomain_single]
    have hD:zgw true false (x,y)=(x,-y):=by simp[zgw]
    rw[hD]
    rcases zc5 y hy with rfl|rfl|rfl|rfl
    · rw[show -(0:ZMod 8)=0 by decide,zf0,mul_zero]
    · have : zS (x,(2:ZMod 8)) r+zS (x,-(2:ZMod 8)) r =
          zS (x,(2:ZMod 8)) r*((1:R18)+zjw 4):=by
        rw[mul_add,mul_one]
        congr 1
        simp only[zjw,single_mul_single,mul_one]
        congr 1;apply Prod.ext
        · exact (add_zero x).symm
        · exact (by decide : -(2:ZMod 8)=2+4)
      rw[this,←mul_assoc,mul_comm ((1:R18)+zjw 4),mul_assoc,zgm,mul_zero]
    · rw[show -(4:ZMod 8)=4 by decide,zf0,mul_zero]
    · have : zS (x,(6:ZMod 8)) r+zS (x,-(6:ZMod 8)) r =
          zS (x,(6:ZMod 8)) r*((1:R18)+zjw 4):=by
        rw[mul_add,mul_one]
        congr 1
        simp only[zjw,single_mul_single,mul_one]
        congr 1;apply Prod.ext
        · exact (add_zero x).symm
        · exact (by decide : -(6:ZMod 8)=6+4)
      rw[this,←mul_assoc,mul_comm ((1:R18)+zjw 4),mul_assoc,zgm,mul_zero]
  conv_lhs => rw[zd u]
  rw[Finsupp.sum,map_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  exact sum_eq_zero fun p hp↦hsingle p.1 p.2 (u.coeff p) (heven p hp)
lemma zbb (x0 y b : ℤ) (r:ZMod 2) (hpar:y % 2=b) (_hb:b=0∨b=1) :
    let s:=((y - b) / 2) % 2
    let t:=((y - b) / 4) % 2
    zS (x0,(y:ZMod 8)) r =
      zS (x0,(b:ZMod 8)) r +
      (if s=1 then zS (x0,(b:ZMod 8)) r +
        zS (x0,(b:ZMod 8)+2) r else 0) +
      ((1:R18)+zjw 4) *
        (if t=1 then zS (x0,((b+2*s : ℤ) : ZMod 8)) r else 0):=by
  intro s t
  have hx_mod8:(y:ZMod 8)=((b+2*s+4*t : ℤ) : ZMod 8):=by
    have hdiv:(y - (b+2*s+4*t)) % 8=0:=by omega
    have hdvd:(8:ℤ) ∣ (y - (b+2*s+4*t)):=Int.dvd_of_emod_eq_zero hdiv
    have h0:((y:ZMod 8) - ((b+2*s+4*t : ℤ) : ZMod 8))=0:=by
      rw[←Int.cast_sub];exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hdvd
    exact sub_eq_zero.mp h0
  rw[hx_mod8]
  rcases emod_two_eq_zero_or_one ((y - b) / 2) with hs|hs <;>
    rcases emod_two_eq_zero_or_one ((y - b) / 4) with ht|ht
  · simp only[s,t,hs,ht,show (0:ℤ)≠1 by decide,ite_false,mul_zero,add_zero]
  · simp only[s,t,hs,ht,show (0:ℤ)≠1 by decide,ite_false,ite_true,mul_zero,add_zero,
      add_mul,one_mul,zjw,single_mul_single,mul_one]
    have hcast:((b+4 : ℤ) : ZMod 8)=(4:ZMod 8)+(b:ZMod 8):=by push_cast;ring
    have hpair:((0:ℤ),(4:ZMod 8))+(x0,(b:ZMod 8))=(x0,(4:ZMod 8)+(b:ZMod 8)):=by
      apply Prod.ext<;>simp
    rw[hcast,hpair,←add_assoc,zf0,zero_add]
  · simp only[s,t,hs,ht,show (0:ℤ)≠1 by decide,ite_false,ite_true,mul_zero,add_zero]
    have hcast:((b+2*1 : ℤ) : ZMod 8)=(b:ZMod 8)+2:=by push_cast;ring
    rw[hcast,←add_assoc,zf0,zero_add]
  · simp only[s,t,hs,ht,ite_true,add_mul,one_mul,zjw,single_mul_single,
      mul_one]
    have hc1:((b+2 : ℤ) : ZMod 8)=(b:ZMod 8)+2:=by push_cast;ring
    have hc2:((b+2+4 : ℤ) : ZMod 8)=(4:ZMod 8)+((b:ZMod 8)+2):=by push_cast;ring
    have hpair:((0:ℤ),(4:ZMod 8))+(x0,(b:ZMod 8)+2)=(x0,(4:ZMod 8)+((b:ZMod 8)+2)):=by
      apply Prod.ext<;>simp
    rw[hc1,hc2,hpair]
    set u1:=zS (x0,(b:ZMod 8)) r
    set u2:=zS (x0,(b:ZMod 8)+2) r
    set u3:=zS (x0,(4:ZMod 8)+((b:ZMod 8)+2)) r
    have hring:u1+(u1+u2)+(u2+u3)=(u1+u1)+(u2+u2)+u3:=by ring
    rw[hring,zf0,zf0,zero_add,zero_add]
lemma zn (j:Fin 3) (f:Fin 4→R3) (hf:zjs f) :
    ∃ Δ : Fin 4→R18,
      (∀ c : Fin 4,∀ p ∈ (Δ c).coeff.support,(p.2.val : ℤ) % 2=B c j) ∧
      ∀ c : Fin 4,zgl j (f c)=zjk j f c+((1:R18)+zjw 4)*Δ c:=by
  let Δ : Fin 4→R18:=fun c ↦
    (f c).coeff.sum (fun x r ↦
      if ((x j - B c j) / 4) % 2=1 then
        zS (x 0,((B c j+2*(((x j - B c j) / 2) % 2) : ℤ) : ZMod 8)) r
      else 0)
  refine ⟨Δ,?_,?_⟩
  · intro c p hp
    have hmem_sum:∀ (S:Finset (Fin 3→ℤ)) (F:(Fin 3→ℤ)→R18),
        p ∈ (∑ x ∈ S,F x).coeff.support→∃ x ∈ S,p ∈ (F x).coeff.support:=by
      intro S F hpS
      induction S using Finset.induction_on with
      | empty => simp at hpS
      | insert a s ha ih =>
        rw[sum_insert ha] at hpS
        have hsub:(F a+∑ x ∈ s,F x).coeff.support ⊆ (F a).coeff.support ∪ (∑ x ∈ s,F x).coeff.support :=
          support_add
        rcases mem_union.mp (hsub hpS) with h1|h2
        · exact ⟨a,Finset.mem_insert_self a s,h1⟩
        · obtain ⟨x,hx,hpx⟩:=ih h2
          exact ⟨x,Finset.mem_insert_of_mem hx,hpx⟩
    obtain ⟨x,_,hpx⟩:=hmem_sum (f c).coeff.support _ hp
    dsimp only at hpx
    split_ifs at hpx with hcond
    · have hpeq:p=(x 0,((B c j+2*(((x j - B c j) / 2) % 2) : ℤ) : ZMod 8)):=by
        simpa using Finsupp.support_single_subset hpx
      rw[hpeq]
      set s:=((x j - B c j) / 2) % 2
      have hB:=zez c j
      have hs:s=0∨s=1:=emod_two_eq_zero_or_one _
      rcases hB with hB|hB<;>rcases hs with hs|hs
      · rw[hB,hs];dsimp only;decide
      · rw[hB,hs];dsimp only;decide
      · rw[hB,hs];dsimp only;decide
      · rw[hB,hs];dsimp only;decide
    · simp at hpx
  · intro c
    have hfc:=zd (f c)
    have hp1:zjc 0 (f c)=(f c).coeff.sum (fun x r↦zS (x 0) r):=by
      conv_lhs => rw[hfc]
      rw[Finsupp.sum,map_sum]
      apply sum_congr rfl;intro x _
      change mapDomain (zhk 0) (zS x _)=_
      rw[mapDomain_single];rfl
    conv_lhs => rw[hfc]
    dsimp only[zjk,zib,Δ]
    rw[hp1]
    simp only[Finsupp.sum,map_sum,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have hdec:=zbb (x 0) (x j) (B c j) ((f c).coeff x) (hf.1 c x hx j) (zez c j)
    dsimp only at hdec
    have hL:zgl j (zS x ((f c).coeff x)) =
        zS (x 0,(x j : ZMod 8)) ((f c).coeff x):=by
      change mapDomain (zfd j) (zS x _)=_
      rw[mapDomain_single];rfl
    have hR1:ziq (zS (x 0) ((f c).coeff x))*zjw (B c j : ZMod 8) =
        zS (x 0,(B c j : ZMod 8)) ((f c).coeff x):=by
      change mapDomain (AddMonoidHom.inl ℤ (ZMod 8)) (zS (x 0) _) *
        zS (0,(B c j : ZMod 8)) 1=_
      rw[mapDomain_single,single_mul_single];simp
    have hR2:ziq (if ((x j - B c j) / 2) % 2=1 then zS (x 0) ((f c).coeff x) else 0) *
        (zjw (B c j : ZMod 8)+zjw ((B c j : ZMod 8)+2)) =
        if ((x j - B c j) / 2) % 2=1 then
          zS (x 0,(B c j : ZMod 8)) ((f c).coeff x) +
          zS (x 0,(B c j : ZMod 8)+2) ((f c).coeff x) else 0:=by
      split_ifs
      · rw[mul_add,hR1];congr 1
        change mapDomain (AddMonoidHom.inl ℤ (ZMod 8)) (zS (x 0) _) *
          zS (0,(B c j : ZMod 8)+2) 1=_
        rw[mapDomain_single,single_mul_single];simp
      · simp
    rw[hL,hR1,hR2]
    exact hdec
lemma zde (j:Fin 3) (hj:j=1∨j=2) (σ : Equiv.Perm (Fin 4))
    (P:Fin 4→R18)
    (hP:∀ r : Fin 4,∀ p ∈ (P r).coeff.support,(p.2.val : ℤ) % 2=B (r ^^^ σ r) j) :
    ∀ p ∈ (∏ r : Fin 4,P r).coeff.support,p.2.val % 2=0:=by
  have hmul_par:∀ {u v : R18} {bu bv : ℤ},
      (∀ p ∈ u.coeff.support,(p.2.val : ℤ) % 2=bu) →
      (∀ p ∈ v.coeff.support,(p.2.val : ℤ) % 2=bv) →
      ∀ p ∈ (u*v).coeff.support,(p.2.val : ℤ) % 2=(bu+bv) % 2:=by
    intro u v bu bv hu hv p hp
    have hmem:=mem_support_iff.mp hp
    rw[coeff_mul,Finsupp.sum] at hmem
    obtain ⟨a,ha,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmem
    rw[Finsupp.sum] at hne1
    obtain ⟨b,hb,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
    split_ifs at hne2 with hab
    · subst hab
      have hua:=hu a ha;have hvb:=hv b hb
      have hval:((a.2+b.2).val : ℤ) % 2=((a.2.val : ℤ)+(b.2.val : ℤ)) % 2:=by
        rw[ZMod.val_add];omega
      change ((a.2+b.2).val : ℤ) % 2=(bu+bv) % 2
      rw[hval];omega
    · exact (hne2 rfl).elim
  rw[Fin.prod_univ_four]
  have h01:=hmul_par (hP 0) (hP 1)
  have h012:=hmul_par h01 (hP 2)
  have h0123:=hmul_par h012 (hP 3)
  have hsumB:=zdk j hj σ
  intro p hp
  have:=h0123 p hp
  omega
lemma zet (j:Fin 3) (hj:j=1∨j=2) (r:Fin 4) :
    zi8 j (1 ^^^ r)=!zi8 j r:=by
  revert j hj r;decide
lemma zb3 {M : Type*} [AddCommMonoid M]
    (inv:(Equiv.Perm (Fin 4) × Fin 4) ≃ (Equiv.Perm (Fin 4) × Fin 4))
    (hinv_snd:∀ p,(inv p).2=1 ^^^ p.2)
    (hinv_inv:∀ p,inv (inv p)=p)
    (T:Equiv.Perm (Fin 4) × Fin 4→M) :
    (∑ p : Equiv.Perm (Fin 4) × Fin 4,T p) =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Fin 4↦p.2=0∨p.2=2),
        (T p+T (inv p)):=by
  rw[←Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Equiv.Perm (Fin 4) × Fin 4↦p.2=0∨p.2=2)]
  rw[Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun p _↦inv p) ?_ ?_ ?_ ?_
  · intro ⟨σ,r0⟩ hr
    simp only[mem_filter,Finset.mem_univ,true_and] at hr ⊢
    rw[hinv_snd]
    fin_cases r0<;>simp at hr ⊢
  · intro a _ b _ hab;exact inv.injective hab
  · intro ⟨σ,r0⟩ hr
    refine ⟨inv (σ,r0),?_,hinv_inv (σ,r0)⟩
    simp only[mem_filter,Finset.mem_univ,true_and] at hr ⊢
    rw[hinv_snd]
    fin_cases r0<;>simp at hr ⊢
  · intro p _;rw[hinv_inv]
lemma zar (j:Fin 3) (hj:j=1∨j=2) (f:Fin 4→R3) (hf:zjs f) :
    (M18 j (zjk j f)).det=1:=by
  obtain ⟨Δ,hΔ_par,hΔ_eq⟩:=zn j f hf
  have hdet1:=zeo j f hf
  set ε : R18:=1+zjw 4
  have hft_par:∀ c : Fin 4,∀ p ∈ (zjk j f c).coeff.support,(p.2.val : ℤ) % 2=B c j:=by
    intro c p hp
    have hsub:=support_add hp
    rcases mem_union.mp hsub with h1|h2
    · have hmem:(ziq (zjc 0 (f c))*zjw (B c j : ZMod 8)).coeff p≠0 :=
        mem_support_iff.mp h1
      rw[coeff_mul,Finsupp.sum] at hmem
      obtain ⟨a,ha,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmem
      rw[Finsupp.sum] at hne1
      obtain ⟨b,hb,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
      split_ifs at hne2 with hab
      · subst hab
        have ha0:a.2=0:=by
          have:=mapDomain_support ha
          obtain ⟨z,_,hz⟩:=mem_image.mp this
          rw[←hz];rfl
        have hb0:b=(0,(B c j : ZMod 8)):=by
          have:=Finsupp.support_single_subset hb;simpa using this
        have hB:B c j=0∨B c j=1:=by fin_cases c<;>fin_cases j<;>decide
        change ((a.2+b.2).val : ℤ) % 2=B c j
        rw[ha0,zero_add,hb0]
        rcases hB with hB|hB
        · simp[hB]
        · simp[hB];decide
      · exact (hne2 rfl).elim
    · have hmem:(ziq (zib j (B c j) (f c)) *
          (zjw (B c j : ZMod 8)+zjw ((B c j : ZMod 8)+2))).coeff p≠0 :=
        mem_support_iff.mp h2
      rw[coeff_mul,Finsupp.sum] at hmem
      obtain ⟨a,ha,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmem
      rw[Finsupp.sum] at hne1
      obtain ⟨b,hb,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
      split_ifs at hne2 with hab
      · subst hab
        have ha0:a.2=0:=by
          have:=mapDomain_support ha
          obtain ⟨z,_,hz⟩:=mem_image.mp this
          rw[←hz];rfl
        have hb0:b=(0,(B c j : ZMod 8))∨b=(0,(B c j : ZMod 8)+2):=by
          rcases mem_union.mp (support_add hb) with hb1|hb2
          · left;simpa using Finsupp.support_single_subset hb1
          · right;simpa using Finsupp.support_single_subset hb2
        have hB:=zez c j
        change ((a.2+b.2).val : ℤ) % 2=B c j
        rw[ha0,zero_add]
        rcases hb0 with hb0|hb0<;>rw[hb0]<;>rcases hB with hB|hB<;>simp[hB]<;>decide
      · exact (hne2 rfl).elim
  have hD_par:∀ (sx sy : Bool) (u:R18) (b:ℤ),(b=0∨b=1) →
      (∀ p ∈ u.coeff.support,(p.2.val : ℤ) % 2=b) →
      ∀ p ∈ (zgk sx sy u).coeff.support,(p.2.val : ℤ) % 2=b:=by
    intro sx sy u b _ hu p hp
    obtain ⟨q,hq,rfl⟩:=mem_image.mp (mapDomain_support hp)
    have hqb:=hu q hq
    change ((if sy then q.2 else -q.2).val : ℤ) % 2=b
    cases sy
    · simp only[Bool.false_eq_true,ite_false]
      rw[zcz];exact hqb
    · simp only[ite_true];exact hqb
  have hEntry:∀ r c : Fin 4,M18 j (fun c↦zgl j (f c)) r c =
      M18 j (zjk j f) r c+ε*M18 j Δ r c:=by
    intro r c
    simp only[M18,Matrix.of_apply,hΔ_eq,map_add,map_mul]
    dsimp only[ε];rw[zip]
  have hProd_exp:∀ (a b : Fin 4→R18),
      (∏ r : Fin 4,(a r+ε*b r)) =
        (∏ r : Fin 4,a r)+ε*∑ r0 : Fin 4,b r0*∏ r ∈ Finset.univ.erase r0,a r:=by
    intro a b
    have h0:ε*ε=0:=zgm
    rw[Fin.prod_univ_four,Fin.prod_univ_four,Fin.sum_univ_four]
    have e0:(Finset.univ : Finset (Fin 4)).erase 0={1,2,3}:=by decide
    have e1:(Finset.univ : Finset (Fin 4)).erase 1={0,2,3}:=by decide
    have e2:(Finset.univ : Finset (Fin 4)).erase 2={0,1,3}:=by decide
    have e3:(Finset.univ : Finset (Fin 4)).erase 3={0,1,2}:=by decide
    rw[e0,e1,e2,e3]
    rw[Finset.prod_insert (by decide : (1:Fin 4) ∉ ({2,3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2:Fin 4) ∉ ({3} : Finset (Fin 4))),Finset.prod_singleton,
      Finset.prod_insert (by decide : (0:Fin 4) ∉ ({2,3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2:Fin 4) ∉ ({3} : Finset (Fin 4))),Finset.prod_singleton,
      Finset.prod_insert (by decide : (0:Fin 4) ∉ ({1,3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1:Fin 4) ∉ ({3} : Finset (Fin 4))),Finset.prod_singleton,
      Finset.prod_insert (by decide : (0:Fin 4) ∉ ({1,2} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1:Fin 4) ∉ ({2} : Finset (Fin 4))),Finset.prod_singleton]
    have hring:(a 0+ε*b 0)*(a 1+ε*b 1)*(a 2+ε*b 2)*(a 3+ε*b 3) =
        a 0*a 1*a 2*a 3 +
        ε*(b 0*(a 1*(a 2*a 3))+b 1*(a 0*(a 2*a 3)) +
             b 2*(a 0*(a 1*a 3))+b 3*(a 0*(a 1*a 2))) +
        (ε*ε)*(b 0*b 1*a 2*a 3+b 0*a 1*b 2*a 3+b 0*a 1*a 2*b 3 +
                   a 0*b 1*b 2*a 3+a 0*b 1*a 2*b 3+a 0*a 1*b 2*b 3 +
                   ε*(b 0*b 1*b 2*a 3+b 0*b 1*a 2*b 3 +
                        b 0*a 1*b 2*b 3+a 0*b 1*b 2*b 3) +
                   (ε*ε)*(b 0*b 1*b 2*b 3)):=by ring
    rw[hring,h0,zero_mul,add_zero]
  rw[za8] at hdet1
  have hsum_eq:(∑ σ : Equiv.Perm (Fin 4),∏ r : Fin 4,M18 j (fun c↦zgl j (f c)) r (σ r)) =
      (M18 j (zjk j f)).det +
      ε*∑ p : Equiv.Perm (Fin 4) × Fin 4,
        M18 j Δ p.2 (p.1 p.2)*∏ r ∈ Finset.univ.erase p.2,M18 j (zjk j f) r (p.1 r):=by
    rw[za8,Fintype.sum_prod_type,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl;intro σ _
    simp_rw[hEntry]
    exact hProd_exp (fun r↦M18 j (zjk j f) r (σ r)) (fun r↦M18 j Δ r (σ r))
  rw[hsum_eq] at hdet1
  have h11_all:∀ a : Fin 4,1 ^^^ (1 ^^^ a)=a:=by decide
  let conj1:Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 4) :=
    { toFun:=fun σ↦(zht 1).trans (σ.trans (zht 1))
      invFun:=fun σ↦(zht 1).trans (σ.trans (zht 1))
      left_inv:=fun σ↦by ext r;simp[zht,h11_all]
      right_inv:=fun σ↦by ext r;simp[zht,h11_all] }
  let inv:(Equiv.Perm (Fin 4) × Fin 4) ≃ (Equiv.Perm (Fin 4) × Fin 4) :=
    Equiv.prodCongr conj1 (zht 1)
  set T:(Equiv.Perm (Fin 4) × Fin 4)→R18:=fun p ↦
    M18 j Δ p.2 (p.1 p.2)*∏ r ∈ Finset.univ.erase p.2,M18 j (zjk j f) r (p.1 r)
  have hT_inv:∀ p : Equiv.Perm (Fin 4) × Fin 4,T (inv p)=zgk true false (T p):=by
    intro ⟨σ,r0⟩
    have hD18_comp:∀ sx sy : Bool,∀ u : R18,
        zgk true false (zgk sx sy u)=zgk sx (!sy) u:=by
      intro sx sy u
      change mapDomain (zgw true false)
        (mapDomain (zgw sx sy) u)=_
      rw[mapDomain_comp'];congr 1;funext x;ext
      · simp[zgw]
      · simp only[Function.comp_apply,zgw,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
        cases sy<;>simp
    have hisPos0:∀ r : Fin 4,zi8 0 (1 ^^^ r)=zi8 0 r:=by decide
    have hisPosj:∀ r : Fin 4,zi8 j (1 ^^^ r)=!zi8 j r:=fun r↦zet j hj r
    have hxor_inv1:∀ r c : Fin 4,(1 ^^^ r) ^^^ (1 ^^^ c)=r ^^^ c:=by decide
    have hM_shift:∀ (h:Fin 4→R18) (r:Fin 4),
        M18 j h (1 ^^^ r) (conj1 σ (1 ^^^ r))=zgk true false (M18 j h r (σ r)):=by
      intro h r
      simp only[M18,Matrix.of_apply,conj1,Equiv.coe_fn_mk,Equiv.trans_apply,zht]
      rw[h11_all r,hxor_inv1,hisPos0,hisPosj,hD18_comp]
    simp only[T,inv,Equiv.prodCongr_apply,Prod.map_apply,zht,Equiv.coe_fn_mk,map_mul,map_prod]
    rw[hM_shift Δ r0]
    congr 1
    refine Finset.prod_bij (fun r _↦1 ^^^ r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only[Finset.mem_erase,Finset.mem_univ,and_true] at hr ⊢
      intro heq;apply hr
      have:=congrArg (1 ^^^ ·) heq
      rw[h11_all] at this;exact this
    · intro a _ b _ hab
      have:=congrArg (1 ^^^ ·) hab;rwa [h11_all,h11_all] at this
    · intro b hb
      refine ⟨1 ^^^ b,?_,h11_all b⟩
      simp only[Finset.mem_erase,Finset.mem_univ,and_true] at hb ⊢
      intro heq;apply hb
      have:=congrArg (1 ^^^ ·) heq;rwa [h11_all,h11_all] at this
    · intro r _
      have:=hM_shift (zjk j f) (1 ^^^ r)
      rwa [h11_all] at this
  have hT_even:∀ p : Equiv.Perm (Fin 4) × Fin 4,∀ q ∈ (T p).coeff.support,q.2.val % 2=0:=by
    intro ⟨σ,r0⟩
    have hprod_eq:T (σ,r0)=∏ r : Fin 4,if r=r0 then M18 j Δ r (σ r) else M18 j (zjk j f) r (σ r):=by
      dsimp only[T]
      rw[←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0),if_pos rfl]
      congr 1;apply Finset.prod_congr rfl;intro r hr
      rw[if_neg (Finset.mem_erase.mp hr).1]
    rw[hprod_eq]
    apply zde j hj σ
    intro r
    have hB:=zez (r ^^^ σ r) j
    split_ifs
    · exact hD_par _ _ _ _ hB (hΔ_par _)
    · exact hD_par _ _ _ _ hB (hft_par _)
  have hsum_zero:ε*∑ p : Equiv.Perm (Fin 4) × Fin 4,T p=0:=by
    have hinv_inv:∀ p,inv (inv p)=p:=fun ⟨σ,r0⟩↦by
      apply Prod.ext
      · ext x;simp[inv,conj1,zht,h11_all]
      · exact h11_all r0
    rw[zb3 inv (fun _↦rfl) hinv_inv T,Finset.mul_sum]
    refine sum_eq_zero fun p _↦?_
    rw[hT_inv p]
    exact zcw (hT_even p)
  rw[hsum_zero,add_zero] at hdet1
  exact hdet1
noncomputable def zi7 (m:ZMod 8) (g:R18) : R1 :=
  g.coeff.sum (fun p r↦if p.2=m then zS p.1 r else 0)
lemma zft (m:ZMod 8) (g:R18) (x:ℤ) : (zi7 m g).coeff x=g.coeff (x,m):=by
  classical
  dsimp only[zi7]
  rw[Finsupp.sum,coeff_sum,finsetSum_apply]
  by_cases hmem : (x,m) ∈ g.coeff.support
  · rw[Finset.sum_eq_single (x,m)]
    · simp only[↓reduceIte,coeff_single,single_eq_same]
    · intro p _ hne
      split_ifs with hpm
      · rw[coeff_single,single_eq_of_ne]
        intro hx;exact hne (Prod.ext hx.symm hpm)
      · rfl
    · exact fun h↦(h hmem).elim
  · rw[sum_eq_zero]
    · exact (notMem_support_iff.mp hmem).symm
    · intro p hp
      split_ifs with hpm
      · rw[coeff_single,single_eq_of_ne]
        intro hx;exact hmem (by rw[hx,←hpm];exact hp)
      · rfl
lemma zg8 (m:ZMod 8) (a b : R18) : zi7 m (a+b)=zi7 m a+zi7 m b:=by
  apply coeff_injective;ext x
  rw[coeff_add,zA,zft,zft,zft,
    coeff_add,zA]
lemma zau {m : ZMod 8} (hm:m≠0) : zi7 m (1:R18)=0:=by
  apply coeff_injective;ext x
  rw[zft]
  change (zS ((0:ℤ),(0:ZMod 8)) (1:ZMod 2)).coeff (x,m)=0
  rw[coeff_single,single_eq_of_ne]
  intro h;exact hm (Prod.mk.inj h).2
lemma zan (m k : ZMod 8) (a:R1) :
    zi7 m (ziq a*zjw k)=if k=m then a else 0:=by
  apply coeff_injective;ext x
  have hprod:ziq a*zjw k =
      mapDomain (fun z : ℤ↦(z,k)) a:=by
    induction a using induction_linear with
    | zero => simp
    | add u v hu hv => rw[map_add,add_mul,hu,hv,mapDomain_add]
    | single z r =>
      change mapDomain (AddMonoidHom.inl ℤ (ZMod 8)) (zS z r) *
        zS (0,k) 1=mapDomain (fun z↦(z,k)) (zS z r)
      rw[mapDomain_single,mapDomain_single,
        single_mul_single]
      simp
  rw[hprod,zft]
  split_ifs with hkm
  · subst hkm
    change (Finsupp.mapDomain (fun z : ℤ↦(z,k)) a.coeff) (x,k)=a.coeff x
    exact Finsupp.mapDomain_apply (fun z1 z2 h↦congrArg Prod.fst h) a.coeff x
  · by_contra hne
    have hmem:(x,m) ∈ (mapDomain (fun z : ℤ↦(z,k)) a).coeff.support :=
      mem_support_iff.mpr hne
    obtain ⟨z,_,hz⟩:=mem_image.mp (mapDomain_support hmem)
    exact hkm (congrArg Prod.snd hz)
noncomputable def zj0 (m0:ZMod 8) (v0:R1) (m1:ZMod 8) (v1:R1) : R18 :=
  ziq v0*zjw m0+ziq v1*zjw m1
lemma zcu (m:Fin 4→Bool→ZMod 8) (v:Fin 4→Bool→R1) (t:ZMod 8) :
    zi7 t (zj0 (m 0 false) (v 0 false) (m 0 true) (v 0 true) *
              zj0 (m 1 false) (v 1 false) (m 1 true) (v 1 true) *
              zj0 (m 2 false) (v 2 false) (m 2 true) (v 2 true) *
              zj0 (m 3 false) (v 3 false) (m 3 true) (v 3 true)) =
      ∑ b0 : Bool,∑ b1 : Bool,∑ b2 : Bool,∑ b3 : Bool,
        if m 0 b0+m 1 b1+m 2 b2+m 3 b3=t then v 0 b0*v 1 b1*v 2 b2*v 3 b3 else 0:=by
  have hexp:∀ (i:Fin 4),zj0 (m i false) (v i false) (m i true) (v i true) =
      ∑ b : Bool,ziq (v i b)*zjw (m i b):=by
    intro i;simp[zj0,add_comm]
  rw[hexp 0,hexp 1,hexp 2,hexp 3]
  have h1:∀ (a b c d : Bool→R18),
      (∑ b0,a b0)*(∑ b1,b b1)*(∑ b2,c b2)*(∑ b3,d b3) =
      ∑ b0,∑ b1,∑ b2,∑ b3,a b0*b b1*c b2*d b3:=by
    intro a b c d;simp only[Fintype.sum_bool];ring
  have hsum:∀ (F:Bool→R18),zi7 t (∑ b : Bool,F b)=∑ b : Bool,zi7 t (F b):=fun F↦by
    simp only[Fintype.sum_bool,zg8]
  rw[h1];simp only[hsum]
  apply sum_congr rfl;intro b0 _
  apply sum_congr rfl;intro b1 _
  apply sum_congr rfl;intro b2 _
  apply sum_congr rfl;intro b3 _
  have hmul:(ziq (v 0 b0)*zjw (m 0 b0))*(ziq (v 1 b1)*zjw (m 1 b1)) *
      (ziq (v 2 b2)*zjw (m 2 b2))*(ziq (v 3 b3)*zjw (m 3 b3)) =
      ziq (v 0 b0*v 1 b1*v 2 b2*v 3 b3)*zjw (m 0 b0+m 1 b1+m 2 b2+m 3 b3):=by
    simp only[map_mul,←zh7];ring
  rw[hmul,zan]
lemma zbu (sx sy : Bool) (b:ℤ) (A C : R1) :
    zgk sx sy (ziq A*zjw (b:ZMod 8) +
      ziq C*(zjw (b:ZMod 8)+zjw ((b:ZMod 8)+2))) =
    zj0 (if sy then (b:ZMod 8) else -(b:ZMod 8)) (if sx then A+C else zjj (A+C))
         (if sy then (b:ZMod 8)+2 else -((b:ZMod 8)+2)) (if sx then C else zjj C):=by
  have hD_emb:∀ u : R1,zgk sx sy (ziq u)=ziq (if sx then u else zjj u):=by
    intro u
    induction u using induction_linear with
    | zero => split_ifs<;>simp
    | add x y hx hy =>
      rw[map_add,map_add,hx,hy];split_ifs<;>simp
    | single z r =>
      change mapDomain (zgw sx sy)
        (mapDomain (AddMonoidHom.inl ℤ (ZMod 8)) (zS z r))=_
      rw[mapDomain_single,mapDomain_single]
      cases sx
      · simp only[Bool.false_eq_true,ite_false]
        change zS (-z,_) r =
          mapDomain (AddMonoidHom.inl ℤ (ZMod 8))
            (mapDomain zhj (zS z r))
        rw[mapDomain_single,mapDomain_single]
        simp[zhj]
      · simp only[ite_true]
        change zS (z,_) r =
          mapDomain (AddMonoidHom.inl ℤ (ZMod 8)) (zS z r)
        rw[mapDomain_single]
        simp
  have hD_Y:∀ m : ZMod 8,zgk sx sy (zjw m)=zjw (if sy then m else -m):=by
    intro m
    change mapDomain (zgw sx sy) (zS (0,m) 1)=_
    rw[mapDomain_single]
    simp[zjw,zgw]
  have hre:ziq A*zjw (b:ZMod 8) +
      ziq C*(zjw (b:ZMod 8)+zjw ((b:ZMod 8)+2)) =
      ziq (A+C)*zjw (b:ZMod 8)+ziq C*zjw ((b:ZMod 8)+2):=by
    rw[map_add];ring
  rw[hre,map_add,map_mul,map_mul,hD_emb,hD_emb,hD_Y,hD_Y]
  rfl
lemma zek {R : Type*} [CommRing R] (h2:(2:R)=0) (A:Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0*A 1 1*A 2 2*A 3 3+A 0 0*A 1 1*A 2 3*A 3 2 +
      A 0 0*A 1 2*A 2 1*A 3 3+A 0 0*A 1 2*A 2 3*A 3 1 +
      A 0 0*A 1 3*A 2 1*A 3 2+A 0 0*A 1 3*A 2 2*A 3 1 +
      A 0 1*A 1 0*A 2 2*A 3 3+A 0 1*A 1 0*A 2 3*A 3 2 +
      A 0 1*A 1 2*A 2 0*A 3 3+A 0 1*A 1 2*A 2 3*A 3 0 +
      A 0 1*A 1 3*A 2 0*A 3 2+A 0 1*A 1 3*A 2 2*A 3 0 +
      A 0 2*A 1 0*A 2 1*A 3 3+A 0 2*A 1 0*A 2 3*A 3 1 +
      A 0 2*A 1 1*A 2 0*A 3 3+A 0 2*A 1 1*A 2 3*A 3 0 +
      A 0 2*A 1 3*A 2 0*A 3 1+A 0 2*A 1 3*A 2 1*A 3 0 +
      A 0 3*A 1 0*A 2 1*A 3 2+A 0 3*A 1 0*A 2 2*A 3 1 +
      A 0 3*A 1 1*A 2 0*A 3 2+A 0 3*A 1 1*A 2 2*A 3 0 +
      A 0 3*A 1 2*A 2 0*A 3 1+A 0 3*A 1 2*A 2 1*A 3 0:=by
  have hneg:∀ x : R,-x=x:=fun x↦by
    have h:x+x=0:=by calc x+x=2*x:=by ring
      _=0:=by rw[h2,zero_mul]
    exact eq_neg_of_add_eq_zero_left h |>.symm
  rw[Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only[Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove_zero,
    Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,one_mul,
    show (-1 : R)=1 from by rw[hneg 1],one_pow,
    sub_eq_add_neg,hneg]
  have s10:(1:Fin 4).succAbove 0=0:=by decide
  have s11:(1:Fin 4).succAbove 1=2:=by decide
  have s12:(1:Fin 4).succAbove 2=3:=by decide
  have s20:(2:Fin 4).succAbove 0=0:=by decide
  have s21:(2:Fin 4).succAbove 1=1:=by decide
  have s22:(2:Fin 4).succAbove 2=3:=by decide
  have s30:(3:Fin 4).succAbove 0=0:=by decide
  have s31:(3:Fin 4).succAbove 1=1:=by decide
  have s32:(3:Fin 4).succAbove 2=2:=by decide
  have f0:(0:Fin 3).succ=1:=by decide
  have f1:(1:Fin 3).succ=2:=by decide
  have f2:(2:Fin 3).succ=3:=by decide
  simp only[s10,s11,s12,s20,s21,s22,s30,s31,s32,f0,f1,f2]
  ring
def mY (isZ:Bool) (r c : Fin 4) (b:Bool) : ZMod 8 :=
  let b0:ZMod 8:=if (r ^^^ c)=0∨(r ^^^ c)=1 then 0 else 1
  let e:ZMod 8:=if b then b0+2 else b0
  if (if isZ then zi8 2 r else zi8 1 r) then e else -e
def zjv (isZ:Bool) (c0 c1 c2 c3 : Fin 4) (b0 b1 b2 b3 : Bool) : Bool :=
  decide (mY isZ 0 c0 b0+mY isZ 1 c1 b1+mY isZ 2 c2 b2+mY isZ 3 c3 b3=2)
def zje {R : Type*} [CommRing R] (isZ:Bool) (v:Fin 4→Fin 4→Bool→R)
    (c0 c1 c2 c3 : Fin 4) : R :=
  ∑ b0 : Bool,∑ b1 : Bool,∑ b2 : Bool,∑ b3 : Bool,
    if zjv isZ c0 c1 c2 c3 b0 b1 b2 b3 then v 0 c0 b0*v 1 c1 b1*v 2 c2 b2*v 3 c3 b3 else 0
abbrev zi9:=Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool
def zjh {R : Type*} [CommRing R] (v:Fin 4→Fin 4→Bool→R) (t:zi9) : R :=
  v 0 t.1 t.2.2.2.2.1*v 1 t.2.1 t.2.2.2.2.2.1 *
  v 2 t.2.2.1 t.2.2.2.2.2.2.1*v 3 t.2.2.2.1 t.2.2.2.2.2.2.2
def zhm (t:zi9) : Bool :=
  zjv false t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2
def zii : List (Bool × Bool × Bool × Bool) :=
  [(true,true,true,true),(true,true,true,false),(true,true,false,true),(true,true,false,false),
   (true,false,true,true),(true,false,true,false),(true,false,false,true),(true,false,false,false),
   (false,true,true,true),(false,true,true,false),(false,true,false,true),(false,true,false,false),
   (false,false,true,true),(false,false,true,false),(false,false,false,true),(false,false,false,false)]
def zh0 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1)]
def zhw : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0)]
def zhx : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0)]
def zhr : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
def zha (p:Fin 4 × Fin 4 × Fin 4 × Fin 4) : List zi9 :=
  (zii.map fun b↦(p.1,p.2.1,p.2.2.1,p.2.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2)).filter zhm
lemma zak {α R : Type*} [AddCommMonoid R] (l:List α) (p:α→Bool) (f:α→R) :
    (l.map (fun a↦if p a then f a else 0)).sum=((l.filter p).map f).sum:=by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only[map_cons,List.sum_cons,List.filter_cons]
    cases p a<;>simp[ih]
lemma zax {R : Type*} [CommRing R] (v:Fin 4→Fin 4→Bool→R)
    (p:Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    zje false v p.1 p.2.1 p.2.2.1 p.2.2.2=((zha p).map (zjh v)).sum:=by
  dsimp only[zha]
  rw[←zak]
  simp only[zje,Fintype.sum_bool,zii,map_cons,map_nil,List.sum_cons,List.sum_nil,
    zhm,zjh,add_zero,add_assoc]
  rfl
def zjm : List Nat→List Nat→Bool
  | [],[] => false
  | [],_ :: _ => true
  | _ :: _,[] => false
  | a :: as,b :: bs => if a < b then true else if a == b then zjm as bs else false
def zhf (x:Nat) : List Nat→List Nat
  | [] => [x]
  | h :: t => if x≤ h then x :: h :: t else h :: zhf x t
def zja : List Nat→List Nat→List Nat
  | [],m2 => m2
  | h :: t,m2 => zhf h (zja t m2)
def zit {R : Type*} [CommRing R] (env:Nat→R) : List Nat→R
  | [] => 1
  | i :: is => env i*zit env is
lemma zcn {R : Type*} [CommRing R] (env:Nat→R) (x:Nat) (m:List Nat) :
    zit env (zhf x m)=env x*zit env m:=by
  induction m with
  | nil => simp[zhf,zit]
  | cons h t ih =>
    dsimp only[zhf];split_ifs
    · rfl
    · simp only[zit,ih];ring
lemma zep {R : Type*} [CommRing R] (env:Nat→R) (m1 m2 : List Nat) :
    zit env (zja m1 m2)=zit env m1*zit env m2:=by
  induction m1 with
  | nil => simp[zja,zit]
  | cons h t ih =>
    simp only[zja,zit,zcn,ih];ring
abbrev zjr:=List (List Nat)
def zg4 (m:List Nat) : zjr→ zjr
  | [] => [m]
  | h :: t => if m == h then t else if zjm m h then m :: h :: t else h :: zg4 m t
def zif {R : Type*} [CommRing R] (env:Nat→R) : zjr→R
  | [] => 0
  | m :: ms => zit env m+zif env ms
lemma zbr {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (m:List Nat) (p:zjr) :
    zif env (zg4 m p)=zit env m+zif env p:=by
  induction p with
  | nil => simp[zg4,zif]
  | cons h t ih =>
    dsimp only[zg4];split_ifs with h1 h2
    · have hm:m=h:=beq_iff_eq.mp h1
      subst hm;simp only[zif];rw[←add_assoc,hself,zero_add]
    · rfl
    · simp only[zif,ih];ring
def zir : zjr→ zjr→ zjr
  | [],q => q
  | h :: t,q => zg4 h (zir t q)
lemma zdh {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (p q : zjr) :
    zif env (zir p q)=zif env p+zif env q:=by
  induction p with
  | nil => simp[zir,zif]
  | cons h t ih =>
    simp only[zir,zif,zbr hself,ih];ring
def zi6 : List Nat→Nat
  | [] => 0
  | a :: _ => a+1
abbrev zjd:=List (Nat × zjr)
def zhc {R : Type*} [CommRing R] (env:Nat→R) : zjd→R
  | [] => 0
  | (_,b) :: t => zif env b+zhc env t
def zgi (m:List Nat) (p:zjd) : zjd :=
  let k:=zi6 m
  let rec go : zjd→ zjd
    | [] => [(k,[m])]
    | (k',b) :: t =>
      if k == k' then
        let b':=zg4 m b
        if b'.isEmpty then t else (k',b') :: t
      else if k < k' then (k,[m]) :: (k',b) :: t
      else (k',b) :: go t
  go p
lemma zaj {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (m:List Nat) (p:zjd) :
    zhc env (zgi m p)=zit env m+zhc env p:=by
  dsimp only[zgi]
  induction p with
  | nil => simp[zgi.go,zhc,zif]
  | cons hd tl ih =>
    rcases hd with ⟨k',b⟩
    dsimp only[zgi.go]
    split_ifs with h1 h2 h3
    · have hnil:zg4 m b=[]:=List.isEmpty_iff.mp h2
      have h0:zit env m+zif env b=0:=by
        rw[←zbr hself,hnil];rfl
      simp only[zhc]
      rw[←add_assoc,h0,zero_add]
    · simp only[zhc,zbr hself];ring
    · simp only[zhc,zif];ring
    · simp only[zhc,ih];ring
def zeu (k:Nat) (b:zjr) : zjd→ zjd
  | [] => if b.isEmpty then [] else [(k,b)]
  | (k',b') :: t =>
    if k == k' then
      let b'':=zir b b'
      if b''.isEmpty then t else (k',b'') :: t
    else if k < k' then (if b.isEmpty then (k',b') :: t else (k,b) :: (k',b') :: t)
    else (k',b') :: zeu k b t
lemma zt {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (k:Nat) (b:zjr) (q:zjd) :
    zhc env (zeu k b q)=zif env b+zhc env q:=by
  induction q with
  | nil =>
    dsimp only[zeu];split_ifs with h
    · have hb:b=[]:=List.isEmpty_iff.mp h
      subst hb;simp[zhc,zif]
    · simp[zhc]
  | cons hd tl ih =>
    rcases hd with ⟨k',b'⟩
    dsimp only[zeu]
    split_ifs with h1 h2 h3 h4
    · have hnil:zir b b'=[]:=List.isEmpty_iff.mp h2
      have h0:zif env b+zif env b'=0:=by
        rw[←zdh hself,hnil];rfl
      simp only[zhc];rw[←add_assoc,h0,zero_add]
    · simp only[zhc,zdh hself];ring
    · have hb:b=[]:=List.isEmpty_iff.mp h4
      subst hb;simp[zhc,zif]
    · simp only[zhc]
    · simp only[zhc,ih];ring
def zhs : zjd→ zjd→ zjd
  | [],q => q
  | (k,b) :: t,q => zeu k b (zhs t q)
lemma zb9 {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (p q : zjd) :
    zhc env (zhs p q)=zhc env p+zhc env q:=by
  induction p with
  | nil => simp[zhs,zhc]
  | cons hd tl ih =>
    rcases hd with ⟨k,b⟩
    simp only[zhs,zt hself,zhc,ih];ring
def zdo (m:List Nat) : zjr→ zjd
  | [] => []
  | m' :: t => zgi (zja m m') (zdo m t)
lemma zp {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (m:List Nat) (b:zjr) :
    zhc env (zdo m b)=zit env m*zif env b:=by
  induction b with
  | nil => simp[zdo,zhc,zif]
  | cons h t ih =>
    simp only[zdo,zaj hself,zep,zif,ih];ring
def zgd (m:List Nat) : zjd→ zjd
  | [] => []
  | (_,b) :: t => zhs (zdo m b) (zgd m t)
lemma zao {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (m:List Nat) (q:zjd) :
    zhc env (zgd m q)=zit env m*zhc env q:=by
  induction q with
  | nil => simp[zgd,zhc]
  | cons hd tl ih =>
    rcases hd with ⟨k,b⟩
    simp only[zgd,zb9 hself,zp hself,zhc,ih];ring
def zfx : zjr→ zjd→ zjd
  | [],_ => []
  | m :: t,q => zhs (zgd m q) (zfx t q)
lemma zac {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (b:zjr) (q:zjd) :
    zhc env (zfx b q)=zif env b*zhc env q:=by
  induction b with
  | nil => simp[zfx,zhc,zif]
  | cons h t ih =>
    simp only[zfx,zb9 hself,zao hself,zif,ih];ring
def zid : zjd→ zjd→ zjd
  | [],_ => []
  | (_,b) :: t,q => zhs (zfx b q) (zid t q)
lemma zb2 {R : Type*} [CommRing R] (hself:∀ x : R,x+x=0)
    (env:Nat→R) (p q : zjd) :
    zhc env (zid p q)=zhc env p*zhc env q:=by
  induction p with
  | nil => simp[zid,zhc]
  | cons hd tl ih =>
    rcases hd with ⟨k,b⟩
    simp only[zid,zb9 hself,zac hself,zhc,ih];ring
def zjl (i:Nat) : zjd:=[(i+1,[[i]])]
def zjp : zjd:=[(0,[[]])]
def bpV (r c : Fin 4) (b:Bool) : zjd :=
  let i:Nat:=(r ^^^ c).val
  let aIdx:Nat:=if zi8 0 r then i else i+4
  let cIdx:Nat:=if zi8 0 r then i+8 else i+12
  if b then zjl cIdx else zhs (zjl aIdx) (zjl cIdx)
def zga (t:zi9) : zjd :=
  zid (zid (zid (bpV 0 t.1 t.2.2.2.2.1) (bpV 1 t.2.1 t.2.2.2.2.2.1))
    (bpV 2 t.2.2.1 t.2.2.2.2.2.2.1)) (bpV 3 t.2.2.2.1 t.2.2.2.2.2.2.2)
def zgb : List zi9→ zjd
  | [] => []
  | t :: tl => zhs (zga t) (zgb tl)
def zg5 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)→ zjd
  | [] => []
  | p :: ps => zhs (zgb (zha p)) (zg5 ps)
def ziw : zjd :=
  zhs (zhs (zg5 zh0) (zg5 zhw))
           (zhs (zg5 zhx) (zg5 zhr))
def ziu : zjd :=
  let A0:=zjl 0;let A1:=zjl 1;let A2:=zjl 2;let A3:=zjl 3
  let a0:=zjl 4;let a1:=zjl 5;let a2:=zjl 6;let a3:=zjl 7
  let C0:=zjl 8;let C1:=zjl 9;let C2:=zjl 10;let C3:=zjl 11
  let c0:=zjl 12;let c1:=zjl 13;let c2:=zjl 14;let c3:=zjl 15
  let t1:=zid (zhs (zid A0 a2) (zid A1 a3)) (zhs (zid A2 a0) (zid A3 a1))
  let t2:=zhs (zhs (zhs (zhs (zhs (zhs (zhs
    (zid C0 a0) (zid c0 A0)) (zid C1 a1)) (zid c1 A1))
    (zid C2 a2)) (zid c2 A2)) (zid C3 a3)) (zid c3 A3)
  let s1:=zhs (zid (zhs C0 C1) (zhs a0 a1)) (zid (zhs c0 c1) (zhs A0 A1))
  let s2:=zhs (zid (zhs C2 C3) (zhs a2 a3)) (zid (zhs c2 c3) (zhs A2 A3))
  zhs (zhs (zhs t1 t2) (zid s1 s1)) (zid s2 s2)
def zia : zjd :=
  let A0:=zjl 0;let A1:=zjl 1;let A2:=zjl 2;let A3:=zjl 3
  let a0:=zjl 4;let a1:=zjl 5;let a2:=zjl 6;let a3:=zjl 7
  let C0:=zjl 8;let C1:=zjl 9;let C2:=zjl 10;let C3:=zjl 11
  let c0:=zjl 12;let c1:=zjl 13;let c2:=zjl 14;let c3:=zjl 15
  let pE:=zhs (zhs (zhs (zhs (zid A0 a0) (zid A1 a1)) (zid A2 a2)) (zid A3 a3)) zjp
  let pO:=zhs (zhs (zhs (zid A0 a1) (zid A1 a0)) (zid A2 a3)) (zid A3 a2)
  let qE:=zhs (zhs (zhs (zhs (zhs (zhs (zhs
    (zid C0 a0) (zid C1 a1)) (zid C2 a2)) (zid C3 a3))
    (zid c0 A0)) (zid c1 A1)) (zid c2 A2)) (zid c3 A3)
  let qO:=zhs (zhs (zhs (zhs (zhs (zhs (zhs
    (zid C0 a1) (zid C1 a0)) (zid C2 a3)) (zid C3 a2))
    (zid c0 A1)) (zid c1 A0)) (zid c2 A3)) (zid c3 A2)
  zhs (zid qE pE) (zid qO pO)
lemma zu : zhs (zhs ziw ziu) zia=[]:=by decide
lemma zcm {R : Type*} [CommRing R] (h2:(2:R)=0)
    (A0 A1 A2 A3 a0 a1 a2 a3 C0 C1 C2 C3 c0 c1 c2 c3 : R)
    (hE:A0*a0+A1*a1+A2*a2+A3*a3=1)
    (hO:A0*a1+A1*a0+A2*a3+A3*a2=0) :
    let v:Fin 4→Fin 4→Bool→R:=fun r c b ↦
      let i:=r ^^^ c
      let Av:R:=if zi8 0 r then ![A0,A1,A2,A3] i else ![a0,a1,a2,a3] i
      let Cv:R:=if zi8 0 r then ![C0,C1,C2,C3] i else ![c0,c1,c2,c3] i
      if b then Cv else Av+Cv
    let T:=zje false v
    (T 0 1 2 3+T 0 1 3 2+T 0 2 1 3+T 0 2 3 1+T 0 3 1 2+T 0 3 2 1 +
     T 1 0 2 3+T 1 0 3 2+T 1 2 0 3+T 1 2 3 0+T 1 3 0 2+T 1 3 2 0 +
     T 2 0 1 3+T 2 0 3 1+T 2 1 0 3+T 2 1 3 0+T 2 3 0 1+T 2 3 1 0 +
     T 3 0 1 2+T 3 0 2 1+T 3 1 0 2+T 3 1 2 0+T 3 2 0 1+T 3 2 1 0) =
    (A0*a2+A1*a3)*(A2*a0+A3*a1) +
    (C0*a0+c0*A0+C1*a1+c1*A1+C2*a2+c2*A2+C3*a3+c3*A3) +
    ((C0+C1)*(a0+a1)+(c0+c1)*(A0+A1)) ^ 2 +
    ((C2+C3)*(a2+a3)+(c2+c3)*(A2+A3)) ^ 2:=by
  intro v T
  have hself:∀ x : R,x+x=0:=fun x↦by
    calc x+x=2*x:=by ring
      _=0:=by rw[h2,zero_mul]
  have hdiff:∀ (x y : R),x=y↔x+y=0:=fun x y ↦
    ⟨fun h↦by rw[h,hself],fun h↦by
      have h1:=congrArg (· + y) h
      rw[add_assoc,hself,add_zero,zero_add] at h1;exact h1⟩
  rw[hdiff]
  let env:Nat→R:=fun
    | 0 => A0|1 => A1|2 => A2|3 => A3
    | 4 => a0|5 => a1|6 => a2|7 => a3
    | 8 => C0|9 => C1|10 => C2|11 => C3
    | 12 => c0|13 => c1|14 => c2|15 => c3|_ => 0
  have hevVar:∀ i : Nat,zhc env (zjl i)=env i:=fun i↦by
    simp[zjl,zhc,zif,zit]
  have hevOne:zhc env zjp=1:=by simp[zjp,zhc,zif,zit]
  have hevV:∀ r c b,zhc env (bpV r c b)=v r c b:=by
    intro r c b
    dsimp only[bpV,v]
    have hAv:env (if zi8 0 r then (r ^^^ c).val else (r ^^^ c).val+4) =
        if zi8 0 r then ![A0,A1,A2,A3] (r ^^^ c) else ![a0,a1,a2,a3] (r ^^^ c):=by
      generalize r ^^^ c=i
      cases zi8 0 r<;>fin_cases i<;>rfl
    have hCv:env (if zi8 0 r then (r ^^^ c).val+8 else (r ^^^ c).val+12) =
        if zi8 0 r then ![C0,C1,C2,C3] (r ^^^ c) else ![c0,c1,c2,c3] (r ^^^ c):=by
      generalize r ^^^ c=i
      cases zi8 0 r<;>fin_cases i<;>rfl
    cases b
    · simp only[Bool.false_eq_true,ite_false,zb9 hself,hevVar,hAv,hCv]
    · simp only[ite_true,hevVar,hCv]
  have hevT:∀ t : zi9,zhc env (zga t)=zjh v t:=fun t↦by
    simp only[zga,zjh,zb2 hself,hevV]
  have hevSumT:∀ (l:List zi9),zhc env (zgb l)=(l.map (zjh v)).sum:=by
    intro l;induction l with
    | nil => rfl
    | cons t tl ih => simp only[zgb,map_cons,List.sum_cons,zb9 hself,hevT,ih]
  have hevSumP:∀ (ps:List (Fin 4 × Fin 4 × Fin 4 × Fin 4)),
      zhc env (zg5 ps)=(ps.map fun p↦zje false v p.1 p.2.1 p.2.2.1 p.2.2.2).sum:=by
    intro ps;induction ps with
    | nil => rfl
    | cons p tl ih =>
      simp only[zg5,map_cons,List.sum_cons,zb9 hself,hevSumT,ih,
        zax]
  have hevLHS:zhc env ziw =
      (T 0 1 2 3+T 0 1 3 2+T 0 2 1 3+T 0 2 3 1+T 0 3 1 2+T 0 3 2 1 +
       T 1 0 2 3+T 1 0 3 2+T 1 2 0 3+T 1 2 3 0+T 1 3 0 2+T 1 3 2 0 +
       T 2 0 1 3+T 2 0 3 1+T 2 1 0 3+T 2 1 3 0+T 2 3 0 1+T 2 3 1 0 +
       T 3 0 1 2+T 3 0 2 1+T 3 1 0 2+T 3 1 2 0+T 3 2 0 1+T 3 2 1 0):=by
    dsimp only[ziw]
    simp only[zb9 hself,hevSumP,zh0,zhw,zhx,zhr,
      map_cons,map_nil,List.sum_cons,List.sum_nil,T]
    ring
  have hevRHS:zhc env ziu =
      (A0*a2+A1*a3)*(A2*a0+A3*a1) +
      (C0*a0+c0*A0+C1*a1+c1*A1+C2*a2+c2*A2+C3*a3+c3*A3) +
      ((C0+C1)*(a0+a1)+(c0+c1)*(A0+A1)) ^ 2 +
      ((C2+C3)*(a2+a3)+(c2+c3)*(A2+A3)) ^ 2:=by
    simp only[ziu,zb9 hself,zb2 hself,hevVar,env,pow_two]
  have hevZero:zhc env zia=0:=by
    simp only[zia,zb9 hself,zb2 hself,hevVar,hevOne,env]
    have hE0:A0*a0+A1*a1+A2*a2+A3*a3+1=0:=by rw[hE,hself]
    rw[hE0,hO,mul_zero,mul_zero,add_zero]
  have hnil:=congrArg (zhc env) zu
  simp only[zb9 hself,hevLHS,hevRHS,hevZero,add_zero,zhc] at hnil
  exact hnil
lemma zav (f:Fin 4→R3) (hf:zjs f) :
    let A0:=zjc 0 (f 0);let A1:=zjc 0 (f 1)
    let A2:=zjc 0 (f 2);let A3:=zjc 0 (f 3)
    A0*zjj A0+A1*zjj A1+A2*zjj A2+A3*zjj A3=1 ∧
    A0*zjj A1+A1*zjj A0+A2*zjj A3+A3*zjj A2=0:=by
  intro A0 A1 A2 A3
  have hnorm:=zbl 0 f hf.2
  dsimp only at hnorm
  have hp:∀ c : Fin 4,∀ x ∈ (zjc 0 (f c)).coeff.support,x % 2=B c 0:=by
    intro c x hx
    obtain ⟨v,hv,rfl⟩:=mem_image.mp (mapDomain_support hx)
    exact hf.1 c v hv 0
  have hpc:∀ c : Fin 4,∀ x ∈ (zjj (zjc 0 (f c))).coeff.support,x % 2=B c 0:=by
    intro c x hx
    obtain ⟨v,hv,rfl⟩:=mem_image.mp (mapDomain_support hx)
    have:=hp c v hv
    change (-v) % 2=B c 0;omega
  have hmul_p:∀ {u v : R1} {bu bv : ℤ},
      (∀ x ∈ u.coeff.support,x % 2=bu)→(∀ x ∈ v.coeff.support,x % 2=bv) →
      ∀ x ∈ (u*v).coeff.support,x % 2=(bu+bv) % 2:=by
    intro u v bu bv hu hv x hx
    have hmem:=mem_support_iff.mp hx
    rw[coeff_mul,Finsupp.sum] at hmem
    obtain ⟨a,ha,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmem
    rw[Finsupp.sum] at hne1
    obtain ⟨b,hb,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
    split_ifs at hne2 with hab
    · subst hab;have:=hu a ha;have:=hv b hb;omega
    · exact (hne2 rfl).elim
  have hadd_p:∀ {u v : R1} {b : ℤ},
      (∀ x ∈ u.coeff.support,x % 2=b)→(∀ x ∈ v.coeff.support,x % 2=b) →
      ∀ x ∈ (u+v).coeff.support,x % 2=b:=by
    intro u v b hu hv x hx
    rcases mem_union.mp (support_add hx) with h1|h2
    · exact hu x h1
    · exact hv x h2
  set E:=A0*zjj A0+A1*zjj A1+A2*zjj A2+A3*zjj A3
  set O:=A0*zjj A1+A1*zjj A0+A2*zjj A3+A3*zjj A2
  have hE_par:∀ x ∈ E.coeff.support,x % 2=0:=by
    have p0:=hmul_p (hp 0) (hpc 0)
    have p1:=hmul_p (hp 1) (hpc 1)
    have p2:=hmul_p (hp 2) (hpc 2)
    have p3:=hmul_p (hp 3) (hpc 3)
    simp only[show B 0 0=0 by decide,show B 1 0=1 by decide,show B 2 0=0 by decide,
      show B 3 0=1 by decide] at p0 p1 p2 p3
    exact hadd_p (hadd_p (hadd_p (by simpa using p0) (by simpa using p1)) (by simpa using p2)) (by simpa using p3)
  have hO_par:∀ x ∈ O.coeff.support,x % 2=1:=by
    have p01:=hmul_p (hp 0) (hpc 1)
    have p10:=hmul_p (hp 1) (hpc 0)
    have p23:=hmul_p (hp 2) (hpc 3)
    have p32:=hmul_p (hp 3) (hpc 2)
    simp only[show B 0 0=0 by decide,show B 1 0=1 by decide,show B 2 0=0 by decide,
      show B 3 0=1 by decide] at p01 p10 p23 p32
    exact hadd_p (hadd_p (hadd_p (by simpa using p01) (by simpa using p10)) (by simpa using p23)) (by simpa using p32)
  have hsum:E+O=1:=by
    have : E+O=(A0+A1)*(zjj A0+zjj A1)+(A2+A3)*(zjj A2+zjj A3):=by ring
    rw[this]
    have h1:(⟨(0:Fin 3).val+1,by omega⟩ : Fin 4)=1:=rfl
    simp only[h1,map_add] at hnorm
    exact hnorm
  have hO0:O=0:=by
    apply coeff_injective;ext x
    by_cases hx : x % 2=1
    · have hEx:E.coeff x=0:=notMem_support_iff.mp fun h↦by have:=hE_par x h;omega
      have h1x:(1:R1).coeff x=0:=by
        change (zS (0:ℤ) (1:ZMod 2)).coeff x=0
        rw[coeff_single,single_eq_of_ne (by omega)]
      have hc:=congrArg (fun g : R1↦g.coeff x) hsum
      rw[coeff_add,zA,hEx,zero_add,h1x] at hc
      exact hc
    · exact notMem_support_iff.mp fun h↦hx (hO_par x h)
  rw[hO0,add_zero] at hsum
  exact ⟨hsum,hO0⟩
theorem zc0 (f:Fin 4→R3) (hf:zjs f) :
    let A0:=zjc 0 (f 0);let A1:=zjc 0 (f 1)
    let A2:=zjc 0 (f 2);let A3:=zjc 0 (f 3)
    let C0:=zib 1 (B 0 1) (f 0);let C1:=zib 1 (B 1 1) (f 1)
    let C2:=zib 1 (B 2 1) (f 2);let C3:=zib 1 (B 3 1) (f 3)
    (A0*zjj A2+A1*zjj A3)*(A2*zjj A0+A3*zjj A1) +
    (C0*zjj A0+zjj C0*A0+C1*zjj A1+zjj C1*A1 +
     C2*zjj A2+zjj C2*A2+C3*zjj A3+zjj C3*A3) +
    ((C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1)) ^ 2 +
    ((C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3)) ^ 2=0:=by
  intro A0 A1 A2 A3 C0 C1 C2 C3
  have hdet:=zar 1 (Or.inl rfl) f hf
  have h0:zi7 2 (M18 1 (zjk 1 f)).det=0:=by
    rw[hdet];exact zau (by decide)
  rw[zek zd3] at h0
  simp only[zg8] at h0
  let v:Fin 4→Fin 4→Bool→R1:=fun r c b ↦
    let i:=r ^^^ c
    let Av:R1:=if zi8 0 r then ![A0,A1,A2,A3] i else ![zjj A0,zjj A1,zjj A2,zjj A3] i
    let Cv:R1:=if zi8 0 r then ![C0,C1,C2,C3] i else ![zjj C0,zjj C1,zjj C2,zjj C3] i
    if b then Cv else Av+Cv
  have hM:∀ r c : Fin 4,M18 1 (zjk 1 f) r c =
      zj0 (mY false r c false) (v r c false) (mY false r c true) (v r c true):=by
    intro r c
    simp only[M18,Matrix.of_apply,zjk]
    rw[zbu (zi8 0 r) (zi8 1 r) (B (r ^^^ c) 1)]
    have hB_eq:(B (r ^^^ c) 1 : ZMod 8)=if (r ^^^ c)=0∨(r ^^^ c)=1 then 0 else 1:=by
      generalize r ^^^ c=i;fin_cases i<;>decide
    have hA_eq:zjc 0 (f (r ^^^ c))=![A0,A1,A2,A3] (r ^^^ c):=by
      generalize r ^^^ c=i;fin_cases i<;>rfl
    have hC_eq:zib 1 (B (r ^^^ c) 1) (f (r ^^^ c))=![C0,C1,C2,C3] (r ^^^ c):=by
      generalize r ^^^ c=i;fin_cases i<;>rfl
    have hconj_A:zjj (![A0,A1,A2,A3] (r ^^^ c))=![zjj A0,zjj A1,zjj A2,zjj A3] (r ^^^ c):=by
      generalize r ^^^ c=i;fin_cases i<;>rfl
    have hconj_C:zjj (![C0,C1,C2,C3] (r ^^^ c))=![zjj C0,zjj C1,zjj C2,zjj C3] (r ^^^ c):=by
      generalize r ^^^ c=i;fin_cases i<;>rfl
    rw[hB_eq,hA_eq,hC_eq]
    dsimp only[mY,v]
    simp only[Bool.false_eq_true,ite_false,ite_true,map_add,hconj_A,hconj_C]
    cases zi8 0 r<;>rfl
  have hterm:∀ c0 c1 c2 c3 : Fin 4,
      zi7 2 (M18 1 (zjk 1 f) 0 c0*M18 1 (zjk 1 f) 1 c1 *
                M18 1 (zjk 1 f) 2 c2*M18 1 (zjk 1 f) 3 c3) =
      zje false v c0 c1 c2 c3:=by
    intro c0 c1 c2 c3
    rw[hM 0 c0,hM 1 c1,hM 2 c2,hM 3 c3]
    have:=zcu
      (fun r b↦mY false r (![c0,c1,c2,c3] r) b)
      (fun r b↦v r (![c0,c1,c2,c3] r) b) 2
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val,
      Matrix.head_cons,Matrix.tail_cons,zje,zjv,decide_eq_true_eq] using this
  simp_rw[hterm] at h0
  have ⟨hE,hO⟩:=zav f hf
  have h4:=zcm zex A0 A1 A2 A3 (zjj A0) (zjj A1) (zjj A2) (zjj A3)
    C0 C1 C2 C3 (zjj C0) (zjj C1) (zjj C2) (zjj C3) hE hO
  exact h4.symm.trans h0
theorem zdg (f:Fin 4→R3) (hf:zjs f) :
    let A0:=zjc 0 (f 0);let A1:=zjc 0 (f 1)
    let A2:=zjc 0 (f 2);let A3:=zjc 0 (f 3)
    let C0:=zib 2 (B 0 2) (f 0);let C1:=zib 2 (B 1 2) (f 1)
    let C2:=zib 2 (B 2 2) (f 2);let C3:=zib 2 (B 3 2) (f 3)
    (A0*zjj A3+A1*zjj A2)*(A3*zjj A0+A2*zjj A1) +
    (C0*zjj A0+zjj C0*A0+C1*zjj A1+zjj C1*A1 +
     C2*zjj A2+zjj C2*A2+C3*zjj A3+zjj C3*A3) +
    ((C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1)) ^ 2 +
    ((C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3)) ^ 2=0:=by
  intro A0 A1 A2 A3 C0 C1 C2 C3
  have hy:=zc0 (zh1 f) (zem f hf)
  dsimp only at hy
  set X:R1:=zS (1:ℤ) (1:ZMod 2)
  have hXc:zjj X=zS (-1 : ℤ) (1:ZMod 2):=by
    change mapDomain zhj (zS 1 1)=_
    rw[mapDomain_single];rfl
  have hXX:X*zjj X=1:=by
    rw[hXc,single_mul_single];simp
  have hshift1:∀ (s:ℤ) (u:R1),
      mapDomain (fun z : ℤ↦z+s) u=zS s 1*u:=by
    intro s u
    induction u using induction_linear with
    | zero => simp
    | add x y hx hy => rw[mapDomain_add,hx,hy,mul_add]
    | single z r =>
      rw[mapDomain_single,single_mul_single,one_mul,add_comm]
  have hproj_swap:∀ (i:Fin 4) (s:ℤ),
      (if i=2∨i=3 then (1:ℤ) else 0)=s →
      zjc 0 (zh1 f i) =
        zS s 1*zjc 0 (f (Equiv.swap 2 3 i)):=by
    intro i s hs
    dsimp only[zh1]
    change mapDomain (zhk 0)
      (mapDomain (fun x↦zg1 x+(if i=2∨i=3 then ![1,0,0] else 0))
        (f (Equiv.swap 2 3 i)))=_
    rw[mapDomain_comp']
    have hfn:(zhk 0 ∘ fun x↦zg1 x+(if i=2∨i=3 then ![1,0,0] else 0)) =
        (fun z↦z+s) ∘ zhk 0:=by
      funext x;simp only[Function.comp_apply,zhk,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      subst hs;split_ifs<;>simp[zg1]
    rw[hfn,←mapDomain_comp',hshift1];rfl
  have hmod_swap:∀ (i:Fin 4) (s:ℤ),
      (if i=2∨i=3 then (1:ℤ) else 0)=s →
      zib 1 (B i 1) (zh1 f i) =
        zS s 1 *
          (if i=2∨i=3 then zjc 0 (f (Equiv.swap 2 3 i)) else 0) +
        zS s 1*zib 2 (B (Equiv.swap 2 3 i) 2) (f (Equiv.swap 2 3 i)):=by
    intro i s hs
    have hB:B i 1=B (Equiv.swap 2 3 i) 2:=by fin_cases i<;>decide
    rw[hB]
    have hmap:zh1 f i =
        mapDomain (fun x↦zg1 x+(if i=2∨i=3 then ![1,0,0] else 0))
          (f (Equiv.swap 2 3 i)):=rfl
    rw[hmap]
    set g:=f (Equiv.swap 2 3 i)
    set b:=B (Equiv.swap 2 3 i) 2
    set sh:Fin 3→ℤ:=if i=2∨i=3 then ![1,0,0] else 0
    have hsh0:sh 0=s:=by subst hs;dsimp only[sh];split_ifs<;>simp
    have hsh1:sh 1=0:=by dsimp only[sh];split_ifs<;>simp
    have hlin:∀ (k:Fin 3) (bb:ℤ) (u v : R3),
        zib k bb (u+v)=zib k bb u+zib k bb v:=by
      intro k bb u v
      apply coeff_injective;ext z
      have hterm:∀ (w:R3) (S:Finset (Fin 3→ℤ)),w.coeff.support ⊆ S →
          (∑ x ∈ S,(if ((x k - bb) / 2) % 2=1 then zS (x 0) (w.coeff x) else 0).coeff z) =
          (zib k bb w).coeff z:=by
        intro w S hS
        simp only[zib,Finsupp.sum,coeff_sum,finsetSum_apply]
        symm;apply Finset.sum_subset hS
        intro x _ hx
        have h0:w.coeff x=0:=notMem_support_iff.mp hx
        rw[h0];split_ifs<;>simp
      rw[coeff_add,zA,
          ←hterm (u+v) (u.coeff.support ∪ v.coeff.support) support_add,
          ←hterm u (u.coeff.support ∪ v.coeff.support) Finset.subset_union_left,
          ←hterm v (u.coeff.support ∪ v.coeff.support) Finset.subset_union_right,
          ←Finset.sum_add_distrib]
      apply sum_congr rfl;intro x _
      split_ifs
      · simp[coeff_add]
      · simp
    have h0_m:∀ (k:Fin 3) (bb:ℤ),zib k bb 0=0:=by
      intro k bb;simp[zib]
    have hsum_m:∀ (k:Fin 3) (bb:ℤ) (S:Finset (Fin 3→ℤ)) (F:(Fin 3→ℤ)→R3),
        zib k bb (∑ x ∈ S,F x)=∑ x ∈ S,zib k bb (F x):=by
      intro k bb S F
      induction S using Finset.induction_on with
      | empty => simp[h0_m]
      | insert a s ha ih => rw[sum_insert ha,sum_insert ha,hlin,ih]
    have hmap_sum:∀ (fn:(Fin 3→ℤ)→(Fin 3→ℤ)) (S:Finset (Fin 3→ℤ)) (F:(Fin 3→ℤ)→R3),
        mapDomain fn (∑ x ∈ S,F x)=∑ x ∈ S,mapDomain fn (F x):=by
      intro fn S F
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw[sum_insert ha,sum_insert ha,mapDomain_add,ih]
    have hsingle_m:∀ (k:Fin 3) (bb:ℤ) (y:Fin 3→ℤ) (r:ZMod 2),
        zib k bb (zS y r) =
          if ((y k - bb) / 2) % 2=1 then zS (y 0) r else 0:=by
      intro k bb y r
      dsimp only[zib]
      rw[coeff_single,Finsupp.sum_single_index]
      simp
    have hg:=zd g
    conv_lhs => rw[hg,Finsupp.sum,hmap_sum,hsum_m]
    conv_rhs => rw[hg,Finsupp.sum,map_sum,hsum_m]
    have hproj_s:∀ (S:Finset (Fin 3→ℤ)) (F:(Fin 3→ℤ)→R3),
        (if i=2∨i=3 then ∑ x ∈ S,zjc 0 (F x) else (0:R1)) =
        ∑ x ∈ S,if i=2∨i=3 then zjc 0 (F x) else 0:=by
      intro S F;split_ifs<;>simp
    rw[hproj_s,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl;intro x hx
    rw[mapDomain_single,hsingle_m 1 b,hsingle_m 2 b]
    have hp0:zjc 0 (zS x (g.coeff x))=zS (x 0) (g.coeff x):=by
      change mapDomain (zhk 0) (zS x _)=_
      rw[mapDomain_single];rfl
    rw[hp0]
    have hy1:(zg1 x+sh) 1=-x 2:=by simp[zg1,hsh1]
    have hy0:(zg1 x+sh) 0=x 0+s:=by simp[zg1,hsh0]
    rw[hy1,hy0]
    have hx2:x 2 % 2=b:=hf.1 (Equiv.swap 2 3 i) x hx 2
    by_cases hi : i=2∨i=3
    · have hb1:b=1:=by rcases hi with rfl|rfl<;>decide
      have hflip:((-x 2 - b) / 2) % 2=1↔¬(((x 2 - b) / 2) % 2=1):=by omega
      have hself1:∀ u : R1,u+u=0:=fun u↦by
        calc u+u=2*u:=by ring
          _=0:=by rw[zex,zero_mul]
      simp only[hi,ite_true,hflip]
      split_ifs
      · exact (hself1 _).symm
      · rw[mul_zero,add_zero,single_mul_single,one_mul,add_comm]
    · have hb0:b=0:=by
        have : i=0∨i=1:=by fin_cases i<;>simp at hi ⊢
        rcases this with rfl|rfl<;>decide
      have hsame:((-x 2 - b) / 2) % 2=1↔((x 2 - b) / 2) % 2=1:=by omega
      simp only[hi,ite_false,mul_zero,zero_add,hsame]
      split_ifs
      · rw[single_mul_single,one_mul,add_comm]
      · simp
  have hA0':zjc 0 (zh1 f 0)=A0:=by
    have:=hproj_swap 0 0 (by decide);simpa [swap_apply_def] using this
  have hA1':zjc 0 (zh1 f 1)=A1:=by
    have:=hproj_swap 1 0 (by decide);simpa [swap_apply_def] using this
  have hA2':zjc 0 (zh1 f 2)=X*A3:=by
    have:=hproj_swap 2 1 (by decide);simpa [swap_apply_def,X] using this
  have hA3':zjc 0 (zh1 f 3)=X*A2:=by
    have:=hproj_swap 3 1 (by decide);simpa [swap_apply_def,X] using this
  have hC0':zib 1 (B 0 1) (zh1 f 0)=C0:=by
    have:=hmod_swap 0 0 (by decide);simpa [swap_apply_def] using this
  have hC1':zib 1 (B 1 1) (zh1 f 1)=C1:=by
    have:=hmod_swap 1 0 (by decide);simpa [swap_apply_def] using this
  have hC2':zib 1 (B 2 1) (zh1 f 2)=X*(A3+C3):=by
    have:=hmod_swap 2 1 (by decide);simpa [swap_apply_def,X,mul_add] using this
  have hC3':zib 1 (B 3 1) (zh1 f 3)=X*(A2+C2):=by
    have:=hmod_swap 3 1 (by decide);simpa [swap_apply_def,X,mul_add] using this
  rw[hA0',hA1',hA2',hA3',hC0',hC1',hC2',hC3',map_mul,map_mul,map_mul,map_mul,
    map_add,map_add] at hy
  have heq :
      (A0*(zjj X*zjj A3)+A1*(zjj X*zjj A2)) *
        (X*A3*zjj A0+X*A2*zjj A1) +
      (C0*zjj A0+zjj C0*A0+C1*zjj A1+zjj C1*A1 +
       X*(A3+C3)*(zjj X*zjj A3)+zjj X*(zjj A3+zjj C3)*(X*A3) +
       X*(A2+C2)*(zjj X*zjj A2)+zjj X*(zjj A2+zjj C2)*(X*A2)) +
      ((C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1)) ^ 2 +
      ((X*(A3+C3)+X*(A2+C2))*(zjj X*zjj A3+zjj X*zjj A2) +
       (zjj X*(zjj A3+zjj C3)+zjj X*(zjj A2+zjj C2))*(X*A3+X*A2)) ^ 2 =
      (A0*zjj A3+A1*zjj A2)*(A3*zjj A0+A2*zjj A1) +
      (C0*zjj A0+zjj C0*A0+C1*zjj A1+zjj C1*A1 +
       C2*zjj A2+zjj C2*A2+C3*zjj A3+zjj C3*A3) +
      ((C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1)) ^ 2 +
      ((C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3)) ^ 2:=by
    have h1:(A0*(zjj X*zjj A3)+A1*(zjj X*zjj A2)) *
        (X*A3*zjj A0+X*A2*zjj A1) =
        (X*zjj X)*((A0*zjj A3+A1*zjj A2)*(A3*zjj A0+A2*zjj A1)):=by ring
    have h2:X*(A3+C3)*(zjj X*zjj A3)+zjj X*(zjj A3+zjj C3)*(X*A3) +
        X*(A2+C2)*(zjj X*zjj A2)+zjj X*(zjj A2+zjj C2)*(X*A2) =
        (X*zjj X)*((A3*zjj A3+A3*zjj A3)+(A2*zjj A2+A2*zjj A2) +
          (C2*zjj A2+zjj C2*A2+C3*zjj A3+zjj C3*A3)):=by ring
    have h3:(X*(A3+C3)+X*(A2+C2))*(zjj X*zjj A3+zjj X*zjj A2) +
        (zjj X*(zjj A3+zjj C3)+zjj X*(zjj A2+zjj C2))*(X*A3+X*A2) =
        (X*zjj X)*(((A2+A3)*(zjj A2+zjj A3)+(A2+A3)*(zjj A2+zjj A3)) +
          ((C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3))):=by ring
    have hself1:∀ u : R1,u+u=0:=fun u↦by
      calc u+u=2*u:=by ring
        _=0:=by rw[zex,zero_mul]
    rw[h1,h3,hself1,zero_add,hXX,one_mul,one_mul]
    calc _=(A0*zjj A3+A1*zjj A2)*(A3*zjj A0+A2*zjj A1) +
        (C0*zjj A0+zjj C0*A0+C1*zjj A1+zjj C1*A1 +
         (X*(A3+C3)*(zjj X*zjj A3)+zjj X*(zjj A3+zjj C3)*(X*A3) +
          X*(A2+C2)*(zjj X*zjj A2)+zjj X*(zjj A2+zjj C2)*(X*A2))) +
        ((C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1)) ^ 2 +
        ((C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3)) ^ 2:=by ring
      _=_:=by rw[h2,hself1,hself1,zero_add,zero_add,hXX,one_mul];ring
  exact heq.symm.trans hy
lemma zgf (u:R1) : u+u=0:=by
  calc u+u=2*u:=by ring
    _=0:=by rw[zex,zero_mul]
lemma zhp (u v : R1) : (u+v)*(u+v)=u*u+v*v:=by
  have : (u+v)*(u+v)=u*u+v*v+(u*v+u*v):=by ring
  rw[this,zgf,add_zero]
noncomputable def ziy (pred:ℤ→Prop) [DecidablePred pred] (P:R1) : ZMod 2 :=
  P.coeff.sum (fun z r↦if pred z then r else 0)
lemma zf2 (pred:ℤ→Prop) [DecidablePred pred] : ziy pred 0=0:=by
  simp[ziy]
lemma zgq (pred:ℤ→Prop) [DecidablePred pred] (u v : R1) :
    ziy pred (u+v)=ziy pred u+ziy pred v:=by
  dsimp only[ziy]
  rw[coeff_add]
  exact Finsupp.sum_add_index' (fun _↦by split_ifs<;>rfl) (fun _ _ _↦by split_ifs<;>simp)
lemma zeg (pred:ℤ→Prop) [DecidablePred pred] (z:ℤ) (r:ZMod 2) :
    ziy pred (zS z r)=if pred z then r else 0:=by
  dsimp only[ziy]
  rw[coeff_single,Finsupp.sum_single_index (by split_ifs<;>rfl)]
lemma zb4 {α : Type*} (pred:ℤ→Prop) [DecidablePred pred]
    (s:Finset α) (F:α→R1) :
    ziy pred (∑ a ∈ s,F a)=∑ a ∈ s,ziy pred (F a):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp[zf2]
  | insert a s ha ih => rw[sum_insert ha,sum_insert ha,zgq,ih]
noncomputable def zi4 (P:R1) : ZMod 2:=ziy (fun z↦0 < z) P
noncomputable def zio (P:R1) : ZMod 2:=ziy (fun z↦0 < z∧z % 2=0) P
noncomputable def zi2 (P:R1) : ZMod 2:=ziy (fun z↦0 < z∧z % 2≠0) P
noncomputable def zhg (P:R1) : ZMod 2:=ziy (fun _↦True) P
lemma zbw (k:Fin 3) (b:ℤ) (g:R3) :
    zhg (zib k b g)=zhi k b g:=by
  dsimp only[zhg,zib,zhi]
  rw[Finsupp.sum,Finsupp.sum,zb4]
  apply sum_congr rfl;intro x _
  split_ifs
  · rw[zeg,if_pos trivial]
  · rw[zf2]
lemma zf1 (u:R1) : zjj (zjj u)=u:=by
  induction u using induction_linear with
  | zero => simp
  | add x y hx hy => rw[map_add,map_add,hx,hy]
  | single z r =>
    change mapDomain zhj (mapDomain zhj (zS z r))=_
    rw[mapDomain_single,mapDomain_single]
    simp[zhj]
lemma zdc (k:Fin 3) (g:R3) :
    zhg (zjc k g)=(g.coeff.support.card : ZMod 2):=by
  let ev3:R3→ZMod 2:=fun u↦u.coeff.sum (fun _ r↦r)
  have hev3_card:∀ u : R3,ev3 u=(u.coeff.support.card : ZMod 2):=fun u↦by
    dsimp only[ev3];rw[Finsupp.sum]
    have h1:(∑ x ∈ u.coeff.support,u.coeff x)=∑ _x ∈ u.coeff.support,(1:ZMod 2) :=
      sum_congr rfl fun x hx↦zx (mem_support_iff.mp hx)
    rw[h1,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw[←hev3_card]
  induction g using induction_linear with
  | zero => simp[ev3,zhg,zf2]
  | add u v hu hv =>
    rw[map_add,zhg,zgq,←zhg,←zhg,hu,hv]
    dsimp only[ev3];rw[coeff_add]
    exact (Finsupp.sum_add_index' (fun _↦rfl) (fun _ _ _↦rfl)).symm
  | single x r =>
    change zhg (mapDomain (zhk k) (zS x r))=_
    rw[mapDomain_single,zhg,zeg,if_pos trivial]
    dsimp only[ev3];rw[coeff_single,Finsupp.sum_single_index rfl]
lemma zg (P:R1) : zi4 P=zio P+zi2 P:=by
  dsimp only[zi4,zio,zi2,ziy]
  rw[Finsupp.sum,Finsupp.sum,Finsupp.sum,←Finset.sum_add_distrib]
  apply sum_congr rfl;intro x _
  by_cases h1 : 0 < x<;>by_cases h2 : x % 2=0<;>simp[h1,h2]
lemma zm (P:R1) (hP:∀ x ∈ P.coeff.support,x % 2=0) :
    zio P=zi4 P:=by
  dsimp only[zio,zi4,ziy]
  rw[Finsupp.sum,Finsupp.sum]
  apply sum_congr rfl;intro x hx
  simp[hP x hx]
lemma zae (P:R1) (hP:∀ x ∈ P.coeff.support,x % 2=1) :
    zio P=0:=by
  dsimp only[zio,ziy]
  rw[Finsupp.sum]
  apply sum_eq_zero;intro x hx
  have:=hP x hx;split_ifs with h
  · omega
  · rfl
lemma zad (P:R1) (hP:∀ x ∈ P.coeff.support,x % 2=0) :
    zi2 P=0:=by
  dsimp only[zi2,ziy]
  rw[Finsupp.sum]
  apply sum_eq_zero;intro x hx
  have:=hP x hx;split_ifs with h
  · exact (h.2 this).elim
  · rfl
lemma zg6 (P:R1) : zio (P*P)=zi4 P:=by
  induction P using induction_linear with
  | zero => simp[zio,zi4,zf2]
  | add u v hu hv =>
    rw[zhp,zio,zgq,←zio,←zio,hu,hv]
    exact (zgq _ u v).symm
  | single z r =>
    rw[single_mul_single]
    have hrr:r*r=r:=by revert r;decide
    rw[hrr,zio,zi4,zeg,zeg]
    have hcond:(0 < z+z∧(z+z) % 2=0)↔0 < z:=by omega
    simp only[hcond]
lemma zby (a b : ℤ) (r s : ZMod 2) (hab:a≠b) :
    zi4 (zS a r*zjj (zS b s) +
      zjj (zS a r)*zS b s)=r*s:=by
  have hc:∀ (x:ℤ) (t:ZMod 2),zjj (zS x t)=zS (-x) t:=by
    intro x t
    change mapDomain zhj (zS x t)=_
    rw[mapDomain_single];rfl
  rw[hc,hc,single_mul_single,single_mul_single,
    zi4,zgq,zeg,zeg]
  rcases lt_or_gt_of_ne hab with h|h
  · rw[if_neg (by omega),if_pos (by omega),zero_add]
  · rw[if_pos (by omega),if_neg (by omega),add_zero]
lemma zat (u v : R1)
    (hdisj:∀ x ∈ u.coeff.support,∀ y ∈ v.coeff.support,x≠y) :
    zi4 (u*zjj v+zjj u*v)=zhg u*zhg v:=by
  have hu:=zd u
  have hv:=zd v
  conv_lhs => rw[hu,hv]
  simp only[Finsupp.sum,map_sum]
  rw[Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,zi4,zb4]
  have hterm:∀ x ∈ u.coeff.support,
      ziy (fun z↦0 < z)
        (zS x (u.coeff x)*(∑ y ∈ v.coeff.support,zjj (zS y (v.coeff y))) +
         zjj (zS x (u.coeff x))*(∑ y ∈ v.coeff.support,zS y (v.coeff y))) =
      u.coeff x*∑ y ∈ v.coeff.support,v.coeff y:=by
    intro x hx
    rw[Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,zb4,Finset.mul_sum]
    apply sum_congr rfl;intro y hy
    exact zby x y (u.coeff x) (v.coeff y) (hdisj x hx y hy)
  rw[sum_congr rfl hterm,←Finset.sum_mul]
  dsimp only[zhg,ziy]
  simp[Finsupp.sum]
lemma zda (U:R1) :
    zi4 (U*zjj U)=(U.coeff.support.card.choose 2 : ZMod 2):=by
  have hU:U=∑ x ∈ U.coeff.support,zS x (1:ZMod 2):=by
    conv_lhs => rw[zd U]
    rw[Finsupp.sum]
    exact sum_congr rfl fun x hx↦by rw[zx (mem_support_iff.mp hx)]
  have hS:∀ (S:Finset ℤ),
      zi4 ((∑ x ∈ S,zS x (1:ZMod 2)) *
        zjj (∑ x ∈ S,zS x (1:ZMod 2)))=(S.card.choose 2 : ZMod 2):=by
    intro S
    induction S using Finset.induction_on with
    | empty => simp[zi4,zf2]
    | insert a s ha ih =>
      rw[sum_insert ha,card_insert_of_notMem ha,Nat.choose_succ_succ,Nat.choose_one_right,
        Nat.cast_add,map_add]
      set W:R1:=∑ x ∈ s,zS x (1:ZMod 2)
      set sa:R1:=zS a (1:ZMod 2)
      have h1:sa*zjj sa=1:=by
        change zS a 1*mapDomain zhj (zS a 1)=1
        rw[mapDomain_single,single_mul_single]
        have : a+zhj a=0:=by simp[zhj]
        rw[this,mul_one];rfl
      have hexp:(sa+W)*(zjj sa+zjj W)=1+W*zjj W+(sa*zjj W+zjj sa*W):=by
        calc (sa+W)*(zjj sa+zjj W)=sa*zjj sa+W*zjj W+(sa*zjj W+zjj sa*W):=by ring
          _=_:=by rw[h1]
      rw[hexp,zi4,zgq,zgq]
      change zi4 1+zi4 (W*zjj W)+zi4 (sa*zjj W+zjj sa*W)=_
      rw[ih]
      have hp1:zi4 (1:R1)=0:=by
        change ziy (fun z↦0 < z) (zS 0 1)=0
        rw[zeg];simp
      have hcross:zi4 (sa*zjj W+zjj sa*W)=(s.card : ZMod 2):=by
        dsimp only[W]
        rw[map_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,zi4,zb4]
        have hterm:∀ x ∈ s,ziy (fun z↦0 < z)
            (sa*zjj (zS x 1)+zjj sa*zS x 1)=(1:ZMod 2):=by
          intro x hx
          have hne:a≠x:=fun h↦ha (h ▸ hx)
          exact (zby a x 1 1 hne).trans (mul_one 1)
        rw[sum_congr rfl hterm,Finset.sum_const,nsmul_eq_mul,mul_one]
      rw[hp1,zero_add,hcross,add_comm]
  conv_lhs => rw[hU]
  exact hS U.coeff.support
lemma zd9 (f:Fin 4→R3) (hf:zjs f) (c:Fin 4) :
    ∀ x ∈ (zjc 0 (f c)).coeff.support,x % 2=B c 0:=by
  intro x hx
  obtain ⟨v,hv,rfl⟩:=mem_image.mp (mapDomain_support hx)
  exact hf.1 c v hv 0
lemma zd5 (f:Fin 4→R3) (hf:zjs f) (j:Fin 3) (c:Fin 4) :
    ∀ x ∈ (zib j (B c j) (f c)).coeff.support,x % 2=B c 0:=by
  intro x hx
  have hmem:(zib j (B c j) (f c)).coeff x≠0:=mem_support_iff.mp hx
  dsimp only[zib] at hmem
  rw[Finsupp.sum,coeff_sum,finsetSum_apply] at hmem
  obtain ⟨v,hv,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmem
  split_ifs at hne with hcond
  · have hmem':x ∈ (zS (v 0) ((f c).coeff v)).coeff.support :=
      mem_support_iff.mpr hne
    have hxeq:x=v 0:=by simpa using Finsupp.support_single_subset hmem'
    rw[hxeq];exact hf.1 c v hv 0
  · exact (hne rfl).elim
lemma ze6 {u : R1} {b : ℤ} (hu:∀ x ∈ u.coeff.support,x % 2=b) (_hb:b=0∨b=1) :
    ∀ x ∈ (zjj u).coeff.support,x % 2=b:=by
  intro x hx
  obtain ⟨v,hv,rfl⟩:=mem_image.mp (mapDomain_support hx)
  have:=hu v hv
  change (-v) % 2=b;omega
lemma zfo {u v : R1} {bu bv : ℤ}
    (hu:∀ x ∈ u.coeff.support,x % 2=bu) (hv:∀ y ∈ v.coeff.support,y % 2=bv) :
    ∀ x ∈ (u*v).coeff.support,x % 2=(bu+bv) % 2:=by
  intro x hx
  have hmem:=mem_support_iff.mp hx
  rw[coeff_mul,Finsupp.sum] at hmem
  obtain ⟨a,ha,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmem
  rw[Finsupp.sum] at hne1
  obtain ⟨b,hb,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
  split_ifs at hne2 with hab
  · subst hab;have:=hu a ha;have:=hv b hb;omega
  · exact (hne2 rfl).elim
lemma ze4 {u v : R1} {b : ℤ}
    (hu:∀ x ∈ u.coeff.support,x % 2=b) (hv:∀ y ∈ v.coeff.support,y % 2=b) :
    ∀ x ∈ (u+v).coeff.support,x % 2=b:=by
  intro x hx
  rcases mem_union.mp (support_add hx) with h1|h2
  · exact hu x h1
  · exact hv x h2
lemma za7 (A0 A1 A2 A3 C0 C1 C2 C3 U : R1)
    (hA0e:∀ x ∈ A0.coeff.support,x % 2=0)
    (hA1o:∀ x ∈ A1.coeff.support,x % 2=1)
    (hA2e:∀ x ∈ A2.coeff.support,x % 2=0)
    (hA3o:∀ x ∈ A3.coeff.support,x % 2=1)
    (hC0e:∀ x ∈ C0.coeff.support,x % 2=0)
    (hC1o:∀ x ∈ C1.coeff.support,x % 2=1)
    (hC2e:∀ x ∈ C2.coeff.support,x % 2=0)
    (hC3o:∀ x ∈ C3.coeff.support,x % 2=1)
    (hUpar:(∀ x ∈ U.coeff.support,x % 2=0)∨(∀ x ∈ U.coeff.support,x % 2=1))
    (hevA0:zhg A0=1) (hevA1:zhg A1=0)
    (hevA2:zhg A2=0) (hevA3:zhg A3=0)
    (h4eq:U*zjj U +
      (C0*zjj A0+zjj C0*A0+C1*zjj A1+zjj C1*A1 +
       C2*zjj A2+zjj C2*A2+C3*zjj A3+zjj C3*A3) +
      ((C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1)) ^ 2 +
      ((C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3)) ^ 2=0) :
    zhg C1=(U.coeff.support.card.choose 2 : ZMod 2):=by
  have h4:=congrArg zio h4eq
  have h0e:zio 0=0:=zf2 _
  rw[h0e] at h4
  have hUU_even:∀ x ∈ (U*zjj U).coeff.support,x % 2=0:=by
    rcases hUpar with hUe|hUo
    · simpa using zfo hUe (ze6 hUe (Or.inl rfl))
    · intro x hx;have:=zfo hUo (ze6 hUo (Or.inr rfl)) x hx;omega
  have hUU_phi:zio (U*zjj U)=(U.coeff.support.card.choose 2 : ZMod 2):=by
    rw[zm _ hUU_even];exact zda U
  have hsame:∀ (C A : R1) (b:ℤ),(b=0∨b=1) →
      (∀ x ∈ C.coeff.support,x % 2=b)→(∀ x ∈ A.coeff.support,x % 2=b) →
      zio (C*zjj A+zjj C*A)=zi4 (C*zjj A+zjj C*A):=by
    intro C A b hb hC hA
    apply zm
    apply ze4
    · have:=zfo hC (ze6 hA hb);intro x hx;have:=this x hx;omega
    · have:=zfo (ze6 hC hb) hA;intro x hx;have:=this x hx;omega
  have hcross_eo:∀ (u v : R1),
      (∀ x ∈ u.coeff.support,x % 2=0)→(∀ y ∈ v.coeff.support,y % 2=1) →
      zi4 (u*zjj v+zjj u*v)=zhg u*zhg v:=fun u v hu hv ↦
    zat u v (fun x hx y hy heq↦by have:=hu x hx;have:=hv y hy;omega)
  have hcross_oe:∀ (u v : R1),
      (∀ x ∈ u.coeff.support,x % 2=1)→(∀ y ∈ v.coeff.support,y % 2=0) →
      zi4 (u*zjj v+zjj u*v)=zhg u*zhg v:=fun u v hu hv ↦
    zat u v (fun x hx y hy heq↦by have:=hu x hx;have:=hv y hy;omega)
  have hsq1:zio (((C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1)) ^ 2) =
      zi4 (C0*zjj A0+zjj C0*A0)+zi4 (C1*zjj A1+zjj C1*A1) +
      zhg C0*zhg A1+zhg C1*zhg A0:=by
    rw[pow_two,zg6]
    have hre:(C0+C1)*(zjj A0+zjj A1)+(zjj C0+zjj C1)*(A0+A1) =
        (C0*zjj A0+zjj C0*A0)+(C1*zjj A1+zjj C1*A1) +
        (C0*zjj A1+zjj C0*A1)+(C1*zjj A0+zjj C1*A0):=by ring
    rw[hre,zi4,zgq,zgq,zgq]
    change zi4 _+zi4 _+zi4 _+zi4 _=_
    rw[hcross_eo C0 A1 hC0e hA1o,hcross_oe C1 A0 hC1o hA0e]
  have hsq2:zio (((C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3)) ^ 2) =
      zi4 (C2*zjj A2+zjj C2*A2)+zi4 (C3*zjj A3+zjj C3*A3) +
      zhg C2*zhg A3+zhg C3*zhg A2:=by
    rw[pow_two,zg6]
    have hre:(C2+C3)*(zjj A2+zjj A3)+(zjj C2+zjj C3)*(A2+A3) =
        (C2*zjj A2+zjj C2*A2)+(C3*zjj A3+zjj C3*A3) +
        (C2*zjj A3+zjj C2*A3)+(C3*zjj A2+zjj C3*A2):=by ring
    rw[hre,zi4,zgq,zgq,zgq]
    change zi4 _+zi4 _+zi4 _+zi4 _=_
    rw[hcross_eo C2 A3 hC2e hA3o,hcross_oe C3 A2 hC3o hA2e]
  have hlin_re:C0*zjj A0+zjj C0*A0+C1*zjj A1+zjj C1*A1 +
      C2*zjj A2+zjj C2*A2+C3*zjj A3+zjj C3*A3 =
      (C0*zjj A0+zjj C0*A0)+(C1*zjj A1+zjj C1*A1) +
      (C2*zjj A2+zjj C2*A2)+(C3*zjj A3+zjj C3*A3):=by ring
  have hpe_add:∀ x y : R1,zio (x+y)=zio x+zio y:=fun x y↦zgq _ x y
  rw[hlin_re,hpe_add,hpe_add,hpe_add,hpe_add,hpe_add,hpe_add] at h4
  rw[hUU_phi,hsame C0 A0 0 (Or.inl rfl) hC0e hA0e,hsame C1 A1 1 (Or.inr rfl) hC1o hA1o,
    hsame C2 A2 0 (Or.inl rfl) hC2e hA2e,hsame C3 A3 1 (Or.inr rfl) hC3o hA3o,
    hsq1,hsq2,hevA0,hevA1,hevA2,hevA3] at h4
  have hcancel:∀ a b : ZMod 2,a+b=0→ b=a:=by decide
  have hz2:∀ x : ZMod 2,x+x=0:=by decide
  have hre:(U.coeff.support.card.choose 2 : ZMod 2) +
      (zi4 (C0*zjj A0+zjj C0*A0)+zi4 (C1*zjj A1+zjj C1*A1) +
       zi4 (C2*zjj A2+zjj C2*A2)+zi4 (C3*zjj A3+zjj C3*A3)) +
      (zi4 (C0*zjj A0+zjj C0*A0)+zi4 (C1*zjj A1+zjj C1*A1) +
       zhg C0*0+zhg C1*1) +
      (zi4 (C2*zjj A2+zjj C2*A2)+zi4 (C3*zjj A3+zjj C3*A3) +
       zhg C2*0+zhg C3*0) =
      ((U.coeff.support.card.choose 2 : ZMod 2)+zhg C1) +
      (zi4 (C0*zjj A0+zjj C0*A0)+zi4 (C0*zjj A0+zjj C0*A0)) +
      (zi4 (C1*zjj A1+zjj C1*A1)+zi4 (C1*zjj A1+zjj C1*A1)) +
      (zi4 (C2*zjj A2+zjj C2*A2)+zi4 (C2*zjj A2+zjj C2*A2)) +
      (zi4 (C3*zjj A3+zjj C3*A3)+zi4 (C3*zjj A3+zjj C3*A3)):=by ring
  rw[hre,hz2,hz2,hz2,hz2,add_zero,add_zero,add_zero,add_zero] at h4
  exact hcancel _ _ h4
theorem z5 (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card % 2=1)
    (h1:(f 1).coeff.support.card % 2=0)
    (h2:(f 2).coeff.support.card % 2=0)
    (h3:(f 3).coeff.support.card % 2=0) :
    let U:=zjc 0 (f 0)*zjj (zjc 0 (f 2))+zjc 0 (f 1)*zjj (zjc 0 (f 3))
    zhi 1 (B 1 1) (f 1)=(U.coeff.support.card.choose 2 : ZMod 2):=by
  intro U
  rw[←zbw 1 (B 1 1) (f 1)]
  have h4:=zc0 f hf
  dsimp only at h4
  have hUU:(zjc 0 (f 0)*zjj (zjc 0 (f 2))+zjc 0 (f 1)*zjj (zjc 0 (f 3))) *
      (zjc 0 (f 2)*zjj (zjc 0 (f 0))+zjc 0 (f 3)*zjj (zjc 0 (f 1)))=U*zjj U:=by
    dsimp only[U];rw[map_add,map_mul,map_mul,zf1,zf1];ring
  rw[hUU] at h4
  refine za7 (zjc 0 (f 0)) (zjc 0 (f 1)) (zjc 0 (f 2)) (zjc 0 (f 3))
    (zib 1 (B 0 1) (f 0)) (zib 1 (B 1 1) (f 1)) (zib 1 (B 2 1) (f 2)) (zib 1 (B 3 1) (f 3)) U
    (zd9 f hf 0) (zd9 f hf 1) (zd9 f hf 2) (zd9 f hf 3)
    (zd5 f hf 1 0) (zd5 f hf 1 1) (zd5 f hf 1 2) (zd5 f hf 1 3)
    (Or.inl (ze4
      (fun x hx↦by have:=zfo (zd9 f hf 0) (ze6 (zd9 f hf 2) (Or.inl rfl)) x hx;simp[B] at this;omega)
      (fun x hx↦by have:=zfo (zd9 f hf 1) (ze6 (zd9 f hf 3) (Or.inr rfl)) x hx;simp[B] at this;omega)))
    (by rw[zdc,←Nat.mod_add_div (f 0).coeff.support.card 2,h0];simp[show (2:ZMod 2)=0 by decide])
    (by rw[zdc,←Nat.mod_add_div (f 1).coeff.support.card 2,h1];simp[show (2:ZMod 2)=0 by decide])
    (by rw[zdc,←Nat.mod_add_div (f 2).coeff.support.card 2,h2];simp[show (2:ZMod 2)=0 by decide])
    (by rw[zdc,←Nat.mod_add_div (f 3).coeff.support.card 2,h3];simp[show (2:ZMod 2)=0 by decide])
    h4
theorem z7 (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card % 2=1)
    (h1:(f 1).coeff.support.card % 2=0)
    (h2:(f 2).coeff.support.card % 2=0)
    (h3:(f 3).coeff.support.card % 2=0) :
    let V:=zjc 0 (f 0)*zjj (zjc 0 (f 3))+zjc 0 (f 1)*zjj (zjc 0 (f 2))
    zhi 2 (B 1 2) (f 1)=(V.coeff.support.card.choose 2 : ZMod 2):=by
  intro V
  rw[←zbw 2 (B 1 2) (f 1)]
  have h4:=zdg f hf
  dsimp only at h4
  have hVV:(zjc 0 (f 0)*zjj (zjc 0 (f 3))+zjc 0 (f 1)*zjj (zjc 0 (f 2))) *
      (zjc 0 (f 3)*zjj (zjc 0 (f 0))+zjc 0 (f 2)*zjj (zjc 0 (f 1)))=V*zjj V:=by
    dsimp only[V];rw[map_add,map_mul,map_mul,zf1,zf1];ring
  rw[hVV] at h4
  refine za7 (zjc 0 (f 0)) (zjc 0 (f 1)) (zjc 0 (f 2)) (zjc 0 (f 3))
    (zib 2 (B 0 2) (f 0)) (zib 2 (B 1 2) (f 1)) (zib 2 (B 2 2) (f 2)) (zib 2 (B 3 2) (f 3)) V
    (zd9 f hf 0) (zd9 f hf 1) (zd9 f hf 2) (zd9 f hf 3)
    (zd5 f hf 2 0) (zd5 f hf 2 1) (zd5 f hf 2 2) (zd5 f hf 2 3)
    (Or.inr (ze4
      (fun x hx↦by have:=zfo (zd9 f hf 0) (ze6 (zd9 f hf 3) (Or.inr rfl)) x hx;simp[B] at this;omega)
      (fun x hx↦by have:=zfo (zd9 f hf 1) (ze6 (zd9 f hf 2) (Or.inl rfl)) x hx;simp[B] at this;omega)))
    (by rw[zdc,←Nat.mod_add_div (f 0).coeff.support.card 2,h0];simp[show (2:ZMod 2)=0 by decide])
    (by rw[zdc,←Nat.mod_add_div (f 1).coeff.support.card 2,h1];simp[show (2:ZMod 2)=0 by decide])
    (by rw[zdc,←Nat.mod_add_div (f 2).coeff.support.card 2,h2];simp[show (2:ZMod 2)=0 by decide])
    (by rw[zdc,←Nat.mod_add_div (f 3).coeff.support.card 2,h3];simp[show (2:ZMod 2)=0 by decide])
    h4
theorem za4 (f:Fin 4→R3) (hf:zjs f)
    (h2:(f 2).coeff.support.card % 2=0) :
    let U:=zjc 0 (f 0)*zjj (zjc 0 (f 2))+zjc 0 (f 1)*zjj (zjc 0 (f 3))
    let V:=zjc 0 (f 0)*zjj (zjc 0 (f 3))+zjc 0 (f 1)*zjj (zjc 0 (f 2))
    (U.coeff.support.card.choose 2 : ZMod 2)=(V.coeff.support.card.choose 2 : ZMod 2):=by
  intro U V
  set A0:=zjc 0 (f 0);set A1:=zjc 0 (f 1)
  set A2:=zjc 0 (f 2);set A3:=zjc 0 (f 3)
  set A:=A0+A1;set BB:=A2+A3
  have hA0e:∀ x ∈ A0.coeff.support,x % 2=0:=zd9 f hf 0
  have hA1o:∀ x ∈ A1.coeff.support,x % 2=1:=zd9 f hf 1
  have hA2e:∀ x ∈ A2.coeff.support,x % 2=0:=zd9 f hf 2
  have hA3o:∀ x ∈ A3.coeff.support,x % 2=1:=zd9 f hf 3
  have hUe:∀ x ∈ U.coeff.support,x % 2=0:=ze4
    (by simpa using zfo hA0e (ze6 hA2e (Or.inl rfl)))
    (by simpa using zfo hA1o (ze6 hA3o (Or.inr rfl)))
  have hVo:∀ x ∈ V.coeff.support,x % 2=1:=ze4
    (by simpa using zfo hA0e (ze6 hA3o (Or.inr rfl)))
    (by simpa using zfo hA1o (ze6 hA2e (Or.inl rfl)))
  have ⟨hE,hO⟩:=zav f hf
  have hnorm:A*zjj A+BB*zjj BB=1:=by
    dsimp only[A,BB];rw[map_add,map_add]
    have : (A0+A1)*(zjj A0+zjj A1)+(A2+A3)*(zjj A2+zjj A3) =
        (A0*zjj A0+A1*zjj A1+A2*zjj A2+A3*zjj A3) +
        (A0*zjj A1+A1*zjj A0+A2*zjj A3+A3*zjj A2):=by ring
    rw[this,hE,hO,add_zero]
  have hAA:A*zjj A=1+BB*zjj BB:=by
    have:=congrArg (· + BB*zjj BB) hnorm
    rw[add_assoc,zgf,add_zero] at this
    exact this
  have hUV_eq:(U+V)*zjj (U+V)=BB*zjj BB+(BB*zjj BB)*(BB*zjj BB):=by
    have hUV:U+V=A*zjj BB:=by
      dsimp only[U,V,A,BB];rw[map_add];ring
    rw[hUV,map_mul,zf1]
    calc (A*zjj BB)*(zjj A*BB)=(A*zjj A)*(BB*zjj BB):=by ring
      _=(1+BB*zjj BB)*(BB*zjj BB):=by rw[hAA]
      _=_:=by ring
  have hphi:=congrArg zio hUV_eq
  have hLHS:zio ((U+V)*zjj (U+V)) =
      (U.coeff.support.card.choose 2 : ZMod 2)+(V.coeff.support.card.choose 2 : ZMod 2):=by
    rw[map_add]
    have hexp:(U+V)*(zjj U+zjj V)=U*zjj U+V*zjj V+(U*zjj V+zjj U*V):=by ring
    rw[hexp,zio,zgq,zgq]
    change zio (U*zjj U)+zio (V*zjj V)+zio (U*zjj V+zjj U*V)=_
    rw[zm _ (by simpa using zfo hUe (ze6 hUe (Or.inl rfl))),
      zm _ (by simpa using zfo hVo (ze6 hVo (Or.inr rfl))),
      zda,zda]
    have hodd:∀ x ∈ (U*zjj V+zjj U*V).coeff.support,x % 2=1:=ze4
      (by simpa using zfo hUe (ze6 hVo (Or.inr rfl)))
      (by simpa using zfo (ze6 hUe (Or.inl rfl)) hVo)
    rw[zae _ hodd,add_zero]
  have hRHS:zio (BB*zjj BB+(BB*zjj BB)*(BB*zjj BB))=0:=by
    rw[zio,zgq]
    change zio (BB*zjj BB)+zio ((BB*zjj BB)*(BB*zjj BB))=0
    rw[zg6,zg]
    have hz2:∀ x y : ZMod 2,x+(x+y)=y:=by decide
    rw[hz2]
    have hBB:BB*zjj BB=(A2*zjj A2+A3*zjj A3)+(A2*zjj A3+zjj A2*A3):=by
      dsimp only[BB];rw[map_add];ring
    rw[hBB,zi2,zgq]
    change zi2 (A2*zjj A2+A3*zjj A3)+zi2 (A2*zjj A3+zjj A2*A3)=0
    have hev:∀ x ∈ (A2*zjj A2+A3*zjj A3).coeff.support,x % 2=0:=ze4
      (by simpa using zfo hA2e (ze6 hA2e (Or.inl rfl)))
      (by simpa using zfo hA3o (ze6 hA3o (Or.inr rfl)))
    have hodd:∀ x ∈ (A2*zjj A3+zjj A2*A3).coeff.support,x % 2=1:=ze4
      (by simpa using zfo hA2e (ze6 hA3o (Or.inr rfl)))
      (by simpa using zfo (ze6 hA2e (Or.inl rfl)) hA3o)
    rw[zad _ hev,zero_add]
    have hodd_eq_pos:zi2 (A2*zjj A3+zjj A2*A3)=zi4 (A2*zjj A3+zjj A2*A3):=by
      have:=zg (A2*zjj A3+zjj A2*A3)
      rw[zae _ hodd,zero_add] at this
      exact this.symm
    rw[hodd_eq_pos,zat A2 A3 (fun x hx y hy heq↦by have:=hA2e x hx;have:=hA3o y hy;omega)]
    have hevA2:zhg A2=0:=by
      rw[zdc,←Nat.mod_add_div (f 2).coeff.support.card 2,h2]
      simp[show (2:ZMod 2)=0 by decide]
    rw[hevA2,zero_mul]
  rw[hLHS,hRHS] at hphi
  have hcancel:∀ a b : ZMod 2,a+b=0→ a=b:=by decide
  exact hcancel _ _ hphi
theorem zc4 (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card % 2=1)
    (h1:(f 1).coeff.support.card % 2=0)
    (h2:(f 2).coeff.support.card % 2=0)
    (h3:(f 3).coeff.support.card % 2=0) :
    zhi 1 (B 1 1) (f 1)=zhi 2 (B 1 2) (f 1):=by
  rw[z5 f hf h0 h1 h2 h3,
      z7 f hf h0 h1 h2 h3,
      za4 f hf h2]
structure V7 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  deriving DecidableEq
def V7.zero : V7:=⟨0,0,0,0,0,0,0⟩
def V7.add (a b : V7) : V7:=⟨a.x0+b.x0,a.x1+b.x1,a.x2+b.x2,a.x3+b.x3,a.x4+b.x4,a.x5+b.x5,a.x6+b.x6⟩
def V7.sub (a b : V7) : V7:=⟨a.x0-b.x0,a.x1-b.x1,a.x2-b.x2,a.x3-b.x3,a.x4-b.x4,a.x5-b.x5,a.x6-b.x6⟩
def V7.smul (c:Int) (a:V7) : V7:=⟨c*a.x0,c*a.x1,c*a.x2,c*a.x3,c*a.x4,c*a.x5,c*a.x6⟩
def V7.dot (a b : V7) : Int:=a.x0*b.x0+a.x1*b.x1+a.x2*b.x2+a.x3*b.x3+a.x4*b.x4+a.x5*b.x5+a.x6*b.x6
def V7.get (a:V7) : Nat→Int
  | 0 => a.x0|1 => a.x1|2 => a.x2|3 => a.x3|4 => a.x4|5 => a.x5|_ => a.x6
def V7.basis : Nat→V7
  | 0 => ⟨1,0,0,0,0,0,0⟩|1 => ⟨0,1,0,0,0,0,0⟩|2 => ⟨0,0,1,0,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0,0⟩|4 => ⟨0,0,0,0,1,0,0⟩|5 => ⟨0,0,0,0,0,1,0⟩|_ => ⟨0,0,0,0,0,0,1⟩
def V7.isPos (a:V7) : Bool :=
  a.x0 ≥ 0 && a.x1 ≥ 0 && a.x2 ≥ 0 && a.x3 ≥ 0 && a.x4 ≥ 0 && a.x5 ≥ 0 && a.x6 ≥ 0 &&
  (a.x0 > 0 || a.x1 > 0 || a.x2 > 0 || a.x3 > 0 || a.x4 > 0 || a.x5 > 0 || a.x6 > 0)
def V7.isSignDef (a:V7) : Bool:=a.isPos || (V7.smul (-1) a).isPos
def zis : List Int→List V7→V7
  | c :: cs,e :: es => (e.smul c).add (zis cs es)
  | _,_ => V7.zero
inductive CT where
  | dead (cs:List Int)
  | ray (r bez : V7) (rows:List (Int × List Int))
  | plane (r1 r2 : V7) (i1 i2 : Nat) (rows:List (Int × List Int))
  | branch (pairs:List (Nat × Nat × Int × List Int)) (piv:Nat) (rest:List Nat) (children:List (Nat × CT))
def zij (forms:List V7) (i:Nat) : V7:=forms.getD i V7.zero
def zgv (forms:List V7) (E:List V7) : List (Nat × Nat × Int × List Int)→Bool
  | [] => true
  | (i1,i2,d,cs) :: ps => (d > 0) && ((zij forms i1).sub (zij forms i2)).smul d == zis cs E && zgv forms E ps
def zfw (E:List V7) (r:V7) : Nat→List (Int × List Int)→Bool
  | 7,[] => true
  | i,(d,cs) :: rs => (d > 0) && (((V7.basis i).smul r.x0).sub ((V7.basis 0).smul (r.get i))).smul d == zis cs E && zfw E r (i+1) rs
  | _,_ => false
def zef (E:List V7) (r1 r2 : V7) (i1 i2 : Nat) : Nat→List (Int × List Int)→Bool
  | 7,[] => true
  | i,(d,cs) :: rs => (d > 0) && (((V7.basis i).sub ((V7.basis i1).smul (r1.get i))).sub ((V7.basis i2).smul (r2.get i))).smul d == zis cs E && zef E r1 r2 i1 i2 (i+1) rs
  | _,_ => false
def zg2 (n:Nat) (idxs:List Nat) : Bool:=idxs.length == n && (List.range n).all (fun i => idxs.contains i)
def zh6 : List (Nat × Nat × Int × List Int)→List Nat
  | [] => []
  | (i1,i2,_,_) :: ps => i1 :: i2 :: zh6 ps
def zfi (rec:List V7→CT→Bool) (forms:List V7) (E:List V7) (piv:Nat) : List Nat→List (Nat × CT)→Bool
  | [],[] => true
  | o :: os,chs =>
    let diff:=(zij forms piv).sub (zij forms o)
    if diff.isSignDef then zfi rec forms E piv os chs
    else match chs with
      | (o',ch) :: chs' => (o == o') && rec (E ++ [diff]) ch && zfi rec forms E piv os chs'
      | [] => false
  | [],_ :: _ => false
def ziv : Nat→List V7→List V7→CT→Bool
  | 0,_,_,_ => false
  | _+1,_,E,CT.dead cs => (zis cs E).isSignDef
  | _+1,_,E,CT.ray r bez rows => (r.x0 > 0) && (bez.dot r == 1) && zfw E r 0 rows
  | _+1,_,E,CT.plane r1 r2 i1 i2 rows => (i1 < 7) && (i2 < 7) && zef E r1 r2 i1 i2 0 rows
  | fuel+1,forms,E,CT.branch pairs piv rest children =>
    zg2 forms.length (zh6 pairs ++ piv :: rest) &&
    zgv forms E pairs &&
    zfi (ziv fuel forms) forms E piv rest children
def zim : List V7:=[⟨1,0,0,0,0,0,0⟩,⟨1,1,0,0,0,0,0⟩,⟨1,1,1,0,0,0,0⟩,⟨1,1,1,1,0,0,0⟩,⟨1,1,1,1,1,0,0⟩,⟨1,1,1,1,1,1,0⟩,⟨0,1,0,0,0,0,0⟩,⟨0,1,1,0,0,0,0⟩,⟨0,1,1,1,0,0,0⟩,⟨0,1,1,1,1,0,0⟩,⟨0,1,1,1,1,1,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,1,1,0,0,0⟩,⟨0,0,1,1,1,0,0⟩,⟨0,0,1,1,1,1,0⟩,⟨0,0,0,1,0,0,0⟩,⟨0,0,0,1,1,0,0⟩,⟨0,0,0,1,1,1,0⟩,⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0⟩,⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,1⟩]
def zil : List V7:=[⟨1,0,0,0,0,0,0⟩,⟨1,1,0,0,0,0,0⟩,⟨1,1,1,0,0,0,0⟩,⟨1,1,1,1,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,⟨0,1,1,0,0,0,0⟩,⟨0,1,1,1,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,1,1,0,0,0⟩,⟨0,0,0,1,0,0,0⟩,⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0⟩,⟨0,0,0,0,1,1,1⟩,⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,1,1⟩,⟨0,0,0,0,0,0,1⟩]
def zin : List V7:=[⟨1,0,0,0,0,0,0⟩,⟨1,1,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,1,1,0,0,0⟩,⟨0,0,1,1,1,0,0⟩,⟨0,0,1,1,1,1,0⟩,⟨0,0,1,1,1,1,1⟩,⟨0,0,0,1,0,0,0⟩,⟨0,0,0,1,1,0,0⟩,⟨0,0,0,1,1,1,0⟩,⟨0,0,0,1,1,1,1⟩,⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,1,0⟩,⟨0,0,0,0,1,1,1⟩,⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,1,1⟩,⟨0,0,0,0,0,0,1⟩]
inductive DT where
  | d (cs:List Int)
  | r (r bez : V7) (rows:List (Int × List Int))
  | p (r1 r2 : V7) (i1 i2 : Nat) (rows:List (Int × List Int))
  | c (ad:List (Nat × Nat × Int × List Int)) (piv:Nat) (rest:List Nat) (chs:List (Nat × DT))
  | b (dr:List Nat) (ad:List (Nat × Nat × Int × List Int)) (piv:Nat) (rest:List Nat) (chs:List (Nat × DT))
abbrev DT.q (a b : Nat) (cs:List Int) : Nat × Nat × Int × List Int:=(a,b,1,cs)
def dropIdx {α : Type} (dr:List Nat) : Nat→List α→List α
  | _,[] => []
  | i,x :: xs => if dr.contains i then dropIdx dr (i+1) xs else x :: dropIdx dr (i+1) xs
mutual
def expDT (acc:List (Nat × Nat × Int × List Int)) : DT→CT
  | DT.d cs => CT.dead cs
  | DT.r r bez rows => CT.ray r bez rows
  | DT.p r1 r2 i1 i2 rows => CT.plane r1 r2 i1 i2 rows
  | DT.c ad piv rest chs =>
    let ps:=ad ++ acc
    CT.branch ps piv rest (expDTs ps chs)
  | DT.b dr ad piv rest chs =>
    let ps:=ad ++ dropIdx dr 0 acc
    CT.branch ps piv rest (expDTs ps chs)
def expDTs (acc:List (Nat × Nat × Int × List Int)) : List (Nat × DT)→List (Nat × CT)
  | [] => []
  | (o,t) :: ts => (o,expDT acc t) :: expDTs acc ts
end
def zjg : CT:=open DT in expDT [] (c [q 21 5 [-1]] 4 [0,6,1,11,7,2,15,12,8,3,18,16,13,9,20,19,17,14,10] [(20,c [q 20 4 [0,-1]] 10 [0,6,1,11,7,2,15,12,8,3,18,16,13,9,19,17,14] [(0,d [0,1,1]),(1,d [0,1,1]),(2,d [0,1,1]),(3,d [0,1,1])]),(19,c [q 20 3 [0,-1],q 19 4 [0,-1]] 10 [0,6,1,11,7,2,15,12,8,18,16,13,9,17,14] [(0,d [0,1,1]),(1,d [0,1,1]),(2,d [0,1,1])]),(17,c [q 20 2 [0,-1],q 17 4 [0,-1]] 10 [0,6,1,11,7,15,12,8,3,18,19,16,13,9,14] [(0,d [0,1,1]),(1,d [0,1,1]),(3,d [0,1,1])]),(14,c [q 20 1 [0,-1],q 14 4 [0,-1]] 10 [0,6,11,7,2,15,12,8,3,18,19,16,17,13,9] [(0,d [0,1,1]),(2,d [0,1,1]),(3,d [0,1,1])]),(10,c [q 20 0 [0,-1],q 10 4 [0,-1]] 9 [6,1,11,7,2,15,12,8,3,18,19,16,17,13,14] [(1,b [0] [q 20 13 [0,-1,-1],q 9 1 [0,0,1]] 3 [11,15,12,18,16,0,19,17,14,6,7,8,2] [(18,d [0,0,1,1]),(16,d [0,0,1,1]),(19,c [q 18 8 [0,1,0,-1],q 19 3 [0,0,0,-1]] 14 [11,15,12,6,7,16,0,2,17] [(6,d [0,-1,0,1,1]),(7,d [0,-1,0,1,1]),(0,d [0,0,-1,0,1]),(2,d [0,0,0,1,1])]),(17,c [q 18 7 [0,1,0,-1],q 16 8 [0,1,0,-1],q 19 2 [0,0,0,-1],q 17 3 [0,0,0,-1]] 14 [11,6,15,12,0] [(6,d [0,-1,0,1,1]),(0,d [0,0,-1,0,1])]),(14,b [1] [q 18 6 [0,1,0,-1],q 8 0 [0,-1,1,1],q 19 9 [0,0,-1,-1],q 14 3 [0,0,0,-1]] 1 [11,7,15,16,12,2,17] [(11,d [0,1,1,-1,1]),(7,d [0,0,1,0,1]),(15,d [0,1,1,-1,1]),(16,d [0,1,1,-1,1]),(12,d [0,1,1,-1,1]),(17,d [0,0,0,1,-1])])]),(2,b [0] [q 20 16 [0,-1,-1],q 9 2 [0,0,1]] 3 [15,18,0,19,17,6,1,11,12,13,14,7,8] [(18,d [0,0,1,1]),(19,c [q 18 8 [0,1,0,-1],q 19 3 [0,0,0,-1]] 14 [15,6,11,12,7,0,1,13,17] [(6,d [0,-1,0,1,1]),(7,d [0,-1,0,1,1]),(0,d [0,0,-1,0,1]),(1,d [0,0,0,1,1])]),(17,b [1] [q 18 7 [0,1,0,-1],q 8 0 [0,-1,1,1],q 19 9 [0,0,-1,-1],q 17 3 [0,0,0,-1]] 14 [6,11,15,12,1,13,2] [(6,d [0,-1,0,1,1]),(1,d [0,0,0,1,1]),(2,d [0,0,0,1,1])]),(13,d [0,0,1,1]),(14,c [q 18 6 [0,1,0,-1],q 19 1 [0,0,0,-1],q 13 8 [0,1,0,-1],q 14 3 [0,0,0,-1]] 15 [0,17,11,7,12] [(0,d [0,0,1,0,-1]),(11,b [5] [q 15 11 [0,0,0,0,1],q 7 0 [0,-1,1,1,-1],q 17 9 [0,0,-1,-1,1]] 12 [2] [(2,d [0,1,1,-1,0,-1])]),(7,c [q 15 7 [0,0,0,0,1]] 11 [0,12,17] [(0,d [0,1,1,-1,-1,-1]),(17,d [0,1,0,-1,-1,-1])])])]),(3,b [0] [q 20 18 [0,-1,-1],q 9 3 [0,0,1]] 14 [0,19,6,1,11,7,2,15,16,17,12,13,8] [(0,d [0,0,-1,1]),(6,c [q 14 6 [0,0,0,1]] 2 [0,19,11,15,16,17,12,13,1,7,8] [(19,d [0,-1,0,1,1]),(15,d [0,-2,-1,1,1]),(16,d [0,-1,0,1,1]),(17,d [0,-1,0,1,1]),(12,d [0,-2,-1,1,1]),(13,d [0,-1,0,1,1]),(8,c [q 15 0 [0,0,0,0,-1],q 19 16 [0,-1,0,0,1],q 8 2 [0,0,0,0,-1]] 11 [17,12,13,1,7] [(17,c [q 17 11 [0,0,0,0,0,-1]] 12 [13,1,7] [(1,d [0,1,-1,1,0,0,-1]),(7,d [0,2,-2,1,1,-1,-1])]),(1,d [0,-3,-1,1,1,-1])])]),(1,c [q 13 6 [0,1,0,1],q 14 1 [0,0,0,1]] 2 [0,19,11,15,16,17,12,7,8] [(19,d [0,0,0,1,1]),(15,d [0,-1,-1,1,1]),(16,d [0,0,0,1,1]),(17,d [0,0,0,1,1]),(12,d [0,-1,-1,1,1]),(8,c [q 15 0 [0,0,0,0,-1],q 19 16 [0,-1,0,0,1],q 8 2 [0,0,0,0,-1]] 11 [17,12,7] [(17,c [q 17 11 [0,0,0,0,0,-1]] 12 [7] [(7,d [0,2,-2,1,1,-1,-1])])])]),(7,c [q 17 6 [0,0,0,1],q 14 7 [0,0,0,1]] 2 [0,19,15,16,1,11,12,13,8] [(19,d [0,-1,0,1,1]),(15,d [0,-2,-1,1,1]),(16,d [0,-1,0,1,1]),(12,d [0,-2,-1,1,1]),(13,d [0,-1,0,1,1]),(8,c [q 15 0 [0,0,0,0,-1],q 19 16 [0,-1,0,0,1],q 8 2 [0,0,0,0,-1]] 11 [1,12,13] [(1,c [q 11 1 [0,0,0,0,0,1]] 12 [13] [])])]),(2,c [q 16 6 [0,1,0,1],q 17 1 [0,0,0,1],q 13 7 [0,1,0,1],q 14 2 [0,0,0,1]] 8 [0,19,15,11,12] [(0,d [0,1,-1,1,1]),(19,c [q 19 8 [0,0,0,0,-1]] 12 [15,11,0] [(0,d [0,0,0,1,1,-1])])]),(8,c [q 19 6 [0,0,0,1],q 14 8 [0,0,0,1]] 0 [1,11,7,2,15,16,17,12,13] [(11,c [q 11 0 [0,0,0,0,-1],q 7 1 [0,0,0,0,-1],q 16 12 [0,0,1,0,1],q 17 13 [0,-1,0,0,1]] 2 [15] [(15,r ⟨1,2,1,4,1,1,10⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,1,-1]),(1,[0,0,0,0,-1]),(1,[0,-1,1,-1,-1,-1]),(1,[0,0,1]),(1,[0,-1]),(1,[-1,-3,3,-2,-2,-1])])]),(7,d [0,0,-1,1,-1]),(15,b [0] [q 15 0 [0,0,0,0,-1],q 19 16 [0,-1,0,0,1],q 17 1 [0,0,0,1,-1],q 13 7 [0,1,0,1,-1]] 2 [6,11,12] [(12,d [0,-1,-1,1,-1,1])]),(16,d [0,0,-1,0,-1]),(17,d [0,0,-1,0,-1]),(12,b [0] [q 12 0 [0,0,0,0,-1],q 19 13 [0,-1,0,0,1]] 2 [11,15,16,6,7,17,1] [(15,d [0,-1,-1,1,-1,1]),(16,d [0,0,0,1,-1,1]),(17,d [0,0,0,1,-1,1])]),(13,d [0,0,-1,0,-1])])]),(19,b [0] [q 20 8 [0,0,-1],q 19 9 [0,0,-1]] 14 [6,11,7,15,12,0,1,2,3,18,16,13,17] [(6,d [0,0,1,1]),(7,d [0,0,1,1]),(0,d [0,1,0,1]),(1,c [q 13 6 [0,1,0,1],q 14 1 [0,0,0,1]] 3 [11,15,12,18,16,7,0,17,2] [(18,d [0,0,0,1,1]),(16,d [0,0,0,1,1]),(17,d [0,0,0,1,1])]),(2,c [q 16 6 [0,1,0,1],q 13 7 [0,1,0,1],q 17 1 [0,0,0,1],q 14 2 [0,0,0,1]] 3 [15,18,11,12,0] [(18,d [0,0,0,1,1])]),(3,b [0] [q 18 6 [0,1,0,1],q 20 13 [0,-1,-1,-1],q 8 0 [0,-1,1],q 14 3 [0,0,0,1]] 1 [11,7,15,16,12,2,17] [(11,d [0,1,1,2,1]),(7,d [0,0,1,1,1]),(15,d [0,1,1,2,1]),(16,d [0,1,1,2,1]),(12,d [0,1,1,2,1]),(17,d [0,0,0,-1,-1])])]),(17,b [0] [q 20 7 [0,0,-1],q 17 9 [0,0,-1]] 14 [6,11,0,1,2,15,12,8,3,18,19,16,13] [(6,d [0,0,1,1]),(0,d [0,1,0,1]),(1,c [q 13 6 [0,1,0,1],q 14 1 [0,0,0,1]] 3 [11,15,12,18,16,0,8,19,2] [(18,d [0,0,0,1,1]),(16,d [0,0,0,1,1]),(19,d [0,0,0,1,1])]),(2,b [0] [q 16 6 [0,1,0,1],q 20 13 [0,-1,-1,-1],q 7 0 [0,-1,1],q 14 2 [0,0,0,1]] 3 [15,18,11,12,8,19,1] [(18,d [0,0,0,1,1]),(19,d [0,0,0,1,1])]),(8,d [0,0,1,1]),(3,c [q 18 6 [0,1,0,1],q 19 1 [0,0,0,1],q 13 8 [0,1,0,1],q 14 3 [0,0,0,1]] 11 [0,2,15,16,12] [(0,d [0,0,1,1,-1]),(15,b [4] [q 15 11 [0,0,0,0,-1],q 20 16 [0,-1,-1,-1,1],q 7 0 [0,-1,1]] 12 [2] [(2,d [0,1,1,2,-1,-1])]),(16,c [q 16 11 [0,0,0,0,-1]] 15 [0,12,2] [(0,d [0,0,1,1,-1,-1]),(2,d [0,0,0,1,-1,-1])])])]),(14,b [0] [q 20 6 [0,0,-1],q 14 9 [0,0,-1]] 3 [0,1,11,7,2,15,12,8,18,19,16,17,13] [(18,c [q 18 3 [0,0,0,-1]] 16 [0,1,11,7,2,15,12,8,19,17,13] [(0,d [0,0,-1,1,1]),(1,d [0,0,0,1,1]),(11,d [0,-1,-1,1,1]),(7,d [0,-1,0,1,1]),(2,d [0,0,0,1,1]),(12,d [0,-1,-1,1,1]),(8,d [0,-1,0,1,1]),(19,b [1] [q 20 15 [0,0,0,0,-1],q 6 0 [0,-1,1],q 12 7 [0,0,-1,0,1],q 8 2 [0,-1,0,0,1],q 19 16 [0,0,0,0,-1]] 11 [1,17,13] [(1,c [q 11 1 [0,0,0,0,0,1]] 17 [13] [(13,d [0,0,-1,0,0,-1,-1])]),(17,d [0,-1,-1,1,-2,-1])])]),(19,c [q 18 8 [0,1,0,-1],q 19 3 [0,0,0,-1]] 17 [0,1,11,7,2,15,12,16,13] [(0,d [0,1,0,0,1]),(1,d [0,0,0,1,1]),(11,d [0,-1,-1,1,1]),(7,d [0,-1,0,1,1]),(2,d [0,0,0,1,1]),(12,d [0,-1,-1,1,1]),(13,b [2] [q 20 11 [0,0,0,0,1],q 6 0 [0,-1,1],q 7 1 [0,-1,0,0,-1],q 17 13 [0,0,0,0,1]] 15 [2,12,16] [(2,c [q 15 2 [0,0,0,0,0,1]] 12 [16] [(16,d [0,2,-2,1,1,-1,-1])])])]),(16,c [q 18 2 [0,0,0,-1],q 16 3 [0,0,0,-1]] 17 [0,1,11,7,19,15,12,8,13] [(0,d [0,1,0,0,1]),(1,d [0,0,0,1,1]),(11,d [0,-1,-1,1,1]),(7,d [0,-1,0,1,1]),(12,d [0,-1,-1,1,1]),(8,d [0,-1,0,1,1]),(13,b [2] [q 20 11 [0,0,0,0,1],q 6 0 [0,-1,1],q 7 1 [0,-1,0,0,-1],q 17 13 [0,0,0,0,1]] 15 [19,12,8] [(19,c [q 19 15 [0,0,0,0,0,-1]] 12 [8] [])])]),(17,c [q 18 7 [0,1,0,-1],q 19 2 [0,0,0,-1],q 16 8 [0,1,0,-1],q 17 3 [0,0,0,-1]] 13 [0,1,11,15,12] [(0,d [0,0,-1,1,1]),(1,c [q 13 1 [0,0,0,0,1]] 12 [11,15,0] [(0,d [0,-1,0,1,1,-1])])]),(13,c [q 18 1 [0,0,0,-1],q 13 3 [0,0,0,-1]] 0 [19,11,7,2,15,16,17,12,8] [(19,d [0,0,-1,1,-1]),(11,b [0,1,2] [q 20 11 [0,-1,0,0,1],q 6 0 [0,-1,1],q 18 7 [0,0,0,-1,1],q 19 2 [0,-1,0,-1,1],q 16 8 [0,0,0,-1,1],q 17 13 [0,-1,0,0,1]] 3 [1,15,12] []),(7,d [0,1,-1,0,-1]),(15,b [2] [q 20 15 [0,-1,0,0,1],q 6 0 [0,-1,1],q 19 16 [0,-1,0,0,1],q 12 7 [0,1,-1,0,-1],q 8 2 [0,0,0,0,-1]] 17 [11] [(11,r ⟨1,1,4,1,2,1,10⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,1]),(1,[0,-2,1,-1,-1,-1]),(1,[0,0,0,0,-1]),(1,[0,-1,1,-1]),(1,[0,-1]),(1,[-1,-5,3,-2,-2,-1])])]),(16,d [0,0,-1,1,-1]),(17,d [0,1,0,0,-1]),(12,b [0,1,2] [q 20 12 [0,-1,0,0,1],q 6 0 [0,-1,1],q 18 8 [0,0,0,-1,1],q 19 13 [0,-1,0,0,1]] 3 [11,15,7,1,2,16,17] [(16,d [0,0,0,-1,0,1]),(17,d [0,1,0,1,-1,-1])]),(8,d [0,1,-1,0,-1])])])])])
def zi5 : CT:=open DT in expDT [] (c [q 12 3 [-1]] 2 [0,4,1,7,5,10,13,11,15,14,9,8,6] [(10,c [q 10 2 [0,-1],q 14 9 [-1,1]] 6 [0,4,1,7,5,13,11,15,8] [(0,c [q 6 0 [0,0,1]] 1 [4,7,5,13,15,8,11] [(7,d [0,0,1,1]),(5,d [0,0,1,1]),(13,d [-1,1,1,1]),(15,d [-1,1,1,1]),(8,d [0,0,1,1]),(11,d [0,1,0,-1])]),(1,c [q 8 0 [0,0,1],q 6 1 [0,0,1]] 11 [7,13,15,4,5] [(7,d [0,1,0,1]),(15,d [-1,2,1,1]),(4,d [0,1,0,1]),(5,d [0,1,0,1])]),(13,d [-1,1,1]),(11,c [q 15 0 [-1,0,1],q 11 6 [0,0,-1]] 4 [1,7,5,13,8] [(7,c [q 7 4 [0,0,0,-1]] 8 [1,5,13] [(1,d [0,1,-1,1,1]),(5,c [q 8 5 [0,0,0,0,1]] 13 [1] [(1,d [-2,1,1,0,1,-1])]),(13,d [-1,1,-1,1,2])]),(13,b [2] [q 13 4 [0,0,0,-1],q 10 8 [0,0,-1,1]] 2 [1,7,5] []),(8,c [q 8 4 [0,0,0,-1]] 7 [13,1,5] [(13,c [q 13 7 [0,0,0,0,-1]] 1 [5] [(5,r ⟨1,3,1,2,5,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,-1,1,1,-1,-2]),(1,[0,0,0,0,0,-1]),(1,[0,-1,1,0,-1,-1]),(1,[0,-2,1,1,-1,-3]),(1,[0,0,0,0,-1,-1]),(1,[-1,0,1])])]),(1,d [-1,0,1,-1,-1])])]),(15,d [-1,1,1])]),(13,c [q 13 2 [0,-1]] 6 [0,4,1,7,5,10,11,15,14,9,8] [(0,c [q 6 0 [0,0,1]] 1 [4,7,5,10,15,9,8,11,14] [(7,d [0,0,1,1]),(5,d [0,0,1,1]),(10,d [-1,1,1,1]),(15,d [-1,1,1,1]),(9,d [0,0,1,1]),(8,d [0,0,1,1]),(11,d [0,1,0,-1]),(14,d [0,1,0,-1])]),(1,c [q 8 0 [0,0,1],q 6 1 [0,0,1]] 11 [7,10,15,9,4,5,14] [(7,d [0,1,0,1]),(15,d [-1,2,1,1]),(9,d [0,1,1,1]),(4,d [0,1,0,1]),(5,d [0,1,0,1]),(14,c [q 15 10 [0,0,0,-1],q 14 11 [0,0,0,-1]] 5 [9,7,4] [(9,c [q 9 5 [0,0,0,0,-1]] 7 [4] [(4,r ⟨3,1,1,2,1,5,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,0,1,0,1,-2]),(1,[0,0,1,0,1,1]),(1,[0,0,2,0,-1,-1]),(2,[-3,3,2,3,-1,-1]),(1,[0,-3,2,0,2,-1]),(2,[-3,3,2,-3,-1,-1])])])])]),(10,d [-1,1,1]),(11,c [q 15 0 [-1,0,1],q 11 6 [0,0,-1]] 14 [4,1,7,5,10,9,8] [(4,d [-1,1,1,1]),(1,d [0,1,0,1]),(7,d [-1,1,1,1]),(5,d [-1,1,1,1]),(10,c [q 14 10 [0,0,0,1]] 8 [4,1,7,5,9] [(4,d [-2,2,1,1,1]),(1,d [-1,2,0,1,1]),(5,d [-2,2,1,1,1])]),(9,b [2] [q 13 10 [1,-1,0,1],q 14 9 [0,0,0,1]] 2 [4,1,7,5,8] [(8,d [0,1,0,1,-1])]),(8,c [q 10 1 [-1,0,0,-1],q 14 8 [0,0,0,1]] 5 [4,9,7] [(9,c [q 9 5 [0,0,0,0,-1]] 7 [4] [(4,r ⟨1,2,2,4,3,5,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-1,-1,1,-1,1,-1]),(1,[-1,-1,1,-1,1]),(1,[-2,-2,2,-2,1,-1]),(1,[-2,-1,1,-2,1,-1]),(1,[-2,-3,2,-2,2,-1]),(1,[-1,0,1])])])])]),(15,d [-1,1,1]),(14,c [q 10 0 [-1,0,1],q 14 6 [0,0,-1]] 11 [4,1,7,5,15,9,8] [(4,d [-1,1,1,1]),(1,d [0,1,0,1]),(7,d [-1,1,1,1]),(5,d [-1,1,1,1]),(15,c [q 15 11 [0,0,0,-1]] 8 [4,1,7,5,9] [(4,d [-2,2,1,1,1]),(1,d [-1,2,0,1,1]),(5,d [-2,2,1,1,1])]),(9,b [2] [q 15 13 [-1,1,0,-1],q 11 9 [0,0,0,1]] 2 [4,1,7,5,8] [(8,d [0,1,0,1,-1])]),(8,c [q 15 1 [-1,0,0,-1],q 11 8 [0,0,0,1]] 5 [4,9,7] [(9,c [q 9 5 [0,0,0,0,-1]] 7 [4] [(4,r ⟨1,2,2,4,1,5,3⟩ ⟨0,0,0,0,1,0,0⟩ [(1,[]),(1,[-1,-1,1,-1,1,-1]),(1,[-1,-1,1,-1,1]),(1,[-2,-2,2,-2,1,-1]),(1,[-1,0,1]),(1,[-2,-3,2,-2,2,-1]),(1,[-2,-1,1,-2,1,-1])])])])])]),(11,c [q 11 2 [0,-1],q 15 9 [-1,1]] 6 [0,4,1,10,13,7,5,14,8] [(0,c [q 6 0 [0,0,1]] 1 [4,7,5,10,13,8,14] [(7,d [-1,1,1,1]),(5,d [-1,1,1,1]),(10,c [q 13 7 [0,-1,0,1],q 14 8 [-1,0,0,1],q 10 1 [0,0,0,-1]] 4 [5] []),(13,c [q 10 7 [0,-1,0,1],q 13 1 [0,0,0,-1]] 14 [4,5,8] [(4,d [0,0,0,1,1]),(5,d [-1,1,1,1,1]),(8,d [0,0,1,1,1])]),(8,d [0,0,1,1]),(14,c [q 10 8 [-1,0,0,1],q 14 1 [0,0,0,-1]] 5 [4,7,13] [(13,d [-1,1,1,1,-1])])]),(1,c [q 8 0 [0,0,1],q 6 1 [0,0,1]] 5 [7,10,13,14,4] [(10,b [0] [q 13 8 [0,-1,-1,1],q 10 5 [0,0,0,-1]] 7 [0,14,4] [(0,d [-1,1,1,0,-1]),(14,d [-1,2,1,-1,-1]),(4,c [q 7 4 [0,0,0,0,1]] 0 [14] [(14,d [0,1,0,-1,0,-1])])]),(13,b [0,1] [q 10 8 [0,-1,-1,1],q 13 5 [0,0,0,-1],q 14 6 [-1,1,0,-1]] 1 [7,0,4] [(7,d [-1,1,1,0,1])]),(14,c [q 14 5 [0,0,0,-1]] 7 [10,4,13] [(10,d [-1,2,1,-1,-1]),(4,c [q 7 4 [0,0,0,0,1]] 10 [13] [(13,r ⟨4,3,3,1,5,5,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-2,1,2,2,-3,-1]),(1,[-2,1,2,2,1,-1]),(1,[2,-1,2,-2,-1,1]),(1,[-2,-1,2,2,-1,1]),(1,[-2,-1,2,2,-1,-3]),(1,[-2,3,2,-2,-1,1])])]),(13,b [0,1,2] [q 13 7 [0,0,0,0,-1],q 14 8 [-1,1,0,0,-1],q 5 0 [-1,1,1,1,-1],q 10 6 [0,-1,-1,0,1]] 4 [1] [])])]),(10,c [q 14 0 [-1,0,1],q 10 6 [0,0,-1]] 4 [13,1,7,8,5] [(13,c [q 13 4 [0,0,0,-1]] 7 [1,5,8] [(1,c [q 7 1 [0,0,0,0,1]] 5 [8] [(8,r ⟨2,1,3,1,5,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,-1,1,1,0,1]),(1,[0,-1,1,1,2,1]),(1,[0,-1,1,1,0,-1]),(1,[0,-3,1,3,2,1]),(1,[0,-1,1,-1,0,1]),(1,[-2,1,1,1,0,-1])])])]),(7,c [q 7 4 [0,0,0,-1]] 1 [13,8,5] [(13,d [-1,-1,1,-1,2]),(8,d [0,-1,1,-1,1]),(5,b [0,1] [q 14 7 [-1,0,1,0,1],q 4 0 [0,0,0,1,-1],q 5 1 [0,0,0,0,-1]] 13 [8] [(8,d [-2,1,1,0,1,-1])])]),(8,c [q 8 4 [0,0,0,-1]] 7 [13,1,5] [(13,b [0,1] [q 13 7 [0,0,0,0,-1],q 14 8 [-1,1,0,0,-1],q 4 0 [0,-1,1,1,1]] 5 [1] [(1,d [-1,0,1,0,1,-1])]),(1,d [-1,1,0,-1,-1])])]),(13,c [q 13 6 [0,0,-1]] 14 [10,0,4,1,7,8,5] [(10,c [q 14 10 [0,0,0,1]] 1 [4,7,8,5,0] [(7,d [-2,1,2,1,1]),(8,d [-1,0,2,1,1]),(5,d [-2,1,2,1,1])]),(0,b [0] [q 13 10 [1,0,-1,1],q 14 0 [0,0,0,1]] 6 [4,7,8,5,1] [(1,d [0,0,1,1,-1])]),(4,d [-1,1,1,1]),(1,c [q 10 8 [-1,0,0,-1],q 14 1 [0,0,0,1]] 5 [7,0,4] [(0,c [q 5 0 [0,0,0,0,1]] 4 [7] [(7,r ⟨4,2,2,1,3,5,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,0,0,0,2,2]),(1,[0,0,0,0,2,-2]),(1,[2,-2,2,2,-1,1]),(1,[-2,-2,2,-2,1,-1]),(1,[2,-2,-2,2,3,1]),(1,[-2,2,2,2,-1,1])])])]),(7,d [-1,1,1,1]),(8,d [0,0,1,1]),(5,d [-1,1,1,1])]),(14,c [q 10 0 [-1,0,1],q 13 5 [1,-1,-1],q 14 6 [0,0,-1]] 4 [1,7,8] [(7,c [q 7 4 [0,0,0,-1]] 1 [8] [(8,p ⟨0,1,1,0,0,2,0⟩ ⟨1,0,0,1,1,0,1⟩ 1 0 [(1,[]),(1,[]),(1,[0,0,0,-1]),(1,[0,0,0,1,-1]),(1,[-1,0,1]),(1,[1,-1,-1,-1]),(1,[-1,1,0,1,-1])])]),(8,c [q 8 4 [0,0,0,-1]] 7 [1] [(1,d [-2,1,1,-1,-1])])])]),(15,c [q 15 2 [0,-1],q 11 9 [-1,1]] 6 [0,4,1,7,5,10,13,14,8] [(0,c [q 6 0 [0,0,1]] 1 [4,7,5,10,13,8,14] [(7,d [0,0,1,1]),(5,d [0,0,1,1]),(10,d [-1,1,1,1]),(13,d [-1,1,1,1]),(8,d [0,0,1,1]),(14,d [0,1,0,-1])]),(1,c [q 8 0 [0,0,1],q 6 1 [0,0,1]] 14 [7,10,13,4,5] [(7,d [0,1,0,1]),(10,d [-1,2,1,1]),(4,d [0,1,0,1]),(5,d [0,1,0,1])]),(10,d [-1,1,1]),(13,d [-1,1,1]),(14,c [q 10 0 [-1,0,1],q 14 6 [0,0,-1]] 4 [1,7,5,13,8] [(7,c [q 7 4 [0,0,0,-1]] 8 [1,5,13] [(1,d [0,1,-1,1,1]),(5,c [q 8 5 [0,0,0,0,1]] 13 [1] [(1,d [-2,1,1,0,1,-1])]),(13,d [-1,1,-1,1,2])]),(13,b [2] [q 13 4 [0,0,0,-1],q 15 8 [0,0,-1,1]] 2 [1,7,5] []),(8,c [q 8 4 [0,0,0,-1]] 7 [13,1,5] [(13,c [q 13 7 [0,0,0,0,-1]] 1 [5] [(5,r ⟨1,3,1,2,1,1,5⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,1,1,-1,-2]),(1,[0,0,0,0,0,-1]),(1,[0,-1,1,0,-1,-1]),(1,[-1,0,1]),(1,[0,0,0,0,-1,-1]),(1,[0,-2,1,1,-1,-3])])]),(1,d [-1,0,1,-1,-1])])])]),(14,c [q 14 2 [0,-1],q 10 9 [-1,1]] 6 [0,4,1,13,15,7,5,11,8] [(0,c [q 6 0 [0,0,1]] 1 [4,7,5,13,15,8,11] [(7,d [-1,1,1,1]),(5,d [-1,1,1,1]),(13,c [q 15 7 [0,-1,0,1],q 13 1 [0,0,0,-1]] 11 [4,5,8] [(4,d [0,0,0,1,1]),(5,d [-1,1,1,1,1]),(8,d [0,0,1,1,1])]),(15,c [q 13 7 [0,-1,0,1],q 11 8 [-1,0,0,1],q 15 1 [0,0,0,-1]] 4 [5] []),(8,d [0,0,1,1]),(11,c [q 15 8 [-1,0,0,1],q 11 1 [0,0,0,-1]] 5 [4,7,13] [(13,d [-1,1,1,1,-1])])]),(1,c [q 8 0 [0,0,1],q 6 1 [0,0,1]] 5 [7,13,11,15,4] [(13,b [0,1] [q 15 8 [0,-1,-1,1],q 13 5 [0,0,0,-1],q 11 6 [-1,1,0,-1]] 1 [7,0,4] [(7,d [-1,1,1,0,1])]),(11,c [q 11 5 [0,0,0,-1]] 7 [15,4,13] [(15,d [-1,2,1,-1,-1]),(4,c [q 7 4 [0,0,0,0,1]] 15 [13] [(13,r ⟨4,3,3,1,1,5,5⟩ ⟨0,0,0,0,1,0,0⟩ [(1,[]),(1,[-2,1,2,2,-3,-1]),(1,[-2,1,2,2,1,-1]),(1,[2,-1,2,-2,-1,1]),(1,[-2,3,2,-2,-1,1]),(1,[-2,-1,2,2,-1,-3]),(1,[-2,-1,2,2,-1,1])])]),(13,b [0,1,2] [q 13 7 [0,0,0,0,-1],q 11 8 [-1,1,0,0,-1],q 5 0 [-1,1,1,1,-1],q 15 6 [0,-1,-1,0,1]] 4 [1] [])]),(15,b [0] [q 13 8 [0,-1,-1,1],q 15 5 [0,0,0,-1]] 7 [0,11,4] [(0,d [-1,1,1,0,-1]),(11,d [-1,2,1,-1,-1]),(4,c [q 7 4 [0,0,0,0,1]] 0 [11] [(11,d [0,1,0,-1,0,-1])])])]),(13,c [q 13 6 [0,0,-1]] 11 [15,0,4,1,7,8,5] [(15,c [q 15 11 [0,0,0,-1]] 1 [4,7,8,5,0] [(7,d [-2,1,2,1,1]),(8,d [-1,0,2,1,1]),(5,d [-2,1,2,1,1])]),(0,b [0] [q 15 13 [-1,0,1,-1],q 11 0 [0,0,0,1]] 6 [4,7,8,5,1] [(1,d [0,0,1,1,-1])]),(4,d [-1,1,1,1]),(1,c [q 15 8 [-1,0,0,-1],q 11 1 [0,0,0,1]] 5 [7,0,4] [(0,c [q 5 0 [0,0,0,0,1]] 4 [7] [(7,r ⟨4,2,2,1,1,5,3⟩ ⟨0,0,0,0,1,0,0⟩ [(1,[]),(1,[0,0,0,0,2,2]),(1,[0,0,0,0,2,-2]),(1,[2,-2,2,2,-1,1]),(1,[-2,2,2,2,-1,1]),(1,[2,-2,-2,2,3,1]),(1,[-2,-2,2,-2,1,-1])])])]),(7,d [-1,1,1,1]),(8,d [0,0,1,1]),(5,d [-1,1,1,1])]),(15,c [q 11 0 [-1,0,1],q 15 6 [0,0,-1]] 4 [13,1,7,8,5] [(13,c [q 13 4 [0,0,0,-1]] 7 [1,5,8] [(1,c [q 7 1 [0,0,0,0,1]] 5 [8] [(8,r ⟨2,1,3,1,1,1,5⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,1,1,0,1]),(1,[0,-1,1,1,2,1]),(1,[0,-1,1,1,0,-1]),(1,[-2,1,1,1,0,-1]),(1,[0,-1,1,-1,0,1]),(1,[0,-3,1,3,2,1])])])]),(7,c [q 7 4 [0,0,0,-1]] 1 [13,8,5] [(13,d [-1,-1,1,-1,2]),(8,d [0,-1,1,-1,1]),(5,b [0,1] [q 11 7 [-1,0,1,0,1],q 4 0 [0,0,0,1,-1],q 5 1 [0,0,0,0,-1]] 13 [8] [(8,d [-2,1,1,0,1,-1])])]),(8,c [q 8 4 [0,0,0,-1]] 7 [13,1,5] [(13,b [0,1] [q 13 7 [0,0,0,0,-1],q 11 8 [-1,1,0,0,-1],q 4 0 [0,-1,1,1,1]] 5 [1] [(1,d [-1,0,1,0,1,-1])]),(1,d [-1,1,0,-1,-1])])]),(11,c [q 15 0 [-1,0,1],q 13 5 [1,-1,-1],q 11 6 [0,0,-1]] 4 [1,7,8] [(7,c [q 7 4 [0,0,0,-1]] 1 [8] [(8,p ⟨0,1,1,0,0,2,0⟩ ⟨1,0,0,1,1,0,1⟩ 1 0 [(1,[]),(1,[]),(1,[0,0,0,-1]),(1,[0,0,0,1,-1]),(1,[-1,1,0,1,-1]),(1,[1,-1,-1,-1]),(1,[-1,0,1])])]),(8,c [q 8 4 [0,0,0,-1]] 7 [1] [(1,d [-2,1,1,-1,-1])])])]),(9,c [q 9 2 [0,-1]] 6 [0,4,1,10,13,11,7,5,15,14,8] [(0,d [0,1,1]),(1,d [0,1,1]),(10,c [q 14 0 [-1,0,1],q 10 6 [0,0,-1]] 8 [13,15,4,1,7,5,11] [(13,d [-1,1,1,1]),(15,d [-1,1,1,1]),(4,d [0,1,0,1]),(1,d [0,1,0,1]),(5,d [0,1,0,1]),(11,d [0,0,1,-1])]),(13,c [q 13 6 [0,0,-1]] 8 [10,15,0,4,1,7,5,11,14] [(10,d [-1,1,1,1]),(15,d [-1,1,1,1]),(0,d [0,1,0,1]),(4,d [0,1,0,1]),(1,d [0,1,0,1]),(5,d [0,1,0,1]),(11,d [0,0,1,-1]),(14,d [0,0,1,-1])]),(11,c [q 15 0 [-1,0,1],q 11 6 [0,0,-1]] 8 [4,1,10,7,5,13,14] [(4,d [-1,1,1,1]),(1,d [0,1,0,1]),(10,c [q 13 4 [0,0,-1,1],q 14 1 [-1,0,0,1],q 10 8 [0,0,0,-1]] 7 [5] []),(5,d [-1,1,1,1]),(13,c [q 10 4 [0,0,-1,1],q 13 8 [0,0,0,-1]] 14 [1,7,5] [(1,d [0,1,0,1,1]),(7,d [0,0,0,1,1]),(5,d [-1,1,1,1,1])]),(14,c [q 10 1 [-1,0,0,1],q 14 8 [0,0,0,-1]] 5 [4,7,13] [(13,d [-1,1,1,1,-1])])]),(15,c [q 11 0 [-1,0,1],q 15 6 [0,0,-1]] 8 [10,13,4,1,7,5,14] [(10,d [-1,1,1,1]),(13,d [-1,1,1,1]),(4,d [0,1,0,1]),(1,d [0,1,0,1]),(5,d [0,1,0,1]),(14,d [0,0,1,-1])]),(14,c [q 10 0 [-1,0,1],q 14 6 [0,0,-1]] 8 [4,1,13,11,7,5,15] [(4,d [-1,1,1,1]),(1,d [0,1,0,1]),(13,c [q 15 4 [0,0,-1,1],q 13 8 [0,0,0,-1]] 11 [1,7,5] [(1,d [0,1,0,1,1]),(7,d [0,0,0,1,1]),(5,d [-1,1,1,1,1])]),(11,c [q 15 1 [-1,0,0,1],q 11 8 [0,0,0,-1]] 5 [4,7,13] [(13,d [-1,1,1,1,-1])]),(5,d [-1,1,1,1]),(15,c [q 13 4 [0,0,-1,1],q 11 1 [-1,0,0,1],q 15 8 [0,0,0,-1]] 7 [5] [])])]),(8,c [q 9 1 [0,-1],q 8 2 [0,-1]] 6 [0,4,10,13,11,15,14,7,5] [(0,d [0,1,1]),(10,c [q 14 0 [-1,0,1],q 10 6 [0,0,-1]] 11 [13,15,4,7,5] [(15,d [-1,1,2,1]),(4,d [0,0,1,1]),(7,d [0,0,1,1]),(5,d [0,0,1,1])]),(13,c [q 13 6 [0,0,-1]] 11 [10,15,0,4,7,5,14] [(15,d [-1,1,2,1]),(0,d [0,1,1,1]),(4,d [0,0,1,1]),(7,d [0,0,1,1]),(5,d [0,0,1,1]),(14,c [q 15 10 [0,0,0,-1],q 14 11 [0,0,0,-1]] 5 [0,4,7] [(0,c [q 5 0 [0,0,0,0,1]] 4 [7] [(7,r ⟨2,1,1,3,1,5,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,0,0,0,1,1]),(1,[0,0,0,0,1,-1]),(1,[0,-2,0,0,1,1]),(1,[-1,0,1,1]),(1,[0,-2,-2,0,3,1]),(1,[-1,0,1,-1])])])])]),(11,c [q 15 0 [-1,0,1],q 11 6 [0,0,-1]] 5 [4,10,13,14,7] [(10,b [2] [q 13 9 [0,0,-1,1],q 10 5 [0,0,0,-1]] 4 [1,14,7] [(14,d [-1,1,2,-1,-1]),(7,c [q 7 4 [0,0,0,0,-1]] 1 [14] [(14,d [0,1,1,-1,0,-1])])]),(13,b [2,3] [q 10 9 [0,0,-1,1],q 13 5 [0,0,0,-1],q 14 8 [-1,1,1,-1]] 2 [4,1,7] []),(14,c [q 14 5 [0,0,0,-1]] 4 [10,7,13] [(10,d [-1,1,2,-1,-1]),(7,c [q 7 4 [0,0,0,0,-1]] 10 [13] [(13,r ⟨1,3,3,4,5,5,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-2,-1,1,2,1,-1]),(1,[-2,-1,1,2,0,-1]),(1,[-2,-2,1,2,1,-1]),(1,[-3,-2,1,3,1,-1]),(1,[-3,-2,1,3,1,-2]),(1,[-1,0,1])])]),(13,b [0,1,3,4] [q 15 7 [0,0,0,-1,1],q 13 4 [0,0,0,0,-1],q 14 9 [-1,1,1,0,-1],q 5 1 [-1,0,1,1,-1],q 10 8 [0,0,-1,0,1]] 0 [2] [])])]),(15,c [q 11 0 [-1,0,1],q 15 6 [0,0,-1]] 14 [10,13,4,7,5] [(10,d [-1,1,2,1]),(4,d [0,0,1,1]),(7,d [0,0,1,1]),(5,d [0,0,1,1])]),(14,c [q 10 0 [-1,0,1],q 14 6 [0,0,-1]] 5 [4,13,11,15,7] [(13,b [2,3] [q 15 9 [0,0,-1,1],q 13 5 [0,0,0,-1],q 11 8 [-1,1,1,-1]] 2 [4,1,7] []),(11,c [q 11 5 [0,0,0,-1]] 4 [15,7,13] [(15,d [-1,1,2,-1,-1]),(7,c [q 7 4 [0,0,0,0,-1]] 15 [13] [(13,r ⟨1,3,3,4,1,5,5⟩ ⟨0,0,0,0,1,0,0⟩ [(1,[]),(1,[-2,-1,1,2,1,-1]),(1,[-2,-1,1,2,0,-1]),(1,[-2,-2,1,2,1,-1]),(1,[-1,0,1]),(1,[-3,-2,1,3,1,-2]),(1,[-3,-2,1,3,1,-1])])]),(13,b [0,1,3,4] [q 10 7 [0,0,0,-1,1],q 13 4 [0,0,0,0,-1],q 11 9 [-1,1,1,0,-1],q 5 1 [-1,0,1,1,-1],q 15 8 [0,0,-1,0,1]] 0 [2] [])]),(15,b [2] [q 13 9 [0,0,-1,1],q 15 5 [0,0,0,-1]] 4 [1,11,7] [(11,d [-1,1,2,-1,-1]),(7,c [q 7 4 [0,0,0,0,-1]] 1 [11] [(11,d [0,1,1,-1,0,-1])])])])]),(6,c [q 9 0 [0,-1],q 6 2 [0,-1]] 4 [1,10,13,11,15,14,7,8,5] [(10,c [q 10 4 [0,0,-1]] 14 [1,13,11,15,7,8,5] [(1,b [0] [q 10 8 [-1,0,0,-1],q 14 1 [0,0,0,1]] 7 [13,15,4,11,5] [(13,c [q 13 7 [0,0,0,0,-1],q 11 5 [0,0,-1,0,-1]] 15 [4] [(4,r ⟨1,2,1,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,0,1,-1]),(1,[0,0,0,1,1,-1]),(1,[0,-1]),(1,[-1,-1,0,0,1,-1]),(1,[0,0,0,1,0,-1]),(1,[-1,-1,1,0,1])])]),(15,c [q 15 7 [0,0,0,0,-1]] 4 [13,11,5] [(13,b [0,1,2,3,4] [q 15 9 [0,1,0,1,0,1],q 7 0 [0,0,0,1,1,1],q 13 10 [0,0,1,0,0,-1],q 8 4 [1,0,-1,1],q 14 5 [0,0,0,0,-1,-1],q 11 6 [-1,0,0,-1,0,-1]] 1 [2] []),(11,d [0,0,1,0,0,-1])]),(4,d [1,0,-1,1,-1]),(11,d [1,0,0,1,-1])]),(11,b [0] [q 15 10 [0,0,0,1],q 14 11 [0,0,0,1]] 4 [1,13,7,8,5] [(13,b [0] [q 15 13 [0,0,-1,1,1],q 10 4 [0,0,-1]] 7 [1,8,5] [(1,c [q 7 1 [0,0,0,0,0,1]] 8 [5] [(5,d [1,0,-2,1,-1,-1,-1])])]),(7,c [q 7 4 [0,0,0,0,-1],q 8 1 [0,-1,0,0,-1]] 13 [5] [(5,r ⟨1,1,1,1,1,2,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(2,[-1,-1,2,-1,0,-1]),(2,[-1,-1,2,-1,-2,-1]),(1,[0,-1]),(2,[-1,-1,0,-1,0,-1]),(1,[-1,-1,2,-1,-1]),(2,[-1,-1,0,1,0,-1])])]),(8,b [2] [q 13 9 [-1,1,2,-1,-1],q 8 4 [0,0,0,0,-1]] 0 [7,1,5] [(7,r ⟨1,2,1,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,0,0,1,-1]),(1,[0,0,0,0,0,-1]),(1,[0,-1]),(1,[0,-1,-1,0,1,-1]),(1,[-1,0,2,-1,-1]),(1,[0,-1,-1,1,1,-1])]),(5,d [0,1,0,0,-1,-1])])]),(7,d [1,-1,-1,1]),(8,d [1,-1,-1,1]),(5,c [q 14 5 [0,0,0,1]] 13 [1,11,15,7,8] [(1,c [q 13 1 [0,0,0,0,1]] 7 [11,15,8] [(11,c [q 11 7 [0,0,0,0,0,-1]] 15 [8] [(8,d [0,1,0,1,-1,0,-1])]),(15,d [-1,-1,1,2,-2,3])]),(15,c [q 15 13 [0,0,0,0,-1]] 7 [1,11,8] [(1,c [q 7 1 [0,0,0,0,0,1]] 8 [11] [(11,d [2,0,0,1,-1,1,-2])]),(11,c [q 11 7 [0,0,0,0,0,-1]] 1 [8] [(8,d [2,3,0,1,-1,-2,-1])])]),(7,b [0,1] [q 15 10 [0,0,1,1,-1],q 13 7 [0,0,0,0,1],q 14 11 [0,0,1,1,-1]] 4 [1,8,5] [(8,r ⟨1,2,1,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,-1]),(1,[-1,0,1,-1,0,-1]),(1,[0,-1]),(1,[-1,-1,0,-1]),(1,[-1,0,1,-1,1,-1]),(1,[-1,-1,1,0,-1])])]),(8,b [2,3] [q 15 9 [-1,1,1,0,-1],q 13 8 [0,0,0,0,1],q 11 6 [0,0,-1,0,1]] 2 [0,1,7] [])])]),(13,c [q 13 4 [0,0,-1]] 7 [1,10,11,15,14,8,5] [(1,c [q 7 1 [0,0,0,1]] 10 [15,8,11,14,5] [(15,c [q 15 10 [0,0,0,0,-1],q 14 11 [0,0,0,0,-1]] 8 [5] [(5,r ⟨1,1,2,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,0,0,0,-1]),(1,[0,-1,0,1,0,-1]),(1,[0,-1]),(2,[-1,-2,1,1,1,-1]),(1,[0,-1,-1,0,0,-1]),(2,[-1,-2,1,1,-1,-1])])]),(8,b [0,2,3] [q 15 9 [-1,1,1,0,-1],q 14 7 [-1,0,0,-1,-1],q 10 8 [0,0,0,0,1],q 11 6 [0,0,-1,0,1]] 2 [0,1,5] []),(14,c [q 14 10 [0,0,0,0,-1]] 15 [8,5,11] [(8,d [-1,1,1,0,-1,-2]),(5,c [q 15 5 [0,0,0,0,0,1]] 11 [8] [(8,d [-3,1,-2,-3,1,-2,-4])]),(11,d [0,0,0,0,-1,-1])]),(5,c [q 10 5 [0,0,0,0,1]] 15 [11,14,8] [(11,c [q 15 11 [0,0,0,0,0,1]] 14 [8] [(8,d [-3,1,-2,-3,-2,1,-4])]),(8,d [-1,0,-1,-1,-1,-1])])]),(10,c [q 10 7 [0,0,0,-1],q 11 5 [0,0,-1,-1]] 14 [15,1,8] [(1,d [1,1,1,-1,2]),(8,c [q 14 8 [0,0,0,0,1]] 15 [1] [(1,r ⟨1,1,2,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,1,0,-1]),(1,[-2,-1,1,2,-1,-1]),(1,[0,-1]),(1,[-2,-1,1,1,-1,-1]),(1,[-1,-1,0,1,0,-1]),(1,[-1,-1,1,1])])])]),(11,c [q 11 7 [0,0,0,-1]] 1 [15,14,10,8,5] [(15,d [1,0,0,-1,-1]),(14,d [1,1,1,-1,-2]),(10,c [q 10 1 [0,0,0,0,-1],q 14 8 [-1,0,0,0,1]] 15 [5] [(5,r ⟨2,1,4,2,3,1,5⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,0,1,-1]),(1,[-2,-2,0,2,0,-2]),(1,[0,-2]),(1,[-1,-1,1,0,-1,-1]),(1,[-1,-1,-1,0,1,-1]),(1,[-3,-3,1,2,1,-1])])]),(8,d [0,1,1,-1,-1]),(5,b [0,2,3] [q 11 9 [0,1,0,-1,-1],q 7 0 [0,0,0,0,-1],q 5 1 [0,0,0,0,-1],q 15 6 [-1,0,0,1,1]] 10 [8,2,14] [(8,d [-1,1,1,-1,0,-2]),(2,d [0,-1,-1,-1,0,-1]),(14,d [1,0,-1,-2,-1,-1])])]),(15,c [q 15 7 [0,0,0,-1],q 14 5 [0,0,-1,-1]] 11 [10,1,8] [(1,d [1,1,1,-1,2]),(8,c [q 11 8 [0,0,0,0,1]] 10 [1] [(1,r ⟨1,1,2,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,1,0,-1]),(1,[-2,-1,1,2,-1,-1]),(1,[0,-1]),(1,[-1,-1,1,1]),(1,[-1,-1,0,1,0,-1]),(1,[-2,-1,1,1,-1,-1])])])]),(14,c [q 14 7 [0,0,0,-1]] 1 [10,11,15,8,5] [(10,d [1,0,0,-1,-1]),(11,d [1,1,1,-1,-2]),(15,c [q 15 1 [0,0,0,0,-1],q 11 8 [-1,0,0,0,1]] 10 [5] [(5,r ⟨2,1,4,2,5,1,3⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,0,1,-1]),(1,[-2,-2,0,2,0,-2]),(1,[0,-2]),(1,[-3,-3,1,2,1,-1]),(1,[-1,-1,-1,0,1,-1]),(1,[-1,-1,1,0,-1,-1])])]),(8,d [0,1,1,-1,-1]),(5,b [0,2,3] [q 14 9 [0,1,0,-1,-1],q 7 0 [0,0,0,0,-1],q 5 1 [0,0,0,0,-1],q 10 6 [-1,0,0,1,1]] 15 [8,2,11] [(8,d [-1,1,1,-1,0,-2]),(2,d [0,-1,-1,-1,0,-1]),(11,d [1,0,-1,-2,-1,-1])])])]),(11,c [q 11 4 [0,0,-1]] 7 [10,13,1,8,15,14,5] [(10,c [q 10 7 [0,0,0,-1]] 14 [8,15,13,1,5] [(8,d [1,-1,-1,0,1]),(1,d [1,0,0,-1,1]),(5,c [q 14 5 [0,0,0,0,1]] 8 [15,13,1] [(15,d [2,-2,-3,1,-1,-4]),(13,c [q 13 8 [0,0,0,0,0,-1]] 15 [1] [(1,d [0,1,0,0,1,1,-1])]),(1,d [0,-1,-1,1,0,-1])])]),(13,c [q 13 7 [0,0,0,-1]] 8 [15,14,10,1,5] [(15,d [1,-1,-1,0,-1]),(14,d [1,-1,-1,1,-2]),(10,c [q 10 8 [0,0,0,0,-1],q 14 1 [-1,0,0,0,1]] 15 [5] [(5,r ⟨2,4,1,2,3,1,5⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-2,-2,2,0,0,-2]),(1,[-1,0,0,1,1,-1]),(1,[0,-2]),(1,[-1,-2,0,1,-1,-1]),(1,[-1,0,0,-1,1,-1]),(1,[-3,-2,2,1,1,-1])])]),(1,d [0,-1,-1,1,-1]),(5,b [1,2,3] [q 11 9 [0,0,-1,0,-1],q 4 0 [0,-1,0,0,-1],q 8 5 [0,0,0,0,1],q 15 6 [-1,1,1,0,1]] 1 [10,2,14] [(10,d [-1,-1,-1,1,0,2]),(14,d [1,0,-1,-1,-1,-1])])]),(1,c [q 7 1 [0,0,0,1]] 14 [10,13,8,15,5] [(10,d [1,-2,-2,-1,1]),(8,d [1,-1,-1,0,1]),(5,c [q 14 5 [0,0,0,0,1]] 8 [10,13,15] [(10,d [-1,0,0,-1,-1,1]),(13,d [-1,0,-1,-1,-1,1]),(15,d [1,-1,-2,0,-1,-2])])]),(15,d [1,-1,-1,-1]),(14,d [1,-1,-1,-1])]),(15,c [q 15 4 [0,0,-1]] 11 [1,10,13,14,7,8,5] [(1,b [0] [q 15 8 [-1,0,0,-1],q 11 1 [0,0,0,1]] 7 [10,13,4,14,5] [(10,c [q 10 7 [0,0,0,0,-1]] 4 [13,14,5] [(13,b [0,1,2,3,4] [q 10 9 [0,1,0,1,0,1],q 7 0 [0,0,0,1,1,1],q 15 13 [0,0,-1,0,0,1],q 8 4 [1,0,-1,1],q 11 5 [0,0,0,0,-1,-1],q 14 6 [-1,0,0,-1,0,-1]] 1 [2] []),(14,d [0,0,1,0,0,-1])]),(13,c [q 13 7 [0,0,0,0,-1],q 14 5 [0,0,-1,0,-1]] 10 [4] [(4,r ⟨1,2,1,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,0,1,-1]),(1,[0,0,0,1,1,-1]),(1,[0,-1]),(1,[-1,-1,1,0,1]),(1,[0,0,0,1,0,-1]),(1,[-1,-1,0,0,1,-1])])]),(4,d [1,0,-1,1,-1]),(14,d [1,0,0,1,-1])]),(14,b [0] [q 15 10 [0,0,0,-1],q 14 11 [0,0,0,-1]] 4 [1,13,7,8,5] [(13,b [0] [q 15 13 [0,0,-1,0,1],q 10 4 [0,0,-1,1]] 7 [1,8,5] [(1,c [q 7 1 [0,0,0,0,0,1]] 8 [5] [(5,d [1,0,-2,1,-1,-1,-1])])]),(7,c [q 7 4 [0,0,0,0,-1],q 8 1 [0,-1,0,0,-1]] 13 [5] [(5,r ⟨1,1,1,1,1,2,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(2,[-1,-1,2,-1,0,-1]),(2,[-1,-1,2,-1,-2,-1]),(1,[0,-1]),(2,[-1,-1,0,1,0,-1]),(1,[-1,-1,2,-1,-1]),(2,[-1,-1,0,-1,0,-1])])]),(8,b [2] [q 13 9 [-1,1,2,-1,-1],q 8 4 [0,0,0,0,-1]] 0 [7,1,5] [(7,r ⟨1,2,1,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,0,0,1,-1]),(1,[0,0,0,0,0,-1]),(1,[0,-1]),(1,[0,-1,-1,1,1,-1]),(1,[-1,0,2,-1,-1]),(1,[0,-1,-1,0,1,-1])]),(5,d [0,1,0,0,-1,-1])])]),(7,d [1,-1,-1,1]),(8,d [1,-1,-1,1]),(5,c [q 11 5 [0,0,0,1]] 13 [1,10,14,7,8] [(1,c [q 13 1 [0,0,0,0,1]] 7 [14,10,8] [(14,c [q 14 7 [0,0,0,0,0,-1]] 10 [8] [(8,d [0,1,0,1,-1,0,-1])]),(10,d [-1,-1,0,1,-2,2])]),(10,c [q 13 10 [0,0,0,0,1]] 7 [1,14,8] [(1,c [q 7 1 [0,0,0,0,0,1]] 8 [14] [(14,d [2,0,0,1,-1,1,-2])]),(14,c [q 14 7 [0,0,0,0,0,-1]] 1 [8] [(8,d [2,3,0,1,-1,-2,-1])])]),(7,b [0,1] [q 15 10 [0,0,-1,-1,1],q 13 7 [0,0,0,0,1],q 14 11 [0,0,-1,-1,1]] 4 [1,8,5] [(8,r ⟨1,2,1,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-1,-1,1,-1]),(1,[-1,0,1,-1,0,-1]),(1,[0,-1]),(1,[-1,-1,1,0,-1]),(1,[-1,0,1,-1,1,-1]),(1,[-1,-1,0,-1])])]),(8,b [2,3] [q 10 9 [-1,1,1,0,-1],q 13 8 [0,0,0,0,1],q 14 6 [0,0,-1,0,1]] 2 [0,1,7] [])])]),(14,c [q 14 4 [0,0,-1]] 7 [13,15,1,8,10,11,5] [(13,c [q 13 7 [0,0,0,-1]] 8 [10,11,15,1,5] [(10,d [1,-1,-1,0,-1]),(11,d [1,-1,-1,1,-2]),(15,c [q 15 8 [0,0,0,0,-1],q 11 1 [-1,0,0,0,1]] 10 [5] [(5,r ⟨2,4,1,2,5,1,3⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-2,-2,2,0,0,-2]),(1,[-1,0,0,1,1,-1]),(1,[0,-2]),(1,[-3,-2,2,1,1,-1]),(1,[-1,0,0,-1,1,-1]),(1,[-1,-2,0,1,-1,-1])])]),(1,d [0,-1,-1,1,-1]),(5,b [1,2,3] [q 14 9 [0,0,-1,0,-1],q 4 0 [0,-1,0,0,-1],q 8 5 [0,0,0,0,1],q 10 6 [-1,1,1,0,1]] 1 [15,2,11] [(15,d [-1,-1,-1,1,0,2]),(11,d [1,0,-1,-1,-1,-1])])]),(15,c [q 15 7 [0,0,0,-1]] 11 [8,10,13,1,5] [(8,d [1,-1,-1,0,1]),(1,d [1,0,0,-1,1]),(5,c [q 11 5 [0,0,0,0,1]] 8 [10,13,1] [(10,d [1,-1,-2,0,-1,-2]),(13,c [q 13 8 [0,0,0,0,0,-1]] 10 [1] [(1,d [0,1,0,0,1,1,-1])]),(1,d [0,-1,-1,1,0,-1])])]),(1,c [q 7 1 [0,0,0,1]] 11 [13,15,8,10,5] [(15,d [1,-2,-2,-1,1]),(8,d [1,-1,-1,0,1]),(5,c [q 11 5 [0,0,0,0,1]] 8 [15,13,10] [(15,d [-1,0,0,-1,-1,1]),(13,d [-1,0,-1,-1,-1,1]),(10,d [1,-1,-2,0,-1,-2])])]),(10,d [1,-1,-1,-1]),(11,d [1,-1,-1,-1])]),(7,c [q 7 4 [0,0,-1],q 8 1 [0,-1,-1]] 13 [10,11,15,14,5] [(10,c [q 13 10 [0,0,0,1]] 15 [11,14,5] [(11,c [q 15 11 [0,0,0,0,1]] 14 [5] [(5,r ⟨1,3,3,1,2,2,4⟩ ⟨0,0,0,1,0,0,0⟩ [(1,[]),(2,[-3,-3,1,2,1,-4]),(2,[-3,-3,-1,2,1,-4]),(1,[0,-1]),(1,[-1,-1,0,0,0,-1]),(1,[-1,-1,0,1,0,-1]),(1,[-2,-2,0,1,1,-2])])]),(5,b [4] [q 15 5 [0,0,0,0,1],(14,6,2,[-1,1,0,1,1])] 11 [2] [(2,r ⟨2,1,1,2,2,2,2⟩ ⟨0,0,1,0,0,0,0⟩ [(1,[]),(1,[-1,-1,1,0,-1,-1]),(1,[-1,-1,-1,0,-1,-1]),(1,[0,-2]),(1,[-1,-1,0,-1,-1]),(1,[-1,-1,0,1,-1]),(1,[-2,-2,0,0,0,-2])])])]),(15,c [q 15 13 [0,0,0,-1]] 10 [11,14,5] [(14,c [q 14 10 [0,0,0,0,-1]] 11 [5] [(5,r ⟨1,3,3,1,4,2,2⟩ ⟨0,0,0,1,0,0,0⟩ [(1,[]),(2,[-3,-3,1,2,1,-4]),(2,[-3,-3,-1,2,1,-4]),(1,[0,-1]),(1,[-2,-2,0,1,1,-2]),(1,[-1,-1,0,1,0,-1]),(1,[-1,-1,0,0,0,-1])])]),(5,b [4] [q 10 5 [0,0,0,0,1],(11,6,2,[-1,1,0,1,1])] 14 [2] [(2,r ⟨2,1,1,2,2,2,2⟩ ⟨0,0,1,0,0,0,0⟩ [(1,[]),(1,[-1,-1,1,0,-1,-1]),(1,[-1,-1,-1,0,-1,-1]),(1,[0,-2]),(1,[-2,-2,0,0,0,-2]),(1,[-1,-1,0,1,-1]),(1,[-1,-1,0,-1,-1])])])]),(5,c [q 13 5 [0,0,0,1]] 10 [15,11,14] [(15,p ⟨0,1,1,0,0,2,0⟩ ⟨1,0,0,1,1,0,1⟩ 1 0 [(1,[]),(1,[]),(1,[0,0,-1]),(1,[0,-1]),(2,[-1,-1,0,-1,1]),(1,[0,0,-1,1]),(2,[-1,-1,0,-1,-1])]),(14,c [q 14 10 [0,0,0,0,-1]] 15 [11] [(11,d [0,0,0,0,-1,-1])])])]),(8,c [q 8 4 [0,0,-1]] 13 [10,11,7,1,15,14,5] [(10,c [q 13 10 [0,0,0,1]] 7 [11,1,15,14,5] [(11,c [q 11 7 [0,0,0,0,-1]] 15 [1,14,5] [(1,d [1,0,0,0,-1,1]),(5,b [4] [q 15 5 [0,0,0,0,0,1],(14,6,2,[-1,1,0,1,0,1])] 1 [2] [])]),(1,d [0,-1,-1,0,-1]),(15,c [q 15 7 [0,0,0,0,-1]] 1 [11,14,5] [(11,d [1,0,0,0,-1,-1]),(14,b [0,3,4] [q 15 9 [1,1,1,-1,0,-2],q 7 0 [1,0,1,-1,1,-2],q 14 5 [-1,0,-1,1,-1,1],q 11 6 [-2,0,-1,1,0,2]] 1 [2] []),(5,b [0,3,4] [q 15 9 [0,1,0,0,-1,-1],q 7 0 [0,0,0,0,0,-1],(14,5,2,[-1,0,-1,1,-1,1]),q 11 6 [-1,0,0,0,1,1]] 1 [2] [])]),(14,d [1,-1,-1,-1,-2])]),(7,c [q 13 7 [0,0,0,1]] 10 [15,1,11,14,5] [(15,c [q 15 10 [0,0,0,0,-1],q 14 11 [0,0,0,0,-1]] 1 [5] [(5,r ⟨1,2,1,1,2,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[0,-1,1,0,0,-1]),(1,[0,0,0,0,0,-1]),(1,[0,-1]),(2,[-1,-2,1,-1,1,-1]),(1,[0,0,0,1,0,-1]),(2,[-1,-2,1,-1,-1,-1])])]),(1,b [1,2,3] [q 15 9 [-1,0,0,-1,-1],q 14 8 [-1,0,0,0,-1],q 10 1 [0,0,0,0,1],q 11 6 [0,1,0,1,1]] 2 [0,4,5] []),(14,c [q 14 10 [0,0,0,0,-1]] 15 [1,5,11] [(1,d [-1,-1,0,-1,-1,-2]),(5,c [q 15 5 [0,0,0,0,0,1]] 11 [1] [(1,d [-3,0,-3,2,1,-2,-4])]),(11,d [0,0,0,0,-1,-1])]),(5,c [q 10 5 [0,0,0,0,1]] 15 [11,14,1] [(11,c [q 15 11 [0,0,0,0,0,1]] 14 [1] [(1,d [-3,0,-3,2,-2,1,-4])]),(1,d [-1,0,-1,1,-1,-1])])]),(1,c [q 13 1 [0,0,0,1]] 10 [15,7,11,14,5] [(15,c [q 15 10 [0,0,0,0,-1],q 14 11 [0,0,0,0,-1]] 7 [5] []),(7,b [2,3] [q 15 9 [-1,0,0,-1,-1],q 10 7 [0,0,0,0,1],q 11 6 [0,1,0,1,1]] 0 [14,5,2] [(14,d [1,1,0,1,1,-1]),(5,d [0,1,-1,0,2,-1])]),(14,d [-1,-1,-1,-2,-1]),(5,d [-1,0,-1,-1,-1])]),(15,c [q 15 13 [0,0,0,-1]] 7 [10,1,11,14,5] [(10,c [q 10 7 [0,0,0,0,-1]] 1 [14,11,5] [(14,d [1,0,0,0,-1,-1]),(11,b [0,3,4] [q 10 9 [1,1,1,-1,0,-2],q 7 0 [1,0,1,-1,1,-2],q 11 5 [-1,0,-1,1,-1,1],q 14 6 [-2,0,-1,1,0,2]] 1 [2] []),(5,b [0,3,4] [q 10 9 [0,1,0,0,-1,-1],q 7 0 [0,0,0,0,0,-1],(11,5,2,[-1,0,-1,1,-1,1]),q 14 6 [-1,0,0,0,1,1]] 1 [2] [])]),(1,d [0,-1,-1,0,-1]),(11,d [1,-1,-1,-1,-2]),(14,c [q 14 7 [0,0,0,0,-1]] 10 [1,11,5] [(1,d [1,0,0,0,-1,1]),(5,b [4] [q 10 5 [0,0,0,0,0,1],(11,6,2,[-1,1,0,1,0,1])] 1 [2] [])])]),(5,c [q 13 5 [0,0,0,1]] 7 [10,15,1,11,14] [(10,c [q 10 7 [0,0,0,0,-1]] 15 [11,1,14] [(11,c [q 15 11 [0,0,0,0,0,1]] 1 [14] [(14,d [1,1,0,0,-1,0,-1])]),(1,d [-1,0,-1,-1,-1,-1])]),(15,c [q 15 7 [0,0,0,0,-1]] 10 [14,1,11] [(14,c [q 14 10 [0,0,0,0,0,-1]] 1 [11] [(11,d [1,1,0,0,-1,0,-1])]),(1,d [-1,0,-1,-1,-1,-1])]),(1,d [0,-1,-1,0,-1]),(11,d [0,0,0,-1,-1]),(14,d [0,0,0,-1,-1])])])])])
def zji : CT:=open DT in expDT [] (c [q 7 1 [-1]] 6 [0,3,8,4,12,9,5,15,13,10,17,16,14,11,2] [(0,c [q 6 0 [0,1],q 17 2 [-1,-1]] 11 [3,8,4,12,9,5,15,13,10,16,14] [(3,c [q 11 3 [0,0,1]] 5 [8,12,9,15,13,10,16,14,4] [(15,d [0,0,1,1]),(13,d [0,0,1,1]),(10,d [0,0,1,1]),(16,d [0,0,1,1]),(14,d [0,0,1,1])]),(4,c [q 14 3 [0,0,1],q 11 4 [0,0,1]] 5 [12,15,13,16,8,9,10] [(15,d [0,0,1,1]),(13,d [0,0,1,1]),(16,d [0,0,1,1]),(10,d [0,0,1,1])]),(5,c [q 16 3 [0,0,1],q 11 5 [0,0,1]] 10 [15,8,4,12,13,14,9] [(4,b [0,3] [q 17 12 [0,0,1,-1],q 16 13 [0,0,1,-1],q 10 4 [0,0,0,1]] 14 [2,15,3,8,9] [(2,d [1,1,0,-1,1]),(3,d [0,0,0,-1,1]),(8,c [q 14 8 [0,0,0,0,1]] 3 [2,15,9] [(2,d [1,1,1,0,0,1]),(15,d [0,0,1,0,0,1]),(9,d [0,0,1,-2,1,-1])]),(9,c [q 8 3 [0,0,1,0,-1],q 14 9 [0,0,0,0,1]] 2 [15] [(15,r ⟨6,1,2,2,1,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[3,4,2,-1,1,3]),(1,[0,2,-2,-2,2]),(1,[0,2,4,-2,-4]),(1,[-3,-2,-4,5,1,3]),(1,[3,4,2,-1,1,-3]),(1,[-3,-2,2,-1,1,3])])])]),(14,b [3] [q 17 8 [0,0,0,-1],q 14 10 [0,0,0,-1]] 12 [2,15,4,9,13] [(2,b [0,2] [q 17 12 [-1,-1,0,0,-1],q 8 2 [-1,-1,0,1],q 16 13 [-1,-1,0,0,-1]] 4 [9,15,3] [(9,d [1,1,1,0,1,1]),(15,d [0,0,1,-1,0,1])]),(15,b [2] [q 15 12 [0,0,0,0,-1],q 16 9 [0,0,0,-1,-1]] 3 [13,2,4] [(13,b [0,1,2] [q 17 15 [0,0,1,0,1,1],q 12 8 [0,0,-1,-1,0,-1],q 16 13 [0,0,1,0,0,1],q 9 3 [0,0,1,1,1]] 2 [4] [(4,d [5,3,2,-3,1,-1,-5])]),(2,d [1,1,1,0,0,1])]),(4,c [q 12 4 [0,0,0,0,1]] 15 [2,9,13] [(2,r ⟨7,1,2,1,3,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[4,5,2,-2,-1,-3]),(1,[1,3,-3,-4,-2,1]),(1,[-3,-2,2,5,-1,-3]),(1,[-2,1,-1,1,4,-2]),(1,[4,5,2,-2,-1,4]),(1,[-3,-2,2,-2,-1,-3])]),(9,d [0,0,1,-2,-1,-1])])])])]),(17,c [q 17 6 [0,-1]] 11 [0,3,8,4,12,9,5,15,13,10,16,14,2] [(0,c [q 3 2 [-1,0,-1],q 11 0 [0,0,1]] 14 [8,12,9,15,13,10,4,5,16] [(8,d [0,1,0,1]),(9,d [0,1,0,1]),(10,d [0,1,0,1]),(4,d [0,1,0,1]),(5,d [0,1,0,1])]),(3,d [0,1,1]),(4,d [0,1,1]),(5,d [0,1,1]),(2,c [q 3 0 [-1,0,-1],q 11 2 [0,0,1]] 14 [8,4,12,9,5,15,13,10,16] [(8,d [0,1,0,1]),(4,d [0,1,0,1]),(9,d [0,1,0,1]),(5,d [0,1,0,1]),(10,d [0,1,0,1])])]),(16,c [q 17 5 [0,-1],q 16 6 [0,-1]] 11 [0,3,8,4,12,9,15,13,10,14,2] [(0,c [q 3 2 [-1,0,-1],q 11 0 [0,0,1]] 14 [8,12,9,4,15,13,10] [(8,d [0,1,0,1]),(9,d [0,1,0,1]),(4,d [0,1,0,1]),(10,d [0,1,0,1])]),(3,d [0,1,1]),(4,d [0,1,1]),(2,c [q 3 0 [-1,0,-1],q 11 2 [0,0,1]] 14 [8,4,12,9,15,13,10] [(8,d [0,1,0,1]),(4,d [0,1,0,1]),(9,d [0,1,0,1]),(10,d [0,1,0,1])])]),(14,c [q 17 4 [0,-1],q 14 6 [0,-1]] 11 [0,3,8,12,9,5,15,16,13,10,2] [(0,c [q 3 2 [-1,0,-1],q 11 0 [0,0,1]] 10 [8,12,9,5,15,16,13] [(5,b [0] [q 15 3 [0,0,0,1],q 10 5 [0,0,0,1]] 12 [2,8,16,13,9] [(2,b [0,1,3] [q 15 12 [-1,0,-1,1,-1],q 3 2 [-1,0,-1],q 17 9 [-1,-1,-1,0,-1],q 16 10 [-1,-1,-1,0,-1]] 5 [13,8,4] [(13,d [0,0,0,1,0,1])]),(8,b [3] [q 12 8 [0,0,0,0,1],q 17 13 [0,-1,0,-1,-1]] 2 [9,4,16] [(9,b [2] [q 15 9 [-1,0,-1,1,0,1],q 3 2 [-1,0,-1]] 4 [16] [(16,d [3,5,1,-5,-1,-3,-7])]),(4,d [1,0,1,0,1,-1]),(16,d [1,0,1,-1,0,-1])]),(16,c [q 16 12 [0,0,0,0,-1]] 8 [2,13,9] [(2,r ⟨7,1,1,1,3,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[4,2,5,-2,-1,-3]),(1,[-3,2,-2,-2,-1,-3]),(1,[4,2,5,-2,-1,4]),(1,[-2,-1,1,1,4,-2]),(1,[-3,2,-2,5,-1,-3]),(1,[1,-3,3,-4,-2,1])]),(13,d [0,1,0,1,-1,-1])])]),(16,b [0,2] [q 12 3 [0,-1,0,1],q 17 9 [0,0,0,-1],q 16 10 [0,0,0,-1]] 4 [2,8,5,15,13] [(2,d [1,0,1,0,1]),(15,b [1] [q 17 15 [0,-1,0,0,1],q 9 4 [0,-1,0,1],q 13 5 [0,0,0,0,-1]] 2 [8] [(8,r ⟨6,1,1,1,1,2,2⟩ ⟨0,0,0,0,1,0,0⟩ [(1,[]),(1,[3,2,4,-1,1,3]),(1,[-3,2,-2,-1,1,3]),(1,[3,2,4,-1,1,-3]),(1,[-3,-4,-2,5,1,3]),(1,[0,4,2,-2,-4]),(1,[0,-2,2,-2,2])])]),(13,b [1] [q 15 8 [0,1,0,-1,-1],q 17 13 [0,-1,0,0,1],q 9 4 [0,-1,0,1]] 2 [5] [(5,d [1,0,1,-1,0,-1])])])]),(3,d [0,1,1]),(5,d [0,1,1]),(2,c [q 3 0 [-1,0,-1],q 11 2 [0,0,1]] 10 [8,12,9,5,15,16,13] [(5,b [0] [q 15 3 [0,0,0,1],q 10 5 [0,0,0,1]] 12 [0,8,16,13,9] [(0,b [0,1,3] [q 15 12 [-1,0,-1,1,-1],q 3 0 [-1,0,-1],q 17 9 [-1,-1,-1,0,-1],q 16 10 [-1,-1,-1,0,-1]] 5 [13,8,4] [(13,d [0,0,0,1,0,1])]),(8,b [3] [q 12 8 [0,0,0,0,1],q 17 13 [0,-1,0,-1,-1]] 0 [4,16,9] [(4,d [1,0,1,0,1,-1]),(16,d [1,0,1,-1,0,-1]),(9,b [2] [q 15 9 [-1,0,-1,1,0,1],q 3 0 [-1,0,-1]] 4 [16] [(16,d [1,1,1,-1,0,0,-1])])]),(16,c [q 16 12 [0,0,0,0,-1]] 8 [0,13,9] [(0,r ⟨1,7,1,1,3,1,2⟩ ⟨0,0,0,0,0,1,0⟩ [(1,[]),(1,[-4,-2,-5,2,1,3]),(1,[-1,0,-1]),(1,[0,0,0,0,0,1]),(1,[-2,-1,-2,1,1,1]),(1,[-1,0,-1,1]),(1,[-1,-1,-1,0,0,1])]),(13,d [0,1,0,1,-1,-1])])]),(16,b [0,2] [q 12 3 [0,-1,0,1],q 17 9 [0,0,0,-1],q 16 10 [0,0,0,-1]] 4 [0,8,5,15,13] [(0,d [1,0,1,0,1]),(15,b [1] [q 17 15 [0,-1,0,0,1],q 9 4 [0,-1,0,1],q 13 5 [0,0,0,0,-1]] 0 [8] [(8,r ⟨1,6,1,1,1,2,2⟩ ⟨0,0,0,0,1,0,0⟩ [(1,[]),(1,[-3,-2,-4,1,-1,-3]),(1,[-1,0,-1]),(1,[0,0,0,0,0,-1]),(1,[-1,-1,-1,1]),(1,[-1,0,-1,0,-1,-1]),(1,[-1,-1,-1,0,0,-1])])]),(13,b [1] [q 15 8 [0,1,0,-1,-1],q 17 13 [0,-1,0,0,1],q 9 4 [0,-1,0,1]] 0 [5] [(5,d [1,0,1,-1,0,-1])])])])]),(11,c [q 17 3 [0,-1],q 11 6 [0,-1]] 12 [0,8,4,9,5,15,16,13,14,10,2] [(0,c [q 12 0 [0,0,1]] 8 [9,4,5,15,13,16,14,10,2] [(15,c [q 15 8 [0,0,0,-1],q 13 9 [0,0,0,-1],q 16 4 [0,-1,0,-1],q 14 5 [0,-1,0,-1]] 10 [2] [(2,p ⟨0,2,0,1,0,1,0⟩ ⟨2,2,1,0,2,0,1⟩ 3 2 [(1,[1,-1,0,0,1]),(1,[1,-1,1,-1]),(1,[]),(1,[]),(1,[1,-1,1,0,1]),(1,[0,0,0,-1]),(1,[0,-1])])]),(13,c [q 13 8 [0,0,0,-1],q 14 4 [0,-1,0,-1]] 15 [9,16,5,10,2] [(9,d [0,0,0,-1,-1]),(5,d [0,-1,0,-1,-1]),(2,d [-1,-1,-1,0,-1])]),(16,c [q 16 8 [0,0,0,-1],q 14 9 [0,0,0,-1]] 15 [13,4,5,10,2] [(4,d [0,-1,0,-1,-1]),(5,d [0,-1,0,-1,-1]),(2,d [-1,-1,-1,0,-1])]),(14,c [q 14 8 [0,0,0,-1]] 15 [13,16,9,4,5,10,2] [(9,d [0,0,0,-1,-1]),(4,d [0,-1,0,-1,-1]),(5,d [0,-1,0,-1,-1]),(2,d [-1,-1,-1,0,-1])]),(2,d [-1,-1,-1,-1])]),(8,c [q 12 8 [0,0,1]] 15 [0,4,9,5,16,13,14,10,2] [(0,c [q 15 0 [0,0,0,1]] 14 [16,13,4,9,10,5,2] [(4,d [0,1,-1,0,1]),(9,b [1] [q 16 12 [0,0,-1,0,1],q 14 9 [0,0,0,0,1]] 8 [13,4,10,5,2] [(13,d [0,0,-1,0,0,-1]),(2,d [-1,-1,0,-1,0,-1])]),(10,b [1,2] [q 17 12 [0,0,-1,0,1],q 8 3 [0,-1,0,0,-1],q 16 13 [0,0,-1,0,1],q 9 4 [0,-1,1,0,-1],q 14 10 [0,0,0,0,1]] 5 [2] [(2,d [-1,0,0,-1,0,-1])]),(5,b [0,1] [q 15 12 [0,1,-1,0,1],q 8 0 [0,-1,0,1,-1],q 13 9 [0,1,0,0,1],q 16 4 [0,0,0,0,1],q 14 5 [0,0,0,0,1]] 10 [2] [(2,r ⟨2,6,1,2,2,2,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,-4,2,6,-4,-2]),(1,[-1,1,0,0,0,-1]),(1,[0,-2,0,2,-2]),(1,[0,-2,2,2,-2]),(1,[0,0,0,2]),(1,[-1,-1,0,0,0,-1])])]),(2,b [0] [q 15 4 [1,0,0,1,1],q 13 5 [1,0,0,1,1],q 14 2 [0,0,0,0,1]] 10 [0,16,9] [(0,d [0,0,1,-1,0,1]),(16,b [4] [q 17 9 [0,0,0,0,0,-1],q 16 10 [0,0,0,0,0,-1]] 3 [0] [(0,d [-2,1,1,0,-2,-1,-3])])])]),(4,c [q 15 4 [0,0,0,1],q 13 5 [0,0,0,1]] 9 [0,16,14,10,2] [(0,c [q 9 0 [0,0,0,0,1]] 16 [10,14,2] [(10,b [0,4] [q 17 9 [0,0,0,0,0,1],q 3 0 [0,1,0,0,1,1],q 16 10 [0,0,0,0,0,1]] 14 [2] [(2,d [-2,-2,1,0,-3,-2,-2])]),(2,d [-1,-1,0,0,-1,-1])]),(16,c [q 16 9 [0,0,0,0,-1]] 14 [0,10,2] [(0,c [q 14 0 [0,0,0,0,0,1]] 2 [10] [(10,d [3,0,1,-3,-2,1,-3])]),(10,d [0,-1,1,-1,-1,-1]),(2,c [q 14 2 [0,0,0,0,0,1]] 0 [10] [(10,d [7,2,-1,-5,-2,7,-3])])]),(14,d [0,-1,0,-1,-1]),(2,c [q 9 2 [0,0,0,0,1]] 16 [0,14,10] [(0,d [-1,-1,0,0,-1,-1]),(10,b [0,4] [q 17 9 [0,0,0,0,0,1],q 3 2 [0,1,0,0,1,1],q 16 10 [0,0,0,0,0,1]] 14 [0] [(0,d [-6,-5,3,1,-6,-4,-7])])])]),(9,c [q 15 9 [0,0,0,1],q 16 5 [0,-1,0,1]] 13 [0,10,4,14,2] [(0,c [q 13 0 [0,0,0,0,1]] 4 [10,14,2] [(10,b [0,4] [q 17 13 [0,-1,0,0,0,1],q 3 0 [0,0,0,0,1,1],q 10 4 [0,0,0,0,0,-1]] 14 [2] [(2,d [-3,0,2,1,-4,-3,-3])]),(14,d [0,1,-1,0,0,-1]),(2,d [-1,0,0,0,-1,-1])]),(4,b [0,1,3] [q 17 15 [0,-1,1,0,-1],q 9 3 [0,0,-1,-1,1],q 13 4 [0,0,0,0,1],q 16 10 [0,-1,1,1,-1]] 5 [0,14,2] [(0,c [q 5 2 [-1,1,0,-1,0,-1]] 0 [14] [(14,d [0,4,-1,-3,-1,-5,-4])]),(14,d [0,1,0,-1,-1,-2]),(2,c [q 5 2 [0,0,0,0,0,1]] 0 [14] [(14,d [5,-1,-1,2,-1,5,-4])])]),(2,c [q 13 2 [0,0,0,0,1]] 4 [0,14,10] [(0,d [-1,0,0,0,-1,-1]),(14,d [0,1,-1,0,0,-1]),(10,b [0,4] [q 17 13 [0,-1,0,0,0,1],q 3 2 [0,0,0,0,1,1],q 10 4 [0,0,0,0,0,-1]] 14 [0] [(0,d [-6,-1,4,2,-6,-5,-7])])])]),(5,c [q 15 5 [0,0,0,1]] 13 [0,9,4,10,16,14,2] [(0,c [q 13 0 [0,0,0,0,1]] 16 [9,4,10,2,14] [(9,d [0,-1,0,-1,0,1]),(4,d [0,1,-1,-1,0,2]),(10,b [0,3] [q 17 9 [0,0,0,0,0,1],q 13 2 [-1,0,1,1,-1,-1],q 16 10 [0,0,0,0,0,1]] 3 [4,0,14] [(0,d [0,3,-1,-2,2,3,-5]),(14,d [0,1,0,0,-1,0,-1])]),(2,d [1,0,0,-1,1,1])]),(9,d [0,-1,-1,-1,2]),(4,d [0,0,0,-1,1]),(16,b [1,2] [q 17 12 [0,0,0,0,-1],q 8 3 [0,-1,-1,0,1],q 9 4 [0,-1,0,0,1],q 16 13 [0,0,0,0,-1],q 14 10 [0,0,1,0,-1]] 0 [2] [(2,r ⟨7,7,2,2,2,6,2⟩ ⟨0,1,-3,0,0,0,0⟩ [(1,[]),(1,[0,0,0,0,0,-7]),(1,[-1,5,2,-1,-4,-1]),(1,[-1,-2,-5,-1,3,-1]),(1,[-1,-2,2,-1,3,-1]),(1,[-3,1,-1,4,2,-3]),(1,[-1,-2,2,-1,-4,-1])])]),(2,c [q 13 2 [0,0,0,0,1]] 16 [4,0,9,14,10] [(4,d [0,1,-1,-1,0,2]),(0,d [1,0,0,-1,1,1]),(9,d [0,-1,0,-1,0,1]),(10,b [3] [q 17 9 [0,0,0,0,0,1],q 16 10 [0,0,0,0,0,1]] 3 [4,0,14] [(0,d [-2,3,1,0,-2,1,-5]),(14,d [1,1,-1,-1,1,1,-1])])])]),(2,c [q 15 2 [0,0,0,1]] 9 [4,5,0,16,13,14,10] [(4,b [1,2] [q 17 12 [0,-1,0,0,-1],q 8 3 [0,0,-1,0,1],q 9 4 [0,0,0,0,1],q 16 13 [0,-1,0,0,-1],q 14 10 [0,-1,1,0,-1]] 5 [0] [(0,d [-1,0,0,-1,0,-1])]),(0,d [-1,-1,0,-1,-1]),(16,c [q 16 9 [0,0,0,0,-1]] 4 [5,0,13,14,10] [(0,d [-1,1,-1,-1,0,-2]),(13,b [0,1,3] [q 17 15 [0,-1,1,0,0,1],q 3 2 [0,0,1,1,0,1],(16,13,2,[0,-1,0,0,-1,1]),(9,4,2,[0,-1,0,0,1,-1]),(14,10,2,[0,-1,2,0,-1,1])] 5 [0] [(0,d [-3,2,-1,-3,1,-1,-4])]),(14,d [0,1,-1,0,0,-1]),(10,b [3] [q 17 13 [0,-1,0,0,0,1],q 10 4 [0,0,0,0,0,-1]] 3 [14,5,0] [(14,d [3,5,-1,3,2,8,-10]),(0,d [-3,5,1,-3,-2,2,-10])])]),(13,b [0,1] [q 15 12 [0,0,-1,0,-1],q 8 2 [0,0,0,1,1],q 13 9 [0,0,0,0,-1],q 16 4 [0,-1,0,0,-1],q 14 5 [0,-1,0,0,-1]] 10 [0] [(0,r ⟨6,2,1,2,2,2,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,0,-2,-6,-4,2]),(1,[-3,3,-1,-3,-2,-2]),(1,[0,0,-2,0,2,2]),(1,[0,0,4,0,2,2]),(1,[0,0,-2,0,-4,2]),(1,[-3,-3,-1,-3,-2,-2])])]),(14,b [1] [q 16 12 [0,0,-1,0,-1],q 14 9 [0,0,0,0,-1]] 8 [4,13,5,0,10] [(13,d [0,0,-1,0,0,-1]),(0,d [-1,-1,0,-1,0,-1])])])]),(4,c [q 12 4 [0,0,1]] 10 [0,8,9,5,15,16,13,14,2] [(0,c [q 10 0 [0,0,0,1]] 14 [8,9,2,5,15,16,13] [(8,d [1,0,-1,1,1]),(9,c [q 16 8 [0,0,0,0,1],q 14 9 [0,0,0,0,1]] 13 [2,15,5] [(2,d [1,0,-1,1,1,1]),(5,d [0,-1,0,0,1,-1])]),(2,d [1,0,-1,1,1]),(5,b [1] [q 15 8 [0,1,0,0,1],q 16 12 [0,0,-1,0,1],q 13 9 [0,1,0,0,1],q 14 5 [0,0,0,0,1]] 4 [2] [(2,r ⟨4,2,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-2,0,-2,0,-2,-6]),(1,[-3,2,-1,-2,-1,-3]),(1,[1,-2,-1,2,-1,1]),(1,[-2,0,2,0,-2,-2]),(1,[1,2,-1,2,3,1]),(1,[-3,-2,-1,-2,-1,-3])])])]),(5,b [1] [q 17 15 [0,-1,0,-1],q 10 5 [0,0,0,1]] 14 [0,3,16,8,13,9,2] [(0,c [q 14 0 [0,0,0,0,1]] 3 [16,8,2,13,9] [(16,d [0,0,0,-1,0,-1]),(8,r ⟨4,2,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[4,2,-2,-2,6,-2]),(1,[0,1,-1,-1,1,1]),(1,[0,1,-1,-1,1,-3]),(1,[0,2,2,-2,2,-2]),(1,[0,1,-1,3,1,1]),(1,[0,-3,-1,-1,1,1])]),(2,d [-1,0,0,0,-1,-1]),(13,d [0,0,0,-1,0,-1]),(9,d [0,0,-1,0,0,-1])]),(3,d [0,0,0,-1,1]),(8,d [0,-2,-1,-1,1]),(9,c [q 16 8 [0,0,0,0,1],q 14 9 [0,0,0,0,1]] 3 [0,13,2] [(0,c [q 3 0 [0,0,0,0,0,1]] 13 [2] [(2,d [-1,2,0,-1,1,-4,-1])]),(13,d [0,-2,-1,-2,1,-1]),(2,c [q 3 2 [0,0,0,0,0,1]] 13 [0] [(0,d [-4,5,3,2,1,-4,-7])])]),(2,c [q 14 2 [0,0,0,0,1]] 3 [16,8,0,13,9] [(16,d [0,0,0,-1,0,-1]),(8,r ⟨2,4,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-4,-2,2,2,-6,2]),(1,[-1,0,0,0,-1,1]),(1,[-1,0,0,0,-1,-1]),(1,[-2,0,2,0,-2]),(1,[-1,0,0,2,-1,1]),(1,[-1,-2,0,0,-1,1])]),(0,d [-1,0,0,0,-1,-1]),(13,d [0,0,0,-1,0,-1]),(9,d [0,0,-1,0,0,-1])])]),(16,d [0,-1,-1,1]),(14,b [1] [q 17 8 [0,0,0,-1],q 14 10 [0,0,0,-1]] 3 [0,9,5,15,16,13,2] [(0,c [q 3 0 [0,0,0,0,1]] 2 [9,5,15,16,13] [(9,d [-1,0,0,0,-1,1]),(5,d [-1,1,0,0,-1,1]),(15,d [-1,-1,-1,-2,-1,1]),(16,d [-1,-1,-1,-2,-1,1]),(13,d [-1,0,0,-1,-1,1])]),(9,d [0,0,-1,-2,-1]),(15,b [0,2] [q 17 15 [0,-1,0,0,1],q 8 3 [0,-1,0,1],q 16 12 [0,0,-1,-1,-1],q 13 9 [0,1,0,-1,-1]] 4 [0,5,2] [(0,r ⟨2,4,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[2,0,2,-2,-2,6]),(1,[0,1,0,-1,0,1]),(1,[0,-1,0,1,0,1]),(1,[0,0,2,0,0,2]),(1,[0,1,0,-1,-2,1]),(1,[0,-1,0,-1,0,1])]),(2,r ⟨4,2,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-2,0,-2,2,2,-6]),(1,[-1,2,-1,-1,1,-1]),(1,[-1,-2,-1,3,1,-1]),(1,[-2,0,2,2,2,-2]),(1,[-1,2,-1,-1,-3,-1]),(1,[-1,-2,-1,-1,1,-1])])]),(16,d [0,1,0,0,-1]),(13,d [0,0,-1,-1,-1]),(2,c [q 3 2 [0,0,0,0,1]] 0 [9,5,15,16,13] [(9,d [-1,0,0,0,-1,1]),(5,d [-1,1,0,0,-1,1]),(15,d [-1,-1,-1,-2,-1,1]),(16,d [-1,-1,-1,-2,-1,1]),(13,d [-1,0,0,-1,-1,1])])]),(2,c [q 10 2 [0,0,0,1]] 14 [0,8,9,5,15,16,13] [(0,d [1,0,-1,1,1]),(8,d [1,0,-1,1,1]),(9,c [q 16 8 [0,0,0,0,1],q 14 9 [0,0,0,0,1]] 13 [0,15,5] [(0,d [1,0,-1,1,1,1]),(5,d [0,-1,0,0,1,-1])]),(5,b [1] [q 15 8 [0,1,0,0,1],q 16 12 [0,0,-1,0,1],q 13 9 [0,1,0,0,1],q 14 5 [0,0,0,0,1]] 0 [4] [(4,r ⟨2,4,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[2,0,2,0,2,-6]),(1,[-1,1,0,-1]),(1,[1,-1,0,1,0,-2]),(1,[0,0,2,0,0,-2]),(1,[1,1,0,1,2,-2]),(1,[-1,-1,0,-1])])])])]),(15,c [q 15 12 [0,0,-1]] 8 [0,16,13,14,4,9,5,10,2] [(0,c [q 8 0 [0,0,0,1]] 5 [4,9,16,13,10,14,2] [(16,d [0,-1,-1,0,1]),(13,c [q 13 5 [0,0,0,0,-1]] 4 [9,16,10,14,2] [(9,d [0,0,-1,0,1,-1]),(16,d [0,0,0,0,1,-1]),(10,d [0,0,-1,0,1,-1]),(14,d [1,1,-1,1,2,-2]),(2,d [-1,-1,-1,-1,1,-1])]),(10,b [1,2] [q 17 15 [0,-1,0,0,1],q 12 3 [0,0,1,0,-1],q 9 4 [0,0,1,0,-1],q 16 13 [0,-1,-1,0,1],q 10 5 [0,0,0,0,-1]] 14 [2] [(2,d [-1,-1,0,-1,0,-1])]),(14,c [q 13 9 [0,1,0,0,-1],q 16 4 [0,0,0,0,-1],q 14 5 [0,0,0,0,-1]] 10 [2] [(2,r ⟨2,6,1,2,2,2,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,4,2,6,-4,-2]),(1,[-1,1,0,0,0,-1]),(1,[0,0,0,2]),(1,[0,2,2,2,-2]),(1,[0,2,0,2,-2]),(1,[-1,-1,0,0,0,-1])])]),(2,b [0] [q 16 8 [-1,0,0,-1,-1],q 14 9 [-1,0,0,-1,-1],q 5 2 [0,0,0,0,1]] 10 [0,4,13] [(0,d [0,0,-1,-1,0,1]),(4,b [4] [q 17 13 [0,-1,0,0,0,-1],q 10 4 [0,0,0,0,0,1]] 3 [0] [(0,d [-2,2,1,0,-2,-1,-3])])])]),(16,c [q 16 8 [0,0,0,-1],q 14 9 [0,0,0,-1]] 13 [0,4,5,10,2] [(0,c [q 13 0 [0,0,0,0,1]] 4 [10,5,2] [(10,b [0,4] [q 17 13 [0,-1,0,0,0,1],q 3 0 [0,0,0,0,1,1],q 10 4 [0,0,0,0,0,-1]] 5 [2] [(2,d [-2,2,1,0,-3,-2,-2])]),(2,d [-1,0,0,0,-1,-1])]),(4,c [q 13 4 [0,0,0,0,1]] 5 [0,10,2] [(0,c [q 5 0 [0,0,0,0,0,1]] 2 [10] [(10,d [3,0,1,-3,-2,1,-3])]),(10,d [0,0,1,-1,-1,-1]),(2,c [q 5 2 [0,0,0,0,0,1]] 0 [10] [(10,d [7,-2,-1,-5,-2,7,-3])])]),(5,d [0,-1,0,-1,-1]),(2,c [q 13 2 [0,0,0,0,1]] 4 [0,5,10] [(0,d [-1,0,0,0,-1,-1]),(10,b [0,4] [q 17 13 [0,-1,0,0,0,1],q 3 2 [0,0,0,0,1,1],q 10 4 [0,0,0,0,0,-1]] 5 [0] [(0,d [-6,5,3,1,-6,-4,-7])])])]),(13,c [q 13 8 [0,0,0,-1],q 14 4 [0,-1,0,-1]] 9 [0,10,16,5,2] [(0,c [q 9 0 [0,0,0,0,1]] 16 [10,5,2] [(10,b [0,4] [q 17 9 [0,0,0,0,0,1],q 3 0 [0,1,0,0,1,1],q 16 10 [0,0,0,0,0,1]] 5 [2] [(2,d [-3,0,2,1,-4,-3,-3])]),(5,d [0,-1,-2,-1,0,-1]),(2,d [-1,-1,0,0,-1,-1])]),(16,b [0,1,3] [q 17 13 [0,0,1,1,-1],q 8 3 [0,-1,-1,0,1],q 16 9 [0,0,0,0,-1],q 14 10 [0,0,1,0,-1]] 4 [0,5,2] [(0,c [q 4 2 [-1,1,0,1,0,-1]] 0 [5] [(5,d [0,1,-1,2,-1,-5,-4])]),(2,c [q 4 2 [0,0,0,0,0,1]] 0 [5] [(5,d [5,-4,-1,-3,-1,5,-4])])]),(2,c [q 9 2 [0,0,0,0,1]] 16 [0,5,10] [(0,d [-1,-1,0,0,-1,-1]),(5,d [0,-1,-2,-1,0,-1]),(10,b [0,4] [q 17 9 [0,0,0,0,0,1],q 3 2 [0,1,0,0,1,1],q 16 10 [0,0,0,0,0,1]] 5 [0] [(0,d [-6,1,4,2,-6,-5,-7])])])]),(14,c [q 14 8 [0,0,0,-1]] 9 [0,13,16,10,4,5,2] [(0,c [q 9 0 [0,0,0,0,1]] 4 [13,16,10,2,5] [(13,d [0,-1,0,-1,0,1]),(16,d [0,-1,-1,-1,0,1]),(10,b [0,3] [q 17 13 [0,-1,0,0,0,1],q 9 2 [-1,0,1,1,-1,-1],q 10 4 [0,0,0,0,0,-1]] 3 [16,0,5] [(16,d [0,4,3,1,-1,1,-5]),(0,d [0,2,-1,-2,2,3,-5])]),(2,d [1,0,-1,-1,1,1])]),(13,d [0,0,-1,-1,1]),(16,d [0,0,-2,-1,1]),(4,b [1,2] [q 17 15 [0,-1,1,0,-1],q 12 3 [0,0,0,0,1],q 16 13 [0,-1,0,0,-1],q 9 4 [0,0,0,0,1],q 10 5 [0,0,-1,0,1]] 0 [2] [(2,r ⟨7,7,2,6,2,2,2⟩ ⟨0,1,-3,0,0,0,0⟩ [(1,[]),(1,[0,0,0,0,0,-7]),(1,[-1,2,2,-1,-4,-1]),(1,[-3,-1,-1,4,2,-3]),(1,[-1,2,2,-1,3,-1]),(1,[-1,2,-5,-1,3,-1]),(1,[-1,-5,2,-1,-4,-1])])]),(2,c [q 9 2 [0,0,0,0,1]] 4 [16,0,13,5,10] [(16,d [0,-1,-1,-1,0,1]),(0,d [1,0,-1,-1,1,1]),(13,d [0,-1,0,-1,0,1]),(10,b [3] [q 17 13 [0,-1,0,0,0,1],q 10 4 [0,0,0,0,0,-1]] 3 [16,0,5] [(16,d [1,4,2,0,1,2,-5]),(0,d [-2,2,1,0,-2,1,-5])])])]),(2,c [q 8 2 [0,0,0,1]] 13 [16,14,0,4,9,5,10] [(16,b [1,2] [q 17 15 [0,0,1,0,-1],q 12 3 [0,-1,0,0,1],q 16 13 [0,0,0,0,-1],q 9 4 [0,-1,0,0,1],q 10 5 [0,-1,-1,0,1]] 14 [0] [(0,d [-1,-1,0,-1,0,-1])]),(0,d [-1,-1,0,-1,-1]),(4,c [q 13 4 [0,0,0,0,1]] 16 [14,0,9,5,10] [(0,d [-1,-1,-1,-1,0,-2]),(9,b [0,1,2,3] [(17,15,2,[0,-1,2,0,-1,1]),(12,8,2,[0,1,2,0,1,1]),q 3 2 [0,1,1,1,0,1],(16,13,2,[0,-1,0,0,-1,1]),(9,4,2,[0,-1,0,0,1,-1]),q 14 10 [0,0,1,0,0,1]] 5 [0] [(0,d [-3,0,-1,-3,-1,-3,-4])]),(5,d [0,-1,-1,0,0,-1]),(10,b [3] [q 17 9 [0,0,0,0,0,1],q 16 10 [0,0,0,0,0,1]] 3 [5,14,0] [(14,d [2,5,1,2,-2,2,-5]),(0,d [-3,5,1,-3,-2,2,-10])])]),(9,c [q 13 9 [0,0,0,0,1],q 16 4 [0,-1,0,0,1],q 14 5 [0,-1,0,0,1]] 10 [0] [(0,r ⟨6,2,1,2,2,2,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[0,0,-2,-6,-4,2]),(1,[-3,3,-1,-3,-2,-2]),(1,[0,0,-2,0,-4,2]),(1,[0,0,4,0,2,2]),(1,[0,0,-2,0,2,2]),(1,[-3,-3,-1,-3,-2,-2])])]),(5,c [q 13 5 [0,0,0,0,1]] 4 [16,9,14,0,10] [(16,d [0,0,0,0,-1,-1]),(9,d [0,0,-1,0,-1,-1]),(14,d [1,1,-1,1,-2,-2]),(0,d [-1,-1,-1,-1,-1,-1]),(10,d [0,0,-1,0,-1,-1])])])]),(16,c [q 16 12 [0,0,-1]] 10 [0,15,13,14,8,4,9,5,2] [(0,c [q 10 0 [0,0,0,1]] 5 [15,13,2,14,8,4,9] [(15,d [1,0,-1,1,1]),(13,c [q 15 4 [0,0,0,0,-1],q 13 5 [0,0,0,0,-1]] 9 [2,8,14] [(2,d [1,0,-1,1,1,1]),(14,d [0,-1,0,0,1,-1])]),(2,d [1,0,-1,1,1]),(14,c [q 15 8 [0,1,0,0,-1],q 13 9 [0,1,0,0,-1],q 14 5 [0,0,0,0,-1]] 4 [2] [(2,r ⟨4,2,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-2,0,-2,0,4,-6]),(1,[-3,2,-1,-2,2,-3]),(1,[1,-2,-1,2,2,1]),(1,[-2,0,2,0,0,-2]),(1,[1,2,-1,2,-2,1]),(1,[-3,-2,-1,-2,2,-3])])])]),(14,b [1] [q 17 8 [0,0,0,-1],q 14 10 [0,0,0,-1]] 5 [0,3,4,15,9,13,2] [(0,c [q 5 0 [0,0,0,0,1]] 3 [4,15,2,9,13] [(15,r ⟨4,2,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[4,0,-2,-2,6,-2]),(1,[0,2,-1,-1,1,1]),(1,[0,-2,-1,3,1,1]),(1,[0,0,2,-2,2,-2]),(1,[0,2,-1,-1,1,-3]),(1,[0,-2,-1,-1,1,1])]),(2,d [-1,1,0,0,-1,-1]),(9,d [0,1,0,-1,0,-1]),(13,d [0,1,-1,0,0,-1])]),(15,d [0,-1,-1,-1,1]),(13,c [q 15 4 [0,0,0,0,-1],q 13 5 [0,0,0,0,-1]] 3 [0,9,2] [(0,c [q 3 0 [0,0,0,0,0,1]] 9 [2] [(2,d [-1,2,0,-1,1,-4,-1])]),(9,d [0,0,-1,-2,1,-1]),(2,c [q 3 2 [0,0,0,0,0,1]] 9 [0] [(0,d [-4,-1,3,2,1,-4,-7])])]),(2,c [q 5 2 [0,0,0,0,1]] 3 [4,15,0,9,13] [(15,r ⟨2,4,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-4,0,2,2,-6,2]),(1,[-1,1,0,0,-1,1]),(1,[-1,-1,0,2,-1,1]),(1,[-2,0,2,0,-2]),(1,[-1,1,0,0,-1,-1]),(1,[-1,-1,0,0,-1,1])]),(0,d [-1,1,0,0,-1,-1]),(9,d [0,1,0,-1,0,-1]),(13,d [0,1,-1,0,0,-1])])]),(4,d [0,1,-1,1]),(5,b [1] [q 17 15 [0,-1,0,-1],q 10 5 [0,0,0,1]] 3 [0,13,14,8,4,9,2] [(0,c [q 3 0 [0,0,0,0,1]] 2 [13,14,8,4,9] [(13,d [-1,0,0,0,-1,1]),(14,d [-1,0,0,0,-1,1]),(8,d [-1,-2,-1,-2,-1,1]),(4,d [-1,-1,-1,-2,-1,1]),(9,d [-1,-1,0,-1,-1,1])]),(13,d [0,-1,-1,-2,-1]),(14,d [0,-1,-1,-2,-1]),(8,b [1] [q 8 3 [0,0,0,0,-1],q 13 9 [0,0,0,1,1],q 14 10 [0,-1,0,0,1]] 4 [0,5,2] [(0,r ⟨2,4,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[2,-4,2,4,4,6]),(1,[0,0,0,0,1,1]),(1,[0,0,0,0,-1,1]),(1,[0,-2,2,2,2,2]),(1,[0,0,0,2,1,1]),(1,[0,-2,0,0,1,1])]),(2,r ⟨4,2,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-2,4,-2,-4,-4,-6]),(1,[-1,2,-1,-2,0,-1]),(1,[-1,2,-1,-2,-4,-1]),(1,[-2,0,2,0,0,-2]),(1,[-1,2,-1,2,0,-1]),(1,[-1,-2,-1,-2,0,-1])])]),(9,d [0,0,-1,-1,-1]),(2,c [q 3 2 [0,0,0,0,1]] 0 [13,14,8,4,9] [(13,d [-1,0,0,0,-1,1]),(14,d [-1,0,0,0,-1,1]),(8,d [-1,-2,-1,-2,-1,1]),(4,d [-1,-1,-1,-2,-1,1]),(9,d [-1,-1,0,-1,-1,1])])]),(2,c [q 10 2 [0,0,0,1]] 5 [0,15,13,14,8,4,9] [(0,d [1,0,-1,1,1]),(15,d [1,0,-1,1,1]),(13,c [q 15 4 [0,0,0,0,-1],q 13 5 [0,0,0,0,-1]] 9 [0,8,14] [(0,d [1,0,-1,1,1,1]),(14,d [0,-1,0,0,1,-1])]),(14,c [q 15 8 [0,1,0,0,-1],q 13 9 [0,1,0,0,-1],q 14 5 [0,0,0,0,-1]] 0 [4] [(4,r ⟨2,4,1,1,2,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[2,0,2,0,-4,-6]),(1,[-1,1,0,-1]),(1,[1,-1,0,1,0,-2]),(1,[0,0,2,0,-2,-2]),(1,[1,1,0,1,-2,-2]),(1,[-1,-1,0,-1])])])])]),(2,c [q 12 2 [0,0,1]] 8 [4,15,16,0,9,5,13,14,10] [(15,c [q 15 8 [0,0,0,-1],q 16 4 [0,-1,0,-1],q 13 9 [0,0,0,-1],q 14 5 [0,-1,0,-1]] 0 [10] [(10,p ⟨2,0,0,1,0,1,0⟩ ⟨2,2,1,0,2,0,1⟩ 3 2 [(1,[1,-1,1,-1]),(1,[1,-1,0,0,-1]),(1,[]),(1,[]),(1,[1,-1,1,0,-1]),(1,[0,0,0,-1]),(1,[0,-1])])]),(16,c [q 16 8 [0,0,0,-1],q 14 9 [0,0,0,-1]] 15 [4,0,13,5,10] [(4,d [0,-1,0,-1,-1]),(0,d [-1,-1,-1,0,-1]),(5,d [0,-1,0,-1,-1])]),(0,d [-1,-1,-1,-1]),(13,c [q 13 8 [0,0,0,-1],q 14 4 [0,-1,0,-1]] 15 [16,0,9,5,10] [(0,d [-1,-1,-1,0,-1]),(9,d [0,0,0,-1,-1]),(5,d [0,-1,0,-1,-1])]),(14,c [q 14 8 [0,0,0,-1]] 15 [16,13,4,0,9,5,10] [(4,d [0,-1,0,-1,-1]),(0,d [-1,-1,-1,0,-1]),(9,d [0,0,0,-1,-1]),(5,d [0,-1,0,-1,-1])])])]),(2,c [q 17 0 [-1,-1],q 6 2 [0,1]] 11 [3,8,4,12,9,5,15,16,13,14,10] [(3,c [q 11 3 [0,0,1]] 5 [8,12,9,15,16,13,14,10,4] [(15,d [0,0,1,1]),(16,d [0,0,1,1]),(13,d [0,0,1,1]),(14,d [0,0,1,1]),(10,d [0,0,1,1])]),(4,c [q 14 3 [0,0,1],q 11 4 [0,0,1]] 5 [12,15,16,13,8,9,10] [(15,d [0,0,1,1]),(16,d [0,0,1,1]),(13,d [0,0,1,1]),(10,d [0,0,1,1])]),(5,c [q 16 3 [0,0,1],q 11 5 [0,0,1]] 10 [15,8,4,12,13,14,9] [(4,b [0,2] [q 17 12 [0,0,1,-1],q 16 13 [0,0,1,-1],q 10 4 [0,0,0,1]] 14 [0,15,3,8,9] [(0,d [1,1,0,-1,1]),(3,d [0,0,0,-1,1]),(8,c [q 14 8 [0,0,0,0,1]] 3 [0,15,9] [(0,d [1,1,1,0,0,1]),(15,d [0,0,1,0,0,1]),(9,d [0,0,1,-2,1,-1])]),(9,c [q 8 3 [0,0,1,0,-1],q 14 9 [0,0,0,0,1]] 0 [15] [(15,r ⟨1,6,2,2,1,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-3,-4,-2,1,-1,-3]),(1,[-1,-1,-1,0,0,-1]),(1,[-1,-1,0,0,-1,-1]),(1,[-1,-1,-1,1]),(1,[0,0,0,0,0,-1]),(1,[-1,-1])])])]),(14,b [2] [q 17 8 [0,0,0,-1],q 14 10 [0,0,0,-1]] 12 [0,15,4,9,13] [(0,b [0,2] [q 17 12 [-1,-1,0,0,-1],q 8 0 [-1,-1,0,1],q 16 13 [-1,-1,0,0,-1]] 4 [9,15,3] [(9,d [1,1,1,0,1,1]),(15,d [0,0,1,-1,0,1])]),(15,b [2] [q 15 12 [0,0,0,0,-1],q 16 9 [0,0,0,-1,-1]] 3 [0,4,13] [(0,d [1,1,1,0,0,1]),(13,b [0,1,2] [q 17 15 [0,0,1,0,1,1],q 12 8 [0,0,-1,-1,0,-1],q 16 13 [0,0,1,0,0,1],q 9 3 [0,0,1,1,1]] 0 [4] [(4,d [3,3,2,-1,1,1,-1])])]),(4,c [q 12 4 [0,0,0,0,1]] 15 [0,9,13] [(0,r ⟨1,7,2,1,3,1,1⟩ ⟨0,0,0,0,0,0,1⟩ [(1,[]),(1,[-4,-5,-2,2,1,3]),(1,[-1,-1,-1,0,0,1]),(1,[-1,-1,0,1]),(1,[-2,-2,-1,1,1,1]),(1,[0,0,0,0,0,1]),(1,[-1,-1])]),(9,d [0,0,1,-2,-1,-1])])])])])])
def zi3 : List V7:=[⟨1,1,4,1,2,1,10⟩,⟨1,2,1,4,1,1,10⟩]
def zi0 : List V7:=[⟨1,1,1,1,1,2,1⟩,⟨1,1,2,1,2,1,2⟩,⟨1,2,1,1,2,1,2⟩,⟨1,2,2,4,1,5,3⟩,⟨1,2,2,4,3,5,1⟩,⟨1,3,1,2,1,1,5⟩,⟨1,3,1,2,5,1,1⟩,⟨1,3,3,1,2,2,4⟩,⟨1,3,3,1,4,2,2⟩,⟨1,3,3,4,1,5,5⟩,⟨1,3,3,4,5,5,1⟩,⟨2,1,1,2,2,2,2⟩,⟨2,1,1,3,1,5,1⟩,⟨2,1,3,1,1,1,5⟩,⟨2,1,3,1,5,1,1⟩,⟨2,1,4,2,3,1,5⟩,⟨2,1,4,2,5,1,3⟩,⟨2,4,1,2,3,1,5⟩,⟨2,4,1,2,5,1,3⟩,⟨3,1,1,2,1,5,1⟩,⟨4,2,2,1,1,5,3⟩,⟨4,2,2,1,3,5,1⟩,⟨4,3,3,1,1,5,5⟩,⟨4,3,3,1,5,5,1⟩]
def zjb : List V7:=[⟨1,6,1,1,1,2,2⟩,⟨1,6,2,2,1,1,1⟩,⟨1,7,1,1,3,1,2⟩,⟨1,7,2,1,3,1,1⟩,⟨2,4,1,1,2,1,1⟩,⟨2,6,1,2,2,2,1⟩,⟨4,2,1,1,2,1,1⟩,⟨6,1,1,1,1,2,2⟩,⟨6,1,2,2,1,1,1⟩,⟨6,2,1,2,2,2,1⟩,⟨7,1,1,1,3,1,2⟩,⟨7,1,2,1,3,1,1⟩,⟨7,7,2,2,2,6,2⟩,⟨7,7,2,6,2,2,2⟩]
def zhq : List (V7 × V7 × Nat × Nat):=[(⟨0,1,1,0,0,2,0⟩,⟨1,0,0,1,1,0,1⟩,1,0)]
def zic : List (V7 × V7 × Nat × Nat):=[(⟨0,2,0,1,0,1,0⟩,⟨2,2,1,0,2,0,1⟩,3,2),(⟨2,0,0,1,0,1,0⟩,⟨2,2,1,0,2,0,1⟩,3,2)]
def zh9 (rays:List V7) (planes:List (V7 × V7 × Nat × Nat)) : Nat→CT→Bool
  | 0,_ => false
  | _+1,CT.dead _ => true
  | _+1,CT.ray r _ _ => rays.contains r
  | _+1,CT.plane r1 r2 i1 i2 _ => planes.contains (r1,r2,i1,i2)
  | fuel+1,CT.branch _ _ _ chs => chs.all (fun p => zh9 rays planes fuel p.2)
def zjx (l:List Int) : List Int:=l.map (fun x => -x)
def lSq (l:List Int) : List Int:=l.map (fun x => 2*x)
def zjy (l1 l2 : List Int) : List Int:=l1.flatMap (fun a => l2.map (fun b => a+b))
def zhb (q:Int) (l:List Int) : Bool:=(l.count q) % 2 == 1
def zix : List Bool→Bool
  | [] => false
  | b :: bs => b != zix bs
def zik (Q:List Int) (l:List Int) : Bool:=zix (Q.map (fun q => zhb q l))
def zgy (S0 S1 S2 S3 : List Int) (useV:Bool) (Q:List Int) : Bool :=
  let UV:=if useV then zjy S0 (zjx S3) ++ zjy S1 (zjx S2) else zjy S0 (zjx S2) ++ zjy S1 (zjx S3)
  let constL:=zjy UV (zjx UV)
  let A:=S0 ++ S1
  let B:=S2 ++ S3
  let okConst:=zik Q constL
  let okVar (Sc AB : List Int) (x:Int) : Bool :=
    let lin:=zjy [x] (zjx Sc) ++ zjy [-x] Sc
    let sqt:=lSq (zjy [x] (zjx AB) ++ zjy [-x] AB)
    !(zik Q (lin ++ sqt))
  okConst && S0.all (okVar S0 A) && S1.all (okVar S1 A) && S2.all (okVar S2 B) && S3.all (okVar S3 B)
def zh4 (acc:Int) : List Int→List Int
  | [] => [acc]
  | x :: xs => acc :: zh4 (acc+x) xs
def zh8 (v:V7) : List Int:=[v.x0,v.x1,v.x2,v.x3,v.x4,v.x5,v.x6]
def zhz (sa:Nat) (r:V7) (pA pB : Int) : List Int × List Int × List Int × List Int :=
  let ls:=zh8 r
  let As:=zh4 0 (ls.take (sa - 1))
  let Bs:=zh4 0 (ls.drop (sa - 1))
  (As.filter (fun x => x % 2 == pA),As.filter (fun x => x % 2 != pA),
   Bs.filter (fun x => x % 2 == pB),Bs.filter (fun x => x % 2 != pB))
abbrev zjt:=List Int × List Int × List Int × List Int × Bool × List Int
abbrev ziz:=List Int × List Int × List Int × List Int
def zec (sa n0 n1 n2 n3 : Nat) (rays:List V7) (certs:List zjt) (survs:List ziz) : Bool :=
  rays.all fun r =>
    [(0,0),(0,1),(1,0),(1,1)].all fun (pA,pB) =>
      let prof:=zhz sa r pA pB
      if prof.1.length == n0 && prof.2.1.length == n1 && prof.2.2.1.length == n2 && prof.2.2.2.length == n3 then
        certs.any (fun c => c.1 == prof.1 && c.2.1 == prof.2.1 && c.2.2.1 == prof.2.2.1 && c.2.2.2.1 == prof.2.2.2 && zgy c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2)
        || survs.contains prof
      else true
def zfz : List zjt:=[([1,3,9],[0,4,8,10],[0,10],[],false,[4,8,14,16]),([1,7,9],[0,2,6,10],[0,10],[],false,[4,8,14,16])]
def zf7 : List zjt:=[([0,4,8],[1,7],[0,2,4,8],[],false,[8]),([0,4,8],[1,7],[0,4,6,8],[],false,[8])]
def zf9 : List zjt:=[([0],[1,3,5,9],[0,6],[1,9],false,[2,4,6,8]),([0],[1,3,5,9],[0,8],[3,9],false,[2,4,6,8]),([0],[1,3,5,9],[1,9],[0,6],false,[2,4,6,8]),([0],[1,3,5,9],[3,9],[0,8],false,[2,4,6,8]),([9],[0,4,6,8],[0,6],[1,9],false,[2,4,6,8]),([9],[0,4,6,8],[0,8],[3,9],false,[2,4,6,8]),([9],[0,4,6,8],[1,9],[0,6],false,[2,4,6,8]),([9],[0,4,6,8],[3,9],[0,8],false,[2,4,6,8])]
def zfv : List zjt:=[([0,2,4],[3,7],[0,6],[1,7],false,[6,8,12]),([0,2,4],[3,7],[1,7],[0,6],false,[6,8,12]),([0,2,6],[3,7],[0,2],[1,7],false,[4,8,10,14]),([0,2,6],[3,7],[0,6],[5,7],true,[4,8,10,14]),([0,2,6],[3,7],[1,7],[0,2],true,[4,8,10,14]),([0,2,6],[3,7],[5,7],[0,6],false,[4,8,10,14]),([0,2,6],[7,9],[0,4],[3,9],false,[4,8,14]),([0,2,6],[7,9],[0,6],[5,9],false,[4,8,14]),([0,2,6],[7,9],[3,9],[0,4],false,[4,8,14]),([0,2,6],[7,9],[5,9],[0,6],false,[4,8,14]),([0,4,10],[7,11],[0,6],[1,11],false,[4,14]),([0,4,10],[7,11],[0,10],[5,11],false,[4,14]),([0,4,10],[7,11],[1,11],[0,6],false,[4,14]),([0,4,10],[7,11],[5,11],[0,10],false,[4,14]),([1,5,7],[0,4],[0,2],[1,7],false,[4,8,10,14]),([1,5,7],[0,4],[0,6],[5,7],true,[4,8,10,14]),([1,5,7],[0,4],[1,7],[0,2],true,[4,8,10,14]),([1,5,7],[0,4],[5,7],[0,6],false,[4,8,10,14]),([1,7,11],[0,4],[0,6],[1,11],false,[4,14]),([1,7,11],[0,4],[0,10],[5,11],false,[4,14]),([1,7,11],[0,4],[1,11],[0,6],false,[4,14]),([1,7,11],[0,4],[5,11],[0,10],false,[4,14]),([3,5,7],[0,4],[0,6],[1,7],false,[6,8,12]),([3,5,7],[0,4],[1,7],[0,6],false,[6,8,12]),([3,7,9],[0,2],[0,4],[3,9],false,[4,8,14]),([3,7,9],[0,2],[0,6],[5,9],false,[4,8,14]),([3,7,9],[0,2],[3,9],[0,4],false,[4,8,14]),([3,7,9],[0,2],[5,9],[0,6],false,[4,8,14])]
def zch : List ziz:=[([0,2,4],[1,3],[0,4],[1,3]),([0,2,4],[1,3],[1,3],[0,4]),([0,2,4],[1,5],[0,2],[3,5]),([0,2,4],[1,5],[3,5],[0,2]),([1,3,5],[0,4],[0,2],[3,5]),([1,3,5],[0,4],[3,5],[0,2])]
def zf4 : List zjt:=[([0],[1,7],[0,2,4,6],[5,7],false,[4,6,12]),([0],[1,7],[1,3,5,7],[0,2],false,[4,6,12]),([1],[0,8],[0,2,6,8],[1,5],false,[2,8,12,14]),([1],[0,8],[0,2,6,8],[3,7],false,[2,8,12,14]),([7],[0,6],[0,2,4,6],[5,7],false,[4,6,12]),([7],[0,6],[1,3,5,7],[0,2],false,[4,6,12]),([7],[0,8],[0,2,6,8],[1,5],false,[2,8,12,14]),([7],[0,8],[0,2,6,8],[3,7],false,[2,8,12,14])]
theorem zig : ziv 10 zim [⟨1,1,1,1,1,1,-1⟩] zjg=true:=by decide
theorem zih : ziv 10 zil [⟨1,1,1,1,-1,-1,-1⟩] zi5=true:=by decide
theorem zh2 : ziv 10 zin [⟨1,1,-1,-1,-1,-1,-1⟩] zji=true:=by decide
theorem zie : zh9 zi3 [] 10 zjg=true:=by decide
theorem zhu : zh9 zi0 zhq 10 zi5=true:=by decide
theorem zh5 : zh9 zjb zic 10 zji=true:=by decide
theorem zfa : zec 7 3 4 2 0 zi3 zfz []=true:=by decide
theorem zfp : zec 7 5 2 2 0 zi3 [] []=true:=by decide
theorem zfn : zec 5 3 2 4 0 zi0 zf7 []=true:=by decide
theorem ze9 : zec 5 1 4 2 2 zi0 zf9 []=true:=by decide
theorem ze2 : zec 5 3 2 2 2 zi0 zfv zch=true:=by decide
theorem zfg : zec 3 1 2 4 2 zjb zf4 []=true:=by decide
lemma zcv (A:R1) :
    A=∑ x ∈ A.coeff.support,zS x (1:ZMod 2):=by
  conv_lhs => rw[zd A]
  rw[Finsupp.sum]
  exact sum_congr rfl fun x hx↦by rw[zx (mem_support_iff.mp hx)]
lemma zdu (A:R1) (q:ℤ) :
    (A*zjj A).coeff q=((A.coeff.support.filter fun x↦x - q ∈ A.coeff.support).card : ZMod 2):=by
  have hA:=zcv A
  conv_lhs => rw[hA]
  rw[map_sum,Finset.sum_mul]
  have hc:∀ x : ℤ,zjj (zS x (1:ZMod 2))=zS (-x) 1:=by
    intro x
    change mapDomain zhj (zS x 1)=_
    rw[mapDomain_single];rfl
  simp_rw[Finset.mul_sum,hc,single_mul_single,mul_one]
  rw[coeff_sum,finsetSum_apply]
  have hinner:∀ x ∈ A.coeff.support,
      (∑ y ∈ A.coeff.support,zS (x+-y) (1:ZMod 2)).coeff q =
      if x - q ∈ A.coeff.support then (1:ZMod 2) else 0:=by
    intro x _
    rw[coeff_sum,finsetSum_apply]
    by_cases hmem : x - q ∈ A.coeff.support
    · rw[if_pos hmem,Finset.sum_eq_single (x - q)]
      · rw[coeff_single,single_apply,if_pos (by omega)]
      · intro y _ hne
        rw[coeff_single,single_eq_of_ne (by omega)]
      · exact fun h↦(h hmem).elim
    · rw[if_neg hmem,sum_eq_zero]
      intro y hy
      rw[coeff_single,single_eq_of_ne (fun heq↦hmem (by convert hy using 1;omega))]
  rw[sum_congr rfl hinner,Finset.sum_boole]
lemma zbc (A:R1) (hA:A.coeff.support.Nonempty) :
    let m:=A.coeff.support.min' hA
    let M:=A.coeff.support.max' hA
    (A*zjj A).coeff (M - m)=(if m < M then 1 else (A.coeff.support.card : ZMod 2)) ∧
    ∀ q : ℤ,M - m < q→(A*zjj A).coeff q=0:=by
  intro m M
  constructor
  · rw[zdu]
    split_ifs with hlt
    · have hflt:A.coeff.support.filter (fun x↦x - (M - m) ∈ A.coeff.support)={M}:=by
        ext x;simp only[mem_filter,mem_singleton]
        constructor
        · rintro ⟨hx,hxm⟩
          have h1:x≤M:=Finset.le_max' _ x hx
          have h2:m≤ x - (M - m):=min'_le _ _ hxm
          omega
        · rintro rfl
          refine ⟨Finset.max'_mem _ hA,?_⟩
          rw[show M - (M - m)=m by omega];exact Finset.min'_mem _ hA
      rw[hflt,card_singleton];rfl
    · have heq:M=m:=le_antisymm (not_lt.mp hlt) (min'_le _ M (Finset.max'_mem _ hA))
      have hflt:A.coeff.support.filter (fun x↦x - (M - m) ∈ A.coeff.support)=A.coeff.support:=by
        ext x;simp[heq]
      rw[hflt]
  · intro q hq
    rw[zdu]
    have hflt:A.coeff.support.filter (fun x↦x - q ∈ A.coeff.support)=∅:=by
      ext x;simp only[mem_filter,notMem_empty,iff_false,not_and]
      intro hx hxq
      have h1:x≤M:=Finset.le_max' _ x hx
      have h2:m≤ x - q:=min'_le _ _ hxq
      omega
    rw[hflt,card_empty];rfl
lemma ze1 (q:ℤ) (hq:0 < q) : (1:R1).coeff q=0:=by
  change (zS (0:ℤ) (1:ZMod 2)).coeff q=0
  rw[coeff_single,single_eq_of_ne (by omega)]
lemma zds {A : R1} (h:A*zjj A=1) : A.coeff.support.card=1:=by
  have hne:A≠0:=by intro h0;rw[h0,zero_mul] at h;exact zero_ne_one h
  have hA:A.coeff.support.Nonempty:=by
    by_contra hempty
    rw[Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne;apply coeff_injective;ext x
    exact notMem_support_iff.mp (by rw[hempty];simp)
  set m:=A.coeff.support.min' hA
  set M:=A.coeff.support.max' hA
  have hmM:m≤M:=min'_le _ M (Finset.max'_mem _ hA)
  by_cases hlt : m < M
  · have h1:=(zbc A hA).1
    rw[if_pos hlt] at h1
    have h0:(A*zjj A).coeff (M - m)=0:=by rw[h];exact ze1 (M - m) (by omega)
    rw[h0] at h1;exact (zero_ne_one h1).elim
  · have heq:m=M:=le_antisymm hmM (not_lt.mp hlt)
    have hsub:A.coeff.support={m}:=by
      ext x;simp only[mem_singleton]
      constructor
      · intro hx;have h1:=min'_le _ x hx;have h2:=Finset.le_max' _ x hx;omega
      · rintro rfl;exact Finset.min'_mem _ hA
    rw[hsub,card_singleton]
lemma zed {A B : R1} (h:A*zjj A+B*zjj B=1)
    (hA:A.coeff.support.card=1) : B=0:=by
  obtain ⟨a,ha⟩:=card_eq_one.mp hA
  have hAeq:A=zS a 1:=by
    rw[zcv A,ha,sum_singleton]
  have hAA:A*zjj A=1:=by
    rw[hAeq]
    change zS a 1*mapDomain zhj (zS a 1)=1
    rw[mapDomain_single,single_mul_single]
    have : a+zhj a=0:=by simp[zhj]
    rw[this,mul_one];rfl
  rw[hAA] at h
  have hBB:B*zjj B=0:=by
    have:=congrArg (1+·) h
    rw[←add_assoc,zgf,zero_add] at this;exact this
  by_contra hBne
  have hB:B.coeff.support.Nonempty:=by
    by_contra hempty
    rw[Finset.not_nonempty_iff_eq_empty] at hempty
    apply hBne;apply coeff_injective;ext x
    exact notMem_support_iff.mp (by rw[hempty];simp)
  set m:=B.coeff.support.min' hB
  set M:=B.coeff.support.max' hB
  by_cases hlt : m < M
  · have h1:=(zbc B hB).1
    rw[if_pos hlt,hBB] at h1;exact (zero_ne_one h1).elim
  · have hmM:m=M:=le_antisymm (min'_le _ M (Finset.max'_mem _ hB)) (not_lt.mp hlt)
    have hsub:B.coeff.support={m}:=by
      ext x;simp only[mem_singleton]
      constructor
      · intro hx;have h1:=min'_le _ x hx;have h2:=Finset.le_max' _ x hx;omega
      · rintro rfl;exact Finset.min'_mem _ hB
    have hBeq:B=zS m 1:=by
      rw[zcv B,hsub,sum_singleton]
    have hBB1:B*zjj B=1:=by
      rw[hBeq]
      change zS m 1*mapDomain zhj (zS m 1)=1
      rw[mapDomain_single,single_mul_single]
      have : m+zhj m=0:=by simp[zhj]
      rw[this,mul_one];rfl
    rw[hBB] at hBB1;exact zero_ne_one hBB1
lemma zap {A B : R1} (h:A*zjj A+B*zjj B=1) :
    ((A.coeff.support.card.choose 2+B.coeff.support.card.choose 2 : Nat) : ZMod 2)=0:=by
  have hp:=congrArg zi4 h
  have hp1:zi4 (1:R1)=0:=by
    change ziy (fun z↦0 < z) (zS 0 1)=0
    rw[zeg];simp
  rw[zi4,zgq,←zi4,←zi4,zda,zda,hp1] at hp
  simpa [Nat.cast_add] using hp
lemma zb7 {A B : R1} (h:A*zjj A+B*zjj B=1)
    (hAo:A.coeff.support.card % 2=1) (hBe:B.coeff.support.card % 2=0)
    (hle:A.coeff.support.card+B.coeff.support.card≤9) :
    (A.coeff.support.card=1∧B.coeff.support.card=0) ∨
    (A.coeff.support.card=3∧B.coeff.support.card=2) ∨
    (A.coeff.support.card=7∧B.coeff.support.card=2) ∨
    (A.coeff.support.card=5∧B.coeff.support.card=4) ∨
    (A.coeff.support.card=3∧B.coeff.support.card=6):=by
  set sA:=A.coeff.support.card
  set sB:=B.coeff.support.card
  have hc2:=zap h
  have hB0:sB=0→ sA=1:=fun hsB↦by
    have hBz:B=0:=by
      apply coeff_injective;ext x
      exact notMem_support_iff.mp (by rw[card_eq_zero.mp hsB];simp)
    rw[hBz,zero_mul,add_zero] at h
    exact zds h
  have hA1:sA=1→ sB=0:=fun hsA↦by
    have hBz:=zed h hsA
    dsimp only[sB];rw[hBz];simp
  have hsA_cases:sA=1∨sA=3∨sA=5∨sA=7∨sA=9:=by omega
  have hsB_cases:sB=0∨sB=2∨sB=4∨sB=6∨sB=8:=by omega
  rcases hsA_cases with r1|r1|r1|r1|r1<;>rcases hsB_cases with r2|r2|r2|r2|r2
  · exact Or.inl ⟨r1,r2⟩
  · have:=hA1 r1;omega
  · have:=hA1 r1;omega
  · have:=hA1 r1;omega
  · have:=hA1 r1;omega
  · have:=hB0 r2;omega
  · exact Or.inr (Or.inl ⟨r1,r2⟩)
  · dsimp only[sA,sB] at r1 r2;rw[r1,r2] at hc2;exact absurd hc2 (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r1,r2⟩)))
  · omega
  · have:=hB0 r2;omega
  · dsimp only[sA,sB] at r1 r2;rw[r1,r2] at hc2;exact absurd hc2 (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r1,r2⟩)))
  · omega
  · omega
  · have:=hB0 r2;omega
  · exact Or.inr (Or.inr (Or.inl ⟨r1,r2⟩))
  · omega
  · omega
  · omega
  · have:=hB0 r2;omega
  · omega
  · omega
  · omega
  · omega
lemma zah {A B : R1} (h:A*zjj A+B*zjj B=1)
    (hA2:2≤A.coeff.support.card) (hB2:2≤B.coeff.support.card) :
    let hA:A.coeff.support.Nonempty:=card_pos.mp (by omega)
    let hB:B.coeff.support.Nonempty:=card_pos.mp (by omega)
    A.coeff.support.max' hA - A.coeff.support.min' hA =
    B.coeff.support.max' hB - B.coeff.support.min' hB:=by
  intro hA hB
  set mA:=A.coeff.support.min' hA;set MA:=A.coeff.support.max' hA
  set mB:=B.coeff.support.min' hB;set MB:=B.coeff.support.max' hB
  have hltA:mA < MA:=by
    by_contra hle;have heq:mA=MA:=le_antisymm (min'_le _ MA (Finset.max'_mem _ hA)) (not_lt.mp hle)
    have hsub:A.coeff.support ⊆ {mA}:=fun x hx↦mem_singleton.mpr (by
      have:=min'_le _ x hx;have:=Finset.le_max' _ x hx;omega)
    have:=card_le_card hsub;simp at this;omega
  have hltB:mB < MB:=by
    by_contra hle;have heq:mB=MB:=le_antisymm (min'_le _ MB (Finset.max'_mem _ hB)) (not_lt.mp hle)
    have hsub:B.coeff.support ⊆ {mB}:=fun x hx↦mem_singleton.mpr (by
      have:=min'_le _ x hx;have:=Finset.le_max' _ x hx;omega)
    have:=card_le_card hsub;simp at this;omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hB1:=(zbc B hB).1;rw[if_pos hltB] at hB1
    have hA0:=(zbc A hA).2 (MB - mB) hlt
    have hc:=congrArg (fun g : R1↦g.coeff (MB - mB)) h
    rw[coeff_add,zA,hA0,hB1,zero_add,ze1 _ (by omega)] at hc
    exact one_ne_zero hc
  · have hA1:=(zbc A hA).1;rw[if_pos hltA] at hA1
    have hB0:=(zbc B hB).2 (MA - mA) hgt
    have hc:=congrArg (fun g : R1↦g.coeff (MA - mA)) h
    rw[coeff_add,zA,hA1,hB0,add_zero,ze1 _ (by omega)] at hc
    exact one_ne_zero hc
lemma zb0 (S:Finset ℤ) :
    let l:=S.sort (· ≤ ·)
    l.length=S.card∧l.Pairwise (· < ·)∧∀ x : ℤ,x ∈ l↔x ∈ S:=by
  intro l
  refine ⟨Finset.length_sort _,?_,fun x↦Finset.mem_sort (· ≤ ·)⟩
  have hle:l.Pairwise (· ≤ ·):=Finset.pairwise_sort S (· ≤ ·)
  have hnd:l.Nodup:=Finset.sort_nodup S (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1,h2⟩↦lt_of_le_of_ne h1 h2
lemma zgn {A B : R1} (h:A*zjj A+B*zjj B=1)
    (hA3:A.coeff.support.card=3) (hB2:B.coeff.support.card=2) :
    ∃ a0 b0 d : ℤ,0 < d ∧
      A.coeff.support={a0,a0+d,a0+2*d} ∧
      B.coeff.support={b0,b0+2*d}:=by
  obtain ⟨hlA,hpA,hmA⟩:=zb0 A.coeff.support
  obtain ⟨hlB,hpB,hmB⟩:=zb0 B.coeff.support
  rw[hA3] at hlA;rw[hB2] at hlB
  rcases hAlist : A.coeff.support.sort (· ≤ ·) with _|⟨a0,_|⟨a1,_|⟨a2,_|_⟩⟩⟩ <;>
    simp[hAlist] at hlA
  rcases hBlist : B.coeff.support.sort (· ≤ ·) with _|⟨b0,_|⟨b1,_|_⟩⟩ <;>
    simp[hBlist] at hlB
  rw[hAlist] at hpA hmA;rw[hBlist] at hpB hmB
  simp only[List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at hpA hpB
  obtain ⟨⟨h01,h02⟩,h12⟩:=hpA
  have hAset:A.coeff.support={a0,a1,a2}:=by
    ext x;rw[←hmA];simp
  have hBset:B.coeff.support={b0,b1}:=by
    ext x;rw[←hmB];simp
  have hspan:=zah h (by omega) (by omega)
  dsimp only at hspan
  have hminA:A.coeff.support.min' (card_pos.mp (by omega))=a0:=by
    apply le_antisymm
    · exact min'_le _ a0 (by rw[hAset];simp)
    · exact Finset.le_min' _ _ _ fun x hx↦by rw[hAset] at hx;simp at hx;rcases hx with rfl|rfl|rfl<;>omega
  have hmaxA:A.coeff.support.max' (card_pos.mp (by omega))=a2:=by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun x hx↦by rw[hAset] at hx;simp at hx;rcases hx with rfl|rfl|rfl<;>omega
    · exact Finset.le_max' _ a2 (by rw[hAset];simp)
  have hminB:B.coeff.support.min' (card_pos.mp (by omega))=b0:=by
    apply le_antisymm
    · exact min'_le _ b0 (by rw[hBset];simp)
    · exact Finset.le_min' _ _ _ fun x hx↦by rw[hBset] at hx;simp at hx;rcases hx with rfl|rfl<;>omega
  have hmaxB:B.coeff.support.max' (card_pos.mp (by omega))=b1:=by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun x hx↦by rw[hBset] at hx;simp at hx;rcases hx with rfl|rfl<;>omega
    · exact Finset.le_max' _ b1 (by rw[hBset];simp)
  rw[hminA,hmaxA,hminB,hmaxB] at hspan
  have hmid:a1 - a0=a2 - a1:=by
    by_contra hne
    set q:=a1 - a0
    have hqpos:0 < q:=by omega
    have hc:=congrArg (fun g : R1↦g.coeff q) h
    rw[coeff_add,zA,zdu,zdu,ze1 q hqpos] at hc
    have hfltA:A.coeff.support.filter (fun x↦x - q ∈ A.coeff.support)={a1}:=by
      ext x;rw[mem_filter,mem_singleton,hAset]
      simp only[mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|rfl,h2⟩<;>rcases h2 with h2|h2|h2<;>omega
      · rintro rfl;exact ⟨Or.inr (Or.inl rfl),Or.inl (by omega)⟩
    have hfltB:B.coeff.support.filter (fun x↦x - q ∈ B.coeff.support)=∅:=by
      ext x;rw[mem_filter,hBset]
      simp only[mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
      rintro (rfl|rfl) (h2|h2)<;>omega
    rw[hfltA,hfltB,card_singleton,card_empty] at hc
    simp at hc
  have ha2:a2=a0+2*(a1 - a0):=by omega
  have hb1:b1=b0+2*(a1 - a0):=by omega
  have ha1:a1=a0+(a1 - a0):=by omega
  refine ⟨a0,b0,a1 - a0,by omega,?_,?_⟩
  · rw[hAset,←ha1,←ha2]
  · rw[hBset,←hb1]
def zjo (g:V7) : Prop :=
  0 < g.x0∧0 < g.x1∧0 < g.x2∧0 < g.x3∧0 < g.x4∧0 < g.x5∧0 < g.x6
lemma V7.dot_zero (g:V7) : V7.zero.dot g=0:=by simp[V7.zero,V7.dot]
lemma V7.dot_add (a b g : V7) : (a.add b).dot g=a.dot g+b.dot g:=by simp[V7.add,V7.dot];ring
lemma V7.dot_sub (a b g : V7) : (a.sub b).dot g=a.dot g - b.dot g:=by simp[V7.sub,V7.dot];ring
lemma V7.dot_smul (c:ℤ) (a g : V7) : (a.smul c).dot g=c*a.dot g:=by simp[V7.smul,V7.dot];ring
lemma V7.dot_comm (a b : V7) : a.dot b=b.dot a:=by simp[V7.dot];ring
lemma V7.dot_basis (i:Nat) (hi:i < 7) (g:V7) : (V7.basis i).dot g=g.get i:=by
  interval_cases i<;>simp[V7.basis,V7.dot,V7.get]
lemma V7.dot_linComb (cs:List ℤ) (E:List V7) (g:V7) (hE:∀ e ∈ E,e.dot g=0) :
    (zis cs E).dot g=0:=by
  induction cs generalizing E with
  | nil => simp[zis,V7.dot_zero]
  | cons c cs ih =>
    cases E with
    | nil => simp[zis,V7.dot_zero]
    | cons e es =>
      simp only[zis,V7.dot_add,V7.dot_smul]
      rw[hE e (List.mem_cons_self ..),mul_zero,zero_add]
      exact ih es fun e' he'↦hE e' (List.mem_cons_of_mem e he')
lemma V7.dot_pos_of_isPos {a g : V7} (hg:zjo g) (ha:a.isPos=true) : 0 < a.dot g:=by
  rcases hg with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  simp only[V7.isPos,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ha
  rcases ha with ⟨⟨⟨⟨⟨⟨⟨a0,a1⟩,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,hgt⟩
  dsimp only[V7.dot]
  have p0:0≤ a.x0*g.x0:=mul_nonneg a0 (le_of_lt h0)
  have p1:0≤ a.x1*g.x1:=mul_nonneg a1 (le_of_lt h1)
  have p2:0≤ a.x2*g.x2:=mul_nonneg a2 (le_of_lt h2)
  have p3:0≤ a.x3*g.x3:=mul_nonneg a3 (le_of_lt h3)
  have p4:0≤ a.x4*g.x4:=mul_nonneg a4 (le_of_lt h4)
  have p5:0≤ a.x5*g.x5:=mul_nonneg a5 (le_of_lt h5)
  have p6:0≤ a.x6*g.x6:=mul_nonneg a6 (le_of_lt h6)
  rcases hgt with (((((h|h)|h)|h)|h)|h)|h<;>nlinarith
lemma V7.dot_ne_zero_of_isSignDef {a g : V7} (hg:zjo g) (ha:a.isSignDef=true) : a.dot g≠0:=by
  simp only[V7.isSignDef,Bool.or_eq_true] at ha
  rcases ha with h1|h2
  · exact ne_of_gt (V7.dot_pos_of_isPos hg h1)
  · have hpos:=V7.dot_pos_of_isPos hg h2
    rw[V7.dot_smul] at hpos;omega
lemma zc2 {forms E : List V7} {pairs : List (Nat × Nat × ℤ × List ℤ)} {g : V7}
    (hE:∀ e ∈ E,e.dot g=0) (hcp:zgv forms E pairs=true) :
    ∀ p ∈ pairs,(zij forms p.1).dot g=(zij forms p.2.1).dot g:=by
  induction pairs with
  | nil => intro p hp;cases hp
  | cons p ps ih =>
    rcases p with ⟨i1,i2,d,cs⟩
    simp only[zgv,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hcp
    rcases hcp with ⟨⟨hd,heq⟩,hrest⟩
    intro q hq
    rcases mem_cons.mp hq with rfl|hq'
    · have hd0:(((zij forms i1).sub (zij forms i2)).smul d).dot g=0:=by
        rw[heq];exact V7.dot_linComb cs E g hE
      rw[V7.dot_smul,V7.dot_sub] at hd0
      have hsub:(zij forms i1).dot g - (zij forms i2).dot g=0 :=
        (mul_eq_zero.mp hd0).resolve_left (by omega)
      dsimp only;omega
    · exact ih hrest q hq'
lemma zcc {E : List V7} {r bez g : V7} {rows : List (ℤ × List ℤ)}
    (hg:zjo g) (hE:∀ e ∈ E,e.dot g=0)
    (hr0:0 < r.x0) (hbez:bez.dot r=1) (hrows:zfw E r 0 rows=true) :
    ∃ d : ℤ,0 < d∧g=r.smul d:=by
  have hstep:∀ (k:Nat) (rs:List (ℤ × List ℤ)),
      zfw E r k rs=true →
      ∀ i : Nat,k≤ i→ i < 7→ r.x0*g.get i=r.get i*g.x0:=by
    intro k rs
    induction rs generalizing k with
    | nil =>
      intro h i hki hi7
      cases k with
      | zero => simp[zfw] at h
      | succ k' =>
        have hk7:k'+1=7:=by
          match k' with
          | 6 => rfl
          | 0|1|2|3|4|5|_+7 => simp[zfw] at h
        omega
    | cons hd tl ih =>
      rcases hd with ⟨d,cs⟩
      intro h i hki hi7
      have hklt:k < 7:=by omega
      have hchk:((d > 0) && (((V7.basis k).smul r.x0).sub ((V7.basis 0).smul (r.get k))).smul d == zis cs E &&
          zfw E r (k+1) tl)=true:=by
        match k,hklt with
        | 0,_|1,_|2,_|3,_|4,_|5,_|6,_ => exact h
      simp only[Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hdpos,heq⟩,htl⟩
      by_cases hik : i=k
      · subst hik
        have h0:((((V7.basis i).smul r.x0).sub ((V7.basis 0).smul (r.get i))).smul d).dot g=0:=by
          rw[heq];exact V7.dot_linComb cs E g hE
        rw[V7.dot_smul,V7.dot_sub,V7.dot_smul,V7.dot_smul,V7.dot_basis i hi7,V7.dot_basis 0 (by omega)] at h0
        have hsub:r.x0*g.get i - r.get i*g.get 0=0:=(mul_eq_zero.mp h0).resolve_left (by omega)
        change r.x0*g.get i - r.get i*g.x0=0 at hsub;omega
      · exact ih (k+1) htl i (by omega) hi7
  have hrel:=hstep 0 rows hrows
  have h0:r.x0*g.x0=r.x0*g.x0:=hrel 0 (by omega) (by omega)
  have h1:r.x0*g.x1=r.x1*g.x0:=hrel 1 (by omega) (by omega)
  have h2:r.x0*g.x2=r.x2*g.x0:=hrel 2 (by omega) (by omega)
  have h3:r.x0*g.x3=r.x3*g.x0:=hrel 3 (by omega) (by omega)
  have h4:r.x0*g.x4=r.x4*g.x0:=hrel 4 (by omega) (by omega)
  have h5:r.x0*g.x5=r.x5*g.x0:=hrel 5 (by omega) (by omega)
  have h6:r.x0*g.x6=r.x6*g.x0:=hrel 6 (by omega) (by omega)
  set d:=bez.dot g
  have hd_eq:r.x0*d=g.x0:=by
    have : r.x0*(bez.dot g)=g.x0*(bez.dot r):=by
      dsimp only[V7.dot];linear_combination
        bez.x0*h0+bez.x1*h1+bez.x2*h2+bez.x3*h3+bez.x4*h4+bez.x5*h5+bez.x6*h6
    rw[hbez,mul_one] at this;exact this
  have hd_pos:0 < d:=by have:=hg.1;nlinarith
  have hmul:∀ a b : ℤ,r.x0*a=b*(r.x0*d)→ a=d*b:=fun a b hab↦by
    have : r.x0*(a - d*b)=0:=by linarith
    have:=(mul_eq_zero.mp this).resolve_left (by omega);omega
  have g0:g.x0=d*r.x0:=by rw[←hd_eq,mul_comm]
  have g1:g.x1=d*r.x1:=hmul g.x1 r.x1 (by rw[hd_eq];exact h1)
  have g2:g.x2=d*r.x2:=hmul g.x2 r.x2 (by rw[hd_eq];exact h2)
  have g3:g.x3=d*r.x3:=hmul g.x3 r.x3 (by rw[hd_eq];exact h3)
  have g4:g.x4=d*r.x4:=hmul g.x4 r.x4 (by rw[hd_eq];exact h4)
  have g5:g.x5=d*r.x5:=hmul g.x5 r.x5 (by rw[hd_eq];exact h5)
  have g6:g.x6=d*r.x6:=hmul g.x6 r.x6 (by rw[hd_eq];exact h6)
  refine ⟨d,hd_pos,?_⟩
  cases g;cases r;dsimp only[V7.smul] at g0 g1 g2 g3 g4 g5 g6 ⊢
  congr 1
lemma zba {E : List V7} {r1 r2 g : V7} {i1 i2 : Nat} {rows : List (ℤ × List ℤ)}
    (hE:∀ e ∈ E,e.dot g=0) (hi1:i1 < 7) (hi2:i2 < 7)
    (hrows:zef E r1 r2 i1 i2 0 rows=true) :
    g=(r1.smul (g.get i1)).add (r2.smul (g.get i2)):=by
  have hstep:∀ (k:Nat) (rs:List (ℤ × List ℤ)),
      zef E r1 r2 i1 i2 k rs=true →
      ∀ i : Nat,k≤ i→ i < 7→ g.get i=g.get i1*r1.get i+g.get i2*r2.get i:=by
    intro k rs
    induction rs generalizing k with
    | nil =>
      intro h i hki hi7
      cases k with
      | zero => simp[zef] at h
      | succ k' =>
        have hk7:k'+1=7:=by
          match k' with
          | 6 => rfl
          | 0|1|2|3|4|5|_+7 => simp[zef] at h
        omega
    | cons hd tl ih =>
      rcases hd with ⟨d,cs⟩
      intro h i hki hi7
      have hklt:k < 7:=by omega
      have hchk:((d > 0) && (((V7.basis k).sub ((V7.basis i1).smul (r1.get k))).sub
            ((V7.basis i2).smul (r2.get k))).smul d == zis cs E &&
          zef E r1 r2 i1 i2 (k+1) tl)=true:=by
        match k,hklt with
        | 0,_|1,_|2,_|3,_|4,_|5,_|6,_ => exact h
      simp only[Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hdpos,heq⟩,htl⟩
      by_cases hik : i=k
      · subst hik
        have h0:((((V7.basis i).sub ((V7.basis i1).smul (r1.get i))).sub
            ((V7.basis i2).smul (r2.get i))).smul d).dot g=0:=by
          rw[heq];exact V7.dot_linComb cs E g hE
        rw[V7.dot_smul,V7.dot_sub,V7.dot_sub,V7.dot_smul,V7.dot_smul,
          V7.dot_basis i hi7,V7.dot_basis i1 hi1,V7.dot_basis i2 hi2] at h0
        have hsub:=(mul_eq_zero.mp h0).resolve_left (by omega)
        linarith
      · exact ih (k+1) htl i (by omega) hi7
  have hrel:=hstep 0 rows hrows
  have h0:=hrel 0 (by omega) (by omega)
  have h1:=hrel 1 (by omega) (by omega)
  have h2:=hrel 2 (by omega) (by omega)
  have h3:=hrel 3 (by omega) (by omega)
  have h4:=hrel 4 (by omega) (by omega)
  have h5:=hrel 5 (by omega) (by omega)
  have h6:=hrel 6 (by omega) (by omega)
  set u:=g.get i1;set v:=g.get i2
  cases g;cases r1;cases r2
  dsimp only[V7.get,V7.smul,V7.add] at h0 h1 h2 h3 h4 h5 h6 ⊢
  congr 1
lemma zal {forms : List V7} {pairs : List (Nat × Nat × ℤ × List ℤ)}
    {piv : Nat} {rest : List Nat} {g : V7}
    (hall:zg2 forms.length (zh6 pairs ++ piv :: rest)=true)
    (heven:∀ v : ℤ,((forms.map fun f↦if f.dot g=v then (1:ZMod 2) else 0).sum)=0)
    (hpairs:∀ p ∈ pairs,(zij forms p.1).dot g=(zij forms p.2.1).dot g) :
    ∃ o ∈ rest,(zij forms piv).dot g=(zij forms o).dot g:=by
  set idxs:=zh6 pairs ++ piv :: rest
  simp only[zg2,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at hall
  rcases hall with ⟨hlen,hmem⟩
  have hsub:Finset.range forms.length ⊆ idxs.toFinset:=by
    intro i hi
    rw[List.mem_toFinset]
    exact hmem i (List.mem_range.mpr (Finset.mem_range.mp hi))
  have hcard_le:idxs.toFinset.card≤ idxs.length:=List.toFinset_card_le idxs
  have hcard_ge:forms.length≤ idxs.toFinset.card:=by
    have:=card_le_card hsub;rwa [Finset.card_range] at this
  have hcard_eq:idxs.toFinset.card=forms.length:=by omega
  have hnd:idxs.Nodup:=by
    have hgo:∀ l : List Nat,l.toFinset.card=l.length→ l.Nodup:=by
      intro l;induction l with
      | nil => intro _;exact List.nodup_nil
      | cons a tl ih =>
        intro hcard
        rw[List.toFinset_cons,List.length_cons] at hcard
        have ha:a ∉ tl:=by
          intro hmem
          have hmem':a ∈ tl.toFinset:=List.mem_toFinset.mpr hmem
          rw[Finset.insert_eq_of_mem hmem'] at hcard
          have hle:=List.toFinset_card_le tl;omega
        rw[card_insert_of_notMem (by rwa [List.mem_toFinset])] at hcard
        exact List.nodup_cons.mpr ⟨ha,ih (by omega)⟩
    exact hgo idxs (by omega)
  have hset_eq:idxs.toFinset=Finset.range forms.length :=
    (Finset.eq_of_subset_of_card_le hsub (by rw[Finset.card_range,hcard_eq])).symm
  set v:=(zij forms piv).dot g
  set F:Nat→ZMod 2:=fun i↦if (zij forms i).dot g=v then 1 else 0
  have hsum_range:(∑ i ∈ Finset.range forms.length,F i) =
      (forms.map fun f↦if f.dot g=v then (1:ZMod 2) else 0).sum:=by
    have hgo:∀ (l:List V7),
        (∑ i ∈ Finset.range l.length,if (l.getD i V7.zero).dot g=v then (1:ZMod 2) else 0) =
        (l.map fun f↦if f.dot g=v then (1:ZMod 2) else 0).sum:=by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw[List.length_cons,Finset.sum_range_succ',map_cons,List.sum_cons,add_comm]
        congr 1
    exact hgo forms
  have hsum_idxs:(idxs.map F).sum=0:=by
    have h1:(idxs.map F).sum=∑ i ∈ idxs.toFinset,F i:=by
      rw[←List.sum_toFinset _ hnd]
    rw[h1,hset_eq,hsum_range,heven v]
  have hpairs_zero:∀ (ps:List (Nat × Nat × ℤ × List ℤ)),
      (∀ p ∈ ps,(zij forms p.1).dot g=(zij forms p.2.1).dot g) →
      ((zh6 ps).map F).sum=0:=by
    intro ps hps
    induction ps with
    | nil => rfl
    | cons p tl ih =>
      rcases p with ⟨i1,i2,d,cs⟩
      simp only[zh6,map_cons,List.sum_cons]
      have heq:=hps (i1,i2,d,cs) (List.mem_cons_self ..)
      have hF:F i1=F i2:=by simp[F,heq]
      have hz2:∀ x : ZMod 2,x+x=0:=by decide
      rw[←add_assoc,hF,hz2,zero_add]
      exact ih fun q hq↦hps q (List.mem_cons_of_mem _ hq)
  dsimp only[idxs] at hsum_idxs
  rw[List.map_append,List.sum_append,hpairs_zero pairs hpairs,zero_add,
    map_cons,List.sum_cons] at hsum_idxs
  have hFpiv:F piv=1:=by simp[F,v]
  rw[hFpiv] at hsum_idxs
  by_contra hno
  push Not at hno
  have hrest0:(rest.map F).sum=0:=by
    have : ∀ l : List Nat,(∀ o ∈ l,(zij forms piv).dot g≠(zij forms o).dot g) →
        (l.map F).sum=0:=by
      intro l hl
      induction l with
      | nil => rfl
      | cons o tl ih =>
        simp only[map_cons,List.sum_cons]
        have hFo:F o=0:=by
          dsimp only[F];rw[if_neg (Ne.symm (hl o (List.mem_cons_self ..)))]
        rw[hFo,zero_add]
        exact ih fun x hx↦hl x (List.mem_cons_of_mem _ hx)
    exact this rest hno
  rw[hrest0,add_zero] at hsum_idxs
  exact one_ne_zero hsum_idxs
theorem zfj (fuel:Nat) (forms:List V7) (rays:List V7) (planes:List (V7 × V7 × Nat × Nat))
    (g:V7) (hg:zjo g)
    (heven:∀ v : ℤ,((forms.map fun f↦if f.dot g=v then (1:ZMod 2) else 0).sum)=0) :
    ∀ (E:List V7) (t:CT),
      (∀ e ∈ E,e.dot g=0) →
      ziv fuel forms E t=true →
      zh9 rays planes fuel t=true →
      (∃ r ∈ rays,∃ d : ℤ,0 < d∧g=r.smul d) ∨
      (∃ p ∈ planes,g=(p.1.smul (g.get p.2.2.1)).add (p.2.1.smul (g.get p.2.2.2))):=by
  induction fuel with
  | zero => intro E t _ h;simp[ziv] at h
  | succ fuel ih =>
    intro E t hE hct hlf
    cases t with
    | dead cs =>
      simp only[ziv] at hct
      exact absurd (V7.dot_linComb cs E g hE) (V7.dot_ne_zero_of_isSignDef hg hct)
    | ray r bez rows =>
      simp only[ziv,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hct
      simp only[zh9,List.contains_iff_mem] at hlf
      rcases hct with ⟨⟨hr0,hbez⟩,hrows⟩
      obtain ⟨d,hd,hgeq⟩:=zcc hg hE hr0 hbez hrows
      exact Or.inl ⟨r,hlf,d,hd,hgeq⟩
    | plane r1 r2 i1 i2 rows =>
      simp only[ziv,Bool.and_eq_true,decide_eq_true_eq] at hct
      simp only[zh9,List.contains_iff_mem] at hlf
      rcases hct with ⟨⟨hi1,hi2⟩,hrows⟩
      exact Or.inr ⟨(r1,r2,i1,i2),hlf,zba hE hi1 hi2 hrows⟩
    | branch pairs piv rest children =>
      simp only[ziv,Bool.and_eq_true] at hct
      simp only[zh9,List.all_eq_true] at hlf
      rcases hct with ⟨⟨hall,hcp⟩,hch⟩
      obtain ⟨o,ho,hpo⟩:=zal hall heven (zc2 hE hcp)
      have hfind:∀ (os:List Nat) (chs:List (Nat × CT)),
          zfi (ziv fuel forms) forms E piv os chs=true →
          (∀ p ∈ chs,zh9 rays planes fuel p.2=true) →
          ∀ o ∈ os,(zij forms piv).dot g=(zij forms o).dot g →
          ∃ ch : CT,ziv fuel forms (E ++ [(zij forms piv).sub (zij forms o)]) ch=true ∧
            zh9 rays planes fuel ch=true:=by
        intro os chs
        induction os generalizing chs with
        | nil => intro _ _ o ho;cases ho
        | cons a os' ih_os =>
          intro hch' hlf' o ho hpo'
          dsimp only[zfi] at hch'
          split_ifs at hch' with hsd
          · rcases mem_cons.mp ho with rfl|ho'
            · exfalso
              have h0:((zij forms piv).sub (zij forms o)).dot g=0:=by
                rw[V7.dot_sub];omega
              exact V7.dot_ne_zero_of_isSignDef hg hsd h0
            · exact ih_os chs hch' hlf' o ho' hpo'
          · cases chs with
            | nil => simp at hch'
            | cons hd tl =>
              rcases hd with ⟨o',ch⟩
              simp only[Bool.and_eq_true,beq_iff_eq] at hch'
              rcases hch' with ⟨⟨hoo',hct_ch⟩,hrest_ch⟩
              rcases mem_cons.mp ho with rfl|ho'
              · subst hoo';exact ⟨ch,hct_ch,hlf' (o,ch) (List.mem_cons_self ..)⟩
              · exact ih_os tl hrest_ch (fun p hp↦hlf' p (List.mem_cons_of_mem _ hp)) o ho' hpo'
      obtain ⟨ch,hct_ch,hlf_ch⟩:=hfind rest children hch hlf o ho hpo
      refine ih (E ++ [(zij forms piv).sub (zij forms o)]) ch ?_ hct_ch hlf_ch
      intro e he
      rcases List.mem_append.mp he with he1|he2
      · exact hE e he1
      · simp only[List.mem_singleton] at he2;rw[he2,V7.dot_sub];omega
def zhe : List ℤ→List ℤ
  | [] => []
  | a :: tl => (tl.map fun b↦b - a) ++ zhe tl
lemma ze (A:R1) (l:List ℤ) (v:ℤ) (hv:0 < v)
    (hp:l.Pairwise (· < ·)) (hmem:∀ x : ℤ,x ∈ l↔x ∈ A.coeff.support) :
    ((zhe l).map fun d↦if d=v then (1:ZMod 2) else 0).sum=(A*zjj A).coeff v:=by
  rw[zdu]
  have hgo:∀ (xs:List ℤ),xs.Pairwise (· < ·) →
      ((zhe xs).map fun d↦if d=v then (1:ZMod 2) else 0).sum =
      (xs.map fun x↦if x - v ∈ xs then (1:ZMod 2) else 0).sum:=by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only[List.pairwise_cons] at hxs
      rcases hxs with ⟨halt,htl⟩
      simp only[zhe,List.map_append,List.sum_append,List.map_map,map_cons,List.sum_cons,ih htl]
      have ha_not:a - v ∉ a :: tl:=by
        simp only[mem_cons,not_or]
        exact ⟨by omega,fun h↦by have:=halt (a - v) h;omega⟩
      rw[if_neg ha_not,zero_add]
      have hterm:∀ b ∈ tl,
          (if b - v ∈ a :: tl then (1:ZMod 2) else 0) =
          (if b - a=v then (1:ZMod 2) else 0)+(if b - v ∈ tl then (1:ZMod 2) else 0):=by
        intro b hb
        simp only[mem_cons]
        by_cases hba : b - v=a
        · have ha_not_tl:a ∉ tl:=fun h↦lt_irrefl a (halt a h)
          rw[if_pos (Or.inl hba),if_pos (by omega),if_neg (by rwa [hba]),add_zero]
        · rw[if_neg (by omega : b - a≠v),zero_add]
          simp[hba]
      have hsum_tl:(tl.map fun x↦if x - v ∈ a :: tl then (1:ZMod 2) else 0).sum =
          (tl.map fun b↦if b - a=v then (1:ZMod 2) else 0).sum +
          (tl.map fun x↦if x - v ∈ tl then (1:ZMod 2) else 0).sum:=by
        have hgen:∀ (xs:List ℤ) (P Q R : ℤ→ZMod 2),(∀ x ∈ xs,P x=Q x+R x) →
            (xs.map P).sum=(xs.map Q).sum+(xs.map R).sum:=by
          intro xs P Q R hP
          induction xs with
          | nil => simp
          | cons b bs ih_b =>
            simp only[map_cons,List.sum_cons]
            rw[hP b (List.mem_cons_self ..),ih_b (fun y hy↦hP y (List.mem_cons_of_mem _ hy))]
            ring
        exact hgen tl _ _ _ hterm
      rw[hsum_tl];rfl
  rw[hgo l hp]
  have hnd:l.Nodup:=hp.imp ne_of_lt
  have hset:l.toFinset=A.coeff.support:=by ext x;rw[List.mem_toFinset,hmem]
  have h1:(l.map fun x↦if x - v ∈ l then (1:ZMod 2) else 0).sum =
      ∑ x ∈ l.toFinset,if x - v ∈ A.coeff.support then (1:ZMod 2) else 0:=by
    rw[←List.sum_toFinset _ hnd]
    apply sum_congr rfl;intro x _
    simp only[hmem]
  rw[h1,hset,Finset.sum_boole]
lemma zl {l : List ℤ} (hp:l.Pairwise (· < ·)) :
    ∀ d ∈ zhe l,0 < d:=by
  induction l with
  | nil => intro d hd;cases hd
  | cons a tl ih =>
    simp only[List.pairwise_cons] at hp
    intro d hd
    simp only[zhe,List.mem_append,mem_map] at hd
    rcases hd with ⟨b,hb,rfl⟩|hd2
    · have:=hp.1 b hb;omega
    · exact ih hp.2 d hd2
lemma zk {A B : R1} (h:A*zjj A+B*zjj B=1)
    (xs ys : List ℤ) (hpx:xs.Pairwise (· < ·)) (hpy:ys.Pairwise (· < ·))
    (hmx:∀ x,x ∈ xs↔x ∈ A.coeff.support) (hmy:∀ y,y ∈ ys↔y ∈ B.coeff.support)
    (forms:List V7) (g:V7)
    (heq:forms.map (fun f↦f.dot g)=zhe xs ++ zhe ys) :
    ∀ v : ℤ,((forms.map fun f↦if f.dot g=v then (1:ZMod 2) else 0).sum)=0:=by
  intro v
  have hmap:(forms.map fun f↦if f.dot g=v then (1:ZMod 2) else 0) =
      (zhe xs ++ zhe ys).map (fun d↦if d=v then (1:ZMod 2) else 0):=by
    rw[←heq,List.map_map];rfl
  rw[hmap,List.map_append,List.sum_append]
  by_cases hv : 0 < v
  · rw[ze A xs v hv hpx hmx,
        ze B ys v hv hpy hmy]
    have hc:=congrArg (fun u : R1↦u.coeff v) h
    rw[coeff_add,zA,ze1 v hv] at hc
    exact hc
  · have hz:∀ l : List ℤ,(∀ d ∈ l,0 < d)→(l.map fun d↦if d=v then (1:ZMod 2) else 0).sum=0:=by
      intro l hl
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only[map_cons,List.sum_cons]
        have ha:a≠v:=by have:=hl a (List.mem_cons_self ..);omega
        rw[if_neg ha,zero_add]
        exact ih fun d hd↦hl d (List.mem_cons_of_mem _ hd)
    rw[hz _ (zl hpx),hz _ (zl hpy),add_zero]
lemma zf6 {S : Finset ℤ} {a z : ℤ} {mid : List ℤ} (hS:S.Nonempty)
    (hsort:S.sort (· ≤ ·)=a :: (mid ++ [z]))
    (hp:(a :: (mid ++ [z])).Pairwise (· < ·)) :
    S.min' hS=a∧S.max' hS=z:=by
  have hmem:∀ x,x ∈ S↔x ∈ a :: (mid ++ [z]):=fun x↦by
    rw[←hsort,Finset.mem_sort]
  have ha_mem:a ∈ S:=(hmem a).mpr (by simp)
  have hz_mem:z ∈ S:=(hmem z).mpr (by simp)
  constructor
  · apply le_antisymm (min'_le _ a ha_mem)
    apply Finset.le_min';intro x hx
    rw[hmem] at hx
    rcases mem_cons.mp hx with rfl|hx'
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hp).1 x hx')
  · apply le_antisymm _ (Finset.le_max' _ z hz_mem)
    apply Finset.max'_le;intro x hx
    rw[hmem] at hx
    have hlast:∀ (l:List ℤ),(l ++ [z]).Pairwise (· < ·)→∀ y ∈ l ++ [z],y≤ z:=by
      intro l hl y hy
      induction l with
      | nil => simp at hy;omega
      | cons b bs ih =>
        simp only[List.cons_append,List.pairwise_cons,mem_cons] at hl hy
        rcases hy with rfl|hy'
        · exact le_of_lt (hl.1 z (by simp))
        · exact ih hl.2 hy'
    exact hlast (a :: mid) (by simpa using hp) x (by simpa using hx)
theorem zgo {A B : R1} (h:A*zjj A+B*zjj B=1)
    (hA:A.coeff.support.card=7) (hB:B.coeff.support.card=2) :
    ∃ r ∈ zi3,∃ a0 b0 d : ℤ,0 < d ∧
      (∀ x : ℤ,x ∈ A.coeff.support↔x ∈ (zh4 0 ((zh8 r).take 6)).map (fun z↦a0+d*z)) ∧
      (∀ x : ℤ,x ∈ B.coeff.support↔x ∈ (zh4 0 ((zh8 r).drop 6)).map (fun z↦b0+d*z)):=by
  obtain ⟨hlA,hpA,hmA⟩:=zb0 A.coeff.support
  obtain ⟨hlB,hpB,hmB⟩:=zb0 B.coeff.support
  rw[hA] at hlA;rw[hB] at hlB
  rcases hAs : A.coeff.support.sort (· ≤ ·) with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|⟨a5,_|⟨a6,_|_⟩⟩⟩⟩⟩⟩⟩ <;>
    simp[hAs] at hlA
  rcases hBs : B.coeff.support.sort (· ≤ ·) with _|⟨b0,_|⟨b1,_|_⟩⟩ <;>
    simp[hBs] at hlB
  rw[hAs] at hpA hmA;rw[hBs] at hpB hmB
  have hltA:=hpA;have hltB:=hpB
  simp only[List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at hltA hltB
  set g:V7:=⟨a1 - a0,a2 - a1,a3 - a2,a4 - a3,a5 - a4,a6 - a5,b1 - b0⟩
  have hgPos:zjo g:=by dsimp only[zjo,g];refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  have hspan:=zah h (by omega) (by omega)
  dsimp only at hspan
  have hmmA:=zf6 (card_pos.mp (by omega)) (by simpa using hAs : A.coeff.support.sort (· ≤ ·)=a0 :: ([a1,a2,a3,a4,a5] ++ [a6])) (by simpa using hpA)
  have hmmB:=zf6 (card_pos.mp (by omega)) (by simpa using hBs : B.coeff.support.sort (· ≤ ·)=b0 :: ([] ++ [b1])) (by simpa using hpB)
  rw[hmmA.1,hmmA.2,hmmB.1,hmmB.2] at hspan
  have hE0:∀ e ∈ ([⟨1,1,1,1,1,1,-1⟩] : List V7),e.dot g=0:=by
    intro e he;simp only[List.mem_singleton] at he;subst he;simp[V7.dot,g];omega
  have heq:zim.map (fun f↦f.dot g)=zhe [a0,a1,a2,a3,a4,a5,a6] ++ zhe [b0,b1]:=by
    simp only[zim,zhe,map_cons,map_nil,List.cons_append,List.nil_append,V7.dot,g]
    refine List.cons.injEq .. |>.mpr ⟨by ring,?_⟩
    repeat (first|rfl|refine List.cons.injEq .. |>.mpr ⟨by ring,?_⟩)
  have heven:=zk h _ _ hpA hpB hmA hmB zim g heq
  rcases zfj 10 zim zi3 [] g hgPos heven _ zjg hE0 zig zie with
    ⟨r,hr,d,hd,hgeq⟩|⟨p,hp,_⟩
  · refine ⟨r,hr,a0,b0,d,hd,?_,?_⟩
    · have h0:a1 - a0=d*r.x0:=congrArg V7.x0 hgeq
      have h1:a2 - a1=d*r.x1:=congrArg V7.x1 hgeq
      have h2:a3 - a2=d*r.x2:=congrArg V7.x2 hgeq
      have h3:a4 - a3=d*r.x3:=congrArg V7.x3 hgeq
      have h4:a5 - a4=d*r.x4:=congrArg V7.x4 hgeq
      have h5:a6 - a5=d*r.x5:=congrArg V7.x5 hgeq
      intro x;rw[←hmA]
      simp only[zh8,List.take,zh4,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
      have e0:a0=a0+d*0:=by ring
      have e1:a1=a0+d*(0+r.x0):=by linarith
      have e2:a2=a0+d*(0+r.x0+r.x1):=by linarith
      have e3:a3=a0+d*(0+r.x0+r.x1+r.x2):=by linarith
      have e4:a4=a0+d*(0+r.x0+r.x1+r.x2+r.x3):=by linarith
      have e5:a5=a0+d*(0+r.x0+r.x1+r.x2+r.x3+r.x4):=by linarith
      have e6:a6=a0+d*(0+r.x0+r.x1+r.x2+r.x3+r.x4+r.x5):=by linarith
      rw[←e0,←e1,←e2,←e3,←e4,←e5,←e6]
    · have h6:b1 - b0=d*r.x6:=congrArg V7.x6 hgeq
      intro x;rw[←hmB]
      simp only[zh8,List.drop,zh4,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
      have e0:b0=b0+d*0:=by ring
      have e1:b1=b0+d*(0+r.x6):=by linarith
      rw[←e0,←e1]
  · cases hp
theorem zgg {A B : R1} (h:A*zjj A+B*zjj B=1)
    (hA:A.coeff.support.card=5) (hB:B.coeff.support.card=4) :
    (∃ r ∈ zi0,∃ a0 b0 d : ℤ,0 < d ∧
      (∀ x : ℤ,x ∈ A.coeff.support↔x ∈ (zh4 0 ((zh8 r).take 4)).map (fun z↦a0+d*z)) ∧
      (∀ x : ℤ,x ∈ B.coeff.support↔x ∈ (zh4 0 ((zh8 r).drop 4)).map (fun z↦b0+d*z))) ∨
    (∃ a0 b0 u v : ℤ,0 < u∧0 < v ∧
      A.coeff.support={a0,a0+v,a0+v+u,a0+v+2*u,a0+2*v+2*u} ∧
      B.coeff.support={b0,b0+v,b0+v+2*u,b0+2*v+2*u}):=by
  obtain ⟨hlA,hpA,hmA⟩:=zb0 A.coeff.support
  obtain ⟨hlB,hpB,hmB⟩:=zb0 B.coeff.support
  rw[hA] at hlA;rw[hB] at hlB
  rcases hAs : A.coeff.support.sort (· ≤ ·) with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|_⟩⟩⟩⟩⟩ <;>
    simp[hAs] at hlA
  rcases hBs : B.coeff.support.sort (· ≤ ·) with _|⟨b0,_|⟨b1,_|⟨b2,_|⟨b3,_|_⟩⟩⟩⟩ <;>
    simp[hBs] at hlB
  rw[hAs] at hpA hmA;rw[hBs] at hpB hmB
  have hltA:=hpA;have hltB:=hpB
  simp only[List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at hltA hltB
  set g:V7:=⟨a1 - a0,a2 - a1,a3 - a2,a4 - a3,b1 - b0,b2 - b1,b3 - b2⟩
  have hgPos:zjo g:=by dsimp only[zjo,g];refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  have hspan:=zah h (by omega) (by omega)
  dsimp only at hspan
  have hmmA:=zf6 (card_pos.mp (by omega)) (by simpa using hAs : A.coeff.support.sort (· ≤ ·)=a0 :: ([a1,a2,a3] ++ [a4])) (by simpa using hpA)
  have hmmB:=zf6 (card_pos.mp (by omega)) (by simpa using hBs : B.coeff.support.sort (· ≤ ·)=b0 :: ([b1,b2] ++ [b3])) (by simpa using hpB)
  rw[hmmA.1,hmmA.2,hmmB.1,hmmB.2] at hspan
  have hE0:∀ e ∈ ([⟨1,1,1,1,-1,-1,-1⟩] : List V7),e.dot g=0:=by
    intro e he;simp only[List.mem_singleton] at he;subst he;simp[V7.dot,g];omega
  have heq:zil.map (fun f↦f.dot g)=zhe [a0,a1,a2,a3,a4] ++ zhe [b0,b1,b2,b3]:=by
    simp only[zil,zhe,map_cons,map_nil,List.cons_append,List.nil_append,V7.dot,g]
    refine List.cons.injEq .. |>.mpr ⟨by ring,?_⟩
    repeat (first|rfl|refine List.cons.injEq .. |>.mpr ⟨by ring,?_⟩)
  have heven:=zk h _ _ hpA hpB hmA hmB zil g heq
  rcases zfj 10 zil zi0 zhq g hgPos heven _ zi5 hE0 zih zhu with
    ⟨r,hr,d,hd,hgeq⟩|⟨p,hp,hgeq⟩
  · left
    refine ⟨r,hr,a0,b0,d,hd,?_,?_⟩
    · have h0:a1 - a0=d*r.x0:=congrArg V7.x0 hgeq
      have h1:a2 - a1=d*r.x1:=congrArg V7.x1 hgeq
      have h2:a3 - a2=d*r.x2:=congrArg V7.x2 hgeq
      have h3:a4 - a3=d*r.x3:=congrArg V7.x3 hgeq
      intro x;rw[←hmA]
      simp only[zh8,List.take,zh4,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
      have e0:a0=a0+d*0:=by ring
      have e1:a1=a0+d*(0+r.x0):=by linarith
      have e2:a2=a0+d*(0+r.x0+r.x1):=by linarith
      have e3:a3=a0+d*(0+r.x0+r.x1+r.x2):=by linarith
      have e4:a4=a0+d*(0+r.x0+r.x1+r.x2+r.x3):=by linarith
      rw[←e0,←e1,←e2,←e3,←e4]
    · have h4:b1 - b0=d*r.x4:=congrArg V7.x4 hgeq
      have h5:b2 - b1=d*r.x5:=congrArg V7.x5 hgeq
      have h6:b3 - b2=d*r.x6:=congrArg V7.x6 hgeq
      intro x;rw[←hmB]
      simp only[zh8,List.drop,zh4,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
      have e0:b0=b0+d*0:=by ring
      have e1:b1=b0+d*(0+r.x4):=by linarith
      have e2:b2=b0+d*(0+r.x4+r.x5):=by linarith
      have e3:b3=b0+d*(0+r.x4+r.x5+r.x6):=by linarith
      rw[←e0,←e1,←e2,←e3]
  · right
    simp only[zhq,List.mem_singleton] at hp
    subst hp
    dsimp only[V7.get,V7.smul,V7.add] at hgeq
    have h0:=congrArg V7.x0 hgeq;have h1:=congrArg V7.x1 hgeq
    have h2:=congrArg V7.x2 hgeq;have h3:=congrArg V7.x3 hgeq
    have h4:=congrArg V7.x4 hgeq;have h5:=congrArg V7.x5 hgeq
    have h6:=congrArg V7.x6 hgeq
    dsimp only[g] at h0 h1 h2 h3 h4 h5 h6
    refine ⟨a0,b0,a2 - a1,a1 - a0,by omega,by omega,?_,?_⟩
    · ext x;rw[←hmA];simp only[mem_cons,not_mem_nil,or_false,mem_insert,mem_singleton]
      have e1:a1=a0+(a1 - a0):=by omega
      have e2:a2=a0+(a1 - a0)+(a2 - a1):=by omega
      have e3:a3=a0+(a1 - a0)+2*(a2 - a1):=by omega
      have e4:a4=a0+2*(a1 - a0)+2*(a2 - a1):=by omega
      rw[←e4,←e3,←e2,←e1]
    · ext x;rw[←hmB];simp only[mem_cons,not_mem_nil,or_false,mem_insert,mem_singleton]
      have e1:b1=b0+(a1 - a0):=by omega
      have e2:b2=b0+(a1 - a0)+2*(a2 - a1):=by omega
      have e3:b3=b0+2*(a1 - a0)+2*(a2 - a1):=by omega
      rw[←e3,←e2,←e1]
theorem zgc {A B : R1} (h:A*zjj A+B*zjj B=1)
    (hA:A.coeff.support.card=3) (hB:B.coeff.support.card=6) :
    (∃ r ∈ zjb,∃ a0 b0 d : ℤ,0 < d ∧
      (∀ x : ℤ,x ∈ A.coeff.support↔x ∈ (zh4 0 ((zh8 r).take 2)).map (fun z↦a0+d*z)) ∧
      (∀ x : ℤ,x ∈ B.coeff.support↔x ∈ (zh4 0 ((zh8 r).drop 2)).map (fun z↦b0+d*z))) ∨
    (∃ a0 u v : ℤ,0 < u∧0 < v ∧
      (A.coeff.support={a0,a0+2*v,a0+2*u+4*v} ∨
       A.coeff.support={a0,a0+2*u+2*v,a0+2*u+4*v})):=by
  obtain ⟨hlA,hpA,hmA⟩:=zb0 A.coeff.support
  obtain ⟨hlB,hpB,hmB⟩:=zb0 B.coeff.support
  rw[hA] at hlA;rw[hB] at hlB
  rcases hAs : A.coeff.support.sort (· ≤ ·) with _|⟨a0,_|⟨a1,_|⟨a2,_|_⟩⟩⟩ <;>
    simp[hAs] at hlA
  rcases hBs : B.coeff.support.sort (· ≤ ·) with _|⟨b0,_|⟨b1,_|⟨b2,_|⟨b3,_|⟨b4,_|⟨b5,_|_⟩⟩⟩⟩⟩⟩ <;>
    simp[hBs] at hlB
  rw[hAs] at hpA hmA;rw[hBs] at hpB hmB
  have hltA:=hpA;have hltB:=hpB
  simp only[List.pairwise_cons,mem_cons,not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at hltA hltB
  set g:V7:=⟨a1 - a0,a2 - a1,b1 - b0,b2 - b1,b3 - b2,b4 - b3,b5 - b4⟩
  have hgPos:zjo g:=by dsimp only[zjo,g];refine ⟨?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  have hspan:=zah h (by omega) (by omega)
  dsimp only at hspan
  have hmmA:=zf6 (card_pos.mp (by omega)) (by simpa using hAs : A.coeff.support.sort (· ≤ ·)=a0 :: ([a1] ++ [a2])) (by simpa using hpA)
  have hmmB:=zf6 (card_pos.mp (by omega)) (by simpa using hBs : B.coeff.support.sort (· ≤ ·)=b0 :: ([b1,b2,b3,b4] ++ [b5])) (by simpa using hpB)
  rw[hmmA.1,hmmA.2,hmmB.1,hmmB.2] at hspan
  have hE0:∀ e ∈ ([⟨1,1,-1,-1,-1,-1,-1⟩] : List V7),e.dot g=0:=by
    intro e he;simp only[List.mem_singleton] at he;subst he;simp[V7.dot,g];omega
  have heq:zin.map (fun f↦f.dot g)=zhe [a0,a1,a2] ++ zhe [b0,b1,b2,b3,b4,b5]:=by
    simp only[zin,zhe,map_cons,map_nil,List.cons_append,List.nil_append,V7.dot,g]
    refine List.cons.injEq .. |>.mpr ⟨by ring,?_⟩
    repeat (first|rfl|refine List.cons.injEq .. |>.mpr ⟨by ring,?_⟩)
  have heven:=zk h _ _ hpA hpB hmA hmB zin g heq
  rcases zfj 10 zin zjb zic g hgPos heven _ zji hE0 zh2 zh5 with
    ⟨r,hr,d,hd,hgeq⟩|⟨p,hp,hgeq⟩
  · left
    refine ⟨r,hr,a0,b0,d,hd,?_,?_⟩
    · have h0:a1 - a0=d*r.x0:=congrArg V7.x0 hgeq
      have h1:a2 - a1=d*r.x1:=congrArg V7.x1 hgeq
      intro x;rw[←hmA]
      simp only[zh8,List.take,zh4,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
      have e0:a0=a0+d*0:=by ring
      have e1:a1=a0+d*(0+r.x0):=by linarith
      have e2:a2=a0+d*(0+r.x0+r.x1):=by linarith
      rw[←e0,←e1,←e2]
    · have h2:b1 - b0=d*r.x2:=congrArg V7.x2 hgeq
      have h3:b2 - b1=d*r.x3:=congrArg V7.x3 hgeq
      have h4:b3 - b2=d*r.x4:=congrArg V7.x4 hgeq
      have h5:b4 - b3=d*r.x5:=congrArg V7.x5 hgeq
      have h6:b5 - b4=d*r.x6:=congrArg V7.x6 hgeq
      intro x;rw[←hmB]
      simp only[zh8,List.drop,zh4,map_cons,map_nil,mem_cons,not_mem_nil,or_false]
      have e0:b0=b0+d*0:=by ring
      have e1:b1=b0+d*(0+r.x2):=by linarith
      have e2:b2=b0+d*(0+r.x2+r.x3):=by linarith
      have e3:b3=b0+d*(0+r.x2+r.x3+r.x4):=by linarith
      have e4:b4=b0+d*(0+r.x2+r.x3+r.x4+r.x5):=by linarith
      have e5:b5=b0+d*(0+r.x2+r.x3+r.x4+r.x5+r.x6):=by linarith
      rw[←e0,←e1,←e2,←e3,←e4,←e5]
  · right
    simp only[zic,mem_cons,not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · dsimp only[g,V7.get,V7.smul,V7.add] at hgeq
      have h0:a1 - a0=(b2 - b1)*0+(b1 - b0)*2:=congrArg V7.x0 hgeq
      have h1:a2 - a1=(b2 - b1)*2+(b1 - b0)*2:=congrArg V7.x1 hgeq
      refine ⟨a0,b2 - b1,b1 - b0,by omega,by omega,Or.inl ?_⟩
      ext x;rw[←hmA];simp only[mem_cons,not_mem_nil,or_false,mem_insert,mem_singleton]
      have e1:a1=a0+2*(b1 - b0):=by omega
      have e2:a2=a0+2*(b2 - b1)+4*(b1 - b0):=by omega
      rw[←e2,←e1]
    · dsimp only[g,V7.get,V7.smul,V7.add] at hgeq
      have h0:a1 - a0=(b2 - b1)*2+(b1 - b0)*2:=congrArg V7.x0 hgeq
      have h1:a2 - a1=(b2 - b1)*0+(b1 - b0)*2:=congrArg V7.x1 hgeq
      refine ⟨a0,b2 - b1,b1 - b0,by omega,by omega,Or.inr ?_⟩
      ext x;rw[←hmA];simp only[mem_cons,not_mem_nil,or_false,mem_insert,mem_singleton]
      have e1:a1=a0+2*(b2 - b1)+2*(b1 - b0):=by omega
      have e2:a2=a0+2*(b2 - b1)+4*(b1 - b0):=by omega
      rw[←e2,←e1]
noncomputable def zhl (d:ℤ) (l:List ℤ) : R1 :=
  (l.map fun x↦zS (d*x) (1:ZMod 2)).sum
lemma zdf (d:ℤ) (l1 l2 : List ℤ) :
    zhl d (l1 ++ l2)=zhl d l1+zhl d l2:=by
  simp[zhl,List.map_append,List.sum_append]
lemma zes (d:ℤ) (l:List ℤ) :
    zhl d (zjx l)=zjj (zhl d l):=by
  induction l with
  | nil => simp[zhl,zjx]
  | cons a tl ih =>
    simp only[zhl,zjx,map_cons,List.sum_cons,map_add] at ih ⊢
    rw[ih];congr 1
    change zS (d * -a) 1 =
      mapDomain zhj (zS (d*a) 1)
    rw[mapDomain_single]
    congr 1;simp[zhj]
lemma zfr (d:ℤ) (l:List ℤ) :
    zhl d (lSq l)=(zhl d l) ^ 2:=by
  induction l with
  | nil => simp[zhl,lSq]
  | cons a tl ih =>
    have h1:zhl d (lSq (a :: tl))=zS (d*(2*a)) 1+zhl d (lSq tl):=rfl
    have h2:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
    rw[h1,h2,pow_two,zhp,←pow_two (zhl d tl),←ih]
    congr 1
    rw[single_mul_single,mul_one];congr 1;ring
lemma zev (d:ℤ) (l1 l2 : List ℤ) :
    zhl d (zjy l1 l2)=zhl d l1*zhl d l2:=by
  induction l1 with
  | nil => simp[zhl,zjy]
  | cons a tl ih =>
    have h1:zhl d (zjy (a :: tl) l2) =
        zhl d (l2.map fun b↦a+b)+zhl d (zjy tl l2):=by
      rw[zjy,List.flatMap_cons,zdf];rfl
    have h2:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
    rw[h1,h2,add_mul,ih];congr 1
    clear ih h1 h2
    induction l2 with
    | nil => simp[zhl]
    | cons b bs ih2 =>
      have ha1:zhl d ((b :: bs).map fun b↦a+b) =
          zS (d*(a+b)) 1+zhl d (bs.map fun b↦a+b):=rfl
      have ha2:zhl d (b :: bs)=zS (d*b) 1+zhl d bs:=rfl
      rw[ha1,ha2,mul_add (zS (d*a) 1),single_mul_single,mul_one,ih2]
      congr 1;congr 1;ring
lemma zdn (d:ℤ) (hd:d≠0) (l:List ℤ) (q:ℤ) :
    (zhl d l).coeff (d*q)=if zhb q l then 1 else 0:=by
  induction l with
  | nil => simp[zhl,zhb]
  | cons a tl ih =>
    have hstep:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
    rw[hstep,coeff_add,zA,ih,
      coeff_single,single_apply]
    by_cases hqa : a=q
    · subst hqa
      simp only[zhb,List.count_cons,beq_self_eq_true,ite_true]
      by_cases hc : List.count a tl % 2=1
      · have h0:(List.count a tl+1) % 2≠1:=by omega
        simp[hc,h0];decide
      · have h1:(List.count a tl+1) % 2=1:=by omega
        simp[hc,h1]
    · have hne:d*a≠d*q:=fun h↦hqa (mul_left_cancel₀ hd h)
      have hbeq:(a == q)=false:=beq_false_of_ne hqa
      simp[hne,zhb,List.count_cons,hbeq]
lemma zbd (d:ℤ) (hd:d≠0) (Q l : List ℤ) :
    (Q.map fun q↦(zhl d l).coeff (d*q)).sum=if zik Q l then (1:ZMod 2) else 0:=by
  induction Q with
  | nil => simp[zik,zix]
  | cons q qs ih =>
    simp only[map_cons,List.sum_cons,zdn d hd l q,ih,zik,zix]
    have hbool:∀ b1 b2 : Bool,
        ((if b1=true then (1:ZMod 2) else 0)+(if b2=true then 1 else 0)) =
        if (b1 != b2)=true then 1 else 0:=by decide
    exact hbool _ _
lemma zb (j:Fin 3) (b:ℤ) (g:R3)
    (hcard:(zjc 0 g).coeff.support.card=g.coeff.support.card) :
    (zib j b g).coeff.support ⊆ (zjc 0 g).coeff.support:=by
  have hinj:Set.InjOn (fun x : Fin 3→ℤ↦x 0) (g.coeff.support : Set (Fin 3→ℤ)):=by
    have hsub:(zjc 0 g).coeff.support ⊆ g.coeff.support.image (fun x↦x 0) :=
      mapDomain_support
    have hle1:(zjc 0 g).coeff.support.card≤(g.coeff.support.image (fun x↦x 0)).card :=
      card_le_card hsub
    have hle2:(g.coeff.support.image (fun x↦x 0)).card≤ g.coeff.support.card :=
      Finset.card_image_le
    exact Finset.injOn_of_card_image_eq (by omega)
  have himg:(zjc 0 g).coeff.support=g.coeff.support.image (fun x↦x 0):=by
    have hsub:(zjc 0 g).coeff.support ⊆ g.coeff.support.image (fun x↦x 0) :=
      mapDomain_support
    have hle2:(g.coeff.support.image (fun x↦x 0)).card≤ g.coeff.support.card :=
      Finset.card_image_le
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  intro z hz
  rw[himg,mem_image]
  have hmem:=mem_support_iff.mp hz
  dsimp only[zib] at hmem
  rw[Finsupp.sum,coeff_sum,finsetSum_apply] at hmem
  obtain ⟨x,hx,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hmem
  split_ifs at hne with hcond
  · have hmem':z ∈ (zS (x 0) (g.coeff x)).coeff.support :=
      mem_support_iff.mpr hne
    have hzeq:z=x 0:=by simpa using Finsupp.support_single_subset hmem'
    exact ⟨x,hx,hzeq.symm⟩
  · exact (hne rfl).elim
lemma zbv (f:Fin 4→R3) (hf:zjs f)
    (S0 S1 S2 S3 : List ℤ) (sA sB d : ℤ) (hd:0 < d) (useV:Bool) (Q:List ℤ)
    (h0:zjc 0 (f 0)=zS sA 1*zhl d S0)
    (h1:zjc 0 (f 1)=zS sA 1*zhl d S1)
    (h2:zjc 0 (f 2)=zS sB 1*zhl d S2)
    (h3:zjc 0 (f 3)=zS sB 1*zhl d S3)
    (hnd0:S0.Nodup) (hnd1:S1.Nodup) (hnd2:S2.Nodup) (hnd3:S3.Nodup)
    (hsub:∀ c : Fin 4,(zib (if useV then 2 else 1) (B c (if useV then 2 else 1)) (f c)).coeff.support ⊆
      (zjc 0 (f c)).coeff.support)
    (hchk:zgy S0 S1 S2 S3 useV Q=true) : False:=by
  have hd0:d≠0:=by omega
  set j:Fin 3:=if useV then 2 else 1
  set C0:=zib j (B 0 j) (f 0)
  set C1:=zib j (B 1 j) (f 1)
  set C2:=zib j (B 2 j) (f 2)
  set C3:=zib j (B 3 j) (f 3)
  have hdecomp:∀ (s:ℤ) (S:List ℤ) (C:R1),S.Nodup →
      C.coeff.support ⊆ (zS s 1*zhl d S).coeff.support →
      ∃ L : List ℤ,(∀ x ∈ L,x ∈ S)∧C=zS s 1*zhl d L:=by
    intro s S C hnd hsubC
    refine ⟨S.filter fun x↦decide (C.coeff (s+d*x)=1),fun x hx↦(List.mem_filter.mp hx).1,?_⟩
    apply coeff_injective;ext z
    have hsupp_in:∀ w ∈ (zS s 1*zhl d S).coeff.support,
        ∃ x ∈ S,w=s+d*x:=by
      intro w hw
      have hmem:∀ L : List ℤ,(zS s 1*zhl d L).coeff w≠0 →
          ∃ x ∈ L,(zS s 1*zS (d*x) (1:ZMod 2)).coeff w≠0:=by
        intro L
        induction L with
        | nil => intro hne';simp[zhl] at hne'
        | cons a tl ih =>
          intro hne'
          have hstep:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
          rw[hstep,mul_add,coeff_add,zA] at hne'
          by_cases ha : (zS s 1*zS (d*a) (1:ZMod 2)).coeff w=0
          · rw[ha,zero_add] at hne'
            obtain ⟨x,hx,hxn⟩:=ih hne'
            exact ⟨x,List.mem_cons_of_mem _ hx,hxn⟩
          · exact ⟨a,List.mem_cons_self ..,ha⟩
      obtain ⟨x,hx,hxn⟩:=hmem S (mem_support_iff.mp hw)
      rw[single_mul_single,coeff_single,single_apply] at hxn
      split_ifs at hxn with heq
      · exact ⟨x,hx,heq.symm⟩
      · exact (hxn rfl).elim
    have hrhs:∀ (L:List ℤ),L.Nodup →
        (zS s 1*zhl d L).coeff z =
        if ∃ x ∈ L,z=s+d*x then 1 else 0:=by
      intro L hndL
      induction L with
      | nil => simp[zhl]
      | cons a tl ih =>
        obtain ⟨ha_not,htl⟩:=List.nodup_cons.mp hndL
        have hstep:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
        rw[hstep,mul_add,coeff_add,zA,ih htl,
          single_mul_single,mul_one,coeff_single,single_apply]
        by_cases hza : s+d*a=z
        · have hno:¬∃ x ∈ tl,z=s+d*x:=by
            rintro ⟨x,hx,hzx⟩;apply ha_not
            have : a=x:=mul_left_cancel₀ hd0 (by omega)
            rwa [this]
          rw[if_pos hza,if_neg hno,add_zero,if_pos ⟨a,List.mem_cons_self ..,hza.symm⟩]
        · rw[if_neg hza,zero_add]
          have hiff:(∃ x ∈ a :: tl,z=s+d*x)↔(∃ x ∈ tl,z=s+d*x):=by
            constructor
            · rintro ⟨x,hx,hzx⟩;rcases mem_cons.mp hx with rfl|hx'
              · exact (hza hzx.symm).elim
              · exact ⟨x,hx',hzx⟩
            · rintro ⟨x,hx,hzx⟩;exact ⟨x,List.mem_cons_of_mem _ hx,hzx⟩
          simp only[hiff]
    rw[hrhs _ (hnd.filter _)]
    by_cases hcz : C.coeff z=0
    · rw[hcz,if_neg]
      rintro ⟨x,hx,rfl⟩
      have h1:=(List.mem_filter.mp hx).2
      simp only[decide_eq_true_eq] at h1
      rw[hcz] at h1;exact zero_ne_one h1
    · have hc1:C.coeff z=1:=zx hcz
      obtain ⟨x,hx,rfl⟩:=hsupp_in z (hsubC (mem_support_iff.mpr hcz))
      rw[hc1,if_pos ⟨x,List.mem_filter.mpr ⟨hx,by simp[hc1]⟩,rfl⟩]
  obtain ⟨L0,hL0,hC0⟩:=hdecomp sA S0 C0 hnd0 (by rw[←h0];exact hsub 0)
  obtain ⟨L1,hL1,hC1⟩:=hdecomp sA S1 C1 hnd1 (by rw[←h1];exact hsub 1)
  obtain ⟨L2,hL2,hC2⟩:=hdecomp sB S2 C2 hnd2 (by rw[←h2];exact hsub 2)
  obtain ⟨L3,hL3,hC3⟩:=hdecomp sB S3 C3 hnd3 (by rw[←h3];exact hsub 3)
  have hs_cancel:∀ s : ℤ,zS s (1:ZMod 2)*zjj (zS s 1)=1:=by
    intro s
    change zS s 1*mapDomain zhj (zS s 1)=1
    rw[mapDomain_single,single_mul_single]
    have : s+zhj s=0:=by simp[zhj]
    rw[this,mul_one];rfl
  have hH0 :
      let UV:=if useV then zjy S0 (zjx S3) ++ zjy S1 (zjx S2) else zjy S0 (zjx S2) ++ zjy S1 (zjx S3)
      let A:=S0 ++ S1;let B:=S2 ++ S3
      let varT (Sc AB : List ℤ) (x:ℤ) : R1 :=
        zhl d ((zjy [x] (zjx Sc) ++ zjy [-x] Sc) ++ lSq (zjy [x] (zjx AB) ++ zjy [-x] AB))
      zhl d (zjy UV (zjx UV)) +
      (L0.map (varT S0 A)).sum+(L1.map (varT S1 A)).sum +
      (L2.map (varT S2 B)).sum+(L3.map (varT S3 B)).sum=0:=by
    intro UV A B varT
    have h4:(if useV then (zjc 0 (f 0)*zjj (zjc 0 (f 3))+zjc 0 (f 1)*zjj (zjc 0 (f 2))) *
          (zjc 0 (f 3)*zjj (zjc 0 (f 0))+zjc 0 (f 2)*zjj (zjc 0 (f 1)))
        else (zjc 0 (f 0)*zjj (zjc 0 (f 2))+zjc 0 (f 1)*zjj (zjc 0 (f 3))) *
          (zjc 0 (f 2)*zjj (zjc 0 (f 0))+zjc 0 (f 3)*zjj (zjc 0 (f 1)))) +
        (C0*zjj (zjc 0 (f 0))+zjj C0*zjc 0 (f 0) +
         C1*zjj (zjc 0 (f 1))+zjj C1*zjc 0 (f 1) +
         C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2) +
         C3*zjj (zjc 0 (f 3))+zjj C3*zjc 0 (f 3)) +
        ((C0+C1)*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
         (zjj C0+zjj C1)*(zjc 0 (f 0)+zjc 0 (f 1))) ^ 2 +
        ((C2+C3)*(zjj (zjc 0 (f 2))+zjj (zjc 0 (f 3))) +
         (zjj C2+zjj C3)*(zjc 0 (f 2)+zjc 0 (f 3))) ^ 2=0:=by
      cases useV
      · exact zc0 f hf
      · exact zdg f hf
    set XA:R1:=zS sA 1
    set XB:R1:=zS sB 1
    have hXA:XA*zjj XA=1:=hs_cancel sA
    have hXB:XB*zjj XB=1:=hs_cancel sB
    have ht1:(if useV then (zjc 0 (f 0)*zjj (zjc 0 (f 3))+zjc 0 (f 1)*zjj (zjc 0 (f 2))) *
          (zjc 0 (f 3)*zjj (zjc 0 (f 0))+zjc 0 (f 2)*zjj (zjc 0 (f 1)))
        else (zjc 0 (f 0)*zjj (zjc 0 (f 2))+zjc 0 (f 1)*zjj (zjc 0 (f 3))) *
          (zjc 0 (f 2)*zjj (zjc 0 (f 0))+zjc 0 (f 3)*zjj (zjc 0 (f 1)))) =
        zhl d (zjy UV (zjx UV)):=by
      rw[h0,h1,h2,h3];dsimp only[UV]
      cases useV<;>simp only[Bool.false_eq_true,ite_false,ite_true,zev,zes,
        zdf,map_mul,map_add,zf1]
      · calc _=(XA*zjj XA)*(XB*zjj XB) *
            ((zhl d S0*zjj (zhl d S2)+zhl d S1*zjj (zhl d S3)) *
             (zjj (zhl d S0)*zhl d S2+zjj (zhl d S1)*zhl d S3)):=by ring
          _=_:=by rw[hXA,hXB,one_mul,one_mul]
      · calc _=(XA*zjj XA)*(XB*zjj XB) *
            ((zhl d S0*zjj (zhl d S3)+zhl d S1*zjj (zhl d S2)) *
             (zjj (zhl d S0)*zhl d S3+zjj (zhl d S1)*zhl d S2)):=by ring
          _=_:=by rw[hXA,hXB,one_mul,one_mul]
    have hvar_sum:∀ (L Sc AB : List ℤ),
        (zhl d L*zjj (zhl d Sc)+zjj (zhl d L)*zhl d Sc) +
        (zhl d L*zjj (zhl d AB)+zjj (zhl d L)*zhl d AB) ^ 2 =
        (L.map (varT Sc AB)).sum:=by
      intro L Sc AB
      induction L with
      | nil => simp[zhl]
      | cons x xs ih =>
        have hsing:zhl d [x]=zS (d*x) 1:=by simp[zhl]
        have hsing_neg:zhl d [-x]=zjj (zS (d*x) 1):=by
          rw[←hsing,←zes];rfl
        have hstep:zhl d (x :: xs)=zhl d [x]+zhl d xs:=by simp[zhl]
        rw[hstep,map_add,map_cons,List.sum_cons,←ih]
        have hsq_add:∀ u v : R1,(u+v) ^ 2=u ^ 2+v ^ 2:=fun u v↦by rw[pow_two,pow_two,pow_two,zhp]
        have hre:(zhl d [x]+zhl d xs)*zjj (zhl d AB) +
            (zjj (zhl d [x])+zjj (zhl d xs))*zhl d AB =
            (zhl d [x]*zjj (zhl d AB)+zjj (zhl d [x])*zhl d AB) +
            (zhl d xs*zjj (zhl d AB)+zjj (zhl d xs)*zhl d AB):=by ring
        rw[hre,hsq_add]
        have hvt:varT Sc AB x =
            (zhl d [x]*zjj (zhl d Sc)+zjj (zhl d [x])*zhl d Sc) +
            (zhl d [x]*zjj (zhl d AB)+zjj (zhl d [x])*zhl d AB) ^ 2:=by
          dsimp only[varT]
          rw[zdf,zfr,zdf,zdf,
            zev,zev,zev,zev,
            zes,zes,hsing_neg,hsing]
        rw[hvt];ring
    have hsq_add:∀ u v : R1,(u+v) ^ 2=u ^ 2+v ^ 2:=fun u v↦by rw[pow_two,pow_two,pow_two,zhp]
    rw[ht1,h0,h1,h2,h3,hC0,hC1,hC2,hC3,map_mul,map_mul,map_mul,map_mul,
      map_mul,map_mul,map_mul,map_mul] at h4
    have hA_part :
        (XA*zhl d L0*(zjj XA*zjj (zhl d S0)) +
         zjj XA*zjj (zhl d L0)*(XA*zhl d S0) +
         XA*zhl d L1*(zjj XA*zjj (zhl d S1)) +
         zjj XA*zjj (zhl d L1)*(XA*zhl d S1)) +
        ((XA*zhl d L0+XA*zhl d L1) *
          (zjj XA*zjj (zhl d S0)+zjj XA*zjj (zhl d S1)) +
         (zjj XA*zjj (zhl d L0)+zjj XA*zjj (zhl d L1)) *
          (XA*zhl d S0+XA*zhl d S1)) ^ 2 =
        (L0.map (varT S0 A)).sum+(L1.map (varT S1 A)).sum:=by
      have hp1:XA*zhl d L0*(zjj XA*zjj (zhl d S0)) +
          zjj XA*zjj (zhl d L0)*(XA*zhl d S0) +
          XA*zhl d L1*(zjj XA*zjj (zhl d S1)) +
          zjj XA*zjj (zhl d L1)*(XA*zhl d S1) =
          (XA*zjj XA) *
            ((zhl d L0*zjj (zhl d S0)+zjj (zhl d L0)*zhl d S0) +
             (zhl d L1*zjj (zhl d S1)+zjj (zhl d L1)*zhl d S1)):=by ring
      have hp2:(XA*zhl d L0+XA*zhl d L1) *
            (zjj XA*zjj (zhl d S0)+zjj XA*zjj (zhl d S1)) +
          (zjj XA*zjj (zhl d L0)+zjj XA*zjj (zhl d L1)) *
            (XA*zhl d S0+XA*zhl d S1) =
          (XA*zjj XA) *
            ((zhl d L0*zjj (zhl d A)+zjj (zhl d L0)*zhl d A) +
             (zhl d L1*zjj (zhl d A)+zjj (zhl d L1)*zhl d A)):=by
        dsimp only[A];rw[zdf,map_add];ring
      rw[hp1,hp2,hXA,one_mul,one_mul,hsq_add,←hvar_sum L0 S0 A,←hvar_sum L1 S1 A];ring
    have hB_part :
        (XB*zhl d L2*(zjj XB*zjj (zhl d S2)) +
         zjj XB*zjj (zhl d L2)*(XB*zhl d S2) +
         XB*zhl d L3*(zjj XB*zjj (zhl d S3)) +
         zjj XB*zjj (zhl d L3)*(XB*zhl d S3)) +
        ((XB*zhl d L2+XB*zhl d L3) *
          (zjj XB*zjj (zhl d S2)+zjj XB*zjj (zhl d S3)) +
         (zjj XB*zjj (zhl d L2)+zjj XB*zjj (zhl d L3)) *
          (XB*zhl d S2+XB*zhl d S3)) ^ 2 =
        (L2.map (varT S2 B)).sum+(L3.map (varT S3 B)).sum:=by
      have hp1:XB*zhl d L2*(zjj XB*zjj (zhl d S2)) +
          zjj XB*zjj (zhl d L2)*(XB*zhl d S2) +
          XB*zhl d L3*(zjj XB*zjj (zhl d S3)) +
          zjj XB*zjj (zhl d L3)*(XB*zhl d S3) =
          (XB*zjj XB) *
            ((zhl d L2*zjj (zhl d S2)+zjj (zhl d L2)*zhl d S2) +
             (zhl d L3*zjj (zhl d S3)+zjj (zhl d L3)*zhl d S3)):=by ring
      have hp2:(XB*zhl d L2+XB*zhl d L3) *
            (zjj XB*zjj (zhl d S2)+zjj XB*zjj (zhl d S3)) +
          (zjj XB*zjj (zhl d L2)+zjj XB*zjj (zhl d L3)) *
            (XB*zhl d S2+XB*zhl d S3) =
          (XB*zjj XB) *
            ((zhl d L2*zjj (zhl d B)+zjj (zhl d L2)*zhl d B) +
             (zhl d L3*zjj (zhl d B)+zjj (zhl d L3)*zhl d B)):=by
        dsimp only[B];rw[zdf,map_add];ring
      rw[hp1,hp2,hXB,one_mul,one_mul,hsq_add,←hvar_sum L2 S2 B,←hvar_sum L3 S3 B];ring
    have hcomb:zhl d (zjy UV (zjx UV)) +
        (L0.map (varT S0 A)).sum+(L1.map (varT S1 A)).sum +
        (L2.map (varT S2 B)).sum+(L3.map (varT S3 B)).sum =
        zhl d (zjy UV (zjx UV)) +
        ((L0.map (varT S0 A)).sum+(L1.map (varT S1 A)).sum) +
        ((L2.map (varT S2 B)).sum+(L3.map (varT S3 B)).sum):=by ring
    rw[hcomb,←hA_part,←hB_part]
    calc _=_:=by ring
      _=0:=h4
  dsimp only at hH0
  let sumQ:R1→ZMod 2:=fun P↦(Q.map fun q↦P.coeff (d*q)).sum
  have hsumQ_add:∀ u v : R1,sumQ (u+v)=sumQ u+sumQ v:=by
    intro u v;dsimp only[sumQ]
    have haux:∀ L : List ℤ,(L.map fun q↦(u+v).coeff (d*q)).sum =
        (L.map fun q↦u.coeff (d*q)).sum+(L.map fun q↦v.coeff (d*q)).sum:=by
      intro L;induction L with
      | nil => simp
      | cons q qs ih =>
        rw[map_cons,List.sum_cons,map_cons,List.sum_cons,map_cons,List.sum_cons,
          ih,coeff_add,zA];ring
    exact haux Q
  have hsumQ_zero:sumQ 0=0:=by
    dsimp only[sumQ]
    have haux:∀ L : List ℤ,(L.map fun q↦(0:R1).coeff (d*q)).sum=0:=by
      intro L;induction L with
      | nil => rfl
      | cons q qs ih =>
        rw[map_cons,List.sum_cons,ih,coeff_zero,Finsupp.zero_apply,add_zero]
    exact haux Q
  have hsumQ_list:∀ l : List R1,sumQ l.sum=(l.map sumQ).sum:=by
    intro l;induction l with
    | nil => exact hsumQ_zero
    | cons a tl ih => simp[hsumQ_add,ih]
  have h0Q:=congrArg sumQ hH0
  rw[hsumQ_zero,hsumQ_add,hsumQ_add,hsumQ_add,hsumQ_add,
    hsumQ_list,hsumQ_list,hsumQ_list,hsumQ_list] at h0Q
  dsimp only[zgy] at hchk
  simp only[Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨hconst,hv0⟩,hv1⟩,hv2⟩,hv3⟩
  have hconst_eq:sumQ (zhl d (zjy (if useV then zjy S0 (zjx S3) ++ zjy S1 (zjx S2)
      else zjy S0 (zjx S2) ++ zjy S1 (zjx S3)) (zjx (if useV then zjy S0 (zjx S3) ++ zjy S1 (zjx S2)
      else zjy S0 (zjx S2) ++ zjy S1 (zjx S3)))))=1:=by
    dsimp only[sumQ];rw[zbd d hd0,hconst];rfl
  have hvar_zero:∀ (L Sc AB : List ℤ),
      (∀ x ∈ L,zik Q ((zjy [x] (zjx Sc) ++ zjy [-x] Sc) ++ lSq (zjy [x] (zjx AB) ++ zjy [-x] AB))=false) →
      ((L.map fun x↦zhl d ((zjy [x] (zjx Sc) ++ zjy [-x] Sc) ++
          lSq (zjy [x] (zjx AB) ++ zjy [-x] AB))).map sumQ).sum=0:=by
    intro L Sc AB hL
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only[map_cons,List.sum_cons]
      have hx:sumQ (zhl d ((zjy [x] (zjx Sc) ++ zjy [-x] Sc) ++
          lSq (zjy [x] (zjx AB) ++ zjy [-x] AB)))=0:=by
        dsimp only[sumQ];rw[zbd d hd0,hL x (List.mem_cons_self ..)];rfl
      rw[hx,zero_add]
      exact ih fun y hy↦hL y (List.mem_cons_of_mem _ hy)
  rw[hconst_eq,hvar_zero L0 S0 (S0 ++ S1) (fun x hx↦hv0 x (hL0 x hx)),
    hvar_zero L1 S1 (S0 ++ S1) (fun x hx↦hv1 x (hL1 x hx)),
    hvar_zero L2 S2 (S2 ++ S3) (fun x hx↦hv2 x (hL2 x hx)),
    hvar_zero L3 S3 (S2 ++ S3) (fun x hx↦hv3 x (hL3 x hx)),
    add_zero,add_zero,add_zero,add_zero] at h0Q
  exact one_ne_zero h0Q
lemma zeq (f:Fin 4→R3) (hf:zjs f)
    (sa n0 n1 n2 n3 : Nat) (rays:List V7) (certs:List zjt) (survs:List ziz)
    (hn0:0 < n0) (hn1:0 < n1)
    (hcard0:(zjc 0 (f 0)).coeff.support.card=n0)
    (hcard1:(zjc 0 (f 1)).coeff.support.card=n1)
    (hcard2:(zjc 0 (f 2)).coeff.support.card=n2)
    (hcard3:(zjc 0 (f 3)).coeff.support.card=n3)
    (hfull:∀ c : Fin 4,(zjc 0 (f c)).coeff.support.card=(f c).coeff.support.card)
    (r:V7) (hr:r ∈ rays) (a0 b0 d : ℤ) (hd:0 < d)
    (hrpos:∀ z ∈ zh8 r,0 < z)
    (hAsupp:∀ x : ℤ,x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support ↔
      x ∈ (zh4 0 ((zh8 r).take (sa - 1))).map (fun z↦a0+d*z))
    (hBsupp:∀ x : ℤ,x ∈ (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support ↔
      x ∈ (zh4 0 ((zh8 r).drop (sa - 1))).map (fun z↦b0+d*z))
    (hchk:zec sa n0 n1 n2 n3 rays certs survs=true) :
    zhz sa r (a0 % 2) (b0 % 2) ∈ survs:=by
  have hd0:d≠0:=by omega
  have hA0e:=zd9 f hf 0
  have hA1o:=zd9 f hf 1
  have hA2e:=zd9 f hf 2
  have hA3o:=zd9 f hf 3
  have hdisjA:∀ x : ℤ,x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support ↔
      x ∈ (zjc 0 (f 0)).coeff.support∨x ∈ (zjc 0 (f 1)).coeff.support:=by
    intro x;constructor
    · intro hx;exact mem_union.mp (support_add hx)
    · rintro (h0|h1)
      · refine mem_support_iff.mpr ?_
        rw[coeff_add,zA]
        have hz:(zjc 0 (f 1)).coeff x=0:=notMem_support_iff.mp fun h↦by
          have:=hA0e x h0;have:=hA1o x h;simp[B] at *;omega
        rw[hz,add_zero];exact mem_support_iff.mp h0
      · refine mem_support_iff.mpr ?_
        rw[coeff_add,zA]
        have hz:(zjc 0 (f 0)).coeff x=0:=notMem_support_iff.mp fun h↦by
          have:=hA0e x h;have:=hA1o x h1;simp[B] at *;omega
        rw[hz,zero_add];exact mem_support_iff.mp h1
  have hdisjB:∀ x : ℤ,x ∈ (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support ↔
      x ∈ (zjc 0 (f 2)).coeff.support∨x ∈ (zjc 0 (f 3)).coeff.support:=by
    intro x;constructor
    · intro hx;exact mem_union.mp (support_add hx)
    · rintro (h2|h3)
      · refine mem_support_iff.mpr ?_
        rw[coeff_add,zA]
        have hz:(zjc 0 (f 3)).coeff x=0:=notMem_support_iff.mp fun h↦by
          have:=hA2e x h2;have:=hA3o x h;simp[B] at *;omega
        rw[hz,add_zero];exact mem_support_iff.mp h2
      · refine mem_support_iff.mpr ?_
        rw[coeff_add,zA]
        have hz:(zjc 0 (f 2)).coeff x=0:=notMem_support_iff.mp fun h↦by
          have:=hA2e x h;have:=hA3o x h3;simp[B] at *;omega
        rw[hz,zero_add];exact mem_support_iff.mp h3
  have hd_odd:d % 2=1:=by
    obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 0)).coeff.support.card)
    obtain ⟨x1,hx1⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 1)).coeff.support.card)
    obtain ⟨z0,_,rfl⟩:=mem_map.mp ((hAsupp x0).mp ((hdisjA x0).mpr (Or.inl hx0)))
    obtain ⟨z1,_,rfl⟩:=mem_map.mp ((hAsupp x1).mp ((hdisjA x1).mpr (Or.inr hx1)))
    have e0:=hA0e _ hx0;have e1:=hA1o _ hx1;simp[B] at e0 e1
    rcases emod_two_eq_zero_or_one d with hde|hdo
    · have m0:(d*z0) % 2=0:=by rw[Int.mul_emod,hde];simp
      have m1:(d*z1) % 2=0:=by rw[Int.mul_emod,hde];simp
      omega
    · exact hdo
  have hmul_odd:∀ z : ℤ,(d*z) % 2=z % 2:=fun z↦by
    rw[Int.mul_emod,hd_odd,one_mul,Int.emod_emod]
  have hps_strict:∀ (acc:ℤ) (l:List ℤ),(∀ z ∈ l,0 < z)→(zh4 acc l).Pairwise (· < ·):=by
    intro acc l hl
    induction l generalizing acc with
    | nil => simp[zh4]
    | cons a tl ih =>
      have ha:0 < a:=hl a (List.mem_cons_self ..)
      have htl:(zh4 (acc+a) tl).Pairwise (· < ·):=ih (acc+a) fun z hz↦hl z (List.mem_cons_of_mem _ hz)
      have hge:∀ acc' (xs:List ℤ),(∀ z ∈ xs,0 < z)→∀ y ∈ zh4 acc' xs,acc'≤ y:=by
        intro acc' xs hxs
        induction xs generalizing acc' with
        | nil => intro y hy;simp[zh4] at hy;omega
        | cons b bs ihb =>
          intro y hy;simp only[zh4,mem_cons] at hy
          rcases hy with rfl|hy'
          · exact le_rfl
          · have:=ihb (acc'+b) (fun z hz↦hxs z (List.mem_cons_of_mem _ hz)) y hy'
            have:=hxs b (List.mem_cons_self ..);omega
      simp only[zh4,List.pairwise_cons]
      refine ⟨fun y hy↦?_,htl⟩
      have:=hge (acc+a) tl (fun z hz↦hl z (List.mem_cons_of_mem _ hz)) y hy;omega
  set As:=zh4 0 ((zh8 r).take (sa - 1))
  set Bs:=zh4 0 ((zh8 r).drop (sa - 1))
  have hndAs:As.Nodup:=(hps_strict 0 _ fun z hz↦hrpos z (List.mem_of_mem_take hz)).imp ne_of_lt
  have hndBs:Bs.Nodup:=(hps_strict 0 _ fun z hz↦hrpos z (List.mem_of_mem_drop hz)).imp ne_of_lt
  set prof:=zhz sa r (a0 % 2) (b0 % 2)
  set S0:=prof.1;set S1:=prof.2.1;set S2:=prof.2.2.1;set S3:=prof.2.2.2
  have hnd0:S0.Nodup:=hndAs.filter _
  have hnd1:S1.Nodup:=hndAs.filter _
  have hnd2:S2.Nodup:=hndBs.filter _
  have hnd3:S3.Nodup:=hndBs.filter _
  have hmatch:∀ (g:R1) (s:ℤ) (S:List ℤ),S.Nodup →
      (∀ x : ℤ,x ∈ g.coeff.support↔x ∈ S.map (fun z↦s+d*z)) →
      g=zS s 1*zhl d S∧S.length=g.coeff.support.card:=by
    intro g s S hndS hiff
    have heq_poly:g=zS s 1*zhl d S:=by
      apply coeff_injective;ext x
      have hrhs:∀ (L:List ℤ),L.Nodup →
          (zS s 1*zhl d L).coeff x =
          if ∃ z ∈ L,x=s+d*z then 1 else 0:=by
        intro L hndL
        induction L with
        | nil => simp[zhl]
        | cons a tl ih =>
          obtain ⟨ha_not,htl⟩:=List.nodup_cons.mp hndL
          have hstep:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
          rw[hstep,mul_add,coeff_add,zA,ih htl,
            single_mul_single,mul_one,coeff_single,single_apply]
          by_cases hxa : s+d*a=x
          · have hno:¬∃ z ∈ tl,x=s+d*z:=by
              rintro ⟨z,hz,hxz⟩;apply ha_not
              have : a=z:=mul_left_cancel₀ hd0 (by omega);rwa [this]
            rw[if_pos hxa,if_neg hno,add_zero,if_pos ⟨a,List.mem_cons_self ..,hxa.symm⟩]
          · rw[if_neg hxa,zero_add]
            have h1:(∃ z ∈ a :: tl,x=s+d*z)↔(∃ z ∈ tl,x=s+d*z):=by
              constructor
              · rintro ⟨z,hz,hxz⟩;rcases mem_cons.mp hz with rfl|hz'
                · exact (hxa hxz.symm).elim
                · exact ⟨z,hz',hxz⟩
              · rintro ⟨z,hz,hxz⟩;exact ⟨z,List.mem_cons_of_mem _ hz,hxz⟩
            simp only[h1]
      rw[hrhs S hndS]
      by_cases hgx : g.coeff x=0
      · rw[hgx,if_neg];rintro ⟨z,hz,rfl⟩
        exact mem_support_iff.mp ((hiff _).mpr (mem_map.mpr ⟨z,hz,rfl⟩)) hgx
      · rw[zx hgx,if_pos]
        obtain ⟨z,hz,hxz⟩:=mem_map.mp ((hiff x).mp (mem_support_iff.mpr hgx))
        exact ⟨z,hz,hxz.symm⟩
    refine ⟨heq_poly,?_⟩
    have hndM:(S.map (fun z↦s+d*z)).Nodup :=
      hndS.map fun z1 z2 h↦mul_left_cancel₀ hd0 (by omega)
    have hset:(S.map (fun z↦s+d*z)).toFinset=g.coeff.support:=by
      ext x;rw[List.mem_toFinset,hiff]
    rw[←hset,List.toFinset_card_of_nodup hndM,List.length_map]
  have hm0:=hmatch (zjc 0 (f 0)) a0 S0 hnd0 fun x↦by
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hAsupp x).mp ((hdisjA x).mpr (Or.inl hx)))
      have he:=hA0e _ hx;simp[B] at he;have hdz:=hmul_odd z
      exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
      obtain ⟨hzA,hzpar⟩:=List.mem_filter.mp hz
      simp only[beq_iff_eq] at hzpar;have hdz:=hmul_odd z
      rcases (hdisjA _).mp ((hAsupp _).mpr (mem_map.mpr ⟨z,hzA,rfl⟩)) with h0|h1
      · exact h0
      · have:=hA1o _ h1;simp[B] at this;omega
  have hm1:=hmatch (zjc 0 (f 1)) a0 S1 hnd1 fun x↦by
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hAsupp x).mp ((hdisjA x).mpr (Or.inr hx)))
      have ho:=hA1o _ hx;simp[B] at ho;have hdz:=hmul_odd z
      exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
      obtain ⟨hzA,hzpar⟩:=List.mem_filter.mp hz
      simp only[bne_iff_ne,ne_eq] at hzpar;have hdz:=hmul_odd z
      rcases (hdisjA _).mp ((hAsupp _).mpr (mem_map.mpr ⟨z,hzA,rfl⟩)) with h0|h1
      · have:=hA0e _ h0;simp[B] at this;omega
      · exact h1
  have hm2:=hmatch (zjc 0 (f 2)) b0 S2 hnd2 fun x↦by
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hBsupp x).mp ((hdisjB x).mpr (Or.inl hx)))
      have he:=hA2e _ hx;simp[B] at he;have hdz:=hmul_odd z
      exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
      obtain ⟨hzB,hzpar⟩:=List.mem_filter.mp hz
      simp only[beq_iff_eq] at hzpar;have hdz:=hmul_odd z
      rcases (hdisjB _).mp ((hBsupp _).mpr (mem_map.mpr ⟨z,hzB,rfl⟩)) with h2|h3
      · exact h2
      · have:=hA3o _ h3;simp[B] at this;omega
  have hm3:=hmatch (zjc 0 (f 3)) b0 S3 hnd3 fun x↦by
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hBsupp x).mp ((hdisjB x).mpr (Or.inr hx)))
      have ho:=hA3o _ hx;simp[B] at ho;have hdz:=hmul_odd z
      exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
      obtain ⟨hzB,hzpar⟩:=List.mem_filter.mp hz
      simp only[bne_iff_ne,ne_eq] at hzpar;have hdz:=hmul_odd z
      rcases (hdisjB _).mp ((hBsupp _).mpr (mem_map.mpr ⟨z,hzB,rfl⟩)) with h2|h3
      · have:=hA2e _ h2;simp[B] at this;omega
      · exact h3
  simp only[zec,List.all_eq_true] at hchk
  have hmem_pair:(a0 % 2,b0 % 2) ∈ ([(0,0),(0,1),(1,0),(1,1)] : List (ℤ × ℤ)):=by
    rcases emod_two_eq_zero_or_one a0 with ha|ha <;>
      rcases emod_two_eq_zero_or_one b0 with hb|hb<;>simp[ha,hb]
  have hstep:=hchk r hr (a0 % 2,b0 % 2) hmem_pair
  have hlen_ok:(S0.length == n0 && S1.length == n1 && S2.length == n2 && S3.length == n3)=true:=by
    simp only[Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨hm0.2.trans hcard0,hm1.2.trans hcard1⟩,hm2.2.trans hcard2⟩,hm3.2.trans hcard3⟩
  dsimp only[S0,S1,S2,S3,prof] at hlen_ok
  rw[if_pos hlen_ok] at hstep
  simp only[Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem] at hstep
  rcases hstep with ⟨c,_,hc⟩|hsurv
  · simp only[Bool.and_eq_true,beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,hqc⟩
    rw[e0,e1,e2,e3] at hqc
    exfalso
    exact zbv f hf S0 S1 S2 S3 a0 b0 d hd c.2.2.2.2.1 c.2.2.2.2.2
      hm0.1 hm1.1 hm2.1 hm3.1 hnd0 hnd1 hnd2 hnd3
      (fun k↦zb _ _ (f k) (hfull k)) hqc
  · exact hsurv
lemma zg3 : ∀ r ∈ zi3,∀ z ∈ zh8 r,0 < z:=by decide
lemma zg0 : ∀ r ∈ zi0,∀ z ∈ zh8 r,0 < z:=by decide
lemma zg7 : ∀ r ∈ zjb,∀ z ∈ zh8 r,0 < z:=by decide
lemma zc {φ : (Fin 3→ℤ)→(Fin 3→ℤ)}
    (hφ : Function.Injective φ) (h:R3) :
    (mapDomain φ h).coeff.support=h.coeff.support.image φ:=by
  ext y
  rw[mem_image,mem_support_iff]
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp (mapDomain_support (mem_support_iff.mpr hy))
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    change (Finsupp.mapDomain φ h.coeff) (φ x)≠0
    rw[Finsupp.mapDomain_apply hφ]
    exact mem_support_iff.mp hx
lemma ze3 (f:Fin 4→R3) :
    (zh1 f 0).coeff.support.card=(f 0).coeff.support.card ∧
    (zh1 f 1).coeff.support.card=(f 1).coeff.support.card ∧
    (zh1 f 2).coeff.support.card=(f 3).coeff.support.card ∧
    (zh1 f 3).coeff.support.card=(f 2).coeff.support.card:=by
  refine ⟨?_,?_,?_,?_⟩
  · exact zh ((add_left_injective _).comp ze8) (f 0)
  · exact zh ((add_left_injective _).comp ze8) (f 1)
  · exact zh ((add_left_injective _).comp ze8) (f 3)
  · exact zh ((add_left_injective _).comp ze8) (f 2)
lemma zfc (f:Fin 4→R3) :
    (zhy f 0).coeff.support.card=(f 0).coeff.support.card ∧
    (zhy f 1).coeff.support.card=(f 2).coeff.support.card ∧
    (zhy f 2).coeff.support.card=(f 1).coeff.support.card ∧
    (zhy f 3).coeff.support.card=(f 3).coeff.support.card:=by
  refine ⟨?_,?_,?_,?_⟩
  · exact zh ((add_left_injective _).comp ze5) (f 0)
  · exact zh ((add_left_injective _).comp ze5) (f 2)
  · exact zh ((add_left_injective _).comp ze5) (f 1)
  · exact zh ((add_left_injective _).comp ze5) (f 3)
lemma zdx (f:Fin 4→R3) (c:Fin 4) :
    zjc 0 (zhy f c)=zjc 1 (f (Equiv.swap 1 2 c)):=by
  change mapDomain (zhk 0) (mapDomain _ _) =
    mapDomain (zhk 1) _
  rw[mapDomain_comp'];congr 1;funext x
  fin_cases c<;>simp[zhk,zgu]
lemma zd0 (f:Fin 4→R3) (c:Fin 4) :
    zjc 1 (zh1 f c)=zjj (zjc 2 (f (Equiv.swap 2 3 c))):=by
  change mapDomain (zhk 1) (mapDomain _ _) =
    mapDomain zhj (mapDomain (zhk 2) _)
  rw[mapDomain_comp',mapDomain_comp'];congr 1;funext x
  fin_cases c<;>simp[zhk,zg1,zhj]
lemma zdq (f:Fin 4→R3) :
    zjc 0 (zh1 f 0)=zjc 0 (f 0) ∧
    zjc 0 (zh1 f 1)=zjc 0 (f 1) ∧
    zjc 0 (zh1 f 2)=zS 1 1*zjc 0 (f 3) ∧
    zjc 0 (zh1 f 3)=zS 1 1*zjc 0 (f 2):=by
  have h01:∀ c : Fin 4,c=0∨c=1→ zjc 0 (zh1 f c)=zjc 0 (f c):=by
    intro c hc
    have hsw:Equiv.swap (2:Fin 4) 3 c=c:=by rcases hc with rfl|rfl<;>decide
    change mapDomain (zhk 0) (mapDomain _ _)=_
    rw[hsw,mapDomain_comp'];congr 1;funext x
    rcases hc with rfl|rfl<;>simp[zhk,zg1]
  have h23:∀ c : Fin 4,c=2∨c=3 →
      zjc 0 (zh1 f c)=zS 1 1*zjc 0 (f (Equiv.swap 2 3 c)):=by
    intro c hc
    change mapDomain (zhk 0) (mapDomain _ _)=_
    rw[mapDomain_comp']
    have hfn:(zhk 0 ∘ fun x↦zg1 x+if c=2∨c=3 then ![1,0,0] else 0) =
        (fun z : ℤ↦z+1) ∘ zhk 0:=by
      funext x;rcases hc with rfl|rfl<;>simp[zhk,zg1]
    rw[hfn,←mapDomain_comp']
    have hadd:∀ g : R1,mapDomain (fun z : ℤ↦z+1) g =
        zS 1 (1:ZMod 2)*g:=by
      intro g
      induction g using induction_linear with
      | zero => simp
      | add u v hu hv => rw[mapDomain_add,mul_add,hu,hv]
      | single a r =>
        rw[mapDomain_single,single_mul_single,one_mul,add_comm]
    exact hadd _
  exact ⟨h01 0 (Or.inl rfl),h01 1 (Or.inr rfl),h23 2 (Or.inl rfl),h23 3 (Or.inr rfl)⟩
lemma zr (j:Fin 3) (b:ℤ) (g:R3) :
    zhi j b g=∑ x ∈ g.coeff.support,if ((x j - b) / 2) % 2=1 then (1:ZMod 2) else 0:=by
  dsimp only[zhi];rw[Finsupp.sum]
  apply sum_congr rfl;intro x hx
  split_ifs
  · exact zx (mem_support_iff.mp hx)
  · rfl
lemma zs {h : R3} {φ : (Fin 3→ℤ)→(Fin 3→ℤ)}
    (hφ : Function.Injective φ) (heven:h.coeff.support.card % 2=0)
    (j k : Fin 3) (b_new b_old : ℤ)
    (hflip:(∀ x ∈ h.coeff.support,((φ x j - b_new) / 2) % 2=((x k - b_old) / 2) % 2) ∨
             (∀ x ∈ h.coeff.support,((φ x j - b_new) / 2) % 2=1 - ((x k - b_old) / 2) % 2)) :
    zhi j b_new (mapDomain φ h)=zhi k b_old h:=by
  rw[zr,zr,zc hφ,
    Finset.sum_image (fun a _ b _ hab↦hφ hab)]
  rcases hflip with hsame|hopp
  · exact sum_congr rfl fun x hx↦by rw[hsame x hx]
  · have hterm:∀ x ∈ h.coeff.support,
        (if ((φ x j - b_new) / 2) % 2=1 then (1:ZMod 2) else 0) =
        (if ((x k - b_old) / 2) % 2=1 then (1:ZMod 2) else 0)+1:=by
      intro x hx;rw[hopp x hx]
      rcases emod_two_eq_zero_or_one ((x k - b_old) / 2) with ht|ht<;>rw[ht]<;>decide
    rw[sum_congr rfl hterm,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      ←Nat.mod_add_div h.coeff.support.card 2,heven]
    simp[show (2:ZMod 2)=0 by decide]
lemma zai (f:Fin 4→R3) (hf:zjs f) (c:Fin 4) (hc:c≠0)
    (heven:(f (Equiv.swap 1 2 c)).coeff.support.card % 2=0) :
    zhi 0 (B c 0) (zhy f c)=zhi 1 (B (Equiv.swap 1 2 c) 1) (f (Equiv.swap 1 2 c)) ∧
    zhi 1 (B c 1) (zhy f c)=zhi 0 (B (Equiv.swap 1 2 c) 0) (f (Equiv.swap 1 2 c)) ∧
    zhi 2 (B c 2) (zhy f c)=zhi 2 (B (Equiv.swap 1 2 c) 2) (f (Equiv.swap 1 2 c)):=by
  have hinj:Function.Injective (fun x↦zgu x+if c=1∨c=2 then ![0,0,1] else 0) :=
    (add_left_injective _).comp ze5
  refine ⟨zs hinj heven 0 1 _ _ (Or.inl fun x _↦?_),
    zs hinj heven 1 0 _ _ (Or.inl fun x _↦?_),?_⟩
  · fin_cases c
    · exact (hc rfl).elim
    · simp (disch:=decide) [zgu,B]
    · simp (disch:=decide) [zgu,B]
    · simp (disch:=decide) [zgu,B,swap_apply_def]
  · fin_cases c
    · exact (hc rfl).elim
    · simp (disch:=decide) [zgu,B]
    · simp (disch:=decide) [zgu,B]
    · simp (disch:=decide) [zgu,B,swap_apply_def]
  · fin_cases c
    · exact (hc rfl).elim
    · refine zs hinj heven 2 2 _ _ (Or.inl fun x hx↦?_)
      have hpar:=hf.1 2 x hx 2;simp (disch:=decide) [zgu,B] at hpar ⊢;omega
    · refine zs hinj heven 2 2 _ _ (Or.inl fun x hx↦?_)
      have hpar:=hf.1 1 x hx 2;simp (disch:=decide) [zgu,B] at hpar ⊢;omega
    · refine zs hinj heven 2 2 _ _ (Or.inr fun x hx↦?_)
      have hpar:=hf.1 3 x hx 2;simp (disch:=decide) [zgu,B,swap_apply_def] at hpar ⊢;omega
lemma zaq (f:Fin 4→R3) (hf:zjs f) (c:Fin 4) (hc:c≠0)
    (heven:(f (Equiv.swap 2 3 c)).coeff.support.card % 2=0) :
    zhi 0 (B c 0) (zh1 f c)=zhi 0 (B (Equiv.swap 2 3 c) 0) (f (Equiv.swap 2 3 c)) ∧
    zhi 1 (B c 1) (zh1 f c)=zhi 2 (B (Equiv.swap 2 3 c) 2) (f (Equiv.swap 2 3 c)) ∧
    zhi 2 (B c 2) (zh1 f c)=zhi 1 (B (Equiv.swap 2 3 c) 1) (f (Equiv.swap 2 3 c)):=by
  have hinj:Function.Injective (fun x↦zg1 x+if c=2∨c=3 then ![1,0,0] else 0) :=
    (add_left_injective _).comp ze8
  refine ⟨?_,?_,?_⟩
  · fin_cases c
    · exact (hc rfl).elim
    · exact zs hinj heven 0 0 _ _ (Or.inl fun x _↦by simp (disch:=decide) [zg1,B,swap_apply_def])
    · refine zs hinj heven 0 0 _ _ (Or.inr fun x hx↦?_)
      have hpar:=hf.1 3 x hx 0;simp (disch:=decide) [zg1,B] at hpar ⊢;omega
    · refine zs hinj heven 0 0 _ _ (Or.inl fun x hx↦?_)
      have hpar:=hf.1 2 x hx 0;simp (disch:=decide) [zg1,B] at hpar ⊢
  · fin_cases c
    · exact (hc rfl).elim
    · refine zs hinj heven 1 2 _ _ (Or.inl fun x hx↦?_)
      have hpar:=hf.1 1 x hx 2;simp (disch:=decide) [zg1,B,swap_apply_def] at hpar ⊢;omega
    · refine zs hinj heven 1 2 _ _ (Or.inr fun x hx↦?_)
      have hpar:=hf.1 3 x hx 2;simp (disch:=decide) [zg1,B] at hpar ⊢;omega
    · refine zs hinj heven 1 2 _ _ (Or.inr fun x hx↦?_)
      have hpar:=hf.1 2 x hx 2;simp (disch:=decide) [zg1,B] at hpar ⊢;omega
  · fin_cases c
    · exact (hc rfl).elim
    · refine zs hinj heven 2 1 _ _ (Or.inl fun x hx↦?_)
      have hpar:=hf.1 1 x hx 1;simp (disch:=decide) [zg1,B,swap_apply_def] at hpar ⊢;omega
    · refine zs hinj heven 2 1 _ _ (Or.inr fun x hx↦?_)
      have hpar:=hf.1 3 x hx 1;simp (disch:=decide) [zg1,B] at hpar ⊢;omega
    · refine zs hinj heven 2 1 _ _ (Or.inr fun x hx↦?_)
      have hpar:=hf.1 2 x hx 1;simp (disch:=decide) [zg1,B] at hpar ⊢;omega
lemma zc7 {g : R3} (hg:g.coeff.support.card=2) :
    ∃ p q : Fin 3→ℤ,p≠q∧g.coeff.support={p,q} ∧
      g=zS p 1+zS q 1:=by
  obtain ⟨p,q,hpq,hset⟩:=Finset.card_eq_two.mp hg
  refine ⟨p,q,hpq,hset,?_⟩
  conv_lhs => rw[zd g]
  rw[Finsupp.sum,hset,sum_pair hpq]
  have hp1:g.coeff p=1:=zx (mem_support_iff.mp (by rw[hset];simp))
  have hq1:g.coeff q=1:=zx (mem_support_iff.mp (by rw[hset];simp))
  rw[hp1,hq1]
lemma zbs (k:Fin 3) {g : R3} (_hg:g.coeff.support.card=2) :
    ∀ p q : Fin 3→ℤ,p≠q→ g.coeff.support={p,q} →
    g=zS p 1+zS q 1 →
    (p k=q k→ zjc k g=0) ∧
    (p k≠q k→(zjc k g).coeff.support={p k,q k}∧(zjc k g).coeff.support.card=2):=by
  intro p q _ _ hg_eq
  have hp1:zjc k g=zS (p k) 1+zS (q k) 1:=by
    rw[hg_eq,map_add]
    change mapDomain (zhk k) (zS p 1) +
      mapDomain (zhk k) (zS q 1)=_
    rw[mapDomain_single,mapDomain_single];rfl
  constructor
  · intro heq;rw[hp1,heq,zgf]
  · intro hne
    have hsupp:(zjc k g).coeff.support={p k,q k}:=by
      ext z;rw[hp1,mem_support_iff,coeff_add,zA,
        coeff_single,coeff_single,single_apply,
        single_apply,mem_insert,mem_singleton]
      by_cases h1 : p k=z
      · subst h1;simp[hne.symm]
      · by_cases h2 : q k=z
        · subst h2;simp[h1]
        · simp[h1,h2,Ne.symm h1,Ne.symm h2]
    exact ⟨hsupp,by rw[hsupp,card_pair hne]⟩
lemma zz (k:Fin 3) (b:ℤ) {g : R3}
    (hg:g.coeff.support.card=2) (hzero:zjc k g=0) :
    zhi k b g=0:=by
  obtain ⟨p,q,hpq,hset,hgeq⟩:=zc7 hg
  have hpkq:p k=q k:=by
    by_contra hne
    have h2:=((zbs k hg p q hpq hset hgeq).2 hne).2
    rw[hzero] at h2;simp at h2
  rw[zr,hset,sum_pair hpq,hpkq]
  by_cases h : ((q k - b) / 2) % 2=1
  · simp[h];decide
  · simp[h]
lemma z6 (k:Fin 3) (b:ℤ) (hb:b=0∨b=1) {g : R3}
    (hg:g.coeff.support.card=2) (hpar:∀ x ∈ g.coeff.support,x k % 2=b)
    {x1 x2 : ℤ} (hsupp:(zjc k g).coeff.support={x1,x2}) (hne:x1≠x2) :
    zhi k b g=if (x2 - x1) % 4=0 then 0 else 1:=by
  obtain ⟨p,q,hpq,hset,hgeq⟩:=zc7 hg
  have hpkne:p k≠q k:=by
    intro heq
    have hz:=(zbs k hg p q hpq hset hgeq).1 heq
    rw[hz] at hsupp
    have h0:=congrArg Finset.card hsupp
    rw[card_pair hne] at h0;simp at h0
  have hpsupp:=((zbs k hg p q hpq hset hgeq).2 hpkne).1
  rw[hsupp] at hpsupp
  have hp_mem:p k ∈ ({x1,x2} : Finset ℤ):=by rw[hpsupp];simp
  have hq_mem:q k ∈ ({x1,x2} : Finset ℤ):=by rw[hpsupp];simp
  simp only[mem_insert,mem_singleton] at hp_mem hq_mem
  have hp_par:=hpar p (by rw[hset];simp)
  have hq_par:=hpar q (by rw[hset];simp)
  rw[zr,hset,sum_pair hpq]
  have hcalc:∀ u v : ℤ,u % 2=b→ v % 2=b →
      ((if ((u - b) / 2) % 2=1 then (1:ZMod 2) else 0) +
       (if ((v - b) / 2) % 2=1 then (1:ZMod 2) else 0)) =
      if (v - u) % 4=0 then 0 else 1:=by
    intro u v hu hv
    rcases hb with rfl|rfl
    · simp only[sub_zero]
      rcases emod_two_eq_zero_or_one (u / 2) with h1|h1 <;>
      rcases emod_two_eq_zero_or_one (v / 2) with h2|h2
      · rw[if_neg (by omega),if_neg (by omega),if_pos (by omega),add_zero]
      · rw[if_neg (by omega),if_pos h2,if_neg (by omega),zero_add]
      · rw[if_pos h1,if_neg (by omega),if_neg (by omega),add_zero]
      · rw[if_pos h1,if_pos h2,if_pos (by omega)];decide
    · rcases emod_two_eq_zero_or_one ((u - 1) / 2) with h1|h1 <;>
      rcases emod_two_eq_zero_or_one ((v - 1) / 2) with h2|h2
      · rw[if_neg (by omega),if_neg (by omega),if_pos (by omega),add_zero]
      · rw[if_neg (by omega),if_pos h2,if_neg (by omega),zero_add]
      · rw[if_pos h1,if_neg (by omega),if_neg (by omega),add_zero]
      · rw[if_pos h1,if_pos h2,if_pos (by omega)];decide
  rcases hp_mem with h1|h1<;>rcases hq_mem with h2|h2
  · exact (hpkne (h1.trans h2.symm)).elim
  · rw[h1] at hp_par ⊢;rw[h2] at hq_par ⊢;exact hcalc x1 x2 hp_par hq_par
  · rw[h1] at hp_par ⊢;rw[h2] at hq_par ⊢
    rw[hcalc x2 x1 hp_par hq_par]
    have hsym:((x1 - x2) % 4=0)↔((x2 - x1) % 4=0):=by omega
    simp only[hsym]
  · exact (hpkne (h1.trans h2.symm)).elim
lemma za {g : R3} (hg:g.coeff.support.card=2)
    (h0:zjc 0 g=0) (h1:zjc 1 g=0) (h2:zjc 2 g=0) : False:=by
  obtain ⟨p,q,hpq,hset,hgeq⟩:=zc7 hg
  have heq_k:∀ k : Fin 3,zjc k g=0→ p k=q k:=by
    intro k hk;by_contra hne
    have h2':=((zbs k hg p q hpq hset hgeq).2 hne).2
    rw[hk] at h2';simp at h2'
  apply hpq;funext k;fin_cases k
  · exact heq_k 0 h0
  · exact heq_k 1 h1
  · exact heq_k 2 h2
lemma zeb (f:Fin 4→R3) (hf:zjs f) : ∀ x ∈ (zjc 0 (f 0)).coeff.support,x % 2=0 :=
  fun x hx↦by simpa [B] using zd9 f hf 0 x hx
lemma zfm (f:Fin 4→R3) (hf:zjs f) : ∀ x ∈ (zjc 0 (f 1)).coeff.support,x % 2=1 :=
  fun x hx↦by simpa [B] using zd9 f hf 1 x hx
lemma zew (f:Fin 4→R3) (hf:zjs f) : ∀ x ∈ (zjc 0 (f 2)).coeff.support,x % 2=0 :=
  fun x hx↦by simpa [B] using zd9 f hf 2 x hx
lemma zfq (f:Fin 4→R3) (hf:zjs f) : ∀ x ∈ (zjc 0 (f 3)).coeff.support,x % 2=1 :=
  fun x hx↦by simpa [B] using zd9 f hf 3 x hx
lemma zas (a:ℤ) :
    (zS a (1:ZMod 2)).coeff.support={a}:=by
  ext z;rw[mem_support_iff,coeff_single,single_apply,mem_singleton]
  by_cases h : a=z
  · subst h;simp
  · simp[h,Ne.symm h]
lemma zce (f:Fin 4→R3) (hf:zjs f) {x : ℤ}
    (hx:x ∈ (zjc 0 (f 0)).coeff.support) :
    x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support:=by
  refine mem_support_iff.mpr ?_
  have hz:(zjc 0 (f 1)).coeff x=0 :=
    notMem_support_iff.mp fun h↦by have:=zeb f hf x hx;have:=zfm f hf x h;omega
  rw[coeff_add,zA,hz,add_zero]
  exact mem_support_iff.mp hx
lemma zbj (f:Fin 4→R3) (hf:zjs f) {x : ℤ}
    (hx:x ∈ (zjc 0 (f 1)).coeff.support) :
    x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support:=by
  refine mem_support_iff.mpr ?_
  have hz:(zjc 0 (f 0)).coeff x=0 :=
    notMem_support_iff.mp fun h↦by have:=zeb f hf x h;have:=zfm f hf x hx;omega
  rw[coeff_add,zA,hz,zero_add]
  exact mem_support_iff.mp hx
lemma zcf (f:Fin 4→R3) (hf:zjs f) {x : ℤ}
    (hx:x ∈ (zjc 0 (f 2)).coeff.support) :
    x ∈ (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support:=by
  refine mem_support_iff.mpr ?_
  have hz:(zjc 0 (f 3)).coeff x=0 :=
    notMem_support_iff.mp fun h↦by have:=zew f hf x hx;have:=zfq f hf x h;omega
  rw[coeff_add,zA,hz,add_zero]
  exact mem_support_iff.mp hx
lemma zbg (f:Fin 4→R3) (hf:zjs f) {x : ℤ}
    (hx:x ∈ (zjc 0 (f 3)).coeff.support) :
    x ∈ (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support:=by
  refine mem_support_iff.mpr ?_
  have hz:(zjc 0 (f 2)).coeff x=0 :=
    notMem_support_iff.mp fun h↦by have:=zew f hf x h;have:=zfq f hf x hx;omega
  rw[coeff_add,zA,hz,zero_add]
  exact mem_support_iff.mp hx
lemma zck (f:Fin 4→R3) (hf:zjs f) :
    let A:=zjc 0 (f 0)+zjc 0 (f 1)
    let BB:=zjc 0 (f 2)+zjc 0 (f 3)
    A*zjj A+BB*zjj BB=1:=by
  intro A BB
  have ⟨hE,hO⟩:=zav f hf
  dsimp only[A,BB];rw[map_add,map_add]
  have : (zjc 0 (f 0)+zjc 0 (f 1))*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
      (zjc 0 (f 2)+zjc 0 (f 3))*(zjj (zjc 0 (f 2))+zjj (zjc 0 (f 3))) =
      (zjc 0 (f 0)*zjj (zjc 0 (f 0))+zjc 0 (f 1)*zjj (zjc 0 (f 1)) +
       zjc 0 (f 2)*zjj (zjc 0 (f 2))+zjc 0 (f 3)*zjj (zjc 0 (f 3))) +
      (zjc 0 (f 0)*zjj (zjc 0 (f 1))+zjc 0 (f 1)*zjj (zjc 0 (f 0)) +
       zjc 0 (f 2)*zjj (zjc 0 (f 3))+zjc 0 (f 3)*zjj (zjc 0 (f 2))):=by ring
  rw[this,hE,hO,add_zero]
lemma zo (k:Fin 3) (g:R3) :
    (zjc k g).coeff.support.card≤ g.coeff.support.card ∧
    (zjc k g).coeff.support.card % 2=g.coeff.support.card % 2:=by
  constructor
  · exact le_trans (card_le_card mapDomain_support) Finset.card_image_le
  · have hev:zhg (zjc k g)=(g.coeff.support.card : ZMod 2):=by
      have h1:zjc k g=(g.coeff.sum fun x r↦zS (x k) r):=by
        conv_lhs => rw[zd g]
        rw[Finsupp.sum,map_sum];apply sum_congr rfl;intro x _
        change mapDomain (zhk k) (zS x _)=_
        rw[mapDomain_single];rfl
      rw[h1,Finsupp.sum,zhg,zb4]
      have : ∀ x ∈ g.coeff.support,ziy (fun _↦True) (zS (x k) (g.coeff x))=1:=by
        intro x hx;rw[zeg,if_pos trivial]
        exact zx (mem_support_iff.mp hx)
      rw[sum_congr rfl this,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hlhs:zhg (zjc k g)=((zjc k g).coeff.support.card : ZMod 2):=by
      dsimp only[zhg,ziy];rw[Finsupp.sum]
      have : ∀ x ∈ (zjc k g).coeff.support,(if True then (zjc k g).coeff x else 0)=1:=by
        intro x hx;rw[if_pos trivial];exact zx (mem_support_iff.mp hx)
      rw[sum_congr rfl this,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw[hlhs] at hev
    have hnat:∀ a b : ℕ,(a:ZMod 2)=(b:ZMod 2)→ a % 2=b % 2:=by
      intro a b hab
      rw[←Nat.mod_add_div a 2,←Nat.mod_add_div b 2] at hab
      simp only[Nat.cast_add,Nat.cast_mul,show ((2:ℕ) : ZMod 2)=0 by decide,zero_mul,add_zero] at hab
      have h1_ne:a % 2=0→ b % 2=1→False:=fun ha hb↦by
        rw[ha,hb] at hab;exact absurd hab (by decide)
      have h2_ne:a % 2=1→ b % 2=0→False:=fun ha hb↦by
        rw[ha,hb] at hab;exact absurd hab (by decide)
      rcases Nat.mod_two_eq_zero_or_one a with ha|ha<;>rcases Nat.mod_two_eq_zero_or_one b with hb|hb
      · exact ha.trans hb.symm
      · exact (h1_ne ha hb).elim
      · exact (h2_ne ha hb).elim
      · exact ha.trans hb.symm
    exact hnat _ _ hev
lemma zj (f:Fin 4→R3) (hf:zjs f) :
    (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card =
      (zjc 0 (f 0)).coeff.support.card+(zjc 0 (f 1)).coeff.support.card ∧
    (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card =
      (zjc 0 (f 2)).coeff.support.card+(zjc 0 (f 3)).coeff.support.card:=by
  have haux:∀ u v : R1,(∀ x ∈ u.coeff.support,x % 2=0)→(∀ x ∈ v.coeff.support,x % 2=1) →
      (u+v).coeff.support.card=u.coeff.support.card+v.coeff.support.card:=by
    intro u v hu hv
    have hdisj:Disjoint u.coeff.support v.coeff.support :=
      Finset.disjoint_left.mpr fun x hxu hxv↦by have:=hu x hxu;have:=hv x hxv;omega
    have hunion:(u+v).coeff.support=u.coeff.support ∪ v.coeff.support:=by
      ext x;rw[mem_union,mem_support_iff,coeff_add,zA]
      constructor
      · intro h;by_contra hno;push Not at hno
        rw[notMem_support_iff.mp hno.1,notMem_support_iff.mp hno.2,add_zero] at h
        exact h rfl
      · rintro (h|h)
        · rw[notMem_support_iff.mp (Finset.disjoint_left.mp hdisj h),add_zero]
          exact mem_support_iff.mp h
        · rw[notMem_support_iff.mp (Finset.disjoint_right.mp hdisj h),zero_add]
          exact mem_support_iff.mp h
    rw[hunion,card_union_of_disjoint hdisj]
  exact ⟨haux _ _ (zeb f hf) (zfm f hf),
         haux _ _ (zew f hf) (zfq f hf)⟩
lemma zdy (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card=3) (h1:(f 1).coeff.support.card=4)
    (h2:(f 2).coeff.support.card=2) (h3:(f 3).coeff.support.card=0)
    (hA7:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card=7)
    (hB2:(zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card=2) : False:=by
  have ⟨hdA,hdB⟩:=zj f hf
  have hle0:=(zo 0 (f 0)).1;have hle1:=(zo 0 (f 1)).1
  have hle2:=(zo 0 (f 2)).1;have hle3:=(zo 0 (f 3)).1
  have c0:(zjc 0 (f 0)).coeff.support.card=3:=by omega
  have c1:(zjc 0 (f 1)).coeff.support.card=4:=by omega
  have c2:(zjc 0 (f 2)).coeff.support.card=2:=by omega
  have c3:(zjc 0 (f 3)).coeff.support.card=0:=by omega
  obtain ⟨r,hr,a0,b0,d,hd,hAs,hBs⟩:=zgo (zck f hf) hA7 hB2
  have hmem:=zeq f hf 7 3 4 2 0 zi3 zfz [] (by omega) (by omega)
    c0 c1 c2 c3 (fun c↦by fin_cases c<;>first|exact c0.trans h0.symm|exact c1.trans h1.symm|exact c2.trans h2.symm|exact c3.trans h3.symm)
    r hr a0 b0 d hd (zg3 r hr) hAs hBs zfa
  cases hmem
lemma zdv (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card=5) (h1:(f 1).coeff.support.card=2)
    (h2:(f 2).coeff.support.card=2) (h3:(f 3).coeff.support.card=0)
    (hA7:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card=7)
    (hB2:(zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card=2) : False:=by
  have ⟨hdA,hdB⟩:=zj f hf
  have hle0:=(zo 0 (f 0)).1;have hle1:=(zo 0 (f 1)).1
  have hle2:=(zo 0 (f 2)).1;have hle3:=(zo 0 (f 3)).1
  have c0:(zjc 0 (f 0)).coeff.support.card=5:=by omega
  have c1:(zjc 0 (f 1)).coeff.support.card=2:=by omega
  have c2:(zjc 0 (f 2)).coeff.support.card=2:=by omega
  have c3:(zjc 0 (f 3)).coeff.support.card=0:=by omega
  obtain ⟨r,hr,a0,b0,d,hd,hAs,hBs⟩:=zgo (zck f hf) hA7 hB2
  have hmem:=zeq f hf 7 5 2 2 0 zi3 [] [] (by omega) (by omega)
    c0 c1 c2 c3 (fun c↦by fin_cases c<;>first|exact c0.trans h0.symm|exact c1.trans h1.symm|exact c2.trans h2.symm|exact c3.trans h3.symm)
    r hr a0 b0 d hd (zg3 r hr) hAs hBs zfp
  cases hmem
lemma zdt (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card=3) (h1:(f 1).coeff.support.card=2)
    (h2:(f 2).coeff.support.card=4) (h3:(f 3).coeff.support.card=0)
    (hA5:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card=5)
    (hB4:(zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card=4) : False:=by
  have ⟨hdA,hdB⟩:=zj f hf
  have hle0:=(zo 0 (f 0)).1;have hle1:=(zo 0 (f 1)).1
  have hle2:=(zo 0 (f 2)).1;have hle3:=(zo 0 (f 3)).1
  have c0:(zjc 0 (f 0)).coeff.support.card=3:=by omega
  have c1:(zjc 0 (f 1)).coeff.support.card=2:=by omega
  have c2:(zjc 0 (f 2)).coeff.support.card=4:=by omega
  have c3:(zjc 0 (f 3)).coeff.support.card=0:=by omega
  rcases zgg (zck f hf) hA5 hB4 with
    ⟨r,hr,a0,b0,d,hd,hAs,hBs⟩|⟨a0,b0,u,v,hu,hv,hAs,hBs⟩
  · have hmem:=zeq f hf 5 3 2 4 0 zi0 zf7 [] (by omega) (by omega)
      c0 c1 c2 c3 (fun c↦by fin_cases c<;>first|exact c0.trans h0.symm|exact c1.trans h1.symm|exact c2.trans h2.symm|exact c3.trans h3.symm)
      r hr a0 b0 d hd (zg0 r hr) hAs hBs zfn
    cases hmem
  ·
    have hf3z:zjc 0 (f 3)=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp c3))
    rw[hf3z,add_zero] at hBs
    have hBe:=zew f hf
    have hb0:b0 % 2=0:=hBe b0 (by rw[hBs];simp)
    have hbv:(b0+v) % 2=0:=hBe (b0+v) (by rw[hBs];simp)
    have hve:v % 2=0:=by omega
    have hA0e:=zeb f hf;have hA1o:=zfm f hf
    have hsub1:(zjc 0 (f 1)).coeff.support ⊆ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support :=
      fun x hx↦zbj f hf hx
    have hsub0:(zjc 0 (f 0)).coeff.support ⊆ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support :=
      fun x hx↦zce f hf hx
    rcases emod_two_eq_zero_or_one a0 with ha0|ha0
    ·
      have h1sub:(zjc 0 (f 1)).coeff.support ⊆ {a0+v+u}:=by
        intro x hx
        have hxm:=hsub1 hx;rw[hAs] at hxm;simp only[mem_insert,mem_singleton] at hxm
        have hxo:=hA1o x hx
        rcases hxm with rfl|rfl|rfl|rfl|rfl
        · omega
        · omega
        · simp
        · omega
        · omega
      have:=card_le_card h1sub;simp at this;omega
    ·
      have h0sub:(zjc 0 (f 0)).coeff.support ⊆ {a0+v+u}:=by
        intro x hx
        have hxm:=hsub0 hx;rw[hAs] at hxm;simp only[mem_insert,mem_singleton] at hxm
        have hxe:=hA0e x hx
        rcases hxm with rfl|rfl|rfl|rfl|rfl
        · omega
        · omega
        · simp
        · omega
        · omega
      have:=card_le_card h0sub;simp at this;omega
lemma zdz (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card=1) (h1:(f 1).coeff.support.card=4)
    (h2:(f 2).coeff.support.card=2) (h3:(f 3).coeff.support.card=2)
    (hA5:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card=5)
    (hB4:(zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card=4) : False:=by
  have ⟨hdA,hdB⟩:=zj f hf
  have hle0:=(zo 0 (f 0)).1;have hle1:=(zo 0 (f 1)).1
  have hle2:=(zo 0 (f 2)).1;have hle3:=(zo 0 (f 3)).1
  have c0:(zjc 0 (f 0)).coeff.support.card=1:=by omega
  have c1:(zjc 0 (f 1)).coeff.support.card=4:=by omega
  have c2:(zjc 0 (f 2)).coeff.support.card=2:=by omega
  have c3:(zjc 0 (f 3)).coeff.support.card=2:=by omega
  rcases zgg (zck f hf) hA5 hB4 with
    ⟨r,hr,a0,b0,d,hd,hAs,hBs⟩|⟨a0,b0,u,v,hu,hv,hAs,hBs⟩
  · have hmem:=zeq f hf 5 1 4 2 2 zi0 zf9 [] (by omega) (by omega)
      c0 c1 c2 c3 (fun c↦by fin_cases c<;>first|exact c0.trans h0.symm|exact c1.trans h1.symm|exact c2.trans h2.symm|exact c3.trans h3.symm)
      r hr a0 b0 d hd (zg0 r hr) hAs hBs ze9
    cases hmem
  ·
    have hA0e:=zeb f hf;have hA1o:=zfm f hf
    have hB2e:=zew f hf;have hB3o:=zfq f hf
    have hmemA:∀ x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support,
        x ∈ (zjc 0 (f 0)).coeff.support∨x ∈ (zjc 0 (f 1)).coeff.support :=
      fun x hx↦mem_union.mp (support_add hx)
    have hmemB:∀ x ∈ (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support,
        x ∈ (zjc 0 (f 2)).coeff.support∨x ∈ (zjc 0 (f 3)).coeff.support :=
      fun x hx↦mem_union.mp (support_add hx)
    have hA0_ne:∀ x y : ℤ,x ∈ (zjc 0 (f 0)).coeff.support→ y ∈ (zjc 0 (f 0)).coeff.support→ x=y:=by
      intro x y hx hy
      obtain ⟨z,hz⟩:=card_eq_one.mp c0
      rw[hz,mem_singleton] at hx hy;exact hx.trans hy.symm
    have hve:v % 2=0:=by
      rcases emod_two_eq_zero_or_one v with hv0|hv1
      · exact hv0
      · exfalso
        rcases emod_two_eq_zero_or_one a0 with ha0|ha1
        ·
          have hx1:a0 ∈ (zjc 0 (f 0)).coeff.support :=
            (hmemA a0 (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o a0 h;omega
          have hx2:a0+2*v+2*u ∈ (zjc 0 (f 0)).coeff.support :=
            (hmemA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
          have:=hA0_ne _ _ hx1 hx2;omega
        ·
          have hx1:a0+v ∈ (zjc 0 (f 0)).coeff.support :=
            (hmemA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
          have hx2:a0+v+2*u ∈ (zjc 0 (f 0)).coeff.support :=
            (hmemA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
          have:=hA0_ne _ _ hx1 hx2;omega
    obtain ⟨x2,hx2⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 2)).coeff.support.card)
    obtain ⟨x3,hx3⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 3)).coeff.support.card)
    have hx2B:=zcf f hf hx2
    have hx3B:=zbg f hf hx3
    rw[hBs] at hx2B hx3B
    simp only[mem_insert,mem_singleton] at hx2B hx3B
    have he2:=hB2e x2 hx2;have ho3:=hB3o x3 hx3
    rcases hx2B with rfl|rfl|rfl|rfl<;>rcases hx3B with rfl|rfl|rfl|rfl<;>omega
lemma zdw (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card=1) (h1:(f 1).coeff.support.card=2)
    (h2:(f 2).coeff.support.card=4) (h3:(f 3).coeff.support.card=2)
    (hA3:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card=3)
    (hB6:(zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card=6) : False:=by
  have ⟨hdA,hdB⟩:=zj f hf
  have hle0:=(zo 0 (f 0)).1;have hle1:=(zo 0 (f 1)).1
  have hle2:=(zo 0 (f 2)).1;have hle3:=(zo 0 (f 3)).1
  have c0:(zjc 0 (f 0)).coeff.support.card=1:=by omega
  have c1:(zjc 0 (f 1)).coeff.support.card=2:=by omega
  have c2:(zjc 0 (f 2)).coeff.support.card=4:=by omega
  have c3:(zjc 0 (f 3)).coeff.support.card=2:=by omega
  rcases zgc (zck f hf) hA3 hB6 with
    ⟨r,hr,a0,b0,d,hd,hAs,hBs⟩|⟨a0,u,v,_,_,hAs⟩
  · have hmem:=zeq f hf 3 1 2 4 2 zjb zf4 [] (by omega) (by omega)
      c0 c1 c2 c3 (fun c↦by fin_cases c<;>first|exact c0.trans h0.symm|exact c1.trans h1.symm|exact c2.trans h2.symm|exact c3.trans h3.symm)
      r hr a0 b0 d hd (zg7 r hr) hAs hBs zfg
    cases hmem
  ·
    have hA0e:=zeb f hf;have hA1o:=zfm f hf
    obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 0)).coeff.support.card)
    obtain ⟨x1,hx1⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 1)).coeff.support.card)
    have hx0A:=zce f hf hx0
    have hx1A:=zbj f hf hx1
    have he0:=hA0e x0 hx0;have ho1:=hA1o x1 hx1
    rcases hAs with hAs|hAs<;>rw[hAs] at hx0A hx1A <;>
      simp only[mem_insert,mem_singleton] at hx0A hx1A <;>
      rcases hx0A with rfl|rfl|rfl<;>rcases hx1A with rfl|rfl|rfl<;>omega
lemma za1 (f:Fin 4→R3) (hf:zjs f)
    (hA0:(zjc 0 (f 0)).coeff.support.card=1)
    (hA1:(zjc 0 (f 1)).coeff.support.card=2)
    (hB2:(zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card=2)
    (hf0o:(f 0).coeff.support.card % 2=1)
    (hf1e:(f 1).coeff.support.card % 2=0)
    (hf2e:(f 2).coeff.support.card % 2=0)
    (hf3e:(f 3).coeff.support.card % 2=0) :
    zhi 1 (B 1 1) (f 1)=1∧zhi 2 (B 1 2) (f 1)=1:=by
  have ⟨hdA,hdB⟩:=zj f hf
  have hA3:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card=3:=by omega
  obtain ⟨a0,b0,d,hd,hAs,hBs⟩:=zgn (zck f hf) hA3 hB2
  have hA0e:=zeb f hf;have hA1o:=zfm f hf
  have hB2e:=zew f hf;have hB3o:=zfq f hf
  have hsubA:∀ x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support,
      x ∈ (zjc 0 (f 0)).coeff.support∨x ∈ (zjc 0 (f 1)).coeff.support :=
    fun x hx↦mem_union.mp (support_add hx)
  have hA0_eq:(zjc 0 (f 0)).coeff.support={a0+d}:=by
    have hda:a0 % 2=1∧d % 2=1:=by
      have ha_mem:a0 ∈ (zjc 0 (f 0)).coeff.support∨a0 ∈ (zjc 0 (f 1)).coeff.support :=
        hsubA a0 (by rw[hAs];simp)
      have ha2_mem:a0+2*d ∈ (zjc 0 (f 0)).coeff.support∨a0+2*d ∈ (zjc 0 (f 1)).coeff.support :=
        hsubA _ (by rw[hAs];simp)
      have had_mem:a0+d ∈ (zjc 0 (f 0)).coeff.support∨a0+d ∈ (zjc 0 (f 1)).coeff.support :=
        hsubA _ (by rw[hAs];simp)
      have huniq:∀ x y : ℤ,x ∈ (zjc 0 (f 0)).coeff.support→ y ∈ (zjc 0 (f 0)).coeff.support→ x=y:=by
        intro x y hx hy;obtain ⟨z,hz⟩:=card_eq_one.mp hA0
        rw[hz,mem_singleton] at hx hy;exact hx.trans hy.symm
      rcases ha_mem with h1|h1
      · have h2:a0+2*d ∈ (zjc 0 (f 0)).coeff.support :=
          ha2_mem.resolve_right fun h↦by have:=hA0e _ h1;have:=hA1o _ h;omega
        have:=huniq _ _ h1 h2;omega
      · have ho:=hA1o a0 h1
        rcases had_mem with h2|h2
        · have he:=hA0e _ h2;omega
        · have ho2:=hA1o _ h2
          obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 0)).coeff.support.card)
          have hx0A:=zce f hf hx0
          rw[hAs] at hx0A;simp only[mem_insert,mem_singleton] at hx0A
          have he0:=hA0e x0 hx0
          rcases hx0A with rfl|rfl|rfl<;>omega
    have hmem:a0+d ∈ (zjc 0 (f 0)).coeff.support :=
      (hsubA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
    obtain ⟨z,hz⟩:=card_eq_one.mp hA0
    rw[hz,mem_singleton] at hmem;rw[hz,hmem]
  have hA0_poly:zjc 0 (f 0)=zS (a0+d) 1:=by
    rw[zcv (zjc 0 (f 0)),hA0_eq,sum_singleton]
  have hB_same:zjc 0 (f 3)=0∨zjc 0 (f 2)=0:=by
    by_contra hboth;push Not at hboth
    have h2pos:0 < (zjc 0 (f 2)).coeff.support.card :=
      card_pos.mpr (support_nonempty_iff.mpr fun h↦hboth.2 (coeff_injective h))
    have h3pos:0 < (zjc 0 (f 3)).coeff.support.card :=
      card_pos.mpr (support_nonempty_iff.mpr fun h↦hboth.1 (coeff_injective h))
    obtain ⟨x2,hx2⟩:=card_pos.mp h2pos
    obtain ⟨x3,hx3⟩:=card_pos.mp h3pos
    have hx2B:=zcf f hf hx2
    have hx3B:=zbg f hf hx3
    rw[hBs] at hx2B hx3B;simp only[mem_insert,mem_singleton] at hx2B hx3B
    have he2:=hB2e x2 hx2;have ho3:=hB3o x3 hx3
    rcases hx2B with rfl|rfl<;>rcases hx3B with rfl|rfl<;>omega
  have hmul2:∀ s : ℤ,(zS s (1:ZMod 2) *
      zjj (zS b0 1+zS (b0+2*d) 1)).coeff.support.card=2:=by
    intro s
    have hconj:∀ t : ℤ,zjj (zS t (1:ZMod 2))=zS (-t) 1:=by
      intro t;change mapDomain zhj (zS t 1)=_
      rw[mapDomain_single];rfl
    rw[map_add,hconj,hconj,mul_add,single_mul_single,single_mul_single,mul_one]
    have hne:s+-b0≠s+-(b0+2*d):=by omega
    have hsupp:(zS (s+-b0) (1:ZMod 2)+zS (s+-(b0+2*d)) 1).coeff.support =
        {s+-b0,s+-(b0+2*d)}:=by
      ext z;rw[mem_support_iff,coeff_add,zA,
        coeff_single,coeff_single,single_apply,single_apply,
        mem_insert,mem_singleton]
      by_cases h1 : s+-b0=z
      · subst h1;rw[if_pos rfl,if_neg hne.symm,add_zero];simp
      · by_cases h2 : s+-(b0+2*d)=z
        · subst h2;rw[if_neg h1,if_pos rfl,zero_add];simp
        · rw[if_neg h1,if_neg h2,add_zero]
          simp only[ne_eq,not_true_eq_false,false_iff,not_or]
          exact ⟨Ne.symm h1,Ne.symm h2⟩
    rw[hsupp,card_pair hne]
  have hy_eq_z:=zc4 f hf hf0o hf1e hf2e hf3e
  rcases hB_same with h3z|h2z
  · have hB2_poly:zjc 0 (f 2)=zS b0 1+zS (b0+2*d) 1:=by
      rw[h3z,add_zero] at hBs
      rw[zcv (zjc 0 (f 2)),hBs,sum_pair (by omega)]
    have hy:=z5 f hf hf0o hf1e hf2e hf3e
    dsimp only at hy
    rw[h3z,map_zero,mul_zero,add_zero,hA0_poly,hB2_poly,hmul2] at hy
    have h1:zhi 1 (B 1 1) (f 1)=1:=hy.trans (by decide)
    exact ⟨h1,hy_eq_z.symm.trans h1⟩
  · have hB3_poly:zjc 0 (f 3)=zS b0 1+zS (b0+2*d) 1:=by
      rw[h2z,zero_add] at hBs
      rw[zcv (zjc 0 (f 3)),hBs,sum_pair (by omega)]
    have hz:=z7 f hf hf0o hf1e hf2e hf3e
    dsimp only at hz
    rw[h2z,map_zero,mul_zero,add_zero,hA0_poly,hB3_poly,hmul2] at hz
    have h1:zhi 2 (B 1 2) (f 1)=1:=hz.trans (by decide)
    exact ⟨hy_eq_z.trans h1,h1⟩
theorem zfb (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card=1) (h1:(f 1).coeff.support.card=4)
    (h2:(f 2).coeff.support.card=2) (h3:(f 3).coeff.support.card=2) : False:=by
  have h1242_pair:∀ g : Fin 4→R3,zjs g →
      (g 0).coeff.support.card=1→(g 1).coeff.support.card=2 →
      (g 2).coeff.support.card=4→(g 3).coeff.support.card=2 →
      zhi 1 (B 1 1) (g 1)=1:=by
    intro g hg g0 g1 g2 g3
    have ⟨hdA,hdB⟩:=zj g hg
    have ⟨le0,m0⟩:=zo 0 (g 0)
    have ⟨le1,m1⟩:=zo 0 (g 1)
    have ⟨le2,m2⟩:=zo 0 (g 2)
    have ⟨le3,m3⟩:=zo 0 (g 3)
    have hA0:(zjc 0 (g 0)).coeff.support.card=1:=by omega
    have hsizes:=zb7 (zck g hg) (by omega) (by omega) (by omega)
    rcases hsizes with ⟨sA1,sB0⟩|⟨sA3,sB2⟩|⟨sA7,_⟩|⟨sA5,_⟩|⟨sA3,sB6⟩
    ·
      exfalso
      have hA1z:zjc 0 (g 1)=0:=coeff_injective
        (support_eq_empty.mp (card_eq_zero.mp (by omega)))
      have hB2z:zjc 0 (g 2)=0:=coeff_injective
        (support_eq_empty.mp (card_eq_zero.mp (by omega)))
      have hB3z:zjc 0 (g 3)=0:=coeff_injective
        (support_eq_empty.mp (card_eq_zero.mp (by omega)))
      have hsy:zhi 1 (B 1 1) (g 1)=0:=by
        have h:=z5 g hg (by omega) (by omega) (by omega) (by omega)
        dsimp only at h;rw[hB2z,hB3z,map_zero,mul_zero,mul_zero,add_zero] at h
        exact h.trans (by simp)
      have hsz:zhi 2 (B 1 2) (g 1)=0:=(zc4 g hg (by omega) (by omega) (by omega) (by omega)).symm.trans hsy
      have hg1_y0:zjc 1 (g 1)=0:=by
        by_contra hne
        set gy:=zhy g
        have hgy:zjs gy:=zel g hg
        have cy0:(gy 0).coeff.support.card=1:=(zfc g).1.trans g0
        have cy1:(gy 1).coeff.support.card=4:=(zfc g).2.1.trans g2
        have cy2:(gy 2).coeff.support.card=2:=(zfc g).2.2.1.trans g1
        have cy3:(gy 3).coeff.support.card=2:=(zfc g).2.2.2.trans g3
        have hgy2_eq:zjc 0 (gy 2)=zjc 1 (g 1):=zdx g 2
        have ⟨_,m1y⟩:=zo 1 (g 1)
        have ⟨le1y,_⟩:=zo 1 (g 1)
        have hgy2_card:(zjc 0 (gy 2)).coeff.support.card=2:=by
          rw[hgy2_eq]
          have hpos:0 < (zjc 1 (g 1)).coeff.support.card :=
            card_pos.mpr (support_nonempty_iff.mpr fun h↦hne (coeff_injective h))
          omega
        have ⟨hdyA,hdyB⟩:=zj gy hgy
        have ⟨ly0,my0⟩:=zo 0 (gy 0)
        have ⟨ly1,my1⟩:=zo 0 (gy 1)
        have ⟨ly3,my3⟩:=zo 0 (gy 3)
        have hszy:=zb7 (zck gy hgy) (by omega) (by omega) (by omega)
        rcases hszy with ⟨_,sB0'⟩|⟨sA3',sB2'⟩|⟨sA7',_⟩|⟨sA5',sB4'⟩|⟨_,sB6'⟩
        · omega
        · obtain ⟨_,b0,d,hd,hAs',hBs'⟩:=zgn (zck gy hgy) sA3' sB2'
          have hgy3_z:zjc 0 (gy 3)=0:=coeff_injective
            (support_eq_empty.mp (card_eq_zero.mp (by omega)))
          rw[hgy3_z,add_zero,hgy2_eq] at hBs'
          have hd_odd:d % 2=1:=by
            have hA0y:(zjc 0 (gy 0)).coeff.support.card=1:=by omega
            have hA0ey:=zeb gy hgy;have hA1oy:=zfm gy hgy
            rcases emod_two_eq_zero_or_one d with hde|hdo
            · exfalso
              obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (gy 0)).coeff.support.card)
              obtain ⟨x1,hx1⟩:=card_pos.mp (by omega : 0 < (zjc 0 (gy 1)).coeff.support.card)
              have hx0A:=zce gy hgy hx0
              have hx1A:=zbj gy hgy hx1
              rw[hAs'] at hx0A hx1A;simp only[mem_insert,mem_singleton] at hx0A hx1A
              have he0:=hA0ey _ hx0;have ho1:=hA1oy _ hx1
              rcases hx0A with rfl|rfl|rfl<;>rcases hx1A with rfl|rfl|rfl<;>omega
            · exact hdo
          have hsig:=z6 1 (B 1 1) (zez 1 1) g1 (fun x hx↦hg.1 1 x hx 1) hBs' (by omega)
          rw[hsy] at hsig
          have h4:¬((b0+2*d - b0) % 4=0):=by omega
          rw[if_neg h4] at hsig;exact zero_ne_one hsig
        · omega
        · exact zdz gy hgy cy0 cy1 cy2 cy3 sA5' sB4'
        · omega
      have hg1_z0:zjc 2 (g 1)=0:=by
        by_contra hne
        set gz:=zhy (zh1 g)
        have hgz:zjs gz:=zel _ (zem g hg)
        have h23c:=ze3 g
        have h12c:=zfc (zh1 g)
        have cz0:(gz 0).coeff.support.card=1:=h12c.1.trans (h23c.1.trans g0)
        have cz1:(gz 1).coeff.support.card=2:=h12c.2.1.trans (h23c.2.2.1.trans g3)
        have cz2:(gz 2).coeff.support.card=2:=h12c.2.2.1.trans (h23c.2.1.trans g1)
        have cz3:(gz 3).coeff.support.card=4:=h12c.2.2.2.trans (h23c.2.2.2.trans g2)
        have hgz2_eq:zjc 0 (gz 2)=zjj (zjc 2 (g 1)):=by
          dsimp only[gz];rw[zdx,show Equiv.swap (1:Fin 4) 2 2=1 by decide,
            zd0,show Equiv.swap (2:Fin 4) 3 1=1 by decide]
        have hconj_card:∀ u : R1,(zjj u).coeff.support.card=u.coeff.support.card:=fun u ↦
          zh neg_injective u
        have ⟨le1z,m1z⟩:=zo 2 (g 1)
        have hgz2_card:(zjc 0 (gz 2)).coeff.support.card=2:=by
          rw[hgz2_eq,hconj_card]
          have hpos:0 < (zjc 2 (g 1)).coeff.support.card :=
            card_pos.mpr (support_nonempty_iff.mpr fun h↦hne (coeff_injective h))
          omega
        have ⟨hdzA,hdzB⟩:=zj gz hgz
        have ⟨lz0,mz0⟩:=zo 0 (gz 0)
        have ⟨lz1,mz1⟩:=zo 0 (gz 1)
        have ⟨lz3,mz3⟩:=zo 0 (gz 3)
        have hszz:=zb7 (zck gz hgz) (by omega) (by omega) (by omega)
        rcases hszz with ⟨_,sB0'⟩|⟨sA3',sB2'⟩|⟨sA7',_⟩|⟨sA5',_⟩|⟨sA3',sB6'⟩
        · omega
        · obtain ⟨_,b0,d,hd,hAs',hBs'⟩:=zgn (zck gz hgz) sA3' sB2'
          have hgz3_z:zjc 0 (gz 3)=0:=coeff_injective
            (support_eq_empty.mp (card_eq_zero.mp (by omega)))
          rw[hgz3_z,add_zero,hgz2_eq] at hBs'
          have hsupp2:(zjc 2 (g 1)).coeff.support={-b0,-(b0+2*d)}:=by
            have hinv:zjj (zjj (zjc 2 (g 1)))=zjc 2 (g 1):=zf1 _
            rw[←hinv]
            ext z;rw[mem_insert,mem_singleton]
            have hmem_c:∀ u : R1,∀ w : ℤ,w ∈ (zjj u).coeff.support↔-w ∈ u.coeff.support:=by
              intro u w;constructor
              · intro hw;obtain ⟨y,hy,hye⟩:=mem_image.mp (mapDomain_support hw)
                have : y=-w:=by change -y=w at hye;omega
                rwa [←this]
              · intro hw;refine mem_support_iff.mpr ?_
                change (Finsupp.mapDomain zhj u.coeff) w≠0
                have : w=zhj (-w):=by simp[zhj]
                rw[this,Finsupp.mapDomain_apply (show Function.Injective zhj from neg_injective)]
                exact mem_support_iff.mp hw
            rw[hmem_c,hBs',mem_insert,mem_singleton];omega
          have hd_odd:d % 2=1:=by
            have hA0z:(zjc 0 (gz 0)).coeff.support.card=1:=by omega
            have hA0ez:=zeb gz hgz;have hA1oz:=zfm gz hgz
            rcases emod_two_eq_zero_or_one d with hde|hdo
            · exfalso
              obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (gz 0)).coeff.support.card)
              obtain ⟨x1,hx1⟩:=card_pos.mp (by omega : 0 < (zjc 0 (gz 1)).coeff.support.card)
              have hx0A:=zce gz hgz hx0
              have hx1A:=zbj gz hgz hx1
              rw[hAs'] at hx0A hx1A;simp only[mem_insert,mem_singleton] at hx0A hx1A
              have he0:=hA0ez _ hx0;have ho1:=hA1oz _ hx1
              rcases hx0A with rfl|rfl|rfl<;>rcases hx1A with rfl|rfl|rfl<;>omega
            · exact hdo
          have hsig:=z6 2 (B 1 2) (zez 1 2) g1 (fun x hx↦hg.1 1 x hx 2) hsupp2 (by omega)
          rw[hsz] at hsig
          have h4:¬((-(b0+2*d) - -b0) % 4=0):=by omega
          rw[if_neg h4] at hsig;exact zero_ne_one hsig
        · omega
        · omega
        · have h23z:=ze3 gz
          exact zdw (zh1 gz) (zem gz hgz)
            (h23z.1.trans cz0) (h23z.2.1.trans cz1)
            (h23z.2.2.1.trans cz3) (h23z.2.2.2.trans cz2)
            (by
              have ⟨p0,p1,_,_⟩:=zdq gz
              rw[p0,p1];exact sA3')
            (by
              have ⟨_,_,p2,p3⟩:=zdq gz
              have hsh:zjc 0 (zh1 gz 2)+zjc 0 (zh1 gz 3) =
                  zS 1 1*(zjc 0 (gz 2)+zjc 0 (gz 3)):=by
                rw[p2,p3,mul_add,add_comm]
              rw[hsh]
              have hsc:∀ u : R1,(zS (1:ℤ) (1:ZMod 2)*u).coeff.support.card=u.coeff.support.card:=by
                intro u
                have heq:zS (1:ℤ) (1:ZMod 2)*u=mapDomain (fun z : ℤ↦z+1) u:=by
                  induction u using induction_linear with
                  | zero => simp
                  | add a b ha hb => rw[mul_add,mapDomain_add,ha,hb]
                  | single a r => rw[mapDomain_single,single_mul_single,one_mul,add_comm]
                rw[heq];exact zh (add_left_injective 1) u
              rw[hsc];exact sB6')
      exact za g1 hA1z hg1_y0 hg1_z0
    · exact (za1 g hg hA0 (by omega) sB2 (by omega) (by omega) (by omega) (by omega)).1
    · omega
    · omega
    · exact (zdw g hg g0 g1 g2 g3 sA3 sB6).elim
  have ⟨cy0,cy1,cy2,cy3⟩:=zfc f
  have hsig_f2:zhi 0 (B 2 0) (f 2)=1:=by
    have h1y:=h1242_pair (zhy f) (zel f hf) (by omega) (by omega) (by omega) (by omega)
    have ht:=(zai f hf 1 (by decide) (by rw[show Equiv.swap (1:Fin 4) 2 1=2 by decide];omega)).2.1
    rw[ht] at h1y;exact h1y
  have ⟨c23_0,c23_1,c23_2,c23_3⟩:=ze3 f
  have ⟨cz0,cz1,cz2,cz3⟩:=zfc (zh1 f)
  have hsig_f3:zhi 0 (B 3 0) (f 3)=1:=by
    have h1z:=h1242_pair (zhy (zh1 f)) (zel _ (zem f hf))
      (by omega) (by omega) (by omega) (by omega)
    have ht1:=(zai (zh1 f) (zem f hf) 1 (by decide)
      (by rw[show Equiv.swap (1:Fin 4) 2 1=2 by decide];omega)).2.1
    have ht2:=(zaq f hf 2 (by decide)
      (by rw[show Equiv.swap (2:Fin 4) 3 2=3 by decide];omega)).1
    rw[ht1] at h1z
    simpa [swap_apply_def] using ht2.symm.trans h1z
  have hf2_ne:zjc 0 (f 2)≠0:=fun hz↦by
    have:=zz 0 (B 2 0) h2 hz;rw[hsig_f2] at this;exact one_ne_zero this
  have hf3_ne:zjc 0 (f 3)≠0:=fun hz↦by
    have:=zz 0 (B 3 0) h3 hz;rw[hsig_f3] at this;exact one_ne_zero this
  have ⟨le0,m0⟩:=zo 0 (f 0)
  have ⟨le1,m1⟩:=zo 0 (f 1)
  have ⟨le2,m2⟩:=zo 0 (f 2)
  have ⟨le3,m3⟩:=zo 0 (f 3)
  have hp2:(zjc 0 (f 2)).coeff.support.card=2:=by
    have hpos:0 < (zjc 0 (f 2)).coeff.support.card :=
      card_pos.mpr (support_nonempty_iff.mpr fun h↦hf2_ne (coeff_injective h))
    omega
  have hp3:(zjc 0 (f 3)).coeff.support.card=2:=by
    have hpos:0 < (zjc 0 (f 3)).coeff.support.card :=
      card_pos.mpr (support_nonempty_iff.mpr fun h↦hf3_ne (coeff_injective h))
    omega
  have ⟨hdA,hdB⟩:=zj f hf
  have hsizes:=zb7 (zck f hf) (by omega) (by omega) (by omega)
  rcases hsizes with ⟨_,sB0⟩|⟨_,sB2⟩|⟨_,sB2⟩|⟨sA5,sB4⟩|⟨_,sB6⟩
  · omega
  · omega
  · omega
  · exact zdz f hf h0 h1 h2 h3 sA5 sB4
  · omega
lemma zc8 (P:R1) (q:ℤ) : (P ^ 2).coeff (2*q)=P.coeff q:=by
  rw[pow_two]
  induction P using induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw[zhp,coeff_add,zA,hu,hv,
      coeff_add,zA]
  | single a r =>
    rw[single_mul_single,coeff_single,coeff_single,
      single_apply,single_apply]
    have hrr:r*r=r:=by revert r;decide
    rw[hrr]
    have hiff:(a+a=2*q)↔(a=q):=by omega
    simp only[hiff]
lemma zbp (P Q : R1) (q:ℤ) :
    (P*zjj Q).coeff q=∑ y ∈ Q.coeff.support,P.coeff (y+q):=by
  have hQ:Q=∑ y ∈ Q.coeff.support,zS y (1:ZMod 2):=zcv Q
  have hc:∀ y : ℤ,zjj (zS y (1:ZMod 2))=zS (-y) 1:=by
    intro y;change mapDomain zhj (zS y 1)=_
    rw[mapDomain_single];rfl
  conv_lhs => rw[hQ,map_sum,Finset.mul_sum]
  rw[coeff_sum,finsetSum_apply]
  apply sum_congr rfl;intro y _
  rw[hc y]
  have hP:=zcv P
  conv_lhs => rw[hP,Finset.sum_mul]
  rw[coeff_sum,finsetSum_apply]
  simp_rw[single_mul_single,mul_one,coeff_single,single_apply]
  by_cases hmem : y+q ∈ P.coeff.support
  · rw[Finset.sum_eq_single (y+q),if_pos (by omega),zx (mem_support_iff.mp hmem)]
    · intro x _ hne;exact if_neg (by omega)
    · exact fun h↦(h hmem).elim
  · rw[notMem_support_iff.mp hmem,sum_eq_zero]
    intro x hx;exact if_neg fun heq↦hmem (by convert hx using 1;omega)
lemma zbo (P Q : R1) (q:ℤ) :
    (zjj P*Q).coeff q=∑ y ∈ Q.coeff.support,P.coeff (y - q):=by
  have hQ:Q=∑ y ∈ Q.coeff.support,zS y (1:ZMod 2):=zcv Q
  conv_lhs => rw[hQ,Finset.mul_sum]
  rw[coeff_sum,finsetSum_apply]
  apply sum_congr rfl;intro y _
  have hP:=zcv P
  have hc:∀ x : ℤ,zjj (zS x (1:ZMod 2))=zS (-x) 1:=by
    intro x;change mapDomain zhj (zS x 1)=_
    rw[mapDomain_single];rfl
  conv_lhs => rw[hP,map_sum,Finset.sum_mul]
  rw[coeff_sum,finsetSum_apply]
  simp_rw[hc,single_mul_single,mul_one,coeff_single,single_apply]
  by_cases hmem : y - q ∈ P.coeff.support
  · rw[Finset.sum_eq_single (y - q),if_pos (by omega),zx (mem_support_iff.mp hmem)]
    · intro x _ hne;exact if_neg (by omega)
    · exact fun h↦(h hmem).elim
  · rw[notMem_support_iff.mp hmem,sum_eq_zero]
    intro x hx;exact if_neg fun heq↦hmem (by convert hx using 1;omega)
theorem zq (f:Fin 4→R3) (hf:zjs f)
    (h3:f 3=0)
    (h2:(f 2).coeff.support.card=2)
    (h01:((f 0).coeff.support.card=3∧(f 1).coeff.support.card=2) ∨
           ((f 0).coeff.support.card=5∧(f 1).coeff.support.card=2) ∨
           ((f 0).coeff.support.card=3∧(f 1).coeff.support.card=4)) : False:=by
  have hf3_card:(f 3).coeff.support.card=0:=by simp[h3]
  have hf0o:(f 0).coeff.support.card % 2=1:=by rcases h01 with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩<;>omega
  have hf1e:(f 1).coeff.support.card % 2=0:=by rcases h01 with ⟨_,b⟩|⟨_,b⟩|⟨_,b⟩<;>omega
  have hf2e:(f 2).coeff.support.card % 2=0:=by omega
  have hf3e:(f 3).coeff.support.card % 2=0:=by omega
  have hsum_le:(f 0).coeff.support.card+(f 1).coeff.support.card+(f 2).coeff.support.card+(f 3).coeff.support.card≤9:=by
    rcases h01 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩<;>omega
  have ⟨hdA,hdB⟩:=zj f hf
  have ⟨le0,m0⟩:=zo 0 (f 0)
  have ⟨le1,m1⟩:=zo 0 (f 1)
  have ⟨le2,m2⟩:=zo 0 (f 2)
  have hA3z:zjc 0 (f 3)=0:=by rw[h3,map_zero]
  have hA3c:(zjc 0 (f 3)).coeff.support.card=0:=by rw[hA3z];simp
  have hSA_ne:((f 0).coeff.support ∪ (f 1).coeff.support).Nonempty:=by
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < (f 0).coeff.support.card)
    exact ⟨x,mem_union_left _ hx⟩
  have hSB_ne:((f 2).coeff.support ∪ (f 3).coeff.support).Nonempty:=by
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < (f 2).coeff.support.card)
    exact ⟨x,mem_union_left _ hx⟩
  have hface:=zco 0 f hf (by simpa [zjz] using hSA_ne) (by simpa [zju,zjq] using hSB_ne)
  have hsizes:=zb7 (zck f hf) (by omega) (by omega) (by omega)
  have hsAB_32:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support.card=3 ∧
      (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support.card=2:=by
    rcases hsizes with ⟨_,sB0⟩|⟨sA3,sB2⟩|⟨sA7,sB2⟩|⟨_,sB4⟩|⟨_,sB6⟩
    ·
      exfalso
      have h2z:zjc 0 (f 2)=0:=coeff_injective
        (support_eq_empty.mp (card_eq_zero.mp (by omega)))
      obtain ⟨p,q,hpq,hset,hgeq⟩:=zc7 h2
      have hpkq:p 0=q 0:=by
        by_contra hne
        have:=((zbs 0 h2 p q hpq hset hgeq).2 hne).2
        rw[h2z] at this;simp at this
      dsimp only[zjz,zju,zjq] at hface
      set SA:=((f 0).coeff.support ∪ (f 1).coeff.support).image (fun x↦x 0)
      set SB:=((f 2).coeff.support ∪ (f 3).coeff.support).image (fun x↦x 0)
      have hSB_eq:SB={p 0}:=by
        ext z;simp[SB,h3,hset,hpkq]
      have hspanB:SB.max' (Finset.Nonempty.image (by simpa using hSB_ne) _) -
          SB.min' (Finset.Nonempty.image (by simpa using hSB_ne) _)=0:=by
        have h1:SB.max' (Finset.Nonempty.image (by simpa using hSB_ne) _)=p 0:=by
          apply le_antisymm
          · exact Finset.max'_le _ _ _ fun z hz↦by rw[hSB_eq,mem_singleton] at hz;omega
          · exact Finset.le_max' _ (p 0) (by rw[hSB_eq];simp)
        have h2':SB.min' (Finset.Nonempty.image (by simpa using hSB_ne) _)=p 0:=by
          apply le_antisymm
          · exact min'_le _ (p 0) (by rw[hSB_eq];simp)
          · exact Finset.le_min' _ _ _ fun z hz↦by rw[hSB_eq,mem_singleton] at hz;omega
        omega
      have hspanA:SA.max' (Finset.Nonempty.image (by simpa using hSA_ne) _) -
          SA.min' (Finset.Nonempty.image (by simpa using hSA_ne) _)=0:=hface.1.trans hspanB
      obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (f 0).coeff.support.card)
      obtain ⟨x1,hx1⟩:=card_pos.mp (by rcases h01 with ⟨_,b⟩|⟨_,b⟩|⟨_,b⟩<;>omega : 0 < (f 1).coeff.support.card)
      have hm0:x0 0 ∈ SA:=mem_image.mpr ⟨x0,mem_union_left _ hx0,rfl⟩
      have hm1:x1 0 ∈ SA:=mem_image.mpr ⟨x1,mem_union_right _ hx1,rfl⟩
      have l0:=min'_le SA _ hm0;have u0:=Finset.le_max' SA _ hm0
      have l1:=min'_le SA _ hm1;have u1:=Finset.le_max' SA _ hm1
      have pe:=hf.1 0 x0 hx0 0;have po:=hf.1 1 x1 hx1 0;simp[B] at pe po;omega
    · exact ⟨sA3,sB2⟩
    · exfalso
      rcases h01 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
      · omega
      · exact zdv f hf a b h2 hf3_card sA7 sB2
      · exact zdy f hf a b h2 hf3_card sA7 sB2
    · omega
    · omega
  obtain ⟨a0,b0,d,hd,hAs,hBs⟩:=zgn (zck f hf) hsAB_32.1 hsAB_32.2
  rw[hA3z,add_zero] at hBs
  have hB2_poly:zjc 0 (f 2)=zS b0 1+zS (b0+2*d) 1:=by
    rw[zcv (zjc 0 (f 2)),hBs,sum_pair (by omega)]
  have hA_poly:zjc 0 (f 0)+zjc 0 (f 1) =
      zS a0 1+zS (a0+d) 1+zS (a0+2*d) 1:=by
    rw[zcv (zjc 0 (f 0)+zjc 0 (f 1)),hAs,
      sum_insert (by simp;omega),sum_pair (by omega),add_assoc]
  have hboxA:∀ c : Fin 4,c=0∨c=1→∀ x ∈ (f c).coeff.support,a0≤ x 0∧x 0≤ a0+2*d:=by
    dsimp only[zjz,zju,zjq] at hface
    set SA:=((f 0).coeff.support ∪ (f 1).coeff.support).image (fun x↦x 0)
    set SB:=((f 2).coeff.support ∪ (f 3).coeff.support).image (fun x↦x 0)
    have hSB_eq:SB={b0,b0+2*d}:=by
      have hsub1:(zjc 0 (f 2)).coeff.support ⊆ SB:=by
        intro z hz;obtain ⟨x,hx,rfl⟩:=mem_image.mp (mapDomain_support hz)
        exact mem_image.mpr ⟨x,mem_union_left _ hx,rfl⟩
      have hcard_le:SB.card≤2:=by
        have : SB=(f 2).coeff.support.image (fun x↦x 0):=by simp[SB,h3]
        rw[this];exact le_trans Finset.card_image_le (by omega)
      have hcard_ge:2≤SB.card:=by
        have:=card_le_card hsub1;rw[hBs,card_pair (by omega)] at this;exact this
      exact (Finset.eq_of_subset_of_card_le hsub1 (by rw[hBs,card_pair (by omega)];exact hcard_le)).symm.trans hBs
    have hspanB:SB.max' (Finset.Nonempty.image (by simpa using hSB_ne) _) -
        SB.min' (Finset.Nonempty.image (by simpa using hSB_ne) _)=2*d:=by
      have hmax:SB.max' (Finset.Nonempty.image (by simpa using hSB_ne) _)=b0+2*d:=by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun z hz↦by rw[hSB_eq] at hz;simp at hz;rcases hz with rfl|rfl<;>omega
        · exact Finset.le_max' _ _ (by rw[hSB_eq];simp)
      have hmin:SB.min' (Finset.Nonempty.image (by simpa using hSB_ne) _)=b0:=by
        apply le_antisymm
        · exact min'_le _ _ (by rw[hSB_eq];simp)
        · exact Finset.le_min' _ _ _ fun z hz↦by rw[hSB_eq] at hz;simp at hz;rcases hz with rfl|rfl<;>omega
      omega
    have hspanA:SA.max' (Finset.Nonempty.image (by simpa using hSA_ne) _) -
        SA.min' (Finset.Nonempty.image (by simpa using hSA_ne) _)=2*d:=hface.1.trans hspanB
    have hsubA:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support ⊆ SA:=by
      intro z hz
      rcases mem_union.mp (support_add hz) with h0z|h1z
      · obtain ⟨x,hx,rfl⟩:=mem_image.mp (mapDomain_support h0z)
        exact mem_image.mpr ⟨x,mem_union_left _ hx,rfl⟩
      · obtain ⟨x,hx,rfl⟩:=mem_image.mp (mapDomain_support h1z)
        exact mem_image.mpr ⟨x,mem_union_right _ hx,rfl⟩
    have ha0_in:a0 ∈ SA:=hsubA (by rw[hAs];simp)
    have ha2_in:a0+2*d ∈ SA:=hsubA (by rw[hAs];simp)
    have hmin_le:SA.min' (Finset.Nonempty.image (by simpa using hSA_ne) _)≤ a0:=min'_le SA _ ha0_in
    have hmax_ge:a0+2*d≤SA.max' (Finset.Nonempty.image (by simpa using hSA_ne) _):=Finset.le_max' SA _ ha2_in
    intro c hc x hx
    have hxm:x 0 ∈ SA:=mem_image.mpr ⟨x,by rcases hc with rfl|rfl;exact mem_union_left _ hx;exact mem_union_right _ hx,rfl⟩
    have hl:=min'_le SA _ hxm;have hu:=Finset.le_max' SA _ hxm;omega
  clear hface hSA_ne hSB_ne
  have hA0e:=zeb f hf;have hA1o:=zfm f hf
  have hA0_ne_0:0 < (zjc 0 (f 0)).coeff.support.card:=by omega
  have hsplitA:(zjc 0 (f 0)=zS a0 1+zS (a0+d) 1+zS (a0+2*d) 1 ∧
                  zjc 0 (f 1)=0∧a0 % 2=0∧d % 2=0) ∨
                 (zjc 0 (f 0)=zS (a0+d) 1 ∧
                  zjc 0 (f 1)=zS a0 1+zS (a0+2*d) 1∧a0 % 2=1∧d % 2=1):=by
    have hsubA:∀ x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support,
        x ∈ (zjc 0 (f 0)).coeff.support∨x ∈ (zjc 0 (f 1)).coeff.support :=
      fun x hx↦mem_union.mp (support_add hx)
    rcases emod_two_eq_zero_or_one a0 with ha0|ha1<;>rcases emod_two_eq_zero_or_one d with hd0|hd1
    · left
      have hA1z:zjc 0 (f 1)=0:=by
        apply coeff_injective;apply support_eq_empty.mp
        ext x;simp only[notMem_empty,iff_false];intro hx1
        have hxA:=zbj f hf hx1
        rw[hAs] at hxA;simp only[mem_insert,mem_singleton] at hxA
        have ho:=hA1o x hx1;rcases hxA with rfl|rfl|rfl<;>omega
      rw[hA1z,add_zero] at hA_poly
      exact ⟨hA_poly,hA1z,ha0,hd0⟩
    ·
      exfalso
      have hA0_eq:(zjc 0 (f 0)).coeff.support={a0,a0+2*d}:=by
        ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx0
          have hxA:=zce f hf hx0
          rw[hAs] at hxA;simp only[mem_insert,mem_singleton] at hxA
          have he:=hA0e x hx0;rcases hxA with rfl|rfl|rfl<;>[exact Or.inl rfl;omega;exact Or.inr rfl]
        · rintro (rfl|rfl)
          · exact (hsubA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
          · exact (hsubA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
      have hcard:=congrArg Finset.card hA0_eq;rw[card_pair (by omega)] at hcard;omega
    ·
      exfalso
      obtain ⟨x0,hx0⟩:=card_pos.mp hA0_ne_0
      have hxA:=zce f hf hx0
      rw[hAs] at hxA;simp only[mem_insert,mem_singleton] at hxA
      have he:=hA0e x0 hx0;rcases hxA with rfl|rfl|rfl<;>omega
    · right
      have hA0_eq:(zjc 0 (f 0)).coeff.support={a0+d}:=by
        ext x;simp only[mem_singleton];constructor
        · intro hx0
          have hxA:=zce f hf hx0
          rw[hAs] at hxA;simp only[mem_insert,mem_singleton] at hxA
          have he:=hA0e x hx0;rcases hxA with rfl|rfl|rfl<;>[omega;rfl;omega]
        · rintro rfl;exact (hsubA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
      have hA1_eq:(zjc 0 (f 1)).coeff.support={a0,a0+2*d}:=by
        ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx1
          have hxA:=zbj f hf hx1
          rw[hAs] at hxA;simp only[mem_insert,mem_singleton] at hxA
          have ho:=hA1o x hx1;rcases hxA with rfl|rfl|rfl<;>[exact Or.inl rfl;omega;exact Or.inr rfl]
        · rintro (rfl|rfl)
          · exact (hsubA _ (by rw[hAs];simp)).resolve_left fun h↦by have:=hA0e _ h;omega
          · exact (hsubA _ (by rw[hAs];simp)).resolve_left fun h↦by have:=hA0e _ h;omega
      refine ⟨by rw[zcv (zjc 0 (f 0)),hA0_eq,sum_singleton],
              by rw[zcv (zjc 0 (f 1)),hA1_eq,sum_pair (by omega)],ha1,hd1⟩
  have hcoeff2d:∀ (j:Fin 3),(j=1∨j=2) →
      let C0:=zib j (B 0 j) (f 0)
      let C1:=zib j (B 1 j) (f 1)
      let C2:=zib j (B 2 j) (f 2)
      ((C0*zjj (zjc 0 (f 0))+zjj C0*zjc 0 (f 0) +
        C1*zjj (zjc 0 (f 1))+zjj C1*zjc 0 (f 1) +
        C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)) +
       ((C0+C1)*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
        (zjj C0+zjj C1)*(zjc 0 (f 0)+zjc 0 (f 1))) ^ 2 +
       (C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)) ^ 2).coeff (2*d) =
      zhi j (B 2 j) (f 2):=by
    intro j hj C0 C1 C2
    have hC0_box:∀ z ∈ C0.coeff.support,a0≤ z∧z≤ a0+2*d:=by
      intro z hz
      have hmem:∃ x ∈ (f 0).coeff.support,x 0=z:=by
        by_contra hno;push Not at hno
        have : C0.coeff z=0:=by
          dsimp only[C0,zib];rw[Finsupp.sum,coeff_sum,finsetSum_apply]
          apply sum_eq_zero;intro x hx;split_ifs
          · rw[coeff_single,single_eq_of_ne (Ne.symm (hno x hx))]
          · simp
        exact mem_support_iff.mp hz this
      obtain ⟨x,hx,rfl⟩:=hmem;exact hboxA 0 (Or.inl rfl) x hx
    have hC1_box:∀ z ∈ C1.coeff.support,a0≤ z∧z≤ a0+2*d:=by
      intro z hz
      have hmem:∃ x ∈ (f 1).coeff.support,x 0=z:=by
        by_contra hno;push Not at hno
        have : C1.coeff z=0:=by
          dsimp only[C1,zib];rw[Finsupp.sum,coeff_sum,finsetSum_apply]
          apply sum_eq_zero;intro x hx;split_ifs
          · rw[coeff_single,single_eq_of_ne (Ne.symm (hno x hx))]
          · simp
        exact mem_support_iff.mp hz this
      obtain ⟨x,hx,rfl⟩:=hmem;exact hboxA 1 (Or.inr rfl) x hx
    have hC0_out:∀ z : ℤ,z < a0∨a0+2*d < z→C0.coeff z=0:=fun z hz ↦
      notMem_support_iff.mp fun h↦by have:=hC0_box z h;omega
    have hC1_out:∀ z : ℤ,z < a0∨a0+2*d < z→C1.coeff z=0:=fun z hz ↦
      notMem_support_iff.mp fun h↦by have:=hC1_box z h;omega
    have hC0_par:∀ x ∈ C0.coeff.support,x % 2=0:=fun x hx↦by simpa [B] using zd5 f hf j 0 x hx
    have hC1_par:∀ x ∈ C1.coeff.support,x % 2=1:=fun x hx↦by simpa [B] using zd5 f hf j 1 x hx
    have ht3:(((C0+C1)*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
        (zjj C0+zjj C1)*(zjc 0 (f 0)+zjc 0 (f 1))) ^ 2).coeff (2*d) =
        (C0+C1).coeff a0+(C0+C1).coeff (a0+2*d):=by
      rw[zc8,←map_add zjj,←map_add zjj,coeff_add,zA,
        zbp,zbo,hAs,
        sum_insert (by simp;omega),sum_pair (by omega),
        sum_insert (by simp;omega),sum_pair (by omega)]
      have hhi:(C0+C1).coeff (a0+2*d+d)=0:=by
        rw[coeff_add,zA,hC0_out _ (Or.inr (by omega)),hC1_out _ (Or.inr (by omega)),add_zero]
      have hlo:(C0+C1).coeff (a0 - d)=0:=by
        rw[coeff_add,zA,hC0_out _ (Or.inl (by omega)),hC1_out _ (Or.inl (by omega)),add_zero]
      rw[show a0+d+d=a0+2*d by omega,show a0+d - d=a0 by omega,
        show a0+2*d - d=a0+d by omega,hhi,hlo]
      have hz2:∀ x y z : ZMod 2,(x+(y+0))+(0+(z+x))=z+y:=by decide
      exact hz2 _ _ _
    have ht2A:(C0*zjj (zjc 0 (f 0))+zjj C0*zjc 0 (f 0) +
        C1*zjj (zjc 0 (f 1))+zjj C1*zjc 0 (f 1)).coeff (2*d) =
        (C0+C1).coeff a0+(C0+C1).coeff (a0+2*d):=by
      simp only[coeff_add,zA,zbp,zbo]
      rcases hsplitA with ⟨h0p,h1z,ha0,hd0⟩|⟨h0p,h1p,ha1,hd1⟩
      · have h0s:(zjc 0 (f 0)).coeff.support={a0,a0+d,a0+2*d}:=by
          rw[←hAs,h1z,add_zero]
        rw[h1z,coeff_zero,support_zero,sum_empty,sum_empty,add_zero,add_zero,h0s,
          sum_insert (by simp;omega),sum_pair (by omega),
          sum_insert (by simp;omega),sum_pair (by omega)]
        rw[hC0_out (a0+d+2*d) (Or.inr (by omega)),hC0_out (a0+2*d+2*d) (Or.inr (by omega)),
          hC0_out (a0 - 2*d) (Or.inl (by omega)),hC0_out (a0+d - 2*d) (Or.inl (by omega)),
          show a0+2*d - 2*d=a0 by omega]
        have hc1a:C1.coeff a0=0:=notMem_support_iff.mp fun h↦by have:=hC1_par _ h;omega
        have hc1b:C1.coeff (a0+2*d)=0:=notMem_support_iff.mp fun h↦by have:=hC1_par _ h;omega
        rw[hc1a,hc1b];ring
      · have h0s:(zjc 0 (f 0)).coeff.support={a0+d}:=by
          rw[h0p];exact zas _
        have h1s:(zjc 0 (f 1)).coeff.support={a0,a0+2*d}:=by
          rw[h1p];ext z;rw[mem_support_iff,coeff_add,zA,
            coeff_single,coeff_single,single_apply,single_apply,
            mem_insert,mem_singleton]
          by_cases h1 : a0=z
          · subst h1;simp[show a0+2*d≠a0 by omega]
          · by_cases h2' : a0+2*d=z
            · subst h2';simp[h1]
            · simp[h1,h2',Ne.symm h1,Ne.symm h2']
        rw[h0s,h1s,sum_singleton,sum_singleton,
          sum_pair (by omega),sum_pair (by omega)]
        rw[hC0_out (a0+d+2*d) (Or.inr (by omega)),hC0_out (a0+d - 2*d) (Or.inl (by omega)),
          hC1_out (a0+2*d+2*d) (Or.inr (by omega)),hC1_out (a0 - 2*d) (Or.inl (by omega)),
          show a0+2*d - 2*d=a0 by omega]
        have hc0a:C0.coeff a0=0:=notMem_support_iff.mp fun h↦by have:=hC0_par _ h;omega
        have hc0b:C0.coeff (a0+2*d)=0:=notMem_support_iff.mp fun h↦by have:=hC0_par _ h;omega
        rw[hc0a,hc0b];ring
    have hC2sub:C2.coeff.support ⊆ {b0,b0+2*d}:=by
      rw[←hBs]
      exact zb j (B 2 j) (f 2) (by rw[hBs,card_pair (by omega),h2])
    have hC2out:∀ z : ℤ,z≠b0→ z≠b0+2*d→C2.coeff z=0:=fun z h1 h2' ↦
      notMem_support_iff.mp fun h↦by
        have:=hC2sub h;simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl<;>contradiction
    have ht2B:(C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)).coeff (2*d) =
        C2.coeff b0+C2.coeff (b0+2*d):=by
      rw[coeff_add,zA,zbp,zbo,
        hBs,sum_pair (by omega),sum_pair (by omega),
        hC2out (b0+2*d+2*d) (by omega) (by omega),hC2out (b0 - 2*d) (by omega) (by omega),
        show b0+2*d - 2*d=b0 by omega]
      ring
    have ht4:((C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)) ^ 2).coeff (2*d)=0:=by
      rw[zc8,coeff_add,zA,zbp,zbo,
        hBs,sum_pair (by omega),sum_pair (by omega),
        hC2out (b0+d) (by omega) (by omega),hC2out (b0+2*d+d) (by omega) (by omega),
        hC2out (b0 - d) (by omega) (by omega),hC2out (b0+2*d - d) (by omega) (by omega)]
      simp
    have hsig_eq:zhi j (B 2 j) (f 2)=C2.coeff b0+C2.coeff (b0+2*d):=by
      rw[←zbw j (B 2 j) (f 2)]
      change zhg C2=_
      dsimp only[zhg,ziy];rw[Finsupp.sum]
      have hsum_sub:∑ x ∈ C2.coeff.support,(if True then C2.coeff x else 0) =
          ∑ x ∈ ({b0,b0+2*d} : Finset ℤ),C2.coeff x:=by
        rw[←Finset.sum_subset hC2sub (fun x _ hx↦notMem_support_iff.mp hx)]
        exact sum_congr rfl fun x _↦if_pos trivial
      rw[hsum_sub,sum_pair (by omega)]
    rw[hsig_eq]
    have hlin:((C0*zjj (zjc 0 (f 0))+zjj C0*zjc 0 (f 0) +
        C1*zjj (zjc 0 (f 1))+zjj C1*zjc 0 (f 1) +
        C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)) +
       ((C0+C1)*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
        (zjj C0+zjj C1)*(zjc 0 (f 0)+zjc 0 (f 1))) ^ 2 +
       (C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)) ^ 2).coeff (2*d) =
       (C0*zjj (zjc 0 (f 0))+zjj C0*zjc 0 (f 0) +
        C1*zjj (zjc 0 (f 1))+zjj C1*zjc 0 (f 1)).coeff (2*d) +
       (C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)).coeff (2*d) +
       (((C0+C1)*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
        (zjj C0+zjj C1)*(zjc 0 (f 0)+zjc 0 (f 1))) ^ 2).coeff (2*d) +
       ((C2*zjj (zjc 0 (f 2))+zjj C2*zjc 0 (f 2)) ^ 2).coeff (2*d):=by
      simp only[coeff_add,zA];ring
    rw[hlin,ht2A,ht2B,ht3,ht4]
    have hz2:∀ x y : ZMod 2,x+y+x+0=y:=by decide
    exact hz2 _ _
  have hconj_s:∀ t : ℤ,zjj (zS t (1:ZMod 2))=zS (-t) 1:=by
    intro t;change mapDomain zhj (zS t 1)=_
    rw[mapDomain_single];rfl
  have hU2d:((zjc 0 (f 0)*zjj (zjc 0 (f 2))+zjc 0 (f 1)*zjj (zjc 0 (f 3))) *
      (zjc 0 (f 2)*zjj (zjc 0 (f 0))+zjc 0 (f 3)*zjj (zjc 0 (f 1)))).coeff (2*d)=1:=by
    rw[hA3z,map_zero,mul_zero,add_zero,zero_mul,add_zero]
    set U:=zjc 0 (f 0)*zjj (zjc 0 (f 2))
    have hUU:zjc 0 (f 0)*zjj (zjc 0 (f 2))*(zjc 0 (f 2)*zjj (zjc 0 (f 0)))=U*zjj U:=by
      dsimp only[U];rw[map_mul,zf1];ring
    rw[hUU,zdu]
    rcases hsplitA with ⟨h0p,_,_,_⟩|⟨h0p,_,_,_⟩
    · have hU_eq:U=zS (a0 - b0 - 2*d) 1+zS (a0 - b0 - d) 1 +
          zS (a0 - b0+d) 1+zS (a0 - b0+2*d) 1:=by
        dsimp only[U];rw[h0p,hB2_poly,map_add,hconj_s,hconj_s]
        have hexp:(zS a0 (1:ZMod 2)+zS (a0+d) 1+zS (a0+2*d) 1) *
            (zS (-b0) 1+zS (-(b0+2*d)) 1) =
            (zS a0 1*zS (-(b0+2*d)) 1 +
             zS (a0+d) 1*zS (-(b0+2*d)) 1 +
             zS (a0+d) 1*zS (-b0) 1 +
             zS (a0+2*d) 1*zS (-b0) 1) +
            (zS a0 1*zS (-b0) 1 +
             zS (a0+2*d) 1*zS (-(b0+2*d)) 1):=by ring
        rw[hexp]
        simp only[single_mul_single,mul_one]
        rw[show a0+-(b0+2*d)=a0 - b0 - 2*d by omega,
          show a0+d+-(b0+2*d)=a0 - b0 - d by omega,
          show a0+d+-b0=a0 - b0+d by omega,
          show a0+2*d+-b0=a0 - b0+2*d by omega,
          show a0+-b0=a0 - b0 by omega,
          show a0+2*d+-(b0+2*d)=a0 - b0 by omega,
          zgf,add_zero]
      have hUsupp:U.coeff.support={a0 - b0 - 2*d,a0 - b0 - d,a0 - b0+d,a0 - b0+2*d}:=by
        ext z;rw[hU_eq,mem_support_iff]
        simp only[coeff_add,zA,coeff_single,single_apply,
          mem_insert,mem_singleton]
        by_cases h1 : a0 - b0 - 2*d=z
        · subst h1;simp[show a0 - b0 - d≠a0 - b0 - 2*d by omega,show a0 - b0+d≠a0 - b0 - 2*d by omega,show a0 - b0+2*d≠a0 - b0 - 2*d by omega]
        · by_cases h2' : a0 - b0 - d=z
          · subst h2';simp[h1,show a0 - b0+d≠a0 - b0 - d by omega,show a0 - b0+2*d≠a0 - b0 - d by omega]
          · by_cases h3' : a0 - b0+d=z
            · subst h3';simp[h1,h2',show a0 - b0+2*d≠a0 - b0+d by omega]
            · by_cases h4' : a0 - b0+2*d=z
              · subst h4';simp[h1,h2',h3']
              · simp[h1,h2',h3',h4',Ne.symm h1,Ne.symm h2',Ne.symm h3',Ne.symm h4']
      have hflt:U.coeff.support.filter (fun x↦x - 2*d ∈ U.coeff.support)={a0 - b0+d}:=by
        ext z;rw[mem_filter,mem_singleton,hUsupp]
        simp only[mem_insert,mem_singleton]
        constructor
        · rintro ⟨hz1,hz2⟩;rcases hz1 with rfl|rfl|rfl|rfl<;>rcases hz2 with h|h|h|h<;>first|rfl|omega
        · rintro rfl;exact ⟨Or.inr (Or.inr (Or.inl rfl)),Or.inr (Or.inl (by omega))⟩
      rw[hflt,card_singleton];rfl
    · have hU_eq:U=zS (a0 - b0 - d) 1+zS (a0 - b0+d) 1:=by
        dsimp only[U];rw[h0p,hB2_poly,map_add,hconj_s,hconj_s,mul_add]
        simp only[single_mul_single,mul_one]
        rw[show a0+d+-b0=a0 - b0+d by omega,show a0+d+-(b0+2*d)=a0 - b0 - d by omega,add_comm]
      have hUsupp:U.coeff.support={a0 - b0 - d,a0 - b0+d}:=by
        ext z;rw[hU_eq,mem_support_iff]
        simp only[coeff_add,zA,coeff_single,single_apply,
          mem_insert,mem_singleton]
        by_cases h1 : a0 - b0 - d=z
        · subst h1;simp[show a0 - b0+d≠a0 - b0 - d by omega]
        · by_cases h2' : a0 - b0+d=z
          · subst h2';simp[h1]
          · simp[h1,h2',Ne.symm h1,Ne.symm h2']
      have hflt:U.coeff.support.filter (fun x↦x - 2*d ∈ U.coeff.support)={a0 - b0+d}:=by
        ext z;rw[mem_filter,mem_singleton,hUsupp]
        simp only[mem_insert,mem_singleton]
        constructor
        · rintro ⟨hz1,hz2⟩;rcases hz1 with rfl|rfl<;>rcases hz2 with h|h<;>first|rfl|omega
        · rintro rfl;exact ⟨Or.inr rfl,Or.inl (by omega)⟩
      rw[hflt,card_singleton];rfl
  have hV2d:((zjc 0 (f 0)*zjj (zjc 0 (f 3))+zjc 0 (f 1)*zjj (zjc 0 (f 2))) *
      (zjc 0 (f 3)*zjj (zjc 0 (f 0))+zjc 0 (f 2)*zjj (zjc 0 (f 1)))).coeff (2*d)=0:=by
    rw[hA3z,map_zero,mul_zero,zero_add,zero_mul,zero_add]
    set V:=zjc 0 (f 1)*zjj (zjc 0 (f 2))
    have hVV:zjc 0 (f 1)*zjj (zjc 0 (f 2))*(zjc 0 (f 2)*zjj (zjc 0 (f 1)))=V*zjj V:=by
      dsimp only[V];rw[map_mul,zf1];ring
    rw[hVV]
    rcases hsplitA with ⟨_,h1z,_,_⟩|⟨_,h1p,_,_⟩
    · dsimp only[V];rw[h1z,zero_mul,zero_mul];simp
    · rw[zdu]
      have hV_eq:V=zS (a0 - b0 - 2*d) 1+zS (a0 - b0+2*d) 1:=by
        dsimp only[V];rw[h1p,hB2_poly,map_add,hconj_s,hconj_s]
        have hexp:(zS a0 (1:ZMod 2)+zS (a0+2*d) 1) *
            (zS (-b0) 1+zS (-(b0+2*d)) 1) =
            (zS a0 1*zS (-(b0+2*d)) 1 +
             zS (a0+2*d) 1*zS (-b0) 1) +
            (zS a0 1*zS (-b0) 1 +
             zS (a0+2*d) 1*zS (-(b0+2*d)) 1):=by ring
        rw[hexp];simp only[single_mul_single,mul_one]
        rw[show a0+-(b0+2*d)=a0 - b0 - 2*d by omega,
          show a0+2*d+-b0=a0 - b0+2*d by omega,
          show a0+-b0=a0 - b0 by omega,
          show a0+2*d+-(b0+2*d)=a0 - b0 by omega,zgf,add_zero]
      have hVsupp:V.coeff.support={a0 - b0 - 2*d,a0 - b0+2*d}:=by
        ext z;rw[hV_eq,mem_support_iff]
        simp only[coeff_add,zA,coeff_single,single_apply,
          mem_insert,mem_singleton]
        by_cases h1 : a0 - b0 - 2*d=z
        · subst h1;simp[show a0 - b0+2*d≠a0 - b0 - 2*d by omega]
        · by_cases h2' : a0 - b0+2*d=z
          · subst h2';simp[h1]
          · simp[h1,h2',Ne.symm h1,Ne.symm h2']
      have hflt:V.coeff.support.filter (fun x↦x - 2*d ∈ V.coeff.support)=∅:=by
        ext z;rw[mem_filter,hVsupp]
        simp only[mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
        intro hz1 hz2;rcases hz1 with rfl|rfl<;>rcases hz2 with h|h<;>omega
      rw[hflt];simp
  have hsig_y_f2:zhi 1 (B 2 1) (f 2)=1:=by
    have h4:=congrArg (fun P : R1↦P.coeff (2*d)) (zc0 f hf)
    rw[coeff_zero,Finsupp.zero_apply] at h4
    have hC3z:zib 1 (B 3 1) (f 3)=0:=by rw[h3];simp[zib]
    have hre:((zjc 0 (f 0)*zjj (zjc 0 (f 2))+zjc 0 (f 1)*zjj (zjc 0 (f 3))) *
        (zjc 0 (f 2)*zjj (zjc 0 (f 0))+zjc 0 (f 3)*zjj (zjc 0 (f 1)))).coeff (2*d) +
        ((zib 1 (B 0 1) (f 0)*zjj (zjc 0 (f 0))+zjj (zib 1 (B 0 1) (f 0))*zjc 0 (f 0) +
          zib 1 (B 1 1) (f 1)*zjj (zjc 0 (f 1))+zjj (zib 1 (B 1 1) (f 1))*zjc 0 (f 1) +
          zib 1 (B 2 1) (f 2)*zjj (zjc 0 (f 2))+zjj (zib 1 (B 2 1) (f 2))*zjc 0 (f 2)) +
         ((zib 1 (B 0 1) (f 0)+zib 1 (B 1 1) (f 1))*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
          (zjj (zib 1 (B 0 1) (f 0))+zjj (zib 1 (B 1 1) (f 1)))*(zjc 0 (f 0)+zjc 0 (f 1))) ^ 2 +
         (zib 1 (B 2 1) (f 2)*zjj (zjc 0 (f 2))+zjj (zib 1 (B 2 1) (f 2))*zjc 0 (f 2)) ^ 2).coeff (2*d)=0:=by
      refine Eq.trans ?_ h4
      rw[hA3z,hC3z]
      simp only[coeff_add,zA,map_zero,mul_zero,zero_mul,add_zero]
      abel
    rw[hU2d,hcoeff2d 1 (Or.inl rfl)] at hre
    have : ∀ x : ZMod 2,1+x=0→ x=1:=by decide
    exact this _ hre
  have hsig_z_f2:zhi 2 (B 2 2) (f 2)=0:=by
    have h4:=congrArg (fun P : R1↦P.coeff (2*d)) (zdg f hf)
    rw[coeff_zero,Finsupp.zero_apply] at h4
    have hC3z:zib 2 (B 3 2) (f 3)=0:=by rw[h3];simp[zib]
    have hre:((zjc 0 (f 0)*zjj (zjc 0 (f 3))+zjc 0 (f 1)*zjj (zjc 0 (f 2))) *
        (zjc 0 (f 3)*zjj (zjc 0 (f 0))+zjc 0 (f 2)*zjj (zjc 0 (f 1)))).coeff (2*d) +
        ((zib 2 (B 0 2) (f 0)*zjj (zjc 0 (f 0))+zjj (zib 2 (B 0 2) (f 0))*zjc 0 (f 0) +
          zib 2 (B 1 2) (f 1)*zjj (zjc 0 (f 1))+zjj (zib 2 (B 1 2) (f 1))*zjc 0 (f 1) +
          zib 2 (B 2 2) (f 2)*zjj (zjc 0 (f 2))+zjj (zib 2 (B 2 2) (f 2))*zjc 0 (f 2)) +
         ((zib 2 (B 0 2) (f 0)+zib 2 (B 1 2) (f 1))*(zjj (zjc 0 (f 0))+zjj (zjc 0 (f 1))) +
          (zjj (zib 2 (B 0 2) (f 0))+zjj (zib 2 (B 1 2) (f 1)))*(zjc 0 (f 0)+zjc 0 (f 1))) ^ 2 +
         (zib 2 (B 2 2) (f 2)*zjj (zjc 0 (f 2))+zjj (zib 2 (B 2 2) (f 2))*zjc 0 (f 2)) ^ 2).coeff (2*d)=0:=by
      refine Eq.trans ?_ h4
      rw[hA3z,hC3z]
      simp only[coeff_add,zA,map_zero,mul_zero,zero_mul,add_zero,zero_add]
      abel
    rw[hV2d,hcoeff2d 2 (Or.inr rfl),zero_add] at hre
    exact hre
  clear hV2d hU2d hconj_s hcoeff2d hsplitA hA0_ne_0 hA0e hA1o hboxA hA_poly hB2_poly a0 b0 d hd hAs hBs hsAB_32 hsizes hA3z hA3c hdA hdB le0 m0 le1 m1 le2 m2
  set g:=zhy f
  have hg:zjs g:=zel f hf
  have h12c:=zfc f
  have cg0:(g 0).coeff.support.card=(f 0).coeff.support.card:=h12c.1
  have cg1:(g 1).coeff.support.card=2:=h12c.2.1.trans h2
  have cg2:(g 2).coeff.support.card=(f 1).coeff.support.card:=h12c.2.2.1
  have cg3:(g 3).coeff.support.card=0:=h12c.2.2.2.trans hf3_card
  have hg1_sigx:zhi 0 (B 1 0) (g 1)=1:=by
    have ht:=(zai f hf 1 (by decide)
      (by rw[show Equiv.swap (1:Fin 4) 2 1=2 by decide];omega)).1
    exact ht.trans hsig_y_f2
  have hg1_sigz:zhi 2 (B 1 2) (g 1)=0:=by
    have ht:=(zai f hf 1 (by decide)
      (by rw[show Equiv.swap (1:Fin 4) 2 1=2 by decide];omega)).2.2
    exact ht.trans hsig_z_f2
  have hg1_ne:zjc 0 (g 1)≠0:=fun hz↦by
    have:=zz 0 (B 1 0) cg1 hz
    rw[hg1_sigx] at this;exact one_ne_zero this
  have ⟨hdgA,hdgB⟩:=zj g hg
  have ⟨lg0,mg0⟩:=zo 0 (g 0)
  have ⟨lg1,mg1⟩:=zo 0 (g 1)
  have ⟨lg2,mg2⟩:=zo 0 (g 2)
  have hg3z:g 3=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp cg3))
  have lg3:(zjc 0 (g 3)).coeff.support.card=0:=by rw[hg3z,map_zero];simp
  have hg1_card2:(zjc 0 (g 1)).coeff.support.card=2:=by
    have hpos:0 < (zjc 0 (g 1)).coeff.support.card :=
      card_pos.mpr (support_nonempty_iff.mpr fun h↦hg1_ne (coeff_injective h))
    omega
  have hgsizes:=zb7 (zck g hg) (by omega) (by omega) (by omega)
  rcases hgsizes with ⟨sA1,_⟩|⟨sA3,sB2⟩|⟨sA7,sB2⟩|⟨sA5,sB4⟩|⟨_,sB6⟩
  · omega
  · have h1z:=(za1 g hg (by omega) hg1_card2 sB2 (by omega) (by omega) (by omega) (by omega)).2
    rw[hg1_sigz] at h1z;exact zero_ne_one h1z
  · rcases h01 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · omega
    · exact zdv g hg (cg0.trans a) cg1 (cg2.trans b) cg3 sA7 sB2
    · omega
  · rcases h01 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · omega
    · omega
    · exact zdt g hg (cg0.trans a) cg1 (cg2.trans b) cg3 sA5 sB4
  · rcases h01 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩<;>omega
lemma zgs (x:ZMod 2) : x=0∨x=1:=by revert x;decide
lemma zgj {α β : Type*} [DecidableEq α] [AddCommMonoid β] {a b c : α} (g:α→ β)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    ∑ x ∈ ({a,b,c} : Finset α),g x=g a+g b+g c:=by
  rw[sum_insert (by simp[hab,hac]),sum_pair hbc,add_assoc]
lemma zge {α β : Type*} [DecidableEq α] [AddCommMonoid β] {a b c d e : α} (g:α→ β)
    (h1:a≠b) (h2:a≠c) (h3:a≠d) (h4:a≠e)
    (h5:b≠c) (h6:b≠d) (h7:b≠e)
    (h8:c≠d) (h9:c≠e) (h10:d≠e) :
    ∑ x ∈ ({a,b,c,d,e} : Finset α),g x=g a+g b+g c+g d+g e:=by
  rw[sum_insert (by simp[h1,h2,h3,h4]),sum_insert (by simp[h5,h6,h7]),
    sum_insert (by simp[h8,h9]),sum_pair h10]
  abel
lemma zaf (c:Fin 4) {g : R3} (hg:g.coeff.support.card=2)
    (hsig:zhi 1 (B c 1) g=zhi 2 (B c 2) g) :
    let D:=zib 1 (B c 1) g+zib 2 (B c 2) g
    D=0∨D=zjc 0 g:=by
  intro D
  obtain ⟨p,q,hpq,hset,hgeq⟩:=zc7 hg
  have hmod_eq:∀ j : Fin 3,zib j (B c j) g =
      zS (p 0) (if ((p j - B c j) / 2) % 2=1 then (1:ZMod 2) else 0) +
      zS (q 0) (if ((q j - B c j) / 2) % 2=1 then (1:ZMod 2) else 0):=by
    intro j;dsimp only[zib];rw[Finsupp.sum,hset,sum_pair hpq]
    have hp1:g.coeff p=1:=zx (mem_support_iff.mp (by rw[hset];simp))
    have hq1:g.coeff q=1:=zx (mem_support_iff.mp (by rw[hset];simp))
    rw[hp1,hq1];congr 1<;>split_ifs<;>simp
  set b1p:ZMod 2:=if ((p 1 - B c 1) / 2) % 2=1 then 1 else 0
  set b1q:ZMod 2:=if ((q 1 - B c 1) / 2) % 2=1 then 1 else 0
  set b2p:ZMod 2:=if ((p 2 - B c 2) / 2) % 2=1 then 1 else 0
  set b2q:ZMod 2:=if ((q 2 - B c 2) / 2) % 2=1 then 1 else 0
  have hsig_eq:b1p+b1q=b2p+b2q:=by
    rw[zr,zr,hset,sum_pair hpq,sum_pair hpq] at hsig
    exact hsig
  have hDeq:D=zS (p 0) (b1p+b2p)+zS (q 0) (b1q+b2q):=by
    dsimp only[D];rw[hmod_eq 1,hmod_eq 2]
    change (zS (p 0) b1p+zS (q 0) b1q) +
      (zS (p 0) b2p+zS (q 0) b2q)=_
    trans ((zS (p 0) b1p+zS (p 0) b2p) +
        (zS (q 0) b1q+zS (q 0) b2q))
    · ring
    · rw[←single_add,←single_add]
  have hpeq:b1q+b2q=b1p+b2p:=by
    have hz:∀ a b c d : ZMod 2,a+b=c+d→ b+d=a+c:=by decide
    exact hz b1p b1q b2p b2q hsig_eq
  rw[hpeq] at hDeq
  rcases zgs (b1p+b2p) with h|h
  · left;rw[hDeq,h,zS0,zS0,add_zero]
  · right;rw[hDeq,h,hgeq,map_add]
    change _=mapDomain (zhk 0) (zS p 1) +
      mapDomain (zhk 0) (zS q 1)
    rw[mapDomain_single,mapDomain_single];rfl
lemma zey {R : Type*} [CommRing R] (hsq:∀ u v : R,(u+v) ^ 2=u ^ 2+v ^ 2)
    (A0 A1 A2 A3 cA0 cA1 cA2 cA3 : R)
    (x0 x1 x2 x3 cx0 cx1 cx2 cx3 y0 y1 y2 y3 cy0 cy1 cy2 cy3 U V : R)
    (hy:U+(x0*cA0+cx0*A0+x1*cA1+cx1*A1+x2*cA2+cx2*A2+x3*cA3+cx3*A3) +
      ((x0+x1)*(cA0+cA1)+(cx0+cx1)*(A0+A1)) ^ 2 +
      ((x2+x3)*(cA2+cA3)+(cx2+cx3)*(A2+A3)) ^ 2=0)
    (hz:V+(y0*cA0+cy0*A0+y1*cA1+cy1*A1+y2*cA2+cy2*A2+y3*cA3+cy3*A3) +
      ((y0+y1)*(cA0+cA1)+(cy0+cy1)*(A0+A1)) ^ 2 +
      ((y2+y3)*(cA2+cA3)+(cy2+cy3)*(A2+A3)) ^ 2=0) :
    U+V +
      ((x0+y0)*cA0+(cx0+cy0)*A0+(x1+y1)*cA1+(cx1+cy1)*A1 +
       (x2+y2)*cA2+(cx2+cy2)*A2+(x3+y3)*cA3+(cx3+cy3)*A3) +
      (((x0+y0)+(x1+y1))*(cA0+cA1)+((cx0+cy0)+(cx1+cy1))*(A0+A1)) ^ 2 +
      (((x2+y2)+(x3+y3))*(cA2+cA3)+((cx2+cy2)+(cx3+cy3))*(A2+A3)) ^ 2=0:=by
  have hs1:((x0+y0)+(x1+y1))*(cA0+cA1)+((cx0+cy0)+(cx1+cy1))*(A0+A1) =
      ((x0+x1)*(cA0+cA1)+(cx0+cx1)*(A0+A1)) +
      ((y0+y1)*(cA0+cA1)+(cy0+cy1)*(A0+A1)):=by simp only[add_mul];abel
  have hs2:((x2+y2)+(x3+y3))*(cA2+cA3)+((cx2+cy2)+(cx3+cy3))*(A2+A3) =
      ((x2+x3)*(cA2+cA3)+(cx2+cx3)*(A2+A3)) +
      ((y2+y3)*(cA2+cA3)+(cy2+cy3)*(A2+A3)):=by simp only[add_mul];abel
  have hlin:(x0+y0)*cA0+(cx0+cy0)*A0+(x1+y1)*cA1+(cx1+cy1)*A1 +
      (x2+y2)*cA2+(cx2+cy2)*A2+(x3+y3)*cA3+(cx3+cy3)*A3 =
      (x0*cA0+cx0*A0+x1*cA1+cx1*A1+x2*cA2+cx2*A2+x3*cA3+cx3*A3) +
      (y0*cA0+cy0*A0+y1*cA1+cy1*A1+y2*cA2+cy2*A2+y3*cA3+cy3*A3):=by
    simp only[add_mul];abel
  rw[hs1,hs2,hlin]
  rw[hsq ((x0+x1)*(cA0+cA1)+(cx0+cx1)*(A0+A1))]
  rw[hsq ((x2+x3)*(cA2+cA3)+(cx2+cx3)*(A2+A3))]
  have hadd8:∀ a b c d e f g h : R,a+c+e+g=0→ b+d+f+h=0 →
      a+b+(c+d)+(e+f)+(g+h)=0:=fun a b c d e f g h h1 h2↦by
    have:=congrArg₂ (· + ·) h1 h2;rw[add_zero] at this;rw[←this];abel
  exact hadd8 _ _ _ _ _ _ _ _ hy hz
lemma zcj (f:Fin 4→R3) (hf:zjs f) :
    let A0:=zjc 0 (f 0);let A1:=zjc 0 (f 1)
    let A2:=zjc 0 (f 2);let A3:=zjc 0 (f 3)
    let D0:=zib 1 (B 0 1) (f 0)+zib 2 (B 0 2) (f 0)
    let D1:=zib 1 (B 1 1) (f 1)+zib 2 (B 1 2) (f 1)
    let D2:=zib 1 (B 2 1) (f 2)+zib 2 (B 2 2) (f 2)
    let D3:=zib 1 (B 3 1) (f 3)+zib 2 (B 3 2) (f 3)
    let U:=A0*zjj A2+A1*zjj A3
    let V:=A0*zjj A3+A1*zjj A2
    U*zjj U+V*zjj V +
      (D0*zjj A0+zjj D0*A0+D1*zjj A1+zjj D1*A1 +
       D2*zjj A2+zjj D2*A2+D3*zjj A3+zjj D3*A3) +
      ((D0+D1)*zjj (A0+A1)+zjj (D0+D1)*(A0+A1)) ^ 2 +
      ((D2+D3)*zjj (A2+A3)+zjj (D2+D3)*(A2+A3)) ^ 2=0:=by
  intro A0 A1 A2 A3 D0 D1 D2 D3 U V
  have hy:=zc0 f hf
  have hz:=zdg f hf
  dsimp only at hy hz
  have hsq:∀ u v : R1,(u+v) ^ 2=u ^ 2+v ^ 2:=fun u v↦by rw[pow_two,pow_two,pow_two,zhp]
  have hUU:U*zjj U=(A0*zjj A2+A1*zjj A3)*(A2*zjj A0+A3*zjj A1):=by
    dsimp only[U];rw[map_add,map_mul,map_mul,zf1,zf1];ring
  have hVV:V*zjj V=(A0*zjj A3+A1*zjj A2)*(A3*zjj A0+A2*zjj A1):=by
    dsimp only[V];rw[map_add,map_mul,map_mul,zf1,zf1];ring
  rw[hUU,hVV]
  dsimp only[D0,D1,D2,D3]
  simp only[map_add]
  exact zey hsq A0 A1 A2 A3 (zjj A0) (zjj A1) (zjj A2) (zjj A3)
    (zib 1 (B 0 1) (f 0)) (zib 1 (B 1 1) (f 1)) (zib 1 (B 2 1) (f 2)) (zib 1 (B 3 1) (f 3))
    (zjj (zib 1 (B 0 1) (f 0))) (zjj (zib 1 (B 1 1) (f 1))) (zjj (zib 1 (B 2 1) (f 2))) (zjj (zib 1 (B 3 1) (f 3)))
    (zib 2 (B 0 2) (f 0)) (zib 2 (B 1 2) (f 1)) (zib 2 (B 2 2) (f 2)) (zib 2 (B 3 2) (f 3))
    (zjj (zib 2 (B 0 2) (f 0))) (zjj (zib 2 (B 1 2) (f 1))) (zjj (zib 2 (B 2 2) (f 2))) (zjj (zib 2 (B 3 2) (f 3)))
    ((A0*zjj A2+A1*zjj A3)*(A2*zjj A0+A3*zjj A1))
    ((A0*zjj A3+A1*zjj A2)*(A3*zjj A0+A2*zjj A1))
    hy hz
lemma zcq (d:ℤ) (hd:d≠0) (l:List ℤ) :
    (zhl d l).coeff.support.card=(l.dedup.filter fun q↦zhb q l).length:=by
  have hsub:(zhl d l).coeff.support=((l.dedup.filter fun q↦zhb q l).map fun q↦d*q).toFinset:=by
    ext x;rw[List.mem_toFinset,mem_map,mem_support_iff]
    constructor
    · intro hx
      have hex:∃ q ∈ l,x=d*q:=by
        clear * - hx
        induction l with
        | nil => simp[zhl] at hx
        | cons a tl ih =>
          have hstep:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
          rw[hstep,coeff_add,zA] at hx
          by_cases ha : (zS (d*a) (1:ZMod 2)).coeff x=0
          · rw[ha,zero_add] at hx
            obtain ⟨q,hq,rfl⟩:=ih hx
            exact ⟨q,List.mem_cons_of_mem _ hq,rfl⟩
          · rw[coeff_single,single_apply] at ha
            split_ifs at ha with heq
            · exact ⟨a,List.mem_cons_self ..,heq.symm⟩
            · exact (ha rfl).elim
      obtain ⟨q,hq,rfl⟩:=hex
      rw[zdn d hd l q] at hx
      refine ⟨q,List.mem_filter.mpr ⟨List.mem_dedup.mpr hq,?_⟩,rfl⟩
      cases h : zhb q l
      · rw[h] at hx;simp at hx
      · rfl
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨_,hodd⟩:=List.mem_filter.mp hq
      rw[zdn d hd l q,hodd];decide
  rw[hsub,List.toFinset_card_of_nodup]
  · rw[List.length_map]
  · exact ((List.nodup_dedup l).filter _).map fun a b h↦mul_left_cancel₀ hd h
lemma zbx (s:ℤ) (P:R1) :
    (zS s (1:ZMod 2)*P).coeff.support.card=P.coeff.support.card:=by
  have heq:zS s (1:ZMod 2)*P=mapDomain (fun z : ℤ↦z+s) P:=by
    induction P using induction_linear with
    | zero => simp
    | add a b ha hb => rw[mul_add,mapDomain_add,ha,hb]
    | single a r => rw[mapDomain_single,single_mul_single,one_mul,add_comm]
  rw[heq];exact zh (add_left_injective s) P
lemma zcx (t:ℤ) :
    zjj (zS t (1:ZMod 2))=zS (-t) 1:=by
  change mapDomain zhj (zS t 1)=_
  rw[mapDomain_single];rfl
lemma zbi (f:Fin 4→R3) (hf:zjs f)
    (c0:(zjc 0 (f 0)).coeff.support.card=3)
    (_c1:(zjc 0 (f 1)).coeff.support.card=2)
    (c2:(zjc 0 (f 2)).coeff.support.card=2)
    (c3:(zjc 0 (f 3)).coeff.support.card=2)
    (a0 b0 u v : ℤ) (hu:0 < u) (hv:0 < v)
    (hAs:(zjc 0 (f 0)+zjc 0 (f 1)).coeff.support={a0,a0+v,a0+v+u,a0+v+2*u,a0+2*v+2*u})
    (hBs:(zjc 0 (f 2)+zjc 0 (f 3)).coeff.support={b0,b0+v,b0+v+2*u,b0+2*v+2*u}) :
    v % 2=1 ∧
    ((u % 2=1∧a0 % 2=0 ∧
      zjc 0 (f 0)=zS a0 1+zS (a0+v+u) 1+zS (a0+2*v+2*u) 1 ∧
      zjc 0 (f 1)=zS (a0+v) 1+zS (a0+v+2*u) 1) ∨
     (u % 2=0∧a0 % 2=1 ∧
      zjc 0 (f 0)=zS (a0+v) 1+zS (a0+v+u) 1+zS (a0+v+2*u) 1 ∧
      zjc 0 (f 1)=zS a0 1+zS (a0+2*v+2*u) 1)) ∧
    ((b0 % 2=0 ∧
      zjc 0 (f 2)=zS b0 1+zS (b0+2*v+2*u) 1 ∧
      zjc 0 (f 3)=zS (b0+v) 1+zS (b0+v+2*u) 1) ∨
     (b0 % 2=1 ∧
      zjc 0 (f 2)=zS (b0+v) 1+zS (b0+v+2*u) 1 ∧
      zjc 0 (f 3)=zS b0 1+zS (b0+2*v+2*u) 1)):=by
  have hA0e:=zeb f hf;have hA1o:=zfm f hf
  have hB2e:=zew f hf;have hB3o:=zfq f hf
  have hmemA:∀ x ∈ (zjc 0 (f 0)+zjc 0 (f 1)).coeff.support,
      x ∈ (zjc 0 (f 0)).coeff.support∨x ∈ (zjc 0 (f 1)).coeff.support :=
    fun x hx↦mem_union.mp (support_add hx)
  have hmemB:∀ x ∈ (zjc 0 (f 2)+zjc 0 (f 3)).coeff.support,
      x ∈ (zjc 0 (f 2)).coeff.support∨x ∈ (zjc 0 (f 3)).coeff.support :=
    fun x hx↦mem_union.mp (support_add hx)
  have hv_odd:v % 2=1:=by
    rcases emod_two_eq_zero_or_one v with hve|hvo
    · exfalso
      obtain ⟨x2,hx2⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 2)).coeff.support.card)
      obtain ⟨x3,hx3⟩:=card_pos.mp (by omega : 0 < (zjc 0 (f 3)).coeff.support.card)
      have h2B:=zcf f hf hx2;have h3B:=zbg f hf hx3
      rw[hBs] at h2B h3B;simp only[mem_insert,mem_singleton] at h2B h3B
      have e2:=hB2e x2 hx2;have o3:=hB3o x3 hx3
      rcases h2B with rfl|rfl|rfl|rfl<;>rcases h3B with rfl|rfl|rfl|rfl<;>omega
    · exact hvo
  have hpoly2:∀ (g:R1) (p q : ℤ),p≠q→ g.coeff.support={p,q} →
      g=zS p 1+zS q 1:=by
    intro g p q hpq hs;rw[zcv g,hs,sum_pair hpq]
  have hpoly3:∀ (g:R1) (p q r : ℤ),p≠q→ p≠r→ q≠r→ g.coeff.support={p,q,r} →
      g=zS p 1+zS q 1+zS r 1:=by
    intro g p q r h1 h2 h3 hs
    rw[zcv g,hs,sum_insert (by simp[h1,h2]),sum_pair h3,add_assoc]
  refine ⟨hv_odd,?_,?_⟩
  · rcases emod_two_eq_zero_or_one u with hu0|hu1<;>rcases emod_two_eq_zero_or_one a0 with ha0|ha1
    ·
      exfalso
      have hsub:(zjc 0 (f 0)).coeff.support ⊆ {a0,a0+2*v+2*u}:=by
        intro x hx;have hxA:=zce f hf hx;rw[hAs] at hxA
        simp only[mem_insert,mem_singleton] at hxA ⊢
        have he:=hA0e x hx;rcases hxA with rfl|rfl|rfl|rfl|rfl<;>first|exact Or.inl rfl|exact Or.inr rfl|omega
      have:=card_le_card hsub;have:=card_pair (show a0≠a0+2*v+2*u by omega);omega
    · right
      refine ⟨hu0,ha1,hpoly3 _ _ _ _ (by omega) (by omega) (by omega) ?_,hpoly2 _ _ _ (by omega) ?_⟩
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxA:=zce f hf hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have he:=hA0e x hx;rcases hxA with rfl|rfl|rfl|rfl|rfl <;>
            first|exact Or.inl rfl|exact Or.inr (Or.inl rfl)|exact Or.inr (Or.inr rfl)|omega
        · rintro (rfl|rfl|rfl) <;>
            exact (hmemA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxA:=zbj f hf hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have ho:=hA1o x hx;rcases hxA with rfl|rfl|rfl|rfl|rfl <;>
            first|exact Or.inl rfl|exact Or.inr rfl|omega
        · rintro (rfl|rfl) <;>
            exact (hmemA _ (by rw[hAs];simp)).resolve_left fun h↦by have:=hA0e _ h;omega
    · left
      refine ⟨hu1,ha0,hpoly3 _ _ _ _ (by omega) (by omega) (by omega) ?_,hpoly2 _ _ _ (by omega) ?_⟩
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxA:=zce f hf hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have he:=hA0e x hx;rcases hxA with rfl|rfl|rfl|rfl|rfl <;>
            first|exact Or.inl rfl|exact Or.inr (Or.inl rfl)|exact Or.inr (Or.inr rfl)|omega
        · rintro (rfl|rfl|rfl) <;>
            exact (hmemA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxA:=zbj f hf hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have ho:=hA1o x hx;rcases hxA with rfl|rfl|rfl|rfl|rfl <;>
            first|exact Or.inl rfl|exact Or.inr rfl|omega
        · rintro (rfl|rfl) <;>
            exact (hmemA _ (by rw[hAs];simp)).resolve_left fun h↦by have:=hA0e _ h;omega
    ·
      exfalso
      have hsub:(zjc 0 (f 0)).coeff.support ⊆ {a0+v,a0+v+2*u}:=by
        intro x hx;have hxA:=zce f hf hx;rw[hAs] at hxA
        simp only[mem_insert,mem_singleton] at hxA ⊢
        have he:=hA0e x hx;rcases hxA with rfl|rfl|rfl|rfl|rfl<;>first|exact Or.inl rfl|exact Or.inr rfl|omega
      have:=card_le_card hsub;have:=card_pair (show a0+v≠a0+v+2*u by omega);omega
  · rcases emod_two_eq_zero_or_one b0 with hb0|hb1
    · left
      refine ⟨hb0,hpoly2 _ _ _ (by omega) ?_,hpoly2 _ _ _ (by omega) ?_⟩
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxB:=zcf f hf hx;rw[hBs] at hxB
          simp only[mem_insert,mem_singleton] at hxB
          have he:=hB2e x hx;rcases hxB with rfl|rfl|rfl|rfl<;>first|exact Or.inl rfl|exact Or.inr rfl|omega
        · rintro (rfl|rfl)<;>exact (hmemB _ (by rw[hBs];simp)).resolve_right fun h↦by have:=hB3o _ h;omega
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxB:=zbg f hf hx;rw[hBs] at hxB
          simp only[mem_insert,mem_singleton] at hxB
          have ho:=hB3o x hx;rcases hxB with rfl|rfl|rfl|rfl<;>first|exact Or.inl rfl|exact Or.inr rfl|omega
        · rintro (rfl|rfl)<;>exact (hmemB _ (by rw[hBs];simp)).resolve_left fun h↦by have:=hB2e _ h;omega
    · right
      refine ⟨hb1,hpoly2 _ _ _ (by omega) ?_,hpoly2 _ _ _ (by omega) ?_⟩
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxB:=zcf f hf hx;rw[hBs] at hxB
          simp only[mem_insert,mem_singleton] at hxB
          have he:=hB2e x hx;rcases hxB with rfl|rfl|rfl|rfl<;>first|exact Or.inl rfl|exact Or.inr rfl|omega
        · rintro (rfl|rfl)<;>exact (hmemB _ (by rw[hBs];simp)).resolve_right fun h↦by have:=hB3o _ h;omega
      · ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxB:=zbg f hf hx;rw[hBs] at hxB
          simp only[mem_insert,mem_singleton] at hxB
          have ho:=hB3o x hx;rcases hxB with rfl|rfl|rfl|rfl<;>first|exact Or.inl rfl|exact Or.inr rfl|omega
        · rintro (rfl|rfl)<;>exact (hmemB _ (by rw[hBs];simp)).resolve_left fun h↦by have:=hB2e _ h;omega
lemma zy (a0 b0 u v : ℤ) (hu:0 < u) (hv:0 < v) :
    let P0:=zS a0 (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+2*v+2*u) 1
    let P1:=zS (a0+v) (1:ZMod 2)+zS (a0+v+2*u) 1
    let Q0:=zS (a0+v) (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+v+2*u) 1
    let Q1:=zS a0 (1:ZMod 2)+zS (a0+2*v+2*u) 1
    let B2:=zS b0 (1:ZMod 2)+zS (b0+2*v+2*u) 1
    let B3:=zS (b0+v) (1:ZMod 2)+zS (b0+v+2*u) 1
    ((P0*zjj B2+P1*zjj B3).coeff.support.card.choose 2 : ZMod 2)=1 ∧
    ((Q0*zjj B2+Q1*zjj B3).coeff.support.card.choose 2 : ZMod 2)=1:=by
  intro P0 P1 Q0 Q1 B2 B3
  set s:=a0 - b0
  constructor
  ·
    have hU:P0*zjj B2+P1*zjj B3 =
        zS (s - 2*v - 2*u) 1+zS (s - v - u) 1 +
        zS (s+v+u) 1+zS (s+2*v+2*u) 1 +
        (zS (s - 2*u) 1+zS (s+2*u) 1):=by
      dsimp only[P0,P1,B2,B3];simp only[map_add,zcx]
      have hexp :
          (zS a0 (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+2*v+2*u) 1) *
            (zS (-b0) 1+zS (-(b0+2*v+2*u)) 1) +
          (zS (a0+v) 1+zS (a0+v+2*u) 1) *
            (zS (-(b0+v)) 1+zS (-(b0+v+2*u)) 1) =
          (zS a0 1*zS (-(b0+2*v+2*u)) 1 +
           zS (a0+v+u) 1*zS (-(b0+2*v+2*u)) 1 +
           zS (a0+v+u) 1*zS (-b0) 1 +
           zS (a0+2*v+2*u) 1*zS (-b0) 1) +
          (zS (a0+v) 1*zS (-(b0+v+2*u)) 1 +
           zS (a0+v+2*u) 1*zS (-(b0+v)) 1) +
          (zS a0 1*zS (-b0) 1 +
           zS (a0+2*v+2*u) 1*zS (-(b0+2*v+2*u)) 1) +
          (zS (a0+v) 1*zS (-(b0+v)) 1 +
           zS (a0+v+2*u) 1*zS (-(b0+v+2*u)) 1):=by ring
      rw[hexp];simp only[single_mul_single,mul_one]
      rw[show a0+-(b0+2*v+2*u)=s - 2*v - 2*u by omega,
        show a0+v+u+-(b0+2*v+2*u)=s - v - u by omega,
        show a0+v+u+-b0=s+v+u by omega,
        show a0+2*v+2*u+-b0=s+2*v+2*u by omega,
        show a0+v+-(b0+v+2*u)=s - 2*u by omega,
        show a0+v+2*u+-(b0+v)=s+2*u by omega,
        show a0+-b0=s by omega,show a0+2*v+2*u+-(b0+2*v+2*u)=s by omega,
        show a0+v+-(b0+v)=s by omega,show a0+v+2*u+-(b0+v+2*u)=s by omega,
        zgf,add_zero,add_zero]
    rw[hU]
    by_cases huv : u=v
    · subst huv
      have hsimp :
          zS (s - 2*u - 2*u) (1:ZMod 2)+zS (s - u - u) 1 +
          zS (s+u+u) 1+zS (s+2*u+2*u) 1 +
          (zS (s - 2*u) 1+zS (s+2*u) 1) =
          zS (s - 4*u) 1+zS (s+4*u) 1:=by
        rw[show s - 2*u - 2*u=s - 4*u by omega,show s - u - u=s - 2*u by omega,
          show s+u+u=s+2*u by omega,show s+2*u+2*u=s+4*u by omega]
        trans ((zS (s - 4*u) (1:ZMod 2)+zS (s+4*u) 1) +
            (zS (s - 2*u) 1+zS (s - 2*u) 1) +
            (zS (s+2*u) 1+zS (s+2*u) 1))
        · ring
        · simp[zgf]
      rw[hsimp]
      have hsupp:(zS (s - 4*u) (1:ZMod 2)+zS (s+4*u) 1).coeff.support =
          {s - 4*u,s+4*u}:=by
        ext z;rw[mem_support_iff,coeff_add,zA,
          coeff_single,coeff_single,single_apply,single_apply,
          mem_insert,mem_singleton]
        by_cases h1 : s - 4*u=z
        · subst h1;simp[show s+4*u≠s - 4*u by omega]
        · by_cases h2 : s+4*u=z
          · subst h2;simp[h1]
          · simp[h1,h2,Ne.symm h1,Ne.symm h2]
      rw[hsupp,card_pair (by omega)];decide
    · have hsupp:(zS (s - 2*v - 2*u) (1:ZMod 2)+zS (s - v - u) 1 +
          zS (s+v+u) 1+zS (s+2*v+2*u) 1 +
          (zS (s - 2*u) 1+zS (s+2*u) 1)).coeff.support =
          {s - 2*v - 2*u,s - v - u,s+v+u,s+2*v+2*u,s - 2*u,s+2*u}:=by
        ext z;rw[mem_support_iff]
        simp only[coeff_add,zA,coeff_single,single_apply,
          mem_insert,mem_singleton]
        by_cases h1 : s - 2*v - 2*u=z
        · subst h1;simp[show s - v - u≠s - 2*v - 2*u by omega,show s+v+u≠s - 2*v - 2*u by omega,
            show s+2*v+2*u≠s - 2*v - 2*u by omega,show s - 2*u≠s - 2*v - 2*u by omega,
            show s+2*u≠s - 2*v - 2*u by omega]
        · by_cases h2 : s - v - u=z
          · subst h2;simp[h1,show s+v+u≠s - v - u by omega,show s+2*v+2*u≠s - v - u by omega,
              show s - 2*u≠s - v - u by omega,show s+2*u≠s - v - u by omega]
          · by_cases h3 : s+v+u=z
            · subst h3;simp[h1,h2,show s+2*v+2*u≠s+v+u by omega,show s - 2*u≠s+v+u by omega,
                show s+2*u≠s+v+u by omega]
            · by_cases h4 : s+2*v+2*u=z
              · subst h4;simp[h1,h2,h3,show s - 2*u≠s+2*v+2*u by omega,show s+2*u≠s+2*v+2*u by omega]
              · by_cases h5 : s - 2*u=z
                · subst h5;simp[h1,h2,h3,h4,show s+2*u≠s - 2*u by omega]
                · by_cases h6 : s+2*u=z
                  · subst h6;simp[h1,h2,h3,h4,h5]
                  · simp[h1,h2,h3,h4,h5,h6,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h6]
      rw[hsupp,card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
        card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
        card_pair (by omega)]
      decide
  ·
    have hU:Q0*zjj B2+Q1*zjj B3 =
        zS (s - v - u) 1+zS (s+v+u) 1:=by
      dsimp only[Q0,Q1,B2,B3];simp only[map_add,zcx]
      have hexp :
          (zS (a0+v) (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+v+2*u) 1) *
            (zS (-b0) 1+zS (-(b0+2*v+2*u)) 1) +
          (zS a0 1+zS (a0+2*v+2*u) 1) *
            (zS (-(b0+v)) 1+zS (-(b0+v+2*u)) 1) =
          (zS (a0+v+u) 1*zS (-(b0+2*v+2*u)) 1 +
           zS (a0+v+u) 1*zS (-b0) 1) +
          (zS (a0+v) 1*zS (-b0) 1 +
           zS (a0+2*v+2*u) 1*zS (-(b0+v+2*u)) 1) +
          (zS (a0+v+2*u) 1*zS (-b0) 1 +
           zS (a0+2*v+2*u) 1*zS (-(b0+v)) 1) +
          (zS (a0+v) 1*zS (-(b0+2*v+2*u)) 1 +
           zS a0 1*zS (-(b0+v+2*u)) 1) +
          (zS (a0+v+2*u) 1*zS (-(b0+2*v+2*u)) 1 +
           zS a0 1*zS (-(b0+v)) 1):=by ring
      rw[hexp];simp only[single_mul_single,mul_one]
      rw[show a0+v+u+-(b0+2*v+2*u)=s - v - u by omega,
        show a0+v+u+-b0=s+v+u by omega,
        show a0+v+-b0=s+v by omega,show a0+2*v+2*u+-(b0+v+2*u)=s+v by omega,
        show a0+v+2*u+-b0=s+v+2*u by omega,show a0+2*v+2*u+-(b0+v)=s+v+2*u by omega,
        show a0+v+-(b0+2*v+2*u)=s - v - 2*u by omega,show a0+-(b0+v+2*u)=s - v - 2*u by omega,
        show a0+v+2*u+-(b0+2*v+2*u)=s - v by omega,show a0+-(b0+v)=s - v by omega]
      simp[zgf]
    rw[hU]
    have hsupp:(zS (s - v - u) (1:ZMod 2)+zS (s+v+u) 1).coeff.support =
        {s - v - u,s+v+u}:=by
      ext z;rw[mem_support_iff,coeff_add,zA,
        coeff_single,coeff_single,single_apply,single_apply,
        mem_insert,mem_singleton]
      by_cases h1 : s - v - u=z
      · subst h1;simp[show s+v+u≠s - v - u by omega]
      · by_cases h2 : s+v+u=z
        · subst h2;simp[h1]
        · simp[h1,h2,Ne.symm h1,Ne.symm h2]
    rw[hsupp,card_pair (by omega)];decide
lemma zbk (g:Fin 4→R3) (hg:zjs g)
    (h0:(g 0).coeff.support.card=1∨(g 0).coeff.support.card=3)
    (h1:(g 1).coeff.support.card=2)
    (h2:(g 2).coeff.support.card=2)
    (h3:(g 3).coeff.support.card=2) :
    zhi 0 (B 1 0) (g 1)=zhi 1 (B 1 1) (g 1) ∧
    zhi 1 (B 1 1) (g 1)=zhi 2 (B 1 2) (g 1):=by
  have hg0o:(g 0).coeff.support.card % 2=1:=by rcases h0 with h|h<;>omega
  have hyz:=zc4 g hg hg0o (by omega) (by omega) (by omega)
  refine ⟨?_,hyz⟩
  have hyU:=z5 g hg hg0o (by omega) (by omega) (by omega)
  have hUV:=za4 g hg (by omega)
  dsimp only at hyU hUV
  rw[hyU]
  have ⟨hdA,hdB⟩:=zj g hg
  have ⟨le0,m0⟩:=zo 0 (g 0)
  have ⟨le1,m1⟩:=zo 0 (g 1)
  have ⟨le2,m2⟩:=zo 0 (g 2)
  have ⟨le3,m3⟩:=zo 0 (g 3)
  have hsizes:=zb7 (zck g hg) (by omega) (by omega) (by rcases h0 with h|h<;>omega)
  rcases hsizes with ⟨sA1,sB0⟩|⟨sA3,sB2⟩|⟨sA7,_⟩|⟨sA5,sB4⟩|⟨_,sB6⟩
  ·
    have hA1z:zjc 0 (g 1)=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp (by omega)))
    have hB2z:zjc 0 (g 2)=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp (by omega)))
    have hB3z:zjc 0 (g 3)=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp (by omega)))
    rw[zz 0 (B 1 0) h1 hA1z,hB2z,hB3z,map_zero,mul_zero,mul_zero,add_zero];simp
  ·
    by_cases hA1c : (zjc 0 (g 1)).coeff.support.card=0
    · have hA1z:zjc 0 (g 1)=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp hA1c))
      rw[zz 0 (B 1 0) h1 hA1z]
      obtain ⟨_,b0,d,hd,_,hBs⟩:=zgn (zck g hg) sA3 sB2
      have hB2e:=zew g hg;have hB3o:=zfq g hg
      have hB_same:zjc 0 (g 2)=0∨zjc 0 (g 3)=0:=by
        by_contra hboth;push Not at hboth
        obtain ⟨x2,hx2⟩:=card_pos.mp (card_pos.mpr (support_nonempty_iff.mpr fun h↦hboth.1 (coeff_injective h)))
        obtain ⟨x3,hx3⟩:=card_pos.mp (card_pos.mpr (support_nonempty_iff.mpr fun h↦hboth.2 (coeff_injective h)))
        have h2B:=zcf g hg hx2;have h3B:=zbg g hg hx3
        rw[hBs] at h2B h3B;simp only[mem_insert,mem_singleton] at h2B h3B
        have e2:=hB2e x2 hx2;have o3:=hB3o x3 hx3
        rcases h2B with rfl|rfl<;>rcases h3B with rfl|rfl<;>omega
      rcases hB_same with h2z|h3z
      · rw[hA1z,h2z,map_zero,mul_zero,zero_mul,add_zero];simp
      · rw[hUV,hA1z,h3z,map_zero,mul_zero,zero_mul,add_zero];simp
    · have hA01:(zjc 0 (g 0)).coeff.support.card=1:=by omega
      have hA12:(zjc 0 (g 1)).coeff.support.card=2:=by omega
      have h1y:=(za1 g hg hA01 hA12 sB2 hg0o (by omega) (by omega) (by omega)).1
      rw[hyU] at h1y;rw[h1y]
      obtain ⟨a0,_,d,hd,hAs,_⟩:=zgn (zck g hg) sA3 sB2
      have hA0e:=zeb g hg;have hA1o:=zfm g hg
      have hda:a0 % 2=1∧d % 2=1:=by
        have hsubA:∀ x ∈ (zjc 0 (g 0)+zjc 0 (g 1)).coeff.support,
            x ∈ (zjc 0 (g 0)).coeff.support∨x ∈ (zjc 0 (g 1)).coeff.support :=
          fun x hx↦mem_union.mp (support_add hx)
        have huniq:∀ x y : ℤ,x ∈ (zjc 0 (g 0)).coeff.support→ y ∈ (zjc 0 (g 0)).coeff.support→ x=y:=by
          intro x y hx hy;obtain ⟨z,hz⟩:=card_eq_one.mp hA01;rw[hz,mem_singleton] at hx hy;exact hx.trans hy.symm
        rcases hsubA a0 (by rw[hAs];simp) with h1'|h1'
        · have h2':a0+2*d ∈ (zjc 0 (g 0)).coeff.support :=
            (hsubA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA0e _ h1';have:=hA1o _ h;omega
          have:=huniq _ _ h1' h2';omega
        · have ho:=hA1o a0 h1'
          rcases hsubA (a0+d) (by rw[hAs];simp) with h2'|h2'
          · have he:=hA0e _ h2';omega
          · have ho2:=hA1o _ h2'
            obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (g 0)).coeff.support.card)
            have hxA:=zce g hg hx0;rw[hAs] at hxA
            simp only[mem_insert,mem_singleton] at hxA
            have he0:=hA0e x0 hx0;rcases hxA with rfl|rfl|rfl<;>omega
      have hA1s:(zjc 0 (g 1)).coeff.support={a0,a0+2*d}:=by
        ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxA:=zbj g hg hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have ho:=hA1o x hx;rcases hxA with rfl|rfl|rfl<;>[exact Or.inl rfl;omega;exact Or.inr rfl]
        · rintro (rfl|rfl) <;>
            exact (mem_union.mp (support_add
              (show _ ∈ (zjc 0 (g 0)+zjc 0 (g 1)).coeff.support by rw[hAs];simp))).resolve_left
              fun h↦by have:=hA0e _ h;omega
      rw[z6 0 (B 1 0) (zez 1 0) h1 (fun x hx↦hg.1 1 x hx 0) hA1s (by omega)]
      rw[if_neg (by omega)]
  · rcases h0 with h|h<;>omega
  ·
    have hg03:(g 0).coeff.support.card=3:=by rcases h0 with h|h<;>omega
    have c0:(zjc 0 (g 0)).coeff.support.card=3:=by omega
    have c1:(zjc 0 (g 1)).coeff.support.card=2:=by omega
    have c2:(zjc 0 (g 2)).coeff.support.card=2:=by omega
    have c3:(zjc 0 (g 3)).coeff.support.card=2:=by omega
    rcases zgg (zck g hg) sA5 sB4 with
      ⟨r,hr,a0,b0,d,hd,hAs,hBs⟩|⟨a0,b0,u,v,hu,hv,hAs,hBs⟩
    ·
      have hsurv:=zeq g hg 5 3 2 2 2 zi0 zfv zch (by omega) (by omega)
        c0 c1 c2 c3 (fun c↦by fin_cases c<;>first|exact c0.trans hg03.symm|exact c1.trans h1.symm|exact c2.trans h2.symm|exact c3.trans h3.symm)
        r hr a0 b0 d hd (zg0 r hr) hAs hBs ze2
      have hd0:d≠0:=by omega
      have hA0e:=zeb g hg;have hA1o:=zfm g hg
      have hB2e:=zew g hg;have hB3o:=zfq g hg
      have hd_odd:d % 2=1:=by
        obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (g 0)).coeff.support.card)
        obtain ⟨x1,hx1⟩:=card_pos.mp (by omega : 0 < (zjc 0 (g 1)).coeff.support.card)
        obtain ⟨z0,_,rfl⟩:=mem_map.mp ((hAs x0).mp (zce g hg hx0))
        obtain ⟨z1,_,rfl⟩:=mem_map.mp ((hAs x1).mp (zbj g hg hx1))
        have e0:=hA0e _ hx0;have o1:=hA1o _ hx1
        rcases emod_two_eq_zero_or_one d with hde|hdo
        · have m0':(d*z0) % 2=0:=by rw[Int.mul_emod,hde];simp
          have m1':(d*z1) % 2=0:=by rw[Int.mul_emod,hde];simp
          omega
        · exact hdo
      have hmul_odd:∀ z : ℤ,(d*z) % 2=z % 2:=fun z↦by rw[Int.mul_emod,hd_odd,one_mul,Int.emod_emod]
      set prof:=zhz 5 r (a0 % 2) (b0 % 2)
      set S0:=prof.1;set S1:=prof.2.1;set S2:=prof.2.2.1;set S3:=prof.2.2.2
      have hps_nd:∀ (acc:ℤ) (xs:List ℤ),(∀ z ∈ xs,0 < z)→(zh4 acc xs).Nodup:=by
        intro acc xs hxs
        have hst:∀ (ac:ℤ) (l:List ℤ),(∀ z ∈ l,0 < z)→(zh4 ac l).Pairwise (· < ·):=by
          intro ac l;induction l generalizing ac with
          | nil => intro _;simp[zh4]
          | cons a tl ih =>
            intro hl
            have ha:=hl a (List.mem_cons_self ..)
            have hge:∀ ac' (ys:List ℤ),(∀ z ∈ ys,0 < z)→∀ y ∈ zh4 ac' ys,ac'≤ y:=by
              intro ac' ys;induction ys generalizing ac' with
              | nil => intro _ y hy;simp[zh4] at hy;omega
              | cons b bs ihb =>
                intro hys y hy;simp only[zh4,mem_cons] at hy
                rcases hy with rfl|hy'
                · exact le_rfl
                · have:=ihb (ac'+b) (fun z hz↦hys z (List.mem_cons_of_mem _ hz)) y hy'
                  have:=hys b (List.mem_cons_self ..);omega
            simp only[zh4,List.pairwise_cons]
            exact ⟨fun y hy↦by have:=hge (ac+a) tl (fun z hz↦hl z (List.mem_cons_of_mem _ hz)) y hy;omega,
              ih (ac+a) (fun z hz↦hl z (List.mem_cons_of_mem _ hz))⟩
        exact (hst acc xs hxs).imp ne_of_lt
      have hndA:=hps_nd 0 (List.take 4 (zh8 r)) fun z hz↦zg0 r hr z (List.mem_of_mem_take hz)
      have hndB:=hps_nd 0 (List.drop 4 (zh8 r)) fun z hz↦zg0 r hr z (List.mem_of_mem_drop hz)
      have hmatch:∀ (P:R1) (s:ℤ) (S:List ℤ),S.Nodup →
          (∀ x : ℤ,x ∈ P.coeff.support↔x ∈ S.map (fun z↦s+d*z)) →
          P=zS s 1*zhl d S:=by
        intro P s S hndS hiff;apply coeff_injective;ext x
        have hrhs:∀ (L:List ℤ),L.Nodup →
            (zS s 1*zhl d L).coeff x =
            if ∃ z ∈ L,x=s+d*z then 1 else 0:=by
          intro L hndL;induction L with
          | nil => simp[zhl]
          | cons a tl ih =>
            obtain ⟨ha_not,htl⟩:=List.nodup_cons.mp hndL
            have hstep:zhl d (a :: tl)=zS (d*a) 1+zhl d tl:=rfl
            rw[hstep,mul_add,coeff_add,zA,ih htl,
              single_mul_single,mul_one,coeff_single,single_apply]
            by_cases hxa : s+d*a=x
            · have hno:¬∃ z ∈ tl,x=s+d*z:=by
                rintro ⟨z,hz,hxz⟩;apply ha_not;have : a=z:=mul_left_cancel₀ hd0 (by omega);rwa [this]
              rw[if_pos hxa,if_neg hno,add_zero,if_pos ⟨a,List.mem_cons_self ..,hxa.symm⟩]
            · rw[if_neg hxa,zero_add]
              have h1':(∃ z ∈ a :: tl,x=s+d*z)↔(∃ z ∈ tl,x=s+d*z):=by
                constructor
                · rintro ⟨z,hz,hxz⟩;rcases mem_cons.mp hz with rfl|hz'
                  · exact (hxa hxz.symm).elim
                  · exact ⟨z,hz',hxz⟩
                · rintro ⟨z,hz,hxz⟩;exact ⟨z,List.mem_cons_of_mem _ hz,hxz⟩
              simp only[h1']
        rw[hrhs S hndS]
        by_cases hPx : P.coeff x=0
        · rw[hPx,if_neg];rintro ⟨z,hz,rfl⟩
          exact mem_support_iff.mp ((hiff _).mpr (mem_map.mpr ⟨z,hz,rfl⟩)) hPx
        · rw[zx hPx,if_pos]
          obtain ⟨z,hz,hxz⟩:=mem_map.mp ((hiff x).mp (mem_support_iff.mpr hPx))
          exact ⟨z,hz,hxz.symm⟩
      have hP0:zjc 0 (g 0)=zS a0 1*zhl d S0 :=
        hmatch _ _ _ (by dsimp only[S0,prof,zhz];exact hndA.filter _) fun x↦by
          constructor
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hAs x).mp (zce g hg hx))
            have:=hA0e _ hx;have:=hmul_odd z
            exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
            obtain ⟨hzA,hzpar⟩:=List.mem_filter.mp hz;simp only[beq_iff_eq] at hzpar;have:=hmul_odd z
            exact (mem_union.mp (support_add ((hAs _).mpr (mem_map.mpr ⟨z,hzA,rfl⟩)))).resolve_right
              fun h↦by have:=hA1o _ h;omega
      have hP1:zjc 0 (g 1)=zS a0 1*zhl d S1 :=
        hmatch _ _ _ (by dsimp only[S1,prof,zhz];exact hndA.filter _) fun x↦by
          constructor
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hAs x).mp (zbj g hg hx))
            have:=hA1o _ hx;have:=hmul_odd z
            exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
            obtain ⟨hzA,hzpar⟩:=List.mem_filter.mp hz;simp only[bne_iff_ne,ne_eq] at hzpar;have:=hmul_odd z
            exact (mem_union.mp (support_add ((hAs _).mpr (mem_map.mpr ⟨z,hzA,rfl⟩)))).resolve_left
              fun h↦by have:=hA0e _ h;omega
      have hP2:zjc 0 (g 2)=zS b0 1*zhl d S2 :=
        hmatch _ _ _ (by dsimp only[S2,prof,zhz];exact hndB.filter _) fun x↦by
          constructor
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hBs x).mp (zcf g hg hx))
            have:=hB2e _ hx;have:=hmul_odd z
            exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
            obtain ⟨hzB,hzpar⟩:=List.mem_filter.mp hz;simp only[beq_iff_eq] at hzpar;have:=hmul_odd z
            exact (mem_union.mp (support_add ((hBs _).mpr (mem_map.mpr ⟨z,hzB,rfl⟩)))).resolve_right
              fun h↦by have:=hB3o _ h;omega
      have hP3:zjc 0 (g 3)=zS b0 1*zhl d S3 :=
        hmatch _ _ _ (by dsimp only[S3,prof,zhz];exact hndB.filter _) fun x↦by
          constructor
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hBs x).mp (zbg g hg hx))
            have:=hB3o _ hx;have:=hmul_odd z
            exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
          · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
            obtain ⟨hzB,hzpar⟩:=List.mem_filter.mp hz;simp only[bne_iff_ne,ne_eq] at hzpar;have:=hmul_odd z
            exact (mem_union.mp (support_add ((hBs _).mpr (mem_map.mpr ⟨z,hzB,rfl⟩)))).resolve_left
              fun h↦by have:=hB2e _ h;omega
      have hU_eq:zjc 0 (g 0)*zjj (zjc 0 (g 2))+zjc 0 (g 1)*zjj (zjc 0 (g 3)) =
          zS (a0 - b0) 1*zhl d (zjy S0 (zjx S2) ++ zjy S1 (zjx S3)):=by
        rw[hP0,hP1,hP2,hP3,map_mul,map_mul,zcx,
          zdf,zev,zev,zes,zes,
          mul_add]
        have hs:zS a0 (1:ZMod 2)*zS (-b0) 1 =
            zS (a0 - b0) 1:=by
          rw[single_mul_single,mul_one,show a0+-b0=a0 - b0 by omega]
        rw[←hs];ring
      rw[hU_eq,zbx,zcq d hd0]
      dsimp only[S0,S1,S2,S3] at hP1 ⊢
      clear hndA hndB hps_nd hmatch hP0 hP2 hP3 hU_eq hA0e hA1o hB2e hB3o hAs hBs hmul_odd
      have hS1_supp:∀ x1 x2 : ℤ,x1 < x2→ prof.2.1=[x1,x2] →
          (zjc 0 (g 1)).coeff.support={a0+d*x1,a0+d*x2}:=by
        intro x1 x2 hlt heq
        rw[hP1,heq];dsimp only[zhl]
        simp only[map_cons,map_nil,List.sum_cons,List.sum_nil,add_zero,mul_add,
          single_mul_single,mul_one]
        ext z;rw[mem_support_iff,coeff_add,zA,
          coeff_single,coeff_single,single_apply,single_apply,
          mem_insert,mem_singleton]
        have hne:a0+d*x1≠a0+d*x2:=fun he↦by
          have : d*(x2 - x1)=0:=by linarith
          rcases mul_eq_zero.mp this with h'|h'<;>omega
        by_cases h1' : a0+d*x1=z
        · subst h1';simp[hne.symm]
        · by_cases h2' : a0+d*x2=z
          · subst h2';simp[h1']
          · simp[h1',h2',Ne.symm h1',Ne.symm h2']
      have hsig_val:∀ x1 x2 : ℤ,prof.2.1=[x1,x2]→(x2 - x1=2∨x2 - x1=4) →
          zhi 0 (B 1 0) (g 1)=if x2 - x1=2 then 1 else 0:=by
        intro x1 x2 heq hdiff
        have hlt:a0+d*x1 < a0+d*x2:=by
          rcases hdiff with h2'|h4'
          · rw[show x2=x1+2 by omega,show a0+d*(x1+2)=a0+d*x1+2*d by ring];omega
          · rw[show x2=x1+4 by omega,show a0+d*(x1+4)=a0+d*x1+4*d by ring];omega
        have hs1:=hS1_supp x1 x2 (by rcases hdiff with h'|h'<;>omega) heq
        rw[z6 0 (B 1 0) (zez 1 0) h1 (fun x hx↦hg.1 1 x hx 0) hs1 hlt.ne]
        rcases hdiff with h2'|h4'
        · rw[show x2=x1+2 by omega,show a0+d*(x1+2) - (a0+d*x1)=2*d by ring,
            if_neg (by omega),if_pos (by omega)]
        · rw[show x2=x1+4 by omega,show a0+d*(x1+4) - (a0+d*x1)=4*d by ring,
            if_pos (by omega),if_neg (by omega)]
      simp only[zch,mem_cons,not_mem_nil,or_false] at hsurv
      rcases hsurv with hp|hp|hp|hp|hp|hp
      · rw[hsig_val 1 3 (by rw[hp]) (Or.inl rfl),hp];decide
      · rw[hsig_val 1 3 (by rw[hp]) (Or.inl rfl),hp];decide
      · rw[hsig_val 1 5 (by rw[hp]) (Or.inr rfl),hp];decide
      · rw[hsig_val 1 5 (by rw[hp]) (Or.inr rfl),hp];decide
      · rw[hsig_val 0 4 (by rw[hp]) (Or.inr rfl),hp];decide
      · rw[hsig_val 0 4 (by rw[hp]) (Or.inr rfl),hp];decide
    ·
      obtain ⟨hv_odd,hA_split,hB_split⟩:=zbi g hg c0 c1 c2 c3 a0 b0 u v hu hv hAs hBs
      have ⟨hcP,hcQ⟩:=zy a0 b0 u v hu hv
      have hsupp2:∀ x1 x2 : ℤ,x1≠x2 →
          (zS x1 (1:ZMod 2)+zS x2 1).coeff.support={x1,x2}:=by
        intro x1 x2 hne;ext z;rw[mem_support_iff,coeff_add,zA,
          coeff_single,coeff_single,single_apply,single_apply,
          mem_insert,mem_singleton]
        by_cases h1' : x1=z
        · subst h1';simp[hne.symm]
        · by_cases h2' : x2=z
          · subst h2';simp[h1']
          · simp[h1',h2',Ne.symm h1',Ne.symm h2']
      rcases hA_split with ⟨hu_odd,_,hA0p,hA1p⟩|⟨hu_ev,_,hA0p,hA1p⟩
      · have hs1:(zjc 0 (g 1)).coeff.support={a0+v,a0+v+2*u}:=by rw[hA1p];exact hsupp2 _ _ (by omega)
        rw[z6 0 (B 1 0) (zez 1 0) h1 (fun x hx↦hg.1 1 x hx 0) hs1 (by omega),
          if_neg (by omega)]
        rcases hB_split with ⟨_,hB2p,hB3p⟩|⟨_,hB2p,hB3p⟩
        · rw[hA0p,hA1p,hB2p,hB3p];exact hcP.symm
        · rw[hUV,hA0p,hA1p,hB2p,hB3p];exact hcP.symm
      · have hs1:(zjc 0 (g 1)).coeff.support={a0,a0+2*v+2*u}:=by rw[hA1p];exact hsupp2 _ _ (by omega)
        rw[z6 0 (B 1 0) (zez 1 0) h1 (fun x hx↦hg.1 1 x hx 0) hs1 (by omega),
          if_neg (by omega)]
        rcases hB_split with ⟨_,hB2p,hB3p⟩|⟨_,hB2p,hB3p⟩
        · rw[hA0p,hA1p,hB2p,hB3p];exact hcQ.symm
        · rw[hUV,hA0p,hA1p,hB2p,hB3p];exact hcQ.symm
  · omega
lemma zd6 (g:Fin 4→R3) (hg:zjs g)
    (h0:(g 0).coeff.support.card=1∨(g 0).coeff.support.card=3)
    (_h1:(g 1).coeff.support.card=2)
    (_h2:(g 2).coeff.support.card=2)
    (_h3:(g 3).coeff.support.card=2)
    (hD1:zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)=0 ∨
           zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)=zjc 0 (g 1))
    (hD2:zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)=0 ∨
           zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)=zjc 0 (g 2))
    (hD3:zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)=0 ∨
           zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)=zjc 0 (g 3))
    (hA3:(zjc 0 (g 0)+zjc 0 (g 1)).coeff.support.card=3)
    (hB2:(zjc 0 (g 2)+zjc 0 (g 3)).coeff.support.card=2) : False:=by
  set A0:=zjc 0 (g 0);set A1:=zjc 0 (g 1)
  set A2:=zjc 0 (g 2);set A3:=zjc 0 (g 3)
  set D0:=zib 1 (B 0 1) (g 0)+zib 2 (B 0 2) (g 0)
  set D1:=zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)
  set D2:=zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)
  set D3:=zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)
  set U:=A0*zjj A2+A1*zjj A3
  set V:=A0*zjj A3+A1*zjj A2
  have hdiff:=zcj g hg
  dsimp only at hdiff
  have hcancel_self:∀ P Q : R1,(P=0∨P=Q)→P*zjj Q+zjj P*Q=0:=by
    rintro P Q (rfl|h)
    · simp
    · rw[h,mul_comm (zjj Q) Q,zgf]
  have hz1:=hcancel_self D1 A1 hD1
  have hz2:=hcancel_self D2 A2 hD2
  have hz3:=hcancel_self D3 A3 hD3
  obtain ⟨a0,b0,d,hd,hAs,hBs⟩:=zgn (zck g hg) hA3 hB2
  have hA0e:=zeb g hg;have hA1o:=zfm g hg
  have hB2e:=zew g hg;have hB3o:=zfq g hg
  have hB_same:(A3=0∧A2=zS b0 1+zS (b0+2*d) 1) ∨
                 (A2=0∧A3=zS b0 1+zS (b0+2*d) 1):=by
    have hdisj:A3=0∨A2=0:=by
      by_contra hboth;push Not at hboth
      obtain ⟨x2,hx2⟩:=card_pos.mp (card_pos.mpr (support_nonempty_iff.mpr fun h↦hboth.2 (coeff_injective h)))
      obtain ⟨x3,hx3⟩:=card_pos.mp (card_pos.mpr (support_nonempty_iff.mpr fun h↦hboth.1 (coeff_injective h)))
      have h2B:=zcf g hg hx2;have h3B:=zbg g hg hx3
      rw[hBs] at h2B h3B;simp only[mem_insert,mem_singleton] at h2B h3B
      have e2:=hB2e x2 hx2;have o3:=hB3o x3 hx3
      rcases h2B with rfl|rfl<;>rcases h3B with rfl|rfl<;>omega
    rcases hdisj with h3z|h2z
    · left;refine ⟨h3z,?_⟩;rw[show zjc 0 (g 3)=0 from h3z,add_zero] at hBs
      rw[zcv A2,hBs,sum_pair (by omega)]
    · right;refine ⟨h2z,?_⟩;rw[show zjc 0 (g 2)=0 from h2z,zero_add] at hBs
      rw[zcv A3,hBs,sum_pair (by omega)]
  have hzBsq:(D2+D3)*zjj (A2+A3)+zjj (D2+D3)*(A2+A3)=0:=by
    rcases hB_same with ⟨h3z,_⟩|⟨h2z,_⟩
    · have hD3z:D3=0:=by rcases hD3 with h|h;exact h;rw[h];exact h3z
      rw[hD3z,h3z,add_zero,add_zero];exact hz2
    · have hD2z:D2=0:=by rcases hD2 with h|h;exact h;rw[h];exact h2z
      rw[hD2z,h2z,zero_add,zero_add];exact hz3
  have ⟨hdA,_⟩:=zj g hg
  have ⟨le0,m0⟩:=zo 0 (g 0)
  have ⟨le1,m1⟩:=zo 0 (g 1)
  have hA0_pos:0 < A0.coeff.support.card:=by dsimp only[A0];rcases h0 with h|h<;>omega
  have hA_poly:A0+A1=zS a0 1+zS (a0+d) 1+zS (a0+2*d) 1:=by
    rw[zcv (A0+A1),hAs,sum_insert (by simp;omega),sum_pair (by omega),add_assoc]
  have hsplitA:(A0=zS a0 1+zS (a0+d) 1+zS (a0+2*d) 1 ∧
                  A1=0∧a0 % 2=0∧d % 2=0) ∨
                 (A0=zS (a0+d) 1 ∧
                  A1=zS a0 1+zS (a0+2*d) 1∧a0 % 2=1∧d % 2=1):=by
    have hsubA:∀ x ∈ (A0+A1).coeff.support,x ∈ A0.coeff.support∨x ∈ A1.coeff.support :=
      fun x hx↦mem_union.mp (support_add hx)
    rcases emod_two_eq_zero_or_one a0 with ha0|ha1<;>rcases emod_two_eq_zero_or_one d with hd0|hd1
    · left
      have hA1z:A1=0:=by
        apply coeff_injective;apply support_eq_empty.mp
        ext x;simp only[notMem_empty,iff_false];intro hx1
        have hxA:=zbj g hg hx1;rw[hAs] at hxA
        simp only[mem_insert,mem_singleton] at hxA
        have ho:=hA1o x hx1;rcases hxA with rfl|rfl|rfl<;>omega
      rw[hA1z,add_zero] at hA_poly;exact ⟨hA_poly,hA1z,ha0,hd0⟩
    · exfalso
      have hA0s:A0.coeff.support={a0,a0+2*d}:=by
        ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxA:=zce g hg hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have he:=hA0e x hx;rcases hxA with rfl|rfl|rfl<;>[exact Or.inl rfl;omega;exact Or.inr rfl]
        · rintro (rfl|rfl)<;>exact (hsubA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
      have hc:=congrArg Finset.card hA0s;rw[card_pair (by omega)] at hc;dsimp only[A0] at hc;rcases h0 with h|h<;>omega
    · exfalso
      obtain ⟨x0,hx0⟩:=card_pos.mp hA0_pos
      have hxA:=zce g hg hx0;rw[hAs] at hxA
      simp only[mem_insert,mem_singleton] at hxA
      have he:=hA0e x0 hx0;rcases hxA with rfl|rfl|rfl<;>omega
    · right
      have hA0s:A0.coeff.support={a0+d}:=by
        ext x;simp only[mem_singleton];constructor
        · intro hx;have hxA:=zce g hg hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have he:=hA0e x hx;rcases hxA with rfl|rfl|rfl<;>[omega;rfl;omega]
        · rintro rfl;exact (hsubA _ (by rw[hAs];simp)).resolve_right fun h↦by have:=hA1o _ h;omega
      have hA1s:A1.coeff.support={a0,a0+2*d}:=by
        ext x;simp only[mem_insert,mem_singleton];constructor
        · intro hx;have hxA:=zbj g hg hx;rw[hAs] at hxA
          simp only[mem_insert,mem_singleton] at hxA
          have ho:=hA1o x hx;rcases hxA with rfl|rfl|rfl<;>[exact Or.inl rfl;omega;exact Or.inr rfl]
        · rintro (rfl|rfl)<;>exact (hsubA _ (by rw[hAs];simp)).resolve_left fun h↦by have:=hA0e _ h;omega
      exact ⟨by rw[zcv A0,hA0s,sum_singleton],
             by rw[zcv A1,hA1s,sum_pair (by omega)],ha1,hd1⟩
  have hzD1A:D1*zjj (A0+A1)+zjj D1*(A0+A1)=0:=by
    rcases hD1 with h|h
    · rw[h];simp
    · rw[h]
      rcases hsplitA with ⟨_,h1z,_,_⟩|⟨h0p,h1p,_,_⟩
      · rw[h1z];simp
      · rw[map_add,mul_add,mul_add,h0p,h1p,map_add,zcx,zcx,zcx]
        have hcross:(zS a0 (1:ZMod 2)+zS (a0+2*d) 1) *
            zS (-(a0+d)) 1 +
            (zS (-a0) 1+zS (-(a0+2*d)) 1) *
            zS (a0+d) 1=0:=by
          rw[add_mul,add_mul];simp only[single_mul_single,mul_one]
          rw[show a0+-(a0+d)=-d by omega,show a0+2*d+-(a0+d)=d by omega,
            show -a0+(a0+d)=d by omega,show -(a0+2*d)+(a0+d)=-d by omega]
          trans ((zS (-d) (1:ZMod 2)+zS (-d) 1) +
              (zS d 1+zS d 1))
          · ring
          · simp[zgf]
        have hself:(zS a0 (1:ZMod 2)+zS (a0+2*d) 1) *
            (zS (-a0) 1+zS (-(a0+2*d)) 1) +
            (zS (-a0) 1+zS (-(a0+2*d)) 1) *
            (zS a0 1+zS (a0+2*d) 1)=0:=by
          rw[mul_comm (zS (-a0) 1+zS (-(a0+2*d)) 1),zgf]
        trans (((zS a0 (1:ZMod 2)+zS (a0+2*d) 1) *
              zS (-(a0+d)) 1 +
              (zS (-a0) 1+zS (-(a0+2*d)) 1) *
              zS (a0+d) 1) +
            ((zS a0 1+zS (a0+2*d) 1) *
              (zS (-a0) 1+zS (-(a0+2*d)) 1) +
              (zS (-a0) 1+zS (-(a0+2*d)) 1) *
              (zS a0 1+zS (a0+2*d) 1)))
        · ring
        · rw[hcross,hself,add_zero]
  have hdiff_clean:U*zjj U+V*zjj V +
      (D0*zjj A0+zjj D0*A0) +
      (D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2=0:=by
    have hre1:(D0+D1)*zjj (A0+A1)+zjj (D0+D1)*(A0+A1) =
        (D0*zjj (A0+A1)+zjj D0*(A0+A1))+(D1*zjj (A0+A1)+zjj D1*(A0+A1)):=by
      simp only[map_add];ring
    rw[hre1,hzD1A,add_zero,hzBsq,show (0:R1) ^ 2=0 by simp,add_zero] at hdiff
    have hre2:D0*zjj A0+zjj D0*A0+D1*zjj A1+zjj D1*A1 +
        D2*zjj A2+zjj D2*A2+D3*zjj A3+zjj D3*A3 =
        (D0*zjj A0+zjj D0*A0)+(D1*zjj A1+zjj D1*A1) +
        (D2*zjj A2+zjj D2*A2)+(D3*zjj A3+zjj D3*A3):=by ring
    rw[hre2,hz1,hz2,hz3,add_zero,add_zero,add_zero] at hdiff
    exact hdiff
  rcases hsplitA with ⟨hA0p,hA1z,ha0e,hd_ev⟩|⟨hA0p,hA1p,ha0o,hd_odd⟩
  ·
    have hA0s:A0.coeff.support={a0,a0+d,a0+2*d}:=by rw[←hAs,show zjc 0 (g 1)=0 from hA1z,add_zero]
    have hD0sub:D0.coeff.support ⊆ {a0,a0+d,a0+2*d}:=by
      have hg03:(g 0).coeff.support.card=3:=by
        have hA03:(zjc 0 (g 0)).coeff.support.card=3:=by
          change A0.coeff.support.card=3
          rw[hA0s,card_insert_of_notMem (by simp;omega),card_pair (by omega)]
        rcases h0 with h|h<;>omega
      have hcard_eq:A0.coeff.support.card=(g 0).coeff.support.card:=by
        rw[hA0s,card_insert_of_notMem (by simp;omega),card_pair (by omega),hg03]
      intro z hz
      rcases mem_union.mp (support_add hz) with h1'|h2'
      · exact hA0s ▸ zb 1 (B 0 1) (g 0) hcard_eq h1'
      · exact hA0s ▸ zb 2 (B 0 2) (g 0) hcard_eq h2'
    have hD0out:∀ z : ℤ,z≠a0→ z≠a0+d→ z≠a0+2*d→D0.coeff z=0:=fun z h1' h2' h3' ↦
      notMem_support_iff.mp fun h↦by
        have:=hD0sub h;simp only[mem_insert,mem_singleton] at this
        rcases this with rfl|rfl|rfl<;>contradiction
    have h2d:=congrArg (fun P : R1↦P.coeff (2*d)) hdiff_clean
    rw[coeff_zero,Finsupp.zero_apply,coeff_add,zA,
      coeff_add,zA,coeff_add,zA] at h2d
    have hD2d:(D0*zjj A0+zjj D0*A0).coeff (2*d) +
        ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (2*d)=0:=by
      rw[hA1z,add_zero,zc8]
      simp only[coeff_add,zA,zbp,zbo,hA0s]
      rw[zgj _ (by omega) (by omega) (by omega),zgj _ (by omega) (by omega) (by omega),
        zgj _ (by omega) (by omega) (by omega),zgj _ (by omega) (by omega) (by omega)]
      rw[hD0out (a0+d+2*d) (by omega) (by omega) (by omega),
        hD0out (a0+2*d+2*d) (by omega) (by omega) (by omega),
        hD0out (a0 - 2*d) (by omega) (by omega) (by omega),
        hD0out (a0+d - 2*d) (by omega) (by omega) (by omega),
        hD0out (a0+2*d+d) (by omega) (by omega) (by omega),
        hD0out (a0 - d) (by omega) (by omega) (by omega),
        show a0+2*d - 2*d=a0 by omega,
        show a0+d+d=a0+2*d by omega,
        show a0+d - d=a0 by omega,
        show a0+2*d - d=a0+d by omega]
      have hz2':∀ x y z : ZMod 2,(y+0+0+(0+0+x))+(z+y+0+(0+x+z))=0:=by decide
      exact hz2' _ _ _
    have hUV2d:(U*zjj U).coeff (2*d)+(V*zjj V).coeff (2*d)=1:=by
      have hmain:((A0*zjj (zS b0 1+zS (b0+2*d) 1)) *
          zjj (A0*zjj (zS b0 1+zS (b0+2*d) 1))).coeff (2*d)=1:=by
        set W:=A0*zjj (zS b0 1+zS (b0+2*d) 1)
        have hW:W=zS (a0 - b0 - 2*d) 1+zS (a0 - b0 - d) 1 +
            zS (a0 - b0+d) 1+zS (a0 - b0+2*d) 1:=by
          dsimp only[W];rw[hA0p,map_add,zcx,zcx]
          have hexp:(zS a0 (1:ZMod 2)+zS (a0+d) 1+zS (a0+2*d) 1) *
              (zS (-b0) 1+zS (-(b0+2*d)) 1) =
              (zS a0 1*zS (-(b0+2*d)) 1 +
               zS (a0+d) 1*zS (-(b0+2*d)) 1 +
               zS (a0+d) 1*zS (-b0) 1 +
               zS (a0+2*d) 1*zS (-b0) 1) +
              (zS a0 1*zS (-b0) 1 +
               zS (a0+2*d) 1*zS (-(b0+2*d)) 1):=by ring
          rw[hexp];simp only[single_mul_single,mul_one]
          rw[show a0+-(b0+2*d)=a0 - b0 - 2*d by omega,
            show a0+d+-(b0+2*d)=a0 - b0 - d by omega,
            show a0+d+-b0=a0 - b0+d by omega,
            show a0+2*d+-b0=a0 - b0+2*d by omega,
            show a0+-b0=a0 - b0 by omega,
            show a0+2*d+-(b0+2*d)=a0 - b0 by omega,zgf,add_zero]
        have hWs:W.coeff.support={a0 - b0 - 2*d,a0 - b0 - d,a0 - b0+d,a0 - b0+2*d}:=by
          ext z;rw[hW,mem_support_iff]
          simp only[coeff_add,zA,coeff_single,single_apply,
            mem_insert,mem_singleton]
          by_cases h1' : a0 - b0 - 2*d=z
          · subst h1';simp[show a0 - b0 - d≠a0 - b0 - 2*d by omega,show a0 - b0+d≠a0 - b0 - 2*d by omega,show a0 - b0+2*d≠a0 - b0 - 2*d by omega]
          · by_cases h2' : a0 - b0 - d=z
            · subst h2';simp[h1',show a0 - b0+d≠a0 - b0 - d by omega,show a0 - b0+2*d≠a0 - b0 - d by omega]
            · by_cases h3' : a0 - b0+d=z
              · subst h3';simp[h1',h2',show a0 - b0+2*d≠a0 - b0+d by omega]
              · by_cases h4' : a0 - b0+2*d=z
                · subst h4';simp[h1',h2',h3']
                · simp[h1',h2',h3',h4',Ne.symm h1',Ne.symm h2',Ne.symm h3',Ne.symm h4']
        rw[zdu]
        have hflt:W.coeff.support.filter (fun x↦x - 2*d ∈ W.coeff.support)={a0 - b0+d}:=by
          ext z;rw[mem_filter,mem_singleton,hWs];simp only[mem_insert,mem_singleton]
          constructor
          · rintro ⟨hz1',hz2'⟩;rcases hz1' with rfl|rfl|rfl|rfl<;>rcases hz2' with h|h|h|h<;>first|rfl|omega
          · rintro rfl;exact ⟨Or.inr (Or.inr (Or.inl rfl)),Or.inr (Or.inl (by omega))⟩
        rw[hflt,card_singleton];rfl
      rcases hB_same with ⟨h3z,h2p⟩|⟨h2z,h3p⟩
      · have hUeq:U=A0*zjj (zS b0 1+zS (b0+2*d) 1):=by
          dsimp only[U];rw[h2p,h3z,map_zero,mul_zero,add_zero]
        have hVeq:V=0:=by dsimp only[V];rw[h3z,hA1z,map_zero,mul_zero,zero_mul,add_zero]
        rw[hUeq,hVeq,zero_mul,coeff_zero,Finsupp.zero_apply,add_zero];exact hmain
      · have hVeq:V=A0*zjj (zS b0 1+zS (b0+2*d) 1):=by
          dsimp only[V];rw[h3p,h2z,map_zero,mul_zero,add_zero]
        have hUeq:U=0:=by dsimp only[U];rw[h2z,hA1z,map_zero,mul_zero,zero_mul,add_zero]
        rw[hUeq,hVeq,zero_mul,coeff_zero,Finsupp.zero_apply,zero_add];exact hmain
    have htot:((U*zjj U).coeff (2*d)+(V*zjj V).coeff (2*d)) +
        ((D0*zjj A0+zjj D0*A0).coeff (2*d) +
         ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (2*d))=0:=by
      rw[←h2d];ring
    rw[hUV2d,hD2d,add_zero] at htot;exact one_ne_zero htot
  ·
    have hUV_eq:U*zjj U+V*zjj V =
        zS (2*d) 1+zS (-(2*d)) 1 +
        zS (4*d) 1+zS (-(4*d)) 1:=by
      set B_poly:R1:=zS b0 1+zS (b0+2*d) 1
      have hW0:(A0*zjj B_poly)*zjj (A0*zjj B_poly) =
          zS (2*d) 1+zS (-(2*d)) 1:=by
        rw[hA0p,map_mul,zf1,map_add,zcx,zcx,zcx]
        have hexp:zS (a0+d) (1:ZMod 2) *
            (zS (-b0) 1+zS (-(b0+2*d)) 1) *
            (zS (-(a0+d)) 1*(zS b0 1+zS (b0+2*d) 1)) =
            (zS (a0+d) 1*zS (-(a0+d)) 1) *
            ((zS (-b0) 1*zS (b0+2*d) 1 +
              zS (-(b0+2*d)) 1*zS b0 1) +
             (zS (-b0) 1*zS b0 1 +
              zS (-(b0+2*d)) 1*zS (b0+2*d) 1)):=by ring
        rw[hexp];simp only[single_mul_single,mul_one]
        rw[show a0+d+-(a0+d)=0 by omega,show -b0+(b0+2*d)=2*d by omega,
          show -(b0+2*d)+b0=-(2*d) by omega,show -b0+b0=0 by omega,
          show -(b0+2*d)+(b0+2*d)=0 by omega,zgf,add_zero]
        change (1:R1)*_=_;rw[one_mul]
      have hW1:(A1*zjj B_poly)*zjj (A1*zjj B_poly) =
          zS (4*d) 1+zS (-(4*d)) 1:=by
        have hAB:A1*zjj B_poly=zS (a0 - b0 - 2*d) 1+zS (a0 - b0+2*d) 1:=by
          rw[hA1p,map_add,zcx,zcx]
          have hexp:(zS a0 (1:ZMod 2)+zS (a0+2*d) 1) *
              (zS (-b0) 1+zS (-(b0+2*d)) 1) =
              (zS a0 1*zS (-(b0+2*d)) 1 +
               zS (a0+2*d) 1*zS (-b0) 1) +
              (zS a0 1*zS (-b0) 1 +
               zS (a0+2*d) 1*zS (-(b0+2*d)) 1):=by ring
          rw[hexp];simp only[single_mul_single,mul_one]
          rw[show a0+-(b0+2*d)=a0 - b0 - 2*d by omega,show a0+2*d+-b0=a0 - b0+2*d by omega,
            show a0+-b0=a0 - b0 by omega,show a0+2*d+-(b0+2*d)=a0 - b0 by omega,zgf,add_zero]
        rw[hAB,map_add,zcx,zcx]
        have hexp:(zS (a0 - b0 - 2*d) (1:ZMod 2)+zS (a0 - b0+2*d) 1) *
            (zS (-(a0 - b0 - 2*d)) 1+zS (-(a0 - b0+2*d)) 1) =
            (zS (a0 - b0+2*d) 1*zS (-(a0 - b0 - 2*d)) 1 +
             zS (a0 - b0 - 2*d) 1*zS (-(a0 - b0+2*d)) 1) +
            (zS (a0 - b0 - 2*d) 1*zS (-(a0 - b0 - 2*d)) 1 +
             zS (a0 - b0+2*d) 1*zS (-(a0 - b0+2*d)) 1):=by ring
        rw[hexp];simp only[single_mul_single,mul_one]
        rw[show a0 - b0+2*d+-(a0 - b0 - 2*d)=4*d by omega,
          show a0 - b0 - 2*d+-(a0 - b0+2*d)=-(4*d) by omega,
          show a0 - b0 - 2*d+-(a0 - b0 - 2*d)=0 by omega,
          show a0 - b0+2*d+-(a0 - b0+2*d)=0 by omega,zgf,add_zero]
      rcases hB_same with ⟨h3z,h2p⟩|⟨h2z,h3p⟩
      · have hU':U=A0*zjj B_poly:=by dsimp only[U,B_poly];rw[h2p,h3z,map_zero,mul_zero,add_zero]
        have hV':V=A1*zjj B_poly:=by dsimp only[V,B_poly];rw[h2p,h3z,map_zero,mul_zero,zero_add]
        rw[hU',hV',hW0,hW1];ring
      · have hU':U=A1*zjj B_poly:=by dsimp only[U,B_poly];rw[h3p,h2z,map_zero,mul_zero,zero_add]
        have hV':V=A0*zjj B_poly:=by dsimp only[V,B_poly];rw[h3p,h2z,map_zero,mul_zero,add_zero]
        rw[hU',hV',hW0,hW1];ring
    have hD0_form:∃ (c0 c1 : ZMod 2) (w:ℤ),w % 2=0 ∧
        D0=zS (a0+d) c0+zS w c1:=by
      have hD0_ev:∀ z ∈ D0.coeff.support,z % 2=0:=fun z hz↦by
        rcases mem_union.mp (support_add hz) with h1'|h2'
        · simpa [B] using zd5 g hg 1 0 z h1'
        · simpa [B] using zd5 g hg 2 0 z h2'
      have hD0_in_img:∀ z ∈ D0.coeff.support,z ∈ (g 0).coeff.support.image (fun x↦x 0):=by
        intro z hz
        have hmem_m:∀ j : Fin 3,z ∈ (zib j (B 0 j) (g 0)).coeff.support →
            z ∈ (g 0).coeff.support.image (fun x↦x 0):=by
          intro j hzj;by_contra hno
          have h0z:(zib j (B 0 j) (g 0)).coeff z=0:=by
            dsimp only[zib];rw[Finsupp.sum,coeff_sum,finsetSum_apply]
            apply sum_eq_zero;intro x hx;split_ifs
            · rw[coeff_single,single_eq_of_ne (Ne.symm (fun heq↦hno (mem_image.mpr ⟨x,hx,heq⟩)))]
            · simp
          exact mem_support_iff.mp hzj h0z
        rcases mem_union.mp (support_add hz) with h1'|h2'
        · exact hmem_m 1 h1'
        · exact hmem_m 2 h2'
      have himg_pair:∃ w : ℤ,w % 2=0∧(g 0).coeff.support.image (fun x↦x 0) ⊆ {a0+d,w}:=by
        rcases h0 with hg01|hg03
        · obtain ⟨p,hp⟩:=card_eq_one.mp hg01
          have hp0:p 0=a0+d:=by
            have hA0s:A0.coeff.support={a0+d}:=by rw[hA0p];exact zas _
            have hmem:a0+d ∈ (g 0).coeff.support.image (fun x↦x 0) :=
              mapDomain_support (show a0+d ∈ A0.coeff.support by rw[hA0s];simp)
            rw[hp,image_singleton,mem_singleton] at hmem;exact hmem.symm
          refine ⟨a0+d,by omega,?_⟩
          rw[hp,image_singleton,hp0];simp
        · obtain ⟨p,q,r,hpq,hpr,hqr,hset⟩:=Finset.card_eq_three.mp hg03
          have hgeq:g 0=zS p 1+zS q 1+zS r 1:=by
            conv_lhs => rw[zd (g 0)]
            rw[Finsupp.sum,hset,sum_insert (by simp[hpq,hpr]),sum_pair hqr]
            have h1':(g 0).coeff p=1:=zx (mem_support_iff.mp (by rw[hset];simp))
            have h2':(g 0).coeff q=1:=zx (mem_support_iff.mp (by rw[hset];simp))
            have h3':(g 0).coeff r=1:=zx (mem_support_iff.mp (by rw[hset];simp))
            rw[h1',h2',h3',add_assoc]
          have hpA0:zS (p 0) (1:ZMod 2)+zS (q 0) 1 +
              zS (r 0) 1=zS (a0+d) 1:=by
            rw[←hA0p];dsimp only[A0];rw[hgeq,map_add,map_add]
            change _=mapDomain (zhk 0) (zS p 1) +
              mapDomain (zhk 0) (zS q 1) +
              mapDomain (zhk 0) (zS r 1)
            simp only[mapDomain_single];rfl
          have hpe:p 0 % 2=0:=by simpa [B] using hg.1 0 p (by rw[hset];simp) 0
          have hqe:q 0 % 2=0:=by simpa [B] using hg.1 0 q (by rw[hset];simp) 0
          have hre:r 0 % 2=0:=by simpa [B] using hg.1 0 r (by rw[hset];simp) 0
          have htwo:(p 0=q 0∧r 0=a0+d)∨(p 0=r 0∧q 0=a0+d)∨(q 0=r 0∧p 0=a0+d):=by
            by_cases h12 : p 0=q 0
            · left;refine ⟨h12,?_⟩
              rw[h12,zgf,zero_add] at hpA0
              have hc:=congrArg (fun P : R1↦P.coeff (r 0)) hpA0
              simp only[coeff_single,single_eq_same,single_apply] at hc
              split_ifs at hc with heq
              · exact heq.symm
              · exact absurd hc one_ne_zero
            · by_cases h13 : p 0=r 0
              · right;left;refine ⟨h13,?_⟩
                have htmp:zS (q 0) (1:ZMod 2)=zS (a0+d) 1:=by
                  trans (zS (q 0) (1:ZMod 2)+(zS (r 0) 1+zS (r 0) 1))
                  · rw[zgf,add_zero]
                  · rw[←hpA0,h13];ring
                have hc:=congrArg (fun P : R1↦P.coeff (q 0)) htmp
                simp only[coeff_single,single_eq_same,single_apply] at hc
                split_ifs at hc with heq
                · exact heq.symm
                · exact absurd hc one_ne_zero
              · by_cases h23 : q 0=r 0
                · right;right;refine ⟨h23,?_⟩
                  rw[add_assoc,h23,zgf,add_zero] at hpA0
                  have hc:=congrArg (fun P : R1↦P.coeff (p 0)) hpA0
                  simp only[coeff_single,single_eq_same,single_apply] at hc
                  split_ifs at hc with heq
                  · exact heq.symm
                  · exact absurd hc one_ne_zero
                · exfalso
                  have hc:=congrArg (fun P : R1↦P.coeff (p 0)) hpA0
                  have hc2:=congrArg (fun P : R1↦P.coeff (q 0)) hpA0
                  simp only[coeff_add,zA,coeff_single,single_apply,
                    ite_true,if_neg (Ne.symm h12),if_neg (Ne.symm h13),if_neg h12,if_neg (Ne.symm h23),add_zero,zero_add] at hc hc2
                  split_ifs at hc with e1<;>split_ifs at hc2 with e2
                  · exact h12 (e1.symm.trans e2)
                  · exact one_ne_zero hc2
                  · exact one_ne_zero hc
                  · exact one_ne_zero hc
          rcases htwo with ⟨h12,h3a⟩|⟨h13,h2a⟩|⟨h23,h1a⟩
          · refine ⟨p 0,hpe,?_⟩;rw[hset];intro z hz;simp only[image_insert,image_singleton,
              mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl|rfl|rfl<;>simp[h12,h3a]
          · refine ⟨p 0,hpe,?_⟩;rw[hset];intro z hz;simp only[image_insert,image_singleton,
              mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl|rfl|rfl<;>simp[h13,h2a]
          · refine ⟨q 0,hqe,?_⟩;rw[hset];intro z hz;simp only[image_insert,image_singleton,
              mem_insert,mem_singleton] at hz ⊢;rcases hz with rfl|rfl|rfl<;>simp[h23,h1a]
      obtain ⟨w,hwe,hwsub⟩:=himg_pair
      by_cases hwa : w=a0+d
      · refine ⟨D0.coeff (a0+d),0,w,hwe,?_⟩
        rw[zS0,add_zero]
        apply coeff_injective;ext z
        rw[coeff_single,single_apply]
        by_cases hz : a0+d=z
        · subst hz;rw[if_pos rfl]
        · rw[if_neg hz];apply notMem_support_iff.mp;intro hmem
          have:=hwsub (hD0_in_img z hmem);rw[hwa] at this;simp at this;exact hz this.symm
      · refine ⟨D0.coeff (a0+d),D0.coeff w,w,hwe,?_⟩
        apply coeff_injective;ext z
        rw[coeff_add (zS (a0+d) (D0.coeff (a0+d))) (zS w (D0.coeff w)),
          zA,coeff_single,coeff_single,
          single_apply,single_apply]
        by_cases h1' : a0+d=z
        · subst h1';rw[if_pos rfl,if_neg hwa,add_zero]
        · by_cases h2' : w=z
          · subst h2';rw[if_neg h1',if_pos rfl,zero_add]
          · rw[if_neg h1',if_neg h2',add_zero];apply notMem_support_iff.mp;intro hmem
            have:=hwsub (hD0_in_img z hmem);simp only[mem_insert,mem_singleton] at this
            rcases this with rfl|rfl<;>[exact h1' rfl;exact h2' rfl]
    obtain ⟨c0,c1,w,hwe,hD0_eq⟩:=hD0_form
    have hcenter0:zS (a0+d) c0*zjj A0+zjj (zS (a0+d) c0)*A0=0:=by
      have hc:zjj (zS (a0+d) c0)=zS (-(a0+d)) c0:=by
        change mapDomain zhj _=_;rw[mapDomain_single];rfl
      rw[hA0p,hc,zcx,single_mul_single,single_mul_single,
        mul_one,show a0+d+-(a0+d)=0 by omega,show -(a0+d)+(a0+d)=0 by omega,zgf]
    have hcenterA:zS (a0+d) c0*zjj (A0+A1)+zjj (zS (a0+d) c0)*(A0+A1)=0:=by
      have hc:zjj (zS (a0+d) c0)=zS (-(a0+d)) c0:=by
        change mapDomain zhj _=_;rw[mapDomain_single];rfl
      rw[hA_poly,map_add,map_add,hc,zcx,zcx,zcx]
      rw[mul_add,mul_add,mul_add,mul_add]
      simp only[single_mul_single,mul_one]
      rw[show a0+d+-a0=d by omega,show a0+d+-(a0+d)=0 by omega,show a0+d+-(a0+2*d)=-d by omega,
        show -(a0+d)+a0=-d by omega,show -(a0+d)+(a0+d)=0 by omega,show -(a0+d)+(a0+2*d)=d by omega]
      trans ((zS d c0+zS d c0) +
          (zS 0 c0+zS 0 c0) +
          (zS (-d) c0+zS (-d) c0))
      · ring
      · simp[zgf]
    have hD0_t0:D0*zjj A0+zjj D0*A0 =
        zS w c1*zjj A0+zjj (zS w c1)*A0:=by
      rw[hD0_eq,map_add]
      trans ((zS (a0+d) c0*zjj A0+zjj (zS (a0+d) c0)*A0) +
          (zS w c1*zjj A0+zjj (zS w c1)*A0))
      · ring
      · rw[hcenter0,zero_add]
    have hD0_tA:D0*zjj (A0+A1)+zjj D0*(A0+A1) =
        zS w c1*zjj (A0+A1)+zjj (zS w c1)*(A0+A1):=by
      rw[hD0_eq,map_add zjj (zS (a0+d) c0) (zS w c1)]
      trans ((zS (a0+d) c0*zjj (A0+A1)+zjj (zS (a0+d) c0)*(A0+A1)) +
          (zS w c1*zjj (A0+A1)+zjj (zS w c1)*(A0+A1)))
      · ring
      · rw[hcenterA,zero_add]
    have hdiff_w:U*zjj U+V*zjj V +
        (zS w c1*zjj A0+zjj (zS w c1)*A0) +
        (zS w c1*zjj (A0+A1)+zjj (zS w c1)*(A0+A1)) ^ 2=0:=by
      rw[hD0_t0,hD0_tA] at hdiff_clean
      exact hdiff_clean
    rw[hUV_eq] at hdiff_w
    rcases zgs c1 with rfl|rfl
    · simp only[zS0,zero_mul,map_zero,add_zero,show (0:R1) ^ 2=0 by simp] at hdiff_w
      have hc4:=congrArg (fun P : R1↦P.coeff (4*d)) hdiff_w
      simp only[coeff_add,zA,coeff_single,single_apply,
        coeff_zero,Finsupp.zero_apply,ite_true] at hc4
      rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)] at hc4
      simp at hc4
    · by_cases hwa : w=a0+d
      · subst hwa
        have h0':zS (a0+d) (1:ZMod 2)*zjj A0+zjj (zS (a0+d) 1)*A0=0:=by
          rw[hA0p,zcx,single_mul_single,single_mul_single,
            mul_one,show a0+d+-(a0+d)=0 by omega,show -(a0+d)+(a0+d)=0 by omega,zgf]
        have hA':zS (a0+d) (1:ZMod 2)*zjj (A0+A1)+zjj (zS (a0+d) 1)*(A0+A1)=0:=by
          rw[hA_poly];simp only[map_add,zcx,mul_add,single_mul_single,mul_one]
          rw[show a0+d+-a0=d by omega,show a0+d+-(a0+d)=0 by omega,show a0+d+-(a0+2*d)=-d by omega,
            show -(a0+d)+a0=-d by omega,show -(a0+d)+(a0+d)=0 by omega,show -(a0+d)+(a0+2*d)=d by omega]
          trans ((zS d (1:ZMod 2)+zS d 1) +
              (zS 0 1+zS 0 1) +
              (zS (-d) 1+zS (-d) 1))
          · ring
          · simp[zgf]
        rw[h0',hA',add_zero,show (0:R1) ^ 2=0 by simp,add_zero] at hdiff_w
        have hc4:=congrArg (fun P : R1↦P.coeff (4*d)) hdiff_w
        simp only[coeff_add,zA,coeff_single,single_apply,
          coeff_zero,Finsupp.zero_apply,ite_true] at hc4
        rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)] at hc4
        simp at hc4
      ·
        set t:ℤ:=w - (a0+d)
        have ht_ev:t % 2=0:=by omega
        have ht_ne:t≠0:=by omega
        set m:ℤ:=if 0 < t then t else -t
        have hm_pos:0 < m:=by dsimp only[m];split_ifs<;>omega
        have hm_ev:m % 2=0:=by dsimp only[m];split_ifs<;>omega
        have hm_ne_d:m≠d:=by omega
        have hw0:zS w (1:ZMod 2)*zjj A0+zjj (zS w 1)*A0 =
            zS m 1+zS (-m) 1:=by
          rw[hA0p,zcx,zcx,single_mul_single,
            single_mul_single,mul_one,
            show w+-(a0+d)=t by omega,show -w+(a0+d)=-t by omega]
          dsimp only[m];split_ifs
          · rfl
          · rw[neg_neg,add_comm]
        have hwA:(zS w (1:ZMod 2)*zjj (A0+A1)+zjj (zS w 1)*(A0+A1)) ^ 2 =
            zS (2*m) 1+zS (-(2*m)) 1 +
            zS (2*m+2*d) 1+zS (-(2*m+2*d)) 1 +
            zS (2*m - 2*d) 1+zS (-(2*m - 2*d)) 1:=by
          have hsq:∀ u v : R1,(u+v) ^ 2=u ^ 2+v ^ 2:=fun u v↦by rw[pow_two,pow_two,pow_two,zhp]
          have hsq_s:∀ x : ℤ,(zS x (1:ZMod 2)) ^ 2=zS (2*x) 1:=fun x↦by
            rw[pow_two,single_mul_single,mul_one,two_mul]
          rw[hA_poly,map_add,map_add,zcx,zcx,zcx,zcx,
            mul_add,mul_add,mul_add,mul_add]
          simp only[single_mul_single,mul_one]
          rw[show w+-a0=t+d by omega,show w+-(a0+d)=t by omega,show w+-(a0+2*d)=t - d by omega,
            show -w+a0=-(t+d) by omega,show -w+(a0+d)=-t by omega,show -w+(a0+2*d)=-(t - d) by omega]
          simp only[hsq,hsq_s]
          dsimp only[m];split_ifs
          · rw[show 2*(t+d)=2*t+2*d by omega,show 2 * -(t+d)=-(2*t+2*d) by omega,
              show 2*(t - d)=2*t - 2*d by omega,show 2 * -(t - d)=-(2*t - 2*d) by omega,
              show 2 * -t=-(2*t) by omega];ring
          · rw[show 2*(t+d)=-(2 * -t - 2*d) by omega,show 2 * -(t+d)=2 * -t - 2*d by omega,
              show 2*(t - d)=-(2 * -t+2*d) by omega,show 2 * -(t - d)=2 * -t+2*d by omega,
              show 2 * -t=2 * -t by rfl,show 2*t=-(2 * -t) by omega];ring
        rw[hw0,hwA] at hdiff_w
        rcases lt_or_gt_of_ne hm_ne_d with hlt|hgt
        ·
          have hc4:=congrArg (fun P : R1↦P.coeff (4*d)) hdiff_w
          simp only[coeff_add,zA,coeff_single,single_apply,
            coeff_zero,Finsupp.zero_apply,ite_true] at hc4
          rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),
            if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
            if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)] at hc4
          simp at hc4
        ·
          have hcM:=congrArg (fun P : R1↦P.coeff (2*m+2*d)) hdiff_w
          simp only[coeff_add,zA,coeff_single,single_apply,
            coeff_zero,Finsupp.zero_apply,ite_true] at hcM
          rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
            if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
            if_neg (by omega),if_neg (by omega),if_neg (by omega)] at hcM
          simp at hcM
lemma zb5 (A0 A1 D0 : R1) (a0 b0 u v : ℤ) (hu:0 < u) (hv:0 < v)
    (hA0p:A0=zS a0 1+zS (a0+v+u) 1+zS (a0+2*v+2*u) 1)
    (hA1p:A1=zS (a0+v) 1+zS (a0+v+2*u) 1)
    (hAs:(A0+A1).coeff.support={a0,a0+v,a0+v+u,a0+v+2*u,a0+2*v+2*u})
    (hD0sub:D0.coeff.support ⊆ A0.coeff.support)
    (hdiff_clean :
      let B2_std:R1:=zS b0 1+zS (b0+2*v+2*u) 1
      let B3_std:R1:=zS (b0+v) 1+zS (b0+v+2*u) 1
      (A0*zjj B2_std+A1*zjj B3_std)*zjj (A0*zjj B2_std+A1*zjj B3_std) +
      (A0*zjj B3_std+A1*zjj B2_std)*zjj (A0*zjj B3_std+A1*zjj B2_std) +
      (D0*zjj A0+zjj D0*A0) +
      (D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2=0) : False:=by
  set B2_std:R1:=zS b0 1+zS (b0+2*v+2*u) 1
  set B3_std:R1:=zS (b0+v) 1+zS (b0+v+2*u) 1
  set s:=a0 - b0
  have hA0s:A0.coeff.support={a0,a0+v+u,a0+2*v+2*u}:=by
    rw[hA0p];ext z;rw[mem_support_iff]
    simp only[coeff_add,zA,coeff_single,single_apply,
      mem_insert,mem_singleton]
    by_cases h1' : a0=z
    · subst h1';simp[show a0+v+u≠a0 by omega,show a0+2*v+2*u≠a0 by omega]
    · by_cases h2' : a0+v+u=z
      · subst h2';simp[h1',show a0+2*v+2*u≠a0+v+u by omega]
      · by_cases h3' : a0+2*v+2*u=z
        · subst h3';simp[h1',h2']
        · simp[h1',h2',h3',Ne.symm h1',Ne.symm h2',Ne.symm h3']
  have hD0out:∀ z : ℤ,z≠a0→ z≠a0+v+u→ z≠a0+2*v+2*u→D0.coeff z=0:=fun z h1' h2' h3' ↦
    notMem_support_iff.mp fun h↦by
      have:=hA0s ▸ hD0sub h;simp only[mem_insert,mem_singleton] at this
      rcases this with rfl|rfl|rfl<;>contradiction
  set U1:=A0*zjj B2_std+A1*zjj B3_std
  set V1:=A0*zjj B3_std+A1*zjj B2_std
  have hV1:V1=zS (s - u) 1+zS (s+u) 1:=by
    dsimp only[V1,B2_std,B3_std];rw[hA0p,hA1p];simp only[map_add,zcx]
    have hexp :
        (zS a0 (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+2*v+2*u) 1) *
          (zS (-(b0+v)) 1+zS (-(b0+v+2*u)) 1) +
        (zS (a0+v) 1+zS (a0+v+2*u) 1) *
          (zS (-b0) 1+zS (-(b0+2*v+2*u)) 1) =
        (zS (a0+v+u) 1*zS (-(b0+v+2*u)) 1 +
         zS (a0+v+u) 1*zS (-(b0+v)) 1) +
        (zS a0 1*zS (-(b0+v)) 1 +
         zS (a0+v+2*u) 1*zS (-(b0+2*v+2*u)) 1) +
        (zS a0 1*zS (-(b0+v+2*u)) 1 +
         zS (a0+v) 1*zS (-(b0+2*v+2*u)) 1) +
        (zS (a0+2*v+2*u) 1*zS (-(b0+v)) 1 +
         zS (a0+v+2*u) 1*zS (-b0) 1) +
        (zS (a0+2*v+2*u) 1*zS (-(b0+v+2*u)) 1 +
         zS (a0+v) 1*zS (-b0) 1):=by ring
    rw[hexp];simp only[single_mul_single,mul_one]
    rw[show a0+v+u+-(b0+v+2*u)=s - u by omega,show a0+v+u+-(b0+v)=s+u by omega,
      show a0+-(b0+v)=s - v by omega,show a0+v+2*u+-(b0+2*v+2*u)=s - v by omega,
      show a0+-(b0+v+2*u)=s - v - 2*u by omega,show a0+v+-(b0+2*v+2*u)=s - v - 2*u by omega,
      show a0+2*v+2*u+-(b0+v)=s+v+2*u by omega,show a0+v+2*u+-b0=s+v+2*u by omega,
      show a0+2*v+2*u+-(b0+v+2*u)=s+v by omega,show a0+v+-b0=s+v by omega]
    simp[zgf]
  have hV1_zero:∀ q : ℤ,2*u < q→(V1*zjj V1).coeff q=0:=by
    intro q hq;rw[hV1,zdu]
    have hVs:(zS (s - u) (1:ZMod 2)+zS (s+u) 1).coeff.support={s - u,s+u}:=by
      ext z;rw[mem_support_iff,coeff_add,zA,
        coeff_single,coeff_single,single_apply,single_apply,
        mem_insert,mem_singleton]
      by_cases h1' : s - u=z
      · subst h1';simp[show s+u≠s - u by omega]
      · by_cases h2' : s+u=z
        · subst h2';simp[h1']
        · simp[h1',h2',Ne.symm h1',Ne.symm h2']
    have hflt:(zS (s - u) (1:ZMod 2)+zS (s+u) 1).coeff.support.filter
        (fun x↦x - q ∈ (zS (s - u) (1:ZMod 2)+zS (s+u) 1).coeff.support)=∅:=by
      ext z;rw[mem_filter,hVs];simp only[mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
      intro hz1 hz2;rcases hz1 with rfl|rfl<;>rcases hz2 with h|h<;>omega
    rw[hflt];simp
  have hU1:U1=zS (s - 2*v - 2*u) 1+zS (s - v - u) 1 +
      zS (s+v+u) 1+zS (s+2*v+2*u) 1 +
      (zS (s - 2*u) 1+zS (s+2*u) 1):=by
    dsimp only[U1,B2_std,B3_std];rw[hA0p,hA1p];simp only[map_add,zcx]
    have hexp :
        (zS a0 (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+2*v+2*u) 1) *
          (zS (-b0) 1+zS (-(b0+2*v+2*u)) 1) +
        (zS (a0+v) 1+zS (a0+v+2*u) 1) *
          (zS (-(b0+v)) 1+zS (-(b0+v+2*u)) 1) =
        (zS a0 1*zS (-(b0+2*v+2*u)) 1 +
         zS (a0+v+u) 1*zS (-(b0+2*v+2*u)) 1 +
         zS (a0+v+u) 1*zS (-b0) 1 +
         zS (a0+2*v+2*u) 1*zS (-b0) 1) +
        (zS (a0+v) 1*zS (-(b0+v+2*u)) 1 +
         zS (a0+v+2*u) 1*zS (-(b0+v)) 1) +
        (zS a0 1*zS (-b0) 1 +
         zS (a0+2*v+2*u) 1*zS (-(b0+2*v+2*u)) 1) +
        (zS (a0+v) 1*zS (-(b0+v)) 1 +
         zS (a0+v+2*u) 1*zS (-(b0+v+2*u)) 1):=by ring
    rw[hexp];simp only[single_mul_single,mul_one]
    rw[show a0+-(b0+2*v+2*u)=s - 2*v - 2*u by omega,
      show a0+v+u+-(b0+2*v+2*u)=s - v - u by omega,
      show a0+v+u+-b0=s+v+u by omega,
      show a0+2*v+2*u+-b0=s+2*v+2*u by omega,
      show a0+v+-(b0+v+2*u)=s - 2*u by omega,
      show a0+v+2*u+-(b0+v)=s+2*u by omega,
      show a0+-b0=s by omega,show a0+2*v+2*u+-(b0+2*v+2*u)=s by omega,
      show a0+v+-(b0+v)=s by omega,show a0+v+2*u+-(b0+v+2*u)=s by omega,
      zgf,add_zero,add_zero]
  have hU1_coeffs:(U1*zjj U1).coeff (4*v+4*u)=1∧(U1*zjj U1).coeff (2*v+4*u)=0:=by
    rw[zdu,zdu]
    by_cases huv : u=v
    · subst huv
      have hU1s:U1.coeff.support={s - 4*u,s+4*u}:=by
        have hsimp:U1=zS (s - 4*u) 1+zS (s+4*u) 1:=by
          rw[hU1,show s - 2*u - 2*u=s - 4*u by omega,show s - u - u=s - 2*u by omega,
            show s+u+u=s+2*u by omega,show s+2*u+2*u=s+4*u by omega]
          trans ((zS (s - 4*u) (1:ZMod 2)+zS (s+4*u) 1) +
              (zS (s - 2*u) 1+zS (s - 2*u) 1) +
              (zS (s+2*u) 1+zS (s+2*u) 1))
          · ring
          · simp[zgf]
        rw[hsimp];ext z;rw[mem_support_iff,coeff_add,zA,
          coeff_single,coeff_single,single_apply,single_apply,
          mem_insert,mem_singleton]
        by_cases h1' : s - 4*u=z
        · subst h1';simp[show s+4*u≠s - 4*u by omega]
        · by_cases h2' : s+4*u=z
          · subst h2';simp[h1']
          · simp[h1',h2',Ne.symm h1',Ne.symm h2']
      have hf1:U1.coeff.support.filter (fun x↦x - (4*u+4*u) ∈ U1.coeff.support)={s+4*u}:=by
        ext z;rw[mem_filter,mem_singleton,hU1s];simp only[mem_insert,mem_singleton]
        constructor
        · rintro ⟨hz1,hz2⟩;rcases hz1 with rfl|rfl<;>rcases hz2 with h|h<;>first|rfl|omega
        · rintro rfl;exact ⟨Or.inr rfl,Or.inl (by omega)⟩
      have hf2:U1.coeff.support.filter (fun x↦x - (2*u+4*u) ∈ U1.coeff.support)=∅:=by
        ext z;rw[mem_filter,hU1s];simp only[mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
        intro hz1 hz2;rcases hz1 with rfl|rfl<;>rcases hz2 with h|h<;>omega
      rw[hf1,hf2,card_singleton,card_empty];exact ⟨rfl,rfl⟩
    · have hU1s:U1.coeff.support={s - 2*v - 2*u,s - v - u,s+v+u,s+2*v+2*u,s - 2*u,s+2*u}:=by
        rw[hU1];ext z;rw[mem_support_iff]
        simp only[coeff_add,zA,coeff_single,single_apply,
          mem_insert,mem_singleton]
        by_cases h1' : s - 2*v - 2*u=z
        · subst h1';simp[show s - v - u≠s - 2*v - 2*u by omega,show s+v+u≠s - 2*v - 2*u by omega,
            show s+2*v+2*u≠s - 2*v - 2*u by omega,show s - 2*u≠s - 2*v - 2*u by omega,
            show s+2*u≠s - 2*v - 2*u by omega]
        · by_cases h2' : s - v - u=z
          · subst h2';simp[h1',show s+v+u≠s - v - u by omega,show s+2*v+2*u≠s - v - u by omega,
              show s - 2*u≠s - v - u by omega,show s+2*u≠s - v - u by omega]
          · by_cases h3' : s+v+u=z
            · subst h3';simp[h1',h2',show s+2*v+2*u≠s+v+u by omega,show s - 2*u≠s+v+u by omega,
                show s+2*u≠s+v+u by omega]
            · by_cases h4' : s+2*v+2*u=z
              · subst h4';simp[h1',h2',h3',show s - 2*u≠s+2*v+2*u by omega,show s+2*u≠s+2*v+2*u by omega]
              · by_cases h5' : s - 2*u=z
                · subst h5';simp[h1',h2',h3',h4',show s+2*u≠s - 2*u by omega]
                · by_cases h6' : s+2*u=z
                  · subst h6';simp[h1',h2',h3',h4',h5']
                  · simp[h1',h2',h3',h4',h5',h6',Ne.symm h1',Ne.symm h2',Ne.symm h3',Ne.symm h4',Ne.symm h5',Ne.symm h6']
      have hf1:U1.coeff.support.filter (fun x↦x - (4*v+4*u) ∈ U1.coeff.support)={s+2*v+2*u}:=by
        ext z;rw[mem_filter,mem_singleton,hU1s];simp only[mem_insert,mem_singleton]
        constructor
        · rintro ⟨hz1,hz2⟩;rcases hz1 with rfl|rfl|rfl|rfl|rfl|rfl<;>rcases hz2 with h|h|h|h|h|h<;>first|rfl|omega
        · rintro rfl;exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),Or.inl (by omega)⟩
      have hf2:U1.coeff.support.filter (fun x↦x - (2*v+4*u) ∈ U1.coeff.support)={s+2*v+2*u,s+2*u}:=by
        ext z;rw[mem_filter,hU1s];simp only[mem_insert,mem_singleton]
        constructor
        · rintro ⟨hz1,hz2⟩;rcases hz1 with rfl|rfl|rfl|rfl|rfl|rfl<;>rcases hz2 with h|h|h|h|h|h <;>
            first|exact Or.inl rfl|exact Or.inr rfl|omega
        · rintro (rfl|rfl)
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),Or.inl (by omega)⟩
      rw[hf1,hf2,card_singleton,card_pair (by omega)];exact ⟨rfl,by decide⟩
  have hD0_at1:(D0*zjj A0+zjj D0*A0).coeff (4*v+4*u) +
      ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (4*v+4*u) =
      D0.coeff a0+D0.coeff (a0+2*v+2*u):=by
    rw[show 4*v+4*u=2*(2*v+2*u) by omega,zc8,
      coeff_add,zA,coeff_add,zA,
      zbp,zbo,zbp,zbo,hA0s,hAs,
      zgj _ (by omega) (by omega) (by omega),zgj _ (by omega) (by omega) (by omega),
      zge _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      zge _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw[hD0out (a0+2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u+2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u+2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0 - 2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u - 2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u - 2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+2*u+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0 - (2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v - (2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u - (2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+2*u - (2*v+2*u)) (by omega) (by omega) (by omega),
      show a0+(2*v+2*u)=a0+2*v+2*u by omega,
      show a0+2*v+2*u - (2*v+2*u)=a0 by omega]
    ring
  have hD0_at2:(D0*zjj A0+zjj D0*A0).coeff (2*v+4*u) +
      ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (2*v+4*u) =
      D0.coeff a0+D0.coeff (a0+2*v+2*u):=by
    rw[show 2*v+4*u=2*(v+2*u) by omega,zc8,
      coeff_add,zA,coeff_add,zA,
      zbp,zbo,zbp,zbo,hA0s,hAs,
      zgj _ (by omega) (by omega) (by omega),zgj _ (by omega) (by omega) (by omega),
      zge _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      zge _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw[hD0out (a0+2*(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u+2*(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u+2*(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0 - 2*(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u - 2*(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u - 2*(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u+(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+2*u+(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u+(v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0 - (v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v - (v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u - (v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u - (v+2*u)) (by omega) (by omega) (by omega),
      show a0+v+(v+2*u)=a0+2*v+2*u by omega,
      show a0+v+2*u - (v+2*u)=a0 by omega]
    ring
  have heq1:=congrArg (fun P : R1↦P.coeff (4*v+4*u)) hdiff_clean
  have heq2:=congrArg (fun P : R1↦P.coeff (2*v+4*u)) hdiff_clean
  simp only[coeff_add,zA,coeff_zero,Finsupp.zero_apply] at heq1 heq2
  have h1':(U1*zjj U1).coeff (4*v+4*u)+(V1*zjj V1).coeff (4*v+4*u) +
      ((D0*zjj A0+zjj D0*A0).coeff (4*v+4*u) +
       ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (4*v+4*u))=0:=by
    dsimp only[U1,V1];rw[coeff_add (D0*zjj A0),zA,←heq1];abel
  have h2':(U1*zjj U1).coeff (2*v+4*u)+(V1*zjj V1).coeff (2*v+4*u) +
      ((D0*zjj A0+zjj D0*A0).coeff (2*v+4*u) +
       ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (2*v+4*u))=0:=by
    dsimp only[U1,V1];rw[coeff_add (D0*zjj A0),zA,←heq2];abel
  rw[hU1_coeffs.1,hV1_zero (4*v+4*u) (by omega),hD0_at1,add_zero] at h1'
  rw[hU1_coeffs.2,hV1_zero (2*v+4*u) (by omega),hD0_at2,zero_add,zero_add] at h2'
  rw[h2',add_zero] at h1';exact one_ne_zero h1'
lemma zcg (A0 A1 D0 : R1) (a0 b0 u v : ℤ) (hu:0 < u) (hv:0 < v)
    (hA0p:A0=zS (a0+v) 1+zS (a0+v+u) 1+zS (a0+v+2*u) 1)
    (hA1p:A1=zS a0 1+zS (a0+2*v+2*u) 1)
    (hAs:(A0+A1).coeff.support={a0,a0+v,a0+v+u,a0+v+2*u,a0+2*v+2*u})
    (hD0sub:D0.coeff.support ⊆ A0.coeff.support)
    (hdiff_clean :
      let B2_std:R1:=zS b0 1+zS (b0+2*v+2*u) 1
      let B3_std:R1:=zS (b0+v) 1+zS (b0+v+2*u) 1
      (A0*zjj B2_std+A1*zjj B3_std)*zjj (A0*zjj B2_std+A1*zjj B3_std) +
      (A0*zjj B3_std+A1*zjj B2_std)*zjj (A0*zjj B3_std+A1*zjj B2_std) +
      (D0*zjj A0+zjj D0*A0) +
      (D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2=0) : False:=by
  set B2_std:R1:=zS b0 1+zS (b0+2*v+2*u) 1
  set B3_std:R1:=zS (b0+v) 1+zS (b0+v+2*u) 1
  set s:=a0 - b0
  have hA0s:A0.coeff.support={a0+v,a0+v+u,a0+v+2*u}:=by
    rw[hA0p];ext z;rw[mem_support_iff]
    simp only[coeff_add,zA,coeff_single,single_apply,
      mem_insert,mem_singleton]
    by_cases h1' : a0+v=z
    · subst h1';simp[show a0+v+u≠a0+v by omega,show a0+v+2*u≠a0+v by omega]
    · by_cases h2' : a0+v+u=z
      · subst h2';simp[h1',show a0+v+2*u≠a0+v+u by omega]
      · by_cases h3' : a0+v+2*u=z
        · subst h3';simp[h1',h2']
        · simp[h1',h2',h3',Ne.symm h1',Ne.symm h2',Ne.symm h3']
  have hD0out:∀ z : ℤ,z≠a0+v→ z≠a0+v+u→ z≠a0+v+2*u→D0.coeff z=0:=fun z h1' h2' h3' ↦
    notMem_support_iff.mp fun h↦by
      have:=hA0s ▸ hD0sub h;simp only[mem_insert,mem_singleton] at this
      rcases this with rfl|rfl|rfl<;>contradiction
  set U1:=A0*zjj B2_std+A1*zjj B3_std
  set V1:=A0*zjj B3_std+A1*zjj B2_std
  have hU1:U1=zS (s - v - u) 1+zS (s+v+u) 1:=by
    dsimp only[U1,B2_std,B3_std];rw[hA0p,hA1p];simp only[map_add,zcx]
    have hexp :
        (zS (a0+v) (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+v+2*u) 1) *
          (zS (-b0) 1+zS (-(b0+2*v+2*u)) 1) +
        (zS a0 1+zS (a0+2*v+2*u) 1) *
          (zS (-(b0+v)) 1+zS (-(b0+v+2*u)) 1) =
        (zS (a0+v+u) 1*zS (-(b0+2*v+2*u)) 1 +
         zS (a0+v+u) 1*zS (-b0) 1) +
        (zS (a0+v) 1*zS (-b0) 1 +
         zS (a0+2*v+2*u) 1*zS (-(b0+v+2*u)) 1) +
        (zS (a0+v+2*u) 1*zS (-b0) 1 +
         zS (a0+2*v+2*u) 1*zS (-(b0+v)) 1) +
        (zS (a0+v) 1*zS (-(b0+2*v+2*u)) 1 +
         zS a0 1*zS (-(b0+v+2*u)) 1) +
        (zS (a0+v+2*u) 1*zS (-(b0+2*v+2*u)) 1 +
         zS a0 1*zS (-(b0+v)) 1):=by ring
    rw[hexp];simp only[single_mul_single,mul_one]
    rw[show a0+v+u+-(b0+2*v+2*u)=s - v - u by omega,show a0+v+u+-b0=s+v+u by omega,
      show a0+v+-b0=s+v by omega,show a0+2*v+2*u+-(b0+v+2*u)=s+v by omega,
      show a0+v+2*u+-b0=s+v+2*u by omega,show a0+2*v+2*u+-(b0+v)=s+v+2*u by omega,
      show a0+v+-(b0+2*v+2*u)=s - v - 2*u by omega,show a0+-(b0+v+2*u)=s - v - 2*u by omega,
      show a0+v+2*u+-(b0+2*v+2*u)=s - v by omega,show a0+-(b0+v)=s - v by omega]
    simp[zgf]
  have hV1:V1=zS (s - 2*v - 2*u) 1+zS (s+2*v+2*u) 1 +
      zS (s - 2*u) 1+zS (s - u) 1 +
      zS (s+u) 1+zS (s+2*u) 1:=by
    dsimp only[V1,B2_std,B3_std];rw[hA0p,hA1p];simp only[map_add,zcx]
    have hexp :
        (zS (a0+v) (1:ZMod 2)+zS (a0+v+u) 1+zS (a0+v+2*u) 1) *
          (zS (-(b0+v)) 1+zS (-(b0+v+2*u)) 1) +
        (zS a0 1+zS (a0+2*v+2*u) 1) *
          (zS (-b0) 1+zS (-(b0+2*v+2*u)) 1) =
        (zS a0 1*zS (-(b0+2*v+2*u)) 1 +
         zS (a0+2*v+2*u) 1*zS (-b0) 1 +
         zS (a0+v) 1*zS (-(b0+v+2*u)) 1 +
         zS (a0+v+u) 1*zS (-(b0+v+2*u)) 1 +
         zS (a0+v+u) 1*zS (-(b0+v)) 1 +
         zS (a0+v+2*u) 1*zS (-(b0+v)) 1) +
        (zS (a0+v) 1*zS (-(b0+v)) 1 +
         zS (a0+v+2*u) 1*zS (-(b0+v+2*u)) 1) +
        (zS a0 1*zS (-b0) 1 +
         zS (a0+2*v+2*u) 1*zS (-(b0+2*v+2*u)) 1):=by ring
    rw[hexp];simp only[single_mul_single,mul_one]
    rw[show a0+-(b0+2*v+2*u)=s - 2*v - 2*u by omega,
      show a0+2*v+2*u+-b0=s+2*v+2*u by omega,
      show a0+v+-(b0+v+2*u)=s - 2*u by omega,
      show a0+v+u+-(b0+v+2*u)=s - u by omega,
      show a0+v+u+-(b0+v)=s+u by omega,
      show a0+v+2*u+-(b0+v)=s+2*u by omega,
      show a0+v+-(b0+v)=s by omega,show a0+v+2*u+-(b0+v+2*u)=s by omega,
      show a0+-b0=s by omega,show a0+2*v+2*u+-(b0+2*v+2*u)=s by omega]
    simp[zgf]
  have hU1_0:(U1*zjj U1).coeff (4*v+4*u)=0:=by
    rw[hU1,zdu]
    have hUs:(zS (s - v - u) (1:ZMod 2)+zS (s+v+u) 1).coeff.support={s - v - u,s+v+u}:=by
      ext z;rw[mem_support_iff,coeff_add,zA,
        coeff_single,coeff_single,single_apply,single_apply,
        mem_insert,mem_singleton]
      by_cases h1' : s - v - u=z
      · subst h1';simp[show s+v+u≠s - v - u by omega]
      · by_cases h2' : s+v+u=z
        · subst h2';simp[h1']
        · simp[h1',h2',Ne.symm h1',Ne.symm h2']
    have hflt:(zS (s - v - u) (1:ZMod 2)+zS (s+v+u) 1).coeff.support.filter
        (fun x↦x - (4*v+4*u) ∈ (zS (s - v - u) (1:ZMod 2)+zS (s+v+u) 1).coeff.support)=∅:=by
      ext z;rw[mem_filter,hUs];simp only[mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
      intro hz1 hz2;rcases hz1 with rfl|rfl<;>rcases hz2 with h|h<;>omega
    rw[hflt];simp
  have hV1_1:(V1*zjj V1).coeff (4*v+4*u)=1:=by
    rw[zdu]
    have hVs:V1.coeff.support={s - 2*v - 2*u,s+2*v+2*u,s - 2*u,s - u,s+u,s+2*u}:=by
      rw[hV1];ext z;rw[mem_support_iff]
      simp only[coeff_add,zA,coeff_single,single_apply,
        mem_insert,mem_singleton]
      by_cases h1' : s - 2*v - 2*u=z
      · subst h1';simp[show s+2*v+2*u≠s - 2*v - 2*u by omega,show s - 2*u≠s - 2*v - 2*u by omega,
          show s - u≠s - 2*v - 2*u by omega,show s+u≠s - 2*v - 2*u by omega,show s+2*u≠s - 2*v - 2*u by omega]
      · by_cases h2' : s+2*v+2*u=z
        · subst h2';simp[h1',show s - 2*u≠s+2*v+2*u by omega,show s - u≠s+2*v+2*u by omega,
            show s+u≠s+2*v+2*u by omega,show s+2*u≠s+2*v+2*u by omega]
        · by_cases h3' : s - 2*u=z
          · subst h3';simp[h1',h2',show s - u≠s - 2*u by omega,show s+u≠s - 2*u by omega,show s+2*u≠s - 2*u by omega]
          · by_cases h4' : s - u=z
            · subst h4';simp[h1',h2',h3',show s+u≠s - u by omega,show s+2*u≠s - u by omega]
            · by_cases h5' : s+u=z
              · subst h5';simp[h1',h2',h3',h4',show s+2*u≠s+u by omega]
              · by_cases h6' : s+2*u=z
                · subst h6';simp[h1',h2',h3',h4',h5']
                · simp[h1',h2',h3',h4',h5',h6',Ne.symm h1',Ne.symm h2',Ne.symm h3',Ne.symm h4',Ne.symm h5',Ne.symm h6']
    have hflt:V1.coeff.support.filter (fun x↦x - (4*v+4*u) ∈ V1.coeff.support)={s+2*v+2*u}:=by
      ext z;rw[mem_filter,mem_singleton,hVs];simp only[mem_insert,mem_singleton]
      constructor
      · rintro ⟨hz1,hz2⟩;rcases hz1 with rfl|rfl|rfl|rfl|rfl|rfl<;>rcases hz2 with h|h|h|h|h|h<;>first|rfl|omega
      · rintro rfl;exact ⟨Or.inr (Or.inl rfl),Or.inl (by omega)⟩
    rw[hflt,card_singleton];rfl
  have hD0_0:(D0*zjj A0+zjj D0*A0).coeff (4*v+4*u) +
      ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (4*v+4*u)=0:=by
    rw[show 4*v+4*u=2*(2*v+2*u) by omega,zc8,
      coeff_add,zA,coeff_add,zA,
      zbp,zbo,zbp,zbo,hA0s,hAs,
      zgj _ (by omega) (by omega) (by omega),zgj _ (by omega) (by omega) (by omega),
      zge _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      zge _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw[hD0out (a0+v+2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u+2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+2*u+2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v - 2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u - 2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+2*u - 2*(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+2*u+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u+(2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0 - (2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v - (2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+u - (2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+v+2*u - (2*v+2*u)) (by omega) (by omega) (by omega),
      hD0out (a0+2*v+2*u - (2*v+2*u)) (by omega) (by omega) (by omega)]
    simp
  have heq:=congrArg (fun P : R1↦P.coeff (4*v+4*u)) hdiff_clean
  simp only[coeff_add,zA,coeff_zero,Finsupp.zero_apply] at heq
  have h1':(U1*zjj U1).coeff (4*v+4*u)+(V1*zjj V1).coeff (4*v+4*u) +
      ((D0*zjj A0+zjj D0*A0).coeff (4*v+4*u) +
       ((D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2).coeff (4*v+4*u))=0:=by
    dsimp only[U1,V1];rw[coeff_add (D0*zjj A0),zA,←heq];abel
  rw[hU1_0,hV1_1,hD0_0,zero_add,add_zero] at h1';exact one_ne_zero h1'
lemma za3 (g:Fin 4→R3) (hg:zjs g)
    (h0:(g 0).coeff.support.card=3) (h1:(g 1).coeff.support.card=2)
    (h2:(g 2).coeff.support.card=2) (h3:(g 3).coeff.support.card=2)
    (hD1:zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)=0 ∨
           zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)=zjc 0 (g 1))
    (hD2:zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)=0 ∨
           zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)=zjc 0 (g 2))
    (hD3:zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)=0 ∨
           zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)=zjc 0 (g 3))
    (a0 b0 u v : ℤ) (hu:0 < u) (hv:0 < v)
    (hAs:(zjc 0 (g 0)+zjc 0 (g 1)).coeff.support={a0,a0+v,a0+v+u,a0+v+2*u,a0+2*v+2*u})
    (hBs:(zjc 0 (g 2)+zjc 0 (g 3)).coeff.support={b0,b0+v,b0+v+2*u,b0+2*v+2*u}) :
    False:=by
  have ⟨hdA,hdB⟩:=zj g hg
  have ⟨le0,_⟩:=zo 0 (g 0);have ⟨le1,_⟩:=zo 0 (g 1)
  have ⟨le2,_⟩:=zo 0 (g 2);have ⟨le3,_⟩:=zo 0 (g 3)
  have hA5:(zjc 0 (g 0)+zjc 0 (g 1)).coeff.support.card=5:=by
    rw[hAs,card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
      card_insert_of_notMem (by simp;omega),card_pair (by omega)]
  have hB4:(zjc 0 (g 2)+zjc 0 (g 3)).coeff.support.card=4:=by
    rw[hBs,card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
      card_pair (by omega)]
  have c0:(zjc 0 (g 0)).coeff.support.card=3:=by omega
  have c1:(zjc 0 (g 1)).coeff.support.card=2:=by omega
  have c2:(zjc 0 (g 2)).coeff.support.card=2:=by omega
  have c3:(zjc 0 (g 3)).coeff.support.card=2:=by omega
  set A0:=zjc 0 (g 0);set A1:=zjc 0 (g 1)
  set A2:=zjc 0 (g 2);set A3:=zjc 0 (g 3)
  set D0:=zib 1 (B 0 1) (g 0)+zib 2 (B 0 2) (g 0)
  set D1:=zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)
  set D2:=zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)
  set D3:=zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)
  set U:=A0*zjj A2+A1*zjj A3
  set V:=A0*zjj A3+A1*zjj A2
  obtain ⟨_,hA_split,hB_split⟩:=zbi g hg c0 c1 c2 c3 a0 b0 u v hu hv hAs hBs
  have hdiff:=zcj g hg;dsimp only at hdiff
  have hcancel_self:∀ P Q : R1,(P=0∨P=Q)→P*zjj Q+zjj P*Q=0:=by
    rintro P Q (rfl|h);· simp
    · rw[h,mul_comm (zjj Q) Q,zgf]
  have hz1:=hcancel_self D1 A1 hD1
  have hz2:=hcancel_self D2 A2 hD2
  have hz3:=hcancel_self D3 A3 hD3
  have hBcross:A2*zjj A3+zjj A2*A3=0:=by
    have haux:(zS b0 (1:ZMod 2)+zS (b0+2*v+2*u) 1) *
        zjj (zS (b0+v) 1+zS (b0+v+2*u) 1) +
        zjj (zS b0 1+zS (b0+2*v+2*u) 1) *
        (zS (b0+v) 1+zS (b0+v+2*u) 1)=0:=by
      simp only[map_add,zcx]
      rw[add_mul,mul_add,mul_add,add_mul,mul_add,mul_add]
      simp only[single_mul_single,mul_one]
      rw[show b0+-(b0+v)=-v by omega,show b0+-(b0+v+2*u)=-(v+2*u) by omega,
        show b0+2*v+2*u+-(b0+v)=v+2*u by omega,show b0+2*v+2*u+-(b0+v+2*u)=v by omega,
        show -b0+(b0+v)=v by omega,show -b0+(b0+v+2*u)=v+2*u by omega,
        show -(b0+2*v+2*u)+(b0+v)=-(v+2*u) by omega,show -(b0+2*v+2*u)+(b0+v+2*u)=-v by omega]
      trans ((zS (-v) (1:ZMod 2)+zS (-v) 1) +
          (zS (-(v+2*u)) 1+zS (-(v+2*u)) 1) +
          (zS (v+2*u) 1+zS (v+2*u) 1) +
          (zS v 1+zS v 1))
      · ring
      · simp[zgf]
    rcases hB_split with ⟨_,h2p,h3p⟩|⟨_,h2p,h3p⟩
    · dsimp only[A2,A3];rw[h2p,h3p];exact haux
    · dsimp only[A2,A3];rw[h2p,h3p];rw[←haux];ring
  have hzBsq:(D2+D3)*zjj (A2+A3)+zjj (D2+D3)*(A2+A3)=0:=by
    rcases hD2 with h2z|h2a<;>rcases hD3 with h3z|h3a
    · rw[h2z,h3z];simp
    · rw[h2z,h3a,zero_add,map_add,mul_add,mul_add]
      trans ((A3*zjj A2+zjj A3*A2)+(A3*zjj A3+zjj A3*A3))
      · ring
      · rw[show A3*zjj A2+zjj A3*A2=A2*zjj A3+zjj A2*A3 by ring,
          hBcross,mul_comm (zjj A3) A3,zgf,add_zero]
    · rw[h2a,h3z,add_zero,map_add,mul_add,mul_add]
      trans ((A2*zjj A3+zjj A2*A3)+(A2*zjj A2+zjj A2*A2))
      · ring
      · rw[hBcross,mul_comm (zjj A2) A2,zgf,add_zero]
    · rw[h2a,h3a,mul_comm (zjj (A2+A3)),zgf]
  have hAcross:A1*zjj A0+zjj A1*A0=0:=by
    rcases hA_split with ⟨_,_,h0p,h1p⟩|⟨_,_,h0p,h1p⟩
    · dsimp only[A0,A1];rw[h0p,h1p];simp only[map_add,zcx]
      rw[add_mul,mul_add,mul_add,mul_add,mul_add,add_mul,mul_add,mul_add,mul_add,mul_add]
      simp only[single_mul_single,mul_one]
      rw[show a0+v+-a0=v by omega,show a0+v+-(a0+v+u)=-u by omega,
        show a0+v+-(a0+2*v+2*u)=-(v+2*u) by omega,
        show a0+v+2*u+-a0=v+2*u by omega,show a0+v+2*u+-(a0+v+u)=u by omega,
        show a0+v+2*u+-(a0+2*v+2*u)=-v by omega,
        show -(a0+v)+a0=-v by omega,show -(a0+v)+(a0+v+u)=u by omega,
        show -(a0+v)+(a0+2*v+2*u)=v+2*u by omega,
        show -(a0+v+2*u)+a0=-(v+2*u) by omega,show -(a0+v+2*u)+(a0+v+u)=-u by omega,
        show -(a0+v+2*u)+(a0+2*v+2*u)=v by omega]
      trans ((zS v (1:ZMod 2)+zS v 1) +
          (zS (-v) 1+zS (-v) 1) +
          (zS u 1+zS u 1) +
          (zS (-u) 1+zS (-u) 1) +
          (zS (v+2*u) 1+zS (v+2*u) 1) +
          (zS (-(v+2*u)) 1+zS (-(v+2*u)) 1))
      · ring
      · simp[zgf]
    · dsimp only[A0,A1];rw[h0p,h1p];simp only[map_add,zcx]
      rw[add_mul,mul_add,mul_add,mul_add,mul_add,add_mul,mul_add,mul_add,mul_add,mul_add]
      simp only[single_mul_single,mul_one]
      rw[show a0+-(a0+v)=-v by omega,show a0+-(a0+v+u)=-(v+u) by omega,
        show a0+-(a0+v+2*u)=-(v+2*u) by omega,
        show a0+2*v+2*u+-(a0+v)=v+2*u by omega,show a0+2*v+2*u+-(a0+v+u)=v+u by omega,
        show a0+2*v+2*u+-(a0+v+2*u)=v by omega,
        show -a0+(a0+v)=v by omega,show -a0+(a0+v+u)=v+u by omega,
        show -a0+(a0+v+2*u)=v+2*u by omega,
        show -(a0+2*v+2*u)+(a0+v)=-(v+2*u) by omega,show -(a0+2*v+2*u)+(a0+v+u)=-(v+u) by omega,
        show -(a0+2*v+2*u)+(a0+v+2*u)=-v by omega]
      trans ((zS v (1:ZMod 2)+zS v 1) +
          (zS (-v) 1+zS (-v) 1) +
          (zS (v+u) 1+zS (v+u) 1) +
          (zS (-(v+u)) 1+zS (-(v+u)) 1) +
          (zS (v+2*u) 1+zS (v+2*u) 1) +
          (zS (-(v+2*u)) 1+zS (-(v+2*u)) 1))
      · ring
      · simp[zgf]
  have hzD1A:D1*zjj (A0+A1)+zjj D1*(A0+A1)=0:=by
    rcases hD1 with h1z|h1a
    · rw[h1z];simp
    · rw[h1a,map_add,mul_add,mul_add]
      trans ((A1*zjj A0+zjj A1*A0)+(A1*zjj A1+zjj A1*A1))
      · ring
      · rw[hAcross,mul_comm (zjj A1) A1,zgf,add_zero]
  have hdiff_clean:U*zjj U+V*zjj V +
      (D0*zjj A0+zjj D0*A0) +
      (D0*zjj (A0+A1)+zjj D0*(A0+A1)) ^ 2=0:=by
    have hre1:(D0+D1)*zjj (A0+A1)+zjj (D0+D1)*(A0+A1) =
        (D0*zjj (A0+A1)+zjj D0*(A0+A1))+(D1*zjj (A0+A1)+zjj D1*(A0+A1)):=by
      simp only[map_add];ring
    rw[hre1,hzD1A,add_zero,hzBsq,show (0:R1) ^ 2=0 by simp,add_zero] at hdiff
    have hre2:D0*zjj A0+zjj D0*A0+D1*zjj A1+zjj D1*A1 +
        D2*zjj A2+zjj D2*A2+D3*zjj A3+zjj D3*A3 =
        (D0*zjj A0+zjj D0*A0)+(D1*zjj A1+zjj D1*A1) +
        (D2*zjj A2+zjj D2*A2)+(D3*zjj A3+zjj D3*A3):=by ring
    rw[hre2,hz1,hz2,hz3,add_zero,add_zero,add_zero] at hdiff
    exact hdiff
  have hD0sub:D0.coeff.support ⊆ A0.coeff.support:=fun z hz↦by
    rcases mem_union.mp (support_add hz) with h1'|h2'
    · exact zb 1 (B 0 1) (g 0) (c0.trans h0.symm) h1'
    · exact zb 2 (B 0 2) (g 0) (c0.trans h0.symm) h2'
  set B2_std:R1:=zS b0 1+zS (b0+2*v+2*u) 1
  set B3_std:R1:=zS (b0+v) 1+zS (b0+v+2*u) 1
  have hUV_std:U*zjj U+V*zjj V =
      (A0*zjj B2_std+A1*zjj B3_std)*zjj (A0*zjj B2_std+A1*zjj B3_std) +
      (A0*zjj B3_std+A1*zjj B2_std)*zjj (A0*zjj B3_std+A1*zjj B2_std):=by
    rcases hB_split with ⟨_,h2p,h3p⟩|⟨_,h2p,h3p⟩
    · dsimp only[U,V,B2_std,B3_std,A2,A3];rw[h2p,h3p]
    · dsimp only[U,V,B2_std,B3_std,A2,A3];rw[h2p,h3p,add_comm]
  rw[hUV_std] at hdiff_clean
  rcases hA_split with ⟨_,_,hA0p,hA1p⟩|⟨_,_,hA0p,hA1p⟩
  · exact zb5 A0 A1 D0 a0 b0 u v hu hv hA0p hA1p hAs hD0sub hdiff_clean
  · exact zcg A0 A1 D0 a0 b0 u v hu hv hA0p hA1p hAs hD0sub hdiff_clean
lemma z9 (g:Fin 4→R3) (hg:zjs g)
    (h0:(g 0).coeff.support.card=1∨(g 0).coeff.support.card=3)
    (h1:(g 1).coeff.support.card=2)
    (h2:(g 2).coeff.support.card=2)
    (h3:(g 3).coeff.support.card=2)
    (hD1:zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)=0 ∨
           zib 1 (B 1 1) (g 1)+zib 2 (B 1 2) (g 1)=zjc 0 (g 1))
    (hD2:zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)=0 ∨
           zib 1 (B 2 1) (g 2)+zib 2 (B 2 2) (g 2)=zjc 0 (g 2))
    (hD3:zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)=0 ∨
           zib 1 (B 3 1) (g 3)+zib 2 (B 3 2) (g 3)=zjc 0 (g 3)) :
    (zjc 0 (g 1)=0∧zjc 0 (g 2)=0∧zjc 0 (g 3)=0) ∨
    (zhi 0 (B 1 0) (g 1)=0∧zhi 0 (B 2 0) (g 2)=1∧zhi 0 (B 3 0) (g 3)=1):=by
  have ⟨hdA,hdB⟩:=zj g hg
  have ⟨le0,m0⟩:=zo 0 (g 0)
  have ⟨le1,m1⟩:=zo 0 (g 1)
  have ⟨le2,m2⟩:=zo 0 (g 2)
  have ⟨le3,m3⟩:=zo 0 (g 3)
  have hsizes:=zb7 (zck g hg) (by rcases h0 with h|h<;>omega) (by omega) (by rcases h0 with h|h<;>omega)
  rcases hsizes with ⟨sA1,sB0⟩|⟨sA3,sB2⟩|⟨sA7,_⟩|⟨sA5,sB4⟩|⟨_,sB6⟩
  · left
    exact ⟨coeff_injective (support_eq_empty.mp (card_eq_zero.mp (by omega))),
           coeff_injective (support_eq_empty.mp (card_eq_zero.mp (by omega))),
           coeff_injective (support_eq_empty.mp (card_eq_zero.mp (by omega)))⟩
  · exact (zd6 g hg h0 h1 h2 h3 hD1 hD2 hD3 sA3 sB2).elim
  · rcases h0 with h|h<;>omega
  · have hg03:(g 0).coeff.support.card=3:=by rcases h0 with h|h<;>omega
    have c0:(zjc 0 (g 0)).coeff.support.card=3:=by omega
    have c1:(zjc 0 (g 1)).coeff.support.card=2:=by omega
    have c2:(zjc 0 (g 2)).coeff.support.card=2:=by omega
    have c3:(zjc 0 (g 3)).coeff.support.card=2:=by omega
    rcases zgg (zck g hg) sA5 sB4 with
      ⟨r,hr,a0,b0,d,hd,hAs,hBs⟩|⟨a0,b0,u,v,hu,hv,hAs,hBs⟩
    · have hsurv:=zeq g hg 5 3 2 2 2 zi0 zfv zch (by omega) (by omega)
        c0 c1 c2 c3 (fun c↦by fin_cases c<;>first|exact c0.trans hg03.symm|exact c1.trans h1.symm|exact c2.trans h2.symm|exact c3.trans h3.symm)
        r hr a0 b0 d hd (zg0 r hr) hAs hBs ze2
      have hA0e:=zeb g hg;have hA1o:=zfm g hg
      have hB2e:=zew g hg;have hB3o:=zfq g hg
      have hd_odd:d % 2=1:=by
        obtain ⟨x0,hx0⟩:=card_pos.mp (by omega : 0 < (zjc 0 (g 0)).coeff.support.card)
        obtain ⟨x1,hx1⟩:=card_pos.mp (by omega : 0 < (zjc 0 (g 1)).coeff.support.card)
        obtain ⟨z0,_,rfl⟩:=mem_map.mp ((hAs x0).mp (zce g hg hx0))
        obtain ⟨z1,_,rfl⟩:=mem_map.mp ((hAs x1).mp (zbj g hg hx1))
        have e0:=hA0e _ hx0;have o1:=hA1o _ hx1
        rcases emod_two_eq_zero_or_one d with hde|hdo
        · have m0':(d*z0) % 2=0:=by rw[Int.mul_emod,hde];simp
          have m1':(d*z1) % 2=0:=by rw[Int.mul_emod,hde];simp
          omega
        · exact hdo
      have hmul_odd:∀ z : ℤ,(d*z) % 2=z % 2:=fun z↦by rw[Int.mul_emod,hd_odd,one_mul,Int.emod_emod]
      set prof:=zhz 5 r (a0 % 2) (b0 % 2)
      have hsupp_from_A:∀ (S:List ℤ) (isOdd:Bool) (P:R1),
          (∀ x ∈ P.coeff.support,x % 2=if isOdd then 1 else 0) →
          (∀ x : ℤ,x ∈ P.coeff.support↔x ∈ S.map (fun z↦a0+d*z)) →
          ∀ x1 x2 : ℤ,S=[x1,x2]→P.coeff.support={a0+d*x1,a0+d*x2}:=by
        intro S _ P _ hiff x1 x2 hSeq;ext z;rw[hiff,hSeq];simp
      have hsupp_from_B:∀ (S:List ℤ) (P:R1),
          (∀ x : ℤ,x ∈ P.coeff.support↔x ∈ S.map (fun z↦b0+d*z)) →
          ∀ x1 x2 : ℤ,S=[x1,x2]→P.coeff.support={b0+d*x1,b0+d*x2}:=by
        intro S P hiff x1 x2 hSeq;ext z;rw[hiff,hSeq];simp
      have hiff1:∀ x : ℤ,x ∈ (zjc 0 (g 1)).coeff.support↔x ∈ prof.2.1.map (fun z↦a0+d*z):=by
        intro x;constructor
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hAs x).mp (zbj g hg hx))
          have:=hA1o _ hx;have:=hmul_odd z
          exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
          obtain ⟨hzA,hzpar⟩:=List.mem_filter.mp hz;simp only[bne_iff_ne,ne_eq] at hzpar;have:=hmul_odd z
          exact (mem_union.mp (support_add ((hAs _).mpr (mem_map.mpr ⟨z,hzA,rfl⟩)))).resolve_left
            fun h↦by have:=hA0e _ h;omega
      have hiff2:∀ x : ℤ,x ∈ (zjc 0 (g 2)).coeff.support↔x ∈ prof.2.2.1.map (fun z↦b0+d*z):=by
        intro x;constructor
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hBs x).mp (zcf g hg hx))
          have:=hB2e _ hx;have:=hmul_odd z
          exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
          obtain ⟨hzB,hzpar⟩:=List.mem_filter.mp hz;simp only[beq_iff_eq] at hzpar;have:=hmul_odd z
          exact (mem_union.mp (support_add ((hBs _).mpr (mem_map.mpr ⟨z,hzB,rfl⟩)))).resolve_right
            fun h↦by have:=hB3o _ h;omega
      have hiff3:∀ x : ℤ,x ∈ (zjc 0 (g 3)).coeff.support↔x ∈ prof.2.2.2.map (fun z↦b0+d*z):=by
        intro x;constructor
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hBs x).mp (zbg g hg hx))
          have:=hB3o _ hx;have:=hmul_odd z
          exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
          obtain ⟨hzB,hzpar⟩:=List.mem_filter.mp hz;simp only[bne_iff_ne,ne_eq] at hzpar;have:=hmul_odd z
          exact (mem_union.mp (support_add ((hBs _).mpr (mem_map.mpr ⟨z,hzB,rfl⟩)))).resolve_left
            fun h↦by have:=hB2e _ h;omega
      have hiff0:∀ x : ℤ,x ∈ (zjc 0 (g 0)).coeff.support↔x ∈ prof.1.map (fun z↦a0+d*z):=by
        intro x;constructor
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp ((hAs x).mp (zce g hg hx))
          have:=hA0e _ hx;have:=hmul_odd z
          exact mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp;omega⟩,rfl⟩
        · intro hx;obtain ⟨z,hz,rfl⟩:=mem_map.mp hx
          obtain ⟨hzA,hzpar⟩:=List.mem_filter.mp hz;simp only[beq_iff_eq] at hzpar;have:=hmul_odd z
          exact (mem_union.mp (support_add ((hAs _).mpr (mem_map.mpr ⟨z,hzA,rfl⟩)))).resolve_right
            fun h↦by have:=hA1o _ h;omega
      simp only[zch,mem_cons,not_mem_nil,or_false] at hsurv
      have hkill_uvd:prof.1=[0,2,4]→ prof.2.1=[1,3] →
          (prof.2.2.1=[0,4]∧prof.2.2.2=[1,3]∨prof.2.2.1=[1,3]∧prof.2.2.2=[0,4])→False:=by
        intro hp0 hp1 hp23
        refine za3 g hg hg03 h1 h2 h3 hD1 hD2 hD3 a0 b0 d d hd hd ?_ ?_
        · ext x;constructor
          · intro hx;rcases mem_union.mp (support_add hx) with hx0|hx1
            · change x ∈ (zjc 0 (g 0)).coeff.support at hx0
              rw[hiff0,hp0] at hx0;simp only[map_cons,map_nil,mem_cons,not_mem_nil,or_false] at hx0
              simp only[mem_insert,mem_singleton];rcases hx0 with rfl|rfl|rfl <;>
                [exact Or.inl (by ring);exact Or.inr (Or.inr (Or.inl (by ring)));exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))]
            · change x ∈ (zjc 0 (g 1)).coeff.support at hx1
              rw[hiff1,hp1] at hx1;simp only[map_cons,map_nil,mem_cons,not_mem_nil,or_false] at hx1
              simp only[mem_insert,mem_singleton];rcases hx1 with rfl|rfl <;>
                [exact Or.inr (Or.inl (by ring));exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))]
          · intro hx;simp only[mem_insert,mem_singleton] at hx
            rcases hx with rfl|rfl|rfl|rfl|rfl
            · exact zce g hg ((hiff0 _).mpr (by rw[hp0];simp))
            · exact zbj g hg ((hiff1 _).mpr (by rw[hp1];simp))
            · exact zce g hg ((hiff0 _).mpr (by rw[hp0];simp;right;left;ring))
            · exact zbj g hg ((hiff1 _).mpr (by rw[hp1];simp;right;ring))
            · exact zce g hg ((hiff0 _).mpr (by rw[hp0];simp;right;right;ring))
        · ext x;constructor
          · intro hx;rcases mem_union.mp (support_add hx) with hx2|hx3
            · change x ∈ (zjc 0 (g 2)).coeff.support at hx2
              rw[hiff2] at hx2;rcases hp23 with ⟨h2e,_⟩|⟨h2e,_⟩<;>rw[h2e] at hx2 <;>
                simp only[map_cons,map_nil,mem_cons,not_mem_nil,or_false] at hx2 <;>
                simp only[mem_insert,mem_singleton]<;>omega
            · change x ∈ (zjc 0 (g 3)).coeff.support at hx3
              rw[hiff3] at hx3;rcases hp23 with ⟨_,h3e⟩|⟨_,h3e⟩<;>rw[h3e] at hx3 <;>
                simp only[map_cons,map_nil,mem_cons,not_mem_nil,or_false] at hx3 <;>
                simp only[mem_insert,mem_singleton]<;>omega
          · intro hx;simp only[mem_insert,mem_singleton] at hx
            rcases hp23 with ⟨h2e,h3e⟩|⟨h2e,h3e⟩<;>rcases hx with rfl|rfl|rfl|rfl
            · exact zcf g hg ((hiff2 _).mpr (by rw[h2e];simp))
            · exact zbg g hg ((hiff3 _).mpr (by rw[h3e];simp))
            · exact zbg g hg ((hiff3 _).mpr (by rw[h3e];simp;right;ring))
            · exact zcf g hg ((hiff2 _).mpr (by rw[h2e];simp;right;ring))
            · exact zbg g hg ((hiff3 _).mpr (by rw[h3e];simp))
            · exact zcf g hg ((hiff2 _).mpr (by rw[h2e];simp))
            · exact zcf g hg ((hiff2 _).mpr (by rw[h2e];simp;right;ring))
            · exact zbg g hg ((hiff3 _).mpr (by rw[h3e];simp;right;ring))
      have hray1_fin:∀ x1 y1 x2 y2 x3 y3 : ℤ,
          prof.2.1=[x1,y1]→ prof.2.2.1=[x2,y2]→ prof.2.2.2=[x3,y3] →
          y1 - x1=4→ y2 - x2=2→ y3 - x3=2 →
          zhi 0 (B 1 0) (g 1)=0∧zhi 0 (B 2 0) (g 2)=1∧zhi 0 (B 3 0) (g 3)=1:=by
        intro x1 y1 x2 y2 x3 y3 hp1 hp2 hp3 hd1 hd2 hd3
        have s1:=hsupp_from_A _ true _ hA1o hiff1 x1 y1 hp1
        have s2:=hsupp_from_B _ _ hiff2 x2 y2 hp2
        have s3:=hsupp_from_B _ _ hiff3 x3 y3 hp3
        have hlt1:a0+d*x1 < a0+d*y1:=by
          rw[show y1=x1+4 by omega,show a0+d*(x1+4)=a0+d*x1+4*d by ring];omega
        have hlt2:b0+d*x2 < b0+d*y2:=by
          rw[show y2=x2+2 by omega,show b0+d*(x2+2)=b0+d*x2+2*d by ring];omega
        have hlt3:b0+d*x3 < b0+d*y3:=by
          rw[show y3=x3+2 by omega,show b0+d*(x3+2)=b0+d*x3+2*d by ring];omega
        have hm1:(a0+d*y1 - (a0+d*x1)) % 4=0:=by
          rw[show y1=x1+4 by omega,show a0+d*(x1+4) - (a0+d*x1)=4*d by ring];omega
        have hm2:¬(b0+d*y2 - (b0+d*x2)) % 4=0:=by
          rw[show y2=x2+2 by omega,show b0+d*(x2+2) - (b0+d*x2)=2*d by ring];omega
        have hm3:¬(b0+d*y3 - (b0+d*x3)) % 4=0:=by
          rw[show y3=x3+2 by omega,show b0+d*(x3+2) - (b0+d*x3)=2*d by ring];omega
        refine ⟨?_,?_,?_⟩
        · rw[z6 0 (B 1 0) (zez 1 0) h1 (fun x hx↦hg.1 1 x hx 0) s1 hlt1.ne,if_pos hm1]
        · rw[z6 0 (B 2 0) (zez 2 0) h2 (fun x hx↦hg.1 2 x hx 0) s2 hlt2.ne,if_neg hm2]
        · rw[z6 0 (B 3 0) (zez 3 0) h3 (fun x hx↦hg.1 3 x hx 0) s3 hlt3.ne,if_neg hm3]
      rcases hsurv with hp|hp|hp|hp|hp|hp
      · exact (hkill_uvd (by rw[hp]) (by rw[hp]) (Or.inl ⟨by rw[hp],by rw[hp]⟩)).elim
      · exact (hkill_uvd (by rw[hp]) (by rw[hp]) (Or.inr ⟨by rw[hp],by rw[hp]⟩)).elim
      · exact Or.inr (hray1_fin 1 5 0 2 3 5 (by rw[hp]) (by rw[hp]) (by rw[hp]) (by omega) (by omega) (by omega))
      · exact Or.inr (hray1_fin 1 5 3 5 0 2 (by rw[hp]) (by rw[hp]) (by rw[hp]) (by omega) (by omega) (by omega))
      · exact Or.inr (hray1_fin 0 4 0 2 3 5 (by rw[hp]) (by rw[hp]) (by rw[hp]) (by omega) (by omega) (by omega))
      · exact Or.inr (hray1_fin 0 4 3 5 0 2 (by rw[hp]) (by rw[hp]) (by rw[hp]) (by omega) (by omega) (by omega))
    · exact (za3 g hg hg03 h1 h2 h3 hD1 hD2 hD3 a0 b0 u v hu hv hAs hBs).elim
  · omega
theorem zam (f:Fin 4→R3) (hf:zjs f)
    (h0:(f 0).coeff.support.card=1∨(f 0).coeff.support.card=3)
    (h1:(f 1).coeff.support.card=2)
    (h2:(f 2).coeff.support.card=2)
    (h3:(f 3).coeff.support.card=2) : False:=by
  set gy:=zhy f
  set gz:=zhy (zh1 f)
  have hgy:zjs gy:=zel f hf
  have hgz:zjs gz:=zel _ (zem f hf)
  have h12c:=zfc f
  have cy0:(gy 0).coeff.support.card=(f 0).coeff.support.card:=h12c.1
  have cy1:(gy 1).coeff.support.card=2:=h12c.2.1.trans h2
  have cy2:(gy 2).coeff.support.card=2:=h12c.2.2.1.trans h1
  have cy3:(gy 3).coeff.support.card=2:=h12c.2.2.2.trans h3
  have h23c:=ze3 f
  have h12c2:=zfc (zh1 f)
  have cz0:(gz 0).coeff.support.card=(f 0).coeff.support.card:=h12c2.1.trans h23c.1
  have cz1:(gz 1).coeff.support.card=2:=h12c2.2.1.trans (h23c.2.2.1.trans h3)
  have cz2:(gz 2).coeff.support.card=2:=h12c2.2.2.1.trans (h23c.2.1.trans h1)
  have cz3:(gz 3).coeff.support.card=2:=h12c2.2.2.2.trans (h23c.2.2.2.trans h2)
  have ⟨hs1_xy,hs1_yz⟩:=zbk f hf h0 h1 h2 h3
  have ⟨hs2_yx,hs2_xz⟩:=zbk gy hgy (by rw[cy0];exact h0) cy1 cy2 cy3
  have ⟨hs3_zx,hs3_xy⟩:=zbk gz hgz (by rw[cz0];exact h0) cz1 cz2 cz3
  have ht2:=zai f hf 1 (by decide)
    (by rw[show Equiv.swap (1:Fin 4) 2 1=2 by decide];omega)
  have hs2_xy:zhi 0 (B 2 0) (f 2)=zhi 1 (B 2 1) (f 2):=by
    have h1':=ht2.1;have h2':=ht2.2.1;simp only[swap_apply_def,ite_true] at h1' h2'
    exact h2'.symm.trans (hs2_yx.symm.trans h1')
  have hs2_yz:zhi 1 (B 2 1) (f 2)=zhi 2 (B 2 2) (f 2):=by
    have h1':=ht2.1;have h2':=ht2.2.2;simp only[swap_apply_def,ite_true] at h1' h2'
    exact h1'.symm.trans (hs2_yx.trans (hs2_xz.trans h2'))
  have ht3_1:=zai (zh1 f) (zem f hf) 1 (by decide)
    (by rw[show Equiv.swap (1:Fin 4) 2 1=2 by decide,h23c.2.2.1];omega)
  have ht3_2:=zaq f hf 2 (by decide)
    (by rw[show Equiv.swap (2:Fin 4) 3 2=3 by decide];omega)
  have hs3_xz:zhi 0 (B 3 0) (f 3)=zhi 2 (B 3 2) (f 3):=by
    have a1:=ht3_1.1;have a2:=ht3_1.2.1;have b1:=ht3_2.1;have b2:=ht3_2.2.1
    simp only[swap_apply_def,ite_true] at a1 a2 b1 b2
    exact b1.symm.trans (a2.symm.trans (hs3_zx.symm.trans (a1.trans b2)))
  have hs3_yz:zhi 1 (B 3 1) (f 3)=zhi 2 (B 3 2) (f 3):=by
    have a1:=ht3_1.1;have a3:=ht3_1.2.2;have b2:=ht3_2.2.1;have b3:=ht3_2.2.2
    simp only[swap_apply_def,ite_true] at a1 a3 b2 b3
    exact b3.symm.trans (a3.symm.trans (hs3_xy.symm.trans (hs3_zx.symm.trans (a1.trans b2))))
  have hs3_xy':zhi 0 (B 3 0) (f 3)=zhi 1 (B 3 1) (f 3):=hs3_xz.trans hs3_yz.symm
  have hD_f1:=zaf 1 h1 hs1_yz
  have hD_f2:=zaf 2 h2 hs2_yz
  have hD_f3:=zaf 3 h3 hs3_yz
  have hD_gy1:=zaf 1 cy1 hs2_xz
  have hD_gy2:=zaf 2 cy2 (by
    have t:=zai f hf 2 (by decide)
      (by rw[show Equiv.swap (1:Fin 4) 2 2=1 by decide];omega)
    have t1:=t.2.1;have t2:=t.2.2;simp only[swap_apply_def,show (2:Fin 4)≠1 by decide,ite_false,ite_true] at t1 t2
    exact t1.trans (hs1_xy.trans (hs1_yz.trans t2.symm)))
  have hD_gy3:=zaf 3 cy3 (by
    have t:=zai f hf 3 (by decide)
      (by rw[show Equiv.swap (1:Fin 4) 2 3=3 by decide];omega)
    have t1:=t.2.1;have t2:=t.2.2;simp only[swap_apply_def,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,ite_false] at t1 t2
    exact t1.trans (hs3_xz.trans t2.symm))
  have hD_gz1:=zaf 1 cz1 hs3_xy
  have hD_gz2:=zaf 2 cz2 (by
    have t1:=zai (zh1 f) (zem f hf) 2 (by decide)
      (by rw[show Equiv.swap (1:Fin 4) 2 2=1 by decide,h23c.2.1];omega)
    have t2:=zaq f hf 1 (by decide)
      (by rw[show Equiv.swap (2:Fin 4) 3 1=1 by decide];omega)
    have a1:=t1.2.1;have a2:=t1.2.2;have b1:=t2.1;have b2:=t2.2.2
    simp only[swap_apply_def,show (2:Fin 4)≠1 by decide,show (1:Fin 4)≠2 by decide,show (1:Fin 4)≠3 by decide,ite_false,ite_true] at a1 a2 b1 b2
    exact a1.trans (b1.trans (hs1_xy.trans (b2.symm.trans a2.symm))))
  have hD_gz3:=zaf 3 cz3 (by
    have t1:=zai (zh1 f) (zem f hf) 3 (by decide)
      (by rw[show Equiv.swap (1:Fin 4) 2 3=3 by decide,h23c.2.2.2];omega)
    have t2:=zaq f hf 3 (by decide)
      (by rw[show Equiv.swap (2:Fin 4) 3 3=2 by decide];omega)
    have a1:=t1.2.1;have a2:=t1.2.2;have b1:=t2.1;have b2:=t2.2.2
    simp only[swap_apply_def,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,ite_false,ite_true] at a1 a2 b1 b2
    exact a1.trans (b1.trans (hs2_xy.trans (b2.symm.trans a2.symm))))
  have hcl_x:=z9 f hf h0 h1 h2 h3 hD_f1 hD_f2 hD_f3
  have hcl_y:=z9 gy hgy (by rw[cy0];exact h0) cy1 cy2 cy3 hD_gy1 hD_gy2 hD_gy3
  have hcl_z:=z9 gz hgz (by rw[cz0];exact h0) cz1 cz2 cz3 hD_gz1 hD_gz2 hD_gz3
  rcases hcl_x with ⟨hx1,_,_⟩|⟨_,hsig2x,_⟩
  ·
    have hsig1x:zhi 0 (B 1 0) (f 1)=0:=zz 0 (B 1 0) h1 hx1
    have hsig1y:zhi 1 (B 1 1) (f 1)=0:=hs1_xy.symm.trans hsig1x
    have hsig1z:zhi 2 (B 1 2) (f 1)=0:=hs1_yz.symm.trans hsig1y
    have hy1:zjc 1 (f 1)=0:=by
      rcases hcl_y with ⟨_,hgy2z,_⟩|⟨_,hgy2s,_⟩
      · have heq:=zdx f 2
        simp only[swap_apply_def,show (2:Fin 4)≠1 by decide,ite_false,ite_true] at heq
        exact heq.symm.trans hgy2z
      · have t:=(zai f hf 2 (by decide)
          (by rw[show Equiv.swap (1:Fin 4) 2 2=1 by decide];omega)).1
        simp only[swap_apply_def,show (2:Fin 4)≠1 by decide,ite_false,ite_true] at t
        rw[t,hsig1y] at hgy2s;exact absurd hgy2s zero_ne_one
    have hz1:zjc 2 (f 1)=0:=by
      rcases hcl_z with ⟨_,hgz2z,_⟩|⟨_,hgz2s,_⟩
      · have heq:zjc 0 (gz 2)=zjj (zjc 2 (f 1)):=by
          dsimp only[gz];rw[zdx,show Equiv.swap (1:Fin 4) 2 2=1 by decide,
            zd0,show Equiv.swap (2:Fin 4) 3 1=1 by decide]
        rw[heq] at hgz2z
        have:=congrArg zjj hgz2z;rwa [zf1,map_zero] at this
      · have t1:=(zai (zh1 f) (zem f hf) 2 (by decide)
          (by rw[show Equiv.swap (1:Fin 4) 2 2=1 by decide,h23c.2.1];omega)).1
        have t2:=(zaq f hf 1 (by decide)
          (by rw[show Equiv.swap (2:Fin 4) 3 1=1 by decide];omega)).2.1
        simp only[swap_apply_def,show (2:Fin 4)≠1 by decide,show (1:Fin 4)≠2 by decide,show (1:Fin 4)≠3 by decide,ite_false,ite_true] at t1 t2
        rw[t1,t2,hsig1z] at hgz2s;exact absurd hgz2s zero_ne_one
    exact za h1 hx1 hy1 hz1
  ·
    have hsig2y:zhi 1 (B 2 1) (f 2)=1:=hs2_xy.symm.trans hsig2x
    have hgy1_sig:zhi 0 (B 1 0) (gy 1)=1:=by
      have t:=ht2.1;simp only[swap_apply_def,ite_true] at t;exact t.trans hsig2y
    rcases hcl_y with ⟨hgy1z,_,_⟩|⟨hgy1s,_,_⟩
    · have:=zz 0 (B 1 0) cy1 hgy1z
      rw[hgy1_sig] at this;exact one_ne_zero this
    · rw[hgy1_sig] at hgy1s;exact one_ne_zero hgy1s
theorem H1_proof :
    ∀ f : Fin 4→R3,
      (∀ i x,x ∈ (f i).coeff.support→∀ k,x k % 2=B i k) →
      let n:=∑ i,(f i).coeff.support.card
      2≤ n→ n≤10 →
      (M f).det.coeff.support.card≠1:=by
  intro f hpar n h2le hle10 hcard1
  have hf:zjs f:=⟨hpar,zv f hcard1⟩
  have ⟨hn2,hn3,hn4,hn6,hn8,hn10⟩:=zaa f hf
  have hn5:n≠5:=fun h5↦zgt f hf h5
  have hn79:n=7∨n=9:=by omega
  obtain ⟨g,hg,hsum,o0,e1,e2,e3,h32,h21⟩:=zd1 f hf
  rw[Fin.sum_univ_four] at hsum
  have hsum_eq:(g 0).coeff.support.card+(g 1).coeff.support.card+(g 2).coeff.support.card+(g 3).coeff.support.card=n:=hsum
  by_cases hg3 : (g 3).coeff.support.card=0
  · have hf3:g 3=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp hg3))
    by_cases hg2 : (g 2).coeff.support.card=0
    · have hf2:g 2=0:=coeff_injective (support_eq_empty.mp (card_eq_zero.mp hg2))
      have h1:=zbn g hg hf2 hf3
      omega
    · by_cases hg0 : (g 0).coeff.support.card=1
      · exact zbe g hg hf3
          (fun h↦by
            have h1z:(g 1).coeff.support.card=0:=by simp[h]
            omega)
          (fun h↦hg2 (by simp[h])) hg0
      ·
        have h2_eq:(g 2).coeff.support.card=2:=by omega
        have h01:((g 0).coeff.support.card=3∧(g 1).coeff.support.card=2) ∨
            ((g 0).coeff.support.card=5∧(g 1).coeff.support.card=2) ∨
            ((g 0).coeff.support.card=3∧(g 1).coeff.support.card=4):=by omega
        exact zq g hg hf3 h2_eq h01
  ·
    have h3_eq:(g 3).coeff.support.card=2:=by omega
    have h2_eq:(g 2).coeff.support.card=2:=by omega
    by_cases h1_eq : (g 1).coeff.support.card=2
    · have h0_eq:(g 0).coeff.support.card=1∨(g 0).coeff.support.card=3:=by omega
      exact zam g hg h0_eq h1_eq h2_eq h3_eq
    · have h0_eq:(g 0).coeff.support.card=1:=by omega
      have h1_4:(g 1).coeff.support.card=4:=by omega
      exact zfb g hg h0_eq h1_4 h2_eq h3_eq
end OMA_H1_Work
theorem OMA.solution : OMA.R_mo_513417_R1.H1 := by
  exact OMA_H1_Work.H1_proof
