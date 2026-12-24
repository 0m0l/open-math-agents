import OMAReductions.R_arxiv_1806_07720_R1_H2_R2

/- Credit: Astra 6.3 Medium.
The diagonal case of loose quadrangles, after Gyárfás and Raeisi,
Electronic Journal of Combinatorics 19(2) (2012), P30, Lemma 7 and
Theorem 9. We use a different closing argument. For each of two disjoint
mixed blocks, take a transversal meeting either colour exactly once.
Switch the free slots by one point at a time. Complementary slot choices
force opposite colours, so each family is monochromatic. A third kind
of transversal then conflicts with one of the two families. -/

open Finset OMA.S_arxiv_1806_07720
namespace Loose
variable {N k : ℕ}

abbrev Vert (N : ℕ) := Fin N
abbrev Edge (N : ℕ) := Finset (Fin N)
abbrev Colour (N : ℕ) := Edge N → Bool
def block (d : ℕ) (f : ℕ → Fin N) (A : Edge N) (x : Fin N) :=
  Set.InjOn f (Set.Iio d) ∧ (range d).image f = A ∧ f 0 = x

lemma enumerate {A : Edge N} {d : ℕ} (h : A.card=d) {x : Fin N} (m : x∈A) :
    ∃ f, block d f A x := by
  have pos : 0<d := h ▸ card_pos.mpr ⟨x,m⟩
  let e := Fintype.equivFinOfCardEq (show Fintype.card A = d by simpa using h)
  let u : Fin d := ⟨0,pos⟩
  let g := (Equiv.swap u (e ⟨x,m⟩)).trans e.symm
  let f (j : ℕ) := if p : j<d then (g ⟨j,p⟩).val else x
  refine ⟨f,?_,?_,?_⟩
  · intro i p j q z
    simp only [Set.mem_Iio] at p q
    simp only [f,dif_pos p,dif_pos q] at z
    exact congrArg Fin.val (g.injective (Subtype.ext z))
  · ext y
    constructor
    · intro z
      obtain ⟨j,e,rfl⟩ := mem_image.mp z
      simp only [f,dif_pos (mem_range.mp e)]
      exact (g ⟨j,mem_range.mp e⟩).prop
    · intro z
      obtain ⟨j,hj⟩ := g.surjective ⟨y,z⟩
      exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,by simp [f,j.isLt,hj]⟩
  · change f u.val = x
    simp [f,g,u,pos]

def cat (d : ℕ) (f g : ℕ → Fin N) (j : ℕ) :=
  if j < d then f j else g (j-d)

lemma join {A B : Edge N} {d e : ℕ} {x y : Fin N} {f g : ℕ → Fin N}
    (p : 0 < d) (a : block d f A x) (b : block e g B y) (s : Disjoint A B) :
    block (d+e) (cat d f g) (A∪B) x := by
  obtain ⟨af,rfl,xh⟩ := a
  obtain ⟨bg,rfl,yh⟩ := b
  have ne {i j} (hi : i < d) (hj : j < e) : f i ≠ g j := by
    intro q
    exact disjoint_left.mp s (mem_image.mpr ⟨i,mem_range.mpr hi,q⟩)
      (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  refine ⟨?_,?_,by simp [cat,p,xh]⟩
  · intro i l j r h
    simp only [Set.mem_Iio] at l r
    unfold cat at h
    split_ifs at h with u v w
    · exact af u v h
    · exact False.elim (ne u (by omega : j-d<e) h)
    · exact False.elim (ne w (by omega : i-d<e) h.symm)
    · have := bg (show i-d < e by omega) (show j-d < e by omega) h
      omega
  · ext z
    simp only [mem_image,mem_range,mem_union]
    constructor
    · rintro ⟨i,m,rfl⟩
      unfold cat
      split
      · exact Or.inl ⟨i,by omega,rfl⟩
      · exact Or.inr ⟨i-d,by omega,rfl⟩
    · rintro (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
      · exact ⟨i,by omega,if_pos m⟩
      · exact ⟨d+i,by omega,by simp [cat]⟩


def clear (N k : ℕ) (c : Colour N) := ∀ b, ¬ HasCycle N k 4 c b

variable {c : Colour N} {b : Bool} {A B C D : Edge N}

lemma four {d : ℕ} (p : 0 < d) (h : clear N (d+1) c)
    (a : A.card=d+1) (b' : B.card=d+1) (c' : C.card=d+1) (e : D.card=d+1)
    (ac : Disjoint A C) (bd : Disjoint B D)
    {x y z w : Fin N} (ax : A ∩ D = {x}) (ay : A ∩ B = {y})
    (bz : B ∩ C = {z}) (cw : C ∩ D = {w})
    (ca : c A=b) (cb : c B=b) (cc : c C=b) (cd : c D=b) : False := by
  have mem {E F : Edge N} {u} (s : E∩F={u}) : u∈E ∧ u∈F :=
    mem_inter.mp (by rw [s];simp)
  have xx := mem ax
  have yy := mem ay
  have zz := mem bz
  have ww := mem cw
  have one {E F : Edge N} {u} (s : E∩F={u}) : Disjoint (E.erase u) F := by
    apply disjoint_left.mpr
    intro v r t
    have q := mem_inter.mpr ⟨(mem_erase.mp r).2,t⟩
    rw [s,mem_singleton] at q
    exact (mem_erase.mp r).1 q
  have sub {E F : Edge N} {u v : Fin N} (s : Disjoint E F) :
      Disjoint (E.erase u) (F.erase v) := s.mono (erase_subset _ _) (erase_subset _ _)
  have pair {E F : Edge N} {u v : Fin N} (s : E∩F={u}) :
      Disjoint (E.erase u) (F.erase v) := (one s).mono_right (erase_subset _ _)
  have ax' : x ∈ A.erase y := mem_erase.mpr
    ⟨fun e => disjoint_left.mp bd (e.symm ▸ yy.2) xx.2,xx.1⟩
  have by' : y ∈ B.erase z := mem_erase.mpr
    ⟨fun e => disjoint_left.mp ac yy.1 (e.symm ▸ zz.2),yy.2⟩
  have cz' : z ∈ C.erase w := mem_erase.mpr
    ⟨fun e => disjoint_left.mp bd zz.1 (e.symm ▸ ww.2),zz.2⟩
  have dw' : w ∈ D.erase x := mem_erase.mpr
    ⟨fun e => disjoint_left.mp ac (e.symm ▸ xx.1) ww.1,ww.2⟩
  obtain ⟨f,s⟩ := enumerate (by rw [card_erase_of_mem yy.1,a,Nat.add_sub_cancel] : (A.erase y).card=d) ax'
  obtain ⟨g,t⟩ := enumerate (by rw [card_erase_of_mem zz.1,b',Nat.add_sub_cancel] : (B.erase z).card=d) by'
  obtain ⟨j,u⟩ := enumerate (by rw [card_erase_of_mem ww.1,c',Nat.add_sub_cancel] : (C.erase w).card=d) cz'
  obtain ⟨l,v⟩ := enumerate (by rw [card_erase_of_mem xx.2,e,Nat.add_sub_cancel] : (D.erase x).card=d) dw'
  have m := join (by omega : 0<d+d) (join p s t (pair ay)) (join p u v (pair cw))
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sub ac,
      (pair (by rw [inter_comm];exact ax : D∩A={x})).symm⟩,
      disjoint_union_right.mpr ⟨pair bz,sub bd⟩⟩)
  let r := cat (d+d) (cat d f g) (cat d j l)
  apply h b
  refine ⟨r,by rw [Nat.add_sub_cancel,show d*4=d+d+(d+d) by omega];exact m.1,?_⟩
  intro i hi
  rw [Nat.add_sub_cancel]
  have face {P : Edge N} {i : ℕ} {q : ℕ → Fin N} {a b : Fin N} (e : block d q (P.erase b) a)
      (hb : b∈P) (first : ∀ k, k<d → r ((i*d+k)%(d*4)) = q k)
      (last : r ((i*d+d)%(d*4)) = b) :
      (range (d+1)).image (fun k => r ((i*d+k)%(d*4))) = P := by
    rw [range_add_one,image_insert,last,image_congr (g:=q) (fun k m => first k (mem_range.mp m)),e.2.1,
      insert_erase hb]
  interval_cases i
  · rw [face (i:=0) s yy.1 ?_ ?_]; exact ca
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 0*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [Nat.mod_eq_of_lt (by omega : 0*d+d<d*4)]
      apply Eq.trans _ t.2.2
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
  · rw [face (i:=1) t zz.1 ?_ ?_]; exact cb
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 1*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [Nat.mod_eq_of_lt (by omega : 1*d+d<d*4)]
      apply Eq.trans _ u.2.2
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
  · rw [face (i:=2) u ww.1 ?_ ?_]; exact cc
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 2*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [Nat.mod_eq_of_lt (by omega : 2*d+d<d*4)]
      apply Eq.trans _ v.2.2
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
  · rw [face (i:=3) v xx.2 ?_ ?_]; exact cd
    · intro k hk
      rw [Nat.mod_eq_of_lt (by omega : 3*d+k<d*4)]
      unfold r cat;split_ifs <;> first | omega | (congr 1; omega)
    · rw [show 3*d+d=d*4 by omega,Nat.mod_self]
      apply Eq.trans _ s.2.2
      unfold r cat;split_ifs <;> omega


lemma exchange {f : Edge N → Bool} {P Q : Edge N} (eq : P.card = Q.card)
    (ne : f P ≠ f Q) : ∃ U W : Edge N, U ⊆ P∪Q ∧ W ⊆ P∪Q ∧ U.card=P.card ∧ W.card=P.card ∧
      (U∪W).card=P.card+1 ∧ f U ≠ f W := by
  induction n : (P\Q).card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    have a : ¬P ⊆ Q := fun u => ne (congrArg f (eq_of_subset_of_card_le u eq.ge))
    have b : ¬Q ⊆ P := fun u => ne (congrArg f (eq_of_subset_of_card_le u eq.le).symm)
    obtain ⟨x,xp,xq⟩ := not_subset.mp a
    obtain ⟨y,yq,yp⟩ := not_subset.mp b
    let T := insert y (P.erase x)
    have small : T ⊆ P∪Q := insert_subset (mem_union_right _ yq)
      ((erase_subset _ _).trans subset_union_left)
    have sz : T.card = P.card := by
      unfold T
      rw [card_insert_of_notMem (fun m => yp (mem_of_mem_erase m)),
        card_erase_of_mem xp,Nat.sub_add_cancel (card_pos.mpr ⟨x,xp⟩)]
    by_cases r : f P = f T
    · have sub : T\Q ⊂ P\Q := by
        constructor
        · intro z m
          obtain ⟨v,w⟩ := mem_sdiff.mp m
          rcases mem_insert.mp v with e|e
          · exact False.elim (w (e.symm ▸ yq))
          exact mem_sdiff.mpr ⟨mem_of_mem_erase e,w⟩
        · intro u
          have mt := (mem_sdiff.mp (u (mem_sdiff.mpr ⟨xp,xq⟩))).1
          rcases mem_insert.mp mt with e|e
          · exact yp (e ▸ xp)
          exact notMem_erase _ _ e
      obtain ⟨U,W,l,m,h,j,o,g⟩ := ih _ (by rw [←n];exact card_lt_card sub) (sz.trans eq) (fun h => ne (r.trans h)) rfl
      have s : T∪Q ⊆ P∪Q := union_subset small subset_union_right
      exact ⟨U,W,l.trans s,m.trans s,h.trans sz,j.trans sz,by omega,g⟩
    refine ⟨P,T,subset_union_left,small,rfl,sz,?_,r⟩
    have e : P∪T = insert y P := by ext; simp [T];tauto
    rw [e,card_insert_of_notMem yp]

def Mixed (k : ℕ) (c : Colour N) (U : Edge N) :=
  ∃ P Q : Edge N, P⊆U ∧ Q⊆U ∧ P.card=k ∧ Q.card=k ∧ c P ≠ c Q

lemma extract (m : Mixed k c A) :
    ∃ (P : Edge N) (x y : Fin N), insert x (insert y P) ⊆ A ∧
      P.card+1=k ∧ x∉P ∧ y∉P ∧ x≠y ∧ c (insert x P) ≠ c (insert y P) := by
  obtain ⟨U,W,a,b,h,l,n⟩ := m
  obtain ⟨S,T,p,q,s,t,u,r⟩ := exchange (h.trans l.symm) n
  have st : (S\T).card=1 := by
    have g := card_union_add_card_inter S T
    have j := card_sdiff_add_card_inter S T
    omega
  have ts : (T\S).card=1 := by
    have g := card_union_add_card_inter S T
    have j := card_sdiff_add_card_inter T S
    rw [inter_comm] at j
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp st
  obtain ⟨y,hy⟩ := card_eq_one.mp ts
  obtain ⟨xs,xt⟩ := mem_sdiff.mp (show x∈S\T by simp [hx])
  obtain ⟨yt,ys⟩ := mem_sdiff.mp (show y∈T\S by simp [hy])
  have j : insert x (S∩T)=S := by
    rw [←singleton_union,←hx,sdiff_union_inter]
  have g : insert y (S∩T)=T := by
    rw [←singleton_union,←hy,inter_comm,sdiff_union_inter]
  have v : U∪W ⊆ A := union_subset a b
  refine ⟨S∩T,x,y,insert_subset (v (p xs)) (by rw [g]; exact q.trans v),?_,
    fun z => xt (mem_inter.mp z).2,fun z => ys (mem_inter.mp z).1,fun z => xt (z.symm ▸ yt),?_⟩
  · have cc := card_union_add_card_inter S T
    omega
  · rwa [j,g]

lemma global_mixed (k : ℕ) (hk : 3≤k) (hN : N=(k-1)*4+1) (h : clear N k c) :
    Mixed k c univ := by
  let d := k-1
  have p : 2≤d := by unfold d;omega
  have n : N=d*4+1 := hN
  let f (a : ℕ) : Fin N := ⟨a%N,Nat.mod_lt _ (by omega)⟩
  have fi : Set.InjOn f (Set.Iio (d*4)) := by
    intro a u b v e
    rw [Set.mem_Iio] at u v
    have z : a%N=b%N := congrArg Fin.val e
    rwa [Nat.mod_eq_of_lt (by omega : a<N),Nat.mod_eq_of_lt (by omega : b<N)] at z
  let E (i : ℕ) := (range k).image fun j => f ((i*d+j)%(d*4))
  have g (i) (l : i<4) : (E i).card=k := by
    unfold E
    rw [card_image_of_injOn,card_range]
    intro a u b v e
    simp only [coe_range,Set.mem_Iio] at u v
    have ok (j) : (i*d+j)%(d*4) ∈ Set.Iio (d*4) := Nat.mod_lt _ (by omega)
    have z := fi (ok a) (ok b) e
    have k' : k=d+1 := by unfold d;omega
    have r (j) (y : j<k) : (i*d+j)%(d*4) = if i*d+j=d*4 then 0 else i*d+j := by
      split
      · rw [‹i*d+j=d*4›,Nat.mod_self]
      exact Nat.mod_eq_of_lt (by interval_cases i <;>omega)
    rw [r _ u,r _ v] at z
    split_ifs at z <;> omega
  by_contra none
  apply h (c (E 0))
  refine ⟨f,fi,?_⟩
  intro i l
  by_contra bad
  exact none ⟨E i,E 0,subset_univ _,subset_univ _,g i l,g _ (by decide : 0<4),bad⟩

lemma mix_of {U W : Edge N} (e : A.card=k) (f : B.card=k) (n : c A ≠ c B)
    (g : C.card=k) (j : D.card=k) (t : c C ≠ c D)
    (a : A⊆U) (b : B⊆U) (d : C⊆W) (l : D⊆W) (p : Disjoint U W) :
    ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W :=
  ⟨U,W,⟨A,B,a,b,e,f,n⟩,⟨C,D,d,l,g,j,t⟩,p⟩

lemma mix_two (e : A.card=k) (f : B.card=k) (n : c A ≠ c B)
    (g : C.card=k) (j : D.card=k) (t : c C ≠ c D)
    (p : Disjoint (A∪B) (C∪D)) :
    ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W :=
  mix_of e f n g j t subset_union_left subset_union_right subset_union_left subset_union_right p

lemma split_set (U : Edge N) (m : ℕ) (h : 2*m≤U.card) :
    ∃ X Y : Edge N, X⊆U ∧ Y⊆U ∧ X.card=m ∧ Y.card=m ∧ Disjoint X Y := by
  obtain ⟨X,a,b⟩ := exists_subset_card_eq (show m≤U.card by omega)
  have l : m ≤ (U\X).card := by rw [card_sdiff_of_subset a];omega
  obtain ⟨Y,q,r⟩ := exists_subset_card_eq l
  exact ⟨X,Y,a,q.trans sdiff_subset,b,r,disjoint_left.mpr (fun _ x y => (mem_sdiff.mp (q y)).2 x)⟩


lemma opposite {a b c : Bool} (h : a≠c) (g : b≠c) : a=b := by
  cases a <;> cases b <;> cases c <;> simp_all


set_option maxHeartbeats 1000000 in
lemma exclusive (h : ¬ ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W)
    {P X Y : Edge N} {x y z : Fin N}
    (a : P.card+1=k) (b : X.card+1=k) (g : Y.card+1=k)
    (j : x∉P) (l : y∉P) (ne : x≠y)
    (w : Disjoint (insert z (X∪Y)) (insert x (insert y P))) (d : Disjoint X Y)
    (zx : z∉X) (zy : z∉Y)
    (n : c (insert x P) ≠ c (insert y P))
    (e : c (insert z X) = c (insert y P)) (f : c (insert z Y) = c (insert y P)) :
    c (insert y X) = c (insert y P) := by
  have s := disjoint_left.mp w
  have o := disjoint_left.mp d
  simp only [mem_insert,mem_union] at s
  have p : y∉X := by grind
  have q : x∉Y := by grind
  by_contra bad
  apply h
  by_cases r : c (insert x Y) = c (insert y P)
  · apply mix_two (A:=insert y X) (B:=insert z X) (C:=insert x P) (D:=insert x Y)
      (by rw [card_insert_of_notMem p,b]) (by rw [card_insert_of_notMem zx,b])
      (by rwa [e]) (by rw [card_insert_of_notMem j,a]) (by rw [card_insert_of_notMem q,g])
      (by rwa [r])
    apply disjoint_left.mpr
    intro v u m
    simp only [mem_insert,mem_union] at u m
    grind
  apply mix_two (A:=insert y X) (B:=insert y P) (C:=insert x Y) (D:=insert z Y)
    (by rw [card_insert_of_notMem p,b]) (by rw [card_insert_of_notMem l,a]) bad
    (by rw [card_insert_of_notMem q,g]) (by rw [card_insert_of_notMem zy,g]) (by rwa [f])
  apply disjoint_left.mpr
  intro v u m
  simp only [mem_insert,mem_union] at u m
  grind

set_option maxHeartbeats 1000000 in
lemma shared (h : clear N k c) (hk : 3 ≤ k)
    {P X Y R : Edge N} {y m v w : Fin N}
    (a : P.card+1=k) (b : X.card+1=k) (g : Y.card+1=k) (l : R.card+2=k)
    (j : y∉P) (p : m∈P) (q : v∈X) (r : w∈Y)
    (d : Disjoint (X∪Y∪R) (insert y P)) (e : Disjoint X Y)
    (s : Disjoint R (X∪Y))
    (cc : c (insert y P) = c (insert y X))
    (dd : c (insert y P) = c (insert v (insert w R))) :
    c (insert m Y) ≠ c (insert y P) := by
  intro t
  have ds := disjoint_left.mp d
  have es := disjoint_left.mp e
  have ss := disjoint_left.mp s
  simp only [mem_insert,mem_union] at ds ss
  have k' : k=k-1+1 := by omega
  have hc : clear N (k-1+1) c := by rwa [←k']
  have va : v∉insert w R := by simp only [mem_insert];grind
  refine four (d:=k-1) (x:=m) (y:=y) (z:=v) (w:=w) (by omega) hc
    (A:=insert y P) (B:=insert y X) (C:=insert v (insert w R)) (D:=insert m Y)
    (by rw [card_insert_of_notMem j]; omega)
    (by rw [card_insert_of_notMem (by grind : y∉X)]; omega)
    (by rw [card_insert_of_notMem va,card_insert_of_notMem (by grind : w∉R)];omega)
    (by rw [card_insert_of_notMem (by grind : m∉Y)]; omega)
    ?_ ?_ ?_ ?_ ?_ ?_ rfl cc.symm dd.symm t
  · apply disjoint_left.mpr;intros; simp only [mem_insert] at *;grind
  · apply disjoint_left.mpr;intros; simp only [mem_insert] at *;grind
  all_goals ext; simp only [mem_insert,mem_inter,mem_singleton];grind

set_option maxHeartbeats 1000000 in
lemma two (hk : 3≤k) (n : N=(k-1)*4+1) (h : clear N k c) :
    ∃ U W, Mixed k c U ∧ Mixed k c W ∧ Disjoint U W := by
  by_contra none
  obtain ⟨P,x,y,_,a,p,q,xy,e⟩ := extract (global_mixed k hk n h)
  have aux (x y : Fin N) (p : x∉P) (q : y∉P) (xy : x≠y)
      (e : c (insert x P) ≠ c (insert y P))
      (all : ∀ E : Edge N, E⊆(insert x (insert y P))ᶜ → E.card=k → c E=c (insert y P)) :
      False := by
    let V := insert x (insert y P)
    have sz : V.card = k+1 := by
      unfold V; rw [card_insert_of_notMem (by simp [xy,p]),card_insert_of_notMem q,a]
    have m : Vᶜ.card=3*k-4 := by rw [card_compl,Fintype.card_fin];omega
    obtain ⟨X,Y,u,v,s,t,d⟩ := split_set Vᶜ (k-1) (by omega)
    let R := Vᶜ\(X∪Y)
    have r : R.card+2=k := by
      unfold R;rw [card_sdiff_of_subset (union_subset u v),card_union_of_disjoint d];omega
    have rs : Disjoint R (X∪Y) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
    have rw' : R⊆Vᶜ := sdiff_subset
    have sup : X∪Y∪R ⊆ Vᶜ := union_subset (union_subset u v) rw'
    have ds : Disjoint (X∪Y∪R) V := disjoint_compl_left.mono_left sup
    obtain ⟨z,l⟩ := card_pos.mp (by omega : 0<R.card)
    have zx := fun w : z∈X => disjoint_left.mp rs l (mem_union_left _ w)
    have zy := fun w : z∈Y => disjoint_left.mp rs l (mem_union_right _ w)
    have mx := all (insert z X) (insert_subset (rw' l) u) (by rw [card_insert_of_notMem zx];omega)
    have my := all (insert z Y) (insert_subset (rw' l) v) (by rw [card_insert_of_notMem zy];omega)
    have dw : Disjoint (insert z (X∪Y)) V :=
      ds.mono_left (insert_subset (mem_union_right _ l) subset_union_left)
    have l1 := exclusive none a (by omega : X.card+1=k) (by omega : Y.card+1=k)
      p q xy dw d zx zy e mx my
    have l2 := exclusive none a (by omega : Y.card+1=k) (by omega : X.card+1=k)
      p q xy (by rw [union_comm]; exact dw) d.symm zy zx e my mx
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<X.card)
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<Y.card)
    have s1 := disjoint_left.mp rs
    have s2 := disjoint_left.mp d
    simp only [mem_union] at s1
    have md : Disjoint (X∪Y∪R) (insert y P) := ds.mono_right (subset_insert _ _)
    have gh : c (insert i (insert j R)) = c (insert y P) := by
      apply all
      · exact insert_subset (u hi) (insert_subset (v hj) rw')
      rw [card_insert_of_notMem (by simp only [mem_insert];grind : i∉insert j R),
        card_insert_of_notMem (by grind : j∉R)]
      omega
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0<P.card)
    obtain ⟨c',hc⟩ := card_pos.mp (show 0<(P.erase b).card by rw [card_erase_of_mem hb];omega)
    obtain ⟨cb,cp⟩ := mem_erase.mp hc
    have u1 := shared h hk a (by omega : X.card+1=k) (by omega : Y.card+1=k) r q hb hi hj
      md d rs l1.symm gh.symm
    have u2 := shared h hk a (by omega : Y.card+1=k) (by omega : X.card+1=k) r q cp hj hi
      (by rw [union_comm Y X];exact md) d.symm (by rw [union_comm];exact rs)
      l2.symm (by rw [insert_comm j i];exact gh.symm)
    have w := disjoint_left.mp md
    simp only [mem_insert,mem_union] at w
    apply none
    apply mix_two (A:=insert b Y) (B:=insert y Y) (C:=insert c' X) (D:=insert z X)
      (by rw [card_insert_of_notMem (by grind : b∉Y)];omega)
      (by rw [card_insert_of_notMem (by grind : y∉Y)];omega) (by rwa [l2])
      (by rw [card_insert_of_notMem (by grind : c'∉X)];omega)
      (by rw [card_insert_of_notMem zx];omega) (by rwa [mx])
    apply disjoint_left.mpr
    intro j a b
    simp only [mem_insert,mem_union] at a b
    grind
  let V := insert x (insert y P)
  have mix : Mixed k c V := by
    refine ⟨insert x P,insert y P,insert_subset (mem_insert_self _ _)
      ((subset_insert y P).trans (subset_insert _ _)),subset_insert _ _,?_,?_,e⟩
    · rw [card_insert_of_notMem p,a]
    · rw [card_insert_of_notMem q,a]
  have m : V.card=k+1 := by
    unfold V;rw [card_insert_of_notMem (by simp [xy,p]),card_insert_of_notMem q,a]
  obtain ⟨E,w,t⟩ := exists_subset_card_eq (show k≤Vᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  have all (D) (d : D⊆Vᶜ) (s : D.card=k) : c D=c E := by
    by_contra bad
    exact none ⟨V,Vᶜ,mix,⟨D,E,d,w,s,t,bad⟩,disjoint_compl_right⟩
  by_cases g : c E=c (insert y P)
  · exact aux x y p q xy e (fun D d s => (all D d s).trans g)
  have g' : c E=c (insert x P) := opposite g e
  apply aux y x q p xy.symm e.symm
  intro D v d
  rw [insert_comm] at v
  exact (all D v d).trans g'

lemma slots (Z : Edge N) (m : ℕ) (n : Z.card=2*m+1) (f g : Edge N → Bool)
    (cross : ∀ X Y : Edge N, X⊆Z → Y⊆Z → X.card=m → Y.card=m → Disjoint X Y → f X ≠ g Y)
    (same : ∀ X : Edge N, X⊆Z → X.card=m → f X = g X) : False := by
  obtain ⟨X,Y,u,v,x,y,d⟩ := split_set Z m (by omega)
  have diff : g X ≠ g Y := by rw [←same X u x]; exact cross X Y u v x y d
  obtain ⟨A,B,a,b,i,j,r,ne⟩ := exchange (f:=g) (x.trans y.symm) diff
  have le := union_subset u v
  have s := a.trans le
  have t := b.trans le
  have sz : (Z\(A∪B)).card=m := by rw [card_sdiff_of_subset (union_subset s t)]; omega
  have dis : Disjoint (Z\(A∪B)) (A∪B) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  apply ne
  exact opposite (cross _ _ sdiff_subset s sz (i.trans x) (dis.mono_right subset_union_left)).symm
    (cross _ _ sdiff_subset t sz (j.trans x) (dis.mono_right subset_union_right)).symm

def fits (E P : Edge N) (x y : Fin N) :=
  ∀ z, z=x ∨ z=y → ∃ i, E∩insert z P={i}

lemma select {x y : Fin N} (P : Edge N) (a : c (insert x P)≠c (insert y P)) (b : Bool) :
    ∃ z, (z=x ∨ z=y) ∧ c (insert z P)=b := by
  by_cases h : c (insert x P)=b
  · exact ⟨x,.inl rfl,h⟩
  exact ⟨y,.inr rfl,by by_contra g;exact a (opposite h g)⟩

lemma cross (hk : 3≤k) (h : clear N k c)
    {x y u v : Fin N} {P Q : Edge N}
    (p : P.card+1=k) (q : Q.card+1=k) (px : x∉P) (py : y∉P) (qu : u∉Q) (qv : v∉Q)
    (dis : Disjoint (insert x (insert y P)) (insert u (insert v Q)))
    (s : c (insert x P) ≠ c (insert y P)) (t : c (insert u Q) ≠ c (insert v Q))
    (a : A.card=k) (b : B.card=k) (ab : Disjoint A B)
    (ap : fits A P x y) (aq : fits A Q u v) (bp : fits B P x y) (bq : fits B Q u v) :
    c A ≠ c B := by
  intro eq
  obtain ⟨z,m,l⟩ := select P s (c A)
  obtain ⟨w,n,r⟩ := select Q t (c A)
  obtain ⟨i,ai⟩ := ap z m
  obtain ⟨j,aj⟩ := aq w n
  obtain ⟨o,bo⟩ := bp z m
  obtain ⟨e,be⟩ := bq w n
  rw [inter_comm] at bo
  have d : Disjoint (insert z P) (insert w Q) := by
    apply dis.mono <;> intro i hi <;> simp only [mem_insert] at * <;> grind
  have L : z∉P := by grind
  have R : w∉Q := by grind
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact four (d:=k) (by omega) h a (by rw [card_insert_of_notMem L,p]) b
    (by rw [card_insert_of_notMem R,q]) ab d aj ai bo be rfl l eq.symm r


set_option maxHeartbeats 1500000 in
lemma finish (hk : 3≤k) (n : N=(k-1)*4+1) (h : clear N k c) : False := by
  obtain ⟨U,W,a,b,d⟩ := two hk n h
  obtain ⟨P,x,y,s,p,px,py,xy,e⟩ := extract a
  obtain ⟨Q,u,v,t,q,qu,qv,uv,g⟩ := extract b
  have dis := d.mono s t
  let T := insert x (insert y P) ∪ insert u (insert v Q)
  let Z := Tᶜ
  have sz : Z.card=2*(k-3)+1 := by
    unfold Z T
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dis,
      card_insert_of_notMem (by simp [xy,px] : x∉insert y P),card_insert_of_notMem py,
      card_insert_of_notMem (by simp [uv,qu] : u∉insert v Q),card_insert_of_notMem qv]
    omega
  obtain ⟨i,ip⟩ := card_pos.mp (by omega : 0<P.card)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(P.erase i).card by rw [card_erase_of_mem ip];omega)
  obtain ⟨ji,jp⟩ := mem_erase.mp hj
  obtain ⟨l,lq⟩ := card_pos.mp (by omega : 0<Q.card)
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<(Q.erase l).card by rw [card_erase_of_mem lq];omega)
  obtain ⟨ml,mq⟩ := mem_erase.mp hm
  let L (X : Edge N) := insert x (insert y (insert l X))
  let R (X : Edge N) := insert u (insert v (insert i X))
  let F (X : Edge N) := insert j (insert m X)
  have facts := disjoint_left.mp dis
  simp only [mem_insert] at facts
  have outside {X : Edge N} (r : X⊆Z) :
      ∀ z∈X, ¬ ((z=x ∨ z=y ∨ z∈P) ∨ z=u ∨ z=v ∨ z∈Q) := by
    intro z m
    simpa only [Z,T,mem_compl,mem_union,mem_insert] using r m
  have dataL (X : Edge N) (r : X⊆Z) (w : X.card=k-3) :
      (L X).card=k ∧ fits (L X) P x y ∧ fits (L X) Q u v := by
    have ox := outside r
    unfold L
    refine ⟨?_,?_,?_⟩
    · rw [card_insert_of_notMem (by simp only [mem_insert];grind : x∉insert y (insert l (X))),
        card_insert_of_notMem (by simp only [mem_insert];grind : y∉insert l (X)),
        card_insert_of_notMem (by grind : l∉X)];omega
    · intro z hz
      refine ⟨z,?_⟩
      ext w
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    · intro z hz
      refine ⟨l,?_⟩
      ext w
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
  have dataR (X : Edge N) (r : X⊆Z) (w : X.card=k-3) :
      (R X).card=k ∧ fits (R X) P x y ∧ fits (R X) Q u v := by
    have ox := outside r
    unfold R
    refine ⟨?_,?_,?_⟩
    · rw [card_insert_of_notMem (by simp only [mem_insert];grind : u∉insert v (insert i (X))),
        card_insert_of_notMem (by simp only [mem_insert];grind : v∉insert i (X)),
        card_insert_of_notMem (by grind : i∉X)];omega
    · intro z hz
      refine ⟨i,?_⟩
      ext w
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    · intro z hz
      refine ⟨z,?_⟩
      ext w
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
  have dataF (X : Edge N) (r : X⊆Z) (w : X.card=k-2) :
      (F X).card=k ∧ fits (F X) P x y ∧ fits (F X) Q u v := by
    have ox := outside r
    unfold F
    refine ⟨?_,?_,?_⟩
    · rw [card_insert_of_notMem (by simp only [mem_insert];grind : j∉insert m (X)),
        card_insert_of_notMem (by grind : m∉X)];omega
    · intro z hz
      refine ⟨j,?_⟩
      ext w
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    · intro z hz
      refine ⟨m,?_⟩
      ext w
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
  have conflict {D E : Edge N}
      (r : D.card=k ∧ fits D P x y ∧ fits D Q u v)
      (w : E.card=k ∧ fits E P x y ∧ fits E Q u v) (de : Disjoint D E) : c D ≠ c E :=
    cross hk h p q px py qu qv dis e g r.1 w.1 de r.2.1 r.2.2 w.2.1 w.2.2
  apply slots Z (k-3) sz (fun X => c (L X)) (fun X => c (R X))
  · intro X Y r w i' j' d'
    apply conflict (dataL X r i') (dataR Y w j')
    have a' := outside r
    have b' := outside w
    have z' := disjoint_left.mp d'
    apply disjoint_left.mpr
    intro z a b
    simp only [L,R,mem_insert] at a b
    grind
  intro X r w
  have sz' : (Z\X).card=k-2 := by rw [card_sdiff_of_subset r];omega
  have a' := outside r
  have b' := outside (show Z\X⊆Z from sdiff_subset)
  have z' := disjoint_left.mp (show Disjoint (Z\X) X from disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))
  have f := dataF (Z\X) sdiff_subset sz'
  apply opposite (c:=c (F (Z\X)))
  · apply conflict (dataL X r w) f
    apply disjoint_left.mpr
    intro z a b
    simp only [L,F,mem_insert] at a b
    grind
  apply conflict (dataR X r w) f
  apply disjoint_left.mpr
  intro z a b
  simp only [R,F,mem_insert] at a b
  grind

end Loose
open Loose

theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R2.H1 := by
  intro k hk col
  by_contra bad
  apply finish (c:=col) hk rfl
  intro b m
  cases b
  · exact bad (.inr m)
  exact bad (.inl m)
