import OMAStatements.S_hu_li_yang_rainbow_corradid_hajnal_conjecture

-- Problem: hu-li-yang-rainbow-corradid-hajnal-conjecture
-- Upstream: https://lefttosolve.com/p/hu-li-yang-rainbow-corradid-hajnal-conjecture
-- Credit: @EugeneDraitsev

/-!
We count ordered rainbow triples. The lower bound is the counting
inequality of Li, Ning, Shi and Zhang, with a direct proof below.
For the packing argument compare Liu, Ning and Tian, arXiv:2510.01880v2,
Section 3. We use a threshold on the number of outside pairs at one
vertex and charge interactions between blocks to the unmarked blocks.
-/


namespace TrianglePacking

open Finset

noncomputable section

abbrev Colouring (α : Type) := α → α → ℕ

variable {α : Type}


def Graph (c : Colouring α) : Prop :=
  (∀ x, c x x = 0) ∧ (∀ x y, c x y = c y x)

def colourDegree (c : Colouring α) (V : Finset α) (x : α) : ℕ :=
  ((V.image (c x)).erase 0).card

def Rainbow (c : Colouring α) (x y z : α) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  c x y ≠ 0 ∧ c x z ≠ 0 ∧ c y z ≠ 0 ∧
  c x y ≠ c x z ∧ c x y ≠ c y z ∧ c x z ≠ c y z

def Packing [DecidableEq α] (c : Colouring α) (V : Finset α) (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B ⊆ V ∧ ∃ x y z, B={x,y,z} ∧ Rainbow c x y z) ∧
  ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C

variable {c : Colouring α} {x y z u v w i j : α} {k : ℕ} {V A B C W : (Finset α)} {P : (Finset (Finset α))}

open Classical in
def bit (p : Prop) : ℤ := if p then 1 else 0

lemma yes {p : Prop} (hp : p) : bit p=1 := if_pos hp
lemma no {p : Prop} (hp : ¬p) : bit p=0 := if_neg hp
lemma bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit;split <;> decide
lemma bit_le (p : Prop) : bit p ≤ 1 := by unfold bit;split <;> decide

lemma bits (s : (Finset α)) (p : α → Prop) [DecidablePred p] :
    ∑ i ∈ s, bit (p i) = ((s.filter p).card:ℤ) := by
  calc
    _ = ∑ i ∈ s, if p i then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      split
      · exact yes ‹_›
      · exact no ‹_›
    _ = _ := by rw [←sum_filter];simp

def hit (c : Colouring α) (x y z : α) := bit (Rainbow c x y z)

lemma flip (G : Graph c) (h : Rainbow c x y z) : Rainbow c y x z := by
  obtain ⟨a,b,d,e,f,g,i,j,k⟩ := h
  unfold Rainbow
  rw [G.2 y x]
  exact ⟨a.symm,d,b,e,g,f,j,i,k.symm⟩

lemma swap (G : Graph c) (h : Rainbow c x y z) : Rainbow c x z y := by
  obtain ⟨a,b,d,e,f,g,i,j,k⟩ := h
  unfold Rainbow
  rw [G.2 z y]
  exact ⟨b,a,d.symm,f,e,g,i.symm,k,j⟩

lemma hit_flip (G : Graph c) (x y z : α) : hit c x y z=hit c y x z :=
  congrArg bit (propext ⟨flip G,flip G⟩)

lemma hit_swap (G : Graph c) (x y z : α) : hit c x y z=hit c x z y :=
  congrArg bit (propext ⟨swap G,swap G⟩)

def pair (c : Colouring α) (W : (Finset α)) (x y : α) := ∑ z ∈ W, hit c x y z
def link (c : Colouring α) (W : (Finset α)) (x : α) := ∑ y ∈ W, pair c W x y
def trip (c : Colouring α) (A B C : (Finset α)) := ∑ x ∈ A, ∑ y ∈ B, pair c C x y

lemma pair_nn (c : Colouring α) (W : (Finset α)) (x y : α) : 0 ≤ pair c W x y :=
  sum_nonneg fun _ _ => bit_nn _

lemma pair_le (c : Colouring α) (W : (Finset α)) (x y : α) : pair c W x y ≤ W.card :=
  calc
    _ ≤ ∑ _z ∈ W, (1:ℤ) := sum_le_sum fun _ _ => bit_le _
    _ = _ := by simp

lemma pair_self (c : Colouring α) (W : (Finset α)) (x : α) : pair c W x x=0 :=
  sum_eq_zero fun _ _ => no fun h => h.1 rfl

lemma trip_flip (G : Graph c) (A B C : (Finset α)) : trip c A B C=trip c B A C := by
  unfold trip pair
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => hit_flip G _ _ _

lemma trip_swap (G : Graph c) (A B C : (Finset α)) : trip c A B C=trip c A C B := by
  unfold trip pair
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hit_swap G _ _ _

def edge (c : Colouring α) (x y : α) := bit (c x y ≠ 0)
def bad (c : Colouring α) (x y z : α) := bit (y ≠ z ∧ c x y ≠ 0 ∧ c x y=c x z)
def deg (c : Colouring α) (V : (Finset α)) (x : α) := ∑ y ∈ V, edge c x y
def loss (c : Colouring α) (V : (Finset α)) (x : α) := ∑ y ∈ V, ∑ z ∈ V, bad c x y z

lemma tri_count (G : Graph c) (x y z : α) :
    edge c x y*(edge c x z+edge c y z-1) ≤
      hit c x y z + bad c x y z + bad c y x z + bad c z x y := by
  have hh : 0 ≤ hit c x y z := bit_nn _
  have hx : 0 ≤ bad c x y z := bit_nn _
  have hy : 0 ≤ bad c y x z := bit_nn _
  have hz : 0 ≤ bad c z x y := bit_nn _
  by_cases a : c x y = 0
  · have e : edge c x y = 0 := no (not_not.mpr a)
    rw [e,zero_mul];omega
  rw [show edge c x y = 1 from yes a, one_mul]
  by_cases b : c x z = 0
  · rw [show edge c x z = 0 from no (not_not.mpr b)]
    have : edge c y z ≤ 1 := bit_le _
    omega
  by_cases d : c y z = 0
  · rw [show edge c y z = 0 from no (not_not.mpr d)]
    have : edge c x z ≤ 1 := bit_le _
    omega
  rw [show edge c x z = 1 from yes b,show edge c y z = 1 from yes d]
  have i : x≠y := fun e => a (by rw [e,G.1])
  have j : x≠z := fun e => b (by rw [e,G.1])
  have l : y≠z := fun e => d (by rw [e,G.1])
  by_cases e : c x y = c x z
  · have : bad c x y z=1 := yes ⟨l,a,e⟩
    omega
  by_cases f : c x y = c y z
  · have : bad c y x z=1 := yes ⟨j,by rwa [G.2 y x],by rwa [G.2 y x]⟩
    omega
  by_cases g : c x z = c y z
  · have : bad c z x y=1 := yes ⟨i,by rwa [G.2 z x],by rwa [G.2 z x,G.2 z y]⟩
    omega
  have : hit c x y z=1 := yes ⟨i,j,l,a,b,d,e,f,g⟩
  omega

lemma sum_tri (G : Graph c) (V : (Finset α)) :
    ∑ x ∈ V, (2*deg c V x^2-V.card*deg c V x-3*loss c V x) ≤ trip c V V V := by
  have le : (∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, edge c x y*(edge c x z+edge c y z-1)) ≤
      ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V,
        (hit c x y z + bad c x y z + bad c y x z + bad c z x y) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => tri_count G x y z
  have byx : (∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, bad c y x z) =
      ∑ x ∈ V, loss c V x := by rw [sum_comm];rfl
  have bzx : (∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, bad c z x y) =
      ∑ x ∈ V, loss c V x := by
    rw [←byx]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  have sym : (∑ x ∈ V, ∑ y ∈ V, edge c x y*deg c V y) =
      ∑ x ∈ V, deg c V x ^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    have he : ∑ x ∈ V, edge c x y = deg c V y := by
      exact sum_congr rfl fun x _ => by unfold edge;rw [G.2 x y]
    rw [← sum_mul,he,sq]
  have val (x : α) : (∑ y ∈ V, ∑ z ∈ V, edge c x y*(edge c x z+edge c y z-1)) =
      (deg c V x ^2 + (∑ y ∈ V, edge c x y*deg c V y) - V.card*deg c V x) := by
    have e (y : α) : (∑ z ∈ V, edge c x y*(edge c x z+edge c y z-1)) =
        edge c x y * deg c V x + edge c x y * deg c V y - edge c x y*V.card := by
      rw [←mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
      unfold deg
      ring
    simp only [e,sum_sub_distrib,sum_add_distrib,←sum_mul]
    change deg c V x * deg c V x + _ - deg c V x * _ = _
    rw [sq,mul_comm (deg c V x) (V.card:ℤ)]
  simp only [val,sum_add_distrib,sum_sub_distrib] at le
  rw [byx,bzx,sym,←mul_sum] at le
  simp only [sum_sub_distrib,←mul_sum]
  unfold trip pair loss deg at *
  linarith

variable [DecidableEq α]

/-- At one vertex the number of ordered pairs of distinct edges of the
same colour is at most (d-q+1)(d-q), by grouping the neighbours by colour. -/
lemma loss_bound (c : Colouring α) (V : (Finset α)) (x : α) :
    let d := deg c V x
    let q : ℤ := colourDegree c V x
    q ≤ d ∧ d ≤ V.card ∧ loss c V x ≤ (d-q+1)*(d-q) := by
  let S := (V.image (c x)).erase 0
  let N := V.filter (fun y => c x y ≠ 0)
  let F (i : ℕ) := N.filter (fun y => c x y = i)
  let m (i : ℕ) : ℤ := (F i).card
  have hn : ∀ y ∈ N, c x y ∈ S := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨h2,mem_image_of_mem _ h1⟩
  have hd : deg c V x = N.card := bits V (fun y => c x y ≠ 0)
  have he : ∑ i ∈ S, m i = N.card := by
    have e := sum_fiberwise_of_maps_to hn (fun _ => (1:ℤ))
    simpa [m,F] using e
  have pos (i : ℕ) (hi : i ∈ S) : 0 ≤ m i-1 := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
    have hn' : y ∈ F (c x y) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hy,h1⟩,rfl⟩
    have := card_pos.mpr (show (F (c x y)).Nonempty from ⟨y,hn'⟩)
    unfold m
    omega
  have extra : ∑ i ∈ S, (m i - 1) = (N.card:ℤ) - S.card := by
    rw [sum_sub_distrib,he]
    simp
  have ld : (S.card:ℤ) ≤ N.card := sub_nonneg.mp (extra ▸ sum_nonneg pos)
  have term (y : α) (hy : y ∈ N) :
      ∑ z ∈ V, bad c x y z = m (c x y)-1 := by
    have e : y ∈ F (c x y) := mem_filter.mpr ⟨hy,rfl⟩
    have hh : V.filter (fun z => y ≠ z ∧ c x y ≠ 0 ∧ c x y = c x z) =
        (F (c x y)).erase y := by
      ext z
      simp only [F,N,mem_erase,mem_filter]
      have h := (mem_filter.mp hy).2
      constructor
      · rintro ⟨hz,he',_,a⟩
        exact ⟨he'.symm,⟨hz,by rwa [←a]⟩,a.symm⟩
      · rintro ⟨hz,⟨hv,_⟩,a⟩
        exact ⟨hv,hz.symm,h,a.symm⟩
    unfold bad
    rw [bits,hh,card_erase_of_mem e,Nat.cast_sub (card_pos.mpr ⟨y,e⟩),Nat.cast_one]
  have out : loss c V x = ∑ i ∈ S, m i*(m i-1) := by
    have e : loss c V x = ∑ y ∈ N, ∑ z ∈ V, bad c x y z := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro y hy hz
      exact sum_eq_zero fun _ _ => no fun h => hz (mem_filter.mpr ⟨hy,h.2.1⟩)
    rw [e,←sum_fiberwise_of_maps_to hn]
    apply sum_congr rfl
    intro i hi
    calc
      _ = ∑ _y ∈ F i, (m i-1) := by
        apply sum_congr rfl
        intro y hy
        obtain ⟨a,b⟩ := mem_filter.mp hy
        rw [term y a,b]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  change (S.card:ℤ) ≤ deg c V x ∧ deg c V x ≤ V.card ∧
    loss c V x ≤ (deg c V x-S.card+1)*(deg c V x-S.card)
  rw [hd,out]
  refine ⟨ld,by exact_mod_cast card_filter_le V (fun y => c x y ≠ 0),?_⟩
  calc
    _ ≤ ∑ i ∈ S, ((N.card:ℤ)-S.card+1)*(m i - 1) := by
      apply sum_le_sum
      intro i hi
      have hh := single_le_sum pos hi
      rw [extra] at hh
      exact mul_le_mul_of_nonneg_right (by omega) (pos i hi)
    _ = _ := by rw [←mul_sum,extra]

lemma lower_num (n k d q t : ℤ)
    (hk : 1 ≤ k) (hn : 34*k ≤ n) (hq : n+k ≤ 2*q)
    (a : q ≤ d) (b : d ≤ n) (h : t ≤ (d-q+1)*(d-q)) :
    k*(n+k) ≤ 2*(2*d^2-n*d-3*t) := by
  have p := mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ 2*d-n-k)
  have s := mul_nonneg (by omega : 0 ≤ d) (by omega : 0 ≤ 2*q-n-k)
  have r := mul_nonneg (by omega : 0 ≤ d-q) (by omega : 0 ≤ 3*q-d-3)
  linarith

lemma lower (G : Graph c) (hk : 1 ≤ k) (hn : 34*k ≤ V.card)
    (hc : ∀ x ∈ V, V.card+k ≤ 2*colourDegree c V x) :
    (k:ℤ)*V.card*((V.card:ℤ)+k) ≤ 2*trip c V V V := by
  calc
    _ = ∑ _x ∈ V, (k:ℤ)*((V.card:ℤ)+k) := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ x ∈ V, 2*(2*deg c V x^2-V.card*deg c V x-3*loss c V x) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨a,b,t⟩ := loss_bound c V x
      exact lower_num V.card k (deg c V x) (colourDegree c V x) _ (by omega) (by omega)
        (by have := hc x hx;omega) a b t
    _ ≤ _ := by rw [←mul_sum];linarith [sum_tri G V]

def used (P : (Finset (Finset α))) : (Finset α) := P.biUnion id

lemma in_used : x ∈ used P ↔ ∃ B ∈ P, x ∈ B := by simp [used]

lemma block_card (p : Packing c V P) (h : B ∈ P) : B.card=3 := by
  obtain ⟨x,y,z,rfl,r⟩ := (p.1 B h).2
  exact card_eq_three.mpr ⟨x,y,z,r.1,r.2.1,r.2.2.1,rfl⟩

lemma used_sub (p : Packing c V P) : used P ⊆ V := by
  intro x hx
  obtain ⟨B,hB,h⟩ := in_used.mp hx
  exact (p.1 B hB).1 h

lemma used_card (p : Packing c V P) : (used P).card=3*P.card := by
  have hd : (P : Set (Finset α)).PairwiseDisjoint id :=
    fun a ha b hb h => p.2 a ha b hb h
  unfold used
  rw [card_biUnion hd]
  calc
    _ = ∑ _i ∈ P, (3:ℕ) := sum_congr rfl fun _ h => block_card p h
    _ = _ := by simp [Nat.mul_comm]

lemma out_card (p : Packing c V P) : (V \ used P).card+3*P.card=V.card := by
  rw [←used_card p]
  exact card_sdiff_add_card_eq_card (used_sub p)

lemma subpack {Q : (Finset (Finset α))} (p : Packing c V P) (h : Q ⊆ P) : Packing c V Q :=
  ⟨fun B hb => p.1 B (h hb),fun B hb C hc => p.2 B (h hb) C (h hc)⟩

lemma expand_pack (p : Packing c V P) (h : V ⊆ W) : Packing c W P :=
  ⟨fun B hb => ⟨Subset.trans (p.1 B hb).1 h,(p.1 B hb).2⟩,p.2⟩

def Tri (c : Colouring α) (B : (Finset α)) := ∃ x y z, B={x,y,z} ∧ Rainbow c x y z

lemma extend (p : Packing c V P) (t : Tri c B) (s : B ⊆ V)
    (d : Disjoint B (used P)) :
    Packing c V (insert B P) ∧ (insert B P).card=P.card+1 ∧
    used (insert B P)=B ∪ used P := by
  have dd (A : (Finset α)) (ha : A ∈ P) : Disjoint B A :=
    Disjoint.mono_right (show A ⊆ used P from fun _ h => in_used.mpr ⟨A,ha,h⟩) d
  have hn : B ∉ P := by
    intro hi
    obtain ⟨x,y,z,rfl,_⟩ := t
    exact disjoint_left.mp (dd _ hi) (mem_insert_self _ _) (mem_insert_self _ _)
  refine ⟨⟨?_,?_⟩,card_insert_of_notMem hn,?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl|h
    · exact ⟨s,t⟩
    exact p.1 A h
  · intro A ha C hc hne
    rcases mem_insert.mp ha with rfl|ua <;> rcases mem_insert.mp hc with rfl|uc
    · exact (hne rfl).elim
    · exact dd _ uc
    · exact (dd _ ua).symm
    exact p.2 A ua C uc hne
  · simp [used]

def Missing (c : Colouring α) (V : (Finset α)) (k : ℕ) :=
  ∀ Q : (Finset (Finset α)), Packing c V Q → Q.card ≠ k

structure Base (c : Colouring α) (V : (Finset α)) (P : (Finset (Finset α))) (W : (Finset α)) : Prop where
  graph : Graph c
  pk : Packing c V P
  out : W=V \ used P
  miss : Missing c V (P.card+1)
  size : 3 ≤ W.card

lemma Base.sub (b : Base c V P W) : W ⊆ V := by rw [b.out]; exact sdiff_subset
lemma Base.sep (b : Base c V P W) (h : B ∈ P) : Disjoint B W := by
  rw [b.out]
  exact disjoint_left.mpr fun x hx hw =>
    (mem_sdiff.mp hw).2 (in_used.mpr ⟨B,h,hx⟩)

lemma Base.outside (b : Base c V P W) (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    ¬ Rainbow c x y z := by
  intro r
  have t : Tri c {x,y,z} := ⟨x,y,z,rfl,r⟩
  have a : ({x,y,z} : (Finset α)) ⊆ W := by simp [insert_subset_iff,hx,hy,hz]
  have d : Disjoint W (used P) := by
    rw [b.out]
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  obtain ⟨p,h,_⟩ := extend b.pk t (Subset.trans a b.sub) (Disjoint.mono_left a d)
  exact b.miss _ p h

lemma away (b : Base c V P W) {S Q : (Finset (Finset α))} (hs : S ⊆ P)
    (e : Q=P \ S) {T : (Finset α)} (h : T ⊆ used S ∪ W) :
    T ⊆ V ∧ Disjoint T (used Q) := by
  refine ⟨Subset.trans h (union_subset (used_sub (subpack b.pk hs)) b.sub),?_⟩
  subst Q
  apply disjoint_left.mpr
  intro x hx hu
  obtain ⟨A,hA,hxA⟩ := in_used.mp hu
  obtain ⟨ha,hs'⟩ := mem_sdiff.mp hA
  rcases mem_union.mp (h hx) with hd|hw
  · obtain ⟨D,hD,hxD⟩ := in_used.mp hd
    exact disjoint_left.mp (b.pk.2 A ha D (hs hD) (by rintro rfl;exact hs' hD)) hxA hxD
  exact disjoint_left.mp (b.sep ha) hxA hw

lemma clash2 (b : Base c V P W) (hB : B ∈ P) {D E : (Finset α)}
    (d : Tri c D) (e : Tri c E)
    (sd : D ⊆ B ∪ W) (se : E ⊆ B ∪ W) (de : Disjoint D E) : False := by
  let S : (Finset (Finset α)) := {B}
  have hs : S ⊆ P := singleton_subset_iff.mpr hB
  have he : used S=B := by simp [used,S]
  obtain ⟨a1,a2⟩ := away b hs rfl (T:=D) (by rwa [he])
  obtain ⟨b1,b2⟩ := away b hs rfl (T:=E) (by rwa [he])
  obtain ⟨p1,c1,u1⟩ := extend (subpack b.pk (sdiff_subset (t:=S))) d a1 a2
  obtain ⟨p2,c2,_⟩ := extend p1 e b1 (by rw [u1];exact disjoint_union_right.mpr ⟨de.symm,b2⟩)
  have hc := card_sdiff_add_card_eq_card hs
  rw [show S.card=1 by simp [S]] at hc
  exact b.miss _ p2 (by omega)

lemma clash3 (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P) (hBC : B≠C)
    {D E F : (Finset α)} (d : Tri c D) (e : Tri c E) (f : Tri c F)
    (sd : D ⊆ B ∪ C ∪ W) (se : E ⊆ B ∪ C ∪ W) (sf : F ⊆ B ∪ C ∪ W)
    (de : Disjoint D E) (df : Disjoint D F) (ef : Disjoint E F) : False := by
  let S : (Finset (Finset α)) := {B,C}
  have hs : S ⊆ P := by simp [S,insert_subset_iff,hB,hC]
  have he : used S=B ∪ C := by simp [used,S]
  obtain ⟨a1,a2⟩ := away b hs rfl (T:=D) (by rwa [he])
  obtain ⟨b1,b2⟩ := away b hs rfl (T:=E) (by rwa [he])
  obtain ⟨f1,f2⟩ := away b hs rfl (T:=F) (by rwa [he])
  obtain ⟨p1,c1,u1⟩ := extend (subpack b.pk (sdiff_subset (t:=S))) d a1 a2
  obtain ⟨p2,c2,u2⟩ := extend p1 e b1 (by rw [u1];exact disjoint_union_right.mpr ⟨de.symm,b2⟩)
  obtain ⟨p3,c3,_⟩ := extend p2 f f1 (by
    rw [u2,u1]
    exact disjoint_union_right.mpr ⟨ef.symm,disjoint_union_right.mpr ⟨df.symm,f2⟩⟩)
  have hc := card_sdiff_add_card_eq_card hs
  rw [show S.card=2 by simp [S,hBC]] at hc
  exact b.miss _ p3 (by omega)

lemma link_cap (s : A ⊆ W) (h : ∀ y ∈ A, ∀ z ∈ A, ¬ Rainbow c x y z) :
    link c W x + (A.card:ℤ)^2 ≤ (W.card:ℤ)^2 := by
  have hh (y z : α) : hit c x y z + bit (y ∈ A)*bit (z ∈ A) ≤ 1 := by
    by_cases hy : y ∈ A
    · by_cases hz : z ∈ A
      · rw [yes hy,yes hz,show hit c x y z=0 from no (h _ hy _ hz)]
        decide
      rw [no hz,mul_zero,add_zero]
      exact bit_le _
    rw [no hy,zero_mul,add_zero]
    exact bit_le _
  have e : ∑ y ∈ W, bit (y ∈ A) = (A.card:ℤ) := by
    rw [bits]
    have he : W.filter (· ∈ A)=A := by
      ext i
      rw [mem_filter]
      exact ⟨And.right,fun hi => ⟨s hi,hi⟩⟩
    rw [he]
  have hsum : (∑ y ∈ W, ∑ z ∈ W, (hit c x y z + bit (y ∈ A)*bit (z ∈ A))) ≤
      ∑ _y ∈ W, ∑ _z ∈ W, (1:ℤ) := sum_le_sum fun y _ => sum_le_sum fun z _ => hh y z
  simp only [sum_add_distrib,←mul_sum,e,←sum_mul,sum_const,nsmul_eq_mul,mul_one] at hsum
  simpa only [link,pair,sq] using hsum

lemma full_link (h : Missing c V (P.card+1)) (p : Packing c (V.erase x) P) (hx : x ∈ V) :
    link c V x ≤ 6*(P.card:ℤ)*V.card - 9*(P.card:ℤ)^2 := by
  have p' := expand_pack p (erase_subset _ _)
  let A := V \ used P
  have s : A ⊆ V := sdiff_subset
  have h0 (y : α) (hy : y ∈ A) (z : α) (hz : z ∈ A) : ¬ Rainbow c x y z := by
    intro r
    have ax : x ∈ A :=
      mem_sdiff.mpr ⟨hx,fun h => (mem_erase.mp (used_sub p h)).1 rfl⟩
    have d : ({x,y,z} : (Finset α)) ⊆ A := by simp [insert_subset_iff,ax,hy,hz]
    have dis : Disjoint A (used P) :=
      disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    obtain ⟨p1,c1,_⟩ := extend p' ⟨x,y,z,rfl,r⟩ (Subset.trans d s) (Disjoint.mono_left d dis)
    exact h _ p1 c1
  have eq : (V.card:ℤ)=A.card+3*P.card := by exact_mod_cast (out_card p').symm
  have a := link_cap s h0
  rw [eq] at a ⊢
  linarith

lemma avoid (k : ℕ) {F : (Finset α)} (hf : F.card≤k) (hl : 2*(k:ℤ)*W.card < link c W x) :
    ∃ y ∈ W, ∃ z ∈ W, y ∉ F ∧ z ∉ F ∧ Rainbow c x y z := by
  by_contra! h
  have t := link_cap (W:=W) (A:=W \ F) (c:=c) (x:=x) sdiff_subset
    (fun y hy z hz => h y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1
      (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).2)
  have hc : W.card ≤ (W \ F).card + F.card := by
    have hu : W ⊆ W \ F ∪ F := by
      intro i hi
      by_cases hj : i ∈ F
      · exact mem_union_right _ hj
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hj⟩)
    exact le_trans (card_le_card hu) (card_union_le _ _)
  have hp := mul_nonneg (show (0:ℤ) ≤ W.card by positivity)
    (show (0:ℤ) ≤ (W \ F).card + (k:ℤ) - W.card by omega)
  linarith [sq_nonneg (((W \ F).card:ℤ) - W.card)]

lemma three_sub {S : (Finset α)} (a : x ∈ S) (b : y ∈ S) (d : z ∈ S) :
    ({x,y,z} : (Finset α)) ⊆ S := by simp [insert_subset_iff,a,b,d]

lemma three_dis {a b d : α} (e1 : x≠a) (e2 : x≠b) (e3 : x≠d)
    (e4 : y≠a) (e5 : y≠b) (e6 : y≠d) (e7 : z≠a) (e8 : z≠b) (e9 : z≠d) :
    Disjoint ({x,y,z} : (Finset α)) {a,b,d} := by
  rw [disjoint_left]
  simp only [mem_insert,mem_singleton]
  rintro i (rfl|rfl|rfl) <;> simp [e1,e2,e3,e4,e5,e6,e7,e8,e9]

lemma tri (r : Rainbow c x y z) : Tri c {x,y,z} := ⟨x,y,z,rfl,r⟩

omit [DecidableEq α] in
lemma apart (h : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun e => disjoint_left.mp h hx (e.symm ▸ hy)

lemma avoid2 (h : 4*(W.card:ℤ) < link c W x) (u v : α) :
    ∃ y ∈ W, ∃ z ∈ W, y ≠ u ∧ y ≠ v ∧ z ≠ u ∧ z ≠ v ∧ Rainbow c x y z := by
  have hc : ({u,v} : (Finset α)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  obtain ⟨y,hy,z,hz,ya,za,r⟩ := avoid 2 hc (c:=c) (W:=W) (x:=x) (by norm_num;exact h)
  simp only [mem_insert,mem_singleton,not_or] at ya za
  exact ⟨y,hy,z,hz,ya.1,ya.2,za.1,za.2,r⟩

lemma avoid3 (h : 6*(W.card:ℤ) < link c W x) (u v w : α) :
    ∃ y ∈ W, ∃ z ∈ W, y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ Rainbow c x y z := by
  have hc : ({u,v,w} : (Finset α)).card ≤ 3 := by
    apply (card_insert_le _ _).trans
    have := card_insert_le v ({w} : (Finset α))
    rw [card_singleton] at this
    omega
  obtain ⟨y,hy,z,hz,ya,za,r⟩ := avoid 3 hc (c:=c) (W:=W) (x:=x) (by norm_num;exact h)
  simp only [mem_insert,mem_singleton,not_or] at ya za
  exact ⟨y,hy,z,hz,ya.1,ya.2.1,ya.2.2,za.1,za.2.1,za.2.2,r⟩

lemma star (b : Base c V P W) (hB : B ∈ P) (hx : x ∈ B)
    (h : 4*(W.card:ℤ) < link c W x) (hy : y ∈ B) (hne : y ≠ x) :
    link c W y = 0 := by
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  apply no
  intro r
  obtain ⟨i,hi,j,hj,iu,iv,ju,jv,t⟩ := avoid2 h u v
  have s := b.sep hB
  exact clash2 b hB (tri t) (tri r)
    (three_sub (mem_union_left _ hx) (mem_union_right _ hi) (mem_union_right _ hj))
    (three_sub (mem_union_left _ hy) (mem_union_right _ hu) (mem_union_right _ hv))
    (three_dis hne.symm (apart s hx hu) (apart s hx hv) (apart s.symm hi hy) iu iv
      (apart s.symm hj hy) ju jv)

def marked (c : Colouring α) (W B : (Finset α)) := B.filter fun x => 6*(W.card:ℤ) < link c W x
def rest (c : Colouring α) (W B : (Finset α)) := B \ marked c W B
def weight (c : Colouring α) (W B : (Finset α)) : ℤ := 1 - (marked c W B).card

omit [DecidableEq α] in
lemma mark_sub (c : Colouring α) (W B : (Finset α)) : marked c W B ⊆ B := filter_subset _ _
lemma rest_sub (c : Colouring α) (W B : (Finset α)) : rest c W B ⊆ B := sdiff_subset

lemma center (b : Base c V P W) (hB : B ∈ P) (hx : x ∈ marked c W B) :
    marked c W B={x} ∧ rest c W B=B.erase x ∧ weight c W B=0 := by
  obtain ⟨xb,h⟩ := mem_filter.mp hx
  have e : marked c W B={x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
    intro y hy
    obtain ⟨yb,hh⟩ := mem_filter.mp hy
    rw [mem_singleton]
    by_contra ne
    have l := star b hB xb (by omega) yb ne
    omega
  simp [weight,rest,e,sdiff_singleton_eq_erase]

lemma light (h : ¬ (marked c W B).Nonempty) :
    rest c W B=B ∧ weight c W B=1 ∧ ∀ x ∈ B, link c W x ≤ 6*(W.card:ℤ) := by
  have he := not_nonempty_iff_eq_empty.mp h
  refine ⟨by simp [rest,he],by simp [weight,he],?_⟩
  intro x hx
  exact le_of_not_gt fun t => h ⟨x,mem_filter.mpr ⟨hx,t⟩⟩

lemma weight_range (b : Base c V P W) (hB : B ∈ P) :
    0 ≤ weight c W B ∧ weight c W B ≤ 1 := by
  by_cases h : (marked c W B).Nonempty
  · obtain ⟨x,hx⟩ := h
    rw [(center b hB hx).2.2]
    decide
  rw [(light h).2.1]
  decide

lemma one_block (b : Base c V P W) (hB : B ∈ P) :
    trip c (rest c W B) W W ≤ 12*(W.card:ℤ)*weight c W B := by
  change (∑ x ∈ rest c W B, link c W x) ≤ _
  by_cases h : (marked c W B).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨_,e,w⟩ := center b hB hx
    obtain ⟨xb,hl⟩ := mem_filter.mp hx
    rw [e,w,mul_zero]
    apply le_of_eq
    exact sum_eq_zero fun y hy =>
      star b hB xb (by omega) (mem_erase.mp hy).2 (mem_erase.mp hy).1
  obtain ⟨e,w,h6⟩ := light h
  rw [e,w,mul_one]
  by_cases t : ∃ x ∈ B, 4*(W.card:ℤ) < link c W x
  · obtain ⟨x,hx,hl⟩ := t
    rw [sum_eq_single_of_mem x hx (fun y hy ne => star b hB hx hl hy ne)]
    have := h6 x hx
    omega
  push Not at t
  calc
    _ ≤ ∑ _x ∈ B, 4*(W.card:ℤ) := sum_le_sum t
    _ = _ := by rw [sum_const,nsmul_eq_mul,block_card b.pk hB];push_cast;ring

/- Distinct representatives for two and three large sets. -/
omit [DecidableEq α] in
lemma pick2 {m : ℕ} (hm : 3 ≤ m) (ha : A.card ≤ m) (hb : B.card ≤ m)
    (h : m < A.card + B.card) : ∃ x ∈ A, ∃ y ∈ B, x≠y := by
  by_cases t : 1 < A.card
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0<B.card by omega)
    obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({y} : (Finset α)).card < A.card by simpa)
    exact ⟨x,hx,y,hy,fun e => ne (mem_singleton.mpr e)⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : (Finset α)).card < B.card by rw [card_singleton];omega)
  exact ⟨x,hx,y,hy,fun e => ne (mem_singleton.mpr e.symm)⟩

lemma pick3_aux {m : ℕ} (hm : 3 ≤ m) (ha : A.card ≤ m) (hb : B.card ≤ m)
    (h : m < A.card + B.card) (hc : 2 < C.card) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, x≠y ∧ x≠z ∧ y≠z := by
  obtain ⟨x,hx,y,hy,xy⟩ := pick2 hm ha hb h
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : (Finset α)).card < C.card by simpa [xy])
  simp only [mem_insert,mem_singleton,not_or] at ne
  exact ⟨x,hx,y,hy,z,hz,xy,Ne.symm ne.1,Ne.symm ne.2⟩

lemma pick3 {m : ℕ} (hm : 3 ≤ m) (ha : A.card ≤ m) (hb : B.card ≤ m)
    (hc : C.card ≤ m) (h : 2*m < A.card+B.card+C.card) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, x≠y ∧ x≠z ∧ y≠z := by
  by_cases t : 2 < C.card
  · exact pick3_aux hm ha hb (by omega) t
  by_cases s : 2 < B.card
  · obtain ⟨x,hx,z,hz,y,hy,xz,xy,zy⟩ := pick3_aux hm ha hc (by omega) s
    exact ⟨x,hx,y,hy,z,hz,xy,xz,zy.symm⟩
  obtain ⟨y,hy,z,hz,x,hx,yz,yx,zx⟩ := pick3_aux hm hb hc (by omega) (C:=A) (by omega)
  exact ⟨x,hx,y,hy,z,hz,yx.symm,zx.symm,yz⟩

open Classical in
def choices (c : Colouring α) (W : (Finset α)) (x y : α) := W.filter (Rainbow c x y)

omit [DecidableEq α] in
lemma choices_card (c : Colouring α) (W : (Finset α)) (x y : α) :
    pair c W x y = ((choices c W x y).card:ℤ) := by
  classical
  exact bits W (Rainbow c x y)

omit [DecidableEq α] in
lemma choice (h : z ∈ choices c W x y) : z ∈ W ∧ Rainbow c x y z := by classical exact mem_filter.mp h

omit [DecidableEq α] in
lemma choice_le (c : Colouring α) (W : (Finset α)) (x y : α) :
    (choices c W x y).card ≤ W.card := by classical exact card_filter_le _ _

lemma cross_sep (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P) (hBC : B≠C)
    (hx : x ∈ B) (hy : y ∈ B) (hu : u ∈ C) (hv : v ∈ C)
    (hi : i ∈ W) (hj : j ∈ W) (xy : x≠y) (uv : u≠v) (ij : i≠j) :
    Disjoint ({x,u,i} : (Finset α)) {y,v,j} := by
  have t := b.pk.2 B hB C hC hBC
  exact three_dis xy (apart t hx hv) (apart (b.sep hB) hx hj)
    (apart t.symm hu hy) uv (apart (b.sep hC) hu hj)
    (apart (b.sep hB).symm hi hy) (apart (b.sep hC).symm hi hv) ij

lemma center_cross (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P) (hBC : B≠C)
    (hx : x ∈ B) (hy : y ∈ B) (hu : u ∈ C)
    (hi : i ∈ W) (hj : j ∈ W) (hz : z ∈ W) (xy : x≠y) (iz : i≠z) (jz : j≠z) :
    Disjoint ({x,i,j} : (Finset α)) {y,u,z} :=
  three_dis xy (apart (b.pk.2 B hB C hC hBC) hx hu) (apart (b.sep hB) hx hz)
    (apart (b.sep hB).symm hi hy) (apart (b.sep hC).symm hi hu) iz
    (apart (b.sep hB).symm hj hy) (apart (b.sep hC).symm hj hu) jz

lemma cross_sub (hx : x ∈ B) (hu : u ∈ C) (hi : i ∈ W) :
    ({x,u,i} : (Finset α)) ⊆ B ∪ C ∪ W :=
  three_sub (mem_union_left _ (mem_union_left _ hx)) (mem_union_left _ (mem_union_right _ hu))
    (mem_union_right _ hi)

lemma star_sub (hx : x ∈ B) (hi : i ∈ W) (hj : j ∈ W) :
    ({x,i,j} : (Finset α)) ⊆ B ∪ C ∪ W :=
  three_sub (mem_union_left _ (mem_union_left _ hx)) (mem_union_right _ hi) (mem_union_right _ hj)

lemma diagonal (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P) (hBC : B≠C)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (uv : u≠v) (uw : u≠w) (vw : v≠w) :
    pair c W x u + pair c W y v + pair c W z w ≤ 2*(W.card:ℤ) := by
  by_contra! h
  simp only [choices_card] at h
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ :=
    pick3 b.size (choice_le c W x u) (choice_le c W y v) (choice_le c W z w) (by omega)
  obtain ⟨ai,ti⟩ := choice hi
  obtain ⟨aj,tj⟩ := choice hj
  obtain ⟨al,tl⟩ := choice hl
  exact clash3 b hB hC hBC (tri ti) (tri tj) (tri tl)
    (cross_sub hx hu ai) (cross_sub hy hv aj) (cross_sub hz hw al)
    (cross_sep b hB hC hBC hx hy hu hv ai aj xy uv ij)
    (cross_sep b hB hC hBC hx hz hu hw ai al xz uw il)
    (cross_sep b hB hC hBC hy hz hv hw aj al yz vw jl)

lemma mixed {d : α} (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P) (hBC : B≠C)
    (hd : d ∈ marked c W B) (hx : x ∈ rest c W B) (hy : y ∈ rest c W B)
    (hu : u ∈ C) (hv : v ∈ C) (xy : x≠y) (uv : u≠v) :
    pair c W x u + pair c W y v ≤ (W.card:ℤ) := by
  by_contra! h
  simp only [choices_card] at h
  obtain ⟨i,hi,j,hj,ij⟩ := pick2 b.size (choice_le c W x u) (choice_le c W y v) (by omega)
  obtain ⟨ai,ti⟩ := choice hi
  obtain ⟨aj,tj⟩ := choice hj
  obtain ⟨db,dl⟩ := mem_filter.mp hd
  obtain ⟨a,ha,f,hf,ai',aj',fi,fj,t⟩ :=
    avoid2 (show 4*(W.card:ℤ) < link c W d by omega) i j
  have dx : d ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hd)
  have dy : d ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ hd)
  have xb := (mem_sdiff.mp hx).1
  have yb := (mem_sdiff.mp hy).1
  exact clash3 b hB hC hBC (tri t) (tri ti) (tri tj)
    (star_sub db ha hf) (cross_sub xb hu ai) (cross_sub yb hv aj)
    (center_cross b hB hC hBC db xb hu ha hf ai dx ai' fi)
    (center_cross b hB hC hBC db yb hv ha hf aj dy aj' fj)
    (cross_sep b hB hC hBC xb yb hu hv ai aj xy uv ij)

lemma heavy_same {d : α} (b : Base c V P W) (hB : B ∈ P)
    (hd : d ∈ marked c W B) (hx : x ∈ rest c W B) (hy : y ∈ rest c W B) :
    pair c W x y=0 := by
  apply sum_eq_zero
  intro i hi
  apply no
  intro ti
  obtain ⟨db,dl⟩ := mem_filter.mp hd
  obtain ⟨a,ha,f,hf,ai,_,fi,_,t⟩ :=
    avoid2 (show 4*(W.card:ℤ) < link c W d by omega) i i
  have dx : d ≠ x := fun e => (mem_sdiff.mp hx).2 (e ▸ hd)
  have dy : d ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ hd)
  have xb := (mem_sdiff.mp hx).1
  have yb := (mem_sdiff.mp hy).1
  have s := b.sep hB
  exact clash2 b hB (tri t) (tri ti)
    (three_sub (mem_union_left _ db) (mem_union_right _ ha) (mem_union_right _ hf))
    (three_sub (mem_union_left _ xb) (mem_union_left _ yb) (mem_union_right _ hi))
    (three_dis dx dy (apart s db hi) (apart s.symm ha xb) (apart s.symm ha yb) ai
      (apart s.symm hf xb) (apart s.symm hf yb) fi)

lemma heavy_pair {d e : α} (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P)
    (hd : d ∈ marked c W B) (he : e ∈ marked c W C)
    (hx : x ∈ rest c W B) (hy : y ∈ rest c W C) : pair c W x y=0 := by
  by_cases xy : B=C
  · subst C
    exact heavy_same b hB hd hx hy
  apply sum_eq_zero
  intro i hi
  apply no
  intro ti
  obtain ⟨db,dl⟩ := mem_filter.mp hd
  obtain ⟨ec,el⟩ := mem_filter.mp he
  obtain ⟨a,ha,f,hf,ai,_,fi,_,t⟩ :=
    avoid2 (show 4*(W.card:ℤ) < link c W d by omega) i i
  obtain ⟨j,hj,l,hl,ji,ja,jf,li,la,lf,s⟩ := avoid3 el i a f
  have dx : d ≠ x := fun p => (mem_sdiff.mp hx).2 (p ▸ hd)
  have ey : e ≠ y := fun p => (mem_sdiff.mp hy).2 (p ▸ he)
  have xb := (mem_sdiff.mp hx).1
  have yc := (mem_sdiff.mp hy).1
  have de := apart (b.pk.2 B hB C hC xy) db ec
  exact clash3 b hB hC xy (tri t) (tri s) (tri ti)
    (star_sub db ha hf)
    (three_sub (mem_union_left _ (mem_union_right _ ec))
      (mem_union_right _ hj) (mem_union_right _ hl))
    (cross_sub xb yc hi)
    (three_dis de (apart (b.sep hB) db hj) (apart (b.sep hB) db hl)
      (apart (b.sep hC).symm ha ec) ja.symm la.symm
      (apart (b.sep hC).symm hf ec) jf.symm lf.symm)
    (center_cross b hB hC xy db xb yc ha hf hi dx ai fi)
    (three_dis (apart (b.pk.2 C hC B hB (Ne.symm xy)) ec xb) ey (apart (b.sep hC) ec hi)
      (apart (b.sep hB).symm hj xb) (apart (b.sep hC).symm hj yc) ji
      (apart (b.sep hB).symm hl xb) (apart (b.sep hC).symm hl yc) li)

/- Split the 3 by 3 (respectively 2 by 3) table into three matchings. -/
lemma square_table (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P) :
    trip c B C W ≤ 6*(W.card:ℤ) := by
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp (block_card b.pk hB)
  by_cases h : B=C
  · rw [←h,e]
    simp [trip,xy,xz,yz,pair_self]
    linarith [pair_le c W x y,pair_le c W x z,pair_le c W y x,pair_le c W y z,
      pair_le c W z x,pair_le c W z y]
  obtain ⟨u,v,w,uv,uw,vw,f⟩ := card_eq_three.mp (block_card b.pk hC)
  have hx : x ∈ B := by simp [e]
  have hy : y ∈ B := by simp [e]
  have hz : z ∈ B := by simp [e]
  have hu : u ∈ C := by simp [f]
  have hv : v ∈ C := by simp [f]
  have hw : w ∈ C := by simp [f]
  have d1 := diagonal b hB hC h hx hy hz hu hv hw xy xz yz uv uw vw
  have d2 := diagonal b hB hC h hx hy hz hv hw hu xy xz yz vw uv.symm uw.symm
  have d3 := diagonal b hB hC h hx hy hz hw hu hv xy xz yz uw.symm vw.symm uv
  rw [e,f]
  simp [trip,xy,xz,yz,uv,uw,vw]
  linarith

lemma short_table {d : α} (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P)
    (h : B≠C) (hd : d ∈ marked c W B) : trip c (rest c W B) C W ≤ 3*(W.card:ℤ) := by
  have hc : (rest c W B).card = 2 := by
    rw [(center b hB hd).2.1,card_erase_of_mem (mark_sub c W B hd),block_card b.pk hB]
  obtain ⟨x,y,xy,e⟩ := card_eq_two.mp hc
  obtain ⟨u,v,w,uv,uw,vw,f⟩ := card_eq_three.mp (block_card b.pk hC)
  have hx : x ∈ rest c W B := by simp [e]
  have hy : y ∈ rest c W B := by simp [e]
  have hu : u ∈ C := by simp [f]
  have hv : v ∈ C := by simp [f]
  have hw : w ∈ C := by simp [f]
  have d1 := mixed b hB hC h hd hx hy hu hv xy uv
  have d2 := mixed b hB hC h hd hx hy hv hw xy vw
  have d3 := mixed b hB hC h hd hx hy hw hu xy uw.symm
  rw [e,f]
  simp [trip,xy,uv,uw,vw]
  linarith

lemma two_blocks (b : Base c V P W) (hB : B ∈ P) (hC : C ∈ P) :
    trip c (rest c W B) (rest c W C) W ≤
      3*(W.card:ℤ)*(weight c W B + weight c W C) := by
  by_cases t : (marked c W B).Nonempty
  · obtain ⟨d,hd⟩ := t
    rw [(center b hB hd).2.2,zero_add]
    by_cases s : (marked c W C).Nonempty
    · obtain ⟨e,he⟩ := s
      rw [(center b hC he).2.2,mul_zero]
      exact le_of_eq (sum_eq_zero fun _ hx => sum_eq_zero fun _ hy =>
        heavy_pair b hB hC hd he hx hy)
    rw [(light s).1,(light s).2.1,mul_one]
    exact short_table b hB hC (fun h => s ⟨d,h ▸ hd⟩) hd
  rw [(light t).1,(light t).2.1]
  by_cases s : (marked c W C).Nonempty
  · obtain ⟨e,he⟩ := s
    rw [(center b hC he).2.2,add_zero,mul_one,trip_flip b.graph]
    exact short_table b hC hB (fun h => t ⟨e,h ▸ he⟩) he
  rw [(light s).1,(light s).2.1]
  linarith [square_table b hB hC]

def kept (c : Colouring α) (W : (Finset α)) (P : (Finset (Finset α))) := P.biUnion (rest c W)
def lights (c : Colouring α) (W : (Finset α)) (P : (Finset (Finset α))) := ∑ B ∈ P, weight c W B

lemma lights_bounds (b : Base c V P W) : 0 ≤ lights c W P ∧ lights c W P ≤ P.card := by
  refine ⟨sum_nonneg fun _ h => (weight_range b h).1,?_⟩
  calc
    _ ≤ ∑ _B ∈ P, (1:ℤ) := sum_le_sum fun _ h => (weight_range b h).2
    _ = _ := by simp

lemma kept_sub (c : Colouring α) (W : (Finset α)) (P : (Finset (Finset α))) : kept c W P ⊆ used P := by
  intro x hx
  obtain ⟨B,hB,h⟩ := mem_biUnion.mp hx
  exact in_used.mpr ⟨B,hB,rest_sub c W B h⟩

lemma kept_dis (b : Base c V P W) : (P : Set (Finset α)).PairwiseDisjoint (rest c W) := by
  intro B hB C hC h
  exact Disjoint.mono (rest_sub c W B) (rest_sub c W C) (b.pk.2 B hB C hC h)

lemma kept_card (b : Base c V P W) :
    ((kept c W P).card:ℤ) = 2*P.card + lights c W P := by
  unfold kept lights
  rw [card_biUnion (kept_dis b),Nat.cast_sum]
  calc
    _ = ∑ B ∈ P, (2+weight c W B) := by
      apply sum_congr rfl
      intro B hB
      have h := card_sdiff_add_card_eq_card (mark_sub c W B)
      rw [block_card b.pk hB] at h
      unfold weight rest
      omega
    _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]

lemma kept_sum (b : Base c V P W) (A B : (Finset α)) :
    trip c (kept c W P) A B = ∑ C ∈ P, trip c (rest c W C) A B :=
  sum_biUnion (kept_dis b)

lemma sum_one (b : Base c V P W) :
    trip c (kept c W P) W W ≤ 12*(W.card:ℤ)*lights c W P := by
  unfold lights
  rw [kept_sum b,mul_sum]
  exact sum_le_sum fun _ h => one_block b h

lemma sum_two (b : Base c V P W) :
    trip c (kept c W P) (kept c W P) W ≤ 6*(W.card:ℤ)*P.card*lights c W P := by
  rw [kept_sum b]
  calc
    _ ≤ ∑ B ∈ P, ∑ C ∈ P, (3*(W.card:ℤ)*(weight c W C + weight c W B)) := by
      apply sum_le_sum
      intro B hB
      rw [trip_flip b.graph,kept_sum b]
      exact sum_le_sum fun _ hC => two_blocks b hC hB
    _ = _ := by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      unfold lights
      ring

omit [DecidableEq α] in
lemma trip_mono (c : Colouring α) (h : A ⊆ B) (C D : (Finset α)) :
    trip c A C D ≤ trip c B C D :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sum_nonneg fun _ _ => pair_nn _ _ _ _

omit [DecidableEq α] in
lemma cube (c : Colouring α) (A : (Finset α)) : trip c A A A ≤ (A.card:ℤ)^3 := by
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, (A.card:ℤ) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => pair_le _ _ _ _
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul];ring

lemma split_first (c : Colouring α) (s : Disjoint A B) (C W : (Finset α)) :
    trip c (A ∪ B) C W = trip c A C W + trip c B C W := sum_union s

lemma split_second (G : Graph c) (s : Disjoint A B) (C W : (Finset α)) :
    trip c C (A ∪ B) W = trip c C A W + trip c C B W := by
  rw [trip_flip G,split_first c s,trip_flip G A,trip_flip G B]

lemma split_third (G : Graph c) (s : Disjoint A B) (C W : (Finset α)) :
    trip c C W (A ∪ B) = trip c C W A + trip c C W B := by
  rw [trip_swap G,split_second G s,trip_swap G C A,trip_swap G C B]

lemma expand (G : Graph c) (s : Disjoint A B) :
    trip c (A ∪ B) (A ∪ B) (A ∪ B) =
      trip c A A A + 3*trip c A A B + 3*trip c A B B + trip c B B B := by
  simp only [split_first c s,split_second G s,split_third G s]
  rw [trip_flip G B A A,trip_swap G A B A,trip_flip G B A B,trip_swap G B B A,
    trip_flip G B A B]
  ring

lemma strip (G : Graph c) (h : A ⊆ V) :
    trip c V V V ≤ 3*trip c (V \ A) V V + trip c A A A := by
  have s : Disjoint A (V \ A) := disjoint_sdiff
  have f (X Y : (Finset α)) : trip c V X Y = trip c A X Y + trip c (V \ A) X Y := by
    simpa only [union_sdiff_of_subset h] using split_first c s X Y
  have u := trip_mono c h (V \ A) V
  have v := trip_mono c h (V \ A) A
  rw [trip_flip G A (V \ A),trip_flip G V (V \ A)] at u v
  rw [trip_swap G (V \ A) V A] at v
  rw [f V V,trip_flip G A V V,f A V,trip_swap G A A V,trip_flip G A V A,f A A]
  linarith

lemma upper_num (n m r l : ℤ) (hr : 0 ≤ r) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hm : 0 ≤ m) (h : m + 3*r=n) :
    3*((r-l)*(6*r*n-9*r^2)) + ((2*r+l)^3 + 3*(6*m*r*l) + 3*(12*m*l)) ≤
      18*r*(r+2)*n - 19*r^3 - 108*r^2 := by
  subst n
  have d : 0 ≤ r-l := sub_nonneg.mpr hlr
  have e : 0 ≤ (r-l)*l*(7*r+l) + 36*m*(r-l) + 8*l*r^2 := by positivity
  linarith only [e]

lemma impossible (n r : ℤ) (hr : 0 ≤ r) (h : 34*(r+1) ≤ n) :
    2*(18*r*(r+2)*n - 19*r^3 - 108*r^2) < (r+1)*n*(n+(r+1)) := by
  let t := n-34*(r+1)
  have ht : 0 ≤ t := sub_nonneg.mpr h
  have e : 0 < 4*r^3 + 33*r^2*t + 114*r^2 + r*t^2 + 66*r*t + 1122*r +
      t^2 + 69*t + 1190 := by positivity
  dsimp [t] at e
  linarith only [e]

lemma upper (b : Base c V P W)
    (del : ∀ x ∈ V, ∃ Q, Packing c (V.erase x) Q ∧ Q.card=P.card) :
    trip c V V V ≤ 18*(P.card:ℤ)*(P.card+2)*V.card - 19*(P.card:ℤ)^3 - 108*(P.card:ℤ)^2 := by
  let Y := kept c W P
  let H := V \ (Y ∪ W)
  let r : ℤ := P.card
  let l := lights c W P
  let n : ℤ := V.card
  let m : ℤ := W.card
  have hm : m + 3*r = n := by
    have := out_card b.pk
    rw [←b.out] at this
    dsimp [m,r,n]
    exact_mod_cast this
  have hy : (Y.card:ℤ) = 2*r + l := kept_card b
  have dis : Disjoint Y W := by
    have t : Disjoint (used P) W := by rw [b.out];exact disjoint_sdiff
    exact Disjoint.mono_left (kept_sub c W P) t
  have sub : Y ∪ W ⊆ V := union_subset (Subset.trans (kept_sub c W P) (used_sub b.pk)) b.sub
  have hh : (H.card:ℤ) = r-l := by
    have u := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint dis] at u
    change H.card + (Y.card + W.card) = V.card at u
    change (W.card:ℤ) + 3*r = V.card at hm
    omega
  have all : trip c H V V ≤ (r-l)*(6*r*n-9*r^2) := by
    calc
      _ ≤ ∑ _x ∈ H, (6*r*n-9*r^2) := by
        apply sum_le_sum
        intro x hx
        have hx' := (mem_sdiff.mp hx).1
        obtain ⟨Q,p,e⟩ := del x hx'
        have u := full_link (show Missing c V (Q.card+1) by rw [e];exact b.miss) p hx'
        rw [e] at u
        exact u
      _ = _ := by rw [sum_const,nsmul_eq_mul,hh]
  have hw : trip c W W W=0 := by
    exact sum_eq_zero fun _ hx => sum_eq_zero fun _ hy =>
      sum_eq_zero fun _ hz => no (b.outside hx hy hz)
  have rest_bound : trip c (Y ∪ W) (Y ∪ W) (Y ∪ W) ≤
      (2*r+l)^3 + 3*(6*m*r*l) + 3*(12*m*l) := by
    rw [expand b.graph dis,hw,add_zero,←hy]
    have t1 : trip c Y W W ≤ 12*m*l := sum_one b
    have t2 : trip c Y Y W ≤ 6*m*r*l := sum_two b
    linarith only [cube c Y,t1,t2]
  obtain ⟨hl,hlr⟩ := lights_bounds b
  have ht : trip c V V V ≤ 3*trip c H V V + trip c (Y ∪ W) (Y ∪ W) (Y ∪ W) :=
    strip b.graph sub
  refine le_trans ?_ (upper_num n m r l (by unfold r;positivity) hl hlr
    (by unfold m;positivity) hm)
  linarith only [ht,all,rest_bound]

lemma degree_erase (c : Colouring α) (V : (Finset α)) (x y : α) :
    colourDegree c V y ≤ colourDegree c (V.erase x) y + 1 := by
  unfold colourDegree
  apply le_trans _ (card_insert_le (c y x) _)
  apply card_le_card
  intro a ha
  obtain ⟨nz,h⟩ := mem_erase.mp ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  by_cases e : z=x
  · exact mem_insert.mpr (.inl (by rw [e]))
  exact mem_insert_of_mem (mem_erase.mpr ⟨nz,mem_image.mpr ⟨z,mem_erase.mpr ⟨e,hz⟩,rfl⟩⟩)

theorem packing_bound (G : Graph c) (k : ℕ) (V : (Finset α)) (hn : 34*k ≤ V.card)
    (hc : ∀ x ∈ V, V.card+k ≤ 2*colourDegree c V x) :
    ∃ P, Packing c V P ∧ P.card=k := by
  induction k generalizing V with
  | zero => exact ⟨∅,by simp [Packing],card_empty⟩
  | succ r ih =>
    obtain ⟨P,p,hp⟩ := ih V (by omega) (fun x hx => by have := hc x hx;omega)
    have del (x : α) (hx : x ∈ V) : ∃ Q, Packing c (V.erase x) Q ∧ Q.card=P.card := by
      rw [hp]
      have h := card_erase_of_mem hx
      apply ih _ (by omega)
      intro y hy
      have := hc y (mem_erase.mp hy).2
      have := degree_erase c V x y
      omega
    by_contra! h
    let W := V \ used P
    have sc : W.card + 3*P.card=V.card := out_card p
    have b : Base c V P W := ⟨G,p,rfl,by rw [hp];exact h,by omega⟩
    have t := upper b del
    have u := lower G (show 1 ≤ r+1 by omega) hn hc
    rw [hp] at t
    push_cast at u
    have f := impossible V.card r (by positivity) (by omega)
    linarith only [f,t,u]

end

end TrianglePacking

namespace TrianglePacking

open Finset SimpleGraph OMA.S_hu_li_yang_rainbow_corradid_hajnal_conjecture

variable {α : Type} {G : SimpleGraph α} {x y z : α} {k : ℕ}

/- Shift all labels by one so that zero can denote a missing edge. -/
open Classical in
noncomputable def encode (C : G.EdgeLabeling ℕ) (x y : α) : ℕ :=
  if h : G.Adj x y then C.get x y h + 1 else 0

lemma encode_get (C : G.EdgeLabeling ℕ) (h : G.Adj x y) :
    encode C x y = C.get x y h + 1 := by unfold encode;rw [dif_pos h]

lemma encode_missing (C : G.EdgeLabeling ℕ) (h : ¬ G.Adj x y) :
    encode C x y = 0 := by unfold encode;rw [dif_neg h]

lemma encoded_graph (C : G.EdgeLabeling ℕ) : Graph (encode C) := by
  refine ⟨fun x => encode_missing C (by simp),?_⟩
  intro x y
  by_cases h : G.Adj x y
  · rw [encode_get C h,encode_get C h.symm,EdgeLabeling.get_comm x y h.symm]
  rw [encode_missing C h,encode_missing C (show ¬ G.Adj y x from fun a => h a.symm)]

lemma encoded_degree [Fintype α] (C : G.EdgeLabeling ℕ) (v : α) :
    colorDegree C v ≤ colourDegree (encode C) univ v := by
  unfold colorDegree colourDegree
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn Nat.succ _ Nat.succ_injective.injOn
  rintro a ⟨⟨e,he⟩,hv,rfl⟩
  obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hv
  change e = Sym2.mk v y at hy
  subst e
  have t := G.mem_edgeSet.mp he
  exact mem_erase.mpr ⟨Nat.succ_ne_zero _,mem_image.mpr ⟨y,mem_univ _,encode_get C t⟩⟩

lemma decode_tri {C : G.EdgeLabeling ℕ} (h : Rainbow (encode C) x y z) :
    IsRainbowTriangle C x y z := by
  obtain ⟨_,_,_,a,b,d,f,g,i⟩ := h
  have xy : G.Adj x y := by by_contra t;exact a (encode_missing C t)
  have xz : G.Adj x z := by by_contra t;exact b (encode_missing C t)
  have yz : G.Adj y z := by by_contra t;exact d (encode_missing C t)
  simp only [encode_get C xy,encode_get C xz,encode_get C yz,ne_eq,Nat.add_right_cancel_iff] at f g i
  exact ⟨xy,yz,xz,g,f,Ne.symm i⟩

lemma decode [DecidableEq α] {C : G.EdgeLabeling ℕ} {V : Finset α}
    {P : Finset (Finset α)} (p : Packing (encode C) V P) (h : P.card=k) :
    HasDisjointRainbowTriangles C k := by
  let F : Fin k ≃ ↥P := (equivFinOfCardEq h).symm
  have witnesses (i : Fin k) : ∃ a b d : α, (F i).val = {a,b,d} ∧ Rainbow (encode C) a b d :=
    (p.1 _ (F i).property).2
  choose a b d e t using witnesses
  let T (i : Fin k) : Fin 3 → α := ![a i, b i, d i]
  have mem (i : Fin k) (j : Fin 3) : T i j ∈ (F i).val := by
    rw [e]
    fin_cases j <;> simp [T]
  have inj (i : Fin k) : Function.Injective (T i) := by
    obtain ⟨ab,ad,bd,_⟩ := t i
    intro u v
    fin_cases u <;> fin_cases v <;> simp [T,ab,ad,bd,ab.symm,ad.symm,bd.symm]
  refine ⟨T,?_,fun i => decode_tri (t i)⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ (he : T i u=T j v)
  have ij : i=j := by
    by_contra ne
    have nd : (F i).val ≠ (F j).val := fun eq => ne (F.injective (Subtype.ext eq))
    exact disjoint_left.mp (p.2 _ (F i).property _ (F j).property nd)
      (mem i u) (he.symm ▸ mem j v)
  subst j
  rw [inj i he]

end TrianglePacking

theorem OMA.solution : type_of% @OMA.S_hu_li_yang_rainbow_corradid_hajnal_conjecture.main := by
  refine ⟨34,by norm_num,?_⟩
  intro k _ n hn G C h
  have size : 34*k ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast hn
  have deg (x : Fin n) (_ : x ∈ Finset.univ) :
      (Finset.univ : Finset (Fin n)).card + k ≤
      2*TrianglePacking.colourDegree (TrianglePacking.encode C) Finset.univ x := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact le_trans (h x) (Nat.mul_le_mul_left _ (TrianglePacking.encoded_degree C x))
  obtain ⟨P,p,hP⟩ := TrianglePacking.packing_bound (TrianglePacking.encoded_graph C) k
    Finset.univ size deg
  exact TrianglePacking.decode p hP
