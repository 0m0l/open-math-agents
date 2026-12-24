import OMAReductions.R_mse_4941096_R4

/-!
# The three-element layer invariant for width four

For a layer A of size three, write B for its strict successors.
Suppose B has size three. A sink in A points to all of B.
Otherwise A is a directed triangle. If a point p of B is missed by
some but not all of A, follow the triangle across a transition from
a miss to a hit. The two other points of B then each have at most
one successor outside the six points. Two distinct misses force
a tournament on six integers, impossible in width four. A single
miss would force the other two points to hit each other.
-/

namespace ThreeLayer
open Finset OMA.S_mse_4941096
open scoped Classical


variable {out : ℤ → Finset ℤ} {A : Finset ℤ}

lemma apart {b : ℤ} (hb : b ∈ (fun S : Finset ℤ => S.biUnion out \ S) A) : b ∉ A := (mem_sdiff.mp hb).2

lemma inside {a : ℤ} (ha : a ∈ A) : out a ⊆ A ∪ (fun S : Finset ℤ => S.biUnion out \ S) A := by
  intro b he
  by_cases h : b ∈ A
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,ha,he⟩,h⟩)

lemma six_bound (hg : exampleGraph out)
    (hw : ∀ v w, w ∈ out v → v-4 ≤ w ∧ w ≤ v+4)
    (U : Finset ℤ) (hu : U.card = 6) :
    (∑ i ∈ U, (out i ∩ U).card) < 15 := by
  have ne : U.Nonempty := card_pos.mp (by omega)
  let a := U.min' ne
  let b := U.max' ne
  have aU : a ∈ U := min'_mem _ _
  have bU : b ∈ U := max'_mem _ _
  have span : a+4 < b := by
    have sub : U ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have := card_le_card sub
    rw [Int.card_Icc] at this
    omega
  let e (i j : ℤ) : ℕ := if j ∈ out i then 1 else 0
  have le (i j : ℤ) : e i j + e j i ≤ if i = j then 0 else 1 := by
    by_cases h : i=j
    · subst j; simp [e,hg.1]
    · by_cases h' : j ∈ out i
      · simp [e,h,h',hg.2.1 i j h']
      · simp [e,h,h'];split <;> omega
  have strict : e a b + e b a < if a = b then 0 else 1 := by
    have h : b ∉ out a := fun h => span.not_ge (hw _ _ h).2
    have k : a ∉ out b := by intro he;have := hw _ _ he;omega
    simp [e,h,k,show a ≠ b by omega]
  have less : (∑ i ∈ U, ∑ j ∈ U, (e i j + e j i)) <
      ∑ i ∈ U, ∑ j ∈ U, (if i = j then (0:ℕ) else 1) :=
    sum_lt_sum (fun i _ => sum_le_sum (fun j _ => le i j))
      ⟨a,aU,sum_lt_sum (fun j _ => le a j) ⟨b,bU,strict⟩⟩
  have rows (i : ℤ) : ∑ j ∈ U, e i j = (out i ∩ U).card := by
    rw [inter_comm,show U ∩ out i = U.filter (· ∈ out i) by ext;simp]
    simp [e,card_filter]
  have off (i : ℤ) (hi : i ∈ U) : (∑ j ∈ U, if i = j then (0:ℕ) else 1) = 5 := by
    rw [← sum_erase_add _ _ hi]
    simp [show (∑ j ∈ U.erase i, if i=j then (0:ℕ) else 1) =
      ∑ _j ∈ U.erase i, (1:ℕ) from sum_congr rfl fun j hj =>
        if_neg (Ne.symm (mem_erase.mp hj).1),card_erase_of_mem hi,hu]
  have val : (∑ i ∈ U, ∑ j ∈ U, (if i = j then (0:ℕ) else 1)) = 30 := by
    rw [sum_congr rfl off]
    simp [hu]
  simp only [sum_add_distrib] at less
  rw [sum_comm (s := U) (t := U) (f := fun i j => e j i),val] at less
  simp only [rows] at less
  omega

lemma triangle (hg : exampleGraph out) (ha : A.card = 3)
    (cy : ∀ x ∈ A, ∃ y ∈ A, y ∈ out x) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = {x,y,z} ∧
      y ∈ out x ∧ z ∈ out y ∧ x ∈ out z := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp ha
  have step (u v w : ℤ) (e : ({x,y,z} : Finset ℤ) = {u,v,w}) (hv : v ∈ out u) : w ∈ out v := by
    obtain ⟨t,ht,et⟩ := cy v (by rw [e];simp)
    rw [e] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact (hg.2.1 _ _ hv et).elim
    · exact (hg.1 _ et).elim
    · exact et
  obtain ⟨u,hu,eu⟩ := cy x (by simp)
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with h|h|h
  · exact (hg.1 _ (h ▸ eu)).elim
  · rw [h] at eu
    have ey := step x y z rfl eu
    exact ⟨x,y,z,xy,xz,yz,rfl,eu,ey,step y z x (by ext; simp;tauto) ey⟩
  · rw [h] at eu
    have e := show ({x,y,z} : Finset ℤ) = {x,z,y} by ext; simp;tauto
    have ez := step x z y e eu
    exact ⟨x,z,y,xz,xy,yz.symm,e,eu,ez,step z y x (by ext; simp;tauto) ez⟩

lemma transition (hg : exampleGraph out) (ha : A.card = 3)
    (cy : ∀ x ∈ A, ∃ y ∈ A, y ∈ out x)
    {p : ℤ} (hp : p ∈ (fun S : Finset ℤ => S.biUnion out \ S) A) (miss : ∃ x ∈ A, p ∉ out x) :
    ∃ u ∈ A, ∃ v ∈ A, v ∈ out u ∧ p ∉ out u ∧ p ∈ out v := by
  obtain ⟨x,y,z,_,_,_,he,xy,yz,zx⟩ := triangle hg ha cy
  obtain ⟨a,ha',na⟩ := miss
  obtain ⟨b,hb,pb⟩ := mem_biUnion.mp (mem_sdiff.mp hp).1
  rw [he] at ha' hb ⊢
  simp only [mem_insert,mem_singleton] at ha' hb
  by_contra! bad
  have f (u v : ℤ) (hu : u ∈ ({x,y,z} : Finset ℤ)) (hv : v ∈ ({x,y,z} : Finset ℤ))
      (e : v ∈ out u) (h : p ∉ out u) : p ∉ out v := bad u hu v hv e h
  have f1 := f x y (by simp) (by simp) xy
  have f2 := f y z (by simp) (by simp) yz
  have f3 := f z x (by simp) (by simp) zx
  rcases ha' with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> tauto

/-- If p is missed, every other member of B has at least two of
its successors inside the six vertices of A ∪ B. -/
lemma internal (hg : exampleGraph out) (deg : ∀ v, 3 ≤ (out v).card)
    (ha : A.card = 3) (hb : ((fun S : Finset ℤ => S.biUnion out \ S) A).card = 3)
    (cy : ∀ x ∈ A, ∃ y ∈ A, y ∈ out x)
    {p : ℤ} (hp : p ∈ (fun S : Finset ℤ => S.biUnion out \ S) A) (miss : ∃ x ∈ A, p ∉ out x)
    {b : ℤ} (hB : b ∈ (fun S : Finset ℤ => S.biUnion out \ S) A) (bp : b ≠ p) :
    2 ≤ (out b ∩ (A ∪ (fun S : Finset ℤ => S.biUnion out \ S) A)).card := by
  obtain ⟨u,hu,v,hv,uv,nu,pv⟩ := transition hg ha cy hp miss
  obtain ⟨w,hw,vw⟩ := cy v hv
  have uv' : u ≠ v := by rintro rfl; exact hg.1 _ uv
  have vw' : v ≠ w := by rintro rfl; exact hg.1 _ vw
  have uw' : u ≠ w := by rintro rfl; exact hg.2.1 _ _ uv vw
  have eq : ({u,v,w} : Finset ℤ) = A := by
    apply eq_of_subset_of_card_le (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw)))
    rw [ha];simp [uv',uw',vw']
  have nw : w ∉ out u := by
    obtain ⟨z,hz,wz⟩ := cy w hw
    rw [← eq] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hg.2.1 _ _ wz
    · exact (hg.2.1 _ _ vw wz).elim
    · exact (hg.1 _ wz).elim
  let T := insert v (((fun S : Finset ℤ => S.biUnion out \ S) A).erase p)
  have sub : out u ⊆ T := by
    intro y hy
    rcases mem_union.mp (inside hu hy) with h | h
    · rw [← eq] at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact (hg.1 _ hy).elim
      · exact mem_insert_self _ _
      · exact (nw hy).elim
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => nu (e ▸ hy),h⟩)
  have ct : T.card = 3 := by
    have vn : v ∉ ((fun S : Finset ℤ => S.biUnion out \ S) A).erase p := fun h => apart (mem_erase.mp h).2 hv
    rw [show T = _ from rfl,card_insert_of_notMem vn,card_erase_of_mem hp,hb]
  have eu := eq_of_subset_of_card_le sub (ct.le.trans (deg u))
  have ub : b ∈ out u := by rw [eu]; exact mem_insert_of_mem (mem_erase.mpr ⟨bp,hB⟩)
  let U := A ∪ (fun S : Finset ℤ => S.biUnion out \ S) A
  have ps : p ∈ second out u := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,uv,pv⟩,nu⟩
  have ws : w ∈ second out u := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,uv,vw⟩,nw⟩
  have pw : p ≠ w := fun e => apart hp (e.symm ▸ hw)
  have e1 : insert p (insert w (out b \ U)) ⊆ second out u := by
    apply insert_subset ps
    apply insert_subset ws
    intro z hz
    obtain ⟨bz,zu⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,ub,bz⟩,fun h => zu (inside hu h)⟩
  have cap := card_le_card e1
  have wn : w ∉ out b \ U := fun h => (mem_sdiff.mp h).2 (mem_union_left _ hw)
  have pn : p ∉ out b \ U := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hp)
  rw [card_insert_of_notMem (by simp [pw,pn]),card_insert_of_notMem wn,← hg.2.2.2.2,eu,ct] at cap
  have := card_sdiff_add_card_inter (out b) U
  have := deg b
  change 2 ≤ (out b ∩ U).card
  omega

lemma complete (hg : exampleGraph out)
    (hw : ∀ v w, w ∈ out v → v-4 ≤ w ∧ w ≤ v+4)
    (deg : ∀ v, 3 ≤ (out v).card)
    (ha : A.card = 3) (hb : ((fun S : Finset ℤ => S.biUnion out \ S) A).card = 3)
    (cy : ∀ x ∈ A, ∃ y ∈ A, y ∈ out x) :
    ∀ x ∈ A, (fun S : Finset ℤ => S.biUnion out \ S) A ⊆ out x := by
  intro x hx p hp
  by_contra no
  let B := (fun S : Finset ℤ => S.biUnion out \ S) A
  let U := A ∪ B
  have dis : Disjoint A B := disjoint_left.mpr fun _ h k => apart k h
  have cu : U.card = 6 := by rw [show U = _ from rfl,card_union_of_disjoint dis,ha,show B.card=3 from hb]
  have k (b : ℤ) (h : b ∈ B) (ne : b ≠ p) : 2 ≤ (out b ∩ U).card :=
    internal hg deg ha hb cy hp ⟨x,hx,no⟩ h ne
  by_cases secondMiss : ∃ q ∈ B, q ≠ p ∧ ∃ a ∈ A, q ∉ out a
  · obtain ⟨q,hq,qp,mq⟩ := secondMiss
    have low (b : ℤ) (h : b ∈ B) : 2 ≤ (out b ∩ U).card := by
      by_cases e : b = p
      · subst b
        exact internal hg deg ha hb cy hq mq hp (Ne.symm qp)
      exact k b h e
    have high (a : ℤ) (h : a ∈ A) : 3 ≤ (out a ∩ U).card := by
      rw [inter_eq_left.mpr (show out a ⊆ U from inside h)]
      exact deg a
    have s1 := sum_le_sum high
    have s2 := sum_le_sum low
    have bad := six_bound hg hw U cu
    rw [show U = A ∪ B from rfl,sum_union dis] at bad
    have hb' : B.card = 3 := hb
    rw [sum_const,ha,smul_eq_mul] at s1
    rw [sum_const,hb',smul_eq_mul] at s2
    change (∑ i ∈ A, (out i ∩ U).card) + (∑ i ∈ B, (out i ∩ U).card) < 15 at bad
    omega
  · have all (b : ℤ) (h : b ∈ B) (ne : b ≠ p) : out b ∩ U = B.erase b := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨by',yu⟩ := mem_inter.mp hy
        apply mem_erase.mpr
        refine ⟨fun e => hg.1 _ (e ▸ by'),(mem_union.mp yu).resolve_left ?_⟩
        intro ya
        exact secondMiss ⟨b,h,ne,y,ya,hg.2.1 _ _ by'⟩
      · rw [card_erase_of_mem h,show B.card = 3 from hb]
        exact k b h ne
    have cp : (B.erase p).card = 2 := by rw [card_erase_of_mem (show p ∈ B from hp),show B.card = 3 from hb]
    obtain ⟨u,v,uv,e⟩ := card_eq_two.mp cp
    obtain ⟨up,ub⟩ := mem_erase.mp (show u ∈ B.erase p by rw [e];simp)
    obtain ⟨vp,vb⟩ := mem_erase.mp (show v ∈ B.erase p by rw [e];simp)
    have a : v ∈ out u ∩ U := by rw [all u ub up]; exact mem_erase.mpr ⟨Ne.symm uv,vb⟩
    have b : u ∈ out v ∩ U := by rw [all v vb vp]; exact mem_erase.mpr ⟨uv,ub⟩
    exact hg.2.1 _ _ (mem_inter.mp a).1 (mem_inter.mp b).1

theorem advance {out : ℤ → Finset ℤ} (hg : exampleGraph out)
    (hw : ∀ v w, w ∈ out v → v-4 ≤ w ∧ w ≤ v+4)
    (deg : ∀ v, 3 ≤ (out v).card) (A : Finset ℤ)
    (ha : A.card = 3) (hb : ((fun S : Finset ℤ => S.biUnion out \ S) A).card = 3) :
    ((fun S : Finset ℤ => S.biUnion out \ S) ((fun S : Finset ℤ => S.biUnion out \ S) A)).card = 3 ∧ ∃ v, (fun S : Finset ℤ => S.biUnion out \ S) A ⊆ out v := by
  by_cases cy : ∀ x ∈ A, ∃ y ∈ A, y ∈ out x
  · have all := complete hg hw deg ha hb cy
    obtain ⟨x,y,z,xy,xz,yz,eq,ex,ey,ez⟩ := triangle hg ha cy
    have xa : x ∈ A := by rw [eq];simp
    have ya : y ∈ A := by rw [eq];simp
    have za : z ∈ A := by rw [eq];simp
    let B := (fun S : Finset ℤ => S.biUnion out \ S) A
    have yb : y ∉ B := fun h => apart h ya
    have zb : z ∉ B := fun h => apart h za
    have nr (a : ℤ) (h : a ∈ A) : a ∉ B.biUnion out := by
      intro hu
      obtain ⟨b,hb,ba⟩ := mem_biUnion.mp hu
      exact hg.2.1 _ _ (all _ h hb) ba
    have rx : out x = insert y B := by
      apply Subset.antisymm _ (insert_subset ex (all _ xa))
      intro w he
      rcases mem_union.mp (inside xa he) with h|h
      · rw [eq] at h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact (hg.1 _ he).elim
        · exact mem_insert_self _ _
        · exact (hg.2.1 _ _ ez he).elim
      · exact mem_insert_of_mem h
    have ry : out y = insert z B := by
      apply Subset.antisymm _ (insert_subset ey (all _ ya))
      intro w he
      rcases mem_union.mp (inside ya he) with h|h
      · rw [eq] at h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact (hg.2.1 _ _ ex he).elim
        · exact (hg.1 _ he).elim
        · exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    have rs : second out x = insert z ((fun S : Finset ℤ => S.biUnion out \ S) B) := by
      ext w
      rw [second,rx,biUnion_insert,ry]
      simp only [mem_sdiff,mem_insert,mem_union]
      by_cases h : w = z
      · subst w; simp [Ne.symm yz,zb]
      by_cases e : w = y
      · subst w; simp [yz,nr _ ya]
      tauto
    have zc : z ∉ (fun S : Finset ℤ => S.biUnion out \ S) B := fun h => nr z za (mem_sdiff.mp h).1
    have count := hg.2.2.2.2 x
    rw [rs,rx,card_insert_of_notMem yb,card_insert_of_notMem zc] at count
    exact ⟨(Nat.succ.inj count).symm.trans hb,x,all _ xa⟩
  · push Not at cy
    obtain ⟨x,xa,sink⟩ := cy
    have eq : out x = (fun S : Finset ℤ => S.biUnion out \ S) A := by
      apply eq_of_subset_of_card_le _ (hb.le.trans (deg x))
      exact fun w he => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,xa,he⟩,fun h => sink w h he⟩
    refine ⟨?_,x,eq.ge⟩
    rw [← eq]
    exact (hg.2.2.2.2 x).symm.trans (eq ▸ hb)

end ThreeLayer

namespace WidthFourLayers
open Finset


lemma reach_closed {out : ℤ → Finset ℤ} {P : ℤ → Prop}
    (closed : ∀ x, P x → ∀ y ∈ out x, P y) {x y : ℤ} (hx : P x)
    (path : Relation.ReflTransGen (fun i j => j ∈ out i) x y) : P y := by
  induction path with
  | refl => exact hx
  | tail _ edge ih => exact closed _ ih _ edge

theorem impossible {out : ℤ → Finset ℤ} {W : ℤ} (hW : 0 ≤ W)
    (conn : ∀ x y, Relation.ReflTransGen (fun i j => j ∈ out i) x y)
    (width : ∀ x y, y ∈ out x → x-W ≤ y ∧ y ≤ x+W)
    (layers : ℕ → Finset ℤ) (nonempty : ∀ n, (layers n).Nonempty)
    (next : ∀ n, layers (n+1) = (layers n).biUnion out \ layers n)
    (diam : ∀ n x, x ∈ layers n → ∀ y ∈ layers n, x-2*W ≤ y ∧ y ≤ x+2*W) : False := by
  classical
  have edge (n : ℕ) (x y : ℤ) (hx : x ∈ layers n) (hy : y ∈ out x) :
      y ∈ layers n ∨ y ∈ layers (n+1) := by
    by_cases h : y ∈ layers n
    · exact .inl h
    right
    rw [next]
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,h⟩
  obtain ⟨start,hstart⟩ := nonempty 0
  have no_repeat (i j : ℕ) (lt : i < j) (same : layers i = layers j) : False := by
    let T := (range j).biUnion layers
    have inside (n : ℕ) (hn : n < j) {x : ℤ} (hx : x ∈ layers n) : x ∈ T :=
      mem_biUnion.mpr ⟨n,mem_range.mpr hn,hx⟩
    have closed (x : ℤ) (hx : x ∈ T) (y : ℤ) (hy : y ∈ out x) : y ∈ T := by
      obtain ⟨n,hn,hx⟩ := mem_biUnion.mp hx
      have hnj := mem_range.mp hn
      rcases edge n x y hx hy with e | e
      · exact inside n hnj e
      by_cases short : n+1 < j
      · exact inside (n+1) short e
      · have last : n+1=j := by omega
        rw [last,← same] at e
        exact inside i lt e
    obtain ⟨upper,hu⟩ := T.finite_toSet.bddAbove
    have h := reach_closed closed (inside 0 (by omega) hstart) (conn start (upper+1))
    have bad : upper+1 ≤ upper := hu (show upper+1 ∈ (T : Set ℤ) from h)
    omega
  have inj : Function.Injective layers := by
    intro i j same
    rcases lt_trichotomy i j with lt | eq | gt
    · exact False.elim (no_repeat i j lt same)
    · exact eq
    · exact False.elim (no_repeat j i gt same.symm)
  let near := (Icc (-3*W) (3*W)).powerset
  have fin : (layers ⁻¹' (near : Set (Finset ℤ))).Finite :=
    Set.Finite.preimage inj.injOn near.finite_toSet
  obtain ⟨bound,hbound⟩ := fin.bddAbove
  let n0 := bound+1
  have far (n : ℕ) (hn : n0 ≤ n) (x : ℤ) (hx : x ∈ layers n) :
      x < -W ∨ W < x := by
    by_contra! close
    have hsub : layers n ⊆ Icc (-3*W) (3*W) := by
      intro y hy
      have := diam n x hx y hy
      exact mem_Icc.mpr (by omega)
    have member : n ∈ layers ⁻¹' (near : Set (Finset ℤ)) := mem_powerset.mpr hsub
    have bad : n ≤ bound := hbound member
    dsimp [n0] at hn
    omega
  have reached (y : ℤ) : ∃ n, y ∈ layers n := by
    apply reach_closed (P := fun z => ∃ n, z ∈ layers n) _ ⟨0,hstart⟩ (conn start y)
    rintro x ⟨n,hx⟩ y e
    rcases edge n x y hx e with h | h
    · exact ⟨n,h⟩
    · exact ⟨n+1,h⟩
  let initial := (range n0).biUnion layers
  have early (n : ℕ) (hn : n < n0) {x : ℤ} (hx : x ∈ layers n) : x ∈ initial :=
    mem_biUnion.mpr ⟨n,mem_range.mpr hn,hx⟩
  have predecessor (n : ℕ) (y : ℤ) (hy : y ∈ layers (n+1)) :
      ∃ x ∈ layers n, y ∈ out x := by
    rw [next] at hy
    exact mem_biUnion.mp (mem_sdiff.mp hy).1
  obtain ⟨base,hbase⟩ := nonempty n0
  have side (k : ℕ) : ∀ y ∈ layers (n0+k), (y < -W ↔ base < -W) := by
    induction k with
    | zero =>
      intro y hy
      rw [Nat.add_zero] at hy
      have gap := diam n0 base hbase y hy
      rcases far n0 le_rfl base hbase with hb | hb <;>
        rcases far n0 le_rfl y hy with h | h <;> (constructor <;> intro <;> omega)
    | succ k ih =>
      intro y hy
      obtain ⟨x,hx,e⟩ := predecessor (n0+k) y hy
      have w := width x y e
      have same : (y < -W ↔ x < -W) := by
        rcases far (n0+k) (by omega) x hx with hx' | hx' <;>
          rcases far (n0+(k+1)) (by omega) y hy with h | h <;>
            (constructor <;> intro <;> omega)
      exact same.trans (ih x hx)
  obtain ⟨upper,hu⟩ := initial.finite_toSet.bddAbove
  obtain ⟨lower,hl⟩ := initial.finite_toSet.bddBelow
  let y := if base < -W then max upper W + 1 else min lower (-W) - 1
  obtain ⟨n,hy⟩ := reached y
  by_cases h : n < n0
  · have top : y ≤ upper := hu (show y ∈ (initial : Set ℤ) from early n h hy)
    have bottom : lower ≤ y := hl (show y ∈ (initial : Set ℤ) from early n h hy)
    dsimp [y] at top bottom
    split_ifs at top bottom <;> omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n0 ≤ n)
    have e := side k y hy
    by_cases hb : base < -W
    · have bad := e.mpr hb
      simp only [y, if_pos hb] at bad
      omega
    · apply hb
      apply e.mp
      dsimp [y]
      rw [if_neg hb]
      omega

end WidthFourLayers

namespace WidthFourLayers
open Finset OMA.S_mse_4941096 OMA.R_mse_4941096_R4

/-- The layer construction works from any degree-three vertex. -/
theorem no_degree_three {out : ℤ → Finset ℤ} (hg : exampleGraph out)
    (hw : ∀ x y, y ∈ out x → x-4 ≤ y ∧ y ≤ x+4)
    (v : ℤ) (hv : (out v).card = 3) : False := by
  let L (n : ℕ) := ((fun S : Finset ℤ => S.biUnion out \ S))^[n] (out v)
  have succ (n : ℕ) : L (n+1) = (fun S : Finset ℤ => S.biUnion out \ S) (L n) :=
    Function.iterate_succ_apply' _ _ _
  have deg := all_degrees_ge_three hg
  have sizes (n : ℕ) : (L n).card = 3 ∧ ((fun S : Finset ℤ => S.biUnion out \ S) (L n)).card = 3 := by
    induction n with
    | zero =>
      refine ⟨hv, ?_⟩
      exact (hg.2.2.2.2 v).symm.trans hv
    | succ n ih =>
      rw [succ]
      exact ⟨ih.2, (ThreeLayer.advance hg hw deg (L n) ih.1 ih.2).1⟩
  have cover (n : ℕ) : ∃ x, L n ⊆ out x := by
    cases n with
    | zero => exact ⟨v, Subset.rfl⟩
    | succ n =>
      rw [succ]
      exact (ThreeLayer.advance hg hw deg (L n) (sizes n).1 (sizes n).2).2
  apply impossible (W := 4) (by norm_num) hg.2.2.1 hw L
  · intro n
    exact card_pos.mp (by rw [(sizes n).1]; decide)
  · intro n
    exact succ n
  · intro n x hx y hy
    obtain ⟨z,hz⟩ := cover n
    have bx := hw z x (hz hx)
    have by' := hw z y (hz hy)
    omega

end WidthFourLayers

/-!
# The sparse graph obstruction starts at width five

The width-four case is excluded by following successive three-element
layers and using their bounded diameter to contradict strong connectivity.
The remaining widths split into width five and widths six and above.
-/
namespace OMA.R_mse_4941096_R4_H3_R2
open Finset OMA.S_mse_4941096

/-- The sparse obstruction at width exactly five. -/
def H1 : Prop :=
  ∀ out : ℤ → Finset ℤ, exampleGraph out →
    (∀ v w, w ∈ out v → v-5 ≤ w ∧ w ≤ v+5) →
    (∃ v w, w ∈ out v ∧ (w = v-5 ∨ w = v+5)) →
    ∀ v : ℤ, (∀ u, (out v).card ≤ (out u).card) →
    (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) →
    3 ≤ (out v).card → (out v).card < 5 → False

/-- The sparse obstruction at widths at least six. -/
def H2 : Prop :=
  ∀ out : ℤ → Finset ℤ, exampleGraph out → ∀ W : ℕ, 6 ≤ W →
    (∀ v w, w ∈ out v → v-W ≤ w ∧ w ≤ v+W) →
    (∃ v w, w ∈ out v ∧ (w = v-W ∨ w = v+W)) →
    ∀ v : ℤ, (∀ u, (out v).card ≤ (out u).card) →
    (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) →
    3 ≤ (out v).card → (out v).card < W → False

theorem main : H1 → H2 → OMA.R_mse_4941096_R4.H3 := by
  intro five larger out hg W hW hw attained v min cyclic h3 sparse
  by_cases four : W = 4
  · subst W
    exact WidthFourLayers.no_degree_three hg (by simpa using hw) v (by omega)
  by_cases exactly_five : W = 5
  · subst W
    exact five out hg (by simpa using hw) (by simpa using attained) v min cyclic h3 sparse
  exact larger out hg W (by omega) hw attained v min cyclic h3 sparse

end OMA.R_mse_4941096_R4_H3_R2
