import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @mjkang-estrella
/-!
# A low-degree vertex off a longest cycle

Use a longest path P outside the cycle C. Under the contrary degree
hypothesis its two ends have sufficiently many neighbours on P to
close P up into a cycle whenever P is longer than C. When P is shorter,
take the successive translates on C of the neighbourhood of one end.
They must miss the neighbourhood of the other end, since otherwise
inserting P in place of a short arc gives a longer cycle. Counting the
union of these translates gives the contradiction.
-/

namespace OffLongest
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {p f : ℕ → V} {k c : ℕ}

structure Strand (G : SimpleGraph V) (p : ℕ → V) (k : ℕ) : Prop where
  pos : 0 < k
  unique : ∀ i < k, ∀ j < k, p i = p j → i = j
  edge : ∀ i : ℕ, i+1 < k → G.Adj (p i) (p (i+1))

lemma Strand.walk (k : ℕ) {p : ℕ → V} (h : Strand G p (k+1)) :
    ∃ w : G.Walk (p 0) (p k), w.IsPath ∧ w.length = k ∧
      ∀ v ∈ w.support, ∃ i, i ≤ k ∧ p i = v := by
  induction k generalizing p with
  | zero =>
    refine ⟨.nil, by simp, rfl, ?_⟩
    intro v hv
    exact ⟨0, le_rfl, (by simpa using hv : v = p 0).symm⟩
  | succ k ih =>
    have h' : Strand G (fun i => p (i+1)) (k+1) :=
      ⟨by omega, fun i hi j hj h' => Nat.succ.inj
        (h.unique (i+1) (by omega) (j+1) (by omega) h'),
        fun i hi => h.edge (i+1) (by omega)⟩
    obtain ⟨w,hw,hl,hv⟩ := ih h'
    have ha : G.Adj (p 0) (p 1) := h.edge 0 (by omega)
    refine ⟨.cons ha w, (Walk.cons_isPath_iff _ _).mpr ⟨hw, ?_⟩, by simp [hl], ?_⟩
    · intro hz
      obtain ⟨i,hi,he⟩ := hv _ hz
      have := h.unique (i+1) (by omega) 0 (by omega) he
      omega
    · intro v hv'
      rw [Walk.support_cons, List.mem_cons] at hv'
      rcases hv' with he|he
      · exact ⟨0, by omega, he.symm⟩
      obtain ⟨i,hi,he⟩ := hv v he
      exact ⟨i+1, by omega, he⟩

lemma Strand.cycle (s : Strand G p k) (hk : 3 ≤ k)
    (edge : G.Adj (p (k-1)) (p 0)) : k ∈ G.cycleLengths := by
  obtain _|k := k
  · omega
  obtain ⟨w,hw,hl,_⟩ := Strand.walk k s
  have a : G.Adj (p k) (p 0) := edge
  refine ⟨_, Walk.cons a w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨?_, by simp only [Walk.length_cons,hl]; omega⟩, by simp [hl]⟩
  rw [Walk.tail_cons]
  exact (Walk.isPath_copy w _ _).mpr hw

lemma Strand.flip (s : Strand G p k) : Strand G (fun i => p (k-1-i)) k := by
  have := s.pos
  refine ⟨s.pos, ?_, ?_⟩
  · intro i hi j hj he
    have := s.unique (k-1-i) (by omega) (k-1-j) (by omega) he
    omega
  · intro i hi
    simpa only [show k-1-(i+1)+1 = k-1-i by omega] using
      (s.edge (k-1-(i+1)) (by omega)).symm

lemma Strand.size [Fintype V] (s : Strand G p k) : k ≤ Fintype.card V := by
  rw [← card_range k, ← card_univ]
  exact card_le_card_of_injOn p (fun _ _ => mem_univ _)
    (fun i hi j hj => s.unique i (mem_range.mp hi) j (mem_range.mp hj))

def Outside (f : ℕ → V) (c : ℕ) (v : V) : Prop := ∀ i < c, v ≠ f i

lemma longest [Fintype V] (x : V) (hx : Outside f c x) (G : SimpleGraph V) :
    ∃ (k : ℕ) (p : ℕ → V), Strand G p k ∧ (∀ i < k, Outside f c (p i)) ∧
      ∀ q : ℕ → V, Strand G q k → (∀ i < k, Outside f c (q i)) →
        ∀ v, G.Adj (q 0) v → Outside f c v → ∃ i < k, q i = v := by
  classical
  let P := fun n : ℕ => ∃ q : ℕ → V, Strand G q n ∧ ∀ i < n, Outside f c (q i)
  have one : P 1 := ⟨fun _ => x, ⟨by decide, by intros; omega,
    fun i hi => by omega⟩, fun _ _ => hx⟩
  have bound {n : ℕ} (h : P n) : n ≤ Fintype.card V := by
    obtain ⟨_,hq,_⟩ := h
    exact hq.size
  let m := Nat.findGreatest P (Fintype.card V)
  obtain ⟨p,hp,hout⟩ := Nat.findGreatest_spec (bound one) one
  refine ⟨m,p,hp,hout,?_⟩
  intro q hq ho v ha hv
  by_contra h
  push Not at h
  let q' := fun i => if i = 0 then v else q (i-1)
  have more : P (m+1) := by
    refine ⟨q', ⟨by omega, ?_, ?_⟩, ?_⟩
    · rintro (_|i) hi (_|j) hj he
      · rfl
      · exact (h j (by omega) he.symm).elim
      · exact (h i (by omega) he).elim
      · exact congrArg Nat.succ (hq.unique i (by omega) j (by omega) he)
    · rintro (_|i) hi
      · exact ha.symm
      · exact hq.edge i (by omega)
    · rintro (_|i) hi
      · exact hv
      · exact ho i (by omega)
  exact Nat.findGreatest_is_greatest (show m < m+1 by omega) (bound more) more

/-- Join a path outside a given strand to an arc of that strand. -/
lemma join_cycle {m : ℕ} (s : Strand G p k) (r : Strand G f m)
    (sep : ∀ i < k, ∀ j < m, p i ≠ f j)
    (ha : G.Adj (p (k-1)) (f 0)) (hb : G.Adj (f (m-1)) (p 0))
    (ht : 3 ≤ k+m) : k+m ∈ G.cycleLengths := by
  have hk := s.pos
  have hm := r.pos
  let g := fun i => if i < k then p i else f (i-k)
  have h : Strand G g (k+m) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi j hj he
      dsimp [g] at he
      split_ifs at he with hi' hj' hj'
      · exact s.unique _ hi' _ hj' he
      · exact (sep _ hi' _ (by omega) he).elim
      · exact (sep _ hj' _ (by omega) he.symm).elim
      · have := r.unique (i-k) (by omega) (j-k) (by omega) he
        omega
    · intro i hi
      dsimp [g]
      split_ifs with h1 h2 h2
      · exact s.edge _ h2
      · rwa [show i+1-k = 0 by omega, show i=k-1 by omega]
      · omega
      · rw [show i+1-k = i-k+1 by omega]
        exact r.edge _ (by omega)
  apply h.cycle ht
  simp only [g, if_neg (show ¬ k+m-1<k by omega), if_pos hk,
    show k+m-1-k = m-1 by omega]
  exact hb

/-- The two crossed end edges that close a path into a cycle. -/
lemma closed {i : ℕ} (s : Strand G p k) (hk : 3 ≤ k) (hi : i+1 < k)
    (hx : G.Adj (p 0) (p (i+1))) (hy : G.Adj (p (k-1)) (p i)) :
    k ∈ G.cycleLengths := by
  let u := fun j => p j
  let v := fun j => p (k-1-j)
  have u' : Strand G u (i+1) := ⟨by omega,
    fun a ha b hb => s.unique a (by omega) b (by omega),
    fun a ha => s.edge a (by omega)⟩
  have v' : Strand G v (k-(i+1)) := ⟨by omega,
    fun a ha b hb => s.flip.unique a (by omega) b (by omega),
    fun a ha => s.flip.edge a (by omega)⟩
  have he : i+1 + (k-(i+1)) = k := by omega
  apply he ▸ join_cycle u' v' ?_ ?_ ?_ (by omega)
  · intro a ha b hb hab
    have := s.unique a (by omega) (k-1-b) (by omega) hab
    omega
  · exact hy.symm
  · dsimp [u,v]
    rw [show k-1-(k-(i+1)-1) = i+1 by omega]
    exact hx.symm

structure Loop (G : SimpleGraph V) (f : ℕ → V) (c : ℕ) : Prop extends Strand G f c where
  three : 3 ≤ c
  last : G.Adj (f (c-1)) (f 0)
  longest : ∀ m ∈ G.cycleLengths, m ≤ c

lemma wrap (a c : ℕ) (ha : a < c+c) :
    a % c = if a < c then a else a-c := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  rw [Nat.mod_eq_sub_mod (by omega : c ≤ a), Nat.mod_eq_of_lt (by omega : a-c < c)]

lemma Loop.step (l : Loop G f c) (i : ℕ) :
    G.Adj (f (i%c)) (f ((i+1)%c)) := by
  have h := Nat.mod_lt i l.pos
  rw [← Nat.mod_add_mod]
  by_cases t : i%c+1<c
  · rw [Nat.mod_eq_of_lt t]
    exact l.edge _ t
  rw [show i%c+1 = c by omega, Nat.mod_self, show i%c=c-1 by omega]
  exact l.last

lemma Loop.arc (l : Loop G f c) {a m : ℕ} (ha : a < c) (hm : 0 < m) (hm' : m ≤ c) :
    Strand G (fun i => f ((a+i)%c)) m := by
  refine ⟨hm, ?_, fun i _ => by simpa only [Nat.add_assoc] using l.step (a+i)⟩
  intro i hi j hj eq
  have H := l.unique _ (Nat.mod_lt (a+i) l.pos) _ (Nat.mod_lt (a+j) l.pos) eq
  rw [wrap _ c (by omega : a+i < c+c), wrap _ c (by omega : a+j < c+c)] at H
  split_ifs at H <;> omega

/-- An outside path on k vertices cannot bridge d consecutive edges,
where 1 ≤ d ≤ min(k,c). This includes d = c, when both ends meet the same vertex. -/
lemma detour (l : Loop G f c) (s : Strand G p k)
    (away : ∀ i < k, Outside f c (p i)) {a d : ℕ} (ha : a < c) (hd : 0 < d)
    (hdc : d ≤ c) (hdk : d ≤ k) (hx : G.Adj (p 0) (f a))
    (hy : G.Adj (p (k-1)) (f ((a+d)%c))) : False := by
  have hc := l.three
  have b := Nat.mod_lt (a+d) l.pos
  have m := l.arc b (by omega : 0 < c-d+1) (by omega)
  have H : k+(c-d+1) ∈ G.cycleLengths := by
    refine join_cycle s m (fun i hi j _ => away i hi _ (Nat.mod_lt _ l.pos)) ?_ ?_ (by omega)
    · simpa only [Nat.add_zero,Nat.mod_mod] using hy
    ·
      rw [Nat.mod_add_mod, show a+d+(c-d+1-1) = a+c by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      exact hx.symm
  have := l.longest _ H
  omega

def rot (c : ℕ) (A : Finset ℕ) : Finset ℕ := A.image fun i => (i+1)%c

lemma rot_card {A : Finset ℕ} (ha : A ⊆ range c) : #(rot c A) = #A := by
  apply card_image_of_injOn
  intro i hi j hj he
  have hi' := mem_range.mp (ha hi)
  have hj' := mem_range.mp (ha hj)
  change (i+1)%c = (j+1)%c at he
  rw [wrap _ c (by omega : i+1<c+c), wrap _ c (by omega : j+1<c+c)] at he
  split_ifs at he <;> omega

lemma rot_count {A B : Finset ℕ} (hc : 0 < c)
    (ha : A ⊆ range c) (hb : B ⊆ range c) (h : ∀ i ∈ A, (i+1)%c ∉ B) :
    #A + #B ≤ c := by
  have ds : Disjoint (rot c A) B := by
    rw [Finset.disjoint_left]
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact h i hi
  have sub : rot c A ∪ B ⊆ range c := by
    intro i hi
    rcases mem_union.mp hi with hr|hr
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ hc)
    exact hb hr
  simpa only [card_union_of_disjoint ds,rot_card ha,card_range] using card_le_card sub

lemma grow {A : Finset ℕ} (ha : A ⊆ range c) (hne : A.Nonempty) (hs : #A < c) :
    #A < #(A ∪ rot c A) := by
  apply card_lt_card
  refine ⟨subset_union_left, ?_⟩
  intro h
  obtain ⟨a,hat⟩ := hne
  have hac := mem_range.mp (ha hat)
  have all (d : ℕ) : (a+d)%c ∈ A := by
    induction d with
    | zero => simpa only [Nat.add_zero,Nat.mod_eq_of_lt hac] using hat
    | succ d ih =>
      apply h
      apply mem_union_right
      exact mem_image.mpr ⟨_,ih,Nat.mod_add_mod _ _ _⟩
  have sub : range c ⊆ A := by
    intro i hi
    have hi' := mem_range.mp hi
    have H := all (i+c-a)
    rwa [show a+(i+c-a)=i+c by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi'] at H
  have := card_le_card sub
  rw [card_range] at this
  omega

lemma gap_count {A B : Finset ℕ} (hc : 0 < c)
    (ha : A ⊆ range c) (hb : B ⊆ range c)
    (hne : A.Nonempty) (hne' : B.Nonempty) (hk : 0 < k)
    (h : ∀ i ∈ A, ∀ d, 0 < d → d ≤ k → (i+d)%c ∉ B) :
    #A + #B + k ≤ c+1 := by
  induction k generalizing A with
  | zero => omega
  | succ k ih =>
    have h1 := rot_count hc ha hb (fun i hi => h i hi 1 (by omega) (by omega))
    by_cases z : k = 0
    · omega
    have sub : A ∪ rot c A ⊆ range c := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact ha hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hc)
    have hg := grow ha hne (by have := card_pos.mpr hne'; omega)
    have I := ih sub (hne.mono subset_union_left) (by omega) (by
      intro i hi d hd hd'
      rcases mem_union.mp hi with hi|hi
      · exact h i hi d hd (by omega)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [Nat.mod_add_mod,Nat.add_assoc]
      exact h j hj _ (by omega) (by omega))
    omega

variable [Fintype V] [DecidableRel G.Adj]

def hits (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (f : ℕ → V) (c : ℕ) :
    Finset ℕ := (range c).filter fun i => G.Adj x (f i)

lemma hits_sub (x : V) : hits G x f c ⊆ range c := filter_subset _ _

lemma mem_hits {x : V} {i : ℕ} :
    i ∈ hits G x f c ↔ i < c ∧ G.Adj x (f i) := by simp [hits]

lemma apart {x : V} (l : Loop G f c) (hx : Outside f c x) :
    2 * #(hits G x f c) ≤ c := by
  rw [two_mul]
  apply rot_count l.pos (hits_sub _) (hits_sub _)
  intro i hi hs
  have t : Strand G (fun _ => x) 1 := ⟨by omega, by intros; omega, fun j hj => by omega⟩
  exact detour l t (fun _ _ => hx) (mem_hits.mp hi).1 (Nat.zero_lt_one) l.pos le_rfl
    (mem_hits.mp hi).2 (mem_hits.mp hs).2

def leftHits (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ → V) (k : ℕ) :=
  (range (k-1)).filter fun i => G.Adj (p 0) (p (i+1))

def rightHits (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ → V) (k : ℕ) :=
  (range (k-1)).filter fun i => G.Adj (p (k-1)) (p i)

lemma bound_degree {H : Finset ℕ} {q : ℕ → V} {x : V}
    (h : ∀ v, G.Adj x v → Outside f c v → ∃ i ∈ H, q i = v) :
    G.degree x ≤ #(hits G x f c) + #H := by
  classical
  have sub : G.neighborFinset x ⊆ (hits G x f c).image f ∪ H.image q := by
    intro v hv
    have hv' := (G.mem_neighborFinset x v).mp hv
    by_cases ho : Outside f c v
    · exact mem_union_right _ (mem_image.mpr (h v hv' ho))
    unfold Outside at ho
    push Not at ho
    obtain ⟨i,hi,rfl⟩ := ho
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_hits.mpr ⟨hi,hv'⟩,rfl⟩)
  rw [← G.card_neighborFinset_eq_degree]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

lemma path_bound (s : Strand G p k)
    (away : ∀ i < k, Outside f c (p i))
    (maximal : ∀ q : ℕ → V, Strand G q k → (∀ i < k, Outside f c (q i)) →
        ∀ v, G.Adj (q 0) v → Outside f c v → ∃ i < k, q i = v) :
    G.degree (p 0) ≤ #(hits G (p 0) f c) + #(leftHits G p k) ∧
    G.degree (p (k-1)) ≤ #(hits G (p (k-1)) f c) + #(rightHits G p k) := by
  have hk := s.pos
  constructor
  · apply bound_degree (q := fun i => p (i+1))
    intro v hv ho
    obtain ⟨i,hi,rfl⟩ := maximal p s away v hv ho
    have h0 : i ≠ 0 := fun ht => hv.ne (by rw [ht])
    refine ⟨i-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · rwa [show i-1+1 = i by omega]
    · exact congrArg p (by omega)
  · apply bound_degree (q := p)
    intro v hv ho
    obtain ⟨i,hi,he⟩ := maximal _ s.flip (fun j hj => away (k-1-j) (by omega)) v hv ho
    change p (k-1-i) = v at he
    have he' : k-1-i ≠ k-1 := by
      intro hh
      exact hv.ne (hh ▸ he)
    exact ⟨k-1-i,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [he]; exact hv⟩,he⟩

lemma outside_size (l : Loop G f c) (s : Strand G p k)
    (away : ∀ i < k, Outside f c (p i)) : k+c ≤ Fintype.card V := by
  classical
  have hd : Disjoint ((range k).image p) ((range c).image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    exact away i (mem_range.mp hi) j (mem_range.mp hj) e.symm
  have h := card_le_univ ((range k).image p ∪ (range c).image f)
  have hp : Set.InjOn p ↑(range k) :=
    fun i hi j hj => s.unique i (mem_range.mp hi) j (mem_range.mp hj)
  have hf : Set.InjOn f ↑(range c) :=
    fun i hi j hj => l.unique i (mem_range.mp hi) j (mem_range.mp hj)
  rwa [card_union_of_disjoint hd,card_image_of_injOn hp,card_image_of_injOn hf,
    card_range,card_range] at h

lemma off_low (l : Loop G f c) (hc : c < Fintype.card V) :
    ∃ x, Outside f c x ∧ 2 * G.degree x < Fintype.card V := by
  classical
  have hex : ∃ x, Outside f c x := by
    by_contra! h
    have sub : univ ⊆ (range c).image f := by
      intro v _
      have hn := h v
      unfold Outside at hn
      push Not at hn
      obtain ⟨i,hi,hv⟩ := hn
      exact mem_image.mpr ⟨i,mem_range.mpr hi,hv.symm⟩
    have h' := (card_le_card sub).trans card_image_le
    rw [card_univ,card_range] at h'
    omega
  obtain ⟨x,hx⟩ := hex
  obtain ⟨k,p,s,away,maximal⟩ := longest x hx G
  have hk := s.pos
  have hc3 := l.three
  have hd := outside_size l s away
  have h0 := away 0 hk
  have hlast := away (k-1) (by omega)
  obtain ⟨bl,br⟩ := path_bound s away maximal
  by_contra! hn
  have dl := hn _ h0
  have dr := hn _ hlast
  have hl := apart l h0
  have hr := apart l hlast
  have L : leftHits G p k ⊆ range (k-1) := filter_subset _ _
  have R : rightHits G p k ⊆ range (k-1) := filter_subset _ _
  have lsize := card_le_card L
  have rsize := card_le_card R
  rw [card_range] at lsize rsize
  have maxk : k ≤ c := by
    by_contra! h
    have dis : Disjoint (leftHits G p k) (rightHits G p k) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hi' := mem_range.mp (L hi)
      have hh := closed (i:=i) s (by omega) (by omega)
        (mem_filter.mp hi).2 (mem_filter.mp hj).2
      exact h.not_ge (l.longest _ hh)
    have size := card_le_card (Finset.union_subset L R)
    rw [card_union_of_disjoint dis,card_range] at size
    omega
  have a : (hits G (p 0) f c).Nonempty := card_pos.mp (by omega)
  have b : (hits G (p (k-1)) f c).Nonempty := card_pos.mp (by omega)
  have hg := gap_count l.pos (hits_sub _) (hits_sub _) a b hk (by
    intro i hi d hd hd' h
    exact detour l s away (mem_hits.mp hi).1 hd (hd'.trans maxk) hd' (mem_hits.mp hi).2
      (mem_hits.mp h).2)
  omega

lemma main (a : V) (w : G.Walk a a)
    (hw : w.IsCycle) (hl : ∀ k ∈ G.cycleLengths, k ≤ w.length)
    (hn : w.length < Fintype.card V) :
    ∃ x ∉ w.support, 2 * G.degree x < Fintype.card V := by
  have ht := hw.three_le_length
  have l : Loop G w.getVert w.length := by
    refine ⟨⟨by omega, ?_, fun i hi => w.adj_getVert_succ (by omega)⟩,ht,?_,hl⟩
    · intro i hi j hj
      exact hw.getVert_injOn' (show i ≤ w.length-1 by omega)
        (show j ≤ w.length-1 by omega)
    · have h := w.adj_getVert_succ (show w.length-1 < w.length by omega)
      rw [Walk.getVert_zero]
      rwa [show w.length-1+1 = w.length by omega,Walk.getVert_length] at h
  obtain ⟨v,hv,hd⟩ := off_low l hn
  refine ⟨v,?_,hd⟩
  intro h
  obtain ⟨i,hi,he⟩ := Walk.mem_support_iff_exists_getVert.mp h
  rcases he.eq_or_lt with he|he
  · rw [he,Walk.getVert_length] at hi
    exact hv 0 (by omega) (hi.symm.trans w.getVert_zero.symm)
  exact hv i he hi.symm

end OffLongest

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2.H3 := by
  intro V _ G _ a w _ hw hl hn
  exact OffLongest.main a w hw hl hn
