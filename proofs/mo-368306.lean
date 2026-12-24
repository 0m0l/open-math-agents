import OMAStatements.S_mo_368306
import Mathlib

open OMA.S_mo_368306

namespace Sep
variable {n m t k r : Nat} {H : Hypergraph n m}

inductive Below (T : RootedTree t) (x : Fin t) : Fin t → Prop where
  | root : Below T x x
  | down {y} : Below T x (T.parent y) → Below T x y

lemma lower {T : RootedTree t} {x y} (h : Below T x y) : x.val ≤ y.val := by
  induction h with
  | root => exact le_rfl
  | @down y _ ih =>
    by_cases e : y.val = 0
    · have eq : y = ⟨0, T.pos⟩ := Fin.ext e
      rw [eq, T.root_parent] at ih
      omega
    · exact ih.trans (T.parent_lt y e).le

variable (D : GHD H t)
def meets (C : Fin n → Bool) (u : Fin t) :=
  ∃ v, C v = true ∧ D.bag u v = true

lemma constantBag (C : Fin n → Bool) (x : Fin t)
    (cut : meets D C x → ∀ u, meets D C u → x.val ≤ u.val)
    (v) (hv : C v = true) {a b} (ha : D.bag a v = true) (hb : D.bag b v = true) :
    Below D.T x a ↔ Below D.T x b := by
  have edge : ∀ y : Fin t, y.val ≠ 0 → D.bag y v = true →
      D.bag (D.T.parent y) v = true → (Below D.T x y ↔ Below D.T x (D.T.parent y)) := by
    intro y hy h1 h2
    have ne : x ≠ y := by
      rintro rfl
      exact (D.T.parent_lt x hy).not_ge (cut ⟨v,hv,h1⟩ _ ⟨v,hv,h2⟩)
    constructor
    · intro h
      cases h with
      | root => contradiction
      | down h => exact h
    · exact Below.down
  have walk := (D.running_intersection v).2 a b ha hb
  clear ha hb
  induction walk with
  | refl => exact Iff.rfl
  | @step i j z hi adj tail ih =>
    have hj : D.bag j v = true := by cases tail <;> assumption
    apply Iff.trans _ ih
    rcases adj with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact edge i h hi hj
    · exact (edge j h hj hi).symm

lemma constantSet {C} (hc : IsConnected H C) (x : Fin t)
    (cut : meets D C x → ∀ u, meets D C u → x.val ≤ u.val)
    {a b} (ha : meets D C a) (hb : meets D C b) :
    Below D.T x a ↔ Below D.T x b := by
  obtain ⟨u,hu,au⟩ := ha
  obtain ⟨v,hv,bv⟩ := hb
  have walk := hc.2 u v hu hv
  clear hu hv
  induction walk generalizing a with
  | refl h => exact constantBag D C x cut _ h au bv
  | step h adj _ ih =>
    obtain ⟨e,he,hf⟩ := adj
    obtain ⟨p,hp⟩ := D.edge_covered e
    exact (constantBag D C x cut _ h au (hp _ he)).trans (ih (hp _ hf) bv)

lemma common {C F} (h : Touches H C F) : ∃ u, meets D C u ∧ meets D F u := by
  rcases h with ⟨v,hv,gv⟩ | ⟨v,w,hv,gw,e,he,hf⟩
  · obtain ⟨u,hu⟩ := (D.running_intersection v).1
    exact ⟨u,⟨v,hv,hu⟩,v,gv,hu⟩
  · obtain ⟨u,hu⟩ := D.edge_covered e
    exact ⟨u,⟨v,hv,hu _ he⟩,w,gw,hu _ hf⟩

lemma helly (P : (Fin n → Bool) → Prop)
    (conn : ∀ C, P C → IsConnected H C)
    (touch : ∀ C F, P C → P F → Touches H C F) :
    ∃ x, ∀ C, P C → meets D C x := by
  classical
  let M := fun C x => meets D C x ∧ ∀ u, meets D C u → x.val ≤ u.val
  have minimum : ∀ C, P C → ∃ x, M C x := by
    intro C h
    obtain ⟨u,hu,_⟩ := common D (touch C C h h)
    obtain ⟨x,hx,hm⟩ := Finset.exists_min_image (Finset.univ.filter (meets D C))
      Fin.val ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
    exact ⟨x,(Finset.mem_filter.mp hx).2,fun y hy =>
      hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩
  by_cases ex : ∃ C, P C
  · obtain ⟨C,hC⟩ := ex
    obtain ⟨a,ha⟩ := minimum C hC
    let s := Finset.univ.filter fun u => ∃ F, P F ∧ M F u
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image s Fin.val
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,C,hC,ha⟩⟩
    obtain ⟨F,hF,mx⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨x,fun G hG => ?_⟩
    obtain ⟨y,my⟩ := minimum G hG
    have yx := hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,G,hG,my⟩)
    obtain ⟨z,fz,gz⟩ := common D (touch F G hF hG)
    have bz := (constantSet D (conn F hF) x (fun _ => mx.2) mx.1 fz).mp Below.root
    by_contra miss
    have by' := (constantSet D (conn G hG) x (fun h => (miss h).elim) gz my.1).mp bz
    exact miss ((Fin.ext (le_antisymm yx (lower by'))) ▸ my.1)
  · exact ⟨⟨0,D.T.pos⟩,fun C h => (ex ⟨C,h⟩).elim⟩

lemma obstruction (B : HBramble H r) (h : BrambleOrderGt B k) : ¬ D.widthBound k := by
  intro hw
  obtain ⟨x,hx⟩ := helly D (fun C => ∃ i, B.elem i = C)
    (by rintro _ ⟨i,rfl⟩; exact B.conn i)
    (by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact B.touch i j)
  obtain ⟨i,hi⟩ := h _ (hw x)
  obtain ⟨v,hv,hb⟩ := hx _ ⟨i,rfl⟩
  exact hi ⟨v,hv,D.bag_covered x v hb⟩

lemma sums (f g w : Fin n → Nat) (h : ∀ i, f i + g i ≤ w i) :
    sumFin f + sumFin g ≤ sumFin w := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    let j : Fin n → Fin (n+1) := fun i => ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
    have a := ih (fun i => f (j i)) (fun i => g (j i)) (fun i => w (j i)) (fun i => h (j i))
    have b := h ⟨n,Nat.lt_succ_self n⟩
    dsimp [j] at a
    simp only [sumFin]
    omega

lemma heavy (w : Fin n → Nat) :
    ∃ x, ∀ C, IsConnected H C → sumFin w < 2 * weightSum w C → meets D C x := by
  obtain ⟨x,hx⟩ := helly D (fun C => IsConnected H C ∧ sumFin w < 2 * weightSum w C)
    (fun _ h => h.1) (by
      intro C F hc hf
      left
      by_contra dis
      have h : weightSum w C + weightSum w F ≤ sumFin w := by
        apply sums
        intro i
        by_cases e : C i = true
        · have ne : F i ≠ true := fun f => dis ⟨i,e,f⟩
          simp [e,ne]
        · simp [e]; split <;> omega
      have := hc.2
      have := hf.2
      omega)
  exact ⟨x,fun C h e => hx C ⟨h,e⟩⟩

lemma small (L : List (Fin m)) (p : Fin n → Nat)
    (two : ∀ e, ∃ a b, ∀ v, H.inc e v = true → p v = a ∨ p v = b) :
    ∃ s : Finset Nat, s.card ≤ 2 * L.length ∧ ∀ v, EdgeCoverSet H L v → p v ∈ s := by
  induction L with
  | nil => exact ⟨∅,by simp,by simp [EdgeCoverSet]⟩
  | cons e l ih =>
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨a,b,he⟩ := two e
    refine ⟨insert a (insert b s),?_,?_⟩
    · have := Finset.card_insert_le a (insert b s)
      have := Finset.card_insert_le b s
      rw [List.length_cons]
      omega
    · rintro v ⟨i,hi,hv⟩
      simp only [Finset.mem_insert]
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (he v hv).imp_right Or.inl
      · exact Or.inr (Or.inr (h v ⟨i,hi,hv⟩))

lemma missing {g : Nat} (L : List (Fin m)) (lt : 2 * L.length < g) (p : Fin n → Nat)
    (two : ∀ e, ∃ a b, ∀ v, H.inc e v = true → p v = a ∨ p v = b) :
    ∃ i : Fin g, ∀ v, EdgeCoverSet H L v → p v ≠ i.val := by
  obtain ⟨s,hs,h⟩ := small (H := H) L p two
  have hn : ¬ Finset.range g ⊆ s := by
    intro sub
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    omega
  obtain ⟨i,hi,ne⟩ := Finset.not_subset.mp hn
  exact ⟨⟨i,Finset.mem_range.mp hi⟩,fun v hv eq => ne (by rw [← show p v = i from eq]; exact h v hv)⟩

def pairEdge (hn : 1 ≤ n) (i : Fin ((n+1)/2)) : Fin (n*n) :=
  ⟨2*i.val*n + min (2*i.val+1) (n-1), by
    have h : 2*i.val+1 ≤ n := by omega
    have := Nat.mul_le_mul_right n h
    rw [Nat.add_mul,one_mul] at this
    omega⟩

def upper (hn : 1 ≤ n) : GHD (completeHypergraph n) 1 where
  T := ⟨by decide,id,rfl,by intro i hi; omega⟩
  bag := fun _ _ => true
  cover := fun _ => List.ofFn (pairEdge hn)
  bag_covered := by
    intro u v _
    let i : Fin ((n+1)/2) := ⟨v.val/2, by omega⟩
    refine ⟨pairEdge hn i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    simp only [completeHypergraph,pairEdge,decide_eq_true_eq]
    have h : min (2*i.val+1) (n-1) < n := by omega
    rw [Nat.add_comm (2*i.val*n),Nat.mul_comm (2*i.val) n,
      Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt h,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h]
    dsimp [i]
    omega
  edge_covered := fun _ => ⟨0,fun _ _ => rfl⟩
  running_intersection := by
    intro v
    refine ⟨⟨0,rfl⟩,?_⟩
    intro a b ha _
    rw [Subsingleton.elim b a]
    exact TreeWalk.refl ha

variable {g : Nat}

def pt (a b : Fin g) : Fin (g*g) :=
  ⟨a.val*g+b.val,by
    have := Nat.mul_le_mul_right g a.isLt
    rw [Nat.succ_mul] at this
    omega⟩

lemma coords (a b : Fin g) :
    (pt a b).val / g = a.val ∧ (pt a b).val % g = b.val := by
  have hg : 0 < g := Nat.zero_lt_of_lt a.isLt
  dsimp only [pt]
  rw [Nat.add_comm (a.val*g),Nat.mul_comm a.val g]
  simp only [
    Nat.add_mul_div_left _ _ hg,Nat.div_eq_of_lt b.isLt,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt,and_self]

def row (v : Fin (g*g)) : Fin g :=
  ⟨v.val/g,Nat.div_lt_of_lt_mul v.isLt⟩
def col (hg : 1 ≤ g) (v : Fin (g*g)) : Fin g :=
  ⟨v.val%g,Nat.mod_lt _ hg⟩

lemma rep (hg : 1 ≤ g) (v : Fin (g*g)) : pt (row v) (col hg v) = v := by
  apply Fin.ext
  exact Nat.div_add_mod' _ _

lemma join {C : Fin n → Bool} {a b c} (h : WalkIn H C a b) (j : WalkIn H C b c) :
    WalkIn H C a c := by
  induction h with
  | refl => exact j
  | step h e _ ih => exact .step h e (ih j)

lemma rev {C : Fin n → Bool} {a b} (h : WalkIn H C a b) : WalkIn H C b a := by
  induction h with
  | refl hv => exact .refl hv
  | step hv e w ih =>
    obtain ⟨i,hi,hj⟩ := e
    exact join ih (.step (by cases w <;> assumption) ⟨i,hj,hi⟩ (.refl hv))

lemma line {C : Fin n → Bool} (f : Fin g → Fin n) (mem : ∀ i, C (f i) = true)
    (adj : ∀ i j : Fin g, j.val = i.val+1 → PrimalAdj H (f i) (f j))
    (a b : Fin g) : WalkIn H C (f a) (f b) := by
  let z : Fin g := ⟨0,Nat.zero_lt_of_lt a.isLt⟩
  have go : ∀ i : Fin g, WalkIn H C (f z) (f i) := by
    rintro ⟨i,hi⟩
    induction i with
    | zero => exact .refl (mem z)
    | succ i ih =>
      exact join (ih (by omega)) (.step (mem _) (adj _ _ rfl) (.refl (mem _)))
  exact join (rev (go a)) (go b)

lemma horiz (a i j : Fin g) (h : j.val = i.val+1) :
    PrimalAdj (gridHypergraph g) (pt a i) (pt a j) := by
  let e : Fin (2*(g*g)) := ⟨(pt a i).val,by have := (pt a i).isLt; omega⟩
  refine ⟨e,?_⟩
  have lt : i.val+1 < g := h ▸ j.isLt
  simp only [gridHypergraph,e,if_pos (pt a i).isLt,(coords a i).1,(coords a i).2,
    if_pos lt,decide_eq_true_eq]
  exact ⟨Or.inl rfl,Or.inr (by simp [pt,h])⟩

lemma vert (b i j : Fin g) (h : j.val = i.val+1) :
    PrimalAdj (gridHypergraph g) (pt i b) (pt j b) := by
  let e : Fin (2*(g*g)) := ⟨g*g+(pt i b).val,by have := (pt i b).isLt; omega⟩
  refine ⟨e,?_⟩
  have lt : i.val+1 < g := h ▸ j.isLt
  have ge : ¬ e.val < g*g := by dsimp [e]; omega
  have sub : e.val - g*g = (pt i b).val := Nat.add_sub_cancel_left _ _
  simp only [gridHypergraph,if_neg ge,sub,(coords i b).1,(coords i b).2,
    if_pos lt,decide_eq_true_eq]
  exact ⟨Or.inl rfl,Or.inr (by simp [pt,h])⟩

def cross (a b : Fin g) (v : Fin (g*g)) : Bool :=
  decide (v.val / g = a.val ∨ v.val % g = b.val)

lemma onRow (a b i : Fin g) : cross a b (pt a i) = true :=
  decide_eq_true (Or.inl (coords a i).1)

lemma onCol (a b i : Fin g) : cross a b (pt i b) = true :=
  decide_eq_true (Or.inr (coords i b).2)

lemma connected (hg : 1 ≤ g) (a b : Fin g) :
    IsConnected (gridHypergraph g) (cross a b) := by
  have go : ∀ v, cross a b v = true → WalkIn (gridHypergraph g) (cross a b) (pt a b) v := by
    intro v hv
    simp only [cross,decide_eq_true_eq] at hv
    rw [← rep hg v]
    rcases hv with h | h
    · rw [show row v = a from Fin.ext h]
      exact line (pt a) (onRow a b) (horiz a) b _
    · rw [show col hg v = b from Fin.ext h]
      exact line (fun i => pt i b) (onCol a b) (vert b) a _
  exact ⟨⟨_,onRow a b b⟩,fun u v hu hv => join (rev (go u hu)) (go v hv)⟩

def gridB (hg : 1 ≤ g) : HBramble (gridHypergraph g) (g*g) where
  pos := Nat.mul_pos hg hg
  elem i := cross (row i) (col hg i)
  conn _ := connected hg _ _
  touch i j := Or.inl ⟨pt (row i) (col hg j),onRow _ _ _,onCol _ _ _⟩

lemma gridTwo (p : Fin (g*g) → Nat) (e : Fin (2*(g*g))) :
    ∃ a b, ∀ v, (gridHypergraph g).inc e v = true → p v = a ∨ p v = b := by
  let f := fun i : Nat => if h : i < g*g then p ⟨i,h⟩ else 0
  have eq (v : Fin (g*g)) (i) (h : v.val = i) : p v = f i := by
    subst i
    simp [f]
  by_cases he : e.val < g*g
  · let a := e.val / g * g
    let b := e.val % g
    refine ⟨f (a+b),f (a+(b+1)),?_⟩
    intro v hv
    simp only [gridHypergraph,if_pos he] at hv
    split at hv
    · exact (of_decide_eq_true hv).imp (eq v _) (eq v _)
    · exact Or.inl (eq v _ (of_decide_eq_true hv))
  · let a := (e.val-g*g) / g
    let b := (e.val-g*g) % g
    refine ⟨f (a*g+b),f ((a+1)*g+b),?_⟩
    intro v hv
    simp only [gridHypergraph,if_neg he] at hv
    split at hv
    · exact (of_decide_eq_true hv).imp (eq v _) (eq v _)
    · exact Or.inl (eq v _ (of_decide_eq_true hv))

lemma gridOrder (hg : 1 ≤ g) (lt : 2*k < g) : BrambleOrderGt (gridB hg) k := by
  intro L hl
  have h : 2*L.length < g := by omega
  obtain ⟨a,ha⟩ := missing (H := gridHypergraph g) L h (fun v => v.val/g) (gridTwo _)
  obtain ⟨b,hb⟩ := missing (H := gridHypergraph g) L h (fun v => v.val%g) (gridTwo _)
  refine ⟨pt a b,?_⟩
  rintro ⟨v,hv,hc⟩
  simp only [gridB,cross,row,col,(coords a b).1,(coords a b).2,decide_eq_true_eq] at hv
  exact hv.elim (ha v hc) (hb v hc)

def single (hn : 1 ≤ n) : HBramble (completeHypergraph n) n where
  pos := hn
  elem i v := decide (v = i)
  conn := by
    intro i
    refine ⟨⟨i,by simp⟩,?_⟩
    intro u v hu hv
    have e : u = v := (of_decide_eq_true hu).trans (of_decide_eq_true hv).symm
    subst v
    exact .refl hu
  touch := by
    intro i j
    refine Or.inr ⟨i,j,by simp,by simp,pt i j,?_⟩
    simp only [completeHypergraph,decide_eq_true_eq]
    exact ⟨Or.inl (coords i j).1.symm,Or.inr (coords i j).2.symm⟩

lemma singleOrder (hn : 1 ≤ n) (lt : 2*k < n) : BrambleOrderGt (single hn) k := by
  intro L hl
  obtain ⟨i,hi⟩ := missing (H := completeHypergraph n) L (g := n) (by omega) Fin.val
    (fun e => ⟨e.val/n,e.val%n,fun _ h => of_decide_eq_true h⟩)
  refine ⟨i,?_⟩
  rintro ⟨v,hv,hc⟩
  exact hi v hc (congrArg Fin.val (of_decide_eq_true hv))

end Sep

open Sep

theorem OMA.solution : type_of% @OMA.S_mo_368306.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n m r t k H B D h
    exact obstruction D B h
  · intro n m t k H D hw w
    obtain ⟨x,hx⟩ := heavy D w
    refine ⟨D.cover x,hw x,?_⟩
    intro C hc avoid
    by_contra! h
    obtain ⟨v,hv,hb⟩ := hx C hc h
    exact avoid v hv (D.bag_covered x v hb)
  · intro n hn
    constructor
    · intro k lt
      have h := singleOrder hn lt
      exact ⟨⟨single hn,h⟩,fun D => obstruction D _ h⟩
    · refine ⟨upper hn,?_⟩
      intro u
      simp [upper]
  · intro g hg k lt
    have h := gridOrder hg lt
    exact ⟨⟨gridB hg,h⟩,fun D => obstruction D _ h⟩
