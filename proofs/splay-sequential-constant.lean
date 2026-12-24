import OMAStatements.S_splay_sequential_constant
import Mathlib.Data.List.Range
import Mathlib.Tactic.SplitIfs

/-!
Sequential access in at most 21n/4 rotations.

The red rank and black spine are inspired by Kakimura and Terai, arXiv:2609.19746,
Definitions 3 and 8. We use lazy colouring, an adjusted quadratic and a bonus
which depends on both the left rank and the gap. All charges are in quarters.
-/

open OMA.S_splay_sequential_constant OMA.S_splay_sequential_constant.Tree
open OMA.S_splay_sequential_constant.Fr

namespace Sequential

def quad : Nat → Nat
  | 0 => 0
  | a+1 => quad a + 4*a

def bonus (h d : Nat) : Nat :=
  if d = 0 then (if h = 1 then 21 else if h = 2 then 22 else 20)
  else if d = 1 then (if h = 1 then 12 else 8)
  else if d = 2 then (if h = 1 then 8 else 4)
  else if d = 3 then (if h = 1 then 4 else 2)
  else 0

def red (h g : Nat) := quad h + bonus h (g-h)
def black (h : Nat) := max 4 (8*h-8)

theorem qbound (a : Nat) : 8*a ≤ quad a + 12 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [quad]
    by_cases h : a < 2
    · have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · omega

theorem exposeCost (a : Nat) (ha : 1 ≤ a) : red 1 a ≤ red 0 a + 13 := by
  unfold red bonus
  simp only [quad]
  split_ifs <;> omega

-- A left subtree of rank a is replaced by one of rank t. The bottom node
-- is removed, or a pair has been rotated below us with four units to spare.
inductive Change : Nat → Nat → Nat → Prop where
  | bot (a : Nat) : Change a (a-1) (red 0 a)
  | mid (a : Nat) : Change a (a+1) 16

theorem single {a t d : Nat} (ha : 1 ≤ a) (h : Change a t d) :
    black t + 8 ≤ black a + d := by
  cases h <;> unfold black
  · unfold red bonus
    split_ifs <;> omega
  · omega

theorem top {a b t d : Nat} (ha : 1 ≤ a) (hb : a ≤ b) (h : Change a t d) :
    black t + black (b-1) + 12 ≤ red a b + black b + d := by
  have hq := qbound a
  by_cases hsmall : a ≤ 2
  · have : a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl <;> cases h <;> unfold red black bonus <;>
      simp only [quad] <;> split_ifs <;> omega
  · cases h <;> unfold red black <;> omega

theorem cap {h d k e : Nat} (hh : min h 3 = min k 3)
    (hd : min d 4 = min e 4) : bonus h d = bonus k e := by
  by_cases big : 4 ≤ d
  · have : 4 ≤ e := by omega
    unfold bonus
    split_ifs <;> omega
  have : d = e := by omega
  subst e
  by_cases small : h < 3
  · rw [show h = k by omega]
  · simp [bonus, show h ≠ 1 by omega, show h ≠ 2 by omega,
          show k ≠ 1 by omega, show k ≠ 2 by omega]

def PairOK (a x y : Nat) : Prop :=
  let lhs := bonus (a+x-1) (y+1)
  let rhs := bonus a x + bonus (a+x) y
  bonus (a+1) (x+y) + lhs + 12 ≤ rhs + 4*x ∧
  bonus (a-1) (x+y+2) + lhs + 32 ≤ rhs + 4*x + 8*a + bonus 0 a

set_option maxHeartbeats 3000000 in
theorem pairConst (u x y : Nat) : PairOK (u+1) x y := by
  have small : ∀ i j k : Fin 5, PairOK (i.val+1) j.val k.val := by
    unfold PairOK
    decide
  have hs := small ⟨min u 4,by omega⟩ ⟨min x 4,by omega⟩ ⟨min y 4,by omega⟩
  simp only [PairOK] at hs ⊢
  rw [cap (h := u+1+x-1) (d := y+1) (k := min u 4+1+min x 4-1) (e := min y 4+1) (by omega) (by omega),
      cap (h := u+1) (d := x) (k := min u 4+1) (e := min x 4) (by omega) (by omega),
      cap (h := u+1+x) (d := y) (k := min u 4+1+min x 4) (e := min y 4) (by omega) (by omega),
      cap (h := u+1+1) (d := x+y) (k := min u 4+1+1) (e := min x 4+min y 4) (by omega) (by omega),
      cap (h := u+1-1) (d := x+y+2) (k := min u 4+1-1) (e := min x 4+min y 4+2) (by omega) (by omega),
      cap (h := 0) (d := u+1) (k := 0) (e := min u 4+1) (by omega) (by omega)]
  omega

set_option maxHeartbeats 3000000 in
theorem pair {a b c t d : Nat} (ha : 1 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (h : Change a t d) :
    red t (c+1) + red (b-1) c + 24 ≤ red a b + red b c + d := by
  have qb : quad b = quad (b-1) + 4*(b-1) := by
    conv => lhs; arg 1; rw [show b = (b-1)+1 by omega]
    rw [quad]
  have qa : quad a = quad (a-1) + 4*(a-1) := by
    conv => lhs; arg 1; rw [show a = (a-1)+1 by omega]
    rw [quad]
  have qp : quad (a+1) = quad a + 4*a := by rw [quad]
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hc
  have hcst := pairConst (a-1) x y
  rw [Nat.sub_add_cancel ha] at hcst
  simp only [PairOK] at hcst
  cases h <;> unfold red <;>
    simp only [quad.eq_1, Nat.add_sub_cancel_left, Nat.sub_zero] <;>
    rw [show a+x+y-(a+x-1) = y+1 by omega] <;>
    first
    | rw [show a+x+y+1-(a-1) = x+y+2 by omega]; omega
    | rw [show a+x+y+1-(a+1) = x+y by omega]; omega

-- Cold subtrees can contain completely uncoloured subtrees (rank zero).
inductive Cold : Tree → Nat → Nat → Prop where
  | raw (t : Tree) : Cold t 0 (21 * t.keys.length)
  | paint {l r : Tree} {h g p q : Nat} (k : Nat)
      (hl : Cold l h p) (hr : Cold r g q) (ord : h ≤ g+1) :
      Cold (node l k r) (g+1) (p+q+red h (g+1))

-- Ready requires just the left spine to have been exposed.
inductive Ready : Tree → Nat → Nat → Prop where
  | leaf : Ready nil 0 0
  | step {l r : Tree} {h g p q : Nat} (k : Nat)
      (hl : Ready l h p) (hr : Cold r g q) (ord : h ≤ g+1) :
      Ready (node l k r) (g+1) (p+q+red h (g+1))

inductive Forest : Tree → Nat → Prop where
  | leaf : Forest nil 0
  | step {l r : Tree} {h p q : Nat} (k : Nat)
      (hl : Cold l h p) (hr : Forest r q) :
      Forest (node l k r) (p+q+black h)

theorem fresh (t : Tree) :
    ∃ g p, Ready t g p ∧ g ≤ 1 ∧ p + 13*g ≤ 21*t.keys.length := by
  induction t with
  | nil => exact ⟨0,0,.leaf,by decide,by simp [Tree.keys]⟩
  | node l k r ih _ =>
    obtain ⟨g,p,hl,hg,hp⟩ := ih
    refine ⟨_,_,.step k hl (.raw r) hg,by decide,?_⟩
    simp only [Tree.keys, List.length_append, List.length_cons]
    have : g = 0 ∨ g = 1 := by omega
    rcases this with rfl | rfl <;> simp [red, quad, bonus] <;> omega

theorem prepare {t : Tree} {g p : Nat} (ht : Cold t g p) :
    ∃ a u, Ready t a u ∧ u ≤ p ∧ (a = g ∨ (g = 0 ∧ a = 1 ∧ u+13 ≤ p)) := by
  induction ht with
  | raw t =>
    obtain ⟨a,u,h,h1,h2⟩ := fresh t
    exact ⟨a,u,h,by omega,by omega⟩
  | @paint l r h g p q k hl hr ord ih _ =>
    obtain ⟨a,u,H,hu,he⟩ := ih
    refine ⟨_,_,.step k H hr (by omega),?_,Or.inl rfl⟩
    rcases he with rfl | ⟨rfl,rfl,hle⟩
    · omega
    · have := exposeCost (g+1) (by omega)
      omega

theorem start (t : Tree) : ∃ p, Forest t p ∧ p ≤ 21*t.keys.length := by
  induction t with
  | nil => exact ⟨0,.leaf,by omega⟩
  | node l k r _ ih =>
    obtain ⟨q,hq,le⟩ := ih
    refine ⟨_,.step k (.raw l) hq,?_⟩
    simp only [Tree.keys, List.length_append, List.length_cons, black]
    omega


-- Frames above the current red subtree. The last one is black.
inductive Stack : Nat → List Fr → Nat → Prop where
  | last {a q : Nat} {r : Tree} (k : Nat) (hr : Forest r q) :
      Stack a [L k r] (q+black a)
  | more {a b q v : Nat} {r : Tree} {p : List Fr} (k : Nat)
      (hr : Cold r b q) (ord : a ≤ b+1) (hp : Stack (b+1) p v) :
      Stack a (L k r :: p) (q+red a (b+1)+v)

def trail : List Fr → List Nat
  | [] => []
  | L k r :: p => k :: (r.keys ++ trail p)
  | R _ _ :: p => trail p

inductive Base : List Fr → Prop where
  | first : Base []
  | later (l : Tree) (k : Nat) : Base [R l k]

def Good (x : Nat) (ks : List Nat) (limit : Nat) (z : Tree × Nat) : Prop :=
  ∃ l r q, z.1 = node l x r ∧ r.keys = ks ∧ Forest r q ∧ 4*z.2+q ≤ limit

theorem Good.weaken {x m n : Nat} {ks : List Nat} {z : Tree × Nat}
    (h : Good x ks m z) (le : m ≤ n) : Good x ks n z := by
  obtain ⟨l,r,q,hl,hr,hf,hq⟩ := h
  exact ⟨l,r,q,hl,hr,hf,hq.trans le⟩

theorem finish (x k c : Nat) (r s : Tree) {f : List Fr} (hf : Base f)
    {q : Nat} (hp : Forest (node r k s) q) :
    Good x (r.keys ++ k :: s.keys) (4*c+q+8)
      (up x nil r (L k s :: f) c) := by
  cases hf <;> simp only [up, Good] <;>
    exact ⟨_,_,_,rfl,rfl,hp,by omega⟩

-- Process the path two frames at a time. A single red/black pair ends
-- on the top spine, while two red nodes return one unit of rank.
theorem climb (x : Nat) {f : List Fr} (hf : Base f) (n : Nat)
    {a t d v u : Nat} {r : Tree} {p : List Fr} (len : p.length ≤ n)
    (ha : 1 ≤ a) (ch : Change a t d) (hr : Cold r t u)
    (hp : Stack a p v) (c : Nat) :
    Good x (r.keys ++ trail p) (4*c+u+v+d)
      (up x nil r (p ++ f) c) := by
  induction n generalizing a t d v u r p c with
  | zero =>
    cases hp <;> simp at len
  | succ n ih =>
    cases hp with
    | @last _ q s k hs =>
      simp only [trail, List.append_nil, List.cons_append, List.nil_append]
      apply (finish x k c r s hf (.step k hr hs)).weaken
      have := single ha ch
      omega
    | @more _ b q v s p k hs ab hp =>
      have tb : t ≤ b+2 := by cases ch <;> omega
      cases hp with
      | @last _ j w m hw =>
        have htop := top ha ab ch
        simp only [Nat.add_sub_cancel] at htop
        have hnew := Forest.step k hr (Forest.step m hs hw)
        simp only [trail, List.append_nil, List.cons_append, List.nil_append, up]
        cases hf <;> simp only [up, Good] <;>
          exact ⟨_,_,_,rfl,rfl,hnew,by omega⟩
      | @more _ g j z w ps m hw bg hps =>
        have hpair := pair ha ab bg ch
        simp only [Nat.add_sub_cancel] at hpair
        have nodeW := Cold.paint m hs hw (by omega)
        have nodeZ := Cold.paint k hr nodeW (by omega)
        simp only [List.length_cons] at len
        have res := ih (p := ps) (by omega) (by omega) (.mid (g+1)) nodeZ hps (c+2)
        simp only [trail, List.cons_append, up]
        simp only [Tree.keys, List.append_assoc, List.cons_append]at res
        exact res.weaken (by omega)


def First (x : Nat) (ks : List Nat) : Prop := ∀ k ∈ ks, x < k

theorem emptyTree {t : Tree} (hx : t.keys = []) : t = nil := by
  cases t <;> simp_all [Tree.keys]

def Access (x : Nat) (xs : List Nat) (w : Nat) (t : Tree) (p : List Fr) : Prop :=
  ∃ r ps, t.find x p = some (nil,r,ps) ∧ Good x xs w (up x nil r ps 0)

theorem descend {x : Nat} {xs : List Nat} {f : List Fr} (hf : Base f)
    {t : Tree} {a u : Nat} (ht : Ready t a u)
    (hx : t.keys = x::xs) (hmin : First x xs)
    {p : List Fr} {v : Nat} (hp : Stack a p v) :
    Access x (xs ++ trail p) (u+v) t (p ++ f) := by
  induction ht generalizing xs p v with
  | leaf => simp [Tree.keys] at hx
  | @step l r h g i j k hl hr ab ih =>
    rw [Tree.keys] at hx
    cases he : l.keys with
    | nil =>
      rw [he, List.nil_append] at hx
      obtain ⟨e1,e2⟩ := List.cons.inj hx
      subst x xs
      have le := emptyTree he
      subst l
      cases hl
      refine ⟨r, p ++ f, by simp [Tree.find], ?_⟩
      have res := climb k hf p.length (le_refl _) (by omega) (.bot (g+1)) hr hp 0
      exact res.weaken (by omega)
    | cons w ws =>
      rw [he, List.cons_append]at hx
      obtain ⟨e1,e2⟩ := List.cons.inj hx
      subst x xs
      have hk : w < k := hmin k (by simp)
      have hrst : First w ws := fun y hy => hmin y (by simp [hy])
      obtain ⟨s,ps,found,cost⟩ := ih he hrst (.more k hr ab hp)
      refine ⟨s,ps,?_,?_⟩
      · simpa [Tree.find, hk, Nat.ne_of_lt hk] using found
      · simp only [List.append_assoc, List.cons_append]
        simp only [trail] at cost
        exact cost.weaken (by omega)


theorem minimum {x : Nat} {xs : List Nat} {f : List Fr} (hf : Base f)
    {t : Tree} {u : Nat} (ht : Forest t u)
    (hx : t.keys = x::xs) (hmin : First x xs) :
    Access x xs u t f := by
  cases ht with
  | leaf => simp [Tree.keys] at hx
  | @step l r h p q k hl hr =>
    rw [Tree.keys] at hx
    cases he : l.keys with
    | nil =>
      rw [he, List.nil_append] at hx
      obtain ⟨e1,e2⟩ := List.cons.inj hx
      subst x xs
      have le := emptyTree he
      subst l
      refine ⟨r,f,by simp [Tree.find],?_⟩
      cases hf <;> simp only [up, Good] <;>
        exact ⟨_,_,_,rfl,rfl,hr,by unfold black; omega⟩
    | cons w ws =>
      rw [he, List.cons_append] at hx
      obtain ⟨e1,e2⟩ := List.cons.inj hx
      subst x xs
      have hk : w < k := hmin k (by simp)
      have hrst : First w ws := fun y hy => hmin y (by simp [hy])
      obtain ⟨a,i,ready,le,alt⟩ := prepare hl
      obtain ⟨s,ps,found,cost⟩ := descend hf ready he hrst (.last k hr)
      refine ⟨s,ps,?_,?_⟩
      · simpa [Tree.find, hk, Nat.ne_of_lt hk] using found
      · simp only [trail, List.append_nil] at cost
        apply cost.weaken
        unfold black
        omega

theorem run {ks : List Nat} (sorted : ks.Pairwise (· < ·))
    {t : Tree} {u : Nat} (ht : Forest t u) (hk : t.keys = ks)
    (s : Tree) (prev : Nat) (low : ∀ k ∈ ks, prev < k) :
    4 * rot ks (node s prev t) ≤ u := by
  induction ks generalizing t u s prev with
  | nil => simp [rot]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have hp := low x (by simp)
    obtain ⟨r,ps,found,l,z,q,out,keys,hz,le⟩ :=
      minimum (.later s prev) ht hk hx
    have eq : splay x (node s prev t) = up x nil r ps 0 := by
      simp [splay, Tree.find, Nat.ne_of_gt hp, Nat.not_lt_of_ge hp.le, found]
    rw [rot, eq, out]
    have bound := ih hs hz keys l x hx
    omega

end Sequential

open Sequential

theorem OMA.solution : type_of% @OMA.S_splay_sequential_constant.main := by
  refine ⟨21,4,0,by decide,?_⟩
  intro n t hk
  obtain ⟨u,hf,le⟩ := start t
  rw [hk,List.length_range] at le
  have hs : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
  cases h : List.range n with
  | nil => simp [rot]
  | cons x xs =>
    rw [h] at hk hs
    obtain ⟨hx,sorted⟩ := List.pairwise_cons.mp hs
    obtain ⟨r,ps,found,l,z,q,out,keys,hz,hq⟩ := minimum .first hf hk hx
    have eq : splay x t = up x nil r ps 0 := by simp [splay, found]
    rw [rot, eq, out]
    have bound := run sorted hz keys l x hx
    omega

