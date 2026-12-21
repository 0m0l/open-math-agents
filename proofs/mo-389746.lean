import OMAStatements.S_mo_389746
import Mathlib

-- Problem: mo-389746
-- Upstream: https://mathoverflow.net/questions/389746
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_389746
namespace OMA.Aux_mo_389746

theorem words (w : CantorWord) : ∃ t, w = consBit false t ∨ w = consBit true t := by
  refine ⟨tailWord w, ?_⟩
  cases h : w 0
  · left; funext i; cases i <;> first | exact h | rfl
  · right; funext i; cases i <;> first | exact h | rfl

theorem invs (n : Nat) (w : CantorWord) :
    thompsonXInv n (thompsonX n w) = w ∧ thompsonX n (thompsonXInv n w) = w := by
  induction n generalizing w with
  | zero =>
    obtain ⟨t, rfl | rfl⟩ := words w <;>
      obtain ⟨u, rfl | rfl⟩ := words t <;> exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, rfl | rfl⟩ := words w
    · exact ⟨rfl, rfl⟩
    · exact ⟨congrArg (consBit true) (ih t).1, congrArg (consBit true) (ih t).2⟩

theorem rel (k n : Nat) (w : CantorWord) (h : k < n) :
    thompsonXInv k (thompsonX n (thompsonX k w)) = thompsonX (n+1) w := by
  induction k generalizing n w with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t, rfl | rfl⟩ := words w <;>
        obtain ⟨u, rfl | rfl⟩ := words t <;> rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t, rfl | rfl⟩ := words w
      · rfl
      · exact congrArg (consBit true) (ih n t (by omega))

theorem lr (f g : CantorWord → CantorWord) (w : CantorWord) :
    embedLeft f (embedRight g w) = embedRight g (embedLeft f w) := by
  obtain ⟨t, rfl | rfl⟩ := words w <;> rfl

theorem commute (j k : Nat) (w : CantorWord) :
    commGen j (commGen k w) = commGen k (commGen j w) := by
  induction j generalizing k w with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact lr thompsonX0 (commGen k) w
  | succ j ih =>
    cases k with
    | zero => exact (lr thompsonX0 (commGen j) w).symm
    | succ k =>
      obtain ⟨t, rfl | rfl⟩ := words w
      · rfl
      · exact congrArg (consBit true) (ih k t)

theorem infiniteOrder (k m : Nat) (hm : 0 < m) :
    ∃ w, iterMap (commGen k) m w ≠ w := by
  induction k with
  | zero =>
    let w := consBit false (consBit false (fun _ => true))
    have act (v : CantorWord) (a : v 0 = false) (b : v 1 = false) :
        commGen 0 v = consBit false (consBit false (tailWord v)) := by
      change embedLeft thompsonX0 v = _
      rw [embedLeft, if_pos a, thompsonX0, if_pos (show tailWord v 0 = false from b)]
    have step (i : Nat) : (iterMap (commGen 0) i w) 0 = false ∧
        (iterMap (commGen 0) i w) 1 = false := by
      induction i with
      | zero => exact ⟨rfl,rfl⟩
      | succ i ih =>
        rw [iterMap, act _ ih.1 ih.2]
        exact ⟨rfl,rfl⟩
    refine ⟨w, fun e => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      have q := congrFun e 2
      have s := step m
      rw [iterMap, act _ s.1 s.2] at q
      exact Bool.false_ne_true (s.2.symm.trans q)
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have step (i : Nat) : iterMap (commGen (k+1)) i (consBit true w) =
        consBit true (iterMap (commGen k) i w) := by
      induction i with
      | zero => rfl
      | succ i ih' => rw [iterMap, ih']; rfl
    refine ⟨consBit true w, fun e => hw ?_⟩
    rw [step] at e
    exact congrArg tailWord e

open BinTree

theorem count (t : BinTree) : leafCount t = caretCount t + 1 := by
  induction t <;> simp only [leafCount, caretCount]
  omega

theorem grow (t : BinTree) (i : Nat) (hi : i < leafCount t) :
    leafCount (expandLeaf t i) = leafCount t + 1 ∧
    leftDepth (expandLeaf t i) = leftDepth t + (if i = 0 then 1 else 0) ∧
    rightDepth (expandLeaf t i) = rightDepth t + (if i+1 = leafCount t then 1 else 0) := by
  induction t generalizing i with
  | leaf =>
    have : i = 0 := by simp [leafCount] at hi; omega
    subst i
    exact ⟨rfl,rfl,rfl⟩
  | node l r il ir =>
    have := count l
    have hr := count r
    rw [leafCount] at hi
    rw [leafCount, expandLeaf]
    split
    · next h =>
        have e := il i h
        simp only [leafCount, leftDepth, rightDepth]
        rw [if_neg (show i+1 ≠ leafCount l + leafCount r by omega)]
        omega
    · next h =>
        have e := ir (i - leafCount l) (by omega)
        simp only [leafCount, leftDepth, rightDepth]
        rw [if_neg (show i ≠ 0 by omega), if_congr (show i+1 = leafCount l + leafCount r ↔ i - leafCount l + 1 = leafCount r by omega) rfl rfl]
        omega

def dup (f : Nat → Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | a :: xs, 0 => f a :: f a :: xs
  | a :: xs, i+1 => a :: dup f xs i

theorem dupMap (f g h : Nat → Nat) (e : ∀ a, h (f a) = g (h a))
    (xs : List Nat) (i : Nat) :
    (dup f xs i).map h = dup g (xs.map h) i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => cases i <;> simp [dup, e, ih]

theorem dupApp (f : Nat → Nat) (xs ys : List Nat) (i : Nat) :
    dup f (xs ++ ys) i = if i < xs.length then dup f xs i ++ ys
      else xs ++ dup f ys (i-xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp [dup]
    | succ i => simp [dup, ih, apply_ite (List.cons a)]

theorem len (t : BinTree) : (depthList t).length = leafCount t := by
  induction t <;> simp_all [depthList, leafCount]

theorem depths (t : BinTree) (i : Nat) :
    depthList (expandLeaf t i) = dup Nat.succ (depthList t) i := by
  induction t generalizing i with
  | leaf => cases i <;> rfl
  | node l r il ir =>
    rw [expandLeaf, depthList, dupApp, List.length_map, len]
    split <;> simp only [depthList, il, ir, dupMap Nat.succ Nat.succ (· + 1) (fun _ => rfl)]

theorem parity (p : TreePair) (i : Nat) (hi : i < leafCount p.top)
    (h : depthParityAligned p) : depthParityAligned (stabilize p i hi) := by
  let f := fun n : Nat => n % 2
  have eq : (depthList p.top).map f = (depthList p.bot).map f := by
    apply List.ext_getElem (by simp [len, p.balanced])
    intro j h₁ h₂
    simp only [List.length_map] at h₁ h₂
    simpa only [List.getElem_map, f, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some] using h j
  have e (a : Nat) : f a.succ = (f a + 1) % 2 := by unfold f; omega
  have eq' : (depthList (expandLeaf p.top i)).map f =
      (depthList (expandLeaf p.bot i)).map f := by
    rw [depths, depths, dupMap Nat.succ (fun x => (x+1)%2) f e,
      dupMap Nat.succ (fun x => (x+1)%2) f e, eq]
  have aux (xs : List Nat) (j : Nat) : (xs.map f).getD j 0 = xs.getD j 0 % 2 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[j]? <;> rfl
  intro j
  exact (aux _ j).symm.trans ((congrArg (fun xs : List Nat => xs.getD j 0) eq').trans (aux _ j))

theorem combs (n : Nat) : ∃ l r, leftDepth l = n ∧ rightDepth r = n ∧
    leafCount l = n+1 ∧ leafCount r = n+1 := by
  induction n with
  | zero => exact ⟨leaf,leaf,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨l,r,a,b,c,d⟩ := ih
    refine ⟨node l leaf, node leaf r, ?_⟩
    simp only [leftDepth, rightDepth, leafCount]
    omega

theorem build (x y z : Nat) : ∃ t, leftDepth t = x+2 ∧ rightDepth t = y+1 ∧
    leafCount t = x+y+z+3 := by
  obtain ⟨l,_,a,_,c,_⟩ := combs x
  obtain ⟨_,r,_,b,_,d⟩ := combs y
  obtain ⟨m,_,_,_,e,_⟩ := combs z
  refine ⟨node (node l m) r, ?_⟩
  simp only [leftDepth, rightDepth, leafCount]
  omega

end OMA.Aux_mo_389746

open OMA.Aux_mo_389746

theorem OMA.solution : type_of% @OMA.S_mo_389746.main := by
  refine ⟨fun n w => (invs n w).1, fun n w => (invs n w).2, rel, ?_, lr,
    fun _ _ => rfl, commute, infiniteOrder, count, ?_, ?_, ?_⟩
  · refine ⟨consBit true (consBit true (fun _ => false)), fun h => ?_⟩
    exact Bool.false_ne_true (congrFun h 0)
  · intro p
    have := p.balanced
    have ht := count p.top
    have hb := count p.bot
    unfold signedEdgeSum
    omega
  · intro p i hi
    have ht := grow p.top i hi
    have hb := grow p.bot i (p.balanced ▸ hi)
    rw [← p.balanced] at hb
    refine ⟨ht.1, ?_, ?_, parity p i hi⟩
    · simp only [leftSlope, stabilize, ht.2.1, hb.2.1]
      omega
    · simp only [rightSlope, stabilize, ht.2.2, hb.2.2]
      omega
  · intro a b
    obtain ⟨t, tl, tr, tc⟩ := build a.toNat b.toNat ((-a).toNat + (-b).toNat)
    obtain ⟨u, ul, ur, uc⟩ := build (-a).toNat (-b).toNat (a.toNat + b.toNat)
    refine ⟨⟨t,u,by omega⟩, ?_⟩
    simp only [leftSlope, rightSlope]
    omega
