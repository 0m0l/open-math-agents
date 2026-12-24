import OMAStatements.S_mo_245125
import Mathlib

/-!
The planar part extends our path and cut argument for MO 361935
(https://lefttosolve.com/api/submissions/2aab94804e97a31eba170481).
Here each cut has an abstract integer reward. A reply may increase its
value by at most one, while inserting any fully blocked cell must earn
at least one. In the lift we count all blocked sites over the cut, then
divide by the common block size and round down. Rounding separately
on each cell would invalidate the bound on a single Devil reply.
-/

namespace OMA.S_mo_245125

noncomputable section
structure Packing (d k : ℕ) where
  block : Pt → Finset (Site d)
  origin : 0 ∈ block 0
  size : ∀ x, (block x).card = volume d k
  apart : ∀ x y, x ≠ y → Disjoint (block x) (block y)
  jump : ∀ x y, y ≠ x → near x y → ∀ p ∈ block x, ∀ q ∈ block y, localMove k p q

structure Damage where
  card : ℕ
  reward : Board → ℕ
  le : ∀ A, reward A ≤ card
  mono : ∀ A B, A ⊆ B → reward A ≤ reward B
  closed : Pt → Prop
  gain : ∀ p, closed p → ∀ A, p ∉ A → reward A + 1 ≤ reward (insert p A)

def Grows (D F : Damage) : Prop :=
  F.card = D.card + 1 ∧ ∀ A, D.reward A ≤ F.reward A ∧ F.reward A ≤ D.reward A + 1

def emptyDamage : Damage where
  card := 0
  reward := fun _ => 0
  le := by simp
  mono := by simp
  closed := fun _ => False
  gain := by simp



inductive Dir where
  | N | E | S | W
  deriving DecidableEq, Repr

open Dir

def Dir.cw : Dir → Dir
  | N => E
  | E => S
  | S => W
  | W => N

def Dir.ccw : Dir → Dir
  | N => W
  | W => S
  | S => E
  | E => N

structure Edge where
  src : Pt
  dir : Dir
  deriving DecidableEq, Repr

def Edge.dst (e : Edge) : Pt :=
  match e.dir with
  | N => (e.src.1, e.src.2 + 1)
  | E => (e.src.1 + 1, e.src.2)
  | S => (e.src.1, e.src.2 - 1)
  | W => (e.src.1 - 1, e.src.2)

def Edge.rev (e : Edge) : Edge := ⟨e.dst, e.dir.cw.cw⟩

def Edge.left (e : Edge) : Pt :=
  match e.dir with
  | N => (e.src.1 - 1, e.src.2)
  | E => (e.src.1, e.src.2)
  | S => (e.src.1, e.src.2 - 1)
  | W => (e.src.1 - 1, e.src.2 - 1)

def Edge.right (e : Edge) : Pt :=
  match e.dir with
  | N => (e.src.1, e.src.2)
  | E => (e.src.1, e.src.2 - 1)
  | S => (e.src.1 - 1, e.src.2 - 1)
  | W => (e.src.1 - 1, e.src.2)


abbrev Path := List Edge

def black (A : Board) (p : Pt) : Prop := p.1 < 0 ∨ p ∈ A

instance instDecBlack (A : Board) (p : Pt) : Decidable (black A p) := by
  unfold black
  infer_instance

def toll (A : Board) (e : Edge) : ℤ := if black A e.right then 1 else -1

def per (A : Board) : ℤ :=
  ∑ p ∈ A, ((if black A (p.1 - 1, p.2) then 0 else 2) +
    (if black A (p.1, p.2 - 1) then 0 else 2))

def east (A : Board) : Prop := ∀ p ∈ A, 0 ≤ p.1

def line : Pt → Path → Pt → Prop
  | a, [], b => a = b
  | a, e :: es, b => e.src = a ∧ line e.dst es b

def bill (A : Board) (P : Path) : ℤ := (P.map (toll A)).sum

def jumps (P : Path) (e : Edge) : ℤ := (P.count e : ℤ) - (P.count e.rev : ℤ)

def whiteEast (e : Edge) : Prop := 0 ≤ e.src.1 ∧ 0 ≤ e.dst.1

def sweep (A : Board) (v : Pt) (d t : Dir) : Prop :=
  black A (Edge.mk v d.ccw).left ∧
    (t = d.ccw ∨ (black A (Edge.mk v d).left ∧
      (t = d ∨ (black A (Edge.mk v d.cw).left ∧ t = d.cw))))

def locked (A : Board) : Dir → Path → Prop
  | _, [] => True
  | d, e :: es => sweep A e.src d e.dir ∧ locked A e.dir es

def simple (P : Path) (v : Pt) : Prop :=
  (P.map Edge.src ++ [v]).Nodup

def face (P : Path) : Dir := (P.getLast?.map Edge.dir).getD N

def root (m : ℕ) : Pt := (0, -(m : ℤ))

def tailCost (m : ℕ) (A : Board) : ℤ :=
  2 * ((A.filter fun p => p.1 = 0 ∧ p.2 < -(m : ℤ)).card : ℤ)

def cost (m : ℕ) (D : Damage) (P : Path) (A : Board) : ℤ :=
  per A + tailCost m A + bill A P - 2 * (D.reward A : ℤ)

def feasible (P : Path) (A : Board) : Prop := east A ∧ locked A N P

noncomputable def height (m : ℕ) (D : Damage) (P : Path) : ℤ :=
  sInf {z : ℤ | ∃ A, feasible P A ∧ cost m D P A = z}

def optimum (m : ℕ) (D : Damage) (P : Path) (A : Board) : Prop :=
  feasible P A ∧ cost m D P A = height m D P ∧
    ∀ B, feasible P B → cost m D P B = height m D P → D.reward B ≤ D.reward A

def touch (p v : Pt) : Prop :=
  p.1 ≤ v.1 ∧ v.1 ≤ p.1 + 1 ∧ p.2 ≤ v.2 ∧ v.2 ≤ p.2 + 1

structure Track (m : ℕ) (P : Path) (v : Pt) : Prop where
  walk : line (root m) P v
  nodup : simple P v
  place : ∀ e ∈ P, whiteEast e ∧ -(m : ℤ) ≤ e.src.2 ∧ -(m : ℤ) ≤ e.dst.2
  ok : ∃ A, feasible P A

def level (m : ℕ) (D : Damage) (P : Path) (r : ℤ) : Prop :=
  ∀ Q R : Path, P = Q ++ R → R ≠ [] → height m D P ≤ height m D Q + r

def base (t : ℕ) : ℕ := 2 * t + 10

def before (D : Damage) (p : Pt) : Prop :=
  let t := D.card
  let m := base t
  ¬ D.closed p ∧ -2 * (t : ℤ) ≤ p.2 ∧
    ∃ P : Path, ∃ v : Pt, Track m P v ∧ touch p v ∧ P.length ≤ m + 6*t ∧
      level m D P 1 ∧ height m D P ≤ -(m : ℤ) - 2*(t : ℤ)

def afterMove (D : Damage) (p : Pt) : Prop :=
  let t := D.card
  let m := base t
  ¬ D.closed p ∧ -2 * ((t : ℤ) + 1) ≤ p.2 ∧
    ∃ P : Path, ∃ v : Pt, Track m P v ∧ touch p v ∧ P.length ≤ m + 6*(t+1) ∧
      level m D P (-1) ∧ height m D P ≤ -(m : ℤ) - 2*(t : ℤ) - 2 ∧ 0 ≤ p.1


theorem locked_left {A : Board} {P : Path} {d : Dir} (h : locked A d P)
    {e : Edge} (he : e ∈ P) : black A e.left := by
  induction P generalizing d with
  | nil => simp at he
  | cons f P ih =>
    rw [locked] at h
    rcases List.mem_cons.mp he with rfl | he
    · rcases h.1 with ⟨h₁, h₂ | ⟨h₂, h₃ | ⟨h₃,h₄⟩⟩⟩
      · rw [← h₂] at h₁
        exact h₁
      · rw [← h₃] at h₂
        exact h₂
      · rw [← h₄] at h₃
        exact h₃
    · exact ih h.2 he

theorem locked_mono {A B : Board} {P : Path} {d : Dir} (h : locked A d P)
    (hs : A ⊆ B) : locked B d P := by
  have hm : ∀ p, black A p → black B p := fun _ hp => hp.imp_right (fun hx => hs hx)
  induction P generalizing d with
  | nil => trivial
  | cons f P ih =>
    rw [locked] at h ⊢
    refine ⟨⟨hm _ h.1.1, ?_⟩, ih h.2⟩
    rcases h.1.2 with h₁ | ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩
    · exact .inl h₁
    · exact .inr ⟨hm _ h₁, .inl h₂⟩
    · exact .inr ⟨hm _ h₁, .inr ⟨hm _ h₂, h₃⟩⟩

namespace Opt

theorem bill_lower (A : Board) (P : Path) : -(P.length : ℤ) ≤ bill A P := by
  induction P with
  | nil => simp [bill]
  | cons e P ih =>
    have h : -1 ≤ toll A e := by unfold toll; split <;> decide
    simp only [bill, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    omega

theorem cost_bounded (m : ℕ) (D : Damage) (P : Path) :
    BddBelow {z : ℤ | ∃ A, feasible P A ∧ cost m D P A = z} := by
  refine ⟨-(P.length : ℤ) - 2 * D.card, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  have hp : 0 ≤ per A := by
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> decide
  have ht : 0 ≤ tailCost m A := by unfold tailCost; positivity
  have hc := D.le A
  have hb := bill_lower A P
  unfold cost
  omega

end Opt

theorem height_le {m : ℕ} {D : Damage} {P : Path} {A : Board} (ha : feasible P A) :
    height m D P ≤ cost m D P A :=
  csInf_le (Opt.cost_bounded m D P) ⟨A, ha, rfl⟩

theorem optimum_exists {m : ℕ} {D : Damage} {P : Path} {A : Board} (ha : feasible P A) :
    ∃ B, optimum m D P B := by
  obtain ⟨B, hB, hcost⟩ := Int.csInf_mem
    (s := {z : ℤ | ∃ X, feasible P X ∧ cost m D P X = z}) ⟨cost m D P A, A, ha, rfl⟩
    (Opt.cost_bounded m D P)
  let T := {k : ℕ | ∃ X, feasible P X ∧ cost m D P X = height m D P ∧ D.reward X = k}
  have hb : BddAbove T := by
    refine ⟨D.card, ?_⟩
    rintro _ ⟨X, _, _, rfl⟩
    exact D.le X
  have ht : T.Nonempty := ⟨_, B, hB, hcost, rfl⟩
  obtain ⟨X, hX, hXcost, hx⟩ := Nat.sSup_mem ht hb
  refine ⟨X, hX, hXcost, fun Y hY hYcost => ?_⟩
  rw [hx]
  exact le_csSup hb ⟨Y, hY, hYcost, rfl⟩

namespace Opt

open Finset

def rebate (A : Board) (p : Pt) : ℤ := if black A p then 2 else 0

def surrounding (q : Pt) : Finset Edge :=
  {⟨q, N⟩, ⟨(q.1, q.2+1), E⟩, ⟨(q.1+1,q.2+1), S⟩, ⟨(q.1+1,q.2), W⟩}

theorem right_surrounding (e : Edge) : e ∈ surrounding e.right := by
  rcases e with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [surrounding, Edge.right]

theorem rebate_sum (q : Pt) (A : Board) :
    (∑ f ∈ surrounding q, rebate A f.left) =
      rebate A (q.1-1,q.2) + rebate A (q.1,q.2+1) +
      rebate A (q.1+1,q.2) + rebate A (q.1,q.2-1) := by
  simp [surrounding, Edge.left, add_assoc]

theorem bill_delta {A : Board} {q : Pt} {P : Path} (hd : P.Nodup)
    (hl : ∀ e ∈ P, black A e.left) (T : Finset Edge) (ht : ∀ e ∈ P, e.right = q → e ∈ T) :
    bill (insert q A) P - bill A P ≤ ∑ e ∈ T, rebate A e.left := by
  induction P generalizing T with
  | nil =>
    simp only [bill, List.map_nil, List.sum_nil, sub_zero]
    apply sum_nonneg
    intro _ _
    unfold rebate
    split <;> decide
  | cons e P ih =>
    obtain ⟨he, hd⟩ := List.nodup_cons.mp hd
    specialize ih hd (fun f hf => hl f (List.mem_cons_of_mem e hf))
    rw [show bill (insert q A) (e :: P) = toll (insert q A) e + bill (insert q A) P by
        simp [bill], show bill A (e :: P) = toll A e + bill A P by simp [bill]]
    by_cases h : e.right = q
    · have hm := ht e (List.mem_cons_self ..) h
      specialize ih (T.erase e) (by
        intro f hf heq
        refine mem_erase.mpr ⟨?_, ht f (List.mem_cons_of_mem e hf) heq⟩
        rintro rfl
        contradiction)
      have hr : rebate A e.left = 2 := if_pos (hl _ (List.mem_cons_self ..))
      have hs := add_sum_erase T (fun f => rebate A f.left) hm
      have hb : toll (insert q A) e - toll A e ≤ 2 := by unfold toll; split_ifs <;> decide
      omega
    · specialize ih T (fun f hf => ht f (List.mem_cons_of_mem e hf))
      have heq : toll (insert q A) e = toll A e := by simp [toll, black, h]
      omega

def side (A : Board) (p : Pt) : ℤ := if black A p then 0 else 2

theorem side_delta {A : Board} {q : Pt} (hw : ¬ black A q) (p : Pt) :
    side (insert q A) p = side A p - if p = q then 2 else 0 := by
  by_cases h : p = q
  · subst p
    have hh : black (insert q A) q := .inr (mem_insert_self ..)
    simp [side, hw, hh]
  · simp [side, black, h]

theorem per_delta {A : Board} {q : Pt} (hw : ¬ black A q) :
    per (insert q A) + (∑ f ∈ surrounding q, rebate A f.left) = per A + 4 := by
  have hx : 0 ≤ q.1 := le_of_not_gt (fun h => hw (.inl h))
  have ha : q ∉ A := fun h => hw (.inr h)
  let F (T : Board) (p : Pt) := side T (p.1-1,p.2) + side T (p.1,p.2-1)
  have hlocal : ∀ p, F (insert q A) p =
      F A p - (if p = (q.1+1,q.2) then 2 else 0) - if p = (q.1,q.2+1) then 2 else 0 := by
    intro p
    have h1 : (p.1-1,p.2) = q ↔ p = (q.1+1,q.2) := by simp only [Prod.ext_iff]; omega
    have h2 : (p.1,p.2-1) = q ↔ p = (q.1,q.2+1) := by simp only [Prod.ext_iff]; omega
    unfold F
    rw [side_delta hw, side_delta hw, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    omega
  change (∑ p ∈ insert q A, F (insert q A) p) + _ = (∑ p ∈ A, F A p) + 4
  rw [rebate_sum, sum_insert ha]
  simp only [hlocal, sum_sub_distrib, sum_ite_eq']
  have h1 : q ≠ (q.1+1,q.2) := by simp only [Ne, Prod.ext_iff]; omega
  have h2 : q ≠ (q.1,q.2+1) := by simp only [Ne, Prod.ext_iff]; omega
  have h3 : rebate A (q.1+1,q.2) = if (q.1+1,q.2) ∈ A then 2 else 0 := by
    simp [rebate, black, show ¬ (q.1+1 < 0) by omega]
  have h4 : rebate A (q.1,q.2+1) = if (q.1,q.2+1) ∈ A then 2 else 0 := by
    simp [rebate, black, show ¬ (q.1 < 0) by omega]
  have h5 : F A q + rebate A (q.1-1,q.2) + rebate A (q.1,q.2-1) = 4 := by
    unfold F rebate side
    split_ifs <;> decide
  rw [if_neg h1, if_neg h2, h3, h4]
  omega

end Opt

theorem free_right {m : ℕ} {D : Damage} {P : Path} {A : Board} {e : Edge}
    (ho : optimum m D P A) (hn : e ∉ P) (hd : P.Nodup) (hb : black A e.left)
    (hw : ¬ black A e.right) (hy : -(m : ℤ) ≤ e.right.2) : ¬ D.closed e.right := by
  intro he
  have ha : e.right ∉ A := fun h => hw (.inr h)
  have hf : feasible P (insert e.right A) := by
    refine ⟨?_, locked_mono ho.1.2 (Finset.subset_insert ..)⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact le_of_not_gt (fun h => hw (.inl h))
    · exact ho.1.1 p hp
  have hcost : cost m D P (insert e.right A) ≤ cost m D P A := by
    have ht : tailCost m (insert e.right A) = tailCost m A := by
      simp [tailCost, Finset.filter_insert, not_lt_of_ge hy]
    have hbill := Opt.bill_delta (A := A) (q := e.right)
      (List.nodup_cons.mpr ⟨hn, hd⟩) (by
        intro f h
        rcases List.mem_cons.mp h with rfl | h
        · exact hb
        · exact locked_left ho.1.2 h)
      (Opt.surrounding e.right) (fun f _ h => h ▸ Opt.right_surrounding f)
    have hr : black (insert e.right A) e.right := .inr (Finset.mem_insert_self ..)
    rw [show bill (insert e.right A) (e :: P) = 1 + bill (insert e.right A) P by
          simp [bill, toll, hr],
        show bill A (e :: P) = -1 + bill A P by simp [bill, toll, hw]] at hbill
    have hp := Opt.per_delta hw
    unfold cost
    rw [ht]
    have hcnt := D.gain _ he _ ha
    omega
  have heq := le_antisymm (hcost.trans ho.2.1.le) (height_le hf)
  have h := ho.2.2 _ hf heq
  have hcnt := D.gain _ he _ ha
  omega
namespace Wind

/-- A signed crossing of the open ray to the east, clipped at the western wall. -/
def pulse (f : Edge) (p : Pt) : ℤ :=
  match f.dir with
  | N => if 0 ≤ p.1 ∧ p.1 < f.src.1 ∧ p.2 = f.src.2 then -1 else 0
  | S => if 0 ≤ p.1 ∧ p.1 < f.src.1 ∧ p.2 = f.src.2 - 1 then 1 else 0
  | _ => 0

/-- The endpoint correction vanishes on closed walks. -/
def charge (e : Edge) (v : Pt) : ℤ :=
  match e.dir with
  | N => if e.src.1 = 0 ∧ e.src.2 < v.2 then -1 else 0
  | S => if e.src.1 = 0 ∧ e.src.2 - 1 < v.2 then 1 else 0
  | E => if 0 ≤ e.src.1 ∧ e.src.1 < v.1 ∧ e.src.2 = v.2 then -1 else 0
  | W => if 0 ≤ e.src.1 - 1 ∧ e.src.1 - 1 < v.1 ∧ e.src.2 = v.2 then 1 else 0

theorem single (e f : Edge) (h : whiteEast f) :
    pulse f e.right - pulse f e.left =
      (if f = e then 1 else 0) - (if f = e.rev then 1 else 0) +
      charge e f.dst - charge e f.src := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rcases f with ⟨⟨a, b⟩, t⟩
  cases d <;> cases t <;>
    simp [whiteEast, pulse, charge, Edge.right, Edge.left, Edge.rev, Edge.dst, Dir.cw] at h ⊢ <;>
    split_ifs <;> omega

def index : Path → Pt → ℤ
  | [] => 0
  | f :: C => pulse f + index C

theorem formula {u v : Pt} {C : Path} (h : line u C v)
    (he : ∀ f ∈ C, whiteEast f) (e : Edge) :
    index C e.right - index C e.left = jumps C e + charge e v - charge e u := by
  induction C generalizing u with
  | nil =>
    simp only [line] at h
    subst u
    simp [index, jumps]
  | cons f C ih =>
    rw [line] at h
    have ht := ih h.2 (fun g hg => he g (List.mem_cons_of_mem _ hg))
    have hf := single e f (he f (List.mem_cons_self ..))
    rw [← h.1]
    simp only [index, Pi.add_apply, jumps, List.count_cons, beq_iff_eq, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at ht ⊢
    omega

theorem bounds (C : Path) :
    (∀ p : Pt, p.1 < 0 → index C p = 0) ∧ (Function.support (index C)).Finite := by
  induction C with
  | nil => simp [index]
  | cons f C ih =>
    rw [index]
    constructor
    · intro p hp
      rw [Pi.add_apply, ih.1 p hp, add_zero]
      unfold pulse
      split <;> simp [hp.not_ge]
    · have h : (Function.support (pulse f)).Finite := by
        apply ((Set.finite_Icc 0 f.src.1).prod (Set.finite_Icc (f.src.2 - 1) f.src.2)).subset
        intro p hp
        rw [Function.mem_support] at hp
        change (0 ≤ p.1 ∧ p.1 ≤ f.src.1) ∧ f.src.2 - 1 ≤ p.2 ∧ p.2 ≤ f.src.2
        unfold pulse at hp
        split at hp <;> first | contradiction | split_ifs at hp <;> omega
      exact (h.union ih.2).subset (Function.support_add _ _)

end Wind

theorem winding {v : Pt} {C : Path} (h : line v C v) (he : ∀ e ∈ C, whiteEast e) :
    ∃ w : Pt → ℤ, (∀ p : Pt, p.1 < 0 → w p = 0) ∧ (Function.support w).Finite ∧
      (∀ e : Edge, w e.right - w e.left = jumps C e) := by
  exact ⟨Wind.index C, (Wind.bounds C).1, (Wind.bounds C).2,
    fun e => by rw [Wind.formula h he, add_sub_cancel_right]⟩
namespace Turn

theorem joinLine {a b c : Pt} {Q R : Path} (hq : line a Q b) (hr : line b R c) :
    line a (Q ++ R) c := by
  induction Q generalizing a with
  | nil => rw [line] at hq; exact hq.symm ▸ hr
  | cons f Q ih =>
    rw [line] at hq
    rw [List.cons_append, line]
    exact ⟨hq.1, ih hq.2⟩

theorem vertices {a b : Pt} {P : Path} (hl : line a P b) :
    P.map Edge.src ++ [b] = a :: P.map Edge.dst := by
  induction P generalizing a with
  | nil => rw [line] at hl; simp [hl]
  | cons f P ih =>
    rw [line] at hl
    simp only [List.map_cons, List.cons_append, hl.1, ih hl.2]

theorem across (v : Pt) (d : Dir) :
    (Edge.mk v d.cw).left = (Edge.mk v d).right := by
  cases d <;> rfl

theorem prevCorner (f : Edge) : (Edge.mk f.dst f.dir.ccw).left = f.left := by
  rcases f with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [Edge.left, Edge.dst, Dir.ccw]

theorem back (g : Edge) : g.rev.dst = g.src ∧ g.rev.right = g.left := by
  rcases g with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [Edge.left, Edge.right, Edge.rev, Edge.dst, Dir.cw]

/-- The cells swept out on the left agree in winding. An edge of the loop
cannot separate them, as the new closing edge has a white right cell. -/
theorem sector {A : Board} {w : Pt → ℤ} {v : Pt} {d t : Dir}
    (hs : sweep A v d t) (hz : w (Edge.mk v d.ccw).left = 0)
    (he : ∀ b : Dir, b ≠ t → b.cw.cw ≠ d → black A (Edge.mk v b).left →
      w (Edge.mk v b).right = w (Edge.mk v b).left) :
    w (Edge.mk v t).left = 0 ∧ black A (Edge.mk v t).left ∧ t.cw.cw ≠ d := by
  rcases hs with ⟨h0, ht | ⟨h1, ht | ⟨h2, ht⟩⟩⟩
  · subst t
    exact ⟨hz, h0, by cases d <;> decide⟩
  · subst t
    have h := he d.ccw (by cases d <;> decide) (by cases d <;> decide) h0
    rw [← across, show d.ccw.cw = d by cases d <;> rfl, hz] at h
    exact ⟨h, h1, by cases d <;> decide⟩
  · subst t
    have h := he d.ccw (by cases d <;> decide) (by cases d <;> decide) h0
    rw [← across, show d.ccw.cw = d by cases d <;> rfl, hz] at h
    have h' := he d (by cases d <;> decide) (by cases d <;> decide) h1
    rw [← across, h] at h'
    exact ⟨h', h2, by cases d <;> decide⟩

theorem crossing {A : Board} {w : Pt → ℤ} {d : Dir} {f e : Edge} {P C : Path}
    (hs : ((P ++ [e]).map Edge.src).Nodup) (hc : C ⊆ P ++ [e])
    (hw : ∀ g : Edge, w g.right - w g.left = jumps C g)
    (hwhite : ¬ black A e.right) (hf : f ∈ P ++ [e])
    (hin : ∀ g ∈ C, g.dst = f.src → g.dir = d ∨ g = e)
    (hl : sweep A f.src d f.dir) (hz : w (Edge.mk f.src d.ccw).left = 0) :
    w f.left = 0 ∧ f.rev ∉ C := by
  have ban (g : Edge) (ha : g.src = f.src) (hb : g.dir.cw.cw ≠ d)
      (hblack : black A g.left) : g.rev ∉ C := by
    intro hg
    rcases hin g.rev hg ((back g).1.trans ha) with hd | he
    · exact hb hd
    · apply hwhite
      rw [← he, (back g).2]
      exact hblack
  have step (b : Dir) (hb : b ≠ f.dir) (hd : b.cw.cw ≠ d)
      (hk : black A (Edge.mk f.src b).left) :
      w (Edge.mk f.src b).right = w (Edge.mk f.src b).left := by
    let g := Edge.mk f.src b
    have hn : g ∉ C := fun hg =>
      hb (congrArg Edge.dir (List.inj_on_of_nodup_map hs (hc hg) hf rfl))
    have h := hw g
    rw [jumps, List.count_eq_zero_of_not_mem hn,
      List.count_eq_zero_of_not_mem (ban g rfl hd hk)] at h
    exact sub_eq_zero.mp (by simpa using h)
  obtain ⟨h, hk, hd⟩ := sector hl hz step
  exact ⟨h, ban f rfl hd hk⟩

theorem propagate {A : Board} {w : Pt → ℤ} {d : Dir} {a : Pt} {e : Edge}
    {P C X : Path} (hs : ((P ++ [e]).map Edge.src).Nodup)
    (hd : (P.map Edge.dst).Nodup) (hc : C ⊆ P ++ [e])
    (hw : ∀ g : Edge, w g.right - w g.left = jumps C g)
    (hwhite : ¬ black A e.right) (hx : X ⊆ P)
    (hin : ∀ g ∈ C, g.dst = a → g.dir = d ∨ g = e)
    (ht : line a X e.src) (hl : locked A d (X ++ [e]))
    (hz : w (Edge.mk a d.ccw).left = 0) :
    ∀ f ∈ X ++ [e], w f.left = 0 ∧ f.rev ∉ C := by
  induction X generalizing a d with
  | nil =>
    rw [line] at ht
    subst a
    rw [List.nil_append, locked] at hl
    intro f hf
    rw [List.nil_append, List.mem_singleton] at hf
    subst f
    exact crossing hs hc hw hwhite (by simp) hin hl.1 hz
  | cons f X ih =>
    rw [line] at ht
    rw [List.cons_append, locked] at hl
    obtain ⟨rfl, ht⟩ := ht
    have hf : f ∈ P := hx (by simp)
    have h := crossing hs hc hw hwhite (List.mem_append_left _ hf) hin hl.1 hz
    intro k hk
    rw [List.cons_append, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact h
    · refine ih (a := f.dst) (d := f.dir) (fun _ hg => hx (List.mem_cons_of_mem _ hg))
        ?_ ht hl.2 (by rw [prevCorner]; exact h.1) k hk
      intro g hg heq
      rcases List.mem_append.mp (hc hg) with hp | he
      · exact Or.inl (congrArg Edge.dir (List.inj_on_of_nodup_map hd hp hf heq))
      · exact Or.inr (List.mem_singleton.mp he)

end Turn

theorem turnZero {m : ℕ} {Q R : Path} {e : Edge} {A : Board} {w : Pt → ℤ}
    (hl : line (root m) Q e.dst) (hr : line e.dst R e.src) (hs : simple (Q ++ R) e.src)
    (hq : Q ≠ []) (hlock : locked A N (Q ++ R ++ [e]))
    (hw : ∀ f : Edge, w f.right - w f.left = jumps (R ++ [e]) f)
    (hz : ∀ p : Pt, p.1 < 0 → w p = 0) (hwhite : ¬ black A e.right) :
    (∀ f ∈ Q, w f.right = 0) ∧ (∀ f ∈ R ++ [e], w f.left = 0 ∧ w f.right = 1) := by
  have _ := hq
  unfold simple at hs
  have hs' : ((Q ++ R ++ [e]).map Edge.src).Nodup := by
    rw [List.map_append, List.map_singleton]
    exact hs
  rw [Turn.vertices (Turn.joinLine hl hr), List.nodup_cons] at hs
  have hc : R ++ [e] ⊆ Q ++ R ++ [e] := by
    rw [List.append_assoc]
    exact List.subset_append_right _ _
  have hin : ∀ g ∈ R ++ [e], g.dst = root m → g.dir = N ∨ g = e := by
    intro g hg he
    rcases List.mem_append.mp (hc hg) with hp | he'
    · exact False.elim (hs.1 (he ▸ List.mem_map_of_mem (f := Edge.dst) hp))
    · exact Or.inr (List.mem_singleton.mp he')
  have h := Turn.propagate hs' hs.2 hc hw hwhite (List.Subset.refl _) hin
    (Turn.joinLine hl hr) hlock (hz _ (by simp [Edge.left, Dir.ccw, root]))
  have hu := List.Nodup.of_map Edge.src hs'
  rw [List.append_assoc, List.nodup_append] at hu
  constructor
  · intro f hf
    obtain ⟨hzero, hrev⟩ := h f (by simp [hf])
    have hn : f ∉ R ++ [e] := fun hm => hu.2.2 f hf f hm rfl
    have hv := hw f
    rw [jumps, List.count_eq_zero_of_not_mem hn,
      List.count_eq_zero_of_not_mem hrev, hzero] at hv
    simpa using hv
  · intro f hf
    obtain ⟨hzero, hrev⟩ := h f (hc hf)
    have hv := hw f
    rw [jumps, hu.2.1.count, if_pos hf, List.count_eq_zero_of_not_mem hrev, hzero] at hv
    exact ⟨hzero, by simpa using hv⟩
namespace Fill

open Finset

def north (p : Pt) : Edge := ⟨p, N⟩
def west (p : Pt) : Edge := ⟨(p.1 + 1, p.2), W⟩

/-- A cell indexes one north edge, one west edge and their reverses. -/
def anchor (e : Edge) : Pt :=
  match e.dir with
  | N | W => e.right
  | S | E => e.left

def side (A : Board) (e : Edge) : ℤ :=
  if black A e.right then (if black A e.left then 0 else 2) else 0

def potential (p : Pt) : ℤ := p.2 - p.1

def gain (A : Board) (e : Edge) : ℤ := toll A e + (potential e.dst - potential e.src)

def charge (A : Board) (C : Path) (e : Edge) : ℤ :=
  (C.count e : ℤ) * gain A e + (C.count e.rev : ℤ) * gain A e.rev

theorem per_on {A B : Board} (hs : A ⊆ B) (hb : east B) :
    per A = ∑ p ∈ B, (side A (north p) + side A (west p)) := by
  refine Eq.trans ?_ (sum_subset hs ?_)
  · apply sum_congr rfl
    intro p hp
    have h : black A p := Or.inr hp
    simp [side, north, west, Edge.left, Edge.right, h]
    split
    · next hh => exact (if_pos hh).symm
    · next hh => exact (if_neg hh).symm
  · intro p hp hpa
    have h : ¬ black A p := not_or.mpr ⟨not_lt.mpr (hb p hp), hpa⟩
    simp [side, north, west, Edge.right, h]

theorem anchor_mem {A I : Board} (hi : east I) {e : Edge}
    (h : black A e.left ∧ e.left ∉ I ∧ e.right ∈ I) : anchor e ∈ A ∪ I := by
  have hx := hi e.right h.2.2
  rcases e with ⟨p, d⟩
  cases d <;> simp only [anchor, Edge.left, Edge.right, black, mem_union] at h hx ⊢ <;>
    first | exact Or.inr h.2.2 | exact Or.inl (h.1.resolve_left (by omega))

theorem gain_sum (A : Board) {a b : Pt} {C : Path} (hl : line a C b) :
    (C.map (gain A)).sum = bill A C + (potential b - potential a) := by
  unfold bill
  induction C generalizing a with
  | nil =>
    change a = b at hl
    simp [hl]
  | cons e C ih =>
    rw [line] at hl
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih hl.2, gain, hl.1]
    ring

-- Weight the two cases in the indicator count by an arbitrary fixed edge value.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.lean#L214-L222 (via LTS Wiki)
theorem count_step (f : Edge → ℤ) (c e : Edge) (C : Path) :
    ((c :: C).count e : ℤ) * f e =
      (if c = e then f c else 0) + (C.count e : ℤ) * f e := by
  by_cases h : c = e
  · subst c
    simp
    ring
  · simp [h]

theorem index_one (c : Edge) (p : Pt) (r : ℤ) :
    ((if c = north p then r else 0) + (if c = (north p).rev then r else 0)) +
      ((if c = west p then r else 0) + (if c = (west p).rev then r else 0)) =
    if anchor c = p then r else 0 := by
  rcases c with ⟨⟨x, y⟩, d⟩
  rcases p with ⟨u, v⟩
  cases d <;> simp [north, west, anchor, Edge.left, Edge.right, Edge.rev, Edge.dst, Dir.cw]
    <;> split_ifs <;> omega

theorem charge_sum (A B : Board) (C : Path) (h : ∀ c ∈ C, anchor c ∈ B) :
    (∑ p ∈ B, (charge A C (north p) + charge A C (west p))) = (C.map (gain A)).sum := by
  induction C with
  | nil => simp [charge]
  | cons c C ih =>
    have he : (∑ p ∈ B, if anchor c = p then gain A c else 0) = gain A c := by
      simp [h c (by simp)]
    rw [List.map_cons, List.sum_cons, ← ih (fun e hm => h e (List.mem_cons_of_mem _ hm)),
      ← he, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold charge
    rw [count_step, count_step, count_step, count_step, ← index_one]
    ring

theorem positive_edge (e : Edge) (hd : e.dir = N ∨ e.dir = W) :
    e.rev.left = e.right ∧ e.rev.right = e.left ∧
    potential e.dst - potential e.src = 1 ∧ potential e.rev.dst - potential e.rev.src = -1 := by
  rcases e with ⟨p, d⟩
  cases d <;> simp [Edge.left, Edge.right, Edge.rev, Edge.dst, Dir.cw, potential] at hd ⊢

theorem black_union (A I : Board) (p : Pt) : black (A ∪ I) p ↔ black A p ∨ p ∈ I := by
  simp [black, or_assoc]

theorem edge_bound {A I : Board} {C : Path}
    (hc : ∀ e ∈ C, black A e.left ∧ e.left ∉ I ∧ e.right ∈ I)
    (hw : ∀ e : Edge, (if e.right ∈ I then (1:ℤ) else 0) -
      (if e.left ∈ I then (1:ℤ) else 0) = jumps C e)
    (e : Edge) (hd : e.dir = N ∨ e.dir = W) :
    side (A ∪ I) e ≤ side A e + charge A C e := by
  obtain ⟨hl, hr, hp, hn⟩ := positive_edge e hd
  have hrev : e.rev ∈ C → black A e.right ∧ e.right ∉ I ∧ e.left ∈ I := by
    intro h
    simpa only [hl, hr] using hc e.rev h
  have h := hw e
  unfold jumps at h
  by_cases hf : e ∈ C
  · obtain ⟨hB, hL, hR⟩ := hc e hf
    have hz := List.count_eq_zero_of_not_mem (show e.rev ∉ C from fun h' => hL (hrev h').2.2)
    simp [hL, hR, hz] at h
    have h1 : C.count e = 1 := by omega
    simp [side, charge, gain, hp, toll, hB, black_union, h1, hz]
    split <;> omega
  have hz := List.count_eq_zero_of_not_mem hf
  by_cases hb : e.rev ∈ C
  · obtain ⟨hB, hR, hL⟩ := hrev hb
    simp [hL, hR, hz] at h
    have h1 : C.count e.rev = 1 := by omega
    simp [side, charge, gain, hn, toll, hB, black_union, hL, hr, h1, hz]
    split <;> omega
  have hz' := List.count_eq_zero_of_not_mem hb
  simp only [hz, hz', Nat.cast_zero, sub_zero] at h
  by_cases hR : e.right ∈ I
  · have hL : e.left ∈ I := by by_contra hh; simp [hh, hR] at h
    simp [side, black_union, hL, hR, charge, hz, hz']
    split_ifs <;> omega
  · have hL : e.left ∉ I := by intro hh; simp [hh, hR] at h
    simp [side, black_union, hL, hR, charge, hz, hz']

end Fill

theorem fillPer {A I : Board} {C : Path} {v : Pt} (ha : east A) (hi : east I)
    (hl : line v C v) (hc : ∀ e ∈ C, black A e.left ∧ e.left ∉ I ∧ e.right ∈ I)
    (hw : ∀ e : Edge, (if e.right ∈ I then (1:ℤ) else 0) -
      (if e.left ∈ I then (1:ℤ) else 0) = jumps C e) :
    per (A ∪ I) ≤ per A + bill A C := by
  have hb : east (A ∪ I) := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (ha p) (hi p)
  have hs := Fill.charge_sum A (A ∪ I) C (fun e he => Fill.anchor_mem hi (hc e he))
  rw [Fill.gain_sum A hl, sub_self, add_zero] at hs
  rw [Fill.per_on (Finset.Subset.refl _) hb, Fill.per_on Finset.subset_union_left hb, ← hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [add_add_add_comm]
  exact add_le_add (Fill.edge_bound hc hw (Fill.north p) (Or.inl rfl))
    (Fill.edge_bound hc hw (Fill.west p) (Or.inr rfl))
namespace Close

theorem prefixLock {A : Board} {d : Dir} {Q R : Path} (h : locked A d (Q ++ R)) :
    locked A d Q := by
  induction Q generalizing d with
  | nil => exact True.intro
  | cons f Q ih =>
    rw [List.cons_append, locked] at h
    rw [locked]
    exact ⟨h.1, ih h.2⟩

/-- On a side of the loop both winding values are already binary.
On other sides, passing to the support preserves the zero jump. -/
theorem supportJump {C : Path} {w : Pt → ℤ} {I : Board}
    (hi : ∀ p, p ∈ I ↔ w p ≠ 0)
    (hw : ∀ f : Edge, w f.right - w f.left = jumps C f)
    (ht : ∀ f ∈ C, w f.left = 0 ∧ w f.right = 1) (g : Edge) :
    (if g.right ∈ I then (1:ℤ) else 0) - (if g.left ∈ I then (1:ℤ) else 0) =
      jumps C g := by
  simp only [← hw, hi]
  by_cases h : g ∈ C
  · simp [(ht g h).1, (ht g h).2]
  by_cases hr : g.rev ∈ C
  · have hl : g.rev.left = g.right := by
      rcases g with ⟨⟨x, y⟩, d⟩
      cases d <;> simp [Edge.rev, Edge.left, Edge.right, Edge.dst, Dir.cw]
    have hx := ht _ hr
    rw [hl, (Turn.back g).2] at hx
    simp [hx.1, hx.2]
  have hx := hw g
  rw [jumps, List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem hr,
    sub_self, sub_eq_zero] at hx
  simp [hx]

theorem tailSame {m : ℕ} {C : Path} {w : Pt → ℤ} {I : Board}
    (hi : ∀ p, p ∈ I ↔ w p ≠ 0)
    (hw : ∀ f : Edge, w f.right - w f.left = jumps C f)
    (hz : ∀ p : Pt, p.1 < 0 → w p = 0)
    (hy : ∀ f ∈ C, -(m : ℤ) ≤ f.src.2 ∧ -(m : ℤ) ≤ f.dst.2)
    (A : Board) : tailCost m (A ∪ I) = tailCost m A := by
  have h : (A ∪ I).filter (fun p => p.1 = 0 ∧ p.2 < -(m : ℤ)) =
      A.filter (fun p => p.1 = 0 ∧ p.2 < -(m : ℤ)) := by
    ext p
    by_cases hp : p.1 = 0 ∧ p.2 < -(m : ℤ)
    · let f := Edge.mk p N
      have hn : f ∉ C := fun hf => hp.2.not_ge (hy f hf).1
      have hnr : f.rev ∉ C := by
        intro hf
        have h' := (hy _ hf).2
        rw [(Turn.back f).1] at h'
        exact hp.2.not_ge h'
      have hl : w f.left = 0 := hz _ (by simp [f, Edge.left, hp.1])
      have hr := hw f
      rw [hl, sub_zero, jumps, List.count_eq_zero_of_not_mem hn,
        List.count_eq_zero_of_not_mem hnr, sub_self] at hr
      have hw0 : w p = 0 := hr
      simp [hi, hw0]
    · simp only [Finset.mem_filter, hp, and_false]
  rw [tailCost, tailCost, h]

theorem finalHeight {m : ℕ} {P : Path} {v : Pt} (ht : Track m P v) :
    -(m : ℤ) ≤ v.2 := by
  have h : v ∈ P.map Edge.src ++ [v] := by simp
  rw [Turn.vertices ht.walk, List.mem_cons] at h
  rcases h with h | h
  · rw [h]; exact le_rfl
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact (ht.place f hf).2.2

end Close

theorem closeDrop {m : ℕ} {D : Damage} {A : Board} {Q R : Path} {e : Edge}
    (ht : Track m (Q ++ R) e.src) (hl : line (root m) Q e.dst)
    (hr : line e.dst R e.src) (hq : Q ≠ []) (ho : optimum m D (Q ++ R) A)
    (hlock : locked A N (Q ++ R ++ [e])) (hwhite : ¬ black A e.right)
    (he : whiteEast e) (hy : -(m : ℤ) ≤ e.dst.2) :
    height m D Q ≤ height m D (Q ++ R) - 1 := by
  have hc : line e.dst (R ++ [e]) e.dst :=
    Turn.joinLine hr (by simp [line])
  have hp : ∀ f ∈ R ++ [e], whiteEast f ∧ -(m : ℤ) ≤ f.src.2 ∧ -(m : ℤ) ≤ f.dst.2 := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact ht.place f (List.mem_append_right _ h)
    · rw [List.mem_singleton] at h
      subst f
      exact ⟨he, Close.finalHeight ht, hy⟩
  obtain ⟨w, hz, hfin, hw⟩ := winding hc (fun f hf => (hp f hf).1)
  obtain ⟨hbefore, hloop⟩ := turnZero hl hr ht.nodup hq hlock hw hz hwhite
  let I : Board := hfin.toFinset
  have hi (p : Pt) : p ∈ I ↔ w p ≠ 0 := by
    rw [show I = hfin.toFinset from rfl, Set.Finite.mem_toFinset, Function.mem_support]
  have hei : east I := by
    intro p h
    exact le_of_not_gt (fun hx => (hi p).mp h (hz p hx))
  have hper : per (A ∪ I) ≤ per A + bill A (R ++ [e]) := by
    refine fillPer ho.1.1 hei hc ?_ (Close.supportJump hi hw hloop)
    intro f hf
    rw [List.append_assoc] at hlock
    obtain ⟨hlf, hrf⟩ := hloop f hf
    exact ⟨locked_left hlock (List.mem_append_right _ hf),
      fun h => (hi _).mp h hlf, (hi _).mpr (by rw [hrf]; decide)⟩
  have hcost := Close.tailSame hi hw hz (fun f hf => (hp f hf).2) A
  have hbill : bill (A ∪ I) Q = bill A Q := by
    apply congrArg List.sum
    refine List.map_congr_left (fun f hf => ?_)
    simp [toll, black, hi, hbefore f hf]
  have hfeas : feasible Q (A ∪ I) := by
    refine ⟨?_, locked_mono (Close.prefixLock ho.1.2) Finset.subset_union_left⟩
    intro p h
    exact (Finset.mem_union.mp h).elim (ho.1.1 p) (hei p)
  have hD := D.mono A (A ∪ I) Finset.subset_union_left
  refine le_trans (height_le hfeas) ?_
  rw [← ho.2.1, cost, cost, hbill, hcost]
  have hm : bill A (Q ++ R) = bill A Q + bill A R := by simp [bill]
  have hn : bill A (R ++ [e]) = bill A R - 1 := by
    simp [bill, sub_eq_add_neg, toll, hwhite]
  omega
namespace Hop

variable {m : ℕ} {D : Damage} {A : Board} {P Q R : Path} {v w : Pt} {e : Edge}

theorem splitLine {a b : Pt} (h : line a (P ++ Q) b) :
    ∃ x, line a P x ∧ line x Q b := by
  induction P generalizing a with
  | nil => exact ⟨a, by simp [line], h⟩
  | cons e P ih =>
    rw [List.cons_append, line] at h
    obtain ⟨x,hp,hq⟩ := ih h.2
    exact ⟨x, by rw [line]; exact ⟨h.1,hp⟩, hq⟩

theorem endLine {a b : Pt} (h : line a (P ++ [e]) b) :
    line a P e.src ∧ e.dst = b := by
  obtain ⟨x,hp,he⟩ := splitLine h
  simp only [line] at he
  exact ⟨he.1.symm ▸ hp, he.2⟩

theorem lockBefore {d : Dir} (h : locked A d (P ++ Q)) : locked A d P := by
  induction P generalizing d with
  | nil => trivial
  | cons f P ih =>
    rw [List.cons_append, locked] at h
    exact ⟨h.1, ih h.2⟩

theorem lockNext {d : Dir} (h : locked A d (P ++ [e])) {f : Edge}
    (hs : sweep A f.src e.dir f.dir) : locked A d (P ++ [e] ++ [f]) := by
  induction P generalizing d with
  | nil =>
    simp only [List.nil_append, locked, List.cons_append] at *
    exact ⟨h.1, hs, trivial⟩
  | cons g P ih =>
    rw [List.cons_append, locked] at h
    rw [List.cons_append, List.cons_append, locked]
    exact ⟨h.1, ih h.2⟩

theorem beforeTrack (ht : Track m (Q ++ R) v) (h : line w R v) :
    Track m Q w := by
  obtain ⟨x,hq,hx⟩ := splitLine ht.walk
  have : x = w := by
    cases R with
    | nil => simp only [line] at hx h; exact hx.trans h.symm
    | cons e R => simp only [line] at hx h; exact hx.1.symm.trans h.1
  subst x
  obtain ⟨B,hB⟩ := ht.ok
  refine ⟨hq, ?_, fun f hf => ht.place f (List.mem_append_left R hf),
    B, hB.1, lockBefore hB.2⟩
  have hn := ht.nodup
  rw [simple, List.map_append, List.append_assoc, Turn.vertices h] at hn
  exact List.Nodup.of_append_left (l₂ := R.map Edge.dst)
    (by simpa [List.append_assoc] using hn)

theorem nextTrack (ht : Track m P e.src) (h : e.dst ∉ P.map Edge.src)
    (hy : -(m : ℤ) + 2 ≤ e.src.2) (he : whiteEast e) (ha : feasible (P ++ [e]) A) :
    Track m (P ++ [e]) e.dst := by
  have hne : e.dst ≠ e.src := by
    rcases e with ⟨⟨x,y⟩,d⟩
    cases d <;> simp [Edge.dst]
  refine ⟨Turn.joinLine ht.walk (by simp [line]), ?_, ?_, A, ha⟩
  · rw [simple, List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨ht.nodup, by simp, by
      intro a ha' b hb
      simp only [List.mem_singleton] at hb
      subst b
      rintro rfl
      simp [h,hne] at ha'⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact ht.place f hf
    · obtain rfl := List.mem_singleton.mp hf
      refine ⟨he, by omega, ?_⟩
      rcases f with ⟨x,d⟩
      cases d <;> simp only [Edge.dst] at hy ⊢ <;> omega

theorem choose (v : Pt) (d : Dir) (h : black A (Edge.mk v d.ccw).left) :
    black A (Edge.mk v d.cw).right ∨
      ∃ k, sweep A v d k ∧ black A (Edge.mk v k).left ∧ ¬black A (Edge.mk v k).right := by
  by_cases h₁ : black A (Edge.mk v d).left
  · by_cases h₂ : black A (Edge.mk v d.cw).left
    · by_cases h₃ : black A (Edge.mk v d.cw).right
      · exact .inl h₃
      · exact .inr ⟨d.cw, ⟨h, .inr ⟨h₁, .inr ⟨h₂,rfl⟩⟩⟩, h₂,h₃⟩
    · exact .inr ⟨d, ⟨h,.inr ⟨h₁,.inl rfl⟩⟩, h₁, by rwa [← Turn.across]⟩
  · exact .inr ⟨d.ccw, ⟨h,.inl rfl⟩, h, by
      rw [← Turn.across, show d.ccw.cw = d by cases d <;> rfl]
      exact h₁⟩

theorem lastCorner (e : Edge) : (Edge.mk e.dst e.dir.cw).right = e.right := by
  rcases e with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [Dir.cw, Edge.right, Edge.dst]

theorem stepY (e : Edge) : e.src.2 - 1 ≤ e.dst.2 ∧ e.src.2 - 1 ≤ e.right.2 := by
  rcases e with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [Edge.dst,Edge.right]
  omega

theorem exposedEast (hx : 0 ≤ e.src.1) (h : ¬ black A e.right) : whiteEast e := by
  refine ⟨hx,?_⟩
  have h' : 0 ≤ e.right.1 := le_of_not_gt fun hg => h (.inl hg)
  rcases e with ⟨⟨x,y⟩,d⟩
  cases d <;> simp only [Edge.right, Edge.dst] at hx h' ⊢ <;> omega


theorem costTail (m : ℕ) (D : Damage) (A : Board) (P : Path) (e : Edge) :
    cost m D (P ++ [e]) A = cost m D P A + toll A e := by
  simp only [cost, bill, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]
  omega

theorem raw {P : Path} (ht : Track m P v) (hy : -(m : ℤ) + 2 ≤ v.2) :
    ∃ (Q : Path) (e : Edge), e.src = v ∧ Track m Q e.dst ∧
      height m D Q ≤ height m D P - 1 ∧
        ((Q = P ++ [e] ∧ ¬ D.closed e.right ∧ 0 ≤ e.right.1) ∨ ∃ R : Path, P = Q ++ R ∧ R ≠ []) := by
  have hp : P ≠ [] := by
    intro h
    subst P
    have h' := ht.walk
    rw [line] at h'
    rw [← h',root] at hy
    simp at hy
  obtain ⟨U,g,hu⟩ : ∃ U g, P = U ++ [g] := by
    exact ⟨_,_,(List.dropLast_append_getLast hp).symm⟩
  subst P
  obtain ⟨_, rfl⟩ := endLine ht.walk
  obtain ⟨B,hB⟩ := ht.ok
  obtain ⟨A,ha⟩ := optimum_exists (D := D) (m := m) hB
  have hg : black A ((Edge.mk g.dst g.dir.ccw).left) := by
    rw [Turn.prevCorner]
    exact locked_left ha.1.2 (by simp)
  rcases choose g.dst g.dir hg with h | ⟨k,hs,hb,hw⟩
  · rw [lastCorner] at h
    have hrev := (Turn.back g).1
    refine ⟨U, g.rev, rfl, beforeTrack ht (by simp [line,hrev]), ?_, .inr ⟨[g], rfl, by simp⟩⟩
    have hopt := ha.2.1
    rw [costTail, toll, if_pos h] at hopt
    have hle := height_le (m := m) (D := D) (P := U) (A := A)
      ⟨ha.1.1, lockBefore ha.1.2⟩
    omega
  · let e : Edge := ⟨g.dst,k⟩
    have hlock : locked A N (U ++ [g] ++ [e]) := lockNext ha.1.2 hs
    have he : whiteEast e := exposedEast (ht.place g (by simp)).1.2 hw
    have hu : -(m : ℤ) < e.dst.2 ∧ -(m : ℤ) ≤ e.right.2 := by
      change -(m : ℤ) + 2 ≤ e.src.2 at hy
      have hh := stepY e
      omega
    change ¬ black A e.right at hw
    by_cases h : e.dst ∈ (U ++ [g]).map Edge.src
    · obtain ⟨f,hf,hf'⟩ := List.mem_map.mp h
      obtain ⟨Q,L,heq⟩ := List.mem_iff_append.mp hf
      let R := f :: L
      change U ++ [g] = Q ++ R at heq
      rw [heq] at ht ha hlock
      obtain ⟨x,h1,h2⟩ := splitLine ht.walk
      have hx : x = e.dst := ((show f.src = x from (line.eq_2 .. ▸ h2).1).symm.trans hf')
      subst x
      have hq : Q ≠ [] := by
        intro hn
        subst Q
        rw [line] at h1
        have heq' := congrArg Prod.snd h1
        simp only [root] at heq'
        omega
      refine ⟨Q,e,rfl,beforeTrack ht h2,?_,.inr ⟨R,heq,by simp [R]⟩⟩
      rw [heq]
      exact closeDrop ht h1 h2 hq ha hlock hw he hu.1.le
    · have ht' : Track m (U ++ [g]) e.src := ht
      have hn : e ∉ U ++ [g] := by
        intro hmem
        exact (List.nodup_append.mp ht'.nodup).2.2 _ (List.mem_map_of_mem hmem) _
          (List.mem_singleton_self _) rfl
      have hd := (List.nodup_append.mp ht'.nodup).1.of_map Edge.src
      refine ⟨_, e, rfl, nextTrack ht' h hy he ⟨ha.1.1,hlock⟩, ?_,
        .inl ⟨rfl, free_right ha hn hd hb hw hu.2, le_of_not_gt (fun h => hw (.inl h))⟩⟩
      exact (height_le (m := m) (D := D) ⟨ha.1.1,hlock⟩).trans (by
        rw [costTail, toll, if_neg hw, ha.2.1]
        omega)

end Hop

theorem advance {m : ℕ} {D : Damage} {P : Path} {v : Pt} {r : ℤ}
    (ht : Track m P v) (hy : -(m : ℤ) + 2 ≤ v.2) (hr : level m D P r) (hs : 0 ≤ r) :
    ∃ Q : Path, ∃ w : Pt, Track m Q w ∧ level m D Q (r - 1) ∧
      height m D Q ≤ height m D P - 1 ∧ Q.length ≤ P.length + 1 ∧
      v.2 - 1 ≤ w.2 ∧
      ((∃ e : Edge, Q = P ++ [e] ∧ e.src = v ∧ e.dst = w ∧ ¬ D.closed e.right ∧ 0 ≤ e.right.1) ∨
        (r > 0 ∧ ∃ e : Edge, e.src = v ∧ e.dst = w)) := by
  obtain ⟨Q,e,hsrc,ht',hd,hq⟩ := Hop.raw (D := D) ht hy
  refine ⟨Q, e.dst, ht', ?_, hd, ?_, by rw [← hsrc]; exact (Hop.stepY e).1, ?_⟩
  · intro U V he hv
    have hp : U <+: P := by
      rcases hq with ⟨he',_⟩|⟨R, he',_⟩
      · have heq : U ++ V = P ++ [e] := he.symm.trans he'
        rcases List.append_eq_append_iff.mp heq with ⟨L,h1,_⟩|⟨L,h1,h2⟩
        · exact ⟨L,h1.symm⟩
        · have h := congrArg List.length h2
          simp only [List.length_singleton, List.length_append] at h
          have : L = [] := by
            rw [← List.length_eq_zero_iff]
            have : 0 < V.length := List.length_pos_iff.mpr hv
            omega
          simp [this] at h1
          exact h1 ▸ List.prefix_refl _
      · exact List.IsPrefix.trans ⟨V,he.symm⟩ ⟨R,he'.symm⟩
    obtain ⟨R,hR⟩ := hp
    by_cases h : R = []
    · rw [h,List.append_nil] at hR
      rw [hR]
      omega
    · have hh := hr U R hR.symm h
      omega
  · rcases hq with ⟨rfl,_⟩|⟨R,hR,_⟩
    · simp
    · rw [hR,List.length_append]
      omega
  · rcases hq with ⟨h,hf⟩|⟨R,hR,hn⟩
    · exact .inl ⟨e,h,hsrc,rfl,hf⟩
    · have hh := hr Q R hR hn
      exact .inr ⟨by omega, e,hsrc,rfl⟩

namespace Pad

def step (m : ℕ) : Edge := ⟨root (m + 1), N⟩

theorem fits (m : ℕ) (P : Path) (A : Board) :
    feasible (step m :: P) A ↔ feasible P A := by
  simp [feasible, locked, step, root, sweep, Edge.left, Dir.ccw, black]

theorem price (m : ℕ) (D : Damage) (A : Board) (P : Path) :
    cost (m + 1) D (step m :: P) A = cost m D P A - 1 := by
  let F (k : ℕ) := A.filter fun p => p.1 = 0 ∧ p.2 < -(k : ℤ)
  have hb : toll A (step m) = if root (m + 1) ∈ A then 1 else -1 := by
    simp [toll, step, Edge.right, black, root]
  have hc : tailCost m A = tailCost (m+1) A + toll A (step m) + 1 := by
    rw [hb]
    change 2 * ((F m).card : ℤ) =
      2 * ((F (m+1)).card : ℤ) + (if root (m+1) ∈ A then 1 else -1) + 1
    by_cases hx : root (m+1) ∈ A
    · have he : F m = insert (root (m+1)) (F (m+1)) := by
        ext ⟨i,j⟩
        simp only [F, Finset.mem_filter, Finset.mem_insert, root, Prod.mk.injEq]
        constructor
        · rintro ⟨ha, hi, hj⟩
          by_cases h : j = -((m+1 : ℕ) : ℤ)
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨ha, hi, by omega⟩
        · rintro (⟨rfl,rfl⟩ | ⟨ha, hi, hj⟩)
          · exact ⟨hx, rfl, by omega⟩
          · exact ⟨ha, hi, by omega⟩
      have hn : root (m+1) ∉ F (m+1) := by simp [root, F]
      rw [he, Finset.card_insert_of_notMem hn, if_pos hx]
      omega
    · have he : F m = F (m+1) := by
        ext ⟨i,j⟩
        simp only [F, Finset.mem_filter]
        constructor
        · rintro ⟨ha, hi, hj⟩
          have hn : j ≠ -((m+1 : ℕ) : ℤ) := by
            rintro rfl
            exact hx (by rw [hi] at ha; exact ha)
          exact ⟨ha, hi, by omega⟩
        · rintro ⟨ha, hi, hj⟩
          exact ⟨ha, hi, by omega⟩
      rw [he, if_neg hx]
      omega
  simp only [cost, bill, List.map_cons, List.sum_cons]
  omega

theorem lower (m : ℕ) (D : Damage) : -2 * (D.card : ℤ) ≤ height m D [] := by
  have h : feasible [] ∅ := by simp [feasible, east, locked]
  obtain ⟨A, _, he, _⟩ := optimum_exists (m := m) (D := D) h
  have hp : 0 ≤ per A := by
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> decide
  have ht : 0 ≤ tailCost m A := by unfold tailCost; positivity
  have hc := D.le A
  rw [← he]
  simp only [cost, bill, List.map_nil, List.sum_nil]
  omega

theorem drop (m : ℕ) (D : Damage) {P : Path} (h : ∃ A, feasible P A) :
    height (m + 1) D (step m :: P) = height m D P - 1 := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨B, hb, he, _⟩ := optimum_exists (m := m) (D := D) ha
  obtain ⟨C, hc, hf, _⟩ :=
    optimum_exists (m := m+1) (D := D) ((fits m P A).mpr ha)
  have h1 := height_le (m := m+1) (D := D) ((fits m P B).mpr hb)
  have h2 := height_le (m := m) (D := D) ((fits m P C).mp hc)
  rw [price] at hf h1
  omega

theorem attack (m : ℕ) (D F : Damage) (hg : Grows D F) {P : Path} (h : ∃ A, feasible P A) :
    height m D P - 2 ≤ height m F P ∧
    height m F P ≤ height m D P := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨B, hb, he, _⟩ := optimum_exists (m := m) (D := D) ha
  obtain ⟨C, hc, hf, _⟩ := optimum_exists (m := m) (D := F) ha
  have h1 := height_le (m := m) (D := F) hb
  have h2 := height_le (m := m) (D := D) hc
  have hb' := hg.2 B
  have hc' := hg.2 C
  unfold cost at he hf h1 h2
  omega

theorem earlier {P Q R : Path} (h : ∃ A, feasible P A) (he : P = Q ++ R) :
    ∃ A, feasible Q A := by
  subst P
  obtain ⟨A, ha, hl⟩ := h
  refine ⟨A, ha, ?_⟩
  suffices hs : ∀ d, locked A d (Q ++ R) → locked A d Q from hs N hl
  clear hl
  induction Q with
  | nil => simp [locked]
  | cons e Q ih =>
    intro d hp
    rw [List.cons_append, locked] at hp
    rw [locked]
    exact ⟨hp.1, ih _ hp.2⟩

theorem extend {m : ℕ} {D : Damage} {P : Path} {v : Pt} (ht : Track m P v)
    (hv : -(m : ℤ) ≤ v.2) (hl : level m D P 1)
    (hu : height m D P ≤ -2 * (D.card : ℤ)) :
    Track (m+1) (step m :: P) v ∧ level (m+1) D (step m :: P) 1 := by
  have hw : (step m).dst = root m := by simp [step, Edge.dst, root]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [line, hw]
      exact ⟨rfl, ht.walk⟩
    · rw [simple, List.map_cons, List.cons_append, List.nodup_cons]
      refine ⟨?_, ht.nodup⟩
      intro hm
      rcases List.mem_append.mp hm with h | h
      · obtain ⟨e, he, h⟩ := List.mem_map.mp h
        have ht' := (ht.place e he).2.1
        have hy : e.src.2 = -((m+1 : ℕ) : ℤ) := congrArg Prod.snd h
        omega
      · have hy : -((m+1 : ℕ) : ℤ) = v.2 :=
          congrArg Prod.snd (List.mem_singleton.mp h)
        omega
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [whiteEast, hw]
        simp [step, root]
      · obtain ⟨he₁,he₂,he₃⟩ := ht.place _ he
        exact ⟨he₁, by omega, by omega⟩
    · obtain ⟨A, ha⟩ := ht.ok
      exact ⟨A, (fits m P A).mpr ha⟩
  · intro Q R he hr
    rw [drop m D ht.ok]
    cases Q with
    | nil =>
      have h := lower (m+1) D
      omega
    | cons f Q =>
      rw [List.cons_append, List.cons.injEq] at he
      rw [← he.1, drop m D (earlier ht.ok he.2)]
      have h := hl Q R he.2 hr
      omega

theorem initial (m : ℕ) :
    ∃ P : Path, Track m P (0,0) ∧ P.length = m ∧ level m emptyDamage P 1 ∧
      height m emptyDamage P ≤ -(m : ℤ) := by
  induction m with
  | zero =>
    have h : feasible [] ∅ := by simp [feasible, east, locked]
    refine ⟨[], ⟨?_, ?_, ?_, ⟨∅, h⟩⟩, rfl, ?_, ?_⟩
    · simp [line, root]
    · simp [simple]
    · simp
    · intro Q R he hr
      simp [hr] at he
    · refine (height_le h).trans ?_
      simp [cost, per, tailCost, bill, emptyDamage]
  | succ m ih =>
    obtain ⟨P, ht, he, hl, hu⟩ := ih
    obtain ⟨ht', hl'⟩ := extend ht (by simp) hl (by rw [show emptyDamage.card = 0 from rfl]; omega)
    refine ⟨step m :: P, ht', by simp [he], hl', ?_⟩
    rw [drop m emptyDamage ht.ok]
    omega

end Pad

theorem opening : before emptyDamage (0,0) := by
  obtain ⟨P, ht, he, hl, hu⟩ := Pad.initial (base emptyDamage.card)
  refine ⟨by simp [emptyDamage], by simp [emptyDamage], P, (0,0), ht, by simp [touch], by omega, hl, ?_⟩
  simp only [emptyDamage, Nat.cast_zero] at hu ⊢
  omega

theorem pad {D F : Damage} {p : Pt} (h : afterMove D p) (hg : Grows D F) (hne : ¬ F.closed p) :
    before F p := by
  obtain ⟨hp, hy, P, v, ht, hv, hn, hl, hu, _⟩ := h
  let m := base D.card
  change Track m P v at ht
  change level m D P (-1) at hl
  have hm : m = 2 * D.card + 10 := rfl
  have hm' : base (D.card+1) = m+1+1 := by unfold base; omega
  have hcard := hg.1
  have hu' := (Pad.attack m D F hg ht.ok).2.trans hu
  have hl' : level m F P 1 := by
    intro Q R he hr
    have h1 := hl Q R he hr
    have h2 := (Pad.attack m D F hg (Pad.earlier ht.ok he)).1
    have h3 := (Pad.attack m D F hg ht.ok).2
    omega
  have hv' : -(m : ℤ) ≤ v.2 := by have := hv.2.2.1; omega
  obtain ⟨ht₁,hl₁⟩ := Pad.extend ht hv' hl' (by omega)
  have hu₁ := Pad.drop m F ht.ok
  obtain ⟨ht₂,hl₂⟩ := Pad.extend ht₁ (by omega) hl₁ (by omega)
  have hu₂ := Pad.drop (m+1) F ht₁.ok
  unfold before
  dsimp only
  rw [hcard, hm']
  refine ⟨hne, by omega, _, _, ht₂, hv, ?_, hl₂, ?_⟩
  · simp only [List.length_cons]
    omega
  · omega
namespace Escape

open Finset

def around (p v : Pt) : Prop :=
  p.1 - 1 ≤ v.1 ∧ v.1 ≤ p.1 + 2 ∧ p.2 - 1 ≤ v.2 ∧ v.2 ≤ p.2 + 2

def corners (p : Pt) : Board :=
  Icc p.1 (p.1 + 1) ×ˢ Icc p.2 (p.2 + 1)

/-- Count the tip as visited. Any return to the same cell uses a new corner. -/
def unused (p : Pt) (P : Path) (v : Pt) : Board :=
  corners p \ (P.map Edge.src ++ [v]).toFinset

theorem unused_le (p : Pt) (P : Path) (v : Pt) : (unused p P v).card ≤ 4 := by
  have h : (corners p).card = 4 := by
    simp [corners, Int.card_Icc]
    rw [show (p.1 + 1 + 1 - p.1).toNat = 2 by omega,
      show (p.2 + 1 + 1 - p.2).toNat = 2 by omega]
  exact (card_le_card (sdiff_subset : unused p P v ⊆ corners p)).trans_eq h

theorem unused_lt {p v w : Pt} {P Q : Path} {e : Edge} (hQ : Q = P ++ [e])
    (he : e.src = v) (ht : touch p w) (hn : simple Q w) :
    (unused p Q w).card < (unused p P v).card := by
  have hmap : Q.map Edge.src = P.map Edge.src ++ [v] := by simp [hQ, he]
  have hw : w ∉ Q.map Edge.src := fun h => List.disjoint_of_nodup_append hn h (by simp)
  have hwc : w ∈ corners p := mem_product.mpr
    ⟨mem_Icc.mpr ⟨ht.1, ht.2.1⟩, mem_Icc.mpr ht.2.2⟩
  unfold unused
  rw [← hmap]
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hc, hnot⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hc, fun hm => hnot ?_⟩
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hm))
  · intro hs
    have hx := hs (mem_sdiff.mpr ⟨hwc, mt List.mem_toFinset.mp hw⟩)
    exact (mem_sdiff.mp hx).2 (by simp)

theorem right_touch (e : Edge) : touch e.right e.src ∧ touch e.right e.dst := by
  rcases e with ⟨v, d⟩
  cases d <;> simp [touch, Edge.right, Edge.dst]

theorem near_step {p v w : Pt} {e : Edge} (h : touch p v) (hs : e.src = v)
    (hd : e.dst = w) : around p w := by
  subst v
  subst w
  rcases e with ⟨u, d⟩
  cases d <;> simp only [touch, around, Edge.dst] at h ⊢ <;> omega

/-- From the end of the first step, each further step is an extension. If it
lands on the same cell again, the count of unused corners strictly falls. -/
theorem finish {D : Damage} {p : Pt} (hy : -2 * (D.card : ℤ) ≤ p.2)
    (n : ℕ) {P : Path} {v : Pt} (ht : Track (base D.card) P v) (ha : around p v)
    (hz : level (base D.card) D P 0)
    (hh : height (base D.card) D P ≤ -(base D.card : ℤ) - 2 * (D.card : ℤ) - 1)
    (hc : (unused p P v).card ≤ n)
    (hl : P.length + n + 1 ≤ base D.card + 6 * (D.card + 1)) :
    ∃ q, q ≠ p ∧ near p q ∧ afterMove D q := by
  induction n using Nat.strong_induction_on generalizing P v with
  | _ n ih =>
    have hv : -(base D.card : ℤ) + 2 ≤ v.2 := by
      unfold around at ha
      unfold base
      omega
    obtain ⟨Q, w, ht', hz', hh', hl', _, hstep⟩ := advance ht hv hz le_rfl
    obtain ⟨e, he, hsrc, hdst, hfree⟩ := hstep.resolve_right (fun h => lt_irrefl _ h.1)
    have htw : touch e.right w := hdst ▸ (right_touch e).2
    by_cases hp : e.right = p
    · rw [hp] at htw
      have hd := unused_lt he hsrc htw ht'.nodup
      refine ih (unused p Q w).card (by omega) ht' ?_ ?_ (by omega) le_rfl (by omega)
      · unfold touch at htw
        unfold around
        omega
      · intro X Y hXY hY
        have := hz' X Y hXY hY
        omega
    · have htq : touch e.right v := hsrc ▸ (right_touch e).1
      have hnear : near p e.right := by
        unfold near
        unfold around at ha
        unfold touch at htq
        omega
      refine ⟨e.right, hp, hnear, hfree.1, ?_, Q, w, ht', htw, by omega, hz', by omega, hfree.2⟩
      unfold near at hnear
      omega

end Escape

theorem escape {D : Damage} {p : Pt} (h : before D p) : ∃ q, q ≠ p ∧ near p q ∧ afterMove D q := by
  obtain ⟨_, hy, P, v, ht, hp, hl, hr, hh⟩ := h
  have hv : -(base D.card : ℤ) + 2 ≤ v.2 := by
    unfold touch at hp
    unfold base
    omega
  obtain ⟨Q, w, ht', hr', hh', hl', _, hstep⟩ := advance ht hv hr (by decide)
  have he : ∃ e : Edge, e.src = v ∧ e.dst = w := by
    rcases hstep with ⟨e, _, hsrc, hdst, _⟩ | ⟨_, h⟩
    · exact ⟨e, hsrc, hdst⟩
    · exact h
  obtain ⟨e, hes, hed⟩ := he
  exact Escape.finish hy 4 ht' (Escape.near_step hp hes hed) hr' (by omega)
    (Escape.unused_le _ _ _) (by omega)
open Finset in
/-- Credit only whole units of mass, rounding after summing over the cut. -/
noncomputable def damageOf {d k : ℕ} (P : Packing d k) (hpos : 0 < volume d k)
    (t : ℕ) (D : Finset (Site d)) (hle : D.card ≤ t * volume d k) : Damage where
  card := t
  reward A := (D ∩ A.biUnion P.block).card / volume d k
  closed x := P.block x ⊆ D
  le A := (Nat.div_le_div_right ((card_le_card inter_subset_left).trans hle)).trans_eq
    (Nat.mul_div_cancel _ hpos)
  mono _ _ h := Nat.div_le_div_right (card_le_card (inter_subset_inter_left
    (biUnion_subset_biUnion_of_subset_left P.block h)))
  gain p hp A ha := by
    have hd : Disjoint (D ∩ A.biUnion P.block) (P.block p) :=
      Disjoint.mono_left inter_subset_right ((disjoint_biUnion_left _ _ _).mpr
        (fun x hx => P.apart x p (by rintro rfl; contradiction)))
    rw [biUnion_insert, inter_union_distrib_left, inter_eq_right.mpr hp, union_comm,
      card_union_of_disjoint hd, P.size, Nat.add_div_right _ hpos]

open Finset in
theorem damageGrows {d k : ℕ} (P : Packing d k) (hpos : 0 < volume d k)
    {t : ℕ} {D E : Finset (Site d)} (hle : D.card ≤ t * volume d k)
    (hle' : E.card ≤ (t+1) * volume d k) (hs : D ⊆ E)
    (he : E.card ≤ D.card + volume d k) :
    Grows (damageOf P hpos t D hle) (damageOf P hpos (t+1) E hle') := by
  refine ⟨rfl, fun A => ?_⟩
  let B := A.biUnion P.block
  have h : D ∩ B ⊆ E ∩ B := inter_subset_inter_right hs
  have hs' : (E ∩ B) \ (D ∩ B) ⊆ E \ D := by
    intro x hx
    simp only [mem_sdiff, mem_inter] at hx ⊢
    exact ⟨hx.1.1, fun hd => hx.2 ⟨hd, hx.1.2⟩⟩
  have hc := card_le_card hs'
  rw [card_sdiff_of_subset h, card_sdiff_of_subset hs] at hc
  have hu : (E ∩ B).card ≤ (D ∩ B).card + volume d k := by omega
  exact ⟨Nat.div_le_div_right (card_le_card h),
    (Nat.div_le_div_right hu).trans_eq (Nat.add_div_right _ hpos)⟩

theorem damageInitial {d k : ℕ} (P : Packing d k) (hpos : 0 < volume d k) :
    damageOf P hpos 0 ∅ (by simp) = emptyDamage := by
  have h : ∀ p, P.block p ≠ ∅ := fun p => Finset.card_pos.mp
    ((P.size p).symm ▸ hpos : 0 < (P.block p).card) |>.ne_empty
  simp [damageOf, emptyDamage, h]
namespace Pack

open Finset

def band (k : ℕ) (x : ℤ) := Ico ((span k : ℤ)*x) ((span k : ℤ)*x + span k)

def cells (d k : ℕ) (x : Pt) : Finset (Site d) :=
  (band k x.1 ×ˢ band k x.2) ×ˢ Fintype.piFinset (fun _ : Fin d => Icc (0:ℤ) k)

theorem same {k : ℕ} {x y a : ℤ} (hx : a ∈ band k x) (hy : a ∈ band k y) : x = y := by
  rw [band, mem_Ico] at hx hy
  have aux {b c : ℤ} (hs : (span k : ℤ)*b ≤ a) (ht : a < (span k : ℤ)*c + span k) :
      b ≤ c := by
    by_contra hn
    have h := mul_le_mul_of_nonneg_left (show c + 1 ≤ b by omega) (Int.natCast_nonneg (span k))
    rw [mul_add, mul_one] at h
    omega
  exact le_antisymm (aux hx.1 hy.2) (aux hy.1 hx.2)

theorem separate {d k : ℕ} {x y : Pt} (h : x ≠ y) :
    Disjoint (cells d k x) (cells d k y) := by
  apply disjoint_left.mpr
  intro p hx hy
  simp only [cells, mem_product] at hx hy
  exact h (Prod.ext (same hx.1.1 hy.1.1) (same hx.1.2 hy.1.2))

theorem close {k : ℕ} {x y a b : ℤ} (h1 : x - 2 ≤ y) (h2 : y ≤ x + 2)
    (ha : a ∈ band k x) (hb : b ∈ band k y) : |b-a| ≤ (k : ℤ) := by
  rw [band, mem_Ico] at ha hb
  have h₁ := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg (span k))
  have h₂ := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg (span k))
  rw [mul_sub, mul_two] at h₁
  rw [mul_add, mul_two] at h₂
  have hs : 3 * span k ≤ k + 1 := by unfold span; omega
  rw [abs_le]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108713.lean#L26-L30 (via LTS Wiki)
private lemma card_box {n : ℕ} (K : ℕ) (x : Fin n → ℤ) :
    (Fintype.piFinset (fun i : Fin n => Icc (x i - K) (x i + K))).card = (2 * K + 1) ^ n := by
  rw [Fintype.card_piFinset]
  have h (i : Fin n) : (Icc (x i - K) (x i + K)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  simp [h]

end Pack

theorem buildPack (d k : ℕ) (hk : 2 ≤ k) : Nonempty (Packing d k) := by
  refine ⟨⟨Pack.cells d k, ?_, ?_, fun x y h => Pack.separate h, ?_⟩⟩
  · have hs : 0 < span k := by unfold span; omega
    simp [Pack.cells, Pack.band, Fintype.mem_piFinset, hs]
  · intro x
    have hb (a : ℤ) : (Pack.band k a).card = span k := by
      rw [Pack.band, Int.card_Ico]
      omega
    rw [Pack.cells, Finset.card_product, Finset.card_product, hb, hb,
      Fintype.card_piFinset_const]
    have hs : (Finset.Icc (0 : ℤ) k).card = k+1 := by rw [Int.card_Icc]; omega
    rw [hs, volume, sq]
  · intro x y hxy h p hp q hq
    have hne : p ≠ q := by
      rintro rfl
      exact Finset.disjoint_left.mp (Pack.separate hxy) hq hp
    simp only [Pack.cells, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hp hq
    refine ⟨hne, Pack.close h.1 h.2.1 hp.1.1 hq.1.1,
      Pack.close h.2.2.1 h.2.2.2 hp.1.2 hq.1.2, fun i => ?_⟩
    have h₁ := hp.2 i
    have h₂ := hq.2 i
    rw [abs_le]
    omega

theorem surround {d : ℕ} (k : ℕ) (p : Site d) :
    ∃ B : Finset (Site d), B.card + 1 = (2*k+1)^(d+2) ∧ p ∉ B ∧
      ∀ q, localMove k p q → q ∈ B := by
  let I (x : ℤ) := Finset.Icc (x-k) (x+k)
  let C : Finset (Site d) := (I p.1.1 ×ˢ I p.1.2) ×ˢ Fintype.piFinset (fun i => I (p.2 i))
  have hi (x : ℤ) : (I x).card = 2*k+1 := by unfold I; rw [Int.card_Icc]; omega
  have hc : p ∈ C := by
    simp only [C, Finset.mem_product, I, Finset.mem_Icc, Fintype.mem_piFinset]
    exact ⟨⟨by omega, by omega⟩, fun i => by omega⟩
  refine ⟨C.erase p, ?_, by simp, ?_⟩
  · rw [Finset.card_erase_add_one hc]
    unfold C
    rw [Finset.card_product, Finset.card_product, hi, hi, Pack.card_box k p.2,
      pow_add, sq, mul_comm]
  · rintro q ⟨hn, ha, hb, h⟩
    apply Finset.mem_erase.mpr
    refine ⟨hn.symm, ?_⟩
    simp only [C, Finset.mem_product, I, Finset.mem_Icc, Fintype.mem_piFinset]
    rw [abs_le] at ha hb
    exact ⟨⟨by omega, by omega⟩, fun i => by have := abs_le.mp (h i); omega⟩
theorem safePacking {d k b : ℕ} (P : Packing d k) (hv : 0 < volume d k)
    (hb : b ≤ volume d k) : AngelWins d k b := by
  let W (D : Finset (Site d)) (p : Site d) : Prop :=
    p ∉ D ∧ ∃ (t : ℕ) (ht : D.card ≤ t * volume d k) (x : Pt),
      p ∈ P.block x ∧ before (damageOf P hv t D ht) x
  refine ⟨W, ?_, ?_⟩
  · refine ⟨by simp, 0, by simp, 0, P.origin, ?_⟩
    rw [damageInitial]
    exact opening
  · rintro D p ⟨hp,t,ht,x,hpx,hx⟩
    obtain ⟨y,hy,hn,ha⟩ := escape hx
    have hfree : ¬ P.block y ⊆ D := ha.1
    obtain ⟨q,hq,hqD⟩ := Finset.not_subset.mp hfree
    refine ⟨hp,q,P.jump x y hy hn p hpx q hq,hqD,?_⟩
    intro E hs he hqe
    have hE : E.card ≤ (t+1) * volume d k := by rw [Nat.succ_mul]; omega
    refine ⟨hqe,t+1,hE,y,hq,?_⟩
    refine pad ha (damageGrows P hv ht hE hs (by omega)) ?_
    exact fun hc => hqe (hc hq)

theorem safeVolume (d k b : ℕ) (hk : 2 ≤ k) (hb : b ≤ volume d k) :
    AngelWins d k b := by
  have hs : 0 < span k := by unfold span; omega
  exact safePacking (buildPack d k hk).some (by unfold volume; positivity) hb

theorem smother (d k b : ℕ) (hb : (2*k+1)^(d+2) ≤ b+1) :
    ¬ AngelWins d k b := by
  rintro ⟨W, hw, h⟩
  obtain ⟨_,q,_,_,hq⟩ := h _ _ hw
  obtain ⟨B,hsize,hn,hb'⟩ := surround k q
  have hq' := hq B (Finset.empty_subset _) (by rw [Finset.card_empty]; omega) hn
  obtain ⟨_,r,hr,hnr,_⟩ := h B q hq'
  exact hnr (hb' r hr)

theorem largeScale (d k b : ℕ) (hd : 1 ≤ d) (hb : 0 < b) (hk : 3*b ≤ k) :
    AngelWins d k (b*k) := by
  apply safeVolume d k (b*k) (by omega)
  have hs : b ≤ span k := by unfold span; omega
  have hs' : b ≤ (span k)^2 := hs.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have ht : k ≤ (k+1)^d := (Nat.le_succ k).trans (Nat.le_self_pow (by omega : d ≠ 0) _)
  exact Nat.mul_le_mul hs' ht

end
end OMA.S_mo_245125

open OMA.S_mo_245125

theorem OMA.solution : type_of% @OMA.S_mo_245125.main := by
  refine ⟨safeVolume, smother, ?_, safeVolume _ _ _ (by decide) (by decide),
    smother _ _ _ (by decide), safeVolume _ _ _ (by decide) (by decide)⟩
  intro d b hd hb ht
  exact ⟨smother d 1 b ht, fun k hk => largeScale d k b hd hb hk⟩
