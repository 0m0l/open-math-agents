import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Two involutory colour-pair relations force C32. This proves the selected H2 only. -/

namespace CoxeterWords
open SimpleGraph
abbrev Letter := Fin 3
abbrev Word := List Letter

def eval {Γ : Type*} [Group Γ] (g : Letter → Γ) (w : Word) : Γ :=
  (w.map g).prod

@[simp] theorem eval_nil {Γ : Type*} [Group Γ] (g : Letter → Γ) : eval g [] = 1 := rfl
@[simp] theorem eval_cons {Γ : Type*} [Group Γ] (g : Letter → Γ) (a : Letter) (w : Word) :
    eval g (a :: w) = g a * eval g w := rfl
@[simp] theorem eval_append {Γ : Type*} [Group Γ] (g : Letter → Γ) (u v : Word) :
    eval g (u ++ v) = eval g u * eval g v := by simp [eval]

def free : Word → Word
  | [] => []
  | a :: w => match free w with
    | [] => [a]
    | b :: t => if a = b then t else a :: b :: t

lemma eval_free {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (w : Word) : eval g (free w) = eval g w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change eval g (free (a :: w)) = g a * eval g w
    rw [← ih]
    cases h : free w with
    | nil => simp [free, h]
    | cons b t =>
      by_cases hab : a = b
      · subst b; simp [free, h, ← mul_assoc, hinv]
      · simp [free, h, hab]

lemma eval_reverse {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (w : Word) : eval g w.reverse = (eval g w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.reverse_cons, eval_append, ih, eval_cons, eval_nil, mul_one, mul_inv_rev]
    have ha : (g a)⁻¹ = g a := by exact inv_eq_of_mul_eq_one_right (hinv a)
    rw [ha]

lemma eval_rotate_one {Γ : Type*} [Group Γ] (g : Letter → Γ) (w : Word)
    (hw : eval g w = 1) (n : Nat) : eval g (w.rotate n) = 1 := by
  rw [List.rotate_eq_drop_append_take_mod]
  have he := congrArg (eval g) (List.take_append_drop (n % w.length) w)
  rw [eval_append] at he
  have hmul : eval g (w.take (n % w.length)) * eval g (w.drop (n % w.length)) = 1 := he.trans hw
  simpa only [eval_append] using mul_eq_one_comm.mp hmul

lemma eval_rotate_iff {Γ : Type*} [Group Γ] (g : Letter → Γ) (w : Word) (n : Nat) :
    eval g (w.rotate n) = 1 ↔ eval g w = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, eval_append]
  have he := congrArg (eval g) (List.take_append_drop (n % w.length) w)
  rw [eval_append] at he
  rw [← he]
  exact mul_eq_one_comm


end CoxeterWords


namespace CoxeterWords
open SimpleGraph

def between (w : Word) (i j : Nat) : Word := (w.drop i).take (j - i)

lemma take_between (w : Word) {i j : Nat} (hij : i ≤ j) :
    w.take i ++ between w i j = w.take j := by
  simpa only [between, Nat.add_sub_of_le hij] using
    (List.take_add (l := w) (i := i) (j := j - i)).symm

lemma between_length (w : Word) {i j : Nat} (hij : i ≤ j) (hj : j ≤ w.length) :
    (between w i j).length = j - i := by
  simp only [between, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

lemma eval_between_of_prefix_eq {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) {i j : Nat} (hij : i ≤ j)
    (heq : eval g (w.take i) = eval g (w.take j)) :
    eval g (between w i j) = 1 := by
  have he := congrArg (eval g) (take_between w hij)
  rw [eval_append, ← heq] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

lemma eval_complement_of_prefix_eq {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (hw : eval g w = 1) (i j : Nat)
    (heq : eval g (w.take i) = eval g (w.take j)) :
    eval g (w.drop j ++ w.take i) = 1 := by
  have he := congrArg (eval g) (List.take_append_drop j w)
  rw [eval_append] at he
  rw [eval_append, heq]
  exact mul_eq_one_comm.mp (he.trans hw)

lemma eval_take_succ {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (i : Nat) (hi : i < w.length) :
    eval g (w.take (i + 1)) = eval g (w.take i) * g w[i] := by
  have he := congrArg (eval g) (List.take_append_getElem hi)
  simpa only [eval_append, eval_cons, eval_nil, mul_one] using he.symm

/-- A closed word with distinct proper prefixes gives a cycle copy in any graph
whose edges include the generator steps. The word has at least two letters. -/
theorem cycle_copy_of_prefixes {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (n : Nat) (hlen : w.length = n + 2) (hw : eval g w = 1)
    (hinj : Function.Injective (fun i : Fin (n + 2) => eval g (w.take i.val)))
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    cycleGraph (n + 2) ⊑ G := by
  let f : Fin (n + 2) → Γ := fun i => eval g (w.take i.val)
  have hadj : ∀ i : Fin (n + 2), G.Adj (f i) (f (i + 1)) := by
    intro i
    have hi : i.val < w.length := hlen.symm ▸ i.isLt
    have he := eval_take_succ g w i.val hi
    have hnext : eval g (w.take (i + 1).val) = eval g (w.take i.val) * g w[i.val] := by
      by_cases hsmall : i.val + 1 < n + 2
      · rw [Fin.val_add_one_of_lt' hsmall]
        exact he
      · have hlast : i.val + 1 = n + 2 := by omega
        have hzero : (i + 1).val = 0 := by
          rw [Fin.val_add, Fin.val_one, hlast, Nat.mod_self]
        rw [hzero, List.take_zero, eval_nil]
        have hlast' : i.val + 1 = w.length := hlast.trans hlen.symm
        rw [hlast', List.take_length, hw] at he
        exact he
    dsimp [f]
    rw [hnext]
    exact hstep _ _
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := hinj
  }⟩
  intro i j hij
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

end CoxeterWords


/-! A verified C32 word built from three dodecagons in a chain.
Only the ab and bc sixth-power relations are used. -/
namespace DodecagonWords
open SimpleGraph CoxeterWords

abbrev Letter := Fin 3
abbrev Word := List Letter

def relator (i : Fin 4) : Word :=
  if i = 0 then [0,1,0,1,0,1,0,1,0,1,0,1]
  else if i = 1 then [1,0,1,0,1,0,1,0,1,0,1,0]
  else if i = 2 then [1,2,1,2,1,2,1,2,1,2,1,2]
  else [2,1,2,1,2,1,2,1,2,1,2,1]

inductive Op where
  | rotate (n : Nat)
  | reduce
  | insert (pos : Nat) (idx : Fin 4)
  deriving DecidableEq

def step (w : Word) : Op → Word
  | .rotate n => w.rotate n
  | .reduce => CoxeterWords.free w
  | .insert n i => w.take n ++ relator i ++ w.drop n

def run : List Op → Word → Word
  | [], w => w
  | op :: ops, w => run ops (step w op)

lemma step_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (w : Word) (op : Op) : eval g (step w op) = 1 ↔ eval g w = 1 := by
  cases op with
  | rotate n => exact eval_rotate_iff g w n
  | reduce => rw [step, eval_free g hinv]
  | insert n i =>
    simp only [step, eval_append, hrel, mul_one]
    rw [← eval_append, List.take_append_drop]

lemma run_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (ops : List Op) (w : Word) : eval g (run ops w) = 1 ↔ eval g w = 1 := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih => exact (ih (step w op)).trans (step_sound g hinv hrel w op)

def Bad (w : Word) : Prop := 0 < w.length ∧ w.length ≤ 10 ∧ w.IsChain (· ≠ ·)
instance (w : Word) : Decidable (Bad w) := inferInstanceAs (Decidable (_ ∧ _))

-- BEGIN GENERATED

def boundary : Word := [0,1,0,1,0,1,0,1,0,1,0,2,0,1,0,1,0,1,0,1,0,1,0,2,1,2,1,2,1,2,1,2]
def certificates : List (List Op) := [
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 0, .reduce, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 0, .reduce, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 6, .insert 1 1, .reduce, .reduce],
  [.reduce, .rotate 4, .insert 3 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .rotate 2, .insert 5 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 7 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 7 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 5, .insert 1 1, .reduce, .reduce],
  [.reduce, .rotate 3, .insert 3 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .insert 5 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 6 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 6 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 4, .insert 1 1, .reduce, .reduce],
  [.reduce, .rotate 2, .insert 3 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 5 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 5 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 5 1, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 3, .insert 1 1, .reduce, .reduce],
  [.reduce, .rotate 1, .insert 3 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 4 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 4 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 4 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 2, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 3 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 3 1, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 3 1, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 2 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 1, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 2 1, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 2 1, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 2 1, .reduce, .reduce],
  [.reduce, .insert 2 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 0, .reduce, .reduce],
  [.reduce, .insert 0 0, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .insert 1 3, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .insert 1 3, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .insert 2 3, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 0, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .insert 3 3, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 1, .reduce, .reduce, .insert 4 3, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .rotate 1, .insert 3 3, .reduce, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .insert 4 3, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 1, .reduce, .reduce, .insert 4 3, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 5 2, .reduce, .reduce, .rotate 6, .insert 3 0, .reduce, .reduce],
  [.reduce, .insert 6 2, .reduce, .reduce, .insert 0 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 5 2, .reduce, .reduce, .rotate 6, .insert 3 0, .reduce, .reduce],
  [.reduce, .insert 5 2, .reduce, .reduce, .rotate 6, .insert 1 0, .reduce, .reduce],
  [.reduce, .insert 5 2, .reduce, .reduce, .rotate 4, .insert 3 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 3 2, .reduce, .reduce],
  [.reduce, .insert 4 2, .reduce, .reduce, .rotate 5, .insert 1 0, .reduce, .reduce],
  [.reduce, .insert 4 2, .reduce, .reduce, .rotate 3, .insert 3 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 3 2, .reduce, .reduce],
  [.reduce, .insert 3 2, .reduce, .reduce],
  [.reduce, .insert 3 2, .reduce, .reduce, .rotate 4, .insert 1 0, .reduce, .reduce],
  [.reduce, .insert 3 2, .reduce, .reduce, .rotate 2, .insert 3 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 1 2, .reduce, .reduce],
  [.reduce, .insert 2 2, .reduce, .reduce],
  [.reduce, .insert 2 2, .reduce, .reduce, .rotate 3, .insert 1 0, .reduce, .reduce],
  [.reduce, .insert 2 2, .reduce, .reduce, .rotate 1, .insert 3 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 1 2, .reduce, .reduce],
  [.reduce, .insert 1 2, .reduce, .reduce],
  [.reduce, .insert 1 2, .reduce, .reduce],
  [.reduce, .insert 1 2, .reduce, .reduce, .rotate 2, .insert 1 0, .reduce, .reduce],
  [.reduce, .insert 1 2, .reduce, .reduce, .insert 3 0, .reduce, .reduce, .rotate 1, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 2, .reduce, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce, .rotate 1, .insert 1 0, .reduce, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce, .insert 2 0, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 3, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 2, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 2, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 2, .reduce, .reduce, .rotate 1, .insert 3 0, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 0 2, .reduce, .reduce, .insert 4 0, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 0 2, .reduce, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce, .rotate 1, .insert 3 0, .reduce, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce, .insert 4 0, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce, .insert 0 2, .reduce, .reduce, .insert 4 0, .reduce, .reduce, .rotate 1, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 5 1, .reduce, .reduce, .rotate 6, .insert 3 3, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 5 1, .reduce, .reduce, .rotate 6, .insert 1 3, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 5 1, .reduce, .reduce, .rotate 6, .insert 3 3, .reduce, .reduce],
  [.reduce, .insert 5 1, .reduce, .reduce, .rotate 6, .insert 1 3, .reduce, .reduce],
  [.reduce, .insert 5 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 3 1, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 3 1, .reduce, .reduce],
  [.reduce, .insert 4 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 3 1, .reduce, .reduce],
  [.reduce, .insert 3 1, .reduce, .reduce],
  [.reduce, .insert 3 1, .reduce, .reduce],
  [.reduce, .insert 3 1, .reduce, .reduce],
  [.reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 2 1, .reduce, .reduce],
  [.reduce, .rotate 1, .reduce, .insert 1 1, .reduce, .reduce],
  [.reduce],
  [.reduce],
  [.reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce],
  [.reduce, .insert 1 1, .reduce, .reduce]
]
def closureCertificate : List Op := [.reduce, .insert 0 1, .reduce, .reduce, .insert 2 1, .reduce, .reduce, .insert 0 3, .reduce, .reduce]
-- END GENERATED

def segment (i : Fin 32) (k : Fin 8) : Word :=
  ((boundary ++ boundary).drop i.val).take (2 * (k.val + 1))

def certificate (i : Fin 32) (k : Fin 8) : List Op :=
  (certificates[i.val * 8 + k.val]?).getD []

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma all_certificates_checked : ∀ (i : Fin 32) (k : Fin 8),
    Bad (run (certificate i k) (segment i k)) := by decide

lemma closure_checked : run closureCertificate boundary = [] := by decide

lemma boundary_closes {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1) :
    eval g boundary = 1 := by
  apply (run_sound g hinv hrel closureCertificate boundary).mp
  rw [closure_checked, eval_nil]

lemma no_short_even_segment {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1) (i : Fin 32) (k : Fin 8) :
    eval g (segment i k) ≠ 1 := by
  intro hs
  exact hbad _ (all_certificates_checked i k)
    ((run_sound g hinv hrel _ _).mpr hs)

def forwardArc (i j : Fin 32) : Word := (boundary.drop i.val).take (j.val - i.val)
def complementArc (i j : Fin 32) : Word := boundary.drop j.val ++ boundary.take i.val

def shortK (i j : Fin 32) : Fin 8 :=
  ⟨((if j.val - i.val ≤ 16 then j.val - i.val else 32 - (j.val - i.val)) / 2 - 1) % 8,
    Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma forward_split : ∀ i j : Fin 32, i.val ≤ j.val →
    boundary.take i.val ++ forwardArc i j = boundary.take j.val := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma forward_length : ∀ i j : Fin 32, i.val ≤ j.val →
    (forwardArc i j).length = j.val - i.val := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma short_segment_eq : ∀ i j : Fin 32, i.val < j.val → i.val % 2 = j.val % 2 →
    if j.val - i.val ≤ 16 then segment i (shortK i j) = forwardArc i j
    else segment j (shortK i j) = complementArc i j := by decide

lemma prefix_ne_of_lt {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length)
    (i j : Fin 32) (hij : i.val < j.val) :
    eval g (boundary.take i.val) ≠ eval g (boundary.take j.val) := by
  intro heq
  have hsplit := congrArg (eval g) (forward_split i j hij.le)
  rw [eval_append, ← heq] at hsplit
  have hforward : eval g (forwardArc i j) = 1 := by
    exact mul_left_cancel (hsplit.trans (mul_one _).symm)
  have hpar : i.val % 2 = j.val % 2 := by
    obtain ⟨n, hn⟩ := heven _ hforward
    rw [forward_length i j hij.le] at hn
    omega
  have hshort := short_segment_eq i j hij hpar
  split_ifs at hshort with hsmall
  · exact no_short_even_segment g hinv hrel hbad i (shortK i j) (hshort.symm ▸ hforward)
  · have hclose := boundary_closes g hinv hrel
    have he := congrArg (eval g) (List.take_append_drop j.val boundary)
    rw [eval_append] at he
    have hmul : eval g (boundary.take j.val) * eval g (boundary.drop j.val) = 1 :=
      he.trans hclose
    have hc : eval g (complementArc i j) = 1 := by
      simp only [complementArc, eval_append]
      rw [heq]
      exact mul_eq_one_comm.mp hmul
    exact no_short_even_segment g hinv hrel hbad j (shortK i j) (hshort.symm ▸ hc)

lemma boundary_prefixes_injective {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length) :
    Function.Injective (fun i : Fin 32 => eval g (boundary.take i.val)) := by
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact prefix_ne_of_lt g hinv hrel hbad heven i j hij heq
  · exact prefix_ne_of_lt g hinv hrel hbad heven j i hji heq.symm

/-- The three-dodecagon chain gives C32 using only two pair relations.
The short-word and parity assumptions are exposed for a separate graph adapter. -/
theorem cycle32_of_word_conditions {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    cycleGraph 32 ⊑ G :=
  cycle_copy_of_prefixes g boundary 30 (by decide) (boundary_closes g hinv hrel)
    (boundary_prefixes_injective g hinv hrel hbad heven) G hstep

end DodecagonWords


namespace WordActionBasics
open SimpleGraph CoxeterWords

/-- Rightward traversal of a word of involutory permutation labels. -/
def act {X : Type*} (g : Letter → Equiv.Perm X) (w : Word) (x : X) : X := (eval g w)⁻¹ x

@[simp] lemma act_nil {X : Type*} (g : Letter → Equiv.Perm X) (x : X) : act g [] x = x := rfl

lemma act_append {X : Type*} (g : Letter → Equiv.Perm X) (u v : Word) (x : X) :
    act g (u ++ v) x = act g v (act g u x) := by
  simp only [act, eval_append, mul_inv_rev, Equiv.Perm.mul_apply]

lemma act_cons {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (a : Letter) (w : Word) (x : X) :
    act g (a :: w) x = act g w (g a x) := by
  have ha : (g a)⁻¹ = g a := inv_eq_of_mul_eq_one_right (hinv a)
  simp only [act, eval_cons, mul_inv_rev, Equiv.Perm.mul_apply, ha]

lemma eval_fixed_of_act_eq {X : Type*} (g : Letter → Equiv.Perm X) (w : Word) (x : X)
    (hx : act g w x = x) : (CoxeterWords.eval g w) x = x := by
  have he := congrArg (fun y => (CoxeterWords.eval g w) y) hx
  simpa [act] using he.symm

lemma act_eq_of_eval_fixed {X : Type*} (g : Letter → Equiv.Perm X) (w : Word) (x : X)
    (hx : (CoxeterWords.eval g w) x = x) : act g w x = x := by
  have he := congrArg (fun y => ((CoxeterWords.eval g w)⁻¹) y) hx
  simpa [act] using he.symm

lemma between_closes_of_prefix_eq {X : Type*} (g : Letter → Equiv.Perm X)
    (w : Word) (x : X) {i j : Nat} (hij : i ≤ j)
    (heq : act g (w.take i) x = act g (w.take j) x) :
    act g (between w i j) (act g (w.take i) x) = act g (w.take i) x := by
  have he := congrArg (fun t => act g t x) (take_between w hij)
  rw [act_append] at he
  exact he.trans heq.symm

lemma act_between_of_prefix_eq {X : Type*} (g : Letter → Equiv.Perm X)
    (w : Word) (x : X) {i j : Nat} (hij : i ≤ j)
    (heq : act g (w.take i) x = act g (w.take j) x) :
    act g (between w i j) (act g (w.take i) x) = act g (w.take i) x :=
  between_closes_of_prefix_eq g w x hij heq

lemma complement_closes_of_prefix_eq {X : Type*} (g : Letter → Equiv.Perm X)
    (w : Word) (x : X) (hw : act g w x = x) (i j : Nat)
    (heq : act g (w.take i) x = act g (w.take j) x) :
    act g (w.drop j ++ w.take i) (act g (w.take j) x) = act g (w.take j) x := by
  have he := congrArg (fun t => act g t x) (List.take_append_drop j w)
  rw [act_append] at he
  rw [act_append, he.trans hw, heq]

lemma act_take_succ {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (w : Word) (x : X) (i : Nat) (hi : i < w.length) :
    act g (w.take (i + 1)) x = g w[i] (act g (w.take i) x) := by
  have hg : (g w[i])⁻¹ = g w[i] := inv_eq_of_mul_eq_one_right (hinv _)
  simp only [act, eval_take_succ g w i hi, mul_inv_rev, Equiv.Perm.mul_apply, hg]

/-- Pointwise closure and injectivity of proper prefixes give a cycle copy. -/
theorem cycle_copy_of_prefixes {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (w : Word) (n : Nat) (hlen : w.length = n + 2)
    (x : X) (hw : act g w x = x)
    (hinj : Function.Injective (fun i : Fin (n + 2) => act g (w.take i.val) x))
    (G : SimpleGraph X) (hstep : ∀ x a, G.Adj x (g a x)) : cycleGraph (n + 2) ⊑ G := by
  let f : Fin (n + 2) → X := fun i => act g (w.take i.val) x
  have hadj : ∀ i : Fin (n + 2), G.Adj (f i) (f (i + 1)) := by
    intro i
    have hi : i.val < w.length := hlen.symm ▸ i.isLt
    have he := act_take_succ g hinv w x i.val hi
    have hnext : act g (w.take (i + 1).val) x = g w[i.val] (act g (w.take i.val) x) := by
      by_cases hsmall : i.val + 1 < n + 2
      · rw [Fin.val_add_one_of_lt' hsmall]
        exact he
      · have hlast : i.val + 1 = n + 2 := by omega
        have hzero : (i + 1).val = 0 := by
          rw [Fin.val_add, Fin.val_one, hlast, Nat.mod_self]
        rw [hzero, List.take_zero, act_nil]
        have hlast' : i.val + 1 = w.length := hlast.trans hlen.symm
        rw [hlast', List.take_length, hw] at he
        exact he
    dsimp [f]
    rw [hnext]
    exact hstep _ _
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := hinj
  }⟩
  intro i j hij
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

end WordActionBasics


namespace DodecagonWords
open CoxeterWords

/-- Existence of a fixed point of a permutation. -/
def HasFixed {X : Type*} (p : Equiv.Perm X) : Prop := ∃ x, p x = x

lemma hasFixed_mul_comm {X : Type*} (p q : Equiv.Perm X) :
    HasFixed (p * q) ↔ HasFixed (q * p) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨q x, ?_⟩
    change q (p (q x)) = q x
    exact congrArg q hx
  · rintro ⟨x, hx⟩
    refine ⟨p x, ?_⟩
    change p (q (p x)) = p x
    exact congrArg p hx

lemma hasFixed_inv_iff {X : Type*} (p : Equiv.Perm X) :
    HasFixed p⁻¹ ↔ HasFixed p := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have he := congrArg p hx
    simpa using he.symm
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have he := congrArg p.symm hx
    simpa using he.symm

lemma rotate_fixedpoint_sound {X : Type*} (g : Letter → Equiv.Perm X)
    (w : Word) (n : Nat) : HasFixed (eval g (w.rotate n)) ↔ HasFixed (eval g w) := by
  rw [List.rotate_eq_drop_append_take_mod, eval_append]
  have he := congrArg (eval g) (List.take_append_drop (n % w.length) w)
  rw [eval_append] at he
  rw [← he]
  exact hasFixed_mul_comm _ _

lemma step_fixedpoint_sound {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (w : Word) (op : Op) : HasFixed (eval g (step w op)) ↔ HasFixed (eval g w) := by
  cases op with
  | rotate n => exact rotate_fixedpoint_sound g w n
  | reduce => rw [step, eval_free g hinv]
  | insert n i =>
    simp only [step, eval_append, hrel, mul_one]
    rw [← eval_append, List.take_append_drop]

/-- Unlike multiplying two nonglobal fixed-point words, every operation in
these dodecagon certificates preserves existence of a fixed point. -/
lemma run_fixedpoint_sound {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (ops : List Op) (w : Word) : HasFixed (eval g (run ops w)) ↔ HasFixed (eval g w) := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    exact (ih (step w op)).trans (step_fixedpoint_sound g hinv hrel w op)

lemma no_fixed_short_even_segment {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → ¬ HasFixed (eval g w)) (i : Fin 32) (k : Fin 8) :
    ¬ HasFixed (eval g (segment i k)) := by
  intro hs
  exact hbad _ (all_certificates_checked i k)
    ((run_fixedpoint_sound g hinv hrel _ _).mpr hs)


lemma action_prefix_ne_of_lt {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → ¬ HasFixed (eval g w))
    (heven : ∀ w x, (eval g w) x = x → Even w.length)
    (x : X) (i j : Fin 32) (hij : i.val < j.val) :
    WordActionBasics.act g (boundary.take i.val) x ≠
      WordActionBasics.act g (boundary.take j.val) x := by
  intro heq
  have hforward : HasFixed (eval g (forwardArc i j)) := by
    refine ⟨WordActionBasics.act g (boundary.take i.val) x, ?_⟩
    exact WordActionBasics.eval_fixed_of_act_eq g _ _
      (WordActionBasics.act_between_of_prefix_eq g boundary x hij.le heq)
  have hpar : i.val % 2 = j.val % 2 := by
    obtain ⟨y, hy⟩ := hforward
    obtain ⟨n, hn⟩ := heven _ y hy
    rw [forward_length i j hij.le] at hn
    omega
  have hshort := short_segment_eq i j hij hpar
  split_ifs at hshort with hsmall
  · exact no_fixed_short_even_segment g hinv hrel hbad i (shortK i j)
      (hshort.symm ▸ hforward)
  · have hclose : WordActionBasics.act g boundary x = x := by
      simp only [WordActionBasics.act, boundary_closes g hinv hrel, inv_one,
        Equiv.Perm.one_apply]
    have hc : HasFixed (eval g (complementArc i j)) := by
      refine ⟨WordActionBasics.act g (boundary.take j.val) x, ?_⟩
      exact WordActionBasics.eval_fixed_of_act_eq g _ _
        (WordActionBasics.complement_closes_of_prefix_eq g boundary x hclose i.val j.val heq)
    exact no_fixed_short_even_segment g hinv hrel hbad j (shortK i j)
      (hshort.symm ▸ hc)

lemma boundary_action_prefixes_injective {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → ¬ HasFixed (eval g w))
    (heven : ∀ w x, (eval g w) x = x → Even w.length) (x : X) :
    Function.Injective (fun i : Fin 32 => WordActionBasics.act g (boundary.take i.val) x) := by
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact action_prefix_ne_of_lt g hinv hrel hbad heven x i j hij heq
  · exact action_prefix_ne_of_lt g hinv hrel hbad heven x j i hji heq.symm

/-- The same elementary certificates apply to arbitrary permutation actions,
so the three-dodecagon construction does not need a regular group action. -/
theorem cycle32_of_fixedpoint_conditions {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ i, eval g (relator i) = 1)
    (hbad : ∀ w, Bad w → ¬ HasFixed (eval g w))
    (heven : ∀ w x, (eval g w) x = x → Even w.length)
    (G : SimpleGraph X) (hstep : ∀ x a, G.Adj x (g a x)) (x : X) :
    SimpleGraph.IsContained (SimpleGraph.cycleGraph 32) G := by
  have hclose : WordActionBasics.act g boundary x = x := by
    simp only [WordActionBasics.act, boundary_closes g hinv hrel, inv_one,
      Equiv.Perm.one_apply]
  exact WordActionBasics.cycle_copy_of_prefixes g hinv boundary 30 (by decide) x hclose
    (boundary_action_prefixes_injective g hinv hrel hbad heven x) G hstep

end DodecagonWords


namespace WordActionGirth
open SimpleGraph Function CoxeterWords WordActionBasics

/-- Walk traced by the rightward permutation action of a word. -/
def wordWalk {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (G : SimpleGraph X)
    (hstep : ∀ x a, G.Adj x (g a x)) (x : X) :
    (w : Word) → G.Walk x (act g w x)
  | [] => Walk.nil
  | a :: w => ((wordWalk g hinv G hstep (g a x) w).cons (hstep x a)).copy rfl
      (act_cons g hinv a w x).symm

@[simp] theorem wordWalk_length {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (G : SimpleGraph X)
    (hstep : ∀ x a, G.Adj x (g a x)) (w : Word) (x : X) :
    (wordWalk g hinv G hstep x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => erw [wordWalk, Walk.length_copy, Walk.length_cons, ih]; rfl

theorem closed_word_even {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1) (G : SimpleGraph X)
    (hstep : ∀ x a, G.Adj x (g a x)) (hbip : G.IsBipartite)
    (w : Word) (x : X) (hw : act g w x = x) : Even w.length := by
  let q : G.Walk x x := (wordWalk g hinv G hstep x w).copy rfl hw
  have hq := SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip x q
  simpa only [q, Walk.length_copy, wordWalk_length] using hq

/-- Short reduced words have no fixed points in the graph action. This is
pointwise; it does not assume a free or regular permutation action. -/
theorem short_reduced_ne_fixed {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1)
    (hginj : ∀ x, Injective (fun a => g a x))
    (G : SimpleGraph X) (hstep : ∀ x a, G.Adj x (g a x))
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G)
    (h6 : ¬ cycleGraph 6 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    (h10 : ¬ cycleGraph 10 ⊑ G) :
    ∀ w : Word, 0 < w.length → w.length ≤ 10 → w.IsChain (· ≠ ·) →
      ∀ x, act g w x ≠ x := by
  have hmain : ∀ n : Nat, ∀ w : Word, w.length = n → 0 < n → n ≤ 10 →
      w.IsChain (· ≠ ·) → ∀ x, act g w x ≠ x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hpos hn hchain x hw
      have heven := closed_word_even g hinv G hstep hbip w x hw
      rw [hlen] at heven
      have hn2 : 2 ≤ n := by obtain ⟨a, ha⟩ := heven; omega
      by_cases hnTwo : n = 2
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hnTwo)
        have hab : a ≠ b := by simpa using hchain
        have hh : g b (g a x) = x := by
          simpa only [act_cons g hinv, act_nil] using hw
        have hinvb : g b (g b (g a x)) = g a x :=
          congrArg (fun p : Equiv.Perm X => p (g a x)) (hinv b)
        have heq : g a x = g b x := hinvb.symm.trans (congrArg (g b) hh)
        exact hab (hginj x heq)
      · have hordered : ∀ i j : Fin n, i.val < j.val →
            act g (w.take i.val) x ≠ act g (w.take j.val) x := by
          intro i j hlt hij
          have hslice := act_between_of_prefix_eq g w x hlt.le hij
          have hsize := between_length w hlt.le (by omega : j.val ≤ w.length)
          have hslicechain : (between w i.val j.val).IsChain (· ≠ ·) :=
            (hchain.drop i.val).take (j.val - i.val)
          exact ih (j.val - i.val) (by omega) (between w i.val j.val) hsize
            (by omega) (by omega) hslicechain _ hslice
        have hprefix : Injective (fun i : Fin n => act g (w.take i.val) x) := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact hordered i j hlt hij
          · exact hordered j i hlt hij.symm
        have hcycle : cycleGraph n ⊑ G := by
          have hlen' : w.length = (n - 2) + 2 := by omega
          have hpref' : Injective (fun i : Fin ((n - 2) + 2) => act g (w.take i.val) x) := by
            intro i j hij
            let i' : Fin n := ⟨i.val, by omega⟩
            let j' : Fin n := ⟨j.val, by omega⟩
            have he : i' = j' := hprefix hij
            have hval : i.val = j.val := congrArg (fun k : Fin n => k.val) he
            exact Fin.ext hval
          have hc := WordActionBasics.cycle_copy_of_prefixes g hinv w (n - 2)
            hlen' x hw hpref' G hstep
          have heq : n - 2 + 2 = n := by omega
          rwa [heq] at hc
        obtain ⟨a, ha⟩ := heven
        have casesN : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
        rcases casesN with rfl | rfl | rfl | rfl
        · exact h4 hcycle
        · exact h6 hcycle
        · exact h8 hcycle
        · exact h10 hcycle
  intro w hp hn hc x
  exact hmain w.length w rfl hp hn hc x

end WordActionGirth


namespace DodecagonGirth
open SimpleGraph Function CoxeterWords WordActionBasics

lemma two_sixth_relators {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1)
    (h01 : (g 0 * g 1)^6 = 1) (h12 : (g 1 * g 2)^6 = 1) :
    ∀ i, eval g (DodecagonWords.relator i) = 1 := by
  have hginv : ∀ a, (g a)⁻¹ = g a := fun a => inv_eq_of_mul_eq_one_right (hinv a)
  have h10 : (g 1 * g 0)^6 = 1 := by
    have h := congrArg (fun p : Equiv.Perm X => p⁻¹) h01
    simpa only [← inv_pow, mul_inv_rev, hginv, inv_one] using h
  have h21 : (g 2 * g 1)^6 = 1 := by
    have h := congrArg (fun p : Equiv.Perm X => p⁻¹) h12
    simpa only [← inv_pow, mul_inv_rev, hginv, inv_one] using h
  intro i
  fin_cases i
  · simpa [CoxeterWords.eval, DodecagonWords.relator, pow_succ, mul_assoc] using h01
  · simpa [CoxeterWords.eval, DodecagonWords.relator, pow_succ, mul_assoc] using h10
  · simpa [CoxeterWords.eval, DodecagonWords.relator, pow_succ, mul_assoc] using h12
  · simpa [CoxeterWords.eval, DodecagonWords.relator, pow_succ, mul_assoc] using h21

/-- Three involutory, pointwise distinct graph steps with the two incident
sixth-power relations force an actual C32 in any bipartite graph of girth at
least twelve. The action may have stabilizers; no free action, Cayley model,
finiteness, vertex transitivity, ac relation or C16 exclusion is assumed. -/
theorem cycle32_of_two_sixth {X : Type*} (g : Letter → Equiv.Perm X)
    (hinv : ∀ a, g a * g a = 1)
    (hginj : ∀ x, Injective (fun a => g a x))
    (h01 : (g 0 * g 1)^6 = 1) (h12 : (g 1 * g 2)^6 = 1)
    (G : SimpleGraph X) (hstep : ∀ x a, G.Adj x (g a x)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) (x : X) :
    cycleGraph 32 ⊑ G := by
  have hshort := WordActionGirth.short_reduced_ne_fixed g hinv hginj G hstep hbip h4 h6 h8 h10
  have hbad : ∀ w, DodecagonWords.Bad w → ¬ DodecagonWords.HasFixed (eval g w) := by
    intro w hw hf
    obtain ⟨y, hy⟩ := hf
    exact hshort w hw.1 hw.2.1 hw.2.2 y (act_eq_of_eval_fixed g w y hy)
  have heven : ∀ w y, eval g w y = y → Even w.length := by
    intro w y hy
    exact WordActionGirth.closed_word_even g hinv G hstep hbip w y
      (act_eq_of_eval_fixed g w y hy)
  exact DodecagonWords.cycle32_of_fixedpoint_conditions g hinv
    (two_sixth_relators g hinv h01 h12) hbad heven G hstep x

end DodecagonGirth

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro V G _ _ g x hinv hpoint h01 h12 hbip h4 h6 h8 h10 hstep
  exact DodecagonGirth.cycle32_of_two_sixth g hinv hpoint h01 h12 G hstep hbip h4 h6 h8 h10 x
