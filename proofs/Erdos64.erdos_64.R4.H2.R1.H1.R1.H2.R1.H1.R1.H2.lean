import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/- Checked C32 proofs for the involutory (5,5,5), (5,5,6), and (5,6,6) Cayley families.
This proves H2 only. The remaining H1 and the general Erdos64 problem remain open. -/


/- A checked finite word calculation for the involutory (5,5,5) presentation.
This is a Cayley subclass calculation, not a proof of the exported girth-ten leaf. -/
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

def decagon (a b : Letter) : Word := List.flatten (List.replicate 5 [a,b])

def insert (w : Word) (n : Nat) (a b : Letter) : Word :=
  w.take n ++ decagon a b ++ w.drop n

inductive Op where
  | base (a b : Letter)
  | rotate (idx n : Nat)
  | reverse (idx : Nat)
  | multiply (idx jdx : Nat)
  | reduce (idx : Nat)
  | insert (idx pos : Nat) (a b : Letter)
  deriving DecidableEq, Repr

def get (ws : List Word) (i : Nat) : Word := ws[i]?.getD []

def step (ws : List Word) : Op → Word
  | .base a b => decagon a b
  | .rotate i n => (get ws i).rotate n
  | .reverse i => (get ws i).reverse
  | .multiply i j => get ws i ++ get ws j
  | .reduce i => free (get ws i)
  | .insert i n a b => insert (get ws i) n a b

def run : List Op → List Word → List Word
  | [], ws => ws
  | op :: ops, ws => run ops (step ws op :: ws)

lemma get_sound {Γ : Type*} [Group Γ] (g : Letter → Γ) (ws : List Word)
    (hws : ∀ w ∈ ws, eval g w = 1) (i : Nat) : eval g (get ws i) = 1 := by
  unfold get
  cases h : ws[i]? with
  | none => simp
  | some w => simp only [Option.getD_some]; exact hws w (List.mem_of_getElem? h)

lemma step_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (ws : List Word) (hws : ∀ w ∈ ws, eval g w = 1) (op : Op) :
    eval g (step ws op) = 1 := by
  cases op with
  | base a b => exact hdec a b
  | rotate i n => exact eval_rotate_one g _ (get_sound g ws hws i) n
  | reverse i => simp [step, eval_reverse g hinv, get_sound g ws hws i]
  | multiply i j => simp [step, get_sound g ws hws i, get_sound g ws hws j]
  | reduce i => simpa [step, eval_free g hinv] using get_sound g ws hws i
  | insert i n a b =>
    simp only [step, insert, eval_append, hdec, mul_one]
    rw [← eval_append, List.take_append_drop]
    exact get_sound g ws hws i

lemma run_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (ops : List Op) (ws : List Word) (hws : ∀ w ∈ ws, eval g w = 1) :
    ∀ w ∈ run ops ws, eval g w = 1 := by
  induction ops generalizing ws with
  | nil => exact hws
  | cons op ops ih =>
    apply ih
    intro w hw
    rcases List.mem_cons.mp hw with hw | hw
    · subst w; exact step_sound g hinv hdec ws hws op
    · exact hws w hw

def Bad (w : Word) : Prop :=
  w.length ∈ [2,4,6,8,16] ∧ (w ++ w.take 1).IsChain (· ≠ ·)
instance (w : Word) : Decidable (Bad w) := inferInstanceAs (Decidable (_ ∧ _))

lemma certificate_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1) (s : Word) (ops : List Op)
    (hc : Bad (get (run ops [s]) 0)) : eval g s ≠ 1 := by
  intro hs
  have hrun := run_sound g hinv hdec ops [s] (by simpa using hs)
  exact hbad _ hc (get_sound g _ hrun 0)


-- BEGIN GENERATED CERTIFICATES
-- Generated data. Its meaning is checked below by the Lean kernel.
def boundary : Word := [1,0,1,2,0,2,0,2,0,2,0,2,1,0,1,0,2,1,2,1,2,1,2,1,0,2,0,2,0,2,0,2]
def segment (i : Fin 32) (k : Fin 8) : Word :=
  ((boundary ++ boundary).drop i.val).take (2 * (k.val + 1))
def certificates : List (List Op) := [
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 0 2, .reduce 0, .reduce 0, .insert 0 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 0 2, .reduce 0, .reduce 0, .insert 0 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0, .insert 0 0 1 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0, .insert 0 0 1 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 0 2, .reduce 0, .reduce 0, .insert 0 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 0 1 0, .reduce 0, .insert 0 4 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .reverse 0, .rotate 0 2, .base 0 1, .base 0 2, .base 1 2, .reverse 3, .multiply 2 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 12],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 2 1 0, .reduce 0, .insert 0 6 2 1, .reduce 0, .reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .rotate 3 5, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .reverse 0, .rotate 0 2, .base 0 1, .base 0 2, .base 1 2, .reverse 3, .multiply 2 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 12],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 2 1 0, .reduce 0, .insert 0 6 2 1, .reduce 0, .reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .rotate 3 5, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .insert 0 8 1 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 1 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .reverse 0, .rotate 0 2, .base 0 1, .base 0 2, .base 1 2, .rotate 3 7, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .reverse 0, .multiply 15 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 3],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 8 1 2, .reduce 0, .reduce 0, .rotate 0 9, .insert 0 2 0 2, .reduce 0, .insert 0 6 1 0, .reduce 0, .reduce 0, .reverse 0, .base 0 1, .base 0 2, .base 1 2, .rotate 3 7, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .reverse 0, .rotate 0 2, .base 0 1, .base 0 2, .base 1 2, .rotate 3 7, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .reverse 0, .multiply 15 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 3],
  [.reduce 0, .insert 0 8 1 2, .reduce 0, .reduce 0, .rotate 0 9, .insert 0 2 0 2, .reduce 0, .insert 0 6 1 0, .reduce 0, .reduce 0, .reverse 0, .base 0 1, .base 0 2, .base 1 2, .rotate 3 7, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 8 1 2, .reduce 0, .reduce 0, .rotate 0 4, .insert 0 0 0 1, .reduce 0, .insert 0 4 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .rotate 3 5, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 6 1 2, .reduce 0, .reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .reverse 0, .rotate 0 5, .reverse 0, .multiply 15 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 12],
  [.reduce 0, .insert 0 7 1 2, .reduce 0, .reduce 0, .rotate 0 3, .insert 0 0 0 1, .reduce 0, .insert 0 4 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .rotate 3 5, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 6 1 2, .reduce 0, .reduce 0, .reverse 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .reverse 0, .rotate 0 5, .reverse 0, .multiply 15 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 12],
  [.reduce 0, .insert 0 6 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 6 1 2, .reduce 0, .reduce 0, .rotate 0 2, .insert 0 0 0 1, .reduce 0, .insert 0 4 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 5 1 2, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 0 0 1, .reduce 0, .insert 0 4 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 1 2, .reduce 0, .reduce 0, .insert 0 0 0 1, .reduce 0, .insert 0 4 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 1 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 1 2, .reduce 0, .reduce 0, .insert 0 3 0 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .insert 0 2 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 2 0, .reduce 0, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 1, .reduce 0, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 2 0, .reduce 0, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 1 2, .reduce 0, .reduce 0, .insert 0 3 0 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2 1, .reduce 0, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 2 0, .reduce 0, .reduce 0, .insert 0 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 4 2 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 2 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 2 0, .reduce 0, .reduce 0, .rotate 0 4, .base 0 1, .base 0 2, .base 1 2, .rotate 3 5, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 2 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 2 0, .reduce 0, .reduce 0, .rotate 0 2, .base 0 1, .base 0 2, .base 1 2, .rotate 3 7, .reverse 0, .multiply 4 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 4, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 2, .insert 0 6 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 8 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 8 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 3, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .insert 0 6 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 7 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 7 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 2, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 6 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 6 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 6 0 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 4 0 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 0 2, .reduce 0, .reduce 0, .insert 0 1 0 1, .reduce 0, .reduce 0]
]
def certificate (i : Fin 32) (k : Fin 8) : List Op :=
  (certificates[i.val * 8 + k.val]?).getD []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_certificates_checked : ∀ (i : Fin 32) (k : Fin 8),
    Bad (get (run (certificate i k) [segment i k]) 0) := by decide

theorem no_short_even_segment {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1) (i : Fin 32) (k : Fin 8) :
    eval g (segment i k) ≠ 1 :=
  certificate_sound g hinv hdec hbad _ _ (all_certificates_checked i k)
-- END GENERATED CERTIFICATES


inductive RewriteOp where
  | rotate (n : Nat)
  | reduce
  | insert (n : Nat) (a b : Letter)
  deriving DecidableEq

def rewriteWord (w : Word) : RewriteOp → Word
  | .rotate n => w.rotate n
  | .reduce => free w
  | .insert n a b => insert w n a b

def rewriteRun : List RewriteOp → Word → Word
  | [], w => w
  | op :: ops, w => rewriteRun ops (rewriteWord w op)

lemma eval_rotate_iff {Γ : Type*} [Group Γ] (g : Letter → Γ) (w : Word) (n : Nat) :
    eval g (w.rotate n) = 1 ↔ eval g w = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, eval_append]
  have he := congrArg (eval g) (List.take_append_drop (n % w.length) w)
  rw [eval_append] at he
  rw [← he]
  exact mul_eq_one_comm

lemma rewriteWord_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (w : Word) (op : RewriteOp) :
    eval g (rewriteWord w op) = 1 ↔ eval g w = 1 := by
  cases op with
  | rotate n => exact eval_rotate_iff g w n
  | reduce => rw [rewriteWord, eval_free g hinv]
  | insert n a b =>
    simp only [rewriteWord, insert, eval_append, hdec, mul_one]
    rw [← eval_append, List.take_append_drop]

lemma rewriteRun_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (ops : List RewriteOp) (w : Word) :
    eval g (rewriteRun ops w) = 1 ↔ eval g w = 1 := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    exact (ih (rewriteWord w op)).trans (rewriteWord_sound g hinv hdec w op)

-- BEGIN GENERATED CLOSURE
def closureRewrite : List RewriteOp := [.reduce, .insert 3 0 2, .reduce, .reduce, .insert 0 0 1, .reduce, .reduce, .insert 1 2 1, .reduce, .reduce, .insert 0 2 0, .reduce, .reduce]
-- END GENERATED CLOSURE

theorem closure_checked : rewriteRun closureRewrite boundary = [] := by decide

theorem boundary_closes {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1) :
    eval g boundary = 1 := by
  apply (rewriteRun_sound g hinv hdec closureRewrite boundary).mp
  rw [closure_checked, eval_nil]

def forwardArc (i j : Fin 32) : Word :=
  (boundary.drop i.val).take (j.val - i.val)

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
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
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
  · exact no_short_even_segment g hinv hdec hbad i (shortK i j) (hshort.symm ▸ hforward)
  · have hclose := boundary_closes g hinv hdec
    have he := congrArg (eval g) (List.take_append_drop j.val boundary)
    rw [eval_append] at he
    have hmul : eval g (boundary.take j.val) * eval g (boundary.drop j.val) = 1 :=
      he.trans hclose
    have hc : eval g (complementArc i j) = 1 := by
      simp only [complementArc, eval_append]
      rw [heq]
      exact mul_eq_one_comm.mp hmul
    exact no_short_even_segment g hinv hdec hbad j (shortK i j) (hshort.symm ▸ hc)

theorem boundary_prefixes_injective {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length) :
    Function.Injective (fun i : Fin 32 => eval g (boundary.take i.val)) := by
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact prefix_ne_of_lt g hinv hdec hbad heven i j hij heq
  · exact prefix_ne_of_lt g hinv hdec hbad heven j i hji heq.symm


def edgeLetter (i : Fin 32) : Letter := (boundary[i.val]?).getD 0

lemma prefix_next : ∀ i : Fin 32,
    boundary.take (i.val + 1) = boundary.take i.val ++ [edgeLetter i] := by decide

lemma next_cases : ∀ i : Fin 32,
    ((i + 1).val = 0 ∧ i.val + 1 = 32) ∨
      boundary.take (i + 1).val = boundary.take (i.val + 1) := by decide

lemma prefix_next_eval {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (i : Fin 32) : eval g (boundary.take (i + 1).val) =
      eval g (boundary.take i.val) * g (edgeLetter i) := by
  have he := congrArg (eval g) (prefix_next i)
  simp only [eval_append, eval_cons, eval_nil, mul_one] at he
  rcases next_cases i with ⟨hz, he32⟩ | heq
  · rw [he32] at he
    have htake : boundary.take 32 = boundary := by decide
    rw [htake, boundary_closes g hinv hdec] at he
    simpa only [hz, List.take_zero, eval_nil] using he
  · exact (congrArg (eval g) heq).trans he

/-- The verified word produces a copy of C32 whenever its letters are graph steps. -/
theorem cycle32_of_word_conditions {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hdec : ∀ a b, eval g (decagon a b) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    SimpleGraph.cycleGraph 32 ⊑ G := by
  let f : Fin 32 → Γ := fun i => eval g (boundary.take i.val)
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
    intro i
    dsimp [f]
    rw [prefix_next_eval g hinv hdec]
    exact hstep _ _
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := boundary_prefixes_injective g hinv hdec hbad heven
  }⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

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


namespace WordGraphParity
open SimpleGraph

abbrev wordValue {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (w : List (Fin 3)) : Γ :=
  (w.map g).prod

@[simp] theorem value_nil {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) :
    wordValue g [] = 1 := rfl
@[simp] theorem value_cons {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (a : Fin 3)
    (w : List (Fin 3)) : wordValue g (a :: w) = g a * wordValue g w := rfl

/-- The walk traced by a word of right-multiplication steps. -/
def wordWalk {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (G : SimpleGraph Γ)
    (hstep : ∀ x a, G.Adj x (x * g a)) (x : Γ) :
    (w : List (Fin 3)) → G.Walk x (x * wordValue g w)
  | [] => (Walk.nil : G.Walk x x).copy rfl (by simp)
  | a :: w => ((wordWalk g G hstep (x * g a) w).cons (hstep x a)).copy rfl
      (by simp only [value_cons, mul_assoc])

@[simp] theorem wordWalk_length {Γ : Type*} [Group Γ] (g : Fin 3 → Γ)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a))
    (w : List (Fin 3)) (x : Γ) : (wordWalk g G hstep x w).length = w.length := by
  induction w generalizing x with
  | nil => rw [wordWalk, Walk.length_copy]; rfl
  | cons a w ih => erw [wordWalk, Walk.length_copy, Walk.length_cons, ih]; rfl

/-- Every identity word has even length in a bipartite graph. -/
theorem identity_even {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (G : SimpleGraph Γ)
    (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (w : List (Fin 3)) (hw : wordValue g w = 1) : Even w.length := by
  let q : G.Walk (1 : Γ) 1 := (wordWalk g G hstep 1 w).copy rfl (by simp [hw])
  have hq : Even q.length := SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip 1 q
  simpa only [q, Walk.length_copy, wordWalk_length] using hq

end WordGraphParity


namespace CoxeterWords
open SimpleGraph Function

theorem identity_even_of_bipartite {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (w : Word) (hw : eval g w = 1) : Even w.length :=
  WordGraphParity.identity_even g G hstep hbip w hw

/-- Reduced words of length at most eight cannot close in a bipartite graph
with no cycles of lengths four, six, or eight. -/
theorem short_reduced_ne_one {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a))
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G)
    (h6 : ¬ cycleGraph 6 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G) :
    ∀ w : Word, 0 < w.length → w.length ≤ 8 → w.IsChain (· ≠ ·) → eval g w ≠ 1 := by
  have hmain : ∀ n : Nat, ∀ w : Word, w.length = n → 0 < n → n ≤ 8 →
      w.IsChain (· ≠ ·) → eval g w ≠ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hpos hn hchain hw
      have heven := identity_even_of_bipartite g G hstep hbip w hw
      rw [hlen] at heven
      have hn2 : 2 ≤ n := by obtain ⟨a, ha⟩ := heven; omega
      by_cases hnTwo : n = 2
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hnTwo)
        have hab : a ≠ b := by simpa using hchain
        have heq : g a = g b := by
          have hh : g a * g b = 1 := by simpa using hw
          exact mul_left_cancel ((hinv a).trans hh.symm)
        exact hab (hginj heq)
      · have hn3 : 3 ≤ n := by omega
        have hordered : ∀ i j : Fin n, i.val < j.val →
            eval g (w.take i.val) ≠ eval g (w.take j.val) := by
          intro i j hlt hij
          have hslice := eval_between_of_prefix_eq g w hlt.le hij
          have hsize := between_length w hlt.le (by omega : j.val ≤ w.length)
          have hslicechain : (between w i.val j.val).IsChain (· ≠ ·) :=
            (hchain.drop i.val).take (j.val - i.val)
          exact ih (j.val - i.val) (by omega) (between w i.val j.val) hsize
            (by omega) (by omega) hslicechain hslice
        have hprefix : Injective (fun i : Fin n => eval g (w.take i.val)) := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact hordered i j hlt hij
          · exact hordered j i hlt hij.symm
        have hcycle : cycleGraph n ⊑ G := by
          have hlen' : w.length = (n - 2) + 2 := by omega
          have hpref' : Injective (fun i : Fin ((n - 2) + 2) => eval g (w.take i.val)) := by
            intro i j hij
            let i' : Fin n := ⟨i.val, by omega⟩
            let j' : Fin n := ⟨j.val, by omega⟩
            have he : i' = j' := hprefix hij
            have hval : i.val = j.val := congrArg (fun k : Fin n => k.val) he
            exact Fin.ext hval
          have hc := cycle_copy_of_prefixes g w (n - 2) hlen' hw hpref' G hstep
          have heq : n - 2 + 2 = n := by omega
          rwa [heq] at hc
        obtain ⟨a, ha⟩ := heven
        have casesN : n = 4 ∨ n = 6 ∨ n = 8 := by omega
        rcases casesN with rfl | rfl | rfl
        · exact h4 hcycle
        · exact h6 hcycle
        · exact h8 hcycle
  intro w hp hn hc
  exact hmain w.length w rfl hp hn hc

end CoxeterWords


namespace CoxeterWords
open SimpleGraph

lemma cyclic_chain_double (w : Word) (hcyc : (w ++ w.take 1).IsChain (· ≠ ·)) :
    (w ++ w).IsChain (· ≠ ·) := by
  cases w with
  | nil => simp
  | cons a t =>
    have hc : (a :: t).IsChain (· ≠ ·) := hcyc.left_of_append
    apply hc.append hc
    simpa using (List.isChain_append.mp hcyc).2.2

lemma cyclic_complement_chain (w : Word)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·)) (i j : Nat)
    (hj : j ≤ w.length) : (w.drop j ++ w.take i).IsChain (· ≠ ·) := by
  have hd := (cyclic_chain_double w hcyc).drop j
  rw [List.drop_append_of_le_length hj] at hd
  have ht := hd.take ((w.drop j).length + i)
  rw [List.take_append, List.take_of_length_le (by omega : (w.drop j).length ≤ (w.drop j).length + i),
    Nat.add_sub_cancel_left] at ht
  exact ht

lemma sixteen_prefix_ne_of_lt {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (hlen : w.length = 16) (hw : eval g w = 1)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·))
    (hshort : ∀ t : Word, 0 < t.length → t.length ≤ 8 →
      t.IsChain (· ≠ ·) → eval g t ≠ 1)
    (i j : Fin 16) (hij : i.val < j.val) :
    eval g (w.take i.val) ≠ eval g (w.take j.val) := by
  intro heq
  have hi : i.val < w.length := hlen.symm ▸ i.isLt
  have hj : j.val < w.length := hlen.symm ▸ j.isLt
  by_cases hsmall : j.val - i.val ≤ 8
  · have hlen' := between_length w hij.le hj.le
    exact hshort (between w i.val j.val) (by rw [hlen']; omega)
      (by rwa [hlen']) ((hcyc.left_of_append.drop i.val).take (j.val - i.val))
      (eval_between_of_prefix_eq g w hij.le heq)
  · have hlen' : (w.drop j.val ++ w.take i.val).length = 16 - j.val + i.val := by
      simp only [List.length_append, List.length_drop, List.length_take, hlen]
      rw [Nat.min_eq_left i.isLt.le]
    have he := eval_complement_of_prefix_eq g w hw i.val j.val heq
    exact hshort (w.drop j.val ++ w.take i.val) (by rw [hlen']; omega)
      (by rw [hlen']; omega) (cyclic_complement_chain w hcyc i.val j.val hj.le) he

/-- A cyclically reduced closed sixteen-letter word gives a C16 when no nonempty
linearly reduced word of length at most eight is an identity. -/
theorem cycle16_of_no_short_word {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (hlen : w.length = 16) (hw : eval g w = 1)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·))
    (hshort : ∀ t : Word, 0 < t.length → t.length ≤ 8 →
      t.IsChain (· ≠ ·) → eval g t ≠ 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    cycleGraph 16 ⊑ G := by
  have hinj : Function.Injective (fun i : Fin 16 => eval g (w.take i.val)) := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact sixteen_prefix_ne_of_lt g w hlen hw hcyc hshort i j hij heq
    · exact sixteen_prefix_ne_of_lt g w hlen hw hcyc hshort j i hji heq.symm
  exact cycle_copy_of_prefixes g w 14 hlen hw hinj G hstep

end CoxeterWords


namespace CoxeterWords
open SimpleGraph Function

lemma no_bad_word_of_graph_girth {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h16 : ¬ cycleGraph 16 ⊑ G) :
    ∀ w, Bad w → eval g w ≠ 1 := by
  intro w hbad hw
  obtain ⟨hlen, hcyc⟩ := hbad
  have casesLen : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 ∨
      w.length = 8 ∨ w.length = 16 := by simpa using hlen
  have hs := short_reduced_ne_one g hinv hginj G hstep hbip h4 h6 h8
  rcases casesLen with hh | hh | hh | hh | hh
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact h16 (cycle16_of_no_short_word g w hh hw hcyc hs G hstep)

lemma decagon_eval_eq_pow {Γ : Type*} [Group Γ] (g : Letter → Γ) (a b : Letter) :
    eval g (decagon a b) = (g a * g b)^5 := by
  simp [eval, decagon, pow_succ, mul_assoc]

/-- A bipartite graph containing three distinct involutory generator steps of
pair-product order dividing five has a C32 once C4, C6, C8 and C16 are excluded.
No finiteness, connectedness or vertex-transitivity premise is needed here. -/
theorem cycle32_of_pair_fifth {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (hfive : ∀ a b, (g a * g b)^5 = 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h16 : ¬ cycleGraph 16 ⊑ G) :
    cycleGraph 32 ⊑ G := by
  apply cycle32_of_word_conditions g hinv
    (fun a b => (decagon_eval_eq_pow g a b).trans (hfive a b))
    (no_bad_word_of_graph_girth g hinv hginj G hstep hbip h4 h6 h8 h16)
    (identity_even_of_bipartite g G hstep hbip) G hstep

/-- An equivalent positive statement with the C16 alternative retained. -/
theorem cycle16_or_cycle32_of_pair_fifth {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (hfive : ∀ a b, (g a * g b)^5 = 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) : cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact Or.inl h16
  · exact Or.inr (cycle32_of_pair_fifth g hinv hginj hfive G hstep hbip h4 h6 h8 h16)

end CoxeterWords




/-
# The involutory (5,5,6) Cayley family has a C16 or C32

The word/prefix and graph-girth infrastructure follows the checked round-four
(5,5,5) Cayley proof. This file independently proves and checks the new
(5,5,6) relator boundary and every collision certificate. All finite checks
use Lean kernel reduction. No finiteness or vertex transitivity is assumed.
The six oriented relators are AB5, BC5, AC6, BA5, CB5, CA6.
-/

-- Source: Coxeter556Words.lean
/- A checked finite word calculation for the involutory (5,5,6) presentation.
This is a Cayley subclass calculation, not a proof of the full girth-ten leaf.
The generic word and graph-copy infrastructure follows the checked round-four
(5,5,5) proof; the boundary and every collision certificate are independently
replaced and rechecked here. -/
namespace Coxeter556Words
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

/-- Six oriented relators: AB5, BC5, AC6, BA5, CB5, CA6. -/
def relator (i : Fin 6) : Word :=
  ![[0,1,0,1,0,1,0,1,0,1],
    [1,2,1,2,1,2,1,2,1,2],
    [0,2,0,2,0,2,0,2,0,2,0,2],
    [1,0,1,0,1,0,1,0,1,0],
    [2,1,2,1,2,1,2,1,2,1],
    [2,0,2,0,2,0,2,0,2,0,2,0]] i

def insert (w : Word) (n : Nat) (r : Fin 6) : Word :=
  w.take n ++ relator r ++ w.drop n

inductive Op where
  | base (r : Fin 6)
  | rotate (idx n : Nat)
  | reverse (idx : Nat)
  | multiply (idx jdx : Nat)
  | reduce (idx : Nat)
  | insert (idx pos : Nat) (r : Fin 6)
  deriving DecidableEq, Repr

def get (ws : List Word) (i : Nat) : Word := ws[i]?.getD []

def step (ws : List Word) : Op → Word
  | .base r => relator r
  | .rotate i n => (get ws i).rotate n
  | .reverse i => (get ws i).reverse
  | .multiply i j => get ws i ++ get ws j
  | .reduce i => free (get ws i)
  | .insert i n r => insert (get ws i) n r

def run : List Op → List Word → List Word
  | [], ws => ws
  | op :: ops, ws => run ops (step ws op :: ws)

lemma get_sound {Γ : Type*} [Group Γ] (g : Letter → Γ) (ws : List Word)
    (hws : ∀ w ∈ ws, eval g w = 1) (i : Nat) : eval g (get ws i) = 1 := by
  unfold get
  cases h : ws[i]? with
  | none => simp
  | some w => simp only [Option.getD_some]; exact hws w (List.mem_of_getElem? h)

lemma step_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (ws : List Word) (hws : ∀ w ∈ ws, eval g w = 1) (op : Op) :
    eval g (step ws op) = 1 := by
  cases op with
  | base r => exact hrel r
  | rotate i n => exact eval_rotate_one g _ (get_sound g ws hws i) n
  | reverse i => simp [step, eval_reverse g hinv, get_sound g ws hws i]
  | multiply i j => simp [step, get_sound g ws hws i, get_sound g ws hws j]
  | reduce i => simpa [step, eval_free g hinv] using get_sound g ws hws i
  | insert i n r =>
    simp only [step, insert, eval_append, hrel, mul_one]
    rw [← eval_append, List.take_append_drop]
    exact get_sound g ws hws i

lemma run_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (ops : List Op) (ws : List Word) (hws : ∀ w ∈ ws, eval g w = 1) :
    ∀ w ∈ run ops ws, eval g w = 1 := by
  induction ops generalizing ws with
  | nil => exact hws
  | cons op ops ih =>
    apply ih
    intro w hw
    rcases List.mem_cons.mp hw with hw | hw
    · subst w; exact step_sound g hinv hrel ws hws op
    · exact hws w hw

def Bad (w : Word) : Prop :=
  w.length ∈ [2,4,6,8,16] ∧ (w ++ w.take 1).IsChain (· ≠ ·)
instance (w : Word) : Decidable (Bad w) := inferInstanceAs (Decidable (_ ∧ _))

lemma certificate_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1) (s : Word) (ops : List Op)
    (hc : Bad (get (run ops [s]) 0)) : eval g s ≠ 1 := by
  intro hs
  have hrun := run_sound g hinv hrel ops [s] (by simpa using hs)
  exact hbad _ hc (get_sound g _ hrun 0)


-- BEGIN GENERATED CERTIFICATES
-- All finite data are checked below by the Lean kernel.
def boundary : Word := [0,1,0,1,0,1,0,2,1,2,1,2,1,2,1,0,2,0,2,0,2,0,2,0,1,2,1,2,1,2,1,2]
def segment (i : Fin 32) (k : Fin 8) : Word :=
  ((boundary ++ boundary).drop i.val).take (2 * (k.val + 1))
def certificates : List (List Op) := [
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 3, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 3, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 3, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 3, .reduce 0, .reduce 0, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 3, .reduce 0, .reduce 0, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 1, .reduce 0, .reduce 0, .insert 0 0 3, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 0, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 3, .reduce 0, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 1, .reduce 0, .reduce 0, .insert 0 0 3, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 0, .reduce 0, .reduce 0, .insert 0 3 4, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 3, .reduce 0, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 1, .reduce 0, .reduce 0, .insert 0 0 3, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .base 0, .base 1, .base 2, .rotate 3 9, .reverse 0, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .reverse 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 1, .reduce 0, .reduce 0, .insert 0 3 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .insert 0 2 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .insert 0 2 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .insert 0 2 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 9, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 9, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 5, .reduce 0, .reduce 0, .rotate 0 4, .insert 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 5, .reduce 0, .reduce 0, .rotate 0 2, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 3, .insert 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0, .rotate 0 2, .insert 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0, .insert 0 3 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 4, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 6 4, .reduce 0, .reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 4, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 4 4, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 6, .base 0, .base 1, .base 2, .rotate 3 9, .reverse 0, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .reverse 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 4, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 4, .reduce 0, .reduce 0, .insert 0 3 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .insert 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .insert 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .insert 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .insert 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 1, .reduce 0, .insert 0 4 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 0, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .insert 0 4 0, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 3, .reduce 0, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 3, .reduce 0, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 3, .reduce 0, .reduce 0, .insert 0 0 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 3, .reduce 0, .reduce 0, .rotate 0 4, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 3, .reduce 0, .reduce 0, .rotate 0 2, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 3, .reduce 0, .reduce 0, .insert 0 6 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 3, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 3, .reduce 0, .reduce 0, .rotate 0 3, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 3 3, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 3 3, .reduce 0, .reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 2 3, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 3, .reduce 0, .reduce 0, .rotate 0 2, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 2 3, .reduce 0, .reduce 0, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 2 3, .reduce 0, .reduce 0, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 3, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 3, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 3, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 1 3, .reduce 0, .reduce 0, .insert 0 3 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 1 3, .reduce 0, .reduce 0, .insert 0 3 4, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0]
]
def certificate (i : Fin 32) (k : Fin 8) : List Op :=
  (certificates[i.val * 8 + k.val]?).getD []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_certificates_checked : ∀ (i : Fin 32) (k : Fin 8),
    Bad (get (run (certificate i k) [segment i k]) 0) := by decide

theorem no_short_even_segment {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1) (i : Fin 32) (k : Fin 8) :
    eval g (segment i k) ≠ 1 :=
  certificate_sound g hinv hrel hbad _ _ (all_certificates_checked i k)
-- END GENERATED CERTIFICATES


inductive RewriteOp where
  | rotate (n : Nat)
  | reduce
  | insert (n : Nat) (r : Fin 6)
  deriving DecidableEq

def rewriteWord (w : Word) : RewriteOp → Word
  | .rotate n => w.rotate n
  | .reduce => free w
  | .insert n r => insert w n r

def rewriteRun : List RewriteOp → Word → Word
  | [], w => w
  | op :: ops, w => rewriteRun ops (rewriteWord w op)

lemma eval_rotate_iff {Γ : Type*} [Group Γ] (g : Letter → Γ) (w : Word) (n : Nat) :
    eval g (w.rotate n) = 1 ↔ eval g w = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, eval_append]
  have he := congrArg (eval g) (List.take_append_drop (n % w.length) w)
  rw [eval_append] at he
  rw [← he]
  exact mul_eq_one_comm

lemma rewriteWord_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (w : Word) (op : RewriteOp) :
    eval g (rewriteWord w op) = 1 ↔ eval g w = 1 := by
  cases op with
  | rotate n => exact eval_rotate_iff g w n
  | reduce => rw [rewriteWord, eval_free g hinv]
  | insert n r =>
    simp only [rewriteWord, insert, eval_append, hrel, mul_one]
    rw [← eval_append, List.take_append_drop]

lemma rewriteRun_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (ops : List RewriteOp) (w : Word) :
    eval g (rewriteRun ops w) = 1 ↔ eval g w = 1 := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    exact (ih (rewriteWord w op)).trans (rewriteWord_sound g hinv hrel w op)

-- BEGIN GENERATED CLOSURE
def closureRewrite : List RewriteOp := [.reduce, .insert 0 3, .reduce, .reduce, .insert 2 4, .reduce, .reduce, .insert 1 5, .reduce, .reduce, .insert 0 4, .reduce, .reduce]
-- END GENERATED CLOSURE

theorem closure_checked : rewriteRun closureRewrite boundary = [] := by decide

theorem boundary_closes {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1) :
    eval g boundary = 1 := by
  apply (rewriteRun_sound g hinv hrel closureRewrite boundary).mp
  rw [closure_checked, eval_nil]

def forwardArc (i j : Fin 32) : Word :=
  (boundary.drop i.val).take (j.val - i.val)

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
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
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

theorem boundary_prefixes_injective {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length) :
    Function.Injective (fun i : Fin 32 => eval g (boundary.take i.val)) := by
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact prefix_ne_of_lt g hinv hrel hbad heven i j hij heq
  · exact prefix_ne_of_lt g hinv hrel hbad heven j i hji heq.symm


def edgeLetter (i : Fin 32) : Letter := (boundary[i.val]?).getD 0

lemma prefix_next : ∀ i : Fin 32,
    boundary.take (i.val + 1) = boundary.take i.val ++ [edgeLetter i] := by decide

lemma next_cases : ∀ i : Fin 32,
    ((i + 1).val = 0 ∧ i.val + 1 = 32) ∨
      boundary.take (i + 1).val = boundary.take (i.val + 1) := by decide

lemma prefix_next_eval {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (i : Fin 32) : eval g (boundary.take (i + 1).val) =
      eval g (boundary.take i.val) * g (edgeLetter i) := by
  have he := congrArg (eval g) (prefix_next i)
  simp only [eval_append, eval_cons, eval_nil, mul_one] at he
  rcases next_cases i with ⟨hz, he32⟩ | heq
  · rw [he32] at he
    have htake : boundary.take 32 = boundary := by decide
    rw [htake, boundary_closes g hinv hrel] at he
    simpa only [hz, List.take_zero, eval_nil] using he
  · exact (congrArg (eval g) heq).trans he

/-- The verified word produces a copy of C32 whenever its letters are graph steps. -/
theorem cycle32_of_word_conditions {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    SimpleGraph.cycleGraph 32 ⊑ G := by
  let f : Fin 32 → Γ := fun i => eval g (boundary.take i.val)
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
    intro i
    dsimp [f]
    rw [prefix_next_eval g hinv hrel]
    exact hstep _ _
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := boundary_prefixes_injective g hinv hrel hbad heven
  }⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

end Coxeter556Words

-- Source: Coxeter556Parity.lean
namespace Coxeter556Parity
open SimpleGraph

abbrev wordValue {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (w : List (Fin 3)) : Γ :=
  (w.map g).prod

@[simp] theorem value_nil {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) :
    wordValue g [] = 1 := rfl
@[simp] theorem value_cons {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (a : Fin 3)
    (w : List (Fin 3)) : wordValue g (a :: w) = g a * wordValue g w := rfl

/-- The walk traced by a word of right-multiplication steps. -/
def wordWalk {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (G : SimpleGraph Γ)
    (hstep : ∀ x a, G.Adj x (x * g a)) (x : Γ) :
    (w : List (Fin 3)) → G.Walk x (x * wordValue g w)
  | [] => (Walk.nil : G.Walk x x).copy rfl (by simp)
  | a :: w => ((wordWalk g G hstep (x * g a) w).cons (hstep x a)).copy rfl
      (by simp only [value_cons, mul_assoc])

@[simp] theorem wordWalk_length {Γ : Type*} [Group Γ] (g : Fin 3 → Γ)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a))
    (w : List (Fin 3)) (x : Γ) : (wordWalk g G hstep x w).length = w.length := by
  induction w generalizing x with
  | nil => rw [wordWalk, Walk.length_copy]; rfl
  | cons a w ih => erw [wordWalk, Walk.length_copy, Walk.length_cons, ih]; rfl

/-- Every identity word has even length in a bipartite graph. -/
theorem identity_even {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (G : SimpleGraph Γ)
    (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (w : List (Fin 3)) (hw : wordValue g w = 1) : Even w.length := by
  let q : G.Walk (1 : Γ) 1 := (wordWalk g G hstep 1 w).copy rfl (by simp [hw])
  have hq : Even q.length := SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip 1 q
  simpa only [q, Walk.length_copy, wordWalk_length] using hq

end Coxeter556Parity

-- Source: Coxeter556GraphBasics.lean
namespace Coxeter556Words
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

end Coxeter556Words

-- Source: Coxeter556GraphGirth.lean
namespace Coxeter556Words
open SimpleGraph Function

theorem identity_even_of_bipartite {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (w : Word) (hw : eval g w = 1) : Even w.length :=
  Coxeter556Parity.identity_even g G hstep hbip w hw

/-- Reduced words of length at most eight cannot close in a bipartite graph
with no cycles of lengths four, six, or eight. -/
theorem short_reduced_ne_one {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a))
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G)
    (h6 : ¬ cycleGraph 6 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G) :
    ∀ w : Word, 0 < w.length → w.length ≤ 8 → w.IsChain (· ≠ ·) → eval g w ≠ 1 := by
  have hmain : ∀ n : Nat, ∀ w : Word, w.length = n → 0 < n → n ≤ 8 →
      w.IsChain (· ≠ ·) → eval g w ≠ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hpos hn hchain hw
      have heven := identity_even_of_bipartite g G hstep hbip w hw
      rw [hlen] at heven
      have hn2 : 2 ≤ n := by obtain ⟨a, ha⟩ := heven; omega
      by_cases hnTwo : n = 2
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hnTwo)
        have hab : a ≠ b := by simpa using hchain
        have heq : g a = g b := by
          have hh : g a * g b = 1 := by simpa using hw
          exact mul_left_cancel ((hinv a).trans hh.symm)
        exact hab (hginj heq)
      · have hn3 : 3 ≤ n := by omega
        have hordered : ∀ i j : Fin n, i.val < j.val →
            eval g (w.take i.val) ≠ eval g (w.take j.val) := by
          intro i j hlt hij
          have hslice := eval_between_of_prefix_eq g w hlt.le hij
          have hsize := between_length w hlt.le (by omega : j.val ≤ w.length)
          have hslicechain : (between w i.val j.val).IsChain (· ≠ ·) :=
            (hchain.drop i.val).take (j.val - i.val)
          exact ih (j.val - i.val) (by omega) (between w i.val j.val) hsize
            (by omega) (by omega) hslicechain hslice
        have hprefix : Injective (fun i : Fin n => eval g (w.take i.val)) := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact hordered i j hlt hij
          · exact hordered j i hlt hij.symm
        have hcycle : cycleGraph n ⊑ G := by
          have hlen' : w.length = (n - 2) + 2 := by omega
          have hpref' : Injective (fun i : Fin ((n - 2) + 2) => eval g (w.take i.val)) := by
            intro i j hij
            let i' : Fin n := ⟨i.val, by omega⟩
            let j' : Fin n := ⟨j.val, by omega⟩
            have he : i' = j' := hprefix hij
            have hval : i.val = j.val := congrArg (fun k : Fin n => k.val) he
            exact Fin.ext hval
          have hc := cycle_copy_of_prefixes g w (n - 2) hlen' hw hpref' G hstep
          have heq : n - 2 + 2 = n := by omega
          rwa [heq] at hc
        obtain ⟨a, ha⟩ := heven
        have casesN : n = 4 ∨ n = 6 ∨ n = 8 := by omega
        rcases casesN with rfl | rfl | rfl
        · exact h4 hcycle
        · exact h6 hcycle
        · exact h8 hcycle
  intro w hp hn hc
  exact hmain w.length w rfl hp hn hc

end Coxeter556Words

-- Source: Coxeter556GraphSixteen.lean
namespace Coxeter556Words
open SimpleGraph

lemma cyclic_chain_double (w : Word) (hcyc : (w ++ w.take 1).IsChain (· ≠ ·)) :
    (w ++ w).IsChain (· ≠ ·) := by
  cases w with
  | nil => simp
  | cons a t =>
    have hc : (a :: t).IsChain (· ≠ ·) := hcyc.left_of_append
    apply hc.append hc
    simpa using (List.isChain_append.mp hcyc).2.2

lemma cyclic_complement_chain (w : Word)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·)) (i j : Nat)
    (hj : j ≤ w.length) : (w.drop j ++ w.take i).IsChain (· ≠ ·) := by
  have hd := (cyclic_chain_double w hcyc).drop j
  rw [List.drop_append_of_le_length hj] at hd
  have ht := hd.take ((w.drop j).length + i)
  rw [List.take_append, List.take_of_length_le (by omega : (w.drop j).length ≤ (w.drop j).length + i),
    Nat.add_sub_cancel_left] at ht
  exact ht

lemma sixteen_prefix_ne_of_lt {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (hlen : w.length = 16) (hw : eval g w = 1)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·))
    (hshort : ∀ t : Word, 0 < t.length → t.length ≤ 8 →
      t.IsChain (· ≠ ·) → eval g t ≠ 1)
    (i j : Fin 16) (hij : i.val < j.val) :
    eval g (w.take i.val) ≠ eval g (w.take j.val) := by
  intro heq
  have hi : i.val < w.length := hlen.symm ▸ i.isLt
  have hj : j.val < w.length := hlen.symm ▸ j.isLt
  by_cases hsmall : j.val - i.val ≤ 8
  · have hlen' := between_length w hij.le hj.le
    exact hshort (between w i.val j.val) (by rw [hlen']; omega)
      (by rwa [hlen']) ((hcyc.left_of_append.drop i.val).take (j.val - i.val))
      (eval_between_of_prefix_eq g w hij.le heq)
  · have hlen' : (w.drop j.val ++ w.take i.val).length = 16 - j.val + i.val := by
      simp only [List.length_append, List.length_drop, List.length_take, hlen]
      rw [Nat.min_eq_left i.isLt.le]
    have he := eval_complement_of_prefix_eq g w hw i.val j.val heq
    exact hshort (w.drop j.val ++ w.take i.val) (by rw [hlen']; omega)
      (by rw [hlen']; omega) (cyclic_complement_chain w hcyc i.val j.val hj.le) he

/-- A cyclically reduced closed sixteen-letter word gives a C16 when no nonempty
linearly reduced word of length at most eight is an identity. -/
theorem cycle16_of_no_short_word {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (hlen : w.length = 16) (hw : eval g w = 1)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·))
    (hshort : ∀ t : Word, 0 < t.length → t.length ≤ 8 →
      t.IsChain (· ≠ ·) → eval g t ≠ 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    cycleGraph 16 ⊑ G := by
  have hinj : Function.Injective (fun i : Fin 16 => eval g (w.take i.val)) := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact sixteen_prefix_ne_of_lt g w hlen hw hcyc hshort i j hij heq
    · exact sixteen_prefix_ne_of_lt g w hlen hw hcyc hshort j i hji heq.symm
  exact cycle_copy_of_prefixes g w 14 hlen hw hinj G hstep

end Coxeter556Words

-- Source: Coxeter556Girth.lean
namespace Coxeter556Words
open SimpleGraph Function

lemma no_bad_word_of_graph_girth {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h16 : ¬ cycleGraph 16 ⊑ G) :
    ∀ w, Bad w → eval g w ≠ 1 := by
  intro w hbad hw
  obtain ⟨hlen, hcyc⟩ := hbad
  have casesLen : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 ∨
      w.length = 8 ∨ w.length = 16 := by simpa using hlen
  have hs := short_reduced_ne_one g hinv hginj G hstep hbip h4 h6 h8
  rcases casesLen with hh | hh | hh | hh | hh
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact h16 (cycle16_of_no_short_word g w hh hw hcyc hs G hstep)

/-- The six oriented words follow from the three displayed pair relations. -/
lemma relators_of_pair_five_five_six {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1)
    (h01 : (g 0 * g 1)^5 = 1) (h12 : (g 1 * g 2)^5 = 1)
    (h02 : (g 0 * g 2)^6 = 1) : ∀ r, eval g (relator r) = 1 := by
  have h0 : eval g (relator 0) = 1 := by
    simpa [relator,eval,pow_succ,mul_assoc] using h01
  have h1 : eval g (relator 1) = 1 := by
    simpa [relator,eval,pow_succ,mul_assoc] using h12
  have h2 : eval g (relator 2) = 1 := by
    simpa [relator,eval,pow_succ,mul_assoc] using h02
  intro r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · change eval g (relator 3) = 1
    have hr : relator 3 = (relator 0).reverse := by decide
    rw [hr,eval_reverse g hinv,h0,inv_one]
  · change eval g (relator 4) = 1
    have hr : relator 4 = (relator 1).reverse := by decide
    rw [hr,eval_reverse g hinv,h1,inv_one]
  · change eval g (relator 5) = 1
    have hr : relator 5 = (relator 2).reverse := by decide
    rw [hr,eval_reverse g hinv,h2,inv_one]

/-- Distinct involutory steps with pair periods 5,5,6 force an actual C32
when C4, C6, C8 and C16 are absent in a bipartite graph. No finiteness,
connectedness, exact Cayley adjacency, or transitivity premise is needed. -/
theorem cycle32_of_pair_five_five_six {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (h01 : (g 0 * g 1)^5 = 1) (h12 : (g 1 * g 2)^5 = 1)
    (h02 : (g 0 * g 2)^6 = 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h16 : ¬ cycleGraph 16 ⊑ G) :
    cycleGraph 32 ⊑ G := by
  apply cycle32_of_word_conditions g hinv
    (relators_of_pair_five_five_six g hinv h01 h12 h02)
    (no_bad_word_of_graph_girth g hinv hginj G hstep hbip h4 h6 h8 h16)
    (identity_even_of_bipartite g G hstep hbip) G hstep

/-- The positive C16-or-C32 conclusion, without assuming either is absent. -/
theorem cycle16_or_cycle32_of_pair_five_five_six {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (h01 : (g 0 * g 1)^5 = 1) (h12 : (g 1 * g 2)^5 = 1)
    (h02 : (g 0 * g 2)^6 = 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) : cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact Or.inl h16
  · exact Or.inr (cycle32_of_pair_five_five_six g hinv hginj h01 h12 h02
      G hstep hbip h4 h6 h8 h16)

end Coxeter556Words



/-
# The involutory (5,6,6) Cayley family has a C16 or C32

The word/prefix and graph-girth infrastructure follows the checked round-four
(5,5,5) Cayley proof. This file independently proves and checks the new
(5,6,6) relator boundary and every collision certificate. All finite checks
use Lean kernel reduction. No finiteness or vertex transitivity is assumed.
The six oriented relators are AB5, BC6, AC6, BA5, CB6, CA6.
-/

-- Source: Coxeter566Words.lean
/- A checked finite word calculation for the involutory (5,6,6) presentation.
This is a Cayley subclass calculation, not a proof of the full girth-ten leaf.
The generic word and graph-copy infrastructure follows the checked round-four
(5,5,5) proof; the boundary and every collision certificate are independently
replaced and rechecked here. -/
namespace Coxeter566Words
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

/-- Six oriented relators: AB5, BC6, AC6, BA5, CB6, CA6. -/
def relator (i : Fin 6) : Word :=
  ![[0,1,0,1,0,1,0,1,0,1],
    [1,2,1,2,1,2,1,2,1,2,1,2],
    [0,2,0,2,0,2,0,2,0,2,0,2],
    [1,0,1,0,1,0,1,0,1,0],
    [2,1,2,1,2,1,2,1,2,1,2,1],
    [2,0,2,0,2,0,2,0,2,0,2,0]] i

def insert (w : Word) (n : Nat) (r : Fin 6) : Word :=
  w.take n ++ relator r ++ w.drop n

inductive Op where
  | base (r : Fin 6)
  | rotate (idx n : Nat)
  | reverse (idx : Nat)
  | multiply (idx jdx : Nat)
  | reduce (idx : Nat)
  | insert (idx pos : Nat) (r : Fin 6)
  deriving DecidableEq, Repr

def get (ws : List Word) (i : Nat) : Word := ws[i]?.getD []

def step (ws : List Word) : Op → Word
  | .base r => relator r
  | .rotate i n => (get ws i).rotate n
  | .reverse i => (get ws i).reverse
  | .multiply i j => get ws i ++ get ws j
  | .reduce i => free (get ws i)
  | .insert i n r => insert (get ws i) n r

def run : List Op → List Word → List Word
  | [], ws => ws
  | op :: ops, ws => run ops (step ws op :: ws)

lemma get_sound {Γ : Type*} [Group Γ] (g : Letter → Γ) (ws : List Word)
    (hws : ∀ w ∈ ws, eval g w = 1) (i : Nat) : eval g (get ws i) = 1 := by
  unfold get
  cases h : ws[i]? with
  | none => simp
  | some w => simp only [Option.getD_some]; exact hws w (List.mem_of_getElem? h)

lemma step_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (ws : List Word) (hws : ∀ w ∈ ws, eval g w = 1) (op : Op) :
    eval g (step ws op) = 1 := by
  cases op with
  | base r => exact hrel r
  | rotate i n => exact eval_rotate_one g _ (get_sound g ws hws i) n
  | reverse i => simp [step, eval_reverse g hinv, get_sound g ws hws i]
  | multiply i j => simp [step, get_sound g ws hws i, get_sound g ws hws j]
  | reduce i => simpa [step, eval_free g hinv] using get_sound g ws hws i
  | insert i n r =>
    simp only [step, insert, eval_append, hrel, mul_one]
    rw [← eval_append, List.take_append_drop]
    exact get_sound g ws hws i

lemma run_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (ops : List Op) (ws : List Word) (hws : ∀ w ∈ ws, eval g w = 1) :
    ∀ w ∈ run ops ws, eval g w = 1 := by
  induction ops generalizing ws with
  | nil => exact hws
  | cons op ops ih =>
    apply ih
    intro w hw
    rcases List.mem_cons.mp hw with hw | hw
    · subst w; exact step_sound g hinv hrel ws hws op
    · exact hws w hw

def Bad (w : Word) : Prop :=
  w.length ∈ [2,4,6,8,16] ∧ (w ++ w.take 1).IsChain (· ≠ ·)
instance (w : Word) : Decidable (Bad w) := inferInstanceAs (Decidable (_ ∧ _))

lemma certificate_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1) (s : Word) (ops : List Op)
    (hc : Bad (get (run ops [s]) 0)) : eval g s ≠ 1 := by
  intro hs
  have hrun := run_sound g hinv hrel ops [s] (by simpa using hs)
  exact hbad _ hc (get_sound g _ hrun 0)


-- BEGIN GENERATED CERTIFICATES
-- All finite data are checked below by the Lean kernel.
def boundary : Word := [0,2,0,2,0,2,0,2,0,2,0,1,0,2,0,2,0,2,0,2,0,2,0,1,2,1,2,1,2,1,2,1]
def segment (i : Fin 32) (k : Fin 8) : Word :=
  ((boundary ++ boundary).drop i.val).take (2 * (k.val + 1))
def certificates : List (List Op) := [
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 6, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 4, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 2, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 7 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 7 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 5, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 3, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 6 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 6 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 4, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 2, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 3, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 4 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 2, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 2 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 1 1, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 1 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 2 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 3 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 3 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 5, .reduce 0, .reduce 0, .insert 0 4 1, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 4, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 3 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 6 4, .reduce 0, .reduce 0, .insert 0 0 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 4, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 3 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 5 4, .reduce 0, .reduce 0, .rotate 0 4, .insert 0 3 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 5, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 4, .reduce 0, .reduce 0, .rotate 0 3, .insert 0 3 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 4, .reduce 0, .reduce 0, .rotate 0 4, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 4, .reduce 0, .reduce 0, .rotate 0 2, .insert 0 3 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 3, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 4, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 3 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 4, .reduce 0, .reduce 0, .rotate 0 2, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 4, .reduce 0, .reduce 0, .insert 0 3 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 1 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .insert 0 2 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 3 2, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .insert 0 4 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .rotate 0 1, .insert 0 3 2, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .insert 0 4 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 0 4, .reduce 0, .reduce 0, .insert 0 4 2, .reduce 0, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .rotate 0 9, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 3 1, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 1 1, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 9, .base 0, .base 1, .base 2, .reverse 3, .multiply 3 0, .reduce 0, .rotate 0 1, .reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 3 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0, .rotate 0 6, .insert 0 1 1, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 5 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 4 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 3 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 2 5, .reduce 0, .reduce 0],
  [.reduce 0, .rotate 0 1, .reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0],
  [.reduce 0, .insert 0 1 5, .reduce 0, .reduce 0]
]
def certificate (i : Fin 32) (k : Fin 8) : List Op :=
  (certificates[i.val * 8 + k.val]?).getD []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_certificates_checked : ∀ (i : Fin 32) (k : Fin 8),
    Bad (get (run (certificate i k) [segment i k]) 0) := by decide

theorem no_short_even_segment {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1) (i : Fin 32) (k : Fin 8) :
    eval g (segment i k) ≠ 1 :=
  certificate_sound g hinv hrel hbad _ _ (all_certificates_checked i k)
-- END GENERATED CERTIFICATES


inductive RewriteOp where
  | rotate (n : Nat)
  | reduce
  | insert (n : Nat) (r : Fin 6)
  deriving DecidableEq

def rewriteWord (w : Word) : RewriteOp → Word
  | .rotate n => w.rotate n
  | .reduce => free w
  | .insert n r => insert w n r

def rewriteRun : List RewriteOp → Word → Word
  | [], w => w
  | op :: ops, w => rewriteRun ops (rewriteWord w op)

lemma eval_rotate_iff {Γ : Type*} [Group Γ] (g : Letter → Γ) (w : Word) (n : Nat) :
    eval g (w.rotate n) = 1 ↔ eval g w = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, eval_append]
  have he := congrArg (eval g) (List.take_append_drop (n % w.length) w)
  rw [eval_append] at he
  rw [← he]
  exact mul_eq_one_comm

lemma rewriteWord_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (w : Word) (op : RewriteOp) :
    eval g (rewriteWord w op) = 1 ↔ eval g w = 1 := by
  cases op with
  | rotate n => exact eval_rotate_iff g w n
  | reduce => rw [rewriteWord, eval_free g hinv]
  | insert n r =>
    simp only [rewriteWord, insert, eval_append, hrel, mul_one]
    rw [← eval_append, List.take_append_drop]

lemma rewriteRun_sound {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (ops : List RewriteOp) (w : Word) :
    eval g (rewriteRun ops w) = 1 ↔ eval g w = 1 := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    exact (ih (rewriteWord w op)).trans (rewriteWord_sound g hinv hrel w op)

-- BEGIN GENERATED CLOSURE
def closureRewrite : List RewriteOp := [.reduce, .insert 0 5, .reduce, .reduce, .insert 2 5, .reduce, .reduce, .insert 0 1, .reduce, .reduce]
-- END GENERATED CLOSURE

theorem closure_checked : rewriteRun closureRewrite boundary = [] := by decide

theorem boundary_closes {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1) :
    eval g boundary = 1 := by
  apply (rewriteRun_sound g hinv hrel closureRewrite boundary).mp
  rw [closure_checked, eval_nil]

def forwardArc (i j : Fin 32) : Word :=
  (boundary.drop i.val).take (j.val - i.val)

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
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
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

theorem boundary_prefixes_injective {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length) :
    Function.Injective (fun i : Fin 32 => eval g (boundary.take i.val)) := by
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact prefix_ne_of_lt g hinv hrel hbad heven i j hij heq
  · exact prefix_ne_of_lt g hinv hrel hbad heven j i hji heq.symm


def edgeLetter (i : Fin 32) : Letter := (boundary[i.val]?).getD 0

lemma prefix_next : ∀ i : Fin 32,
    boundary.take (i.val + 1) = boundary.take i.val ++ [edgeLetter i] := by decide

lemma next_cases : ∀ i : Fin 32,
    ((i + 1).val = 0 ∧ i.val + 1 = 32) ∨
      boundary.take (i + 1).val = boundary.take (i.val + 1) := by decide

lemma prefix_next_eval {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (i : Fin 32) : eval g (boundary.take (i + 1).val) =
      eval g (boundary.take i.val) * g (edgeLetter i) := by
  have he := congrArg (eval g) (prefix_next i)
  simp only [eval_append, eval_cons, eval_nil, mul_one] at he
  rcases next_cases i with ⟨hz, he32⟩ | heq
  · rw [he32] at he
    have htake : boundary.take 32 = boundary := by decide
    rw [htake, boundary_closes g hinv hrel] at he
    simpa only [hz, List.take_zero, eval_nil] using he
  · exact (congrArg (eval g) heq).trans he

/-- The verified word produces a copy of C32 whenever its letters are graph steps. -/
theorem cycle32_of_word_conditions {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hrel : ∀ r, eval g (relator r) = 1)
    (hbad : ∀ w, Bad w → eval g w ≠ 1)
    (heven : ∀ w, eval g w = 1 → Even w.length)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    SimpleGraph.cycleGraph 32 ⊑ G := by
  let f : Fin 32 → Γ := fun i => eval g (boundary.take i.val)
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
    intro i
    dsimp [f]
    rw [prefix_next_eval g hinv hrel]
    exact hstep _ _
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := boundary_prefixes_injective g hinv hrel hbad heven
  }⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

end Coxeter566Words

-- Source: Coxeter566Parity.lean
namespace Coxeter566Parity
open SimpleGraph

abbrev wordValue {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (w : List (Fin 3)) : Γ :=
  (w.map g).prod

@[simp] theorem value_nil {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) :
    wordValue g [] = 1 := rfl
@[simp] theorem value_cons {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (a : Fin 3)
    (w : List (Fin 3)) : wordValue g (a :: w) = g a * wordValue g w := rfl

/-- The walk traced by a word of right-multiplication steps. -/
def wordWalk {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (G : SimpleGraph Γ)
    (hstep : ∀ x a, G.Adj x (x * g a)) (x : Γ) :
    (w : List (Fin 3)) → G.Walk x (x * wordValue g w)
  | [] => (Walk.nil : G.Walk x x).copy rfl (by simp)
  | a :: w => ((wordWalk g G hstep (x * g a) w).cons (hstep x a)).copy rfl
      (by simp only [value_cons, mul_assoc])

@[simp] theorem wordWalk_length {Γ : Type*} [Group Γ] (g : Fin 3 → Γ)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a))
    (w : List (Fin 3)) (x : Γ) : (wordWalk g G hstep x w).length = w.length := by
  induction w generalizing x with
  | nil => rw [wordWalk, Walk.length_copy]; rfl
  | cons a w ih => erw [wordWalk, Walk.length_copy, Walk.length_cons, ih]; rfl

/-- Every identity word has even length in a bipartite graph. -/
theorem identity_even {Γ : Type*} [Group Γ] (g : Fin 3 → Γ) (G : SimpleGraph Γ)
    (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (w : List (Fin 3)) (hw : wordValue g w = 1) : Even w.length := by
  let q : G.Walk (1 : Γ) 1 := (wordWalk g G hstep 1 w).copy rfl (by simp [hw])
  have hq : Even q.length := SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip 1 q
  simpa only [q, Walk.length_copy, wordWalk_length] using hq

end Coxeter566Parity

-- Source: Coxeter566GraphBasics.lean
namespace Coxeter566Words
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

end Coxeter566Words

-- Source: Coxeter566GraphGirth.lean
namespace Coxeter566Words
open SimpleGraph Function

theorem identity_even_of_bipartite {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (w : Word) (hw : eval g w = 1) : Even w.length :=
  Coxeter566Parity.identity_even g G hstep hbip w hw

/-- Reduced words of length at most eight cannot close in a bipartite graph
with no cycles of lengths four, six, or eight. -/
theorem short_reduced_ne_one {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a))
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G)
    (h6 : ¬ cycleGraph 6 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G) :
    ∀ w : Word, 0 < w.length → w.length ≤ 8 → w.IsChain (· ≠ ·) → eval g w ≠ 1 := by
  have hmain : ∀ n : Nat, ∀ w : Word, w.length = n → 0 < n → n ≤ 8 →
      w.IsChain (· ≠ ·) → eval g w ≠ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen hpos hn hchain hw
      have heven := identity_even_of_bipartite g G hstep hbip w hw
      rw [hlen] at heven
      have hn2 : 2 ≤ n := by obtain ⟨a, ha⟩ := heven; omega
      by_cases hnTwo : n = 2
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hnTwo)
        have hab : a ≠ b := by simpa using hchain
        have heq : g a = g b := by
          have hh : g a * g b = 1 := by simpa using hw
          exact mul_left_cancel ((hinv a).trans hh.symm)
        exact hab (hginj heq)
      · have hn3 : 3 ≤ n := by omega
        have hordered : ∀ i j : Fin n, i.val < j.val →
            eval g (w.take i.val) ≠ eval g (w.take j.val) := by
          intro i j hlt hij
          have hslice := eval_between_of_prefix_eq g w hlt.le hij
          have hsize := between_length w hlt.le (by omega : j.val ≤ w.length)
          have hslicechain : (between w i.val j.val).IsChain (· ≠ ·) :=
            (hchain.drop i.val).take (j.val - i.val)
          exact ih (j.val - i.val) (by omega) (between w i.val j.val) hsize
            (by omega) (by omega) hslicechain hslice
        have hprefix : Injective (fun i : Fin n => eval g (w.take i.val)) := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact hordered i j hlt hij
          · exact hordered j i hlt hij.symm
        have hcycle : cycleGraph n ⊑ G := by
          have hlen' : w.length = (n - 2) + 2 := by omega
          have hpref' : Injective (fun i : Fin ((n - 2) + 2) => eval g (w.take i.val)) := by
            intro i j hij
            let i' : Fin n := ⟨i.val, by omega⟩
            let j' : Fin n := ⟨j.val, by omega⟩
            have he : i' = j' := hprefix hij
            have hval : i.val = j.val := congrArg (fun k : Fin n => k.val) he
            exact Fin.ext hval
          have hc := cycle_copy_of_prefixes g w (n - 2) hlen' hw hpref' G hstep
          have heq : n - 2 + 2 = n := by omega
          rwa [heq] at hc
        obtain ⟨a, ha⟩ := heven
        have casesN : n = 4 ∨ n = 6 ∨ n = 8 := by omega
        rcases casesN with rfl | rfl | rfl
        · exact h4 hcycle
        · exact h6 hcycle
        · exact h8 hcycle
  intro w hp hn hc
  exact hmain w.length w rfl hp hn hc

end Coxeter566Words

-- Source: Coxeter566GraphSixteen.lean
namespace Coxeter566Words
open SimpleGraph

lemma cyclic_chain_double (w : Word) (hcyc : (w ++ w.take 1).IsChain (· ≠ ·)) :
    (w ++ w).IsChain (· ≠ ·) := by
  cases w with
  | nil => simp
  | cons a t =>
    have hc : (a :: t).IsChain (· ≠ ·) := hcyc.left_of_append
    apply hc.append hc
    simpa using (List.isChain_append.mp hcyc).2.2

lemma cyclic_complement_chain (w : Word)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·)) (i j : Nat)
    (hj : j ≤ w.length) : (w.drop j ++ w.take i).IsChain (· ≠ ·) := by
  have hd := (cyclic_chain_double w hcyc).drop j
  rw [List.drop_append_of_le_length hj] at hd
  have ht := hd.take ((w.drop j).length + i)
  rw [List.take_append, List.take_of_length_le (by omega : (w.drop j).length ≤ (w.drop j).length + i),
    Nat.add_sub_cancel_left] at ht
  exact ht

lemma sixteen_prefix_ne_of_lt {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (hlen : w.length = 16) (hw : eval g w = 1)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·))
    (hshort : ∀ t : Word, 0 < t.length → t.length ≤ 8 →
      t.IsChain (· ≠ ·) → eval g t ≠ 1)
    (i j : Fin 16) (hij : i.val < j.val) :
    eval g (w.take i.val) ≠ eval g (w.take j.val) := by
  intro heq
  have hi : i.val < w.length := hlen.symm ▸ i.isLt
  have hj : j.val < w.length := hlen.symm ▸ j.isLt
  by_cases hsmall : j.val - i.val ≤ 8
  · have hlen' := between_length w hij.le hj.le
    exact hshort (between w i.val j.val) (by rw [hlen']; omega)
      (by rwa [hlen']) ((hcyc.left_of_append.drop i.val).take (j.val - i.val))
      (eval_between_of_prefix_eq g w hij.le heq)
  · have hlen' : (w.drop j.val ++ w.take i.val).length = 16 - j.val + i.val := by
      simp only [List.length_append, List.length_drop, List.length_take, hlen]
      rw [Nat.min_eq_left i.isLt.le]
    have he := eval_complement_of_prefix_eq g w hw i.val j.val heq
    exact hshort (w.drop j.val ++ w.take i.val) (by rw [hlen']; omega)
      (by rw [hlen']; omega) (cyclic_complement_chain w hcyc i.val j.val hj.le) he

/-- A cyclically reduced closed sixteen-letter word gives a C16 when no nonempty
linearly reduced word of length at most eight is an identity. -/
theorem cycle16_of_no_short_word {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (w : Word) (hlen : w.length = 16) (hw : eval g w = 1)
    (hcyc : (w ++ w.take 1).IsChain (· ≠ ·))
    (hshort : ∀ t : Word, 0 < t.length → t.length ≤ 8 →
      t.IsChain (· ≠ ·) → eval g t ≠ 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) :
    cycleGraph 16 ⊑ G := by
  have hinj : Function.Injective (fun i : Fin 16 => eval g (w.take i.val)) := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact sixteen_prefix_ne_of_lt g w hlen hw hcyc hshort i j hij heq
    · exact sixteen_prefix_ne_of_lt g w hlen hw hcyc hshort j i hji heq.symm
  exact cycle_copy_of_prefixes g w 14 hlen hw hinj G hstep

end Coxeter566Words

-- Source: Coxeter566Girth.lean
namespace Coxeter566Words
open SimpleGraph Function

lemma no_bad_word_of_graph_girth {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h16 : ¬ cycleGraph 16 ⊑ G) :
    ∀ w, Bad w → eval g w ≠ 1 := by
  intro w hbad hw
  obtain ⟨hlen, hcyc⟩ := hbad
  have casesLen : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 ∨
      w.length = 8 ∨ w.length = 16 := by simpa using hlen
  have hs := short_reduced_ne_one g hinv hginj G hstep hbip h4 h6 h8
  rcases casesLen with hh | hh | hh | hh | hh
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact hs w (by omega) (by omega) hcyc.left_of_append hw
  · exact h16 (cycle16_of_no_short_word g w hh hw hcyc hs G hstep)

/-- The six oriented words follow from the three displayed pair relations. -/
lemma relators_of_pair_five_six_six {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1)
    (h01 : (g 0 * g 1)^5 = 1) (h12 : (g 1 * g 2)^6 = 1)
    (h02 : (g 0 * g 2)^6 = 1) : ∀ r, eval g (relator r) = 1 := by
  have h0 : eval g (relator 0) = 1 := by
    simpa [relator,eval,pow_succ,mul_assoc] using h01
  have h1 : eval g (relator 1) = 1 := by
    simpa [relator,eval,pow_succ,mul_assoc] using h12
  have h2 : eval g (relator 2) = 1 := by
    simpa [relator,eval,pow_succ,mul_assoc] using h02
  intro r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · change eval g (relator 3) = 1
    have hr : relator 3 = (relator 0).reverse := by decide
    rw [hr,eval_reverse g hinv,h0,inv_one]
  · change eval g (relator 4) = 1
    have hr : relator 4 = (relator 1).reverse := by decide
    rw [hr,eval_reverse g hinv,h1,inv_one]
  · change eval g (relator 5) = 1
    have hr : relator 5 = (relator 2).reverse := by decide
    rw [hr,eval_reverse g hinv,h2,inv_one]

/-- Distinct involutory steps with pair periods 5,6,6 force an actual C32
when C4, C6, C8 and C16 are absent in a bipartite graph. No finiteness,
connectedness, exact Cayley adjacency, or transitivity premise is needed. -/
theorem cycle32_of_pair_five_six_six {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (h01 : (g 0 * g 1)^5 = 1) (h12 : (g 1 * g 2)^6 = 1)
    (h02 : (g 0 * g 2)^6 = 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h16 : ¬ cycleGraph 16 ⊑ G) :
    cycleGraph 32 ⊑ G := by
  apply cycle32_of_word_conditions g hinv
    (relators_of_pair_five_six_six g hinv h01 h12 h02)
    (no_bad_word_of_graph_girth g hinv hginj G hstep hbip h4 h6 h8 h16)
    (identity_even_of_bipartite g G hstep hbip) G hstep

/-- The positive C16-or-C32 conclusion, without assuming either is absent. -/
theorem cycle16_or_cycle32_of_pair_five_six_six {Γ : Type*} [Group Γ] (g : Letter → Γ)
    (hinv : ∀ a, g a * g a = 1) (hginj : Injective g)
    (h01 : (g 0 * g 1)^5 = 1) (h12 : (g 1 * g 2)^6 = 1)
    (h02 : (g 0 * g 2)^6 = 1)
    (G : SimpleGraph Γ) (hstep : ∀ x a, G.Adj x (x * g a)) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) : cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact Or.inl h16
  · exact Or.inr (cycle32_of_pair_five_six_six g hinv hginj h01 h12 h02
      G hstep hbip h4 h6 h8 h16)

end Coxeter566Words


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro V _ _ G _ g hinv hrelations hbip h4 h6 h8 h16 hstep
  rcases hrelations with hfive | hother
  · exact CoxeterWords.cycle32_of_pair_fifth g hinv g.injective hfive G hstep hbip h4 h6 h8 h16
  · rcases hother with ⟨hab, hbc, hac⟩ | ⟨hab, hbc, hac⟩
    · exact Coxeter556Words.cycle32_of_pair_five_five_six g hinv g.injective hab hbc hac
        G hstep hbip h4 h6 h8 h16
    · exact Coxeter566Words.cycle32_of_pair_five_six_six g hinv g.injective hab hbc hac
        G hstep hbip h4 h6 h8 h16
