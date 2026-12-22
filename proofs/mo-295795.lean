import OMAStatements.S_mo_295795
import Mathlib

/-!
# Quantifier bounds and a two-lottery counterexample
Source: https://mathoverflow.net/questions/295795/complexity-of-vdash-mathbbp-when-mathbbp-is-a-class-definable-itera
Credit: @Cameron-Lyons

The first part implements alternating-block manipulations on syntax.
The second constructs a universal predicate via bounded computation
tables, using collection at bounded universal quantifiers. The last
part gives the bounded tests for the stages, computes the forcing
relation with explicit names, and diagonalizes against definitions
even with arbitrary set parameters.
-/

namespace OMA.S_mo_295795

open Classical Set Function

noncomputable section

/-! ## Pairing and Boolean values -/

section

variable {w : World}

lemma ZF.lp (h : ZF w) (x y : w.D) : w.L (w.p x y) = x :=
  (h.2.2.1 x y).1

lemma ZF.rp (h : ZF w) (x y : w.D) : w.R (w.p x y) = y :=
  (h.2.2.1 x y).2

lemma ZF.mup (h : ZF w) (x a b : w.D) : w.E x (w.up a b) ↔ x = a ∨ x = b :=
  h.1.2.2.2.1 a b x

lemma ZF.pnz (h : ZF w) (x y : w.D) : w.p x y ≠ w.z := by
  intro he
  apply h.2.1 (w.up x x)
  rw [← he]
  exact (h.mup _ _ _).mpr (.inl rfl)

lemma ZF.bit_iff (h : ZF w) (a : Prop) : w.bit a = w.p w.z w.z ↔ a := by
  by_cases ha : a
  · simp [World.bit,ha]
  · simp [World.bit,ha,(h.pnz _ _).symm]

lemma ZF.pinj (h : ZF w) (x y a b : w.D) :
    w.p x y = w.p a b ↔ x = a ∧ y = b := by
  refine ⟨fun he => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  exact ⟨by simpa only [h.lp] using congrArg w.L he,by simpa only [h.rp] using congrArg w.R he⟩

end

/-! ## Substitution into a bounded matrix -/

section

inductive Wire
  | src
  | fst (t : Wire)
  | snd (t : Wire)
  | tup (t u : Wire)

def Wire.eval (w : World) (x : w.D) : Wire → w.D
  | .src => x
  | .fst t => w.L (t.eval w x)
  | .snd t => w.R (t.eval w x)
  | .tup t u => w.p (t.eval w x) (u.eval w x)

def Wire.bind (a : Wire) : Wire → Wire
  | .src => a
  | .fst t => .fst (Wire.bind a t)
  | .snd t => .snd (Wire.bind a t)
  | .tup t u => .tup (Wire.bind a t) (Wire.bind a u)

def Wire.push (t : Wire) : Wire := .tup (.fst .src) (Wire.bind (.snd .src) t)

def Wire.term : Wire → B
  | .src => .arg
  | .fst t => .app .left t.term .arg
  | .snd t => .app .right t.term .arg
  | .tup t u => .app .pair t.term u.term

def substB : B → Wire → B
  | .arg, t => t.term
  | .app o f g, t => .app o (substB f t) (substB g t)
  | .all f g, t => .all (substB f t) (substB g t.push)

variable {w : World}

lemma Wire.bind_eval (t a : Wire) (x : w.D) :
    (Wire.bind a t).eval w x = t.eval w (a.eval w x) := by
  induction t <;> simp_all [bind,eval]

lemma Wire.push_eval (h : ZF w) (t : Wire) (x y : w.D) :
    t.push.eval w (w.p y x) = w.p y (t.eval w x) := by
  simp [push,eval,bind_eval,h.lp,h.rp]

lemma Wire.run_term (t : Wire) (x : w.D) : ev w t.term x = t.eval w x := by
  induction t <;> simp_all [term,ev,Op.run,eval]

lemma ev_sub (h : ZF w) (f : B) (t : Wire) (x : w.D) :
    ev w (substB f t) x = ev w f (t.eval w x) := by
  induction f generalizing t x with
  | arg => exact t.run_term x
  | app o f g hf hg => simp only [substB,ev,hf,hg]
  | all f g hf hg => simp only [substB,ev,hf,hg,Wire.push_eval h]

lemma holds_sub (h : ZF w) (f : B) (t : Wire) (x : w.D) :
    holds w (substB f t) x ↔ holds w f (t.eval w x) := by
  simp only [holds,ev_sub h]

end

section

def zeroB : B := .app .nil .arg .arg
def lB (a : B) := B.app .left a .arg
def rB (a : B) := B.app .right a .arg
def pB (a b : B) := B.app .pair a b
def eqB (a b : B) := B.app .eq a b
def memB (a b : B) := B.app .mem a b
def negB (a : B) := B.app .nand a a
def andB (a b : B) := negB (.app .nand a b)
def orB (a b : B) := B.app .nand (negB a) (negB b)
def exB (a b : B) := negB (.all a (negB b))

variable {w : World}

lemma ez (x : w.D) : ev w zeroB x = w.z := by simp only [zeroB,ev,Op.run]
lemma ea (x : w.D) : ev w .arg x = x := by rw [ev]
lemma el (a : B) (x : w.D) : ev w (lB a) x = w.L (ev w a x) := by simp only [lB,ev,Op.run]
lemma er (a : B) (x : w.D) : ev w (rB a) x = w.R (ev w a x) := by simp only [rB,ev,Op.run]
lemma ep (a b : B) (x : w.D) : ev w (pB a b) x = w.p (ev w a x) (ev w b x) := by
  simp only [pB,ev,Op.run]

lemma teq (h : ZF w) (a b : B) (x : w.D) :
    holds w (eqB a b) x ↔ ev w a x = ev w b x := by
  simp only [eqB,holds,ev,Op.run,h.bit_iff]

lemma tmem (h : ZF w) (a b : B) (x : w.D) :
    holds w (memB a b) x ↔ w.E (ev w a x) (ev w b x) := by
  simp only [memB,holds,ev,Op.run,h.bit_iff]

lemma tnand (h : ZF w) (a b : B) (x : w.D) :
    holds w (.app .nand a b) x ↔ ¬(holds w a x ∧ holds w b x) := by
  simp only [holds,ev,Op.run,h.bit_iff]

lemma tneg (h : ZF w) (a : B) (x : w.D) :
    holds w (negB a) x ↔ ¬holds w a x := by
  simp only [negB,tnand h,and_self]

lemma tand (h : ZF w) (a b : B) (x : w.D) :
    holds w (andB a b) x ↔ holds w a x ∧ holds w b x := by
  simp only [andB,tneg h,tnand h,not_not]

lemma tor (h : ZF w) (a b : B) (x : w.D) :
    holds w (orB a b) x ↔ holds w a x ∨ holds w b x := by
  rw [orB,tnand h,tneg h,tneg h]
  tauto

lemma tall (h : ZF w) (a b : B) (x : w.D) :
    holds w (.all a b) x ↔ ∀ y, w.E y (ev w a x) → holds w b (w.p y x) := by
  simp only [holds,ev,h.bit_iff]

lemma tex (h : ZF w) (a b : B) (x : w.D) :
    holds w (exB a b) x ↔ ∃ y, w.E y (ev w a x) ∧ holds w b (w.p y x) := by
  simp only [exB,tneg h,tall h,not_forall,not_not,exists_prop]

end

/-! ## Moving the input below quantifier blocks -/

section

def rewire : ℕ → B → Wire → B
  | 0, a, t => substB a t
  | n+1, a, t => rewire n a t.push

def liftB : ℕ → B → B
  | 0, a => negB (substB a (.snd .src))
  | n+1, a => liftB n a

def testB (c a b : B) := orB (andB c a) (andB (negB c) b)

def chooseB : ℕ → B → B → B → B
  | 0, c, a, b => testB c a b
  | n+1, c, a, b => chooseB n (substB c (.snd .src)) a b

variable {w : World}

lemma rewire_spec (h : ZF w) (n : ℕ) (a : B) (t : Wire) (x : w.D) :
    sigmaF w n (rewire n a t) x ↔ sigmaF w n a (t.eval w x) := by
  induction n generalizing t x with
  | zero => exact holds_sub h _ _ _
  | succ n ih => simp only [rewire,sigmaF,ih,Wire.push_eval h]

lemma lift_spec (h : ZF w) (n : ℕ) (a : B) (x : w.D) :
    sigmaF w (n+1) (liftB n a) x ↔ sigmaF w n a x := by
  induction n generalizing x with
  | zero =>
    simp only [liftB,sigmaF,tneg h,holds_sub h,Wire.eval,h.rp,not_not]
    exact ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨w.z,hp⟩⟩
  | succ n ih =>
    change (∃ y, ¬sigmaF w (n+1) (liftB n a) (w.p y x)) ↔ ∃ y, ¬sigmaF w n a (w.p y x)
    simp only [ih]

lemma minus_spec (h : ZF w) (n : ℕ) (a : B) (x : w.D) :
    sigmaF w (n+1) (rewire n a (.snd .src)) x ↔ ¬sigmaF w n a x := by
  rw [sigmaF]
  simp only [rewire_spec h,Wire.eval,h.rp]
  exact ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨w.z,hp⟩⟩

lemma choose_yes (h : ZF w) (n : ℕ) (c a b : B) (x : w.D) (hc : holds w c x) :
    sigmaF w n (chooseB n c a b) x ↔ sigmaF w n a x := by
  induction n generalizing x c with
  | zero => simp only [chooseB,testB,sigmaF,tor h,tand h,tneg h,hc,true_and,not_true,false_and,or_false]
  | succ n ih =>
    rw [chooseB,sigmaF,sigmaF]
    apply exists_congr
    intro y
    exact not_congr (ih _ _ (by simp only [holds_sub h,Wire.eval,h.rp,hc]))

lemma choose_no (h : ZF w) (n : ℕ) (c a b : B) (x : w.D) (hc : ¬holds w c x) :
    sigmaF w n (chooseB n c a b) x ↔ sigmaF w n b x := by
  induction n generalizing x c with
  | zero => simp only [chooseB,testB,sigmaF,tor h,tand h,tneg h,hc,false_and,not_false_eq_true,true_and,false_or]
  | succ n ih =>
    rw [chooseB,sigmaF,sigmaF]
    apply exists_congr
    intro y
    exact not_congr (ih _ _ (by simp only [holds_sub h,Wire.eval,h.rp,hc,not_false_eq_true]))

end

/-! ## Closure under connectives and projections -/

section

variable {w : World}

lemma two_at_once (h : ZF w) (n : ℕ) (b c : B) :
    ∃ r s, ∀ x,
      ((sigmaF w n b x ∧ sigmaF w n c x) ↔ sigmaF w n r x) ∧
      ((sigmaF w n b x ∨ sigmaF w n c x) ↔ sigmaF w n s x) := by
  induction n generalizing b c with
  | zero =>
    exact ⟨andB b c,orB b c,fun x => ⟨(tand h _ _ _).symm,(tor h _ _ _).symm⟩⟩
  | succ n ih =>
    let i := rewire n b (.tup (.fst (.fst .src)) (.snd .src))
    let j := rewire n c (.tup (.snd (.fst .src)) (.snd .src))
    obtain ⟨r,s,g⟩ := ih i j
    refine ⟨s,r,fun x => ?_⟩
    have ih1 (u : w.D) := (g (w.p u x)).1
    have ih2 (u : w.D) := (g (w.p u x)).2
    simp only [i,j,rewire_spec h,Wire.eval,h.lp,h.rp] at ih1 ih2
    simp only [sigmaF,← ih1,← ih2,not_or]
    constructor
    · constructor
      · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
        exact ⟨w.p u v,by rw [h.lp,h.rp]; exact ⟨hu,hv⟩⟩
      · rintro ⟨u,h1,h2⟩
        exact ⟨⟨_,h1⟩,⟨_,h2⟩⟩
    · constructor
      · rintro (⟨u,hu⟩|⟨v,hv⟩)
        · exact ⟨w.p u w.z,fun hc => hu (by simpa only [h.lp] using hc.1)⟩
        · exact ⟨w.p w.z v,fun hc => hv (by simpa only [h.rp] using hc.2)⟩
      · rintro ⟨u,hu⟩
        by_cases k : sigmaF w n b (w.p (w.L u) x)
        · exact .inr ⟨_,fun hx => hu ⟨k,hx⟩⟩
        · exact .inl ⟨_,k⟩

end

section

variable {w : World} {n : ℕ} {P Q : w.D → Prop}

lemma HasSigma.join (f : HasSigma w n P) (h : ZF w) (g : HasSigma w n Q) :
    HasSigma w n (fun x => P x ∧ Q x) := by
  obtain ⟨a,b,s⟩ := f
  obtain ⟨d,c,t⟩ := g
  obtain ⟨r,_,k⟩ := two_at_once h n
    (rewire n b (.tup (.fst (.fst .src)) (.snd .src)))
    (rewire n c (.tup (.snd (.fst .src)) (.snd .src)))
  refine ⟨w.p a d,r,fun x => ?_⟩
  simp only [s,t]
  rw [← (k _).1]
  simp only [rewire_spec h,Wire.eval,h.lp,h.rp]

lemma HasSigma.along (f : HasSigma w n P) (h : ZF w) (t : Wire) :
    HasSigma w n (fun x => P (Wire.eval w x t)) := by
  obtain ⟨a,b,s⟩ := f
  refine ⟨a,rewire n b (.tup (.fst .src) (.bind (.snd .src) t)),fun x => ?_⟩
  simp only [s,rewire_spec h,Wire.eval,Wire.bind_eval,h.lp,h.rp]

lemma HasSigma.existsBlock (f : HasSigma w (n+1) P) (h : ZF w) :
    HasSigma w (n+1) (fun x => ∃ y, P (w.p y x)) := by
  obtain ⟨a,b,s⟩ := f
  let t : Wire := .tup (.fst (.fst .src))
    (.tup (.fst (.snd .src)) (.tup (.snd (.fst .src)) (.snd (.snd .src))))
  refine ⟨a,rewire n b t,fun x => ?_⟩
  simp only [s,sigmaF,rewire_spec h,t,Wire.eval,h.lp,h.rp]
  constructor
  · rintro ⟨y,z,g⟩
    exact ⟨w.p z y,by simpa only [h.lp,h.rp]⟩
  · rintro ⟨u,g⟩
    exact ⟨w.R u,w.L u,g⟩

lemma HasSigma.pad (f : HasSigma w 1 P) (h : ZF w) (k : ℕ) :
    HasSigma w (k+1) P := by
  induction k with
  | zero => exact f
  | succ k ih =>
    obtain ⟨a,b,s⟩ := ih
    exact ⟨a,liftB (k+1) b,fun x => (s x).trans (lift_spec h _ _ _).symm⟩

lemma HasSigma.flip (f : HasSigma w n (fun x => ¬P x)) (h : ZF w) :
    HasSigma w (n+1) P := by
  obtain ⟨a,b,s⟩ := f
  refine ⟨a,rewire n b (.snd .src),fun x => ?_⟩
  rw [minus_spec h,← s,not_not]

end

/-! ## The upper bound for forcing -/

section

variable {w : World} {E N F : w.D → Prop} {k : ℕ}

lemma name_bound (h : ZF w) (t : HasSigma w 1 N)
    (u : HasSigma w (k+1) (fun x => ¬F x)) :
    HasSigma w (k+1) (fun x => ¬everyName w N F x) := by
  have g := (((t.pad h k).along h (.fst .src)).join h
    (u.along h (.tup (.fst (.snd .src)) (.tup (.fst .src) (.snd (.snd .src)))))).existsBlock h
  simpa only [everyName,not_forall,exists_prop,Wire.eval,h.lp,h.rp] using g

lemma dense_bound (h : ZF w) (e : HasSigma w 1 E) (t : HasSigma w 1 N)
    (u : HasSigma w (k+1) F) :
    HasSigma w (k+2) (fun x => ¬denseName w E N F x) := by
  let i : Wire := .tup (.fst (.snd .src)) (.fst (.fst .src))
  let j : Wire := .snd (.fst .src)
  let l : Wire := .tup (.fst (.fst .src)) (.tup j (.snd (.snd (.snd .src))))
  have inner := (((e.pad h k).along h i).join h
    (((t.pad h k).along h j).join h (u.along h l))).existsBlock h
  have flip {P : w.D → Prop} (f : HasSigma w (k+1) P) :
      HasSigma w (k+2) (fun x => ¬P x) := by
    apply HasSigma.flip _ h
    simpa only [not_not] using f
  have ans := (((e.pad h (k+1)).along h (.tup (.fst (.snd .src)) (.fst .src))).join h
    (flip inner)).existsBlock h
  simpa only [denseName,not_forall,exists_prop,i,j,l,Wire.eval,h.lp,h.rp] using ans

theorem quantifier_bound : UpperBound := by
  intro w E N M h e t m a n
  induction n using Nat.twoStepInduction with
  | zero => exact a
  | one => exact dense_bound h e t m
  | more n ih _ =>
    exact dense_bound h e t (HasSigma.flip (name_bound h t ih) h)

end

/-! ## Coding syntax in the ground model -/

section

def Op.num : Op → ℕ
  | .nil => 2
  | .left => 3
  | .right => 4
  | .pair => 5
  | .eq => 6
  | .mem => 7
  | .nand => 8

def tokenTag (w : World) : ℕ → w.D
  | 0 => w.z
  | n+1 => w.p (tokenTag w n) w.z

def tagB : ℕ → B
  | 0 => zeroB
  | n+1 => pB (tagB n) zeroB

def encode (w : World) : B → w.D
  | .arg => w.p w.z w.z
  | .app o a b => w.p (tokenTag w o.num) (w.p (encode w a) (encode w b))
  | .all a b => w.p (tokenTag w 1) (w.p (encode w a) (encode w b))

def ops : List Op := [.nil,.left,.right,.pair,.eq,.mem,.nand]

def opB (i x y v : B) : List Op → B
  | [] => negB (eqB .arg .arg)
  | o::s => orB (andB (eqB i (tagB o.num)) (eqB v (.app o x y))) (opB i x y v s)

variable {w : World}

lemma tag_eval (n : ℕ) (x : w.D) : ev w (tagB n) x = tokenTag w n := by
  induction n <;> simp_all only [tagB,tokenTag,ep,ez]

lemma tag_inj (h : ZF w) : Function.Injective (tokenTag w) := by
  intro m
  induction m with
  | zero =>
    rintro (_|n) he
    · rfl
    · exact False.elim (h.pnz _ _ he.symm)
  | succ m ih =>
    rintro (_|n) he
    · exact False.elim (h.pnz _ _ he)
    · exact congrArg Nat.succ (ih ((h.pinj _ _ _ _).mp he).1)

lemma num_inj : Function.Injective Op.num := by
  intro a b
  cases a <;> cases b <;> simp [Op.num]

lemma num_nz (o : Op) : o.num ≠ 0 := by cases o <;> decide
lemma num_no (o : Op) : o.num ≠ 1 := by cases o <;> decide

lemma op_spec (h : ZF w) (i a b v : B) (x : w.D) :
    holds w (opB i a b v ops) x ↔
      ∃ o : Op, ev w i x = tokenTag w o.num ∧ ev w v x = o.run w (ev w a x) (ev w b x) := by
  have aux (s : List Op) : holds w (opB i a b v s) x ↔
      ∃ o ∈ s, ev w i x = tokenTag w o.num ∧ ev w v x = o.run w (ev w a x) (ev w b x) := by
    induction s with
    | nil => simp [opB,tneg h,teq h]
    | cons o s ih =>
      rw [opB,tor h,tand h,teq h,teq h,tag_eval,ev,ih]
      simp [List.mem_cons,or_and_right,exists_or]
  rw [aux]
  have any (o : Op) : o ∈ ops := by cases o <;> simp [ops]
  simp only [any,true_and]

end

/-! ## Bounded verification of satisfaction tables -/

section

def label (w : World) (r : w.D) := w.L r
def inp (w : World) (r : w.D) := w.L (w.R r)
def out (w : World) (r : w.D) := w.R (w.R r)
def matchRow (w : World) (r e x : w.D) := label w r = e ∧ inp w r = x

def pass (w : World) (t e x : w.D) (p : Prop) :=
  ∃ r, w.E r t ∧ matchRow w r e x ∧ (out w r = w.p w.z w.z ↔ p)

def quantify (w : World) (t e x s v : w.D) : Prop :=
  (v = w.p w.z w.z ∧ ∀ y, w.E y s → pass w t e (w.p y x) True) ∨
  (v = w.z ∧ ∃ y, w.E y s ∧ pass w t e (w.p y x) False)

def step (w : World) (t e x v : w.D) : Prop :=
  (w.L e = w.z ∧ v = x) ∨
    ∃ r, w.E r t ∧ matchRow w r (w.L (w.R e)) x ∧
      ((w.L e = tokenTag w 1 ∧ quantify w t (w.R (w.R e)) x (out w r) v) ∨
      ∃ s, w.E s t ∧ matchRow w s (w.R (w.R e)) x ∧
        ∃ o : Op, w.L e = tokenTag w o.num ∧ v = o.run w (out w r) (out w s))

def good (w : World) (t : w.D) :=
  ∀ r, w.E r t → step w t (label w r) (inp w r) (out w r)

def cert (w : World) (t e x : w.D) :=
  good w t ∧ ∃ r, w.E r t ∧ matchRow w r e x

def inpB (r : B) := lB (rB r)
def outB (r : B) := rB (rB r)
def matchB (r e x : B) := andB (eqB (lB r) e) (eqB (inpB r) x)

def passB (t e x : Wire) (p : Bool) : B :=
  let a := eqB (outB (lB .arg)) (pB zeroB zeroB)
  exB t.term (andB (matchB (lB .arg) (Wire.bind (.snd .src) e).term (Wire.bind (.snd .src) x).term)
    (if p then a else negB a))

variable {w : World}

lemma match_spec (h : ZF w) (r e x : B) (a : w.D) :
    holds w (matchB r e x) a ↔ matchRow w (ev w r a) (ev w e a) (ev w x a) := by
  simp only [matchB,tand h,teq h,el,er,matchRow,label,inpB,inp]

lemma pass_spec (h : ZF w) (t e x : Wire) (p : Bool) (a : w.D) :
    holds w (passB t e x p) a ↔ pass w (t.eval w a) (e.eval w a) (x.eval w a) (p = true) := by
  cases p <;> simp [passB,tex h,tand h,match_spec h,Wire.run_term,Wire.bind_eval,Wire.eval,
    h.rp,h.lp,ea,el,er,ep,ez,tneg h,teq h,pass,outB,out]

end

section

def old (u : Wire) := Wire.bind (.snd .src) u
def headW := Wire.fst .src
def valueW := Wire.snd (.snd headW)

def quantifyB (t e x s v : Wire) :=
  orB (andB (eqB v.term (pB zeroB zeroB))
         (.all s.term (passB (old t) (old e) (.tup headW (old x)) true)))
      (andB (eqB v.term zeroB)
         (exB s.term (passB (old t) (old e) (.tup headW (old x)) false)))

def applyB (t i e x u v : Wire) :=
  exB t.term (andB (matchB headW.term (old e).term (old x).term)
      (opB (old i).term (old u).term valueW.term (old v).term ops))

def stepB (t e x v : Wire) :=
  orB (andB (eqB (lB e.term) zeroB) (eqB v.term x.term))
    (exB t.term (andB (matchB headW.term (old (.fst (.snd e))).term (old x).term)
      (orB
        (andB (eqB (lB (old e).term) (tagB 1))
          (quantifyB (old t) (old (.snd (.snd e))) (old x) valueW (old v)))
        (applyB (old t) (old (.fst e)) (old (.snd (.snd e))) (old x) valueW (old v)))))

def goodB (t : Wire) :=
  B.all t.term (stepB (old t) (.fst headW) (.fst (.snd headW)) valueW)

def certB (t e x : Wire) :=
  andB (goodB t) (exB t.term (matchB headW.term (old e).term (old x).term))

variable {w : World}

lemma old_spec (h : ZF w) (u : Wire) (a y : w.D) :
    (old u).eval w (w.p y a) = u.eval w a := by
  simp only [old,Wire.bind_eval,Wire.eval,h.rp]

lemma quantify_spec (h : ZF w) (t e x s v : Wire) (a : w.D) :
    holds w (quantifyB t e x s v) a ↔
      quantify w (t.eval w a) (e.eval w a) (x.eval w a) (s.eval w a) (v.eval w a) := by
  simp only [quantifyB,tor h,tand h,tall h,tex h,teq h,Wire.run_term,pass_spec h,quantify,
    headW,Wire.eval,old_spec h,ep,ez,h.lp,Bool.false_eq_true]

lemma apply_spec (h : ZF w) (t i e x u v : Wire) (a : w.D) :
    holds w (applyB t i e x u v) a ↔
      ∃ s, w.E s (t.eval w a) ∧ matchRow w s (e.eval w a) (x.eval w a) ∧
        ∃ o : Op, i.eval w a = tokenTag w o.num ∧ v.eval w a = o.run w (u.eval w a) (out w s) := by
  simp only [applyB,tex h,tand h,match_spec h,op_spec h,Wire.run_term,old_spec h,valueW,
    headW,Wire.eval,h.lp,out]

lemma step_spec (h : ZF w) (t e x v : Wire) (a : w.D) :
    holds w (stepB t e x v) a ↔ step w (t.eval w a) (e.eval w a) (x.eval w a) (v.eval w a) := by
  simp only [stepB,tor h,tand h,tex h,teq h,match_spec h,apply_spec h,quantify_spec h,
    tag_eval,ez,el,Wire.run_term,old_spec h,valueW,headW,Wire.eval,h.lp,step,out]

lemma good_spec (h : ZF w) (t : Wire) (a : w.D) :
    holds w (goodB t) a ↔ good w (t.eval w a) := by
  simp only [goodB,tall h,step_spec h,old_spec h,Wire.run_term,valueW,headW,Wire.eval,
    h.lp,good,label,inp,out]

lemma cert_spec (h : ZF w) (t e x : Wire) (a : w.D) :
    holds w (certB t e x) a ↔ cert w (t.eval w a) (e.eval w a) (x.eval w a) := by
  simp only [certB,tand h,good_spec h,tex h,match_spec h,Wire.run_term,old_spec h,headW,Wire.eval,h.lp,cert]

end

/-! ## Soundness of tables -/

section

variable {w : World} {t : w.D}

lemma read_step (g : good w t) {r e x : w.D} (m : w.E r t) (k : matchRow w r e x) :
    step w t e x (out w r) := by
  rw [← k.1,← k.2]
  exact g r m

lemma nz_tag (h : ZF w) (n : ℕ) (hn : n ≠ 0) : tokenTag w n ≠ w.z :=
  fun he => hn (tag_inj h (show tokenTag w n = tokenTag w 0 from he))

lemma sound (h : ZF w) (g : good w t) (b : B) (r x : w.D)
    (m : w.E r t) (k : matchRow w r (encode w b) x) : out w r = ev w b x := by
  induction b generalizing r x with
  | arg =>
    have a := read_step g m k
    simp only [step,encode,h.lp] at a
    rcases a with ⟨_,e⟩|⟨s,_,_,hh⟩
    · exact e
    rcases hh with ⟨e,_⟩|⟨u,_,_,o,e,_⟩
    · exact False.elim (nz_tag h 1 (by decide) e.symm)
    · exact False.elim (nz_tag h _ (num_nz o) e.symm)
  | app o f d ih jh =>
    have a := read_step g m k
    simp only [step,encode,h.lp,h.rp] at a
    rcases a with ⟨e,_⟩|⟨s,ms,ks,hh⟩
    · exact False.elim (nz_tag h _ (num_nz o) e)
    rcases hh with ⟨e,_⟩|⟨u,mu,ku,p,e,v⟩
    · exact False.elim (num_no o (tag_inj h e))
    have he : o = p := num_inj (tag_inj h e)
    subst p
    rw [v,ih _ _ ms ks,jh _ _ mu ku,ev]
  | all f d ih jh =>
    have a := read_step g m k
    simp only [step,encode,h.lp,h.rp] at a
    rcases a with ⟨e,_⟩|⟨s,ms,ks,hh⟩
    · exact False.elim (nz_tag h 1 (by decide) e)
    rcases hh with ⟨_,q⟩|⟨u,_,_,o,e,_⟩
    · rw [ih _ _ ms ks] at q
      rw [ev,World.bit]
      rcases q with ⟨e,hy⟩|⟨e,y,my,v,mv,kv,nv⟩
      · rw [if_pos]
        · exact e
        intro y my
        obtain ⟨v,mv,kv,vv⟩ := hy y my
        rw [← jh _ _ mv kv]
        exact vv.mpr trivial
      · rw [if_neg]
        · exact e
        intro hy
        exact nv.mp ((jh _ _ mv kv).trans (hy y my))
    · exact False.elim (num_no o (tag_inj h e.symm))

end

/-! ## Building and combining certificates -/

section

variable {w : World}

def part (w : World) (t u : w.D) := ∀ r, w.E r t → w.E r u

variable {t u : w.D}

lemma pass_mono (le : part w t u) {e x : w.D} {p : Prop} (hp : pass w t e x p) :
    pass w u e x p := by
  obtain ⟨r,hr,he⟩ := hp
  exact ⟨r,le r hr,he⟩

lemma step_mono (le : part w t u) {e x v : w.D} (hs : step w t e x v) :
    step w u e x v := by
  rcases hs with a|⟨r,mr,kr,a⟩
  · exact .inl a
  refine .inr ⟨r,le r mr,kr,?_⟩
  rcases a with ⟨i,q⟩|⟨s,ms,k⟩
  · refine .inl ⟨i,?_⟩
    rcases q with ⟨a,b⟩|⟨a,y,my,b⟩
    · exact .inl ⟨a,fun y my => pass_mono le (b y my)⟩
    · exact .inr ⟨a,y,my,pass_mono le b⟩
  · exact .inr ⟨s,le s ms,k⟩

lemma union_eq (h : ZF w) (c : w.D) :
    ∃ u, ∀ r, w.E r u ↔ ∃ a, w.E a c ∧ w.E r a := h.1.2.2.2.2.1 c

lemma merge (h : ZF w) (c : w.D) (hc : ∀ t, w.E t c → good w t) :
    ∃ u, good w u ∧ ∀ t, w.E t c → part w t u := by
  obtain ⟨u,hu⟩ := union_eq h c
  have le : ∀ t, w.E t c → part w t u :=
    fun t mt r mr => (hu r).mpr ⟨t,mt,mr⟩
  refine ⟨u,?_,le⟩
  intro r mr
  obtain ⟨t,mt,hr⟩ := (hu _).mp mr
  exact step_mono (le t mt) (hc t mt r hr)

lemma combine (h : ZF w) (gt : good w t) (gu : good w u) :
    ∃ a, good w a ∧ part w t a ∧ part w u a := by
  have g : ∀ s, w.E s (w.up t u) → good w s := by
    intro s ms
    rcases (h.mup _ _ _).mp ms with rfl|rfl <;> assumption
  obtain ⟨a,ga,le⟩ := merge h _ g
  exact ⟨a,ga,le t ((h.mup _ _ _).mpr (.inl rfl)),le u ((h.mup _ _ _).mpr (.inr rfl))⟩

lemma attach (h : ZF w) (gt : good w t) {e x v : w.D} (hs : step w t e x v) :
    ∃ u, cert w u e x := by
  let r := w.p e (w.p x v)
  let s := w.up r r
  have mr : w.E r s := (h.mup _ _ _).mpr (.inl rfl)
  obtain ⟨a,ha⟩ := union_eq h (w.up t s)
  have le : part w t a := fun y my =>
    (ha y).mpr ⟨t,(h.mup _ _ _).mpr (.inl rfl),my⟩
  refine ⟨a,?_,r,(ha _).mpr ⟨s,(h.mup _ _ _).mpr (.inr rfl),mr⟩,?_⟩
  · intro y my
    obtain ⟨b,mb,yb⟩ := (ha _).mp my
    apply step_mono le
    rcases (h.mup _ _ _).mp mb with rfl|rfl
    · exact gt y yb
    · have he : y = r := by simpa only [s,h.mup,or_self] using yb
      simpa only [he,r,label,inp,out,h.lp,h.rp] using hs
  · simp only [matchRow,label,inp,r,h.lp,h.rp,and_self]

end

section

variable {w : World}

def gatherTest := certB headW (.fst (.snd (.snd .src)))
  (.tup (.fst (.snd .src)) (.snd (.snd (.snd .src))))

lemma gather_spec (h : ZF w) (t e x y : w.D) :
    holds w gatherTest (w.p t (w.p y (w.p e x))) ↔ cert w t e (w.p y x) := by
  simp only [gatherTest,cert_spec h,headW,Wire.eval,h.lp,h.rp]

lemma gather (h : ZF w) (s e x : w.D)
    (ih : ∀ y : w.D, ∃ t, cert w t e (w.p y x)) :
    ∃ u, good w u ∧ ∀ y, w.E y s → ∃ r, w.E r u ∧ matchRow w r e (w.p y x) := by
  obtain ⟨c,hc,cc⟩ := h.2.2.2.2 gatherTest s (w.p e x) (by
    intro y _
    obtain ⟨t,ht⟩ := ih y
    exact ⟨t,(gather_spec h _ _ _ _).mpr ht⟩)
  have good_c : ∀ t, w.E t c → good w t := by
    intro t mt
    obtain ⟨y,_,hy⟩ := cc t mt
    exact ((gather_spec h _ _ _ _).mp hy).1
  obtain ⟨u,gu,le⟩ := merge h c good_c
  refine ⟨u,gu,?_⟩
  intro y my
  obtain ⟨t,mt,ct⟩ := hc y my
  obtain ⟨r,mr,kr⟩ := ((gather_spec h _ _ _ _).mp ct).2
  exact ⟨r,le t mt _ mr,kr⟩

lemma quantify_make (h : ZF w) (u s x : w.D) (b : B) (g : good w u)
    (rows : ∀ y, w.E y s → ∃ r, w.E r u ∧ matchRow w r (encode w b) (w.p y x)) :
    ∃ v, quantify w u (encode w b) x s v := by
  by_cases he : ∀ y, w.E y s → holds w b (w.p y x)
  · refine ⟨w.p w.z w.z,.inl ⟨rfl,?_⟩⟩
    intro y my
    obtain ⟨r,mr,kr⟩ := rows y my
    exact ⟨r,mr,kr,fun _ => trivial,fun _ => (sound h g b r _ mr kr).trans (he y my)⟩
  push Not at he
  obtain ⟨y,my,hy⟩ := he
  obtain ⟨r,mr,kr⟩ := rows y my
  exact ⟨w.z,.inr ⟨rfl,y,my,r,mr,kr,fun he => hy ((sound h g b r _ mr kr).symm.trans he),
    False.elim⟩⟩

lemma complete (h : ZF w) (b : B) (x : w.D) :
    ∃ t, cert w t (encode w b) x := by
  induction b generalizing x with
  | arg =>
    have g : good w w.z := fun y my => False.elim (h.2.1 y my)
    apply attach h g (v := x)
    exact Or.inl ⟨h.lp _ _,rfl⟩
  | app o a b ha hb =>
    obtain ⟨t,gt,r,mr,kr⟩ := ha x
    obtain ⟨u,gu,s,ms,ks⟩ := hb x
    obtain ⟨i,gi,lt,lu⟩ := combine h gt gu
    apply attach h gi (v := o.run w (out w r) (out w s))
    simp only [encode,step,h.lp,h.rp]
    exact .inr ⟨r,lt r mr,kr,.inr ⟨s,lu s ms,ks,o,rfl,rfl⟩⟩
  | all a b ha hb =>
    obtain ⟨t,gt,r,mr,kr⟩ := ha x
    obtain ⟨u,gu,rows⟩ := gather h (out w r) (encode w b) x (fun y => hb _)
    obtain ⟨i,gi,lt,lu⟩ := combine h gt gu
    obtain ⟨v,q⟩ := quantify_make h i (out w r) x b gi (by
      intro y my
      obtain ⟨s,ms,ks⟩ := rows y my
      exact ⟨s,lu s ms,ks⟩)
    apply attach h gi (v := v)
    simp only [encode,step,h.lp,h.rp]
    exact .inr ⟨r,lt r mr,kr,.inl ⟨trivial,q⟩⟩

end

/-! ## A universal predicate for each positive level -/

section

/-- A witness encodes both the set chosen by the existential and a
table for the computation of the bounded matrix on that assignment. -/
def refuteB : B :=
  negB (andB (goodB (.fst headW))
    (passB (.fst headW) (.fst (.snd .src))
      (.tup (.snd headW) (.snd (.snd .src))) false))

def universal : ℕ → B
  | 0 => refuteB
  | n+1 => rewire (n+1) (universal n)
      (.tup (.fst (.snd .src)) (.tup headW (.snd (.snd .src))))

variable {w : World}

lemma refute_spec (h : ZF w) (u c x : w.D) :
    (¬holds w refuteB (w.p u (w.p c x))) ↔
      good w (w.L u) ∧ pass w (w.L u) c (w.p (w.R u) x) False := by
  simp only [refuteB,tneg h,tand h,good_spec h,pass_spec h,headW,Wire.eval,
    h.lp,h.rp,Bool.false_eq_true,not_not]

lemma univ_one (h : ZF w) (b : B) (x : w.D) :
    sigmaF w 1 refuteB (w.p (encode w b) x) ↔ sigmaF w 1 b x := by
  simp only [sigmaF,refute_spec h]
  constructor
  · rintro ⟨u,g,r,mr,kr,nr⟩
    exact ⟨w.R u,fun hx => nr.mp ((sound h g b _ _ mr kr).trans hx)⟩
  · rintro ⟨y,hy⟩
    obtain ⟨t,gt,r,mr,kr⟩ := complete h b (w.p y x)
    refine ⟨w.p t y,?_⟩
    rw [h.lp,h.rp]
    exact ⟨gt,r,mr,kr,fun hv => hy ((sound h gt b r _ mr kr).symm.trans hv),False.elim⟩

lemma univ_spec (h : ZF w) (n : ℕ) (b : B) (x : w.D) :
    sigmaF w (n+1) (universal n) (w.p (encode w b) x) ↔ sigmaF w (n+1) b x := by
  induction n generalizing x with
  | zero => exact univ_one h _ _
  | succ n ih =>
    rw [universal,sigmaF,sigmaF]
    apply exists_congr
    intro y
    rw [rewire_spec h]
    simp only [headW,Wire.eval,h.rp,h.lp,ih]

end

/-! ## Ground codes of finite collapse conditions -/

section

variable {w : World} {H : w.D} {num : ℕ → w.D} {graph : Word w H → w.D}

lemma numeral_lt (g : Ground w H num graph) {i j : ℕ} (l : i < j) :
    w.E (num i) (num j) := by
  induction j with
  | zero => exact False.elim ((Nat.not_lt_zero i) l)
  | succ k ih =>
    rw [g.2.2.2.1]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|f
    · exact .inr (congrArg num e)
    · exact .inl (ih f)

lemma Ground.ninj (g : Ground w H num graph) : Injective num := by
  have h : ∀ x, ¬w.E x x := by
    intro x
    induction x using g.2.1.induction with
    | h x ih => exact fun hx => ih x hx hx
  intro i j e
  rcases lt_trichotomy i j with l|rfl|l
  · have ha := numeral_lt g l
    rw [e] at ha
    exact (h _ ha).elim
  · rfl
  · have ha := numeral_lt g l
    rw [e] at ha
    exact (h _ ha).elim

lemma Ground.entry (g : Ground w H num graph) (s : Word w H) (n : ℕ) (h : Letter w H) :
    w.E (w.p (num n) h.val) (graph s) ↔ s[n]? = some h := by
  rw [g.2.2.2.2.1]
  constructor
  · rintro ⟨i,k,hi,e⟩
    obtain ⟨ei,ek⟩ := (g.1.pinj _ _ _ _).mp e
    have : n = i := g.ninj ei
    have : h = k := Subtype.ext ek
    subst i k
    exact hi
  · exact fun hn => ⟨n,h,hn,rfl⟩

lemma Ground.empty (g : Ground w H num graph) (s : Word w H) :
    graph s = w.z ↔ s = [] := by
  constructor
  · intro e
    cases s with
    | nil => rfl
    | cons h t =>
      have ha := (g.entry (h :: t) 0 h).mpr rfl
      exact (g.1.2.1 _ (e ▸ ha)).elim
  · rintro rfl
    apply g.1.1.2.2.1
    intro a
    simp [g.2.2.2.2.1,g.1.2.1]

lemma entry_mono {s t : Word w H} (h : s <+: t) {i : ℕ} {k : Letter w H}
    (e : s[i]? = some k) : t[i]? = some k := by
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact List.prefix_iff_getElem?.mp h i l

lemma Ground.sub (g : Ground w H num graph) (s t : Word w H) :
    (∀ a, w.E a (graph s) → w.E a (graph t)) ↔ s <+: t := by
  constructor
  · intro hp
    apply List.prefix_iff_getElem?.mpr
    intro i l
    exact (g.entry _ _ _).mp (hp _ ((g.entry _ _ _).mpr (List.getElem?_eq_getElem l)))
  · intro hp a ha
    obtain ⟨i,k,e,rfl⟩ := (g.2.2.2.2.1 _ _).mp ha
    exact (g.entry _ _ _).mpr (entry_mono hp e)

end

/-! ## The bounded validity test -/

section

variable {w : World} {H : w.D} {num : ℕ → w.D} {graph : Word w H → w.D}
variable [LinearOrder w.D] {seg : w.D → w.D}

def closedB (t : B) := rB (lB t)
def firstB (t : B) := lB (rB t)
def secondB (t : B) := lB (rB (rB t))
def wordB (t : B) := rB (rB (rB t))
def checksB (b : B) : B :=
  exB (closedB .arg) (substB b (.tup (.fst .src)
    (.tup (.snd (.fst (.snd (.snd (.snd .src))))) (.snd (.fst (.snd (.snd .src)))))))
def validB (b : B) : B :=
  let i := firstB .arg
  let j := secondB .arg
  let s := closedB .arg
  andB (orB (eqB i zeroB) (memB (rB i) s))
    (andB (orB (eqB j zeroB)
      (andB (negB (eqB i zeroB)) (memB (pB (rB i) (rB j)) s)))
     (orB (eqB (wordB .arg) zeroB)
       (andB (negB (eqB i zeroB)) (andB (negB (eqB j zeroB)) (checksB b)))))

lemma check_spec (h : ZF w) (k : Clock w seg) (b : B) (c : Node w H) :
    holds w (checksB b) (recordAt seg graph c) ↔
      ∃ z, z ≤ c.cut ∧ holds w b (w.p z (w.p (w.R (tag w c.second)) (w.R (tag w c.first)))) := by
  simp only [checksB,tex h,closedB,er,el,ea,recordAt,h.lp,h.rp,k.2.1,
    holds_sub h,Wire.eval]

lemma valid_spec (g : Ground w H num graph) (k : Clock w seg) (b : B) (c : Node w H) :
    legal b c ↔ holds w (validB b) (recordAt seg graph c) := by
  have h := g.1
  simp only [validB,tand h,tor h,teq h,tmem h,tneg h,check_spec h k]
  rcases c with ⟨t,i,j,v⟩
  cases i <;> cases j <;>
    simp [legal,firstB,secondB,closedB,wordB,recordAt,el,er,ep,ez,ea,tag,h.lp,h.rp,
      h.pnz,k.2.1,g.empty]

end

/-! ## The bounded strengthening test -/

section

variable {w : World} {H : w.D} {num : ℕ → w.D} {graph : Word w H → w.D}
variable [LinearOrder w.D] {seg : w.D → w.D}

def keepB (s i j stamp : B) : B :=
  orB (eqB i j) (andB (eqB i zeroB)
    (orB (eqB j zeroB) (negB (memB stamp s))))

def extendsB : B :=
  let c := lB .arg
  let d := rB .arg
  andB (memB (lB (lB c)) (closedB d))
    (andB (keepB (closedB c) (firstB c) (firstB d) (rB (firstB d)))
      (andB (orB (eqB (firstB d) zeroB)
        (keepB (closedB c) (secondB c) (secondB d)
          (pB (rB (firstB d)) (rB (secondB d)))))
        (.all (wordB c) (memB (lB .arg) (wordB (rB (rB .arg)))))))

lemma keep_tag (h : ZF w) (t : w.D) (f : w.D → w.D) (i j : Option w.D) :
    (tag w i = tag w j ∨ tag w i = w.z ∧
      (tag w j = w.z ∨ ¬f (w.R (tag w j)) ≤ t)) ↔ retain (w := w) t f i j := by
  cases i <;> cases j <;> simp [tag,retain,h.pnz,h.pinj,h.rp,eq_comm (a := w.z)]

lemma extends_spec (g : Ground w H num graph) (k : Clock w seg) (c d : Node w H) :
    stronger c d ↔ holds w extendsB (w.p (recordAt seg graph c) (recordAt seg graph d)) := by
  have h := g.1
  simp only [extendsB,keepB,tand h,tor h,teq h,tmem h,tneg h,tall h,firstB,secondB,closedB,
    wordB,el,er,ep,ea,ez,recordAt,h.lp,h.rp,k.2.1,g.sub]
  unfold stronger
  apply and_congr_right
  intro _
  apply and_congr (keep_tag h c.cut id c.first d.first).symm
  apply and_congr_left
  intro _
  rw [keep_tag h c.cut (w.p (w.R (tag w d.first)))]
  cases d.first <;> simp [tag,h.pnz,h.rp]

lemma stage_tests (g : Ground w H num graph) (k : Clock w seg) (b : B) :
    boundedStages seg graph b :=
  ⟨⟨validB b,valid_spec g k b⟩,⟨extendsB,extends_spec g k⟩⟩

end

/-! ## Choosing the second marker -/

section

variable {w : World} {H : w.D} {num : ℕ → w.D} {graph : Word w H → w.D}
variable [LinearOrder w.D] {seg : w.D → w.D} {b : B} {x y : w.D}

lemma legal_start (w : World) [LinearOrder w.D] (b : B) (H x : w.D) :
    legal b (startAt w H x) := by simp [legal,startAt]

lemma same_node (c : Node w H) : stronger c c :=
  ⟨le_rfl,.inl rfl,fun _ _ => .inl rfl,List.prefix_refl _⟩

lemma first_kept {c d : Node w H} (l : stronger c d) (e : c.first = some x) :
    d.first = some x := by
  rcases l.2.1 with h | ⟨h,_⟩
  · exact h.symm.trans e
  · simp [e] at h

lemma second_kept {c d : Node w H} (l : stronger c d) (e : c.first = some x)
    (f : c.second = some y) : d.second = some y := by
  rcases l.2.2.1 x (first_kept l e) with h | ⟨h,_⟩
  · exact h.symm.trans f
  · simp [f] at h

lemma arm_legal (k : Clock w seg) (b : B) (H x y : w.D) :
    legal b (⟨w.p x y,some x,some y,[]⟩ : Node w H) := by
  simp [legal,(k.2.2.1 x y).1.le]

lemma reach_arm (k : Clock w seg) (H x y : w.D) :
    stronger (startAt w H x) ⟨w.p x y,some x,some y,[]⟩ := by
  simp [stronger,retain,startAt,(k.2.2.1 x y).1,(k.2.2.1 x y).1.le]

lemma arm_dense (k : Clock w seg) {c : Node w H} (hc : legal b c) (e : c.first = some x) :
    ∃ (d : Node w H) (y : w.D), legal b d ∧ stronger c d ∧
      d.first = some x ∧ d.second = some y := by
  cases f : c.second with
  | some y => exact ⟨c,y,hc,same_node c,e,f⟩
  | none =>
    have hv : c.word = [] := by
      rcases hc.2.2 with hv|⟨_,_,_,e',_⟩
      · exact hv
      · simp [f] at e'
    refine ⟨_,c.cut,arm_legal k b H x c.cut,?_,rfl,rfl⟩
    simp [stronger,retain,e,f,hv,(k.2.2.1 x c.cut).2,(k.2.2.1 x c.cut).2.le]

lemma allow_words {d : Node w H} (hd : legal b d) (e : d.first = some x)
    (f : d.second = some y) {z : w.D} (hz : holds w b (w.p z (w.p y x)))
    {s : Word w H} (l : d.word <+: s) :
    ∃ u, legal b u ∧ stronger d u ∧ u.word = s := by
  let u : Node w H := ⟨max d.cut z, d.first, d.second, s⟩
  refine ⟨u,⟨?_,?_,.inr ⟨x,y,e,f,z,le_max_right _ _,hz⟩⟩,
    ⟨le_max_left _ _,.inl rfl,fun _ _ => .inl rfl,l⟩,rfl⟩
  · exact fun a ha => (hd.1 a ha).trans (le_max_left _ _)
  · intro v hv
    obtain ⟨a,i,j⟩ := hd.2.1 v hv
    exact ⟨a,i,j.trans (le_max_left _ _)⟩

end

/-! ## The canonical name in an active cone -/

section

variable {w : World} {H : w.D} {num : ℕ → w.D} {graph : Word w H → w.D}
variable [LinearOrder w.D] {seg : w.D → w.D} {b : B} {x y : w.D}

def canonical : B := memB (rB .arg) (rB (lB .arg))

omit [LinearOrder w.D] in
lemma read_canonical (g : Ground w H num graph) (c : Node w H) (n : ℕ) (h : Letter w H) :
    reads num graph w.z canonical c n h ↔ c.word[n]? = some h := by
  simp only [reads,canonical,tmem g.1,er,el,ea,g.1.lp,g.1.rp,g.entry]
  exact ⟨fun ⟨_,h1,h2⟩ => entry_mono h1 h2,fun he => ⟨_,List.prefix_refl _,he⟩⟩

lemma success (g : Ground w H num graph) {d : Node w H}
    (e : d.first = some x) (f : d.second = some y)
    {z : w.D} (hz : holds w b (w.p z (w.p y x))) :
    testName num graph b d w.z canonical := by
  intro c hc l
  have ok := @allow_words w H _ b x y c hc (first_kept l e) (second_kept l e f) z hz
  simp only [read_canonical g]
  refine ⟨fun n h k h1 h2 => Option.some.inj (h1.symm.trans h2),?_,?_⟩
  · intro n
    obtain ⟨h⟩ := g.2.2.2.2.2.1
    obtain ⟨u,hu,le,eu⟩ := ok (List.prefix_append _ (List.replicate (n+1) h))
    refine ⟨u,hu,le,?_⟩
    rw [eu]
    have hl : n < (c.word ++ List.replicate (n+1) h).length := by
      rw [List.length_append,List.length_replicate]
      omega
    exact ⟨_,List.getElem?_eq_getElem hl⟩
  · intro h
    obtain ⟨u,hu,le,eu⟩ := ok (List.prefix_append _ [h])
    refine ⟨u,hu,le,c.word.length,?_⟩
    rw [eu,List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl

lemma sufficient (g : Ground w H num graph) (k : Clock w seg)
    (ok : ∀ y, ∃ z, holds w b (w.p z (w.p y x))) :
    forcesCountable num graph b (startAt w H x) := by
  intro c hc le
  obtain ⟨d,y,hd,l,e,f⟩ := arm_dense k hc (first_kept le (x := x) rfl)
  obtain ⟨z,hz⟩ := ok y
  exact ⟨d,hd,l,by simp [f],w.z,canonical,success g e f hz⟩

end

/-! ## All names on a dormant cone give ground relations -/

section

variable {w : World} {H : w.D} {num : ℕ → w.D} {graph : Word w H → w.D}
variable [LinearOrder w.D] {seg : w.D → w.D} {b : B} {x y : w.D}

lemma no_words (bad : ¬∃ z, holds w b (w.p z (w.p y x)))
    {c : Node w H} (hc : legal b c) (e : c.first = some x) (f : c.second = some y) :
    c.word = [] := by
  rcases hc.2.2 with h|⟨i,j,u,v,z,_,hz⟩
  · exact h
  · have ei := Option.some.inj (e.symm.trans u)
    have ej := Option.some.inj (f.symm.trans v)
    subst i j
    exact (bad ⟨z,hz⟩).elim

omit [LinearOrder w.D] in
lemma fixed_reads {c : Node w H} (v : c.word = []) (a : w.D) (r : B)
    (n : ℕ) (h : Letter w H) :
    reads num graph a r c n h ↔ holds w r (w.p (w.p a (graph [])) (w.p (num n) h.val)) := by
  simp [reads,v]

lemma failure (g : Ground w H num graph) (bad : ¬∃ z, holds w b (w.p z (w.p y x)))
    {d : Node w H} (hd : legal b d) (e : d.first = some x) (f : d.second = some y)
    {a : w.D} {r : B} (ok : testName num graph b d a r) : False := by
  obtain ⟨sv,tot,onto⟩ := ok d hd (same_node d)
  have v := no_words bad hd e f
  apply g.2.2.2.2.2.2 (w.p a (graph [])) r
  refine ⟨?_,?_,?_⟩
  · simpa only [fixed_reads v] using sv
  · intro n
    obtain ⟨c,hc,l,h,rh⟩ := tot n
    exact ⟨h,(fixed_reads (no_words bad hc (first_kept l e) (second_kept l e f)) a r n h).mp rh⟩
  · intro h
    obtain ⟨c,hc,l,n,rh⟩ := onto h
    exact ⟨n,(fixed_reads (no_words bad hc (first_kept l e) (second_kept l e f)) a r n h).mp rh⟩

lemma count_iff (g : Ground w H num graph) (k : Clock w seg) (b : B) (x : w.D) :
    forcesCountable num graph b (startAt w H x) ↔
      ∀ y, ∃ z, holds w b (w.p z (w.p y x)) := by
  refine ⟨?_,sufficient g k⟩
  intro h y
  by_contra bad
  obtain ⟨d,hd,l,_,a,r,ok⟩ := h _ (arm_legal k b H x y) (reach_arm k H x y)
  exact failure g bad hd (first_kept l rfl) (second_kept l rfl rfl) ok

end

/-! ## Diagonalization with a parameter -/

section

variable {w : World} {H : w.D} {num : ℕ → w.D} {graph : Word w H → w.D}
variable [LinearOrder w.D] {seg : w.D → w.D} {b : B} {x y : w.D}

def diagonal : B :=
  rewire 2 (universal 1) (.tup (.fst .src) (.tup (.snd .src) .src))

omit [LinearOrder w.D] in
lemma diagonal_spec (h : ZF w) (a : w.D) (r : B) :
    sigmaF w 2 diagonal (w.p (encode w r) a) ↔
      sigmaF w 2 r (w.p a (w.p (encode w r) a)) := by
  simp only [diagonal,rewire_spec h,Wire.eval,h.lp,h.rp]
  exact univ_spec h 1 r _

lemma exact_value (g : Ground w H num graph) (k : Clock w seg) (x : w.D) :
    forcesCountable num graph (negB diagonal) (startAt w H x) ↔ ¬sigmaF w 2 diagonal x := by
  rw [count_iff g k]
  simp only [sigmaF,tneg g.1,not_exists,not_forall,not_not]

lemma not_sigma_two (g : Ground w H num graph) (k : Clock w seg) (a : w.D) (r : B) :
    ¬∀ x, forcesCountable num graph (negB diagonal) (startAt w H x) ↔
      sigmaF w 2 r (w.p a x) := by
  intro h
  apply not_iff_self
  exact (exact_value g k _).symm.trans
    ((h (w.p (encode w r) a)).trans (diagonal_spec g.1 a r).symm)

end

end

end OMA.S_mo_295795

open OMA.S_mo_295795

theorem OMA.solution : type_of% @OMA.S_mo_295795.main := by
  refine ⟨quantifier_bound,negB diagonal,?_⟩
  intro w inst seg H num graph g k
  refine ⟨stage_tests g k _,legal_start _ _ _,⟨diagonal,exact_value g k⟩,?_⟩
  intro n hn a r he
  change n = 1 ∨ n = 2 at hn
  rcases hn with rfl|rfl
  · exact not_sigma_two g k a (liftB 1 r) (fun x =>
      (he x).trans (lift_spec g.1 1 r (w.p a x)).symm)
  · exact not_sigma_two g k a r he
