import Mathlib.Init

/-!
# MO 275721. Twisting by a vector bundle

We address the vector bundle questions, including the version for schemes.
Use the sheaf image: a function is in it when it is locally an evaluation.
Take a finite locally free module over the structure sheaf, with a cover by
frames. In chart i evaluate the local section as a linear combination of the
evaluations of the frame vectors. For a polynomial fibre algebra the latter
are polynomials in the chart functions. The criterion below compares the
rows of evaluations after transport across frames: it tests each vector of
the first frame, not arbitrary sections, on each overlap.

A compatible evaluation gives a unique map of sheaves of modules. If the
fibre algebra contains 1 and evaluation preserves it in each chart, every
local evaluation row attains 1. In this case the sheaf image is the entire
structure sheaf. Allowing coefficients that are arbitrary local functions,
rather than locally constant, is crucial.

The proof works directly on sections over open sets. The only sheaf axioms
used are uniqueness and existence for gluing structure functions along the
chosen cover, plus functoriality of restrictions. We retain only the module
operations used by the proof. Hence it applies equally to smooth functions
and regular functions. It does not require a choice of global frame.
-/

namespace OMA.S_mo_275721

/-- V ranges over open sets. The operation cut V i is the intersection
with chart i. The types R and E are sections of the structure sheaf and
the vector bundle. The map frame gives the local basis in the bundle, so
both evaluations on a given vector are already in a common trivialization. -/
structure ChartData where
  O : Type
  I : Type
  B : Type
  sub : O → O → Prop
  refl : ∀ V, sub V V
  trans : ∀ {U V W}, sub U V → sub V W → sub U W
  chart : I → O
  cut : O → I → O
  left : ∀ V i, sub (cut V i) V
  right : ∀ V i, sub (cut V i) (chart i)
  both : ∀ {W V i}, sub W V → sub W (chart i) → sub W (cut V i)
  R : O → Type
  E : O → Type
  res : ∀ {W V}, sub W V → R V → R W
  pull : ∀ {W V}, sub W V → E V → E W
  resId : ∀ {V} (a : R V), res (refl V) a = a
  pullId : ∀ {V} (s : E V), pull (refl V) s = s
  resComp : ∀ {U W V} (h : sub U W) (k : sub W V) (a : R V),
    res h (res k a) = res (trans h k) a
  pullComp : ∀ {U W V} (h : sub U W) (k : sub W V) (s : E V),
    pull h (pull k s) = pull (trans h k) s
  separated : ∀ {V} (a b : R V), (∀ i, res (left V i) a = res (left V i) b) → a = b
  glue : ∀ (V : O) (f : ∀ i, R (cut V i)),
    (∀ i j W (hi : sub W (cut V i)) (hj : sub W (cut V j)), res hi (f i) = res hj (f j)) →
    ∃ a : R V, ∀ i, res (left V i) a = f i
  one : ∀ V, R V
  mul : ∀ {V}, R V → R V → R V
  mulOne : ∀ {V} (a : R V), mul a (one V) = a
  plus : ∀ {V}, R V → R V → R V
  zero : ∀ V, R V
  add : ∀ {V}, E V → E V → E V
  smul : ∀ {V}, R V → E V → E V
  nil : ∀ V, E V
  pullAdd : ∀ {W V} (h : sub W V) (x y : E V), pull h (add x y) = add (pull h x) (pull h y)
  pullSmul : ∀ {W V} (h : sub W V) (a : R V) (x : E V),
    pull h (smul a x) = smul (res h a) (pull h x)
  resPlus : ∀ {W V} (h : sub W V) (a b : R V), res h (plus a b) = plus (res h a) (res h b)
  resMul : ∀ {W V} (h : sub W V) (a b : R V), res h (mul a b) = mul (res h a) (res h b)
  frame : ∀ i, B → E (chart i)
  spans : ∀ i V (h : sub V (chart i)) (P : E V → Prop),
    P (nil V) → (∀ b, P (pull h (frame i b))) →
    (∀ x y, P x → P y → P (add x y)) → (∀ a x, P x → P (smul a x)) → ∀ x, P x
  eval : ∀ i {V}, sub V (chart i) → E V → R V
  natural : ∀ i {W V} (h : sub W V) (k : sub V (chart i)) (x : E V),
    res h (eval i k x) = eval i (trans h k) (pull h x)
  evalZero : ∀ i V (h : sub V (chart i)), eval i h (nil V) = zero V
  evalAdd : ∀ i V (h : sub V (chart i)) (x y : E V),
    eval i h (add x y) = plus (eval i h x) (eval i h y)
  evalSmul : ∀ i V (h : sub V (chart i)) (a : R V) (x : E V),
    eval i h (smul a x) = mul a (eval i h x)

/-- A check on the frame over the pairwise intersection itself. -/
def FrameTest (D : ChartData) : Prop :=
  ∀ i j b,
    let h := D.left (D.chart i) j
    D.eval i h (D.pull h (D.frame i b)) =
      D.eval j (D.right (D.chart i) j) (D.pull h (D.frame i b))

def ExtendsEval (D : ChartData) (f : ∀ V, D.E V → D.R V) : Prop :=
  (∀ i V (h : D.sub V (D.chart i)) x, f V x = D.eval i h x) ∧
  (∀ W V (h : D.sub W V) x, D.res h (f V x) = f W (D.pull h x)) ∧
  (∀ V x y, f V (D.add x y) = D.plus (f V x) (f V y)) ∧
  (∀ V a x, f V (D.smul a x) = D.mul a (f V x))

def InSheafImage (D : ChartData) (f : ∀ V, D.E V → D.R V) (V : D.O) (a : D.R V) : Prop :=
  ∀ i, ∃ x, f (D.cut V i) x = D.res (D.left V i) a

theorem main :
    ∀ D : ChartData,
      (FrameTest D ↔ ∃ f, ExtendsEval D f ∧ ∀ g, ExtendsEval D g → g = f) ∧
      ((∀ i V (h : D.sub V (D.chart i)), ∃ x, D.eval i h x = D.one V) →
        ∀ f, ExtendsEval D f → ∀ V a, InSheafImage D f V a) := by
  sorry

end OMA.S_mo_275721
