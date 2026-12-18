import Mathlib
/-! # What are universal abstract σ-algebras on σ-frames?
https://mathoverflow.net/questions/226372 -/
namespace OMA.S_mo_226372
universe u
structure Ops (A : Type u) where
  bot : A
  top : A
  m : A → A → A
  j : A → A → A
  s : (ℕ → A) → A

-- The meet-semilattice order is x ≤ y iff m x y = x.
structure Frame {A : Type u} (o : Ops A) : Prop where
  idem : ∀ x, o.m x x = x
  comm : ∀ x y, o.m x y = o.m y x
  assoc : ∀ x y z, o.m (o.m x y) z = o.m x (o.m y z)
  low : ∀ x, o.m o.bot x = o.bot
  high : ∀ x, o.m x o.top = x
  left : ∀ x y, o.m x (o.j x y) = x
  right : ∀ x y, o.m y (o.j x y) = y
  least : ∀ x y z, o.m x z = x → o.m y z = y → o.m (o.j x y) z = o.j x y
  upper : ∀ f n, o.m (f n) (o.s f) = f n
  lub : ∀ f z, (∀ n, o.m (f n) z = f n) → o.m (o.s f) z = o.s f
  dist : ∀ x f, o.m x (o.s f) = o.s (fun n => o.m x (f n))

structure Alg (A : Type u) extends Ops A where
  neg : A → A

structure Boolean {A : Type u} (b : Alg A) : Prop extends Frame b.toOps where
  disj : ∀ x, b.m x (b.neg x) = b.bot
  cover : ∀ x, b.j x (b.neg x) = b.top

structure Hom {A B : Type u} (a : Ops A) (b : Ops B) (f : A → B) : Prop where
  bot : f a.bot = b.bot
  top : f a.top = b.top
  m : ∀ x y, f (a.m x y) = b.m (f x) (f y)
  j : ∀ x y, f (a.j x y) = b.j (f x) (f y)
  s : ∀ t, f (a.s t) = b.s (fun n => f (t n))

inductive Term (A : Type u) : Type u where
  | gen : A → Term A
  | bot | top
  | m : Term A → Term A → Term A
  | j : Term A → Term A → Term A
  | neg : Term A → Term A
  | s : (ℕ → Term A) → Term A

def eval {A B : Type u} (b : Alg B) (f : A → B) : Term A → B
  | .gen x => f x
  | .bot => b.bot
  | .top => b.top
  | .m x y => b.m (eval b f x) (eval b f y)
  | .j x y => b.j (eval b f x) (eval b f y)
  | .neg t => b.neg (eval b f t)
  | .s s => b.s (fun n => eval b f (s n))

structure Model {A : Type u} (a : Ops A) where
  C : Type u
  b : Alg C
  law : Boolean b
  f : A → C
  hom : Hom a b.toOps f

def rel {A : Type u} (a : Ops A) (x y : Term A) : Prop := ∀ M : Model a, eval M.b M.f x = eval M.b M.f y
abbrev Free {A : Type u} (a : Ops A) := Quot (rel a)

theorem main : ∀ (A : Type u) (a : Ops A), Frame a → ∃ b : Alg (Free a), Boolean b ∧ Hom a b.toOps (fun x => Quot.mk _ (.gen x)) ∧ ∀ M : Model a, ∃! g : Free a → M.C, (Hom b.toOps M.b.toOps g ∧ ∀ x, g (b.neg x) = M.b.neg (g x)) ∧ ∀ x, g (Quot.mk _ (.gen x)) = M.f x := by sorry
end OMA.S_mo_226372
