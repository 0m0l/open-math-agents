import Mathlib

/-!
# An obstruction to extending elementary rank embeddings

Source: https://mathoverflow.net/questions/484007/query-about-extender-embeddings
Credit: @Cameron-Lyons

Negative, even with cofinality of the map. The target height has
cofinality ω. The result is relative to the existence of an embedding
of the specified ranks. This premise follows for example from an
extendible cardinal k by taking an embedding on a rank well beyond
the first beth fixed point above k and restricting it to that fixed
point. The finite stages step k n of its defining iteration go to
the corresponding stages for l = j(k). This gives witness below.
We do not need extendibility itself or an embedding on all sets.

Work with the actual ZFSet hierarchy. Functions on levels are written
as total functions with arbitrary junk off their domains. Formulas
on ranks are pure first-order equality and membership formulas.
The target universe of a putative class extension is transitive.

A detail about the language in extendsTo. With the ordinal k named,
it is harmless to use three uniform first-order definitions in the
class language, pair membership, rank below height k, and the edge
relation on codes of bounded partial maps. In the target the named
parameter is l = J(k). These definitions are absolute in a transitive
inner model containing V_{height l}. In fact the beth computations up
to every finite stage agree, hence so does their supremum. The rank
structures used in edge and their set satisfaction relations are
absolute. Every quantified restriction graph lies in V_{height l} by
its domain and range bounds. Only restrictions matter, so each graph
can also be used inside the model. Conversely every internal graph
works externally. Thus elementarity for Test is a necessary property
of an ordinary class extension. There is no well-foundedness or
tree-ranking predicate in the language.

The extra cofinality assumption in the question's edit is significant.
For cofinal maps with cf(target) > ω, any countable set of extender
seeds is bounded in one image rank, giving well-foundedness by a
single countably complete seed ultrapower. The theorem concerns the
question as asked without that extra hypothesis.
-/

namespace OMA.S_mo_484007

open Set Function Order
open scoped Classical Ordinal Cardinal ZFSet

noncomputable section

abbrev Ord := Ordinal.{0}
abbrev Z := ZFSet.{0}

def step (k : Ord) : ℕ → Ord
  | 0 => succ k
  | n+1 => succ (Cardinal.beth (step k n)).ord

def height (k : Ord) := ⨆ n, step k n

def low (a : Ord) (x : Z) := x.rank < a

/-- Formulas of pure membership with n free variables. -/
inductive Sentence : ℕ → Type where
  | mem {n} (i j : Fin n) : Sentence n
  | eq {n} (i j : Fin n) : Sentence n
  | neg {n} (p : Sentence n) : Sentence n
  | conj {n} (p q : Sentence n) : Sentence n
  | all {n} (p : Sentence (n+1)) : Sentence n

def truth (a : Ord) : {n : ℕ} → Sentence n → (Fin n → Z) → Prop
  | _, .mem i j, v => v i ∈ v j
  | _, .eq i j, v => v i = v j
  | _, .neg p, v => ¬ truth a p v
  | _, .conj p q, v => truth a p v ∧ truth a q v
  | _, .all p, v => ∀ x : Z, low a x → truth a p (Fin.cons x v)

def reflects (a b c : Ord) (j : Z → Z) :=
  ∀ (r : ℕ) (p : Sentence r) (v : Fin r → Z), (∀ i, low c (v i)) →
    (truth a p v ↔ truth b p (j ∘ v))

def elementary (a b : Ord) (j : Z → Z) :=
  (∀ x, low a x → low b (j x)) ∧ reflects a b a j

def cofinal (a b : Ord) (j : Z → Z) :=
  ∀ y, low b y → ∃ x, low a x ∧ y ∈ j x

def critical (k l : Ord) (j : Z → Z) :=
  j k.toZFSet = l.toZFSet ∧ ∀ i : Ord, i < k → j i.toZFSet = i.toZFSet

/-- A partial elementary map on one rank cut. Computations of truth
are always in the two full set structures, not in the two cuts. -/
def part (k l : Ord) (n : ℕ) (j : Z → Z) :=
  height k < l ∧ critical k l j ∧
  (∀ x, low (step k n) x → low (step l n) (j x)) ∧
  (∀ i < n, j (V_ (step k i)) = V_ (step l i)) ∧
  reflects (height k) (height l) (step k n) j

def witness (k l : Ord) (j : Z → Z) := ∀ n, part k l n j

def same (k : Ord) (n : ℕ) (f g : Z → Z) :=
  ∀ x, low (step k n) x → f x = g x

def graph (a : Ord) (j : Z → Z) : Z :=
  ZFSet.range fun x : ↥(V_ a) => ZFSet.pair x.val (j x.val)

def node (k : Ord) (n : ℕ) (j : Z → Z) : Z :=
  ZFSet.pair k.toZFSet (ZFSet.pair (n : Ord).toZFSet (graph (step k n) j))

/-- The forest at target l. All sources with height below l are allowed. -/
def edge (l : Ord) (u v : Z) :=
  ∃ k n f g, part k l n f ∧ part k l (n+1) g ∧ same k n f g ∧
    u = node k (n+1) g ∧ v = node k n f

/-- Class formulas with named variables. In addition to equality and
membership allow Kuratowski pair membership and two definitional
abbreviations with parameter l, the level cut and its edge relation. -/
inductive Test where
  | mem (x y : ℕ)
  | eq (x y : ℕ)
  | entry (r x y : ℕ)
  | cut (x : ℕ)
  | link (x y : ℕ)
  | imp (p q : Test)
  | both (p q : Test)
  | neg (p : Test)
  | all (x : ℕ) (p : Test)
  | some (x : ℕ) (p : Test)

def holds (M : Set Z) (l : Ord) : Test → (ℕ → Z) → Prop
  | .mem x y, v => v x ∈ v y
  | .eq x y, v => v x = v y
  | .entry r x y, v => ZFSet.pair (v x) (v y) ∈ v r
  | .cut x, v => low (height l) (v x)
  | .link x y, v => edge l (v x) (v y)
  | .imp p q, v => holds M l p v → holds M l q v
  | .both p q, v => holds M l p v ∧ holds M l q v
  | .neg p, v => ¬ holds M l p v
  | .all x p, v => ∀ a ∈ M, holds M l p (update v x a)
  | .some x p, v => ∃ a ∈ M, holds M l p (update v x a)

def extendsTo (k l : Ord) (j : Z → Z) :=
  ∃ (J : Z → Z) (M : Set Z),
    (∀ x ∈ M, ∀ y ∈ x, y ∈ M) ∧
    (∀ y, low (height l) y → y ∈ M) ∧
    (∀ x, low (height k) x → J x = j x) ∧ (∀ x, J x ∈ M) ∧
    ∀ (p : Test) (v : ℕ → Z), holds univ k p v ↔ holds M l p (J ∘ v)

def countableLimit (a : Ord) :=
  ∃ f : ℕ → Ord, StrictMono f ∧ (∀ n, f n < a) ∧ ∀ b < a, ∃ n, b < f n

def counterexample (k l : Ord) (j : Z → Z) :=
  elementary (height k) (height l) j ∧ cofinal (height k) (height l) j ∧
  critical k l j ∧ k < height k ∧ height k < l ∧ l < height l ∧
  (Cardinal.beth (height l)).ord = height l ∧ countableLimit (height l) ∧
  ¬ extendsTo k l j

theorem main :
    (∃ k l j, witness k l j) → ∃ k l j, counterexample k l j := by
  sorry

end

end OMA.S_mo_484007
