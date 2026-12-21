import Mathlib

/-!
# The common theory of graph categories in a descending ultrapower tower

Source: https://mathoverflow.net/questions/456231/a-system-with-distinct-infinite-cardinalities-but-no-best-version-of-mathbb
Credit: @Cameron-Lyons

An infinitary axiomatization, with one kind of countably branching
rule and finitary local checks. Equivalently one can use well-founded
proof search trees. No recursively enumerable claim is intended.

Use the arrows-only language of categories, with composition as a
ternary relation. Identity arrows represent the objects. We give the
stage diagram in ordinary relational first-order logic. A single type
is to be omitted: every arrow in the limit has to occur at some stage
-n. The corresponding origin queries below have answers in ℕ.

The proof system uses a list of questions with numeric answers.
Truth is coded by a nonzero number. A witness answer names a possible
witness if an existential holds. A stage answer supplies an origin for
an element. Test lists the local constraints, each looking at at most
three answers. To refute, exhibit a local contradiction or ask any
question and refute every possible answer. As an inductive definition
this uses only well-founded derivations. The leaves involve finite
syntax and arithmetic, with no oracle for truth, models or consistency.
-/

namespace OMA.S_mo_456231

open Set Function
open scoped Classical

noncomputable section

inductive Tag
  | stage (z : ℤ)
  | mem (z : ℤ)
  | ultra (z : ℤ)
  | projection (z : ℤ)
  | image (z : ℤ)
  | limit
  | comp
  deriving Countable

/-- Ternary relations suffice, with repeated arguments for smaller arity. -/
inductive F
  | atom (r : Tag) (i j k : ℕ)
  | eq (i j : ℕ)
  | neg (a : F)
  | conj (a b : F)
  | ex (i : ℕ) (a : F)
  deriving Countable

abbrev Structure (D : Type) := Tag → D → D → D → Prop

def eval {D : Type} (M : Structure D) : F → (ℕ → D) → Prop
  | .atom r i j k, v => M r (v i) (v j) (v k)
  | .eq i j, v => v i = v j
  | .neg a, v => ¬eval M a v
  | .conj a b, v => eval M a v ∧ eval M b v
  | .ex i a, v => ∃ x, eval M a (update v i x)

abbrev Env := List (ℕ × ℕ)

def look : Env → ℕ → ℕ
  | [], _ => 0
  | (i,x) :: l, j => if j = i then x else look l j

inductive Ask
  | truth (a : F) (e : Env)
  | witness (i : ℕ) (a : F) (e : Env)
  | origin (x : ℕ)
  deriving Countable

open Ask

/-- An atom is looked up with its arguments in the first three slots. -/
def relKey (r : Tag) (x y z : ℕ) :=
  truth (.atom r 0 1 2) [(0,x),(1,y),(2,z)]

inductive Test (T : Set F) (cover : ℕ → F) :
    Ask → Ask → Ask → (ℕ → ℕ → ℕ → Prop) → Prop
  | base (f : F) (h : f ∈ T) :
    Test T cover (truth f []) (truth f []) (truth f []) (fun a _ _ => a ≠ 0)
  | atom (r : Tag) (i j k : ℕ) (e : Env) :
    Test T cover (truth (.atom r i j k) e) (relKey r (look e i) (look e j) (look e k))
      (truth (.atom r i j k) e) (fun a b _ => (a ≠ 0 ↔ b ≠ 0))
  | eq (i j : ℕ) (e : Env) :
    Test T cover (truth (.eq i j) e) (truth (.eq i j) e) (truth (.eq i j) e)
      (fun a _ _ => (a ≠ 0 ↔ look e i = look e j))
  | neg (f : F) (e : Env) :
    Test T cover (truth (.neg f) e) (truth f e) (truth f e)
      (fun a b _ => (a ≠ 0 ↔ ¬b ≠ 0))
  | conj (f g : F) (e : Env) :
    Test T cover (truth (.conj f g) e) (truth f e) (truth g e)
      (fun a b c => (a ≠ 0 ↔ b ≠ 0 ∧ c ≠ 0))
  | give (i : ℕ) (f : F) (e : Env) (x : ℕ) :
    Test T cover (truth (.ex i f) e) (witness i f e) (truth f ((i,x)::e))
      (fun a b c => a ≠ 0 → b = x → c ≠ 0)
  | take (i : ℕ) (f : F) (e : Env) (x : ℕ) :
    Test T cover (truth (.ex i f) e) (truth f ((i,x)::e)) (truth f ((i,x)::e))
      (fun a b _ => b ≠ 0 → a ≠ 0)
  | belongs (x n : ℕ) :
    Test T cover (origin x) (truth (cover n) [(0,x)]) (origin x)
      (fun a b _ => a = n → b ≠ 0)

abbrev Sheet := List (Ask × ℕ)

inductive Refuted (T : Set F) (cover : ℕ → F) : Sheet → Prop
  | clash {s : Sheet} {q : Ask} {i j : ℕ} :
      (q,i) ∈ s → (q,j) ∈ s → i ≠ j → Refuted T cover s
  | fail {s : Sheet} {q r t : Ask} {i j k : ℕ} {p : ℕ → ℕ → ℕ → Prop} :
      Test T cover q r t p → (q,i) ∈ s → (r,j) ∈ s → (t,k) ∈ s →
        ¬p i j k → Refuted T cover s
  | ask {s : Sheet} (q : Ask) :
      (∀ n : ℕ, Refuted T cover ((q,n)::s)) → Refuted T cover s

/-- The distinguished point supplies the default value for free variables.
The closed sentences do not use it. The covering formulas use slot zero. -/
def meets {D : Type} (M : Structure D) (d : D) (T : Set F) (cover : ℕ → F) :=
  (∀ f ∈ T, eval M f (fun _ => d)) ∧
  ∀ x, ∃ n, eval M (cover n) (update (fun _ => d) 0 x)

def calculus : Prop :=
  ∀ (T : Set F) (cover : ℕ → F),
    (Refuted T cover [] ↔ ∀ (D : Type) [Infinite D] (M : Structure D) (d : D),
      ¬meets M d T cover) ∧
    (¬Refuted T cover [] ↔ ∃ M : Structure ℕ, meets M 0 T cover)

/-! ## A first-order presentation of the tower

Expression builders take the next fresh variable as an argument. There
are no function symbols and equality is actual equality. Sorts are
unary predicates, so variables of different sorts need not be disjoint. -/

abbrev E := ℕ → F
def rel (r : Tag) (x y z : ℕ) : E := fun _ => .atom r x y z
def same (x y : ℕ) : E := fun _ => .eq x y
def no (f : E) : E := fun n => .neg (f n)
def both (f g : E) : E := fun n => .conj (f n) (g n)
def implies (f g : E) := no (both f (no g))
def iffE (f g : E) := both (implies f g) (implies g f)
def either (f g : E) := implies (no f) g
def someE (f : ℕ → E) : E := fun n => .ex n (f n (n+1))
def eachE (f : ℕ → E) := no (someE fun x => no (f x))

def region (z : ℤ) (x : ℕ) := rel (.stage z) x x x
def member (z : ℤ) (x a : ℕ) := rel (.mem z) x a a
def flagged (z : ℤ) (x : ℕ) := rel (.ultra z) x x x
def projects (z : ℤ) (f y : ℕ) := rel (.projection z) f y y
def shownAt (z : ℤ) (a x : ℕ) := rel (.image z) a x x
def arrowIn (x : ℕ) := rel .limit x x x
def compose (x y z : ℕ) := rel .comp x y z

def someM (z : ℤ) (f : ℕ → E) := someE fun x => both (region z x) (f x)
def eachM (z : ℤ) (f : ℕ → E) := eachE fun x => implies (region z x) (f x)
def uniqueM (z : ℤ) (f : ℕ → E) :=
  someM z fun x => both (f x) (eachM z fun y => implies (f y) (same x y))
def someIn (z : ℤ) (a : ℕ) (f : ℕ → E) := someM z fun x => both (member z x a) (f x)
def eachIn (z : ℤ) (a : ℕ) (f : ℕ → E) := eachM z fun x => implies (member z x a) (f x)

def specifies (z : ℤ) (b : ℕ) (f : ℕ → E) :=
  eachM z fun x => iffE (member z x b) (f x)
def sub (z : ℤ) (a b : ℕ) := eachIn z a fun x => member z x b
def inhabitedM (z : ℤ) (a : ℕ) := someIn z a fun x => same x x
def emptyM (z : ℤ) (a : ℕ) := no (inhabitedM z a)
def unordered (z : ℤ) (p x y : ℕ) :=
  specifies z p fun t => either (same t x) (same t y)
def pair (z : ℤ) (p x y : ℕ) :=
  someM z fun u => someM z fun v =>
    both (unordered z u x x) (both (unordered z v x y) (unordered z p u v))
def entry (z : ℤ) (f x y : ℕ) := someIn z f fun p => pair z p x y
def mapFrom (z : ℤ) (f a : ℕ) :=
  both (eachIn z a fun x => uniqueM z fun y => entry z f x y)
    (eachIn z f fun p => someIn z a fun x => someM z fun y => pair z p x y)
def inductiveM (z : ℤ) (a : ℕ) :=
  both (someIn z a (emptyM z))
    (eachIn z a fun x => someIn z a fun y =>
      specifies z y fun t => either (member z t x) (same t x))
def omegaM (z : ℤ) (a : ℕ) :=
  both (inductiveM z a) (eachM z fun b => implies (inductiveM z b) (sub z a b))

/-- In the two schemes the atomic predicate denotes membership.
Slots 0,1 are respectively argument and value in replacement. -/
def setPart (z : ℤ) : F → (ℕ → ℕ) → E
  | .atom _ i j _, v => member z (v i) (v j)
  | .eq i j, v => same (v i) (v j)
  | .neg f, v => no (setPart z f v)
  | .conj f g, v => both (setPart z f v) (setPart z g v)
  | .ex i f, v => someM z fun x => setPart z f (update v i x)

def parameters (z : ℤ) : ℕ → (List ℕ → E) → E
  | 0, f => f []
  | n+1, f => eachM z fun a => parameters z n fun l => f (a :: l)

def separateE (z : ℤ) (n : ℕ) (f : F) :=
  parameters z n fun l => eachM z fun a => someM z fun b =>
    specifies z b fun x => both (member z x a) (setPart z f fun i => (x::l).getD i x)

def replaceE (z : ℤ) (n : ℕ) (f : F) :=
  parameters z n fun l =>
    let r (x y : ℕ) := setPart z f fun i => (x::y::l).getD i x
    eachM z fun a => implies (eachIn z a fun x => uniqueM z (r x))
      (someM z fun b => specifies z b fun y => someIn z a fun x => r x y)

def setTheory (z : ℤ) : List E :=
  [eachM z fun a => eachM z fun b => implies (specifies z a fun t => member z t b) (same a b),
   eachM z fun x => eachM z fun y => someM z fun p => unordered z p x y,
   eachM z fun a => someM z fun b => specifies z b fun x =>
     someIn z a fun t => member z x t,
   eachM z fun a => someM z fun b => specifies z b fun x => sub z x a,
   someM z (inductiveM z),
   eachM z fun a => implies (inhabitedM z a)
     (someIn z a fun x => eachIn z x fun y => no (member z y a)),
   eachM z fun a => implies (eachIn z a (inhabitedM z))
     (someM z fun f => both (mapFrom z f a)
       (eachIn z a fun x => someIn z x fun y => entry z f x y))]

/-- The ultrafilter is a set in its stage. All functions used to
form a successor model are internal functions on internal ω. -/
def ultraLaws (z : ℤ) (w u : ℕ) : List E :=
  [eachIn z u fun a => both (sub z a w) (inhabitedM z a),
   eachIn z u fun a => eachIn z a fun x => someIn z a fun y => no (same x y),
   eachIn z u fun a => eachIn z u fun b =>
     someIn z u fun s => both (sub z s a) (sub z s b),
   eachIn z u fun a => eachM z fun b =>
     implies (both (sub z a b) (sub z b w)) (member z b u),
   eachM z fun a => implies (sub z a w)
     (either (member z a u) (someIn z u fun b => eachIn z b fun x => no (member z x a)))]

def almost (z : ℤ) (u : ℕ) (f : ℕ → E) :=
  someIn z u fun a => eachIn z a f

def liftPair (z : ℤ) (u f g : ℕ) (p : ℕ → ℕ → E) :=
  almost z u fun i => someM z fun x => someM z fun y =>
    both (entry z f i x) (both (entry z g i y) (p x y))

def quotientLaws (z : ℤ) (w u : ℕ) : List E :=
  [eachM z fun f => iffE (mapFrom z f w) (someM (z+1) fun y => projects z f y),
   eachM (z+1) fun x => someM z fun f => projects z f x,
   eachM z fun f => eachM z fun g => eachM (z+1) fun x => eachM (z+1) fun y =>
     implies (both (projects z f x) (projects z g y))
       (both (iffE (same x y) (liftPair z u f g same))
         (iffE (member (z+1) x y) (liftPair z u f g (member z)))),
   eachM z fun f => eachM (z+1) fun x =>
     implies (projects z f x) (iffE (flagged (z+1) x) (almost z u fun i => entry z f i u))]

def atLevel (z : ℤ) : E :=
  both (uniqueM z (flagged z)) (someM z (omegaM z))

def towerLaws (z : ℤ) : List E :=
  let wrap (i : ℕ) := eachM z fun w => eachM z fun u =>
    implies (both (omegaM z w) (flagged z u))
      ((ultraLaws z w u ++ quotientLaws z w u).getD i (same u u))
  setTheory z ++ [atLevel z] ++ (List.range 9).map wrap

/-- A rank comparison via a rank function on a transitive set.
This allows Scott representatives for arbitrary internal ultrapower
elements, even when the entire equivalence class is proper. -/
def rankLE (z : ℤ) (x y : ℕ) :=
  someM z fun t => someM z fun r =>
    let trans := eachIn z t fun a => sub z a t
    let ranks := eachIn z t fun a => eachM z fun b => implies (entry z r a b)
      (specifies z b fun s => someIn z a fun c => someM z fun d =>
        both (entry z r c d) (either (same s d) (member z s d)))
    let cmp := someM z fun i => someM z fun j =>
      both (entry z r x i) (both (entry z r y j) (sub z i j))
    both (both (member z x t) (member z y t))
      (both trans (both (mapFrom z r t) (both ranks cmp)))

def scott (z : ℤ) (x b : ℕ) :=
  specifies z b fun f => both (projects z f x)
    (eachM z fun g => implies (projects z g x) (rankLE z f g))

/-- Objects are nonempty loopless directed graphs. A weak morphism
is a triple (source,target,function) preserving edges up to contraction. -/
def graph (z : ℤ) (g : ℕ) :=
  someM z fun v => someM z fun e =>
    both (pair z g v e) (both (inhabitedM z v)
      (eachIn z e fun p => someIn z v fun x => someIn z v fun y =>
        both (no (same x y)) (pair z p x y)))

def node (z : ℤ) (g x : ℕ) :=
  someM z fun v => someM z fun e => both (pair z g v e) (member z x v)

def edge (z : ℤ) (g x y : ℕ) :=
  someM z fun v => someM z fun e => both (pair z g v e) (entry z e x y)

def triple (z : ℤ) (a x y f : ℕ) :=
  someM z fun t => both (pair z a x t) (pair z t y f)

def weak (z : ℤ) (x y f : ℕ) :=
  let dom := someM z fun s => someM z fun t => both (pair z x s t) (mapFrom z f s)
  let ran := eachM z fun i => eachM z fun j => implies (entry z f i j) (node z y j)
  let hom := eachM z fun i => eachM z fun j => eachM z fun u => eachM z fun v =>
    implies (both (edge z x i j) (both (entry z f i u) (entry z f j v)))
      (either (same u v) (edge z y u v))
  both dom (both ran hom)

def arrow (z : ℤ) (a : ℕ) :=
  someM z fun x => someM z fun y => someM z fun f =>
    both (triple z a x y f) (both (graph z x) (both (graph z y) (weak z x y f)))

def localComp (z : ℤ) (a b c : ℕ) :=
  eachM z fun x => eachM z fun y => eachM z fun f =>
    implies (triple z a x y f) (someM z fun t => someM z fun g => someM z fun h =>
      both (triple z b y t g) (both (triple z c x t h)
        (eachM z fun i => eachM z fun j =>
          iffE (entry z h i j) (someM z fun k => both (entry z f i k) (entry z g k j)))))

/-- Transport vertices using Scott representatives. For arrows use
the same relabeling at both endpoints and on the graph of the map. -/
def downGraph (z : ℤ) (x a : ℕ) :=
  let total := eachM (z+1) fun i => implies (node (z+1) x i)
    (someM z fun u => both (node z a u) (scott z i u))
  let onto := eachM z fun u => implies (node z a u)
    (someM (z+1) fun i => both (node (z+1) x i) (scott z i u))
  let edges := eachM (z+1) fun i => eachM (z+1) fun j => eachM z fun u => eachM z fun v =>
    implies (both (scott z i u) (scott z j v)) (iffE (edge (z+1) x i j) (edge z a u v))
  both total (both onto edges)

def downArrow (z : ℤ) (b a : ℕ) :=
  someM (z+1) fun x => someM (z+1) fun y => someM (z+1) fun f =>
    someM z fun s => someM z fun t => someM z fun g =>
      let maps := eachM (z+1) fun i => eachM (z+1) fun j => eachM z fun u => eachM z fun v =>
        implies (both (scott z i u) (scott z j v)) (iffE (entry (z+1) f i j) (entry z g u v))
      both (both (triple (z+1) b x y f) (triple z a s t g))
        (both (downGraph z x s) (both (downGraph z y t) maps))

def anyArrow (z : ℤ) (f : ℕ → E) := eachM z fun a => implies (arrow z a) (f a)
def eachImage (z : ℤ) (a : ℕ) (f : ℕ → E) :=
  eachE fun x => implies (shownAt z a x) (f x)

def unionLaws (z : ℤ) : List E :=
  [anyArrow z fun a => someE fun x => shownAt z a x,
   anyArrow z fun a => eachImage z a arrowIn,
   anyArrow z fun a => anyArrow z fun b =>
     eachImage z a fun x => eachImage z b fun y => iffE (same a b) (same x y),
   anyArrow z fun a => anyArrow z fun b => anyArrow z fun c =>
     eachImage z a fun x => eachImage z b fun y => eachImage z c fun t =>
       iffE (localComp z a b c) (compose x y t),
   anyArrow (z+1) fun b => someM z fun a =>
     both (arrow z a) (both (downArrow z b a)
       (eachImage (z+1) b fun x => shownAt z a x))]

def originAt (n : ℕ) : F :=
  (implies (arrowIn 0)
    (someM (-(n:ℤ)) fun a => both (arrow (-(n:ℤ)) a) (shownAt (-(n:ℤ)) a 0))) 1

/-- Interpret a formula of the category of arrows. The sole relation
symbol is composition. For sentences the initial environment is unused. -/
def catPart : F → (ℕ → ℕ) → E
  | .atom _ i j k, v => compose (v i) (v j) (v k)
  | .eq i j, v => same (v i) (v j)
  | .neg f, v => no (catPart f v)
  | .conj f g, v => both (catPart f v) (catPart g v)
  | .ex i f, v => someE fun x => both (arrowIn x) (catPart f (update v i x))

def sentence (f : F) : F :=
  (eachE fun d => implies (arrowIn d) (catPart f fun _ => d)) 0

inductive Diagram : F → Prop
  | atStage (z : ℤ) (e : E) : e ∈ towerLaws z ++ unionLaws z → Diagram (e 0)
  | sep (z : ℤ) (n : ℕ) (f : F) : Diagram (separateE z n f 0)
  | repl (z : ℤ) (n : ℕ) (f : F) : Diagram (replaceE z n f 0)

def tower (D : Type) (M : Structure D) (d : D) :=
  meets M d {a | Diagram a} originAt

def search (f : F) := Refuted (insert (.neg (sentence f)) {a | Diagram a}) originAt []

/-- The same calculus with a predetermined order of questions. A
branch is discarded on the first finite inconsistency. -/
def conflict (T : Set F) (cover : ℕ → F) (s : Sheet) :=
  (∃ q i j, (q,i) ∈ s ∧ (q,j) ∈ s ∧ i ≠ j) ∨
  ∃ q r t i j k p, Test T cover q r t p ∧ (q,i) ∈ s ∧ (r,j) ∈ s ∧ (t,k) ∈ s ∧ ¬p i j k

def record (e : ℕ → Ask) (a : ℕ → ℕ) : ℕ → Sheet
  | 0 => []
  | n+1 => (e n,a n) :: record e a n

def barred (T : Set F) (cover : ℕ → F) (e : ℕ → Ask) :=
  ∀ a : ℕ → ℕ, ∃ n, conflict T cover (record e a n)

theorem main :
    calculus ∧
    (∀ (T : Set F) (C : ℕ → F) (e : ℕ → Ask), Surjective e →
      (Refuted T C [] ↔ barred T C e)) ∧ ∀ f : F,
      (search f ↔ ∀ (D : Type) [Infinite D] (M : Structure D) (d : D),
        tower D M d → eval M (sentence f) (fun _ => d)) ∧
      (¬search f ↔ ∃ M : Structure ℕ, tower ℕ M 0 ∧ ¬eval M (sentence f) (fun _ => 0)) := by
  sorry

end

end OMA.S_mo_456231
