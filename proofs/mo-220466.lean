import OMAStatements.S_mo_220466

/-!
# A symmetric subuniverse with all Boffa collapses and no choice
Source: https://mathoverflow.net/questions/220466/a-question-regarding-forcing-in-ngbc-fbafa
Credit: @Cameron-Lyons
Background: Daghighi, Golshani, Hamkins and Jeřábek, The role of
the foundation axiom in the Kunen inconsistency, arXiv:1311.0814,
especially pp. 3 and 15. We use their convention on global choice.

Work in the given universe M. No new ambient sets or classes are
needed. Take the trivial forcing, with its unique generic, so that
M[G] = M. There is no requirement of proper extension in the question.

Reading the formal construction.
V stands for the sets of M. World records the internal set-size
calculus, extensionality, numerical ordinals, set-like global well-order
and Boffa extension principle. Set size means injection into some set.
A small collection of sets is a set by separation and replacement.
Images, binary unions, products, subsets and relations, and unions of
set-indexed families of sets have set size. Each initial segment of
the global order is a set, and any set is bounded, by taking the
union of its closed initial segments and a point outside. Natural
numbers are the finite von Neumann ordinals. The boffa clause just
relabels a set-sized diagram so that j(x) has label x, using fresh
labels for the remaining nodes. Such labels are available, for
example, among ordinals above the set of ordinals in the old part.

The construction is internal. In applying it in an arbitrary model
use its own natural numbers, sets and class operations. In particular
one does not posit closure of the model under external subsets or
require its order to be externally well-founded. Here are the size
and comprehension details needed for this interpretation.

Start with countably many disjoint pairs of Quine atoms by Boffa's
axiom. The i-th generator flips just the i-th pair. At a stage take
all supported subsets and all supported extensional end-extensions
on subsets of the current transitive set. Support means that all
sufficiently late generators fix the object. Add a vertex for each
subset, and copies of the diagrams using the original vertices on
their prescribed bases. All nodes, edges, and flip tables at this
step are sets, by the displayed bounds in isSmall. The generators
commute and carry each whole diagram, including its labels, to the
corresponding translated diagram. Thus every vertex has support.

Amalgamation is the point at which ordinary extensional collapse
using foundation would be inappropriate. Choose a maximal invariant
bisimulation equivalence separating each predecessor-closed extensional
piece internally. This is Zorn on a set of relations, starting from
equality. In the formal proof relations may be defined on an ambient
label type. Only the restriction to live nodes matters. Equivalently
do the fixed-point argument on the live set itself. A chain union
works, and one step of comparing predecessor sets modulo the relation
preserves all conditions. In a single piece the quotient map was
already injective, so agreement of predecessor images there implies
actual agreement. Maximality now gives an extensional quotient. Apply
ambient Boffa over the old transitive part and transport the swaps.
No arbitrary isomorphism between copies is needed.

Iterate over the set-like global order. At a limit paste the earlier
stages, then enlarge. This is ordinary recursion with set values.
A stage is coded by its domain and the restrictions of its countably
many flips to that set. Off it use identity. At each step choose the
least suitable code in the global order. Recursion on each set-sized
initial segment has unique output, so elementary class comprehension
assembles the run. The last pasting is simply its definable union,
with any element's action read at the first stage containing it.
These operations require neither elementary transfinite recursion
with class values nor a truth predicate. Zorn and arbitrary choices
of sets in the proof use only ambient choice. All choices of
witnesses for a set of indices may use the global order.

Call the union N. By bounding the stages of first appearance, any
ambient set of N-elements lies inside some stage. Hence any supported
one belongs to N by the next enlargement. Conversely any set in N
has supported extension. This criterion yields separation, pairing,
union, power sets relative to N, and infinity. For collection choose
witnesses in M and take a whole stage containing them. The stage is
itself a set in N since every flip preserves it. Thus collection
even holds for arbitrary ambient class relations restricted to N.

Use as classes the ambient subclasses of N fixed by sufficiently
late flips. They are extensional, contain the sets of N under the
usual identification, and are closed under elementary comprehension
as checked by induction on formulas (class equalities are constants).
For fixed parameters use singleton classes or intersect their finite
supports. Collection plus separation gives replacement. All these
classes are classes of M. This gives the two-sorted submodel.

Every internal diagram gives Valid data. Ordered pairs are absolute
by transitivity and the coding lemmas, so support of the actual sets
coding field, base and relation gives joint support. Extensionality
and the end-extension conditions are bounded. A stage captures the
entire field. The copy added at the next step gives an embedding
fixing the base whose graph and transitive image are both sets of N.
This proves BAFA there, including for diagrams with cycles. Finally
the family of original pairs is supported while any selector would
commute with the flip at some index i and thus choose a fixed member
of the i-th pair. This is impossible.
-/

namespace OMA.S_mo_220466

open Set Function Filter
open scoped Classical

noncomputable section

/-! ## Invariant equivalences preserving each piece -/

section

variable {V α β : Type} {W : World V}

/-- A predecessor system with countably many symmetries. -/
structure System (α : Type) where
  s : Set α
  p : α → Set α
  f : ℕ → α → α
  down : ∀ x ∈ s, p x ⊆ s
  maps : ∀ i, MapsTo (f i) s s
  auto : ∀ i, ∀ x ∈ s, p (f i x) = f i '' p x
  inv : ∀ i, ∀ x ∈ s, f i (f i x) = x
  comm : ∀ i j, ∀ x ∈ s, f i (f j x) = f j (f i x)
  point : ∀ x ∈ s, ∀ᶠ i in atTop, f i x = x

namespace System

variable (D : System α)

def matchesFrom (r : α → α → Prop) (x y : α) : Prop :=
  ∀ a ∈ D.p x, ∃ b ∈ D.p y, r a b

def step (r : α → α → Prop) (x y : α) : Prop :=
  D.matchesFrom r x y ∧ D.matchesFrom r y x

/-- Each extensional predecessor-closed subgraph must stay embedded. -/
structure Sound (r : α → α → Prop) : Prop where
  eqv : Equivalence r
  forth : ∀ {x y}, r x y → D.matchesFrom r x y
  natural : ∀ i, ∀ x ∈ D.s, ∀ y ∈ D.s, r x y → r (D.f i x) (D.f i y)
  faithful : ∀ a ⊆ D.s, (∀ x ∈ a, D.p x ⊆ a) → InjOn D.p a →
    ∀ x ∈ a, ∀ y ∈ a, r x y → x = y

variable {D} {r : α → α → Prop}

lemma Sound.leStep (h : D.Sound r) : r ≤ D.step r :=
  fun _ _ hxy => ⟨h.forth hxy,h.forth (h.eqv.symm hxy)⟩

lemma Sound.comp (h : D.Sound r) {x y z} (a : D.matchesFrom r x y)
    (b : D.matchesFrom r y z) : D.matchesFrom r x z := by
  intro u hu
  obtain ⟨v,hv,huv⟩ := a u hu
  obtain ⟨w,hw,hvw⟩ := b v hv
  exact ⟨w,hw,h.eqv.trans huv hvw⟩

lemma Sound.lift (h : D.Sound r) (i) {x y} (hx : x ∈ D.s) (hy : y ∈ D.s)
    (a : D.matchesFrom r x y) : D.matchesFrom r (D.f i x) (D.f i y) := by
  unfold matchesFrom
  rw [D.auto i x hx,D.auto i y hy]
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,huv⟩ := a u hu
  exact ⟨_,mem_image_of_mem (D.f i) hv,h.natural i u (D.down x hx hu) v (D.down y hy hv) huv⟩

lemma Sound.advance (h : D.Sound r) : D.Sound (D.step r) := by
  refine ⟨⟨fun x => h.leStep x x (h.eqv.refl x), fun b => ⟨b.2,b.1⟩,
    fun a b => ⟨h.comp a.1 b.1,h.comp b.2 a.2⟩⟩,?_,?_,?_⟩
  · intro x y hxy u hu
    obtain ⟨v,hv,huv⟩ := hxy.1 u hu
    exact ⟨v,hv,h.leStep u v huv⟩
  · intro i x hx y hy a
    exact ⟨h.lift i hx hy a.1,h.lift i hy hx a.2⟩
  · intro a hs ha hj x hx y hy hxy
    have sub : ∀ u ∈ a, ∀ v ∈ a, D.matchesFrom r u v → D.p u ⊆ D.p v := by
      intro u hu v hv hrel z hz
      obtain ⟨w,hw,hzw⟩ := hrel z hz
      exact (h.faithful a hs ha hj z (ha u hu hz) w (ha v hv hw) hzw).symm ▸ hw
    exact hj hx hy (Subset.antisymm (sub x hx y hy hxy.1) (sub y hy x hx hxy.2))

end System

end

/-! ## Maximality gives an extensional quotient -/

section

variable {α : Type}

namespace System

variable (D : System α)

lemma fixed : ∃ r, D.Sound r ∧ D.step r ≤ r := by
  let S : Set (α → α → Prop) := {r | D.Sound r}
  have he : Eq ∈ S := by
    refine ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,?_,?_,?_⟩
    · rintro x _ rfl a ha
      exact ⟨a,ha,rfl⟩
    · exact fun i _ _ _ _ h => congrArg (D.f i) h
    · exact fun _ _ _ _ _ _ _ _ h => h
  have hub : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hc ht y hy
    let u := fun x z => ∃ r ∈ c, r x z
    refine ⟨u,?_,fun z hz a b h => ⟨z,hz,h⟩⟩
    have H : ∀ r ∈ c, D.Sound r := fun _ hr => hc hr
    refine ⟨⟨fun x => ⟨y,hy,(H y hy).eqv.refl x⟩,?_,?_⟩,?_,?_,?_⟩
    · rintro a b ⟨r,hr,hab⟩
      exact ⟨r,hr,(H r hr).eqv.symm hab⟩
    · rintro a b d ⟨r,hr,hab⟩ ⟨s,hs,hbd⟩
      rcases ht.total hr hs with h | h
      · exact ⟨s,hs,(H s hs).eqv.trans (h a b hab) hbd⟩
      · exact ⟨r,hr,(H r hr).eqv.trans hab (h b d hbd)⟩
    · rintro a b ⟨r,hr,hab⟩ x hx
      obtain ⟨z,hz,hxz⟩ := (H r hr).forth hab x hx
      exact ⟨z,hz,r,hr,hxz⟩
    · rintro i a ha b hb ⟨r,hr,hab⟩
      exact ⟨r,hr,(H r hr).natural i a ha b hb hab⟩
    · rintro a hs ha hj x hx z hz ⟨r,hr,hxz⟩
      exact (H r hr).faithful a hs ha hj x hx z hz hxz
  obtain ⟨r,_,hr,hm⟩ := zorn_le_nonempty₀ S hub Eq he
  change D.Sound r at hr
  exact ⟨r,hr,hm hr.advance hr.leStep⟩

def block (r : α → α → Prop) (x : α) : Set α := {y ∈ D.s | r x y}

def links (r : α → α → Prop) (a : Set α) : Set (Set α) :=
  {b | ∃ x ∈ a, ∃ y ∈ D.p x, D.block r y = b}

variable {D} {r : α → α → Prop}

lemma Sound.blockEq (h : D.Sound r) {x y} (hy : y ∈ D.s) :
    D.block r x = D.block r y ↔ r x y := by
  constructor
  · intro e
    have : y ∈ D.block r x := e.symm ▸ (show y ∈ D.block r y from ⟨hy,h.eqv.refl y⟩)
    exact this.2
  · intro b
    ext z
    exact ⟨fun hz => ⟨hz.1,h.eqv.trans (h.eqv.symm b) hz.2⟩,
      fun hz => ⟨hz.1,h.eqv.trans b hz.2⟩⟩

lemma Sound.quot (h : D.Sound r) {x} (hx : x ∈ D.s) :
    D.links r (D.block r x) = D.block r '' D.p x := by
  ext b
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    obtain ⟨w,hw,hzw⟩ := h.forth (h.eqv.symm hy.2) z hz
    exact ⟨w,hw,((h.blockEq (D.down x hx hw)).2 hzw).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨x,⟨hx,h.eqv.refl x⟩,z,hz,rfl⟩

lemma Sound.extensional (h : D.Sound r) (hf : D.step r ≤ r) :
    InjOn (D.links r) (D.block r '' D.s) := by
  have go : ∀ x ∈ D.s, ∀ y ∈ D.s, D.links r (D.block r x) = D.links r (D.block r y) →
      D.matchesFrom r x y := by
    intro x hx y hy e a ha
    rw [h.quot hx,h.quot hy] at e
    obtain ⟨b,hb,eq⟩ := (show D.block r a ∈ D.block r '' D.p y by
      rw [← e]
      exact mem_image_of_mem (D.block r) ha)
    exact ⟨b,hb,(h.blockEq (D.down y hy hb)).1 eq.symm⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
  exact (h.blockEq hy).2 (hf x y ⟨go x hx y hy e,go y hy x hx e.symm⟩)

end System

end

/-! ## Apply Boffa over prescribed vertices -/

section

variable {V α β : Type} {W : World V}

namespace System

variable {D : System α}

structure Copy (D : System α) (a : Set V) (p : V → Set V) (j : V → α) : Prop where
  down : ∀ x ∈ a, p x ⊆ a
  ext : InjOn p a
  maps : MapsTo j a D.s
  inj : InjOn j a
  pred : ∀ x ∈ a, D.p (j x) = j '' p x

variable {a : Set V} {p : V → Set V} {j : V → α}

lemma Copy.downRange (c : D.Copy a p j) : ∀ x ∈ j '' a, D.p x ⊆ j '' a := by
  rintro _ ⟨x,hx,rfl⟩
  rw [c.pred x hx]
  exact image_mono (c.down x hx)

lemma Copy.extRange (c : D.Copy a p j) : InjOn D.p (j '' a) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
  rw [c.pred x hx,c.pred y hy] at e
  have sub : ∀ u ∈ a, ∀ v ∈ a, j '' p u = j '' p v → p u ⊆ p v := by
    intro u hu v hv he z hz
    obtain ⟨w,hw,hwz⟩ := (show j z ∈ j '' p v by rw [← he]; exact mem_image_of_mem j hz)
    exact c.inj (c.down v hv hw) (c.down u hu hz) hwz ▸ hw
  exact congrArg j (c.ext hx hy (Subset.antisymm (sub x hx y hy e) (sub y hy x hx e.symm)))

lemma Copy.blocks (c : D.Copy a p j) {r : α → α → Prop} (h : D.Sound r) :
    InjOn (D.block r ∘ j) a := by
  intro x hx y hy e
  apply c.inj hx hy
  exact h.faithful (j '' a) c.maps.image_subset c.downRange c.extRange
    _ (mem_image_of_mem j hx) _ (mem_image_of_mem j hy) ((h.blockEq (c.maps hy)).1 e)

structure Realizes (D : System α) (W : World V) (m : α → V) : Prop where
  pred : ∀ x ∈ D.s, W.el (m x) = m '' D.p x
  natural : ∀ i, ∀ x ∈ D.s, ∀ y ∈ D.s, m x = m y → m (D.f i x) = m (D.f i y)
  faithful : ∀ {a : Set V} {p : V → Set V} {j : V → α}, D.Copy a p j → InjOn (m ∘ j) a

lemma realize (hs : small W.el D.s) (c : D.Copy a W.el j) :
    ∃ m, D.Realizes W m ∧ ∀ x ∈ a, m (j x) = x := by
  obtain ⟨r,h,hf⟩ := D.fixed
  let b := D.block r
  have H : MapsTo b D.s (b '' D.s) := mapsTo_image b D.s
  obtain ⟨f,hj,hp,ho⟩ := W.boffa (b '' D.s) (D.links r) a (b ∘ j)
    (W.image b hs) (by
      rintro _ ⟨x,hx,rfl⟩
      rw [show b = D.block r from rfl,h.quot hx]
      exact image_mono (D.down x hx)) (h.extensional hf) c.down
    (H.comp c.maps) (c.blocks h) (by
      intro x hx
      simp only [comp_apply,b,h.quot (c.maps hx),c.pred x hx,image_image])
  refine ⟨f ∘ b,⟨?_,?_,?_⟩,ho⟩
  · intro x hx
    simp only [comp_apply,b,hp _ (H hx),h.quot hx,image_image]
  · intro i x hx y hy e
    have rxy := (h.blockEq hy).1 (hj (H hx) (H hy) e)
    exact congrArg f ((h.blockEq (D.maps i hy)).2 (h.natural i x hx y hy rxy))
  · intro s p u g
    exact hj.comp (g.blocks h) (H.comp g.maps)

end System

end

/-! ## Descend the flips to the realized sets -/

section

variable {V α β : Type} {W : World V}

namespace System

variable {D : System α} {m : α → V}

lemma Realizes.stage (h : D.Realizes W m) :
    ∃ T : Stage W, T.dom = m '' D.s ∧ ∀ i, ∀ x ∈ D.s, T.flip i (m x) = m (D.f i x) := by
  have chooseFlip : ∀ (i : ℕ) (z : V), ∃ w,
      (z ∉ m '' D.s → w = z) ∧ ∀ x ∈ D.s, m x = z → w = m (D.f i x) := by
    intro i z
    by_cases e : z ∈ m '' D.s
    · obtain ⟨x,hx,rfl⟩ := e
      exact ⟨_,fun hnot => (hnot (mem_image_of_mem m hx)).elim,
        fun y hy hyx => h.natural i x hx y hy hyx.symm⟩
    · exact ⟨_,fun _ => rfl,fun x hx hxz => (e ⟨x,hx,hxz⟩).elim⟩
  choose F out acts using chooseFlip
  have go : ∀ i, ∀ x ∈ D.s, F i (m x) = m (D.f i x) := fun i x hx => acts i _ x hx rfl
  refine ⟨⟨m '' D.s,F,?_,?_,?_,?_,?_,?_⟩,rfl,go⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [h.pred x hx]
    exact image_mono (D.down x hx)
  · rintro i _ ⟨x,hx,rfl⟩
    rw [go i x hx]
    exact mem_image_of_mem m (D.maps i hx)
  · intro i z
    by_cases e : z ∈ m '' D.s
    · obtain ⟨x,hx,rfl⟩ := e
      rw [go i x hx,go i _ (D.maps i hx),D.inv i x hx]
    · rw [out i z e,out i z e]
  · intro i j z
    by_cases e : z ∈ m '' D.s
    · obtain ⟨x,hx,rfl⟩ := e
      rw [go i x hx,go j x hx,go i _ (D.maps j hx),go j _ (D.maps i hx),D.comm i j x hx]
    · simp only [out i z e,out j z e]
  · rintro i _ ⟨x,hx,rfl⟩
    rw [go i x hx,h.pred _ (D.maps i hx),D.auto i x hx,h.pred x hx,image_image,image_image]
    exact image_congr fun y hy => (go i y (D.down x hx hy)).symm
  · rintro _ ⟨x,hx,rfl⟩
    filter_upwards [D.point x hx] with i hi
    rw [go i x hx,hi]

end System

end

/-! ## Transport of supported diagrams -/

section

variable {V α β : Type} {W : World V}

lemma exchange {f : α → α} (hf : Involutive f) {s : Set α} {x : α} :
    x ∈ f '' s ↔ f x ∈ s := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [hf y]
  · exact fun hx => ⟨_,hx,hf x⟩

lemma imageTwice {f : α → α} (hf : Involutive f) (s : Set α) : f '' f '' s = s := by
  ext x
  rw [exchange hf,exchange hf,hf]

lemma imageComm {f g : α → α} (h : ∀ x, f (g x) = g (f x)) (s : Set α) :
    f '' g '' s = g '' f '' s := by
  rw [image_image,image_image]
  exact image_congr fun x _ => h x

lemma imageInj {f : α → α} (hf : Involutive f) : Injective (fun s : Set α => f '' s) := by
  intro s t e
  exact (imageTwice hf s).symm.trans ((congrArg (fun u => f '' u) e).trans (imageTwice hf t))

namespace Diagram

lemma inv (d : Diagram V) {f : V → V} (hf : Involutive f) : (d.map f).map f = d := by
  have hp : Involutive (Prod.map f f) := fun ⟨x,y⟩ => Prod.ext (hf x) (hf y)
  simp only [map,imageTwice hf,imageTwice hp]

lemma comm (d : Diagram V) {f g : V → V} (h : ∀ x, f (g x) = g (f x)) :
    (d.map g).map f = (d.map f).map g := by
  have hp : ∀ x : V × V, Prod.map f f (Prod.map g g x) = Prod.map g g (Prod.map f f x) :=
    fun ⟨x,y⟩ => Prod.ext (h x) (h y)
  simp only [map,imageComm h,imageComm hp]

lemma pred_map (d : Diagram V) {f : V → V} (hf : Involutive f) (x : V) :
    (d.map f).pred (f x) = f '' d.pred x := by
  have hp : Involutive (Prod.map f f) := fun ⟨u,v⟩ => Prod.ext (hf u) (hf v)
  ext y
  change (y,f x) ∈ Prod.map f f '' d.edges ↔ y ∈ f '' d.pred x
  rw [exchange hp,exchange hf]
  simp only [Prod.map_apply,hf x,pred,mem_ofPred_eq]

end Diagram

variable {T : Stage W} {d : Diagram V}

lemma Valid.down (h : Valid T d) : ∀ x ∈ d.a, d.pred x ⊆ d.a :=
  fun _ _ _ hy => (h.rel hy).1

lemma Valid.move (h : Valid T d) (i : ℕ) : Valid T (d.map (T.flip i)) := by
  have hi := T.inv i
  refine ⟨(image_mono h.inside).trans (T.maps i).image_subset,image_mono h.part,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨x,y⟩,he,rfl⟩
    exact ⟨mem_image_of_mem _ (h.rel he).1,mem_image_of_mem _ (h.rel he).2⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [d.pred_map hi,d.pred_map hi] at e
    exact congrArg (T.flip i) (h.inj hx hy (imageInj hi e))
  · rintro _ ⟨x,hx,rfl⟩
    rw [T.auto i x (h.inside (h.part hx))]
    exact image_mono (h.trans x hx)
  · rintro _ ⟨x,hx,rfl⟩
    rw [d.pred_map hi,h.old x hx,T.auto i x (h.inside (h.part hx))]
  · filter_upwards [h.fixed] with j hj
    rw [d.comm (T.commute j i),hj]

lemma supported.move {s : Set V} (h : supported T s) (i : ℕ) :
    supported T (T.flip i '' s) := by
  filter_upwards [h] with j hj
  rw [imageComm (T.commute j i),hj]

end

/-! ## A set of vertices for all requests at a stage -/

section

variable {V α β : Type} {W : World V}

lemma small.mono {el : V → Set V} {s t : Set α} (h : small el t) (hst : s ⊆ t) :
    small el s := by
  obtain ⟨x,f,hf,hm⟩ := h
  exact ⟨x,f,hf.mono hst,hm.mono_left hst⟩

inductive Node (V : Type)
  | root (x : V)
  | box (a : Set V)
  | row (d : Diagram V) (x : V)

namespace Node

variable (T : Stage W)

def live : Set (Node V)
  | root x => x ∈ T.dom
  | box a => a ⊆ T.dom ∧ supported T a
  | row d x => Valid T d ∧ x ∈ d.a

def tag (d : Diagram V) (x : V) : Node V :=
  if x ∈ d.base then root x else row d x

def prev (W : World V) : Node V → Set (Node V)
  | root x => root '' W.el x
  | box a => root '' a
  | row d x => tag d '' d.pred x

def move (i : ℕ) : Node V → Node V
  | root x => root (T.flip i x)
  | box a => box (T.flip i '' a)
  | row d x => row (d.map (T.flip i)) (T.flip i x)

lemma tag_move (i : ℕ) (d : Diagram V) (x : V) :
    move T i (tag d x) = tag (d.map (T.flip i)) (T.flip i x) := by
  have e : T.flip i x ∈ (d.map (T.flip i)).base ↔ x ∈ d.base := by
    change T.flip i x ∈ T.flip i '' d.base ↔ x ∈ d.base
    rw [exchange (T.inv i),T.inv i x]
  simp only [tag,e]
  split <;> rfl

variable {T} {d : Diagram V}

lemma tag_live (h : Valid T d) : MapsTo (tag d) d.a (live T) := by
  intro x hx
  unfold tag
  split
  · exact h.inside hx
  · exact ⟨h,hx⟩

lemma tag_injective : Injective (tag d) := by
  intro x y e
  unfold tag at e
  split_ifs at e <;> cases e <;> rfl

lemma tag_prev (h : Valid T d) (x : V) : prev W (tag d x) = tag d '' d.pred x := by
  by_cases hx : x ∈ d.base
  · change prev W (if x ∈ d.base then root x else row d x) = _
    rw [if_pos hx]
    rw [prev,h.old x hx]
    exact image_congr fun y hy => (if_pos (h.trans x hx hy)).symm
  · change prev W (if x ∈ d.base then root x else row d x) = _
    rw [if_neg hx]
    rfl

variable (T)

lemma isSmall (hs : small W.el T.dom) : small W.el (live T) := by
  let sets := {s : Set V | s ⊆ T.dom}
  let rels := {r : Set (V × V) | r ⊆ T.dom ×ˢ T.dom}
  let mk := fun p : Set V × Set V × Set (V × V) => Diagram.mk p.1 p.2.1 p.2.2
  let rows := fun p : Diagram V × V => row p.1 p.2
  have hsub : small W.el sets := W.subsets hs
  have hed : small W.el rels := W.relations hs
  have hall := W.union (W.image root hs) (W.union (W.image box hsub)
    (W.image rows (W.product (W.image mk (W.product hsub (W.product hsub hed))) hs)))
  apply small.mono hall
  rintro (x|s|⟨⟨a,b,r⟩,x⟩) hx
  · exact Or.inl (mem_image_of_mem root hx)
  · exact Or.inr (Or.inl (mem_image_of_mem box hx.1))
  · let d := Diagram.mk a b r
    have hd : Valid T d := hx.1
    have hr : r ∈ rels := fun _ he => ⟨hd.inside (hd.rel he).1,hd.inside (hd.rel he).2⟩
    exact Or.inr (Or.inr ⟨(d,x),⟨⟨(a,b,r),⟨hd.inside,hd.part.trans hd.inside,hr⟩,rfl⟩,
      hd.inside hx.2⟩,rfl⟩)

end Node

end

/-! ## The simultaneous predecessor system -/

section

variable {V α β : Type} {W : World V}

namespace Node

variable (T : Stage W)

def bundle : System (Node V) where
  s := live T
  p := prev W
  f := move T
  down := by
    rintro (x|s|⟨d,x⟩) hx _ ⟨y,hy,rfl⟩
    · exact T.down x hx hy
    · exact hx.1 hy
    · exact tag_live hx.1 (hx.1.down x hx.2 hy)
  maps := by
    rintro i (x|s|⟨d,x⟩) hx
    · exact T.maps i hx
    · exact ⟨(image_mono hx.1).trans (T.maps i).image_subset,hx.2.move i⟩
    · exact ⟨hx.1.move i,mem_image_of_mem _ hx.2⟩
  auto := by
    rintro i (x|s|⟨d,x⟩) hx
    · simp only [move,prev,T.auto i x hx,image_image]
    · simp only [move,prev,image_image]
    · simp only [move,prev,d.pred_map (T.inv i),image_image]
      exact image_congr fun y _ => (tag_move T i d y).symm
  inv := by
    rintro i (x|s|⟨d,x⟩) hx
    · simp only [move,T.inv i x]
    · simp only [move,imageTwice (T.inv i)]
    · simp only [move,d.inv (T.inv i),T.inv i x]
  comm := by
    rintro i j (x|s|⟨d,x⟩) hx
    · simp only [move,T.commute i j x]
    · simp only [move,imageComm (T.commute i j)]
    · simp only [move,d.comm (T.commute i j),T.commute i j x]
  point := by
    rintro (x|s|⟨d,x⟩) hx
    · filter_upwards [T.point x hx] with i hi
      rw [move,hi]
    · filter_upwards [hx.2] with i hi
      rw [move,hi]
    · filter_upwards [hx.1.fixed,T.point x (hx.1.inside hx.2)] with i hi hi'
      rw [move,hi,hi']

lemma oldCopy : (bundle T).Copy T.dom W.el root :=
  ⟨T.down,W.ext.injOn,fun _ h => h,(show Injective (@root V) from fun _ _ e => root.inj e).injOn,
    fun _ _ => rfl⟩

lemma newCopy {d : Diagram V} (h : Valid T d) : (bundle T).Copy d.a d.pred (tag d) :=
  ⟨h.down,h.inj,tag_live h,tag_injective.injOn,fun x _ => tag_prev h x⟩

end Node

end

/-! ## One enlargement -/

section

variable {V α β : Type} {W : World V}

structure Substage (T U : Stage W) : Prop where
  sub : T.dom ⊆ U.dom
  same : ∀ i, ∀ x ∈ T.dom, U.flip i x = T.flip i x

variable {T U Z : Stage W}

lemma Substage.refl (T : Stage W) : Substage T T := ⟨Subset.rfl,fun _ _ _ => rfl⟩

lemma Substage.trans (h : Substage T U) (g : Substage U Z) : Substage T Z :=
  ⟨h.sub.trans g.sub,fun i x hx => (g.same i x (h.sub hx)).trans (h.same i x hx)⟩

lemma Substage.image (h : Substage T U) (i : ℕ) {s : Set V} (hs : s ⊆ T.dom) :
    U.flip i '' s = T.flip i '' s := image_congr fun x hx => h.same i x (hs hx)

structure Enlargement (T U : Stage W) : Prop where
  grows : Substage T U
  size : small W.el U.dom
  subsets : ∀ s ⊆ T.dom, supported T s → carried U s
  diagrams : ∀ d : Diagram V, Valid T d →
    ∃ f : V → V, MapsTo f d.a U.dom ∧ InjOn f d.a ∧
      (∀ᶠ i in atTop, ∀ x ∈ d.a, f (T.flip i x) = U.flip i (f x)) ∧
      (∀ x ∈ d.a, W.el (f x) = f '' d.pred x) ∧ ∀ x ∈ d.base, f x = x

open Node

lemma enlarge (T : Stage W) (ht : small W.el T.dom) : ∃ U, Enlargement T U := by
  obtain ⟨m,h,old⟩ := System.realize (W := W) (isSmall T ht) (oldCopy T)
  obtain ⟨U,hu,act⟩ := h.stage
  have into : MapsTo m (live T) U.dom := by rw [hu]; exact mapsTo_image _ _
  refine ⟨U,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · intro x hx
    exact old x hx ▸ into (x := root x) hx
  · intro i x hx
    have e : U.flip i (m (root x)) = m (root (T.flip i x)) := act i _ hx
    rwa [old x hx,old _ (T.maps i hx)] at e
  · rw [hu]
    exact W.image m (isSmall T ht)
  · intro s hs fixed
    have hv : box s ∈ live T := ⟨hs,fixed⟩
    refine ⟨m (box s),into hv,?_⟩
    have e : W.el (m (box s)) = m '' (root '' s) := h.pred _ hv
    rw [e,image_image]
    exact (image_congr (g := id) fun x hx => old x (hs hx)).trans (image_id s)
  · intro d hd
    have hj := tag_live hd
    refine ⟨m ∘ tag d,into.comp hj,h.faithful (newCopy T hd),?_,?_,?_⟩
    · filter_upwards [hd.fixed] with i hi x hx
      have e : U.flip i (m (tag d x)) = m (move T i (tag d x)) := act i _ (hj hx)
      rw [tag_move,hi] at e
      exact e.symm
    · intro x hx
      have e : W.el (m (tag d x)) = m '' prev W (tag d x) := h.pred _ (hj hx)
      rw [tag_prev hd x,image_image] at e
      exact e
    · intro x hx
      simp only [comp_apply,tag,if_pos hx,old _ (hd.inside (hd.part hx))]

end

/-! ## Coherent unions -/

section

variable {V α β : Type} {W : World V}

variable {T U Z : Stage W}

lemma Substage.restrictSupport (h : Substage T U) {s : Set V} (hs : s ⊆ T.dom) :
    supported U s ↔ supported T s := by
  unfold supported
  simp only [h.image _ hs]

lemma Substage.diagram (h : Substage T U) (d : Diagram V) (hd : d.a ⊆ T.dom) (i : ℕ)
    (hb : d.base ⊆ d.a) (hr : d.edges ⊆ d.a ×ˢ d.a) :
    d.map (U.flip i) = d.map (T.flip i) := by
  have e : Prod.map (U.flip i) (U.flip i) '' d.edges =
      Prod.map (T.flip i) (T.flip i) '' d.edges := by
    apply image_congr
    rintro ⟨x,y⟩ hxy
    exact Prod.ext (h.same i x (hd (hr hxy).1)) (h.same i y (hd (hr hxy).2))
  rw [Diagram.map,Diagram.map,h.image i hd,h.image i (hb.trans hd),e]

lemma Substage.larger (h : Substage T U) {d : Diagram V} (g : Valid T d) : Valid U d :=
  ⟨g.inside.trans h.sub,g.part,g.rel,g.inj,g.trans,g.old,by
    filter_upwards [g.fixed] with i hi
    rwa [h.diagram d g.inside i g.part g.rel]⟩

lemma Substage.smaller (h : Substage T U) {d : Diagram V} (g : Valid U d)
    (hsub : d.a ⊆ T.dom) : Valid T d :=
  ⟨hsub,g.part,g.rel,g.inj,g.trans,g.old,by
    filter_upwards [g.fixed] with i hi
    rwa [← h.diagram d hsub i g.part g.rel]⟩

lemma Enlargement.weaken (e : Enlargement U Z) (h : Substage T U) : Enlargement T Z := by
  refine ⟨h.trans e.grows,e.size,fun s hs hp => e.subsets s (hs.trans h.sub)
    ((h.restrictSupport hs).2 hp),?_⟩
  intro d hd
  obtain ⟨f,hf,hj,ha,hp,ho⟩ := e.diagrams d (h.larger hd)
  refine ⟨f,hf,hj,?_,hp,ho⟩
  filter_upwards [ha] with i hi x hx
  rw [← h.same i x (hd.inside hx)]
  exact hi x hx

def coherent (I : Set V) (F : V → Stage W) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, Substage (F i) (F j) ∨ Substage (F j) (F i)

lemma paste {I : Set V} {F : V → Stage W} (c : coherent I F) :
    ∃ N : Stage W, N.dom = (⋃ i ∈ I, (F i).dom) ∧ ∀ i ∈ I, Substage (F i) N := by
  let A := ⋃ i ∈ I, (F i).dom
  have aux : ∀ (k : ℕ) (x : V), ∃ y, (x ∉ A → y = x) ∧
      ∀ i ∈ I, x ∈ (F i).dom → y = (F i).flip k x := by
    intro k x
    by_cases hx : x ∈ A
    · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.1 hx
      refine ⟨(F i).flip k x,fun hn => (hn hx).elim,?_⟩
      intro j hj hxj
      rcases c i hi j hj with h|h
      · exact (h.same k x hx').symm
      · exact h.same k x hxj
    · exact ⟨x,fun _ => rfl,fun i hi hxi => (hx (mem_iUnion₂.2 ⟨i,hi,hxi⟩)).elim⟩
  choose g out eq using aux
  have sub : ∀ i ∈ I, (F i).dom ⊆ A :=
    fun i hi _ hx => mem_iUnion₂.2 ⟨i,hi,hx⟩
  refine ⟨⟨A,g,?_,?_,?_,?_,?_,?_⟩,rfl,fun i hi => ⟨sub i hi,fun k x hx => eq k x i hi hx⟩⟩
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 hx
    exact ((F i).down x hxi).trans (sub i hi)
  · intro k x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 hx
    rw [eq k x i hi hxi]
    exact sub i hi ((F i).maps k hxi)
  · intro k x
    by_cases hx : x ∈ A
    · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 hx
      rw [eq k x i hi hxi,eq k _ i hi ((F i).maps k hxi),(F i).inv k x]
    · rw [out k x hx,out k x hx]
  · intro k l x
    by_cases hx : x ∈ A
    · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 hx
      rw [eq k x i hi hxi,eq l x i hi hxi,eq k _ i hi ((F i).maps l hxi),
        eq l _ i hi ((F i).maps k hxi),(F i).commute k l x]
    · simp only [out k x hx,out l x hx]
  · intro k x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 hx
    rw [eq k x i hi hxi,(F i).auto k x hxi]
    exact image_congr fun y hy => (eq k y i hi ((F i).down x hxi hy)).symm
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 hx
    filter_upwards [(F i).point x hxi] with k hk
    rwa [eq k x i hi hxi]

end

/-! ## Recursion over a set-like well-order -/

section

variable {V α β : Type} {W : World V}

lemma smallOne (W : World V) (x : α) : small W.el {x} := by
  have h := W.image (fun _ : ℕ => x) W.countable
  exact h.mono (singleton_subset_iff.2 ⟨0,mem_univ _,rfl⟩)

lemma smallEl (W : World V) (x : V) : small W.el (W.el x) :=
  ⟨x,id,fun _ _ _ _ h => h,fun _ h => h⟩

lemma together {I : Set V} {F : V → Stage W} {B : Stage W}
    (hb : small W.el B.dom) (hs : small W.el I) (c : coherent I F)
    (h : ∀ i ∈ I, small W.el (F i).dom ∧ Substage B (F i)) :
    ∃ U : Stage W, small W.el U.dom ∧ Substage B U ∧ ∀ i ∈ I, Enlargement (F i) U := by
  rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · exact ⟨B,hb,.refl B,fun _ hi => (notMem_empty _ hi).elim⟩
  obtain ⟨T,ht,hf⟩ := paste c
  have sm : small W.el T.dom := by
    rw [ht]
    exact W.collect (f := fun i => (F i).dom) hs fun j hj => (h j hj).1
  obtain ⟨U,e⟩ := enlarge T sm
  exact ⟨U,e.size,((h i hi).2.trans (hf i hi)).trans e.grows,fun j hj => e.weaken (hf j hj)⟩

lemma stairs (B : Stage W) (hb : small W.el B.dom) :
    ∃ F : V → Stage W, ∀ x, small W.el (F x).dom ∧ Substage B (F x) ∧
      ∀ y, W.lt y x → Enlargement (F y) (F x) := by
  let P := fun (x : V) (f : ∀ y, W.lt y x → Stage W) (T : Stage W) =>
    small W.el T.dom ∧ Substage B T ∧ ∀ y, ∀ h : W.lt y x, Enlargement (f y h) T
  let step := fun (x : V) (f : ∀ y, W.lt y x → Stage W) =>
    if h : ∃ U, P x f U then h.choose else B
  let F : V → Stage W := W.wf.fix (C := fun _ => Stage W) step
  refine ⟨F,?_⟩
  intro x
  induction x using W.wf.induction with
  | h x ih =>
    let s := {y | W.lt y x}
    have c : coherent s F := by
      intro i hi j hj
      rcases W.total i j with h|rfl|h
      · exact Or.inl ((ih j hj).2.2 i h).grows
      · exact Or.inl (.refl _)
      · exact Or.inr ((ih i hi).2.2 j h).grows
    let f := fun (y : V) (_ : W.lt y x) => F y
    have existsU : ∃ U, P x f U :=
      together hb (W.initial x) c fun i hi => ⟨(ih i hi).1,(ih i hi).2.1⟩
    have e : F x = step x f := WellFounded.fix_eq W.wf step x
    change P x f (F x)
    rw [e]
    simp only [step,dif_pos existsU]
    exact existsU.choose_spec

end

/-! ## Every small family is captured -/

section

variable {V α β : Type} {W : World V}

def captures (N : Stage W) : Prop :=
  ∀ s : Set V, small W.el s → s ⊆ N.dom →
    ∃ T U : Stage W, s ⊆ T.dom ∧ small W.el T.dom ∧ Enlargement T U ∧ Substage U N

lemma build (B : Stage W) (hb : small W.el B.dom) :
    ∃ N : Stage W, Substage B N ∧ captures N := by
  obtain ⟨F,h⟩ := stairs B hb
  have c : coherent univ F := by
    intro i _ j _
    rcases W.total i j with e|rfl|e
    · exact Or.inl ((h j).2.2 i e).grows
    · exact Or.inl (.refl _)
    · exact Or.inr ((h i).2.2 j e).grows
  obtain ⟨N,hn,sub⟩ := paste c
  refine ⟨N,(h (W.num 0)).2.1.trans (sub _ (mem_univ _)),?_⟩
  intro s hs ha
  have cover : ∀ x : V, ∃ i, x ∈ s → x ∈ (F i).dom := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨i,_,hi⟩ := mem_iUnion₂.1 (hn ▸ ha hx :
        x ∈ ⋃ i ∈ (univ : Set V), (F i).dom)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨x,fun h' => (hx h').elim⟩
  choose a hcov using cover
  obtain ⟨i,hi⟩ := W.bounded _ (W.image a hs)
  obtain ⟨j,hj⟩ := W.bounded _ (smallOne W i)
  refine ⟨F i,F j,?_,(h i).1,(h j).2.2 i (hj i rfl),sub _ (mem_univ _)⟩
  intro x hx
  exact ((h i).2.2 (a x) (hi _ (mem_image_of_mem a hx))).grows.sub (hcov x hx)

variable {N : Stage W}

lemma captures.members (g : captures N) (s : Set V) :
    carried N s ↔ small W.el s ∧ s ⊆ N.dom ∧ supported N s := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨smallEl W x,N.down x hx,?_⟩
    filter_upwards [N.point x hx] with i hi
    rw [← N.auto i x hx,hi]
  · rintro ⟨hs,hn,hsup⟩
    obtain ⟨T,U,ht,_,e,h⟩ := g s hs hn
    obtain ⟨x,hx,hxs⟩ := e.subsets s ht (((e.grows.trans h).restrictSupport ht).1 hsup)
    exact ⟨x,h.sub hx,hxs⟩

lemma captures.boffa (g : captures N) : internalBoffa N := by
  intro d hd hs
  obtain ⟨T,U,ht,_,e,h⟩ := g d.a hs hd.inside
  have t := e.grows.trans h
  obtain ⟨f,hf,hi,hj,hp,ho⟩ := e.diagrams d (t.smaller hd ht)
  refine ⟨f,fun _ hx => h.sub (hf hx),hi,?_,hp,ho⟩
  filter_upwards [hj] with i he x hx
  rw [t.same i x (ht hx),h.same i (f x) (hf hx),he x hx]

end

/-! ## Set existence in the symmetric submodel -/

section

variable {V α β : Type} {W : World V}

variable {N : Stage W}

lemma smallRange (W : World V) (f : ℕ → V) : small W.el (range f) := by
  rw [← image_univ]
  exact W.image _ W.countable

lemma stable {f : V → V} (hi : Involutive f) {s : Set V} (h : MapsTo f s s) :
    f '' s = s := by
  apply Subset.antisymm h.image_subset
  intro x hx
  exact ⟨_,h hx,hi x⟩

lemma fixedImage {f : V → V} {s : Set V} (h : ∀ x ∈ s, f x = x) : f '' s = s :=
  (image_congr (g := id) h).trans (image_id s)

lemma memFlip {x : V} (hx : x ∈ N.dom) {i : ℕ} (e : N.flip i x = x) :
    MapsTo (N.flip i) (W.el x) (W.el x) := by
  intro y hy
  have h := mem_image_of_mem (N.flip i) hy
  rwa [← N.auto i x hx,e] at h

namespace captures

variable (g : captures N)
include g

lemma pair {x y : V} (hx : x ∈ N.dom) (hy : y ∈ N.dom) : carried N {x,y} := by
  apply (g.members _).2
  have h := W.union (smallOne W x) (smallOne W y)
  rw [singleton_union] at h
  refine ⟨h,pair_subset hx hy,?_⟩
  filter_upwards [N.point x hx,N.point y hy] with i hi hj
  rw [image_pair,hi,hj]

lemma powers {x : V} (hx : x ∈ N.dom) : carried N {y ∈ N.dom | W.el y ⊆ W.el x} := by
  apply (g.members _).2
  refine ⟨?_,fun _ h => h.1,?_⟩
  · let : Nonempty V := ⟨x⟩
    apply (W.image (invFun W.el) (W.subsets (smallEl W x))).mono
    intro y hy
    exact ⟨W.el y,hy.2,leftInverse_invFun W.ext y⟩
  · filter_upwards [N.point x hx] with i hi
    apply stable (N.inv i)
    intro y hy
    refine ⟨N.maps i hy.1,?_⟩
    rw [N.auto i y hy.1]
    exact (image_mono hy.2).trans (memFlip hx hi).image_subset

lemma unions {x : V} (hx : x ∈ N.dom) : carried N (⋃ y ∈ W.el x, W.el y) := by
  apply (g.members _).2
  refine ⟨W.collect (smallEl W x) (fun y _ => smallEl W y),?_,?_⟩
  · exact iUnion₂_subset fun y hy => N.down y (N.down x hx hy)
  · filter_upwards [N.point x hx] with i hi
    apply stable (N.inv i)
    intro z hz
    obtain ⟨y,hy,hz'⟩ := mem_iUnion₂.1 hz
    refine mem_iUnion₂.2 ⟨N.flip i y,memFlip hx hi hy,?_⟩
    rw [N.auto i y (N.down x hx hy)]
    exact mem_image_of_mem _ hz'

lemma numbers (n : ℕ) : W.num n ∈ N.dom ∧ ∀ i, N.flip i (W.num n) = W.num n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs : W.el (W.num n) ⊆ N.dom := by
      rw [W.ord]
      rintro _ ⟨k,hk,rfl⟩
      exact (ih k hk).1
    have fixed : ∀ i, N.flip i '' W.el (W.num n) = W.el (W.num n) := by
      intro i
      apply fixedImage
      rw [W.ord]
      rintro _ ⟨k,hk,rfl⟩
      exact (ih k hk).2 i
    obtain ⟨x,hx,e⟩ := (g.members _).2
      ⟨smallEl W (W.num n),hs,Eventually.of_forall fixed⟩
    have hn : W.num n ∈ N.dom := W.ext e ▸ hx
    exact ⟨hn,fun i => W.ext ((N.auto i _ hn).trans (fixed i))⟩

lemma infinity : carried N (range W.num) := by
  apply (g.members _).2
  refine ⟨smallRange W W.num,range_subset_iff.2 fun n => (g.numbers n).1,?_⟩
  apply Eventually.of_forall
  intro i
  apply fixedImage
  rintro _ ⟨n,rfl⟩
  exact (g.numbers n).2 i

end captures

end

/-! ## Collecting witnesses inside one stage -/

section

variable {V α β : Type} {W : World V}

variable {N : Stage W}

lemma captures.collection (g : captures N) (x : V) (_hx : x ∈ N.dom) (R : V → V → Prop)
    (h : ∀ a ∈ W.el x, ∃ b ∈ N.dom, R a b) :
    ∃ y ∈ N.dom, ∀ a ∈ W.el x, ∃ b ∈ W.el y, R a b := by
  have aux : ∀ a, ∃ b, a ∈ W.el x → b ∈ N.dom ∧ R a b := by
    intro a
    by_cases ha : a ∈ W.el x
    · obtain ⟨b,hb⟩ := h a ha
      exact ⟨b,fun _ => hb⟩
    · exact ⟨a,fun he => (ha he).elim⟩
  choose f hf using aux
  have hm : MapsTo f (W.el x) N.dom := fun a ha => (hf a ha).1
  obtain ⟨T,U,ht,_,e,hu⟩ := g _ (W.image f (smallEl W x)) hm.image_subset
  have hfT : supported T T.dom := Eventually.of_forall fun i => stable (T.inv i) (T.maps i)
  obtain ⟨y,hy,he⟩ := e.subsets T.dom Subset.rfl hfT
  refine ⟨y,hu.sub hy,?_⟩
  rw [he]
  exact fun a ha => ⟨f a,ht (mem_image_of_mem f ha),(hf a ha).2⟩

end

/-! ## Starting from independent pairs of Quine atoms -/

section

variable {V α β : Type} {W : World V}

abbrev Atom := ℕ × Bool

def swapAt (i : ℕ) (a : Atom) : Atom := (a.1,if i = a.1 then !a.2 else a.2)

def pairsGraph : System Atom where
  s := univ
  p := fun x => {x}
  f := swapAt
  down := fun _ _ => subset_univ _
  maps := fun _ _ _ => mem_univ _
  auto := fun _ _ _ => Set.image_singleton.symm
  inv := by
    rintro i ⟨n,b⟩ _
    by_cases hi : i = n <;> simp [swapAt,hi]
  comm := by
    rintro i j ⟨n,b⟩ _
    by_cases hi : i = n <;> by_cases hj : j = n <;> simp [swapAt,hi,hj]
  point := by
    rintro ⟨n,b⟩ _
    filter_upwards [eventually_gt_atTop n] with i hi
    simp [swapAt,hi.ne']

lemma atomsSmall (W : World V) : small W.el (univ : Set Atom) := by
  have hb : small W.el (univ : Set Bool) := by
    apply (W.union (smallOne W true) (smallOne W false)).mono
    rintro (_|_) _ <;> simp
  exact (W.product W.countable hb).mono fun _ _ => ⟨trivial,trivial⟩

structure HasPairs (N : Stage W) (a : Atom → V) : Prop where
  inside : ∀ p, a p ∈ N.dom
  inj : Injective a
  flip : ∀ i p, N.flip i (a p) = a (swapAt i p)

lemma startPairs (W : World V) : ∃ (B : Stage W) (a : Atom → V),
    small W.el B.dom ∧ HasPairs B a := by
  let s := pairsGraph
  have he : InjOn s.p s.s := by
    intro x _ y _ h
    change ({x} : Set Atom) = {y} at h
    simpa using h
  obtain ⟨a,hj,hp,_⟩ := W.boffa s.s s.p ∅ (fun _ => (0,false))
    (atomsSmall W) s.down he (fun _ h => (notMem_empty _ h).elim)
    (fun _ _ => trivial) (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
  have j : Injective a := fun _ _ h => hj (mem_univ _) (mem_univ _) h
  have hr : s.Realizes W a := by
    refine ⟨hp,?_,?_⟩
    · exact fun i _ _ _ _ h => congrArg (a ∘ s.f i) (j h)
    · intro A p f c
      exact j.injOn.comp c.inj c.maps
  obtain ⟨B,hb,hf⟩ := hr.stage
  refine ⟨B,a,?_,⟨?_,j,fun i p => hf i p (mem_univ _)⟩⟩
  · rw [hb]
    exact W.image a (atomsSmall W)
  · intro p
    rw [hb]
    exact mem_image_of_mem a (mem_univ p)

lemma HasPairs.extend {B N : Stage W} {a : Atom → V} (hp : HasPairs B a) (h : Substage B N) :
    HasPairs N a :=
  ⟨fun p => h.sub (hp.inside p),hp.inj,fun i p => (h.same i _ (hp.inside p)).trans (hp.flip i p)⟩

end

/-! ## No supported selector -/

section

variable {V α β : Type} {W : World V}

variable {N : Stage W} {a : Atom → V}

lemma noSelector (g : captures N) (p : HasPairs N a) : pairsWithoutChoice N := by
  have pairs : ∀ n : ℕ, ∃ x ∈ N.dom, W.el x = {a (n,false),a (n,true)} :=
    fun n => g.pair (p.inside _) (p.inside _)
  choose b hb he using pairs
  have distinct : ∀ n, a (n,false) ≠ a (n,true) := fun n e => by
    have := p.inj e
    cases this
  have fixed : ∀ i n, N.flip i (b n) = b n := by
    intro i n
    apply W.ext
    rw [N.auto i _ (hb n),he n,image_pair,p.flip,p.flip]
    by_cases hi : i = n
    · simp only [swapAt,if_pos hi,Bool.not_false,Bool.not_true]
      exact pair_comm _ _
    · simp [swapAt,hi]
  have inModel : carried N (range b) := by
    apply (g.members _).2
    refine ⟨smallRange W b,range_subset_iff.2 hb,?_⟩
    apply Eventually.of_forall
    intro i
    apply fixedImage
    rintro _ ⟨n,rfl⟩
    exact fixed i n
  obtain ⟨s,hs,es⟩ := inModel
  refine ⟨s,hs,?_⟩
  rw [es]
  constructor
  · rintro _ ⟨n,rfl⟩
    exact ⟨_,_,distinct n,he n⟩
  · rintro ⟨f,hf,sel⟩
    obtain ⟨i,hi⟩ := hf.exists
    have h := hi (b i) (mem_range_self i)
    rw [fixed i i] at h
    have hsel := sel (b i) (mem_range_self i)
    rw [he i,mem_insert_iff,mem_singleton_iff] at hsel
    rcases hsel with hf'|hf'
    · rw [hf',p.flip] at h
      exact distinct i (by simpa [swapAt] using h)
    · rw [hf',p.flip] at h
      exact distinct i (by simpa [swapAt] using h.symm)

end

/-! ## Elementary class comprehension -/

section

variable {V α β : Type} {W : World V}

variable {T : Stage W}

lemma comprehension (p : Formula V) (h : parameters T p) :
    ∀ᶠ i in atTop, ∀ v : ℕ → V, (∀ j, v j ∈ T.dom) →
      (holds T v p ↔ holds T (T.flip i ∘ v) p) := by
  induction p with
  | equal k l =>
    exact Eventually.of_forall fun i v _ => ⟨congrArg (T.flip i),fun e => (T.inv i).injective e⟩
  | mem k l =>
    apply Eventually.of_forall
    intro i v hv
    simp only [holds,comp_apply,T.auto i _ (hv l),exchange (T.inv i),T.inv i (v k)]
  | param s k =>
    filter_upwards [h.2] with i hi v hv
    change v k ∈ s ↔ T.flip i (v k) ∈ s
    exact (show v k ∈ s ↔ v k ∈ T.flip i '' s by rw [hi]).trans (exchange (T.inv i))
  | neg p ih =>
    filter_upwards [ih h] with i hi v hv
    exact not_congr (hi v hv)
  | conj p q a b =>
    filter_upwards [a h.1,b h.2] with i ha hb v hv
    exact and_congr (ha v hv) (hb v hv)
  | existsAt k p ih =>
    filter_upwards [ih h] with i hi v hv
    have eq : ∀ x ∈ T.dom, holds T (update v k x) p ↔
        holds T (update (T.flip i ∘ v) k (T.flip i x)) p := by
      intro x hx
      rw [← comp_update]
      apply hi
      intro j
      by_cases hj : j = k
      · rwa [hj,update_self]
      · rw [update_of_ne hj]
        exact hv j
    rw [holds,holds]
    constructor
    · rintro ⟨x,hx,hp⟩
      exact ⟨_,T.maps i hx,(eq x hx).1 hp⟩
    · rintro ⟨x,hx,hp⟩
      exact ⟨_,T.maps i hx,(eq _ (T.maps i hx)).2 (by rwa [T.inv i x])⟩

end

/-! ## Kuratowski pairs -/

section

variable {V α β : Type} {W : World V}

lemma twoEl (W : World V) (x y : V) : W.el (two W x y) = {x,y} := by
  have h := W.union (smallOne W x) (smallOne W y)
  rw [singleton_union] at h
  have he := W.sets _ h
  rw [two,dif_pos he]
  exact he.choose_spec

lemma codeInj (W : World V) {x y z w : V} (h : ordered W x y = ordered W z w) :
    x = z ∧ y = w := by
  have aux : ∀ a b c d, two W a b = two W c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d e
    have eq := congrArg W.el e
    rw [twoEl,twoEl] at eq
    exact pair_eq_pair_iff.mp eq
  rcases aux _ _ _ _ h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hx : x = z := by
      rcases aux _ _ _ _ h₁ with e|e <;> exact e.1
    rcases aux _ _ _ _ h₂ with e|e
    · exact e
    · exact ⟨hx,e.2.trans (hx.symm.trans e.1)⟩
  · rcases aux _ _ _ _ h₁ with e|e <;> rcases aux _ _ _ _ h₂ with f|f <;> grind

variable {T : Stage W}

namespace PermutationModel

variable (m : PermutationModel T)
include m

lemma pairMem {x y} (hx : x ∈ T.dom) (hy : y ∈ T.dom) : two W x y ∈ T.dom := by
  obtain ⟨z,hz,he⟩ := m.pairs _ hx _ hy
  have e := W.ext (he.trans (twoEl W x y).symm)
  exact e ▸ hz

lemma orderedMem {x y} (hx : x ∈ T.dom) (hy : y ∈ T.dom) : ordered W x y ∈ T.dom :=
  m.pairMem (m.pairMem hx hx) (m.pairMem hx hy)

lemma pairFlip (i : ℕ) {x y} (hx : x ∈ T.dom) (hy : y ∈ T.dom) :
    T.flip i (two W x y) = two W (T.flip i x) (T.flip i y) := by
  apply W.ext
  rw [T.auto i _ (m.pairMem hx hy),twoEl,twoEl,image_pair]

lemma orderedFlip (i : ℕ) {x y} (hx : x ∈ T.dom) (hy : y ∈ T.dom) :
    T.flip i (ordered W x y) = ordered W (T.flip i x) (T.flip i y) := by
  unfold ordered
  rw [m.pairFlip i (m.pairMem hx hx) (m.pairMem hx hy),
    m.pairFlip i hx hx,m.pairFlip i hx hy]

end PermutationModel

end

/-! ## Internal functions, Boffa witnesses and failure of choice -/

section

variable {V α β : Type} {W : World V}

variable {T : Stage W}

namespace PermutationModel

variable (m : PermutationModel T)
include m

lemma images {s} (hs : carried T s) {f : V → V} (hm : MapsTo f s T.dom)
    (hf : supportedOn T s f) : carried T (f '' s) := by
  obtain ⟨h,_,g⟩ := (m.members s).1 hs
  refine (m.members _).2 ⟨W.image _ h,hm.image_subset,?_⟩
  filter_upwards [g,hf] with i hi he
  apply stable (T.inv i)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hi ▸ mem_image_of_mem (T.flip i) hx,he x hx⟩

lemma graphs (s) (hs : carried T s) (f : V → V) (hm : MapsTo f s T.dom) :
    carried T (graph W s f) ↔ supportedOn T s f := by
  obtain ⟨_,ha,hg⟩ := (m.members s).1 hs
  constructor
  · intro e
    have hp := ((m.members _).1 e).2.2
    filter_upwards [hp] with i hi x hx
    have he : T.flip i (ordered W x (f x)) ∈ graph W s f := by
      rw [← hi]
      exact mem_image_of_mem _ (mem_image_of_mem (fun z => ordered W z (f z)) hx)
    rw [m.orderedFlip i (ha hx) (hm hx)] at he
    obtain ⟨y,_,hy⟩ := he
    obtain ⟨ey,ef⟩ := codeInj W hy
    exact ey ▸ ef
  · intro hf
    refine m.images hs (fun x hx => m.orderedMem (ha hx) (hm hx)) ?_
    filter_upwards [hf] with i hi x hx
    rw [m.orderedFlip i (ha hx) (hm hx),hi x hx]

lemma internal : InternalLaws T := by
  refine ⟨fun p => comprehension p,?_,?_,m.graphs,?_,?_⟩
  · intro x hx y hy
    exact ⟨m.orderedMem hx hy,twoEl W _ _,by simp [twoEl],twoEl W x y⟩
  · exact fun _ _ _ _ _ _ _ _ => codeInj W
  · intro d hd ha
    have hs : carried T d.a := (m.members _).2 ⟨ha,hd.inside,by
      filter_upwards [hd.fixed] with i hi
      exact congrArg Diagram.a hi⟩
    obtain ⟨f,hm,hj,hf,hp,ho⟩ := m.bafa d hd ha
    exact ⟨f,hj,(m.graphs d.a hs f hm).2 hf,m.images hs hm hf,hp,ho⟩
  · obtain ⟨a,ha,hpair,hno⟩ := m.failure
    refine ⟨a,ha,hpair,?_⟩
    rintro ⟨f,hf,hs⟩
    have hm : MapsTo f (W.el a) T.dom :=
      fun x hx => T.down x (T.down a ha hx) (hs x hx)
    exact hno ⟨f,(m.graphs _ ⟨a,ha,rfl⟩ f hm).1 hf,hs⟩

end PermutationModel

end

end

end OMA.S_mo_220466

open OMA.S_mo_220466

theorem OMA.solution : type_of% @OMA.S_mo_220466.main := by
  intro V W
  obtain ⟨B,a,hb,hp⟩ := startPairs W
  obtain ⟨N,h,g⟩ := build B hb
  have m : PermutationModel N := ⟨g.members,fun _ hx _ hy => g.pair hx hy,fun _ hx => g.unions hx,
    fun _ hx => g.powers hx,g.infinity,g.collection,g.boffa,noSelector g (hp.extend h)⟩
  exact ⟨N,m,m.internal⟩
