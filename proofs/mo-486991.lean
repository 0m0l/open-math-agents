import OMAStatements.S_mo_486991

/-!
# Equipotent partial transversals without Choice
Source: https://mathoverflow.net/questions/486991/can-this-at-most-selection-principle-be-equivalent-to-ac
Credit: @Cameron-Lyons

The base construction used here is OpenAI, The Partition Principle
does not imply Choice (September 24, 2026), henceforth PP:
https://github.com/openai/math/blob/main/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026/partition-principle-without-choice.pdf
Thanks also to @alecdibble for pointing out the local-to-global test
for this problem in desk note 1693480. The new step is to use probes
at the smallest availability ideal, across all diagrams extending a
fixed one, and to choose actual labels in the probes.

Here is the reduction to the internal model theorem proved below.
We spell it out since the abstract reverse injections in PP by
themselves have no requirement concerning fibers.

Use the model W in PP, Sections 3–8. Work with its set A of Cohen
labels. Each label is the center of a unique active diagram. For
existence take a diagram containing the index and pass to the
corresponding subdiagram. For uniqueness pass to a common extension
and use injectivity. Identify diagrams and centers. Write C(r) for
the labels of r. The incidence matrix c and the local order matrix w
are internal: in every diagram put the fixed ground wellordering of
T on its labels by its indexing map. Take all such entries under
their diagram conditions. Permutations transport the label names and
diagrams together and leave these names invariant.

We have s ∈ C(r) precisely when s = ru for some u in T. This is
reflexive and transitive, and antisymmetric by conicality. Two active
diagrams have a common extension. A nonempty intersection of their
ranges is itself a diagram range, by the conditional join property
applied inside that extension. No diagram exhausts A. Every internal
wellorderable subset of A is contained in a single diagram: take an
ordinal enumeration, and a condition with diagram covering its
support and its Cohen coordinates. If a value outside this diagram
occurs, decide its index and ordinal, extend to include the index,
and move the extension freshly over the supporting diagram. The
enumeration is fixed while the value moves. The two conditions are
compatible by PP Lemma 3.2, exactly as in Proposition 3.8. This gives
Diagrams. Presentation and choice for wellordered indices are PP
Propositions 3.6–3.7. For a nonwellorderable image of a subset of A,
use one default value off the subset and apply PP Theorem 6.3. The
empty presentation uses an empty index. These give the remaining
background facts except for supportFacts.

For that input use the proof of PP Lemma 4.3, as follows. Let g map
D ⊆ A onto a nonwellorderable B. Use the equivalence relation of its
fibers, with the complement of D a separate class if nonempty. Its
quotient is not wellorderable. As there, work below a condition with
root diagram p supporting the data and containing the initial Cohen
support. Let N consist of values in B whose fibers occur among the
evaluations of the normalized subset names supported by p. This list
has an internal ground-indexed enumeration fixed by the stabilizer
of p, so N is wellorderable by first occurrence.

If two active diagrams meet exactly at p, and labels of D in them
map to the same value, the two supported names for their equivalence
classes are equal in the extension. Apply the ordinary truth lemma
after the Cohen step, then PP Lemma 3.5 to descend this common class
to a normalized name on p. Thus the value belongs to N. This is
precisely the descent clause of supportFacts.

Extend to q with qe = p, as in PP Section 4. It suffices to work
below such an extension of each starting condition. For any active
r with q = ra, use the independent copies in the proof of PP Lemma
4.3 with ideal U = {1}. Start with a label in D whose class is
outside the list, decided on a diagram t with tb = p. Its index is
in t and b is not 1. Restrict the witnessing Cohen condition to t
by PP Lemma 3.4. The probes m have mb = ae. Their copies rm of t
are disjoint off p. The transported Cohen conditions agree on p,
and one is active since the nonroot supports are disjoint, there
are uncountably many copies and conditions are countable. This is
the dense-set argument of PP Lemma 4.3. The transported label is
still in D and its class is outside the list.

Put s = rm. It contains p and belongs to C(r). A proper subdiagram
u of r containing q has u = rn with n dividing a and n ≠ 1. PP
Theorem 2.2(3) gives nT ∩ mT = aeT. Thus C(u) ∩ C(s) = C(p), the
predicate narrow below. This finishes supportFacts. All arguments
use fixed formulas and ground names as in PP Section 8, so the same
ordinary relative consistency input suffices. The failure of AC is
PP Proposition 3.8. The forcing construction is external to the
Lean model transfer.

In Lean the first-order constraints are checked throughout. We show
that probes at *distinct* extensions of q meet exactly at p. Even
when one extension contains the other, at least one meets their
intersection properly. Least eligible labels in the diagram orders
therefore give distinct g-values. The extensions form a large set
by directedness and the bound on wellorderable sets. Classification
reindexes our representatives by B. We then assemble the result for
all partitions, taking each part at its first slice.
-/

namespace OMA.S_mo_486991

open Function
open scoped Classical

noncomputable section

/-! ## Ordered pairs in the model -/

section

variable {M : Type} {v : World M}

lemma left_mem (z : ZF v) (a b : M) : v.e a (v.pair a b) :=
  (z.pair a b a).mpr (.inl rfl)

lemma right_mem (z : ZF v) (a b : M) : v.e b (v.pair a b) :=
  (z.pair a b b).mpr (.inr rfl)

lemma op_injective (z : ZF v) {a b x y : M} (h : v.op a b = v.op x y) :
    a = x ∧ b = y := by
  have h₁ : v.e (v.pair a a) (v.op x y) := h ▸ left_mem z _ _
  have hx : v.e x (v.pair a a) := by
    rcases (z.pair _ _ _).mp h₁ with h|h <;> rw [h] <;> exact left_mem z _ _
  have he : x = a := by simpa [z.pair] using hx
  subst x
  have h₂ : v.e (v.pair a b) (v.op a y) := h ▸ right_mem z _ _
  have h₃ : v.e (v.pair a y) (v.op a b) := h.symm ▸ right_mem z _ _
  have mid : b = a ∨ b = y := by
    apply (z.pair _ _ _).mp
    rcases (z.pair _ _ _).mp h₂ with h|h
    · have hb : v.e b (v.pair a a) := h ▸ right_mem z _ _
      rw [z.pair] at hb
      exact hb.elim (fun e => e.symm ▸ left_mem z a y) (fun e => e.symm ▸ left_mem z a y)
    · exact h ▸ right_mem z _ _
  refine ⟨rfl,mid.elim (fun e => ?_) id⟩
  subst b
  have hy : v.e y (v.pair a a) := by
    have e := (z.pair _ _ _).mp h₃
    rw [← e.elim id id]
    exact right_mem z _ _
  exact ((z.pair _ _ _).mp hy).elim Eq.symm Eq.symm

lemma product_mem (z : ZF v) {a b x y : M} (hx : v.e x a) (hy : v.e y b) :
    v.e (v.op x y) (v.prod a b) :=
  (z.product _ _ _).mpr ⟨x,y,hx,hy,rfl⟩

end

/-! ## First-order separation and graph construction -/

section

variable {M : Type} {v : World M}

lemma Term.op {Z : Type} {x y : Z → M} (h : Term v x) (k : Term v y) :
    Term v (fun z => v.op (x z) (y z)) :=
  .pair (.pair h h) (.pair h k)

lemma sepSet (z : ZF v) (a : M) (p : M → Prop)
    (hp : Form v (fun t : Unit × M => p t.2)) :
    ∃ s, ∀ x, v.e x s ↔ v.e x a ∧ p x :=
  z.sep _ hp a

lemma graphOf (z : ZF v) (a b : M) (p : M → M → Prop)
    (hp : Form v (fun t : ((Unit × M) × M) × M => p t.1.2 t.2)) :
    ∃ g, v.sub g (v.prod a b) ∧
      ∀ x y, v.e x a → v.e y b → (v.hit g x y ↔ p x y) := by
  have hf : Form v (fun t : Unit × M => ∃ x y, t.2 = v.op x y ∧ p x y) := by
    apply Form.ex
    apply Form.ex
    exact .and (.eq (.prev (.prev .top)) (.op (.prev .top) .top)) hp
  obtain ⟨g,hg⟩ := z.sep _ hf (v.prod a b)
  refine ⟨g,fun t ht => ((hg t).mp ht).1,?_⟩
  intro x y hx hy
  constructor
  · intro e
    obtain ⟨_,u,w,eu,huw⟩ := (hg _).mp e
    obtain ⟨rfl,rfl⟩ := op_injective z eu
    exact huw
  · exact fun h => (hg _).mpr ⟨product_mem z hx hy,x,y,rfl,h⟩

lemma identity_onto (z : ZF v) (a : M) : ∃ g, onto v a a g := by
  obtain ⟨g,_,hg⟩ := graphOf z a a (fun x y => x = y) (.eq (.prev .top) .top)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · exact fun x hx => ⟨x,hx,(hg x x hx hx).mpr rfl⟩
  · intro x hx y t hy ht e e'
    exact ((hg x y hx hy).mp e).symm.trans ((hg x t hx ht).mp e')
  · exact fun x hx => ⟨x,hx,(hg x x hx hx).mpr rfl⟩

end

/-! ## The separation of probes at distinct diagrams -/

section

variable {M : Type} {v : World M}

variable {a c w p q r s r' t : M}

/-- A narrow copy at a strictly larger node also meets a copy at
the smaller node only in the common root. This deals in particular
with comparable nodes, where the intersection can equal one node. -/
lemma narrow_meet (h : Diagrams v a c w) (hp : v.e p a) (hq : v.e q a)
    (hr : v.e r a) (hr' : v.e r' a) (hs : v.e s a) (ht : v.e t a)
    (hrq : v.hit c r q) (hrq' : v.hit c r' q)
    (h₁ : narrow v a c p q r s) (h₂ : narrow v a c p q r' t)
    (hne : r ≠ r') : meetAt v a c s t p := by
  obtain ⟨u,hu,hu'⟩ := h.inter r r' q hr hr' hq hrq hrq'
  obtain ⟨hru,hru'⟩ := (hu' u hu).mpr (h.refl u hu)
  have huq := (hu' q hq).mp ⟨hrq,hrq'⟩
  intro x hx
  constructor
  · rintro ⟨es,et⟩
    have eux := (hu' x hx).mp ⟨h.trans _ _ _ hr hs hx h₁.1 es,
      h.trans _ _ _ hr' ht hx h₂.1 et⟩
    by_cases he : u = r
    · have ne : u ≠ r' := he ▸ hne
      exact (h₂.2.2 u hu hru' huq ne x hx).mp ⟨eux,et⟩
    · exact (h₁.2.2 u hu hru huq he x hx).mp ⟨eux,es⟩
  · exact fun e => ⟨h.trans _ _ _ hs hp hx h₁.2.1 e,h.trans _ _ _ ht hp hx h₂.2.1 e⟩

lemma manyExtensions (z : ZF v) (h : Diagrams v a c w) (hq : v.e q a) :
    ∃ i, (∀ r, v.e r i ↔ v.e r a ∧ v.hit c r q) ∧ ¬small v i := by
  obtain ⟨i,hi⟩ := sepSet z a (fun r => v.hit c r q) (.mem (.op .top (.param q)) (.param c))
  refine ⟨i,hi,?_⟩
  intro sm
  obtain ⟨r,hr,upper⟩ := h.bound i (fun t ht => ((hi t).mp ht).1) sm
  obtain ⟨x,hx,ne⟩ := h.unbounded r hr
  obtain ⟨t,ht,htq,htx⟩ := h.common q x hq hx
  exact ne (h.trans _ _ _ hr ht hx (upper t ((hi t).mpr ⟨ht,htq⟩)) htx)

end

/-! ## Definable eligible labels -/

section

variable {M : Type} {v : World M}

lemma Term.back2 {Z : Type} {f : Z → M} (h : Term v f) :
    Term v (fun t : (Z × M) × M => f t.1.1) :=
  .prev (.prev (h))

lemma Term.back3 {Z : Type} {f : Z → M} (h : Term v f) :
    Term v (fun t : ((Z × M) × M) × M => f t.1.1.1) :=
  .prev (.prev (.prev (h)))

lemma Term.back4 {Z : Type} {f : Z → M} (h : Term v f) :
    Term v (fun t : (((Z × M) × M) × M) × M => f t.1.1.1.1) :=
  .prev (.prev (.prev (.prev (h))))

def candidate (v : World M) (a c p q n d b g r x : M) : Prop :=
  v.e x d ∧ ∃ s, v.e s a ∧ narrow v a c p q r s ∧ v.hit c s x ∧
    ∃ y, v.e y b ∧ v.hit g x y ∧ ¬v.e y n

lemma candidate_form {Z : Type} (a c p q n d b g : M) {r x : Z → M}
    (hr : Term v r) (hx : Term v x) :
    Form v (fun t => candidate v a c p q n d b g (r t) (x t)) := by
  unfold candidate narrow meetAt World.hit Ne
  repeat' first
    | assumption
    | apply Form.and | apply Form.iff | apply Form.neg | apply Form.imp
    | apply Form.ex | apply Form.all | apply Form.mem | apply Form.eq
    | apply Term.op | apply Term.top | apply Term.param | apply Term.prev
    | apply Term.back2

end

/-! ## Choosing the first eligible label in each local wellorder -/

section

variable {M : Type} {v : World M}

def best (v : World M) (a c w p q n d b g r x : M) : Prop :=
  candidate v a c p q n d b g r x ∧
    ∀ y, candidate v a c p q n d b g r y → v.hit w (v.op r x) y

lemma bestGraph (z : ZF v) (a c w p q n d b g i : M) :
    ∃ j, ∀ r x, v.e r i → v.e x d →
      (v.hit j r x ↔ best v a c w p q n d b g r x) := by
  have hf : Form v (fun t : ((Unit × M) × M) × M =>
      best v a c w p q n d b g t.1.2 t.2) := by
    unfold best
    apply Form.and (candidate_form _ _ _ _ _ _ _ _ (.prev .top) .top)
    apply Form.all
    exact .imp (candidate_form _ _ _ _ _ _ _ _ (.prev (.prev .top)) .top)
      (.mem (.op (.op (.prev (.prev .top)) (.prev .top)) .top) (.param w))
  obtain ⟨j,_,hj⟩ := graphOf z i d _ hf
  exact ⟨j,hj⟩

lemma uniqueBest (z : ZF v) {a c w : M} (h : Diagrams v a c w)
    {p q n d b g r : M} (hd : v.sub d a) (hr : v.e r a)
    (he : ∃ x, candidate v a c p q n d b g r x) :
    ∃! x, best v a c w p q n d b g r x := by
  obtain ⟨s,hs⟩ := sepSet z d (candidate v a c p q n d b g r)
    (candidate_form _ _ _ _ _ _ _ _ (.param r) .top)
  have mem (x : M) : v.e x s ↔ candidate v a c p q n d b g r x := by
    rw [hs]
    exact ⟨And.right,fun e => ⟨e.1,e⟩⟩
  have sub : v.sub s a := fun x hx => hd x ((mem x).mp hx).1
  have inside : ∀ x, v.e x s → v.hit c r x := by
    intro x hx
    obtain ⟨_,u,hu,hru,hux,_⟩ := (mem x).mp hx
    exact h.trans r u x hr hu (sub x hx) hru.1 hux
  obtain ⟨x,hx⟩ := he
  have result := h.localMin r s hr sub inside ⟨x,(mem x).mpr hx⟩
  simpa only [mem,best] using result

end

/-! ## A nonwellorderable set of representatives from distinct fibers -/

section

variable {M : Type} {v : World M}

/-- A family indexed by i of representatives from d with pairwise
different images under g. No demand that the image equals the index. -/
def separates (v : World M) (i d b g j : M) : Prop :=
  maps v i d j ∧ ∀ r t x y u, v.e r i → v.e t i → v.e x d → v.e y d → v.e u b →
    v.hit j r x → v.hit j t y → v.hit g x u → v.hit g y u → r = t

lemma separateLarge (z : ZF v) {a c w : M} (h : Background v a c w)
    {d b g : M} (hd : v.sub d a) (hg : onto v d b g) (hb : ¬small v b) :
    ∃ i j, v.sub i a ∧ ¬small v i ∧ separates v i d b g j := by
  obtain ⟨p,q,n,hp,hq,_,_,descent,probe⟩ := h.supports d b g hd hg hb
  obtain ⟨i,hi,large⟩ := manyExtensions z h.diagrams hq
  obtain ⟨j,hj⟩ := bestGraph z a c w p q n d b g i
  have unique (r : M) (hr : v.e r i) : ∃! x, best v a c w p q n d b g r x := by
    obtain ⟨hra,hrq⟩ := (hi r).mp hr
    obtain ⟨s,hs,hns,x,y,hx,hy,hsx,hg',hy'⟩ := probe r hra hrq
    exact uniqueBest z h.diagrams hd hra ⟨x,hx,s,hs,hns,hsx,y,hy,hg',hy'⟩
  refine ⟨i,j,fun r hr => ((hi r).mp hr).1,large,⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨x,hx,_⟩ := unique r hr
    exact ⟨x,hx.1.1,(hj r x hr hx.1.1).mpr hx⟩
  · intro r hr x y hx hy ex ey
    exact (unique r hr).unique ((hj r x hr hx).mp ex) ((hj r y hr hy).mp ey)
  · intro r t x y u hr ht hx hy hu ex ey gx gy
    by_contra ne
    obtain ⟨hra,hrq⟩ := (hi r).mp hr
    obtain ⟨hta,htq⟩ := (hi t).mp ht
    obtain ⟨_,s,hs,hns,hsx,k,hk,gk,hkn⟩ := ((hj r x hr hx).mp ex).1
    obtain ⟨_,l,hl,hnl,hly,_⟩ := ((hj t y ht hy).mp ey).1
    have inter := narrow_meet h.diagrams hp hq hra hta hs hl hrq htq hns hnl ne
    have hu' := descent s l hs hl inter x y u hx hy hu hsx hly gx gy
    exact hkn ((hg.1.2 x hx u k hu hk gx gk) ▸ hu')

end

/-! ## Changing the index of an internal family -/

section

variable {M : Type} {v : World M}

lemma changeIndex (z : ZF v) {a b i j k : M} (hj : bij v a b j) (hk : bij v a i k) :
    ∃ u, maps v b i u ∧ inj v b i u := by
  have hf : Form v (fun t : ((Unit × M) × M) × M =>
      ∃ x, v.e x a ∧ v.hit j x t.1.2 ∧ v.hit k x t.2) := by
    apply Form.ex
    exact .and (.mem .top (.param a)) (.and
      (.mem (.op .top (.prev (.prev .top))) (.param j))
      (.mem (.op .top (.prev .top)) (.param k)))
  obtain ⟨u,_,hu⟩ := graphOf z b i
    (fun x y => ∃ t, v.e t a ∧ v.hit j t x ∧ v.hit k t y) hf
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a',ha',ej⟩ := hj.1.2 x hx
    obtain ⟨y,hy,ek⟩ := hk.1.1.1 a' ha'
    exact ⟨y,hy,(hu x y hx hy).mpr ⟨a',ha',ej,ek⟩⟩
  · intro x hx y y' hy hy' e e'
    obtain ⟨r,hr,jr,kr⟩ := (hu x y hx hy).mp e
    obtain ⟨s,hs,js,ks⟩ := (hu x y' hx hy').mp e'
    obtain rfl := hj.2 r s x hr hs hx jr js
    exact hk.1.1.2 r hr y y' hy hy' kr ks
  · intro x x' y hx hx' hy e e'
    obtain ⟨r,hr,jr,kr⟩ := (hu x y hx hy).mp e
    obtain ⟨s,hs,js,ks⟩ := (hu x' y hx' hy).mp e'
    obtain rfl := hk.2 r s y hr hs hy kr ks
    exact hj.1.1.2 r hr x x' hx hx' jr js

lemma composed (z : ZF v) {a b d f g : M} (hf : maps v a b f) (hg : maps v b d g) :
    ∃ j, v.sub j (v.prod a d) ∧ maps v a d j ∧
      ∀ x y, v.e x a → v.e y d → v.hit j x y →
        ∃ t, v.e t b ∧ v.hit f x t ∧ v.hit g t y := by
  have he : Form v (fun t : ((Unit × M) × M) × M =>
      ∃ x, v.e x b ∧ v.hit f t.1.2 x ∧ v.hit g x t.2) := by
    apply Form.ex
    exact .and (.mem .top (.param b)) (.and
      (.mem (.op (.prev (.prev .top)) .top) (.param f))
      (.mem (.op .top (.prev .top)) (.param g)))
  obtain ⟨j,sub,hj⟩ := graphOf z a d
    (fun x y => ∃ t, v.e t b ∧ v.hit f x t ∧ v.hit g t y) he
  refine ⟨j,sub,⟨?_,?_⟩,fun x y hx hy e => (hj x y hx hy).mp e⟩
  · intro x hx
    obtain ⟨t,ht,ft⟩ := hf.1 x hx
    obtain ⟨y,hy,gy⟩ := hg.1 t ht
    exact ⟨y,hy,(hj x y hx hy).mpr ⟨t,ht,ft,gy⟩⟩
  · intro x hx y y' hy hy' e e'
    obtain ⟨r,hr,fr,gr⟩ := (hj x y hx hy).mp e
    obtain ⟨s,hs,fs,gs⟩ := (hj x y' hx hy').mp e'
    obtain rfl := hf.2 x hx r s hr hs fr fs
    exact hg.2 r hr y y' hy hy' gr gs

end

/-! ## Local sections for all quotients of subsets of the label set -/

section

variable {M : Type} {v : World M}

/-- All quotients, including partial domains and wellorderable quotients. -/
lemma localSections (z : ZF v) {a c w : M} (h : Background v a c w)
    {d b g : M} (hd : v.sub d a) (hg : onto v d b g) :
    ∃ j, separates v b d b g j := by
  by_cases sm : small v b
  · obtain ⟨k,_,hk⟩ := graphOf z b d (fun y x => v.hit g x y)
      (.mem (.op .top (.prev .top)) (.param g))
    have ht : total v b d k := by
      intro y hy
      obtain ⟨x,hx,ex⟩ := hg.2 y hy
      exact ⟨x,hx,(hk y x hy hx).mpr ex⟩
    obtain ⟨j,hj,sel⟩ := h.ordinalChoice b sm d k ht
    refine ⟨j,hj,?_⟩
    intro r t x y u hr ht' hx hy hu ex ey gx gy
    have gxr := (hk r x hr hx).mp (sel r x hr hx ex)
    have gyt := (hk t y ht' hy).mp (sel t y ht' hy ey)
    exact (hg.1.2 x hx r u hr hu gxr gx).trans (hg.1.2 y hy u t hu ht' gy gyt)
  obtain ⟨i,j,sub,hi,hj⟩ := separateLarge z h hd hg sm
  obtain ⟨f,hf⟩ := identity_onto z i
  obtain ⟨k,hk⟩ := h.classify _ _ _ sub hf hi
  obtain ⟨l,hl⟩ := h.classify _ _ _ hd hg sm
  obtain ⟨u,hu,iu⟩ := changeIndex z hl hk
  obtain ⟨r,_,hr,er⟩ := composed z hu hj.1
  refine ⟨r,hr,?_⟩
  intro s t x y b' hs ht hx hy hb ex ey gx gy
  obtain ⟨s',hs',us,js⟩ := er s x hs hx ex
  obtain ⟨t',ht',ut,jt⟩ := er t y ht hy ey
  obtain rfl := hj.2 s' t' x y b' hs' ht' hx hy hb js jt gx gy
  exact iu s t s' hs ht hs' us ut

end

/-! ## The first slice meeting a part -/

section

variable {M : Type} {v : World M}

def reaches (v : World M) (x f i t b : M) : Prop :=
  ∃ y, v.e y x ∧ v.hit f (v.op i t) y ∧ v.e y b

def appears (v : World M) (a x f i b : M) : Prop :=
  ∃ t, v.e t a ∧ reaches v x f i t b

def starts (v : World M) (a x f k l i b : M) : Prop :=
  appears v a x f i b ∧ ∀ j, v.e j k → appears v a x f j b → v.hit l i j

def piece (v : World M) (a x p f k l i d : M) : Prop :=
  ∀ b, v.e b d ↔ v.e b p ∧ starts v a x f k l i b

lemma appears_form {Z : Type} (a x f : M) {i b : Z → M} (hi : Term v i) (hb : Term v b) :
    Form v (fun t => appears v a x f (i t) (b t)) := by
  unfold appears reaches World.hit
  repeat' first
    | assumption
    | apply Form.and | apply Form.ex | apply Form.mem
    | apply Term.op | apply Term.top | apply Term.param | apply Term.prev | apply Term.back2

lemma starts_form {Z : Type} (a x f k l : M) {i b : Z → M} (hi : Term v i) (hb : Term v b) :
    Form v (fun t => starts v a x f k l (i t) (b t)) := by
  unfold starts
  apply Form.and (appears_form _ _ _ hi hb)
  apply Form.all
  exact .imp (.mem .top (.param k)) (.imp (appears_form _ _ _ .top (.prev hb))
    (.mem (.op (.prev hi) .top) (.param l)))

lemma exists_piece (z : ZF v) (a x p f k l i : M) :
    ∃ d, piece v a x p f k l i d :=
  sepSet z p (starts v a x f k l i) (starts_form _ _ _ _ _ (.param i) .top)

lemma firstAppearance (z : ZF v) {a x p f k l : M} (hp : partition v x p)
    (hf : onto v (v.prod k a) x f) (hl : ordered v k l) {b : M} (hb : v.e b p) :
    ∃! i, v.e i k ∧ starts v a x f k l i b := by
  obtain ⟨s,hs⟩ := sepSet z k (fun i => appears v a x f i b)
    (appears_form _ _ _ .top (.param b))
  obtain ⟨sub,y,hy⟩ := hp.1 b hb
  obtain ⟨u,hu,eu⟩ := hf.2 y (sub y hy)
  obtain ⟨i,t,hi,ht,rfl⟩ := (z.product _ _ _).mp hu
  have hi' := (hs i).mpr ⟨hi,t,ht,y,sub y hy,eu,hy⟩
  have hmin := hl.2 s (fun j hj => ((hs j).mp hj).1) ⟨i,hi'⟩
  have test (j : M) : minimum v s l j ↔ v.e j k ∧ starts v a x f k l j b := by
    simp only [minimum,hs,starts]
    exact ⟨fun h => ⟨h.1.1,h.1.2,fun r hr e => h.2 r ⟨hr,e⟩⟩,
      fun h => ⟨⟨h.1,h.2.1⟩,fun r hr => h.2.2 r hr.1 hr.2⟩⟩
  simpa only [test] using hmin

end

/-! ## Choosing points of the original set in a single slice -/

section

variable {M : Type} {v : World M}

def liftOn (v : World M) (x d j : M) : Prop :=
  maps v d x j ∧
    (∀ b y, v.e b d → v.e y x → v.hit j b y → ∃ u, v.e u d ∧ v.e y u) ∧
    (∀ b b' y y' u, v.e b d → v.e b' d → v.e y x → v.e y' x → v.e u d →
      v.hit j b y → v.hit j b' y' → v.e y u → v.e y' u → b = b')

lemma part_unique {x p y b t : M} (hp : partition v x p)
    (hy : v.e y x) (hb : v.e b p) (ht : v.e t p) (h : v.e y b) (e : v.e y t) : b = t :=
  (hp.2 y hy).unique ⟨hb,h⟩ ⟨ht,e⟩

lemma liftPiece (z : ZF v) {a c w : M} (h : Background v a c w)
    {x p f k l i d : M} (hp : partition v x p) (hf : maps v (v.prod k a) x f)
    (hi : v.e i k) (hd : piece v a x p f k l i d) :
    ∃ j, v.sub j (v.prod p x) ∧ liftOn v x d j := by
  have dp : v.sub d p := fun b hb => ((hd b).mp hb).1
  have test : Form v (fun u : Unit × M => ∃ b, v.e b d ∧ reaches v x f i u.2 b) := by
    unfold reaches World.hit
    repeat' first
      | apply Form.ex | apply Form.and | apply Form.mem
      | apply Term.op | apply Term.top | apply Term.param | apply Term.prev | apply Term.back2
  obtain ⟨s,hs⟩ := sepSet z a (fun t => ∃ b, v.e b d ∧ reaches v x f i t b) test
  have sa : v.sub s a := fun t ht => ((hs t).mp ht).1
  have test' : Form v (fun u : ((Unit × M) × M) × M => reaches v x f i u.1.2 u.2) := by
    unfold reaches World.hit
    repeat' first
      | apply Form.ex | apply Form.and | apply Form.mem
      | apply Term.op | apply Term.top | apply Term.param | apply Term.prev | apply Term.back2
  obtain ⟨g,_,hg⟩ := graphOf z s d (reaches v x f i) test'
  have sg : onto v s d g := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro t ht
      obtain ⟨_,b,hb,e⟩ := (hs t).mp ht
      exact ⟨b,hb,(hg t b ht hb).mpr e⟩
    · intro t ht b b' hb hb' e e'
      obtain ⟨y,hy,fy,ey⟩ := (hg t b ht hb).mp e
      obtain ⟨u,hu,fu,eu⟩ := (hg t b' ht hb').mp e'
      obtain rfl := hf.2 _ (product_mem z hi (sa t ht)) y u hy hu fy fu
      exact part_unique hp hy (dp _ hb) (dp _ hb') ey eu
    · intro b hb
      obtain ⟨t,ht,e⟩ := ((hd b).mp hb).2.1
      have ts := (hs t).mpr ⟨ht,b,hb,e⟩
      exact ⟨t,ts,(hg t b ts hb).mpr e⟩
  obtain ⟨m,hm⟩ := localSections z h sa sg
  obtain ⟨l',_,hl⟩ := graphOf z s x (fun t y => v.hit f (v.op i t) y)
    (.mem (.op (.op (.param i) (.prev .top)) .top) (.param f))
  have ml : maps v s x l' := by
    constructor
    · intro t ht
      obtain ⟨y,hy,fy⟩ := hf.1 _ (product_mem z hi (sa t ht))
      exact ⟨y,hy,(hl t y ht hy).mpr fy⟩
    · intro t ht y u hy hu ey eu
      exact hf.2 _ (product_mem z hi (sa t ht)) y u hy hu
        ((hl t y ht hy).mp ey) ((hl t u ht hu).mp eu)
  obtain ⟨j,sub,mj,ej⟩ := composed z hm.1 ml
  refine ⟨j,?_,mj,?_,?_⟩
  · intro r hr
    obtain ⟨b,y,hb,hy,rfl⟩ := (z.product _ _ _).mp (sub _ hr)
    exact product_mem z (dp _ hb) hy
  · intro b y hb hy e
    obtain ⟨t,ht,_,ty⟩ := ej b y hb hy e
    obtain ⟨u,hu,gu⟩ := sg.1.1 t ht
    obtain ⟨y',hy',fy',eu⟩ := (hg t u ht hu).mp gu
    obtain rfl := ml.2 t ht y y' hy hy' ty ((hl t y' ht hy').mpr fy')
    exact ⟨u,hu,eu⟩
  · intro b b' y y' u hb hb' hy hy' hu ey ey' eu eu'
    obtain ⟨t,ht,mt,ty⟩ := ej b y hb hy ey
    obtain ⟨t',ht',mt',ty'⟩ := ej b' y' hb' hy' ey'
    exact hm.2 b b' t t' u hb hb' ht ht' hu mt mt'
      ((hg t u ht hu).mpr ⟨y,hy,(hl t y ht hy).mp ty,eu⟩)
      ((hg t' u ht' hu).mpr ⟨y',hy',(hl t' y' ht' hy').mp ty',eu'⟩)

end

/-! ## The property of being a valid assignment is first-order -/

section

variable {M : Type} {v : World M}

lemma Term.back5 {Z : Type} {f : Z → M} (h : Term v f) :
    Term v (fun t : ((((Z × M) × M) × M) × M) × M => f t.1.1.1.1.1) :=
  .prev (.prev (.prev (.prev (.prev (h)))))

lemma liftOn_form {Z : Type} (x : M) {d j : Z → M} (hd : Term v d) (hj : Term v j) :
    Form v (fun u => liftOn v x (d u) (j u)) := by
  unfold liftOn maps total single World.hit
  repeat' first
    | assumption
    | apply Form.and | apply Form.imp | apply Form.ex | apply Form.all | apply Form.mem | apply Form.eq
    | apply Term.op | apply Term.top | apply Term.param | apply Term.prev
    | apply Term.back2 | apply Term.back3 | apply Term.back4 | apply Term.back5

def assignment (v : World M) (a x p f k l i j : M) : Prop :=
  ∃ d, piece v a x p f k l i d ∧ liftOn v x d j

lemma assignment_form {Z : Type} (a x p f k l : M) {i j : Z → M} (hi : Term v i) (hj : Term v j) :
    Form v (fun u => assignment v a x p f k l (i u) (j u)) := by
  unfold assignment
  apply Form.ex
  apply Form.and
  · unfold piece
    apply Form.all
    exact .iff (.mem .top (.prev .top)) (.and (.mem .top (.param p))
      (starts_form _ _ _ _ _ (.prev (.prev hi)) .top))
  · exact liftOn_form x .top (.prev hj)

end

/-! ## One use of ordinal choice and assembly of the graphs -/

section

variable {M : Type} {v : World M}

lemma simultaneous (z : ZF v) {a c w : M} (h : Background v a c w)
    {x p f k l : M} (hp : partition v x p) (hf : maps v (v.prod k a) x f)
    (hl : ordered v k l) :
    ∃ m, maps v k (v.pow (v.prod p x)) m ∧
      ∀ i j, v.e i k → v.e j (v.pow (v.prod p x)) → v.hit m i j → assignment v a x p f k l i j := by
  obtain ⟨g,_,hg⟩ := graphOf z k (v.pow (v.prod p x)) (assignment v a x p f k l)
    (assignment_form _ _ _ _ _ _ (.prev .top) .top)
  have hg' : total v k (v.pow (v.prod p x)) g := by
    intro i hi
    obtain ⟨d,hd⟩ := exists_piece z a x p f k l i
    obtain ⟨j,sub,hj⟩ := liftPiece z h hp hf hi hd
    have hmem := (z.power _ _).mpr sub
    exact ⟨j,hmem,(hg i j hi hmem).mpr ⟨d,hd,hj⟩⟩
  obtain ⟨m,hm,em⟩ := h.ordinalChoice k ⟨l,hl⟩ _ g hg'
  exact ⟨m,hm,fun i j hi hj e => (hg i j hi hj).mp (em i j hi hj e)⟩

def assembled (v : World M) (a x p f k l m b y : M) : Prop :=
  ∃ i j, v.e i k ∧ v.e j (v.pow (v.prod p x)) ∧ v.hit m i j ∧
    starts v a x f k l i b ∧ v.hit j b y

lemma assembled_form (a x p f k l m : M) :
    Form v (fun t : ((Unit × M) × M) × M => assembled v a x p f k l m t.1.2 t.2) := by
  unfold assembled
  apply Form.ex
  apply Form.ex
  exact .and (.mem (.prev .top) (.param k))
    (.and (.mem .top (.param _)) (.and (.mem (.op (.prev .top) .top) (.param m))
      (.and (starts_form _ _ _ _ _ (.prev .top) (.prev (.prev (.prev .top))))
        (.mem (.op (.prev (.prev (.prev .top))) (.prev (.prev .top))) .top))))

lemma allPieces (z : ZF v) {a c w : M} (h : Background v a c w)
    {x p : M} (hp : partition v x p) : ∃ j, liftOn v x p j := by
  obtain ⟨k,l,f,hl,hf⟩ := h.present x
  obtain ⟨m,hm,em⟩ := simultaneous z h hp hf.1 hl
  obtain ⟨j,_,hj⟩ := graphOf z p x (assembled v a x p f k l m) (assembled_form _ _ _ _ _ _ _)
  have entry {b y i j' : M} (hb : v.e b p) (hy : v.e y x) (e : v.hit j b y)
      (hi : v.e i k) (start : starts v a x f k l i b)
      (hj' : v.e j' (v.pow (v.prod p x))) (e' : v.hit m i j') :
      v.hit j' b y := by
    obtain ⟨i',j'',hi',hj'',e'',st,hit⟩ := (hj b y hb hy).mp e
    obtain rfl := (firstAppearance z hp hf hl hb).unique ⟨hi,start⟩ ⟨hi',st⟩
    obtain rfl := hm.2 i hi j' j'' hj' hj'' e' e''
    exact hit
  refine ⟨j,⟨?_,?_⟩,?_,?_⟩
  · intro b hb
    obtain ⟨i,⟨hi,st⟩,_⟩ := firstAppearance z hp hf hl hb
    obtain ⟨g,hg,eg⟩ := hm.1 i hi
    obtain ⟨d,hd,ld⟩ := em i g hi hg eg
    obtain ⟨y,hy,ey⟩ := ld.1.1 b ((hd b).mpr ⟨hb,st⟩)
    exact ⟨y,hy,(hj b y hb hy).mpr ⟨i,g,hi,hg,eg,st,ey⟩⟩
  · intro b hb y y' hy hy' ey ey'
    obtain ⟨i,g,hi,hg,eg,st,e⟩ := (hj b y hb hy).mp ey
    obtain ⟨d,hd,ld⟩ := em i g hi hg eg
    exact ld.1.2 b ((hd b).mpr ⟨hb,st⟩) y y' hy hy' e (entry hb hy' ey' hi st hg eg)
  · intro b y hb hy ey
    obtain ⟨i,g,hi,hg,eg,st,e⟩ := (hj b y hb hy).mp ey
    obtain ⟨d,hd,ld⟩ := em i g hi hg eg
    obtain ⟨u,hu,eu⟩ := ld.2.1 b y ((hd b).mpr ⟨hb,st⟩) hy e
    exact ⟨u,((hd u).mp hu).1,eu⟩
  · intro b b' y y' u hb hb' hy hy' hu ey ey' eu eu'
    obtain ⟨i,g,hi,hg,eg,st,e⟩ := (hj b y hb hy).mp ey
    obtain ⟨i',g',hi',hg',eg',st',e'⟩ := (hj b' y' hb' hy').mp ey'
    obtain ⟨d,hd,ld⟩ := em i g hi hg eg
    obtain ⟨d',hd',ld'⟩ := em i' g' hi' hg' eg'
    have hbd := (hd b).mpr ⟨hb,st⟩
    have hbd' := (hd' b').mpr ⟨hb',st'⟩
    obtain ⟨t,ht,et⟩ := ld.2.1 b y hbd hy e
    obtain ⟨t',ht',et'⟩ := ld'.2.1 b' y' hbd' hy' e'
    have e₁ := part_unique hp hy (((hd t).mp ht).1) hu et eu
    have e₂ := part_unique hp hy' (((hd' t').mp ht').1) hu et' eu'
    subst t
    subst t'
    obtain rfl := (firstAppearance z hp hf hl hu).unique
      ⟨hi,((hd u).mp ht).2⟩ ⟨hi',((hd' u).mp ht').2⟩
    have h' := ((hd' b').mp hbd').2
    exact ld.2.2 b b' y y' u hbd ((hd b').mpr ⟨hb',h'⟩) hy hy' ht
      e (entry hb' hy' ey' hi h' hg eg) eu eu'

end

/-! ## The actual subset and its bijection with the partition -/

section

variable {M : Type} {v : World M}

lemma selectAll (z : ZF v) {a c w : M} (h : Background v a c w) :
    selection v := by
  intro x p hp
  obtain ⟨j,hj,cover,apart⟩ := allPieces z h hp
  have test : Form v (fun t : Unit × M => ∃ b, v.e b p ∧ v.hit j b t.2) := by
    apply Form.ex
    exact .and (.mem .top (.param p)) (.mem (.op .top (.prev .top)) (.param j))
  obtain ⟨s,hs⟩ := sepSet z x (fun y => ∃ b, v.e b p ∧ v.hit j b y) test
  have sub : v.sub s x := fun y hy => ((hs y).mp hy).1
  refine ⟨s,j,sub,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro b hb
    obtain ⟨y,hy,e⟩ := hj.1 b hb
    exact ⟨y,(hs y).mpr ⟨hy,b,hb,e⟩,e⟩
  · exact fun b hb y u hy hu => hj.2 b hb y u (sub y hy) (sub u hu)
  · exact fun y hy => ((hs y).mp hy).2
  · intro b b' y hb hb' hy e e'
    have yx := sub y hy
    obtain ⟨u,hu,eu⟩ := cover b y hb yx e
    exact apart b b' y y u hb hb' yx yx hu e e' eu eu
  · intro u y y' hu hy hy' ey ey'
    obtain ⟨yx,b,hb,e⟩ := (hs y).mp hy
    obtain ⟨yx',b',hb',e'⟩ := (hs y').mp hy'
    obtain rfl := apart b b' y y' u hb hb' yx yx' hu e e' ey ey'
    exact hj.2 b hb y y' yx yx' e e'

end

end

end OMA.S_mo_486991

open OMA.S_mo_486991

theorem OMA.solution : type_of% @OMA.S_mo_486991.main := by
  refine ⟨fun _ _ _ _ _ z h => selectAll z h,?_⟩
  rintro ⟨U,V,a,c,w,z,h,noAC⟩
  exact ⟨U,V,z,selectAll z h,noAC⟩
