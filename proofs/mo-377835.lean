import OMAStatements.S_mo_377835

/-!
# What a single countable ordinal sequence can code
Source: https://mathoverflow.net/questions/377835/what-kind-of-objects-can-code-a-universe
Credit: @Cameron-Lyons

The answer depends on the quotation marks. For genuine generics
over the given ground the answer in general is no in both cases.
For normal Prikry forcing there is an exact criterion. For mere
cofinal sequences, with only the stated cardinal requirements, both
answers are positive if adding reals is allowed. The no-bounded-subsets
version in Asaf Karagila's comments fails even for class forcing.

The following identifies the formal statements with the forcing
arguments. We use the set forcing theorem, standard forcing properties
and the Jensen coding theorem in the question as outside results.
Mohammad Golshani's comments discuss coding with two sequences.
All the results here concern just one sequence.

1. Genuine Prikry sequences. Let U be any normal measure on κ in V
and let C be Prikry generic over V for U. Use L[U] in the predicate
sense, so the full ambient U need not be a member. Then

                  V ∩ L[C] = L[U].

Consequently V[C] = L[C] if and only if V = L[U].

Put N = L[U]. On old subsets Y of κ the test Y ∈ U is exactly
eventual membership of C in Y, by genericity and the ultrafilter
law. This is tail_test. Compute the predicate hierarchy of N in
L[C] stage by stage using that test on subsets of κ and false on
other objects. Induction gives the correct hierarchy since at each
stage all arguments so far are old. Thus N is contained in L[C].
The restriction U' = U ∩ N belongs to N, by taking a level containing
all of P(κ) of N and using the predicate. It is a normal measure
there. C is Prikry generic for U' over N by Mathias's criterion
(see Fact 3.6, Ur Ya'ar, Iterating the cofinality-ω constructible
model, https://doi.org/10.1017/jsl.2022.93). Hence N[C] = L[C].
The filter is recovered from the sequence by stem and tail membership.

Take X ⊆ θ in V ∩ N[C] and an N-name τ for X. In V choose a Prikry
condition (s,A) in the generic forcing the evaluation of τ by the
inner generic to equal the old X. Every V-generic sequence induces
the inner generic as above. Take A above the stem. For each i < θ
form in N the set T i of finite continuations l such that some
inner condition (s followed by l, B) forces i ∈ τ. The finite
stem s belongs to N, even when A does not.

These data satisfy fixedBy. If i ∈ X, any refinement (s,D) with
D ⊆ A in U forces the inner evaluation positive. Take a deciding
inner condition from the induced filter. Its stem and s are both
prefixes of the sequence. If shorter it can be extended to s in N.
The remaining finite continuation is increasing and drawn from D,
which gives the required witness back in V. Conversely, a continuation
from A in T i supplies an inner positive condition. In V extend
(s,A) by that continuation and intersect A with the inner tail set,
cutting off the used ordinals. This forces the induced filter to
contain that positive condition. Thus i ∈ X.

The theorem old_reading gives an explicit definition of X in N.
It is the set of i for which T i has positive measure for some
finite Fubini power of U. If every power fails, normality yields a
measure-one set avoiding all increasing tuples from T i, contradicting
fixedBy when i ∈ X. A positive power supplies a tuple from A.
For data of N, the finite-iterate tests agree using U and U' by
induction on the length, since the section sets computed in N are
old and U' agrees on them. This proves the intersection assertion
for sets of ordinals. For an arbitrary common set use rank induction.
Its members belong to N, so a well-order in N of a sufficiently
high rank of N codes the set by a common subset of an ordinal.
Finally the converse direction of the criterion uses N[C] = L[C].

2. The class-forcing obstruction. In any ZFC universe W, suppose
X ⊆ θ for an infinite cardinal θ is in L[C] for countable C ⊆ Ord.
Then X ∈ L_γ[D] for some γ < θ⁺ and countable D ⊆ γ.

Here is the precise connection to Coded. Choose a high enough
level of L[C] containing X, all the ordinal positions below θ and
the parameter, enumerating C by c (one can adjoin a dummy ordinal
for the empty code). The stage of a set is the least i with the
set in L_(i+1)[C]. The axioms Realizes are just the recursion
by definable subsets. An ordinal i first enters at step i+1,
since the ordinals of the previous level are i. In reverse, collapse
an extensional presentation by its decreasing membership relation.
By induction the images of the objects with pos below i make up
L_i for the indicated predicate. At the next step the two defining
clauses give both inclusions. The unary predicate is the range of c
on the ordinal positions. The readSet operation takes intersection
with the specified initial segment. For the application to X itself,
all members of X are those ordinal positions. Restriction keeps them
all, so the object still represents X itself. More generally the read
set is in L[D] by separation, whether or not it is that object.

The proof builds a small closed diagram containing θ many required
ordinals, the code, and the object. It closes under definition
parameters, separating members, comprehension and existential
witnesses. It also proves by back-and-forth that any other presentation
of the compressed hierarchy gives the same sets on the distinguished
initial segment. Thus it suffices to have one old presentation per
small parameter and height, as expressed by OldLevels.

Start with a GCH universe M, with a measurable κ if desired. Force
over M with Add(ω₁,1) by countable conditions, obtaining V = M[H].
This preserves GCH, adds no countable sequences of ordinals and
preserves measurability by smallness (the ultrapower fixes this
forcing and lifts with the same generic). Let W be any outer ZFC
model of V with the same ordinals, the same ω₁ and ω₂, and no new
countable sequences below ω₂. Then H cannot belong to L[C] for
any countable set C of ordinals in W.

Indeed put θ = ω₁, and take as old sets the subsets of θ in M.
Each compressed order can be replaced by its ordinal type below ω₂.
Its countable parameter is in M, and the initial embedding of θ is
unique. Build the corresponding level in M and transport its indices
back. This verifies OldLevels by absoluteness of the definable-subset
recursion and satisfaction for a given set structure. The conclusion
would put H in M. In particular no extension preserving cardinals
and adding no bounded subsets of κ can do the proposed coding.
The argument does not require the outer extension to come from a set
forcing or the countable code to be generic.

3. Genuine Namba sequences. Start instead with M satisfying GCH
and add H by Add(ω₃,1) with conditions of size below ω₃. Again
GCH is preserved. This adds no subsets of ω₂, so the whole ordinary
Namba poset P (trees of finite sequences from ω₂) is unchanged.
The two-step forcing is a product. For G Namba generic over M[H],
the first generic H is not in M[G]. This is independent below:
for every P-name for a subset, pick an unused bit of the first
condition, decide that bit of the P-name and extend the first
condition oppositely. Thus for the Namba branch b, L[b] ⊆ M[G]
misses H. This counterexample already uses a ground constructible
from a set if we take M = L. For a general obstruction to coding
by set forcing from grounds with no set code, compare Theorem 58
of Fuchs, Hamkins and Reitz, Set-theoretic geology.

4. Positive readings. Under GCH, Jensen code first into a real r,
preserving cardinals, so the intermediate universe is L[r].
Use Namba forcing there below the tree of strictly increasing
sequences whose nth entry has form 2·α + r(n), in ordinal arithmetic.
Every node has ω₂ successors. The generic branch decodes r.
It determines the filter since for each tree one can strengthen
into it or put the stem outside it. Hence the result is L[b].
This branch is Namba generic over the intermediate universe.
When the starting V is itself L[r], the example works directly
over V and adds no real by the Namba theorem under CH. In general
the preliminary coding can add a real.

For the cofinal-sequence reading at a measurable κ, start with
GCH, take a Prikry generic b and then Jensen code by r. Ordinary
Prikry forcing preserves GCH here, by no bounded subsets, size
κ⁺ and κ⁺-cc for the count of names at κ and above. The single
sequence n ↦ 2·b(n) + r(n) recovers both, so the extension is
constructible from it. The two forcing steps preserve cardinals.
Doubling plus one stays below either target ordinal, a ground
uncountable initial ordinal. This sequence need not be Prikry
generic. The arguments distinguish the genuine forcing questions
from a further possible problem about arbitrary non-generic
singularizing sequences with no new reals and arbitrary collapses.

-/

namespace OMA.S_mo_377835

open Set Function Cardinal
open scoped Classical Cardinal

noncomputable section

/-! ## Transferring formulas and their existential witnesses -/

section

variable {K I J D E : Type} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {M : Book I D} {N : Book J E} {c : ℕ → I} {d : ℕ → J} {R : D → E → Prop}

lemma var_transfer {v : List D} {w : List E} (h : List.Forall₂ R v w)
    (a : ℕ) {P : D → Prop} {Q : E → Prop} (hp : ∀ x y, R x y → (P x ↔ Q y)) :
    atVar v a P ↔ atVar w a Q := by
  induction h generalizing a with
  | nil => simp [atVar]
  | @cons x y v w hxy _ ih =>
    cases a with
    | zero => simpa [atVar] using hp x y hxy
    | succ n => simpa only [atVar,List.getElem?_cons_succ] using ih n

def atoms (M : Book I D) (N : Book J E) (c : ℕ → I) (d : ℕ → J) (R : D → E → Prop) :=
  (∀ x y, R x y → (mark M c x ↔ mark N d y)) ∧
  ∀ x y, R x y → ∀ a b, R a b → (x = a ↔ y = b) ∧ (M.mem x a ↔ N.mem y b)

def hits (M : Book I D) (N : Book J E) (c : ℕ → I) (i : I) (j : J) (R : D → E → Prop) :=
  ∀ (φ : Formula) (v : List D) (w : List E), List.Forall₂ R v w →
    eval M c i (.ex φ) v → ∃ x y, R x y ∧ M.pos x < i ∧ N.pos y < j ∧ eval M c i φ (x :: v)

lemma transfer {i : I} {j : J} (ha : atoms M N c d R) (hl : hits M N c i j R)
    (hr : hits N M d j i (flip R)) (φ : Formula) {v : List D} {w : List E}
    (h : List.Forall₂ R v w) : eval M c i φ v ↔ eval N d j φ w := by
  induction φ generalizing v w with
  | mem a b =>
    exact var_transfer h a (fun x y hxy => var_transfer h b
      (fun z u hzu => (ha.2 x y hxy z u hzu).2))
  | eq a b =>
    exact var_transfer h a (fun x y hxy => var_transfer h b
      (fun z u hzu => (ha.2 x y hxy z u hzu).1))
  | marked a => exact var_transfer h a ha.1
  | neg φ ih => exact not_congr (ih h)
  | conj φ ψ ih ik => exact and_congr (ih h) (ik h)
  | ex φ ih =>
    constructor
    · intro e
      obtain ⟨x,y,hxy,_,hy,hf⟩ := hl φ v w h e
      exact ⟨y,hy,(ih (.cons hxy h)).mp hf⟩
    · intro e
      obtain ⟨y,x,hxy,_,hx,hf⟩ := hr φ w v (List.Forall₂.flip h) e
      exact ⟨x,hx,(ih (.cons hxy h)).mpr hf⟩

end

/-! ## Comparison by well-founded membership -/

section

variable {I D E : Type} [LinearOrder I] {M : Book I D} {N : Book I E}
    {c : ℕ → I} {R : D → E → Prop}

lemma descends (hm : Realizes M c) {x y : D} (h : M.mem x y) : M.pos x < M.pos y := by
  obtain ⟨_,_,_,hd⟩ := hm.2.2.2.1 y
  exact ((hd _).mp h).1

def mates (M : Book I D) (N : Book I E) (R : D → E → Prop) :=
  ∀ x y, R x y ↔ (∀ a, M.mem a x → ∃ b, N.mem b y ∧ R a b) ∧
    (∀ b, N.mem b y → ∃ a, M.mem a x ∧ R a b)

omit [LinearOrder I] in
lemma reverse_mates (h : mates M N R) : mates N M (flip R) :=
  fun y x => (h x y).trans and_comm

lemma mates_exist [WellFoundedLT I] (hm : Realizes M c) (N : Book I E) :
    ∃ R, mates M N R := by
  have wf : WellFounded M.mem :=
    Subrelation.wf (fun {_ _} h => descends hm h)
      (InvImage.wf M.pos (wellFounded_lt (α := I)))
  let F : ∀ x : D, (∀ a, M.mem a x → E → Prop) → E → Prop :=
    fun x rec y => (∀ a (h : M.mem a x), ∃ b, N.mem b y ∧ rec a h b) ∧
      (∀ b, N.mem b y → ∃ a, ∃ h : M.mem a x, rec a h b)
  let Q := wf.fix (C := fun _ => E → Prop) F
  refine ⟨Q, fun x y => ?_⟩
  have eq : Q x = F x (fun a _ => Q a) := WellFounded.fix_eq _ _ _
  rw [eq]
  simp only [F, exists_prop]

lemma mate_unique [WellFoundedLT I] (hm : Realizes M c) (hn : Realizes N c)
    (h : mates M N R) : ∀ {x y z}, R x y → R x z → y = z := by
  have wf : WellFounded M.mem :=
    Subrelation.wf (fun {_ _} h => descends hm h)
      (InvImage.wf M.pos (wellFounded_lt (α := I)))
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro y z hxy hxz
    apply hn.1
    intro a
    constructor
    · intro hay
      obtain ⟨b,hbx,hba⟩ := ((h x y).mp hxy).2 a hay
      obtain ⟨d,hdz,hbd⟩ := ((h x z).mp hxz).1 b hbx
      exact (ih b hbx hba hbd).symm ▸ hdz
    · intro haz
      obtain ⟨b,hbx,hba⟩ := ((h x z).mp hxz).2 a haz
      obtain ⟨d,hdy,hbd⟩ := ((h x y).mp hxy).1 b hbx
      exact (ih b hbx hba hbd).symm ▸ hdy

lemma mate_ord [WellFoundedLT I] (hm : Realizes M c) (hn : Realizes N c)
    (h : mates M N R) (i : I) : R (M.ord i) (N.ord i) := by
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    apply (h _ _).mpr
    constructor
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := (hm.2.2.1 a i).mp ha
      exact ⟨_, (hn.2.2.1 _ i).mpr ⟨j,hj,rfl⟩, ih j hj⟩
    · intro b hb
      obtain ⟨j,hj,rfl⟩ := (hn.2.2.1 b i).mp hb
      exact ⟨_, (hm.2.2.1 _ i).mpr ⟨j,hj,rfl⟩, ih j hj⟩

end

/-! ## Transfer on earlier levels -/

section

variable {I D E : Type} [LinearOrder I] {M : Book I D} {N : Book I E}
    {c : ℕ → I} {R : D → E → Prop}

lemma mate_atoms [WellFoundedLT I] (hm : Realizes M c) (hn : Realizes N c)
    (h : mates M N R) : atoms M N c c R := by
  have l := @mate_unique I D E _ M N c R _ hm hn h
  have r := @mate_unique I E D _ N M c (flip R) _ hn hm (reverse_mates h)
  constructor
  · intro x y hxy
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨n,l hxy (mate_ord hm hn h _)⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n,r hxy (mate_ord hm hn h _)⟩
  · intro x y hxy a b hab
    constructor
    · constructor
      · rintro rfl
        exact l hxy hab
      · rintro rfl
        exact r hxy hab
    · constructor
      · intro hx
        obtain ⟨z,hz,hxz⟩ := ((h _ _).mp hab).1 x hx
        exact (l hxz hxy) ▸ hz
      · intro hy
        obtain ⟨z,hz,hzy⟩ := ((h _ _).mp hab).2 y hy
        exact (r hzy hxy) ▸ hz

def reached (M : Book I D) (N : Book I E) (R : D → E → Prop) (i : I) :=
  ∀ x, M.pos x < i → ∃ y, N.pos y < i ∧ R x y

lemma earlier_list {i : I} (h : reached M N R i) {v : List D} (he : earlier M i v) :
    ∃ w, earlier N i w ∧ List.Forall₂ R v w := by
  induction v with
  | nil => exact ⟨[],by simp [earlier],.nil⟩
  | cons x xs ih =>
    obtain ⟨y,hy,hxy⟩ := h x (he x (by simp))
    obtain ⟨w,hw,hr⟩ := ih (fun u hu => he u (by simp [hu]))
    refine ⟨y :: w,?_,.cons hxy hr⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h'
    · exact hy
    · exact hw z h'

lemma reached_hits {i : I} (h : reached M N R i) (c : ℕ → I) :
    hits M N c i i R := by
  rintro φ v w _ ⟨x,hx,hf⟩
  obtain ⟨y,hy,hxy⟩ := h x hx
  exact ⟨x,y,hxy,hx,hy,hf⟩

end

/-! ## Independence of the presentation -/

section

variable {I D E : Type} [LinearOrder I] {M : Book I D} {N : Book I E}
    {c : ℕ → I} {R : D → E → Prop}

def reachedThru (M : Book I D) (N : Book I E) (R : D → E → Prop) (i : I) :=
  ∀ x, M.pos x = i → ∃ y, N.pos y ≤ i ∧ R x y

lemma reach_next [WellFoundedLT I] (hm : Realizes M c) (hn : Realizes N c)
    (h : mates M N R) {i : I} (l : reached M N R i) (r : reached N M (flip R) i) :
    reachedThru M N R i := by
  intro x hx
  obtain ⟨φ,v,hv,hd⟩ := hm.2.2.2.1 x
  rw [hx] at hv hd
  obtain ⟨w,hw,hwv⟩ := earlier_list l hv
  obtain ⟨y,hy,hd'⟩ := hn.2.2.2.2 i φ w hw
  refine ⟨y,hy,(h x y).mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨hla,hf⟩ := (hd a).mp ha
    obtain ⟨b,hlb,hab⟩ := l a hla
    have t := transfer (mate_atoms hm hn h) (reached_hits l c) (reached_hits r c)
      φ (.cons hab hwv)
    exact ⟨b,(hd' b).mpr ⟨hlb,t.mp hf⟩,hab⟩
  · intro b hb
    obtain ⟨hlb,hf⟩ := (hd' b).mp hb
    obtain ⟨a,hla,hab⟩ := r b hlb
    have t := transfer (mate_atoms hm hn h) (reached_hits l c) (reached_hits r c)
      φ (.cons hab hwv)
    exact ⟨a,(hd a).mpr ⟨hla,t.mpr hf⟩,hab⟩

lemma agree_at [WellFoundedLT I] (hm : Realizes M c) (hn : Realizes N c)
    (h : mates M N R) (i : I) :
    reachedThru M N R i ∧ reachedThru N M (flip R) i := by
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    have l : reached M N R i := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := (ih _ hx).1 x rfl
      exact ⟨y,hy.trans_lt hx,hxy⟩
    have r : reached N M (flip R) i := by
      intro y hy
      obtain ⟨x,hx,hxy⟩ := (ih _ hy).2 y rfl
      exact ⟨x,hx.trans_lt hy,hxy⟩
    exact ⟨reach_next hm hn h l r,reach_next hn hm (reverse_mates h) r l⟩

lemma translate [WellFoundedLT I] (hm : Realizes M c) (hn : Realizes N c)
    {K : Type} (e : K → I) (x : D) : ∃ y, readSet N e y = readSet M e x := by
  obtain ⟨Q,hQ⟩ := mates_exist hm N
  obtain ⟨y,_,hxy⟩ := (agree_at hm hn hQ (M.pos x)).1 x rfl
  refine ⟨y,Set.ext fun k => ?_⟩
  exact ((mate_atoms hm hn hQ).2 _ _ (mate_ord hm hn hQ (e k)) x y hxy).2.symm

end

/-! ## Closing an infinite set without increasing its cardinality -/

section

variable {D : Type} {k : Cardinal.{0}}

lemma size_union (hk : ℵ₀ ≤ k) {S T : Set D} (hs : #S ≤ k) (ht : #T ≤ k) :
    #↥(S ∪ T) ≤ k :=
  (mk_union_le S T).trans ((add_le_add hs ht).trans_eq (add_eq_self hk))

lemma size_many (hk : ℵ₀ ≤ k) {A : Type} (F : A → Set D) (ha : #A ≤ k) (hf : ∀ a, #(F a) ≤ k) :
    #↥(⋃ a, F a) ≤ k :=
  (mk_iUnion_le F).trans ((mul_le_mul' ha (ciSup_le' hf)).trans_eq (mul_eq_self hk))

def closeStep (out : List D → Set D) (S : Set D) :=
  S ∪ ⋃ v : List S, out (v.map Subtype.val)

lemma cheap_step (hk : ℵ₀ ≤ k) (out : List D → Set D) (ho : ∀ v, (out v).Countable)
    {S : Set D} (hs : #S ≤ k) : #↥(closeStep out S) ≤ k := by
  apply size_union hk hs
  apply size_many hk _ ((mk_list_le_max _).trans (max_le hk hs))
  intro v
  exact (ho _).le_aleph0.trans hk

def inside (v : List D) (S : Set D) := ∀ x ∈ v, x ∈ S

lemma finite_stage (f : ℕ → Set D) (hf : Monotone f) (v : List D)
    (hv : inside v (⋃ n, f n)) : ∃ n, inside v (f n) := by
  induction v with
  | nil => exact ⟨0,by simp [inside]⟩
  | cons a v ih =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hv a (by simp))
    obtain ⟨m, hm⟩ := ih (fun x hx => hv x (by simp [hx]))
    refine ⟨max n m, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|h
    · exact hf (le_max_left n m) hn
    · exact hf (le_max_right n m) (hm _ h)

lemma small_hull (hk : ℵ₀ ≤ k) (out : List D → Set D) (ho : ∀ v, (out v).Countable)
    {S : Set D} (hs : #S ≤ k) :
    ∃ H : Set D, S ⊆ H ∧ #H ≤ k ∧ ∀ v, inside v H → out v ⊆ H := by
  let f : ℕ → Set D := Nat.rec S (fun _ h => closeStep out h)
  have hf : Monotone f := monotone_nat_of_le_succ fun n => subset_union_left
  refine ⟨⋃ n, f n, subset_iUnion f 0, size_many hk f (mk_nat.le.trans hk) ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact cheap_step hk out ho ih
  · intro v hv
    obtain ⟨n, hn⟩ := finite_stage f hf v hv
    let w : List ↥(f n) := v.attachWith (· ∈ f n) hn
    have he : w.map Subtype.val = v := List.attachWith_map_subtype_val hn
    intro x hx
    refine Set.mem_iUnion.mpr ⟨n+1,.inr (Set.mem_iUnion.mpr ⟨w,?_⟩)⟩
    change x ∈ out (w.map Subtype.val)
    rwa [he]

end

/-! ## Selecting the countable families of required operations -/

section

variable {I D : Type} [LinearOrder I] {M : Book I D} {c : ℕ → I} {H : Set D}

def closedBook (M : Book I D) (c : ℕ → I) (H : Set D) :=
  (∀ x ∈ H, M.ord (M.pos x) ∈ H) ∧
  (∀ x ∈ H, ∀ y ∈ H, (∀ z ∈ H, M.mem z x ↔ M.mem z y) → x = y) ∧
  (∀ x ∈ H, ∃ φ v, inside v H ∧ earlier M (M.pos x) v ∧ defines M c (M.pos x) φ v x) ∧
  (∀ i, M.ord i ∈ H → ∀ φ v, inside v H → earlier M i v →
    ∃ y ∈ H, M.pos y ≤ i ∧ defines M c i φ v y) ∧
  ∀ i, M.ord i ∈ H → ∀ φ v, inside v H → eval M c i (.ex φ) v →
    ∃ y ∈ H, M.pos y < i ∧ eval M c i φ (y :: v)

lemma chooseSep (hm : Realizes M c) (x y : D) :
    ∃ z, (M.mem z x ↔ M.mem z y) → x = y := by
  by_cases he : x = y
  · exact ⟨x,fun _ => he⟩
  · have hn : ¬ ∀ z, M.mem z x ↔ M.mem z y := fun h => he (hm.1 x y h)
    obtain ⟨z,hz⟩ := not_forall.mp hn
    exact ⟨z, fun h => False.elim (hz h)⟩

lemma witnesses (hm : Realizes M c) :
    ∃ out : List D → Set D, (∀ v, (out v).Countable) ∧
    ∀ H : Set D, (∀ v, inside v H → out v ⊆ H) → closedBook M c H := by
  choose sep hs using chooseSep hm
  choose form args hargs using hm.2.2.2.1
  have hdef : ∀ i φ v, ∃ y, earlier M i v → M.pos y ≤ i ∧ defines M c i φ v y := by
    intro i φ v
    by_cases he : earlier M i v
    · obtain ⟨y,hy⟩ := hm.2.2.2.2 i φ v he
      exact ⟨y, fun _ => hy⟩
    · exact ⟨M.ord i,fun h => False.elim (he h)⟩
  have hex : ∀ i φ v, ∃ y, eval M c i (.ex φ) v → M.pos y < i ∧ eval M c i φ (y :: v) := by
    intro i φ v
    by_cases he : eval M c i (.ex φ) v
    · obtain ⟨y,hy⟩ := he
      exact ⟨y, fun _ => hy⟩
    · exact ⟨M.ord i,fun h => False.elim (he h)⟩
  choose defn hd using hdef
  choose ex hx using hex
  let out : List D → Set D := fun l =>
    match l with
    | [] => ∅
    | x :: v => {M.ord (M.pos x)} ∪ ({sep x (v.headD x)} ∪
        ({z | z ∈ args x} ∪ (range (fun φ => defn (M.pos x) φ v) ∪
          range (fun φ => ex (M.pos x) φ v))))
  refine ⟨out,?_,?_⟩
  · rintro (_|⟨x,v⟩)
    · exact Set.countable_empty
    · exact (countable_singleton _).union ((countable_singleton _).union
        ((List.finite_toSet _).countable.union ((countable_range _).union (countable_range _))))
  · intro W hw
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x h
      exact hw [x] (by simpa [inside]) (.inl rfl)
    · intro x h y k hh
      apply hs x y
      exact hh _ (hw [x,y] (by simp [inside,h,k]) (.inr (.inl rfl)))
    · intro x h
      exact ⟨form x,args x, fun z hz => hw [x] (by simpa [inside]) (.inr (.inr (.inl hz))),
        hargs x⟩
    · intro i hi φ v hv he
      refine ⟨_,?_,hd i φ v he⟩
      have hh := hw (M.ord i :: v) (by simp [inside,hi]; exact hv)
      simp only [out,hm.2.1 i] at hh
      exact hh (.inr (.inr (.inr (.inl ⟨φ,rfl⟩))))
    · intro i hi φ v hv he
      refine ⟨_,?_,hx i φ v he⟩
      have hh := hw (M.ord i :: v) (by simp [inside,hi]; exact hv)
      simp only [out,hm.2.1 i] at hh
      exact hh (.inr (.inr (.inr (.inr ⟨φ,rfl⟩))))

end

/-! ## Relativizing the hierarchy to its closed diagram -/

section

variable {I D : Type} [LinearOrder I] {M : Book I D} {c : ℕ → I} {H : Set D}

def stages (M : Book I D) (H : Set D) := {i | M.ord i ∈ H}

def subBook (h : closedBook M c H) : Book (stages M H) H where
  mem a b := M.mem a b
  pos a := ⟨M.pos a,h.1 a a.property⟩
  ord i := ⟨M.ord i,i.property⟩

def subCode (hc : ∀ n, M.ord (c n) ∈ H) (n : ℕ) : stages M H := ⟨c n, hc n⟩

def link (H : Set D) (x : D) (y : H) := x = y.val

lemma link_args (v : List H) : List.Forall₂ (link H) (v.map Subtype.val) v := by
  induction v with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

lemma link_inside {v : List D} {w : List H} (h : List.Forall₂ (link H) v w) :
    inside v H := by
  induction h with
  | nil => simp [inside]
  | @cons x y xs ys hxy _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h'
    · exact (show a = y.val from hxy).symm ▸ y.property
    · exact ih a h'

lemma sub_eval (h : closedBook M c H) (hc : ∀ n, M.ord (c n) ∈ H)
    (i : stages M H) (φ : Formula) (v : List H) :
    eval M c i φ (v.map Subtype.val) ↔ eval (subBook h) (subCode hc) i φ v := by
  apply transfer (R := link H) _ _ _ φ (link_args v)
  · constructor
    · rintro _ x rfl
      constructor
      · rintro ⟨n,hn⟩
        exact ⟨n, Subtype.ext hn⟩
      · rintro ⟨n,hn⟩
        exact ⟨n,congrArg Subtype.val hn⟩
    · rintro _ x rfl _ y rfl
      exact ⟨Subtype.val_injective.eq_iff,Iff.rfl⟩
  · intro ψ l w hl hf
    obtain ⟨y,hy,hp,he⟩ := h.2.2.2.2 i i.property ψ l (link_inside hl) hf
    exact ⟨y, ⟨y,hy⟩, rfl,hp,hp,he⟩
  · rintro ψ w l _ ⟨x,hx,he⟩
    exact ⟨x,x.val,rfl,hx,hx,he⟩

lemma sub_earlier (h : closedBook M c H) (i : stages M H) (v : List H) :
    earlier M i.val (v.map Subtype.val) ↔ earlier (subBook h) i v := by
  constructor
  · intro he a ha
    exact he a.val (List.mem_map_of_mem ha)
  · rintro he x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact he a ha

lemma sub_defines (h : closedBook M c H) (hc : ∀ n, M.ord (c n) ∈ H)
    (i : stages M H) (φ : Formula) (v : List H) (y : H)
    (hd : defines M c i.val φ (v.map Subtype.val) y.val) :
    defines (subBook h) (subCode hc) i φ v y := by
  intro x
  exact (hd x.val).trans (and_congr Iff.rfl (sub_eval h hc i φ (x :: v)))

end

/-! ## Checking every clause after compression -/

section

variable {I D : Type} [LinearOrder I] {M : Book I D} {c : ℕ → I} {H : Set D}

lemma sub_realizes (hm : Realizes M c) (h : closedBook M c H)
    (hc : ∀ n, M.ord (c n) ∈ H) :
    Realizes (subBook h) (subCode hc) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y hx
    exact Subtype.ext (h.2.1 x x.property y y.property (fun z hz => hx ⟨z,hz⟩))
  · intro i
    exact Subtype.ext (hm.2.1 i)
  · intro x i
    constructor
    · intro hx
      obtain ⟨j,hj,he⟩ := (hm.2.2.1 x i).mp hx
      exact ⟨⟨j, show M.ord j ∈ H from he ▸ x.property⟩, hj, Subtype.ext he⟩
    · rintro ⟨a,ha,rfl⟩
      exact (hm.2.2.1 _ _).mpr ⟨a.val,ha,rfl⟩
  · intro x
    obtain ⟨φ,v,hv,he,hd⟩ := h.2.2.1 x x.property
    let w : List H := v.attachWith (· ∈ H) hv
    have hw : w.map Subtype.val = v := List.attachWith_map_subtype_val hv
    refine ⟨φ,w,(sub_earlier h _ _).mp ?_,sub_defines h hc _ _ _ _ ?_⟩
    · rw [hw]
      exact he
    · rw [hw]
      exact hd
  · intro i φ v hv
    have he := (sub_earlier h _ _).mpr hv
    obtain ⟨y,hy,hp,hd⟩ := h.2.2.2.1 i i.property φ _ (link_inside (link_args v)) he
    exact ⟨⟨y,hy⟩,hp,sub_defines h hc _ _ _ _ hd⟩

lemma stage_size (hm : Realizes M c) (H : Set D) : #(stages M H) ≤ #H := by
  let f : stages M H → H := fun i => ⟨M.ord i, i.property⟩
  apply mk_le_of_injective (f := f)
  intro a b h
  apply Subtype.ext
  have he : M.ord a = M.ord b := congrArg Subtype.val h
  simpa only [hm.2.1] using congrArg M.pos he

lemma sub_init {K : Type} [LinearOrder K] {e : K → I} (he : Init e)
    (h : ∀ k, M.ord (e k) ∈ H) : Init (fun k => (⟨e k,h k⟩ : stages M H)) := by
  refine ⟨fun {_ _} h => he.1 h, ?_⟩
  intro k j hj
  obtain ⟨l,hl⟩ := he.2 k j.val hj
  exact ⟨l,Subtype.ext hl⟩

end

/-! ## The sharp height-size bound and confinement to the old sets -/

section

variable {K I D : Type} [LinearOrder K] [LinearOrder I]

omit [LinearOrder K] [LinearOrder I] in
lemma countable_bound (hk : ℵ₀ ≤ #K) (M : Book I D) (e : K → I) (c : ℕ → I) (y : D) :
    #↥(insert y (range (M.ord ∘ e) ∪ range (M.ord ∘ c))) ≤ #K := by
  have h : #↥(range (M.ord ∘ e) ∪ range (M.ord ∘ c)) ≤ #K :=
    size_union hk mk_range_le (mk_range_le.trans (mk_nat.le.trans hk))
  exact mk_insert_le.trans ((add_le_add h (one_lt_aleph0.le.trans hk)).trans_eq (add_eq_self hk))

lemma compress (hk : ℵ₀ ≤ #K) {X : Set K} (hx : Coded X) : SmallCode X := by
  obtain ⟨J,ordj,wfj,c,e,A,m,y,he,hm,ex⟩ := hx
  obtain ⟨out,ho,ho'⟩ := witnesses hm
  obtain ⟨H,hH,hs,hw⟩ := small_hull hk out ho (countable_bound hk m e c y)
  have h := ho' H hw
  have hc : ∀ n, m.ord (c n) ∈ H := fun n => hH (.inr (.inr ⟨n,rfl⟩))
  have hi : ∀ k, m.ord (e k) ∈ H := fun k => hH (.inr (.inl ⟨k,rfl⟩))
  let g : K → stages m H := fun k => ⟨e k,hi k⟩
  have hg : Init g := sub_init he hi
  have hsmall : #(stages m H) = #K :=
    le_antisymm ((stage_size hm H).trans hs) (mk_le_of_injective hg.1.injective)
  have hmodel := sub_realizes hm h hc
  refine ⟨stages m H, inferInstance, inferInstance, subCode hc, g, hsmall,hg,
    ⟨_,_,hmodel⟩, ?_⟩
  intro E N hn
  obtain ⟨z,hz⟩ := translate hmodel hn g ⟨y,hH (.inl rfl)⟩
  exact ⟨z,hz.trans ex⟩

lemma enlarge {X : Set K} (hx : SmallCode X) : Coded X := by
  obtain ⟨J,oj,wj,c,e,_,he,⟨A,m,hm⟩,h⟩ := hx
  obtain ⟨y,hy⟩ := h A m hm
  exact ⟨J,oj,wj,c,e,A,m,y,he,hm,hy⟩

lemma contained (hk : ℵ₀ ≤ #K) {A : Set (Set K)} (ha : OldLevels A)
    {X : Set K} (hx : Coded X) : X ∈ A := by
  obtain ⟨J,oj,wj,c,e,hs,he,_,h⟩ := compress hk hx
  obtain ⟨D,M,hm,hM⟩ := ha J c e hs.le he
  obtain ⟨y,rfl⟩ := h D M hm
  exact hM y

end

/-! ## The finite-power reading of an old Prikry value -/

section

variable {K : Type} [LinearOrder K] {U : Set (Set K)} {A : Set K}

lemma positive_tuples (hu : DiagonalMeasure U) (ha : A ∈ U) {n : ℕ}
    {T : Set (List K)} (h : large U n T) : ∃ l ∈ T, fromSet l A := by
  induction n generalizing T with
  | zero => exact ⟨[],h,by simp [fromSet]⟩
  | succ n ih =>
    let E := {x | large U n (sectionAt T x)}
    have hne : (A ∩ E).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (fun e => hu.1 (e ▸ hu.2.2.1 A E ha h))
    obtain ⟨x,hx,hxe⟩ := hne
    obtain ⟨l,hl,hin⟩ := ih (T := sectionAt T x) hxe
    refine ⟨x :: l,hl,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|h'
    · exact hx
    · exact hin y h'

lemma avoid_level (hu : DiagonalMeasure U) (n : ℕ) (T : Set (List K))
    (ht : ¬ large U n T) :
    ∃ B ∈ U, ∀ l ∈ T, l.length = n → l.Pairwise (· < ·) → fromSet l B → False := by
  induction n generalizing T with
  | zero =>
    refine ⟨Set.univ, hu.2.1, fun l hl he _ _ => ?_⟩
    rw [List.length_eq_zero_iff.mp he] at hl
    exact ht hl
  | succ n ih =>
    let E := {x | large U n (sectionAt T x)}
    have hneg : Eᶜ ∈ U := (hu.2.2.2.1 E).resolve_left ht
    have hex : ∀ x, ∃ B ∈ U, x ∉ E →
        ∀ l ∈ sectionAt T x, l.length = n → l.Pairwise (· < ·) → fromSet l B → False := by
      intro x
      by_cases he : x ∈ E
      · exact ⟨_,hu.2.1,fun h => False.elim (h he)⟩
      · obtain ⟨B,hb,hB⟩ := ih (sectionAt T x) he
        exact ⟨B,hb,fun _ => hB⟩
    choose F hF hf using hex
    refine ⟨_,hu.2.2.1 _ _ hneg (hu.2.2.2.2.2 F hF),?_⟩
    rintro (_ | ⟨x,l⟩) hl he hp hi
    · exact Nat.zero_ne_add_one n he
    obtain ⟨hs,hp'⟩ := List.pairwise_cons.mp hp
    exact hf x (hi _ List.mem_cons_self).1 l hl (Nat.succ.inj he) hp'
      (fun y hy => (hi y (List.mem_cons_of_mem x hy)).2 x (hs y hy))

lemma old_reading {J : Type} {T : J → Set (List K)} {X : Set J}
    (hu : DiagonalMeasure U) (ha : A ∈ U) (hf : fixedBy U A T X) :
    X = {i | ∃ n, large U n (T i)} := by
  ext i
  constructor
  · intro hi
    by_contra h
    have hn (n : ℕ) := avoid_level hu n (T i) (fun e => h ⟨n,e⟩)
    choose F hF he using hn
    have hB := hu.2.2.1 _ _ ha (hu.2.2.2.2.1 F hF)
    obtain ⟨l,hl,hp,hin⟩ := (hf i).1 hi _ hB inter_subset_left
    exact he l.length l hl rfl hp (fun x hx => Set.mem_iInter.mp (hin x hx).2 _)
  · rintro ⟨n,h⟩
    obtain ⟨l,hl,hi⟩ := positive_tuples hu ha h
    exact (hf i).2 l hl hi

omit [LinearOrder K] in
lemma tail_test {a : ℕ → K} {old : Set (Set K)}
    (ht : ∀ X ∈ old, X ∈ U ∨ Xᶜ ∈ U) (hu : ∀ X ∈ U, eventual a X)
    (X : Set K) (hx : X ∈ old) : X ∈ U ↔ eventual a X := by
  refine ⟨hu X,fun h => ?_⟩
  rcases ht X hx with h'|h'
  · exact h'
  obtain ⟨m,hm⟩ := hu _ h'
  obtain ⟨n,hn⟩ := h
  exact False.elim (hm (max m n) (le_max_left _ _) (hn _ (le_max_right _ _)))

end

/-! ## Independent coordinates and a fresh bit -/

section

variable {K P : Type} [Preorder P]

lemma decide_bit (v : K → Set P) (t : P) (i : K) :
    ∃ s ≤ t, ∃ b, forcesBit v s i b := by
  by_cases h : ∀ q ≤ t, ∃ r ≤ q, r ∈ v i
  · exact ⟨t,le_rfl,true,h⟩
  · push Not at h
    obtain ⟨s,hs,hh⟩ := h
    exact ⟨s,hs,false,hh⟩

lemma room {p : K → Option Bool} (hp : smallBits p) : ∃ i, p i = none := by
  by_contra! h
  let f : K → {i | p i ≠ none} := fun i => ⟨i,h i⟩
  exact hp.not_ge (mk_le_of_injective (f := f) (fun _ _ he => congrArg Subtype.val he))

lemma one_bit (hk : ℵ₀ ≤ #K) {p : K → Option Bool} (hp : smallBits p)
    {i : K} (hi : p i = none) (b : Bool) :
    ∃ q, smallBits q ∧ extendsBits q p ∧ q i = some b := by
  let q := Function.update p i (some b)
  have h : {k | q k ≠ none} ⊆ insert i {k | p k ≠ none} := by
    intro k hk'
    rcases eq_or_ne k i with rfl|hne
    · exact .inl rfl
    · exact .inr (by simpa [q,hne] using hk')
  refine ⟨q,?_,?_,by simp [q]⟩
  · exact ((mk_le_mk_of_subset h).trans mk_insert_le).trans_lt
      (add_lt_of_lt hk hp (one_lt_aleph0.trans_le hk))
  · intro k v hkv
    have hki : k ≠ i := fun hki => by subst k; simp [hi] at hkv
    simp [q,hki,hkv]

lemma independent (hk : ℵ₀ ≤ #K) (p : K → Option Bool) (t : P) (v : K → Set P)
    (hp : smallBits p) :
    ∃ q : K → Option Bool, smallBits q ∧ extendsBits q p ∧
      ∃ s ≤ t, ∃ i b, q i = some b ∧ forcesBit v s i (!b) := by
  obtain ⟨i,hi⟩ := room hp
  obtain ⟨s,hs,b,hb⟩ := decide_bit v t i
  obtain ⟨q,hq,hle,he⟩ := one_bit hk hp hi (!b)
  exact ⟨q,hq,hle,s,hs,i,!b,he,by simpa using hb⟩

end

/-! ## A single reversible cofinal code -/

def putBit (a : O) (b : Bool) : O := 2 * a + if b then 1 else 0

lemma between (a : O) (b : Bool) : 2 * a ≤ putBit a b ∧ putBit a b ≤ 2 * a + 1 := by
  cases b
  · simp [putBit, (lt_add_one (2*a)).le]
  · simp [putBit, (lt_add_one (2*a)).le]

lemma nextBlock {a d : O} (h : a < d) (b e : Bool) : putBit a b < putBit d e := by
  have h₁ : 2 * a + 1 < 2 * (a+1) := by
    rw [mul_add,mul_one]
    exact add_lt_add_right (show (1:O) < 2 from _root_.one_lt_two) _
  have h₂ : 2 * (a+1) ≤ 2 * d := mul_le_mul_of_nonneg_left (Order.add_one_le_iff.mpr h)
    zero_le_two
  exact (between a b).2.trans_lt ((h₁.trans_le h₂).trans_le (between d e).1)

lemma recover {a d : O} {b e : Bool} (h : putBit a b = putBit d e) :
    a = d ∧ b = e := by
  rcases lt_trichotomy a d with hl|rfl|hg
  · exact False.elim ((nextBlock hl b e).ne h)
  · refine ⟨rfl,?_⟩
    cases b <;> cases e <;> simp [putBit,(lt_add_one (2*a)).ne,(lt_add_one (2*a)).ne'] at *
  · exact False.elim ((nextBlock hg e b).ne h.symm)

lemma cofinal {κ : O} (hk : ∀ α < κ, 2 * α + 1 < κ)
    {b : ℕ → O} (r : ℕ → Bool) (h : through κ b) : through κ (pairCode b r) := by
  refine ⟨fun {i j} hij => nextBlock (h.1 hij) (r i) (r j),
    fun i => (between _ (r i)).2.trans_lt (hk _ (h.2.1 i)), ?_⟩
  intro α hα
  obtain ⟨i,hi⟩ := h.2.2 α hα
  exact ⟨i,hi.trans_le ((Ordinal.le_mul_right (b i) (show (0:O) < 2 from zero_lt_two)).trans
    (between _ (r i)).1)⟩

lemma injective_pair :
    Injective (fun z : (ℕ → O) × (ℕ → Bool) => pairCode z.1 z.2) := by
  rintro ⟨b,r⟩ ⟨d,s⟩ h
  have he (n) : b n = d n ∧ r n = s n := recover (congrFun h n)
  exact Prod.ext (funext fun n => (he n).1) (funext fun n => (he n).2)

end

end OMA.S_mo_377835

open OMA.S_mo_377835

theorem OMA.solution : type_of% @OMA.S_mo_377835.main := by
  refine ⟨?_,?_,?_,?_,?_,injective_pair⟩
  · intro K _ _ hk
    exact ⟨fun X => ⟨compress hk,enlarge⟩, fun A ha X => contained hk ha⟩
  · intro K _ J U A T X hu ha h
    exact old_reading hu ha h
  · intro K a old U ht hu X hx
    exact tail_test ht hu X hx
  · intro K P _ hk p t v hp
    exact independent hk p t v hp
  · intro κ hk b r h
    exact cofinal hk r h
