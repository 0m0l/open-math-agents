import OMAStatements.S_mo_279888

/-!
# A finite test for the unmarked isomorphism type
Source: https://mathoverflow.net/questions/279888/what-does-the-algebras-of-elementary-embeddings-look-like-in-this-forcing-extens
Credit: @Cameron-Lyons

Here is a characterization for every given pair, from its two truncated
membership tables alone. In the case of two lifts of a common ground
embedding, the answer is a list of partitions of binary words, one
per length below a power of two, modulo simultaneous bit interchange.
The length quotient is the classical Laver table. A more general test
works without assuming agreement on the ground universe. This matters
because the report of Woodin's result in Laver, arXiv:math/9204204,
p. 14 specifies equal ordinal action and does not specify which lifts
to take. The question does not determine a single table.

Local computation. Given the query y in (a applied to b)(x), put
z = <x,y>, ξ = rank(z)+1. Form the set C of all pairs <u,v> in V_ξ
with v in b(u). Both C and z lie in the cut when x,y do, since the cut
is a limit. Test z in a(C). Indeed C is defined from the full graph
of b on V_ξ, with the rank bound on pairs. Its image uses the full
graph of a applied to b on V_{a(ξ)}. This level still contains z.
Thus this test is exactly the query. For an arbitrary word, read from
its last letter back towards the first, replacing (x,y) by (C,z) for
that letter. Finish with ordinary membership. The proof below verifies
that discarding all input bits outside the cut has no effect.

Inputs from the theory of embeddings. This formula gives congruence,
and left distributivity holds by elementarity on bounded restrictions.
The identity is left neutral. Steel's theorem (Theorem 9 of the paper
cited above) says the critical points along an infinite left-associated
product of nontrivial embeddings are unbounded in the height. Thus
some finite prefix represents the identity at the cut. In particular
the identity is generated, and step is well founded: if an infinite
descending sequence existed, choose representatives of the first
element and each successive right operand. None of them could be the
identity class, since application to the identity gives the identity.
This would contradict Steel. These are precisely the facts needed for
admissible. They are external to the Lean combinatorial argument.
Compare also Van Name's finiteness proof at mathoverflow.net/a/218395.

General test. Start with the empty word. Add the two one-letter
extensions of each new class, identifying words if all their query
answers agree. Stop at the first depth n where this adds no classes
at n+1. The proof establishes termination and that this finds all
elements. Comparing two systems, try all candidate images of the two
generators among the second system's states. Require that the images
reach all its states by n and that the partitions of words through
n+1 agree. This is certificate. One can increase n freely once all
classes have been found. The extra layer checks every labelled edge.
Edge preservation implies product preservation by descent on the left
factor and word induction on the right, as proved below. The observer
lemma also gives a single finite machine for the queries at ALL lengths.
Its states represent columns of the membership matrix. No effective
presentation of arbitrary infinite input sets is presumed.

Common lifts. Assume j,k each restrict on all old sets to the same
ground map h, as when lifting on names to two target generics. For
any two such lifts a,b (of maps f,g), a applied to b extends f applied
to g: on each old V_α the graph of b there is the old graph of g
there. Applying a to this bounded graph gives its f-image and the
corresponding restriction of a applied to b. These domains cover the
old rank. Hence every word of length m has the same ordinal action
as the m-th left power of h. This argument only uses sets and their
graphs from bounded ground ranks.

Let μ_i be the critical point of the (2^i)-th power. These increase
cofinally and the m-th power has critical point μ_{v_2(m)} for m > 0,
by Laver, Theorems 11 and 12. Take N = 2^n with n least such that
μ_n is at least the cut. Every word of length N resets, no shorter
positive word does. This is uniform. It is also directly testable on
the two original tables without access to the ground. At each length
below N partition the words by their query answers. The last theorem
proves these partitions determine the abstract algebra exactly, with
just one global choice of how to name the two letters. In particular
there are no hidden identifications between levels. Sending words to
their lengths modulo N factors onto the classical table by restriction
to the ground, since all words of the same length lift the same
power and distinct residues survive there.

For example if the cut is at most the common critical point the table
is trivial. Until and including the next critical point μ_1, strictly
above μ_0, there are only the root and one or two letters. All products
of letters are the root. The choice is determined by whether the cut
sees a difference between the inputs. More generally, if the inputs
first separate just above θ (agree at θ and at no higher limit), the
two children of any fixed length-m word w split exactly for cuts
above h^(m)(θ), using left powers and the identity at length zero.
Indeed applying w to the bounded statement of agreement at θ and
failure at the next limit transports this first disagreement. Thus
whole layers of the partition computation can omit the second
child at cuts where the split is invisible.
-/

namespace OMA.S_mo_279888

open Set Function Order
open scoped Classical ZFSet

noncomputable section

/-! ## One query through one application -/

section

variable {L γ : O} {p : Point}

lemma pair_in (lim : IsSuccLimit γ) (h : inside γ p) : ZFSet.pair p.1 p.2 ∈ V_ γ := by
  have a := lim.succ_lt (ZFSet.mem_vonNeumann.mp h.1)
  have b := lim.succ_lt (ZFSet.mem_vonNeumann.mp h.2)
  rw [ZFSet.mem_vonNeumann,ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_lt (lim.succ_lt a) (lim.succ_lt (max_lt a b))

lemma components {x y : Z} (h : ZFSet.pair x y ∈ V_ γ) : inside γ (x,y) := by
  have k : ({x,y} : Z) ∈ V_ γ :=
    ZFSet.isTransitive_vonNeumann γ _ h (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact ⟨ZFSet.isTransitive_vonNeumann γ _ k (ZFSet.mem_pair.mpr (Or.inl rfl)),
    ZFSet.isTransitive_vonNeumann γ _ k (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

lemma bounded (lim : IsSuccLimit γ) (h : inside γ p) (B : Table) :
    inside γ (probe B p) := by
  have a := pair_in lim h
  have b := lim.succ_lt (ZFSet.mem_vonNeumann.mp a)
  have k : (probe B p).1 ⊆ V_ (succ (ZFSet.pair p.1 p.2).rank) := by
    simp only [probe]
    exact ZFSet.sep_subset
  exact ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.subset_vonNeumann.mp k).trans_lt b),a⟩

lemma probe_eq (lim : IsSuccLimit γ) (h : inside γ p) (g : Z → Z) :
    probe (relation g) p = probe (trace γ g) p := by
  have b := lim.succ_lt (ZFSet.mem_vonNeumann.mp (pair_in lim h))
  refine Prod.ext ?_ rfl
  apply ZFSet.ext
  intro z
  simp only [probe,ZFSet.mem_sep]
  apply and_congr_right
  intro hz
  have hz' := ZFSet.vonNeumann_subset_of_le b.le hz
  constructor
  · rintro ⟨x,y,rfl,a⟩
    exact ⟨x,y,rfl,components hz',a⟩
  · rintro ⟨x,y,e,_,a⟩
    exact ⟨x,y,e,a⟩

lemma local_formula (L γ : O) (f g : Z → Z) (lim : IsSuccLimit γ) (h : γ < L) :
    trace γ (applyAt L f g) = act γ (trace γ f) (trace γ g) := by
  funext p
  apply propext
  apply and_congr_right
  intro a
  have b := ZFSet.vonNeumann_subset_of_le h.le a.2
  change p.2 ∈ applyAt L f g p.1 ↔ trace γ f (probe (trace γ g) p)
  rw [applyAt,ZFSet.mem_sep,Prod.mk.eta,probe_eq lim a,trace]
  simp only [b,bounded lim a,true_and]

end

/-! ## Steel descent and word representatives -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

lemma admissible.left (a : admissible γ F) (u : Built γ F x) : act γ (one γ) x = x := a.1 x u

lemma admissible.ld (a : admissible γ F) (u : Built γ F x) (v : Built γ F y) (w : Built γ F z) :
    act γ x (act γ y z) = act γ (act γ x y) (act γ x z) :=
  a.2.1 x y z u v w

lemma admissible.wf (a : admissible γ F) : WellFounded (step γ F) := a.2.2

lemma admissible.unique (a : admissible γ F) (u : Built γ F x) (e : act γ x x = x) :
    x = one γ := by
  by_contra h
  exact a.wf.irrefl.irrefl _ ⟨u,h,x,u,e.symm⟩

lemma admissible.right (a : admissible γ F) (u : Built γ F x) : act γ x (one γ) = one γ := by
  apply a.unique (.mul u .root)
  rw [← a.ld u .root .root,a.left .root]

lemma scan_cons (γ : O) (F : Pairing) (i : Bool) (w : Word) :
    scan γ F (i :: w) = act γ (scan γ F w) (F i) := rfl

lemma single (a : admissible γ F) (i : Bool) : scan γ F [i] = F i := a.left (.gen i)

lemma scan_in (h : ∀ i, Built γ F (H i)) (w : Word) : Built γ F (scan γ H w) := by
  induction w with
  | nil => exact .root
  | cons i w ih => exact .mul ih (h i)

lemma in_family (γ : O) (F : Pairing) (w : Word) : Built γ F (scan γ F w) :=
  scan_in Built.gen w

lemma admissible.on_paths (a : admissible γ F) (u : ∃ w, scan γ F w = x)
    (ne : x ≠ one γ) (v : Built γ F y) : ∃ w, scan γ F w = act γ x y := by
  induction x using a.wf.induction generalizing y with
  | h x ih =>
    obtain ⟨w,rfl⟩ := u
    have b := in_family γ F w
    induction v with
    | root => exact ⟨[],(a.right b).symm⟩
    | gen i => exact ⟨i :: w,rfl⟩
    | @mul y z hy hz py pz =>
      rw [a.ld b hy hz]
      by_cases h : act γ (scan γ F w) y = one γ
      · rw [h,a.left (.mul b hz)]
        exact pz
      exact ih _ ⟨b,ne,y,hy,rfl⟩ py h (.mul b hz)

lemma path_form (a : admissible γ F) (u : Built γ F x) : ∃ w, scan γ F w = x := by
  induction u with
  | root => exact ⟨[],rfl⟩
  | gen i => exact ⟨[i],single a i⟩
  | @mul x y hx hy px py =>
    by_cases h : x = one γ
    · rw [h,a.left hy]
      exact py
    exact a.on_paths px h hy

end

/-! ## Termination and bounded representatives -/

section

inductive Path (γ : O) (F : Pairing) : Table → Table → Prop where
  | here (x) : Path γ F x x
  | next {x y} (i : Bool) (h : x ≠ one γ) (p : Path γ F (act γ x (F i)) y) : Path γ F x y

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

lemma Path.extend (p : Path γ F x y) (h : y ≠ one γ) (i : Bool) :
    Path γ F x (act γ y (F i)) := by
  induction p with
  | here x => exact .next i h (.here _)
  | next j a _ ih => exact .next j a (ih h)

lemma fan_finite (a : admissible γ F) (hx : Built γ F x) :
    {y | Path γ F x y}.Finite := by
  induction x using a.wf.induction with
  | h x ih =>
    by_cases ne : x = one γ
    · apply (Set.finite_singleton x).subset
      intro y p
      cases p with
      | here => rfl
      | next i h _ => exact (h ne).elim
    have h : (⋃ i : Bool, {y | Path γ F (act γ x (F i)) y}).Finite :=
      finite_iUnion fun i => ih _ ⟨hx,ne,F i,.gen i,rfl⟩ (.mul hx (.gen i))
    apply (h.insert x).subset
    intro y p
    cases p with
    | here => exact Or.inl rfl
    | next i _ p => exact Or.inr (mem_iUnion.mpr ⟨i,p⟩)

lemma from_root (a : admissible γ F) (w : Word) :
    scan γ F w = one γ ∨ ∃ i, Path γ F (F i) (scan γ F w) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons i w ih =>
    rw [scan_cons]
    right
    by_cases h : scan γ F w = one γ
    · rw [h,a.left (.gen i)]
      exact ⟨i,.here _⟩
    obtain ⟨j,p⟩ := ih.resolve_left h
    exact ⟨j,p.extend h i⟩

lemma family_finite (a : admissible γ F) : (family γ F).Finite := by
  have k : (⋃ i : Bool, {y | Path γ F (F i) y}).Finite :=
    finite_iUnion fun i => fan_finite a (.gen i)
  apply (k.insert (one γ)).subset
  intro y hy
  obtain ⟨w,rfl⟩ := path_form a hy
  exact (from_root a w).imp_right (fun h => mem_iUnion.mpr h)

lemma covering (a : admissible γ F) : ∃ n, covers γ F F n := by
  have key : ∀ S : Set Table, S.Finite → S ⊆ family γ F →
      ∃ n : ℕ, ∀ x ∈ S, ∃ w : Word, w.length ≤ n ∧ scan γ F w = x := by
    intro S fin
    induction S,fin using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨0,by simp⟩
    | @insert t S _ _ ih =>
      intro h
      obtain ⟨w,k⟩ := path_form a (h (mem_insert _ _))
      obtain ⟨m,e⟩ := ih (fun _ u => h (Or.inr u))
      refine ⟨max w.length m,?_⟩
      intro x hx
      rcases hx with rfl|u
      · exact ⟨w,le_max_left _ _,k⟩
      · obtain ⟨v,z,d⟩ := e _ u
        exact ⟨v,z.trans (le_max_right _ _),d⟩
  exact key _ (family_finite a) (Subset.refl _)

end

/-! ## The labelled edges determine the entire product -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

def respects (γ : O) (F : Pairing) (δ : O) (G : Pairing) (f : Table → Table) :=
  BijOn f (family γ F) (family δ G) ∧
    ∀ x y, Built γ F x → Built γ F y → f (act γ x y) = act δ (f x) (f y)

variable {f : Table → Table}

lemma respects.at_root (q : respects γ F δ G f) (a : admissible γ F) (b : admissible δ G) :
    f (one γ) = one δ := by
  refine b.unique (q.1.mapsTo Built.root) ?_
  rw [← q.2 _ _ .root .root,a.left .root]

lemma respects.transport (q : respects γ F δ G f) (a : admissible γ F) (b : admissible δ G)
    (h : ∀ i, f (F i) = H i) (w : Word) :
    f (scan γ F w) = scan δ H w := by
  induction w with
  | nil => exact q.at_root a b
  | cons i w ih =>
    rw [scan_cons,scan_cons,q.2 _ _ (in_family _ _ w) (.gen i),ih,h]

lemma respects.test (q : respects γ F δ G f) (a : admissible γ F) (b : admissible δ G)
    (h : ∀ i, f (F i) = H i) (u v : Word) :
    scan γ F u = scan γ F v ↔ scan δ H u = scan δ H v := by
  rw [← q.transport a b h,← q.transport a b h]
  exact ⟨fun e => congrArg f e,fun e =>
    q.1.injOn (in_family _ _ _) (in_family _ _ _) e⟩

lemma edge_rigidity (a : admissible γ F) (b : admissible δ G)
    (bij : BijOn f (family γ F) (family δ G)) (root : f (one γ) = one δ)
    (edge : ∀ x, Built γ F x → ∀ i, f (act γ x (F i)) = act δ (f x) (f (F i))) :
    respects γ F δ G f := by
  refine ⟨bij,?_⟩
  intro x y hx hy
  induction x using a.wf.induction generalizing y with
  | h x ih =>
    by_cases e : x = one γ
    · rw [e,a.left hy,root,b.left (bij.mapsTo hy)]
    obtain ⟨w,rfl⟩ := path_form a hy
    clear hy
    induction w with
    | nil => rw [scan,a.right hx,root,b.right (bij.mapsTo hx)]
    | cons i w pw =>
      have u := in_family γ F w
      have v : Built γ F (F i) := .gen i
      rw [scan_cons,a.ld hx u v,ih _ ⟨hx,e,_,u,rfl⟩ _ (.mul hx u) (.mul hx v),pw,
        edge x hx i,edge _ u i,b.ld (bij.mapsTo hx) (bij.mapsTo u) (bij.mapsTo v)]

end

/-! ## Unmarked isomorphism without restrictions on the two inputs -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

lemma necessary (a : admissible γ F) (b : admissible δ G) (iso : isomorphic γ F δ G) :
    certificate γ F δ G := by
  obtain ⟨f,q⟩ := iso
  change respects γ F δ G f at q
  obtain ⟨n,c⟩ := covering a
  refine ⟨n,f ∘ F,fun i => q.1.mapsTo (.gen i),c,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := q.1.surjOn hy
    obtain ⟨w,l,rfl⟩ := c _ hx
    exact ⟨w,l,(q.transport a b (H:=f ∘ F) (fun _ => rfl) w).symm⟩
  · exact fun u v _ _ => q.test a b (fun _ => rfl) u v

lemma sufficient (a : admissible γ F) (b : admissible δ G) (c : certificate γ F δ G) :
    isomorphic γ F δ G := by
  obtain ⟨n,H,insideH,cv,dv,test⟩ := c
  let rep : Table → Word := fun x => if h : Built γ F x then (cv x h).choose else []
  have small (x) (hx : Built γ F x) :
      (rep x).length ≤ n ∧ scan γ F (rep x) = x := by
    dsimp only [rep]
    rw [dif_pos hx]
    exact (cv x hx).choose_spec
  let f : Table → Table := fun x => scan δ H (rep x)
  have key (w : Word) (l : w.length ≤ n+1) :
      f (scan γ F w) = scan δ H w := by
    obtain ⟨k,e⟩ := small _ (in_family γ F w)
    exact (test _ w (Nat.le_succ_of_le k) l).mp e
  have bij : BijOn f (family γ F) (family δ G) := by
    refine ⟨fun _ _ => scan_in insideH _,?_,?_⟩
    · intro x hx y hy e
      have u := small _ hx
      have v := small _ hy
      exact u.2.symm.trans (((test _ _ (Nat.le_succ_of_le u.1)
        (Nat.le_succ_of_le v.1)).mpr e).trans v.2)
    · intro y hy
      obtain ⟨w,l,rfl⟩ := dv _ hy
      exact ⟨_,in_family _ _ w,key w (Nat.le_succ_of_le l)⟩
  have root : f (one γ) = one δ := key [] (Nat.zero_le _)
  have letter (i : Bool) : f (F i) = H i := by
    have h := key [i] (Nat.succ_le_succ (Nat.zero_le _))
    rw [single a,scan_cons,scan,b.left (insideH i)] at h
    exact h
  refine ⟨f,edge_rigidity a b bij root ?_⟩
  intro x hx i
  obtain ⟨w,l,rfl⟩ := cv x hx
  rw [key _ (Nat.le_succ_of_le l),letter]
  exact key (i :: w) (Nat.succ_le_succ l)

end

/-! ## What uniform reset implies about the levels -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

lemma scan_map (γ : O) (F : Pairing) (π : Equiv.Perm Bool) (w : Word) :
    scan γ (F ∘ π) w = scan γ F (w.map π) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [scan_cons,List.map_cons,scan_cons,ih]; rfl

lemma uniform.relabel (u : uniform γ F N) (π : Equiv.Perm Bool) :
    uniform γ (F ∘ π) N := by
  refine ⟨u.1,fun w a b => ?_⟩
  rw [scan_map]
  simpa only [List.length_map] using u.2 (w.map π) (by simpa) (by simpa)

lemma uniform.short (u : uniform γ F N) (w : Word) :
    ∃ v : Word, v.length < N ∧ scan γ F v = scan γ F w := by
  induction w with
  | nil => exact ⟨[],u.1,rfl⟩
  | cons i w ih =>
    obtain ⟨v,l,e⟩ := ih
    rw [scan_cons,← e,← scan_cons]
    by_cases h : (i :: v).length = N
    · exact ⟨[],u.1,((u.2 _ (by simp) h.le).mpr h).symm⟩
    · exact ⟨i :: v,lt_of_le_of_ne (Nat.succ_le_iff.mpr l) h,rfl⟩

lemma uniform.bounded_cover (u : uniform γ F N) (a : admissible γ F) : covers γ F F (N-1) := by
  intro x hx
  obtain ⟨w,rfl⟩ := path_form a hx
  obtain ⟨v,h,k⟩ := u.short w
  exact ⟨v,by omega,k⟩

lemma same_tail (γ : O) (F : Pairing) (u v : Word) (h : scan γ F u = scan γ F v) (w : Word) :
    scan γ F (w ++ u) = scan γ F (w ++ v) := by
  induction w with
  | nil => exact h
  | cons i w ih => rw [List.cons_append,List.cons_append,scan_cons,scan_cons,ih]

lemma uniform.separate (h : uniform γ F N) {u v : Word} (l : u.length < v.length)
    (k : v.length < N) : scan γ F u ≠ scan γ F v := by
  intro e
  let w := List.replicate (N - v.length) false
  have t : w.length = N - v.length := List.length_replicate
  have a : (w ++ v).length = N := by rw [List.length_append,t]; omega
  have b : 0 < (w ++ u).length := by rw [List.length_append,t]; omega
  have c : (w ++ u).length < N := by rw [List.length_append,t]; omega
  have r := (h.2 (w ++ v) (by omega) a.le).mpr a
  rw [← same_tail γ F u v e w] at r
  exact c.ne ((h.2 (w ++ u) b c.le).mp r)

lemma uniform.length_eq (h : uniform γ F N) {u v : Word} (l : u.length < N) (k : v.length < N)
    (e : scan γ F u = scan γ F v) : u.length = v.length := by
  rcases lt_trichotomy u.length v.length with a|a|a
  · exact (h.separate a k e).elim
  · exact a
  · exact (h.separate a l e.symm).elim

end

/-! ## Reconstruction from within-level comparisons -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

def shorten (N : ℕ) (w : Word) : Word := if w.length = N then [] else w

lemma uniform.shorten (h : uniform γ F N) {w : Word} (l : w.length ≤ N) :
    (shorten N w).length < N ∧ scan γ F (shorten N w) = scan γ F w := by
  unfold OMA.S_mo_279888.shorten
  split
  next e => exact ⟨h.1,((h.2 w (e.symm ▸ h.1) l).mpr e).symm⟩
  next e => exact ⟨lt_of_le_of_ne l e,rfl⟩

lemma rebuild (a : admissible γ F) (b : admissible δ G)
    (u : uniform γ F N) (v : uniform δ G N) (k : layers γ F δ G N) :
    isomorphic γ F δ G := by
  obtain ⟨π,test⟩ := k
  have d := v.relabel π
  refine sufficient a b ⟨N-1,G ∘ π,fun i => .gen _,u.bounded_cover a,?_,?_⟩
  · intro x hx
    obtain ⟨w,l,e⟩ := v.bounded_cover b x hx
    refine ⟨w.map π.symm,by simpa,?_⟩
    rw [scan_map,List.map_map]
    simpa using e
  · have hn : N - 1 + 1 = N := Nat.sub_add_cancel u.1
    rw [hn]
    intro x y lx ly
    have sx := u.shorten lx
    have sy := u.shorten ly
    rw [← sx.2,← sy.2,← (d.shorten lx).2,← (d.shorten ly).2]
    by_cases h : (shorten N x).length = (shorten N y).length
    · exact test _ _ h sx.1
    · exact iff_of_false (fun e => h (u.length_eq sx.1 sy.1 e))
        (fun e => h (d.length_eq sx.1 sy.1 e))

end

/-! ## Recognizing the generators intrinsically -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

lemma grows (a : admissible γ F) (u : uniform γ F N) (hx : Built γ F x)
    (ne : x ≠ one γ) (w : Word) (l : w.length < N) (e : scan γ F w = x)
    (hy : Built γ F y) :
    act γ x y = one γ ∨ ∃ v : Word, w.length < v.length ∧ v.length < N ∧
      scan γ F v = act γ x y := by
  induction x using a.wf.induction generalizing y w with
  | h x ih =>
    induction hy with
    | root => exact Or.inl (a.right hx)
    | gen i =>
      have k : scan γ F (i :: w) = act γ x (F i) := by rw [scan_cons,e]
      by_cases h : (i :: w).length = N
      · exact Or.inl (k.symm.trans ((u.2 _ (by simp) h.le).mpr h))
      · exact Or.inr ⟨i :: w,by simp,lt_of_le_of_ne (Nat.succ_le_iff.mpr l) h,k⟩
    | @mul y z p q py pz =>
      rw [a.ld hx p q]
      by_cases h : act γ x y = one γ
      · rw [h,a.left (.mul hx q)]
        exact pz
      obtain ⟨v,t,b,d⟩ := py.resolve_left h
      have f := ih _ ⟨hx,ne,y,p,rfl⟩ (.mul hx p) h v b d (.mul hx q)
      rcases f with g|⟨v',t',b',d'⟩
      · exact Or.inl g
      exact Or.inr ⟨v',t.trans t',b',d'⟩

def irreducible (γ : O) (F : Pairing) (x : Table) :=
  ∀ y z, Built γ F y → Built γ F z → y ≠ one γ → act γ y z ≠ x

lemma generator_minimal (a : admissible γ F) (u : uniform γ F N) (i : Bool) :
    irreducible γ F (F i) := by
  intro y z hy hz ne h
  obtain ⟨w,rfl⟩ := path_form a hy
  obtain ⟨v,l,e⟩ := u.short w
  have pos : 0 < v.length := by
    cases v with
    | nil => exact (ne e.symm).elim
    | cons => simp
  have k : [i].length < N := by simp; omega
  rw [← single a i] at h
  rcases grows a u hy ne v l e hz with r|⟨b,t,d,c⟩
  · have a' := (u.2 [i] (by simp) k.le).mp (h.symm.trans r)
    exact k.ne a'
  · have b' := u.length_eq d k (c.trans h)
    simp at b'
    omega

lemma irreducible_generator (a : admissible γ F) (hx : Built γ F x)
    (m : irreducible γ F x) : ∃ i, F i = x := by
  obtain ⟨w,rfl⟩ := path_form a hx
  cases w with
  | nil =>
    by_cases h : F false = one γ
    · exact ⟨false,h⟩
    · exact (m _ _ (.gen false) .root h (a.right (.gen false))).elim
  | cons i w =>
    by_cases e : scan γ F w = one γ
    · exact ⟨i,by rw [scan_cons,e,a.left (.gen i)]⟩
    exact (m _ _ (in_family _ _ _) (.gen i) e rfl).elim

end

/-! ## All isomorphisms respect the pair up to one swap -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}
variable {f : Table → Table}

lemma respects.minimal (a : admissible γ F) (b : admissible δ G) (q : respects γ F δ G f)
    (hx : Built γ F x) :
    irreducible γ F x ↔ irreducible δ G (f x) := by
  have r := q.at_root a b
  constructor
  · intro p y z hy hz ne d
    obtain ⟨y',hy',rfl⟩ := q.1.surjOn hy
    obtain ⟨z',hz',rfl⟩ := q.1.surjOn hz
    have w : y' ≠ one γ := fun e => ne ((congrArg f e).trans r)
    exact p y' z' hy' hz' w (q.1.injOn (Built.mul hy' hz') hx ((q.2 _ _ hy' hz').trans d))
  · intro p y z hy hz ne d
    have w : f y ≠ one δ := fun e => ne (q.1.injOn hy Built.root (e.trans r.symm))
    exact p _ _ (q.1.mapsTo hy) (q.1.mapsTo hz) w
      ((q.2 y z hy hz).symm.trans (congrArg f d))

lemma same_range_pair {A B : Pairing} (ab : ∀ i, ∃ j, A i = B j)
    (ba : ∀ j, ∃ i, A i = B j) : ∃ π : Equiv.Perm Bool, ∀ i, A i = B (π i) := by
  have h (i) : A i = B false ∨ A i = B true := by
    obtain ⟨j,e⟩ := ab i
    cases j
    · exact .inl e
    · exact .inr e
  have k (j) : A false = B j ∨ A true = B j := by
    obtain ⟨i,e⟩ := ba j
    cases i
    · exact .inl e
    · exact .inr e
  by_cases d : A false = B false ∧ A true = B true
  · exact ⟨1,fun i => by cases i; exact d.1; exact d.2⟩
  have e : A false = B true ∧ A true = B false := by
    have l := h false
    have m := h true
    have n := k false
    have o := k true
    tauto
  exact ⟨Equiv.swap false true,fun i => by cases i; simpa using e.1; simpa using e.2⟩

lemma respects.letters (a : admissible γ F) (b : admissible δ G)
    (u : uniform γ F N) (v : uniform δ G M) (q : respects γ F δ G f) :
    ∃ π : Equiv.Perm Bool, ∀ i, f (F i) = G (π i) := by
  apply same_range_pair (A := f ∘ F)
  · intro i
    have e := (q.minimal a b (.gen i)).mp (generator_minimal a u i)
    obtain ⟨j,t⟩ := irreducible_generator b (q.1.mapsTo (.gen i)) e
    exact ⟨j,t.symm⟩
  · intro j
    obtain ⟨x,h,k⟩ := q.1.surjOn (Built.gen j)
    have d := generator_minimal b v j
    rw [← k] at d
    obtain ⟨i,rfl⟩ := irreducible_generator a h ((q.minimal a b h).mpr d)
    exact ⟨i,k⟩

end

/-! ## The reset length is intrinsic -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

lemma reset_unique (u : uniform γ F N) (v : uniform δ H M)
    (k : ∀ w, scan γ F w = one γ ↔ scan δ H w = one δ) : N = M := by
  let w := List.replicate (min N M) false
  have l : w.length = min N M := List.length_replicate
  have p : 0 < w.length := l.symm ▸ lt_min u.1 v.1
  have a := u.2 w p (l.le.trans (min_le_left _ _))
  have b := v.2 w p (l.le.trans (min_le_right _ _))
  have iff' := a.symm.trans ((k w).trans b)
  rcases le_total N M with r|r
  · have e := l.trans (min_eq_left r)
    exact e.symm.trans (iff'.mp e)
  · have e := l.trans (min_eq_right r)
    exact (iff'.mpr e).symm.trans e

lemma layer_test (a : admissible γ F) (b : admissible δ G)
    (u : uniform γ F N) (v : uniform δ G M) :
    isomorphic γ F δ G ↔ N = M ∧ layers γ F δ G N := by
  constructor
  · rintro ⟨f,q⟩
    change respects γ F δ G f at q
    obtain ⟨π,h⟩ := q.letters a b u v
    have key := q.test a b (H:=G ∘ π) h
    exact ⟨reset_unique u (v.relabel π) (fun w => key w []),π,fun x y _ _ => key x y⟩
  · rintro ⟨rfl,w⟩
    exact rebuild a b u v w

end

/-! ## Only finitely many kinds of queries -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

def column (γ : O) (F : Pairing) (p : Point) : Set Table := {A | Built γ F A ∧ A p}

def points (γ : O) (F : Pairing) : Set (Set Table) :=
  column γ F '' {p | inside γ p}

lemma columns_finite (a : admissible γ F) : (points γ F).Finite := by
  apply (family_finite a).powerset.subset
  rintro s ⟨p,_,rfl⟩
  exact Set.mem_powerset (fun _ h => h.1)

lemma reduce (a : admissible γ F) :
    ∃ r : Point → Point, (r '' {p | inside γ p}).Finite ∧
      ∀ p, inside γ p → inside γ (r p) ∧ ∀ x, Built γ F x → (x (r p) ↔ x p) := by
  let pick (s : Set Table) : Point :=
    if h : s ∈ points γ F then (show ∃ q, inside γ q ∧ column γ F q = s from h).choose
    else (∅,∅)
  refine ⟨pick ∘ column γ F,?_,?_⟩
  · rw [Set.image_comp]
    exact (columns_finite a).image pick
  · intro p hp
    have h : column γ F p ∈ points γ F := ⟨p,hp,rfl⟩
    have e : inside γ (pick (column γ F p)) ∧ column γ F (pick (column γ F p)) =
        column γ F p := by
      simp only [pick,dif_pos h]
      exact Exists.choose_spec (show ∃ q, inside γ q ∧ column γ F q = column γ F p from h)
    refine ⟨e.1,fun x hx => ?_⟩
    have m : x ∈ column γ F (pick (column γ F p)) ↔ x ∈ column γ F p := by rw [e.2]
    simpa only [column,Set.mem_ofPred_eq,hx,true_and,Function.comp_apply] using m

end

/-! ## A single machine for all lengths -/

section

variable {γ δ : O} {F G H : Pairing} {x y z : Table} {n N M : ℕ}

lemma scan_domain {p : Point} {w : Word} (h : scan γ F w p) : inside γ p := by
  cases w with
  | nil => exact h.1
  | cons => exact h.1

lemma finite_observer (a : admissible γ F) (lim : IsSuccLimit γ) : observer γ F := by
  obtain ⟨r,fin,k⟩ := reduce a
  let S := r '' {p | inside γ p}
  let d : Bool → Point → Point := fun i p => r (probe (F i) p)
  have dom (p) (h : p ∈ S) : inside γ p := by
    obtain ⟨q,l,rfl⟩ := h
    exact (k _ l).1
  have go (i : Bool) : MapsTo (d i) S S := by
    intro p hp
    exact ⟨_,bounded lim (dom p hp) (F i),rfl⟩
  have read (w : Word) (p) (hp : p ∈ S) : scan γ F w p ↔ follow d w p := by
    induction w generalizing p with
    | nil => exact and_iff_right (dom p hp)
    | cons i w ih =>
      simp only [scan,follow]
      rw [← ih _ (go i hp),and_iff_right (dom p hp)]
      exact ((k _ (bounded lim (dom p hp) (F i))).2 _ (in_family _ _ _)).symm
  refine ⟨S,fin,dom,d,go,read,?_⟩
  intro u v
  constructor
  · intro e p hp
    rw [← read _ _ hp,← read _ _ hp,e]
  · intro h
    funext p
    apply propext
    by_cases hp : inside γ p
    · have t : r p ∈ S := ⟨p,hp,rfl⟩
      rw [← (k p hp).2 _ (in_family γ F u),← (k p hp).2 _ (in_family γ F v),
        read u _ t,read v _ t]
      exact h _ t
    · exact iff_of_false (fun g => hp (scan_domain g)) (fun g => hp (scan_domain g))

end

end

end OMA.S_mo_279888

open OMA.S_mo_279888

theorem OMA.solution : type_of% @OMA.S_mo_279888.main := by
  refine ⟨local_formula,?_⟩
  intro γ F δ G a b
  exact ⟨family_finite a,covering a,finite_observer a,⟨necessary a b,sufficient a b⟩,
    fun _ _ u v => layer_test a b u v⟩
