import OMAStatements.S_mo_229809

/-!
# One parameter-free predictor suffices
Source: https://mathoverflow.net/questions/229809/is-there-a-transcendental-definable-function-between-algebras-of-elementary-embe
Credit: @Cameron-Lyons

The answer can be yes. This gives an equiconsistency with I3 for the
existence of an example (over ZFC). The internal result is uniform in
the two embeddings. It applies at any I3 height L with a parameter-free
definable well-order of V_L. We do not assume a definable well-order of
the ambient universe. The order is defined IN the rank.

At each nonzero limit α predict, if possible, the least nonempty subset
of V_α whose traces miss every earlier positive prediction. At the
critical point ρ of e there cannot be a prediction s: its image would
be a prediction at e(ρ) with trace s at ρ. Hence every nonempty subset
at ρ has a predicted trace. Apply this to the symmetric difference
between the membership table of j and ordinary membership. Its trace
is empty through the critical point of j. At a hit the input e looks
like the identity, even for the algebra of terms, but the output does
not. The same function works with the actual identity as input.

Lean verifies the recursion, its first-order definition (including the
set-sized record), transfer, the graph computations and term induction.
To explain the syntax, in a transitive V_L satisfying ZFC every V_α
with α < L is uniformly first-order definable from α by the hierarchy
recursion. Consequently quantification over the levels used here is
just first-order quantification with a definable guard. All other
extra symbols have elementary graph definitions by pairs, separation
and power sets or by the given pure formula. Out-of-scope variable
indices denote the empty set. No constant for a cut or an embedding
is used. An actual elementary embedding preserves all these formulas.

Here are details of the external consistency argument. Starting with
I3 at L one can take j with critical sequence k_n cofinal in L.
The second map e can be j applied to j, the union of the images of
the bounded restrictions. It has critical point k_1. For example the
ranks V_{k_n} are elementary in V_L, and j sends each elementary
restriction between consecutive such ranks to one between the next
two. See Dimonte and Friedman, Rank-into-rank hypotheses and the failure
of GCH, section 2. Conversely, an example requires a nontrivial
elementary embedding since otherwise a variable already suffices.

For completeness the following obtains the needed local well-order.
By Theorem 3.2 of the same paper start with I3 and GCH. Do a definable
reverse Easton iteration up to L, direct limits at ground inaccessibles,
inverse elsewhere including at L. At each ground Mahlo δ, in the
extension so far choose by lottery a bijection b from δ onto the
current V_δ. Code its membership relation as a subset of δ by ordering
pairs of ordinals first by maximum and then lexicographically. For
i < δ put r_i equal to the (3·i + 1)-st successor cardinal above δ,
with continuous enumeration at limits and ordinal multiplication.
On one bits use Add(r_i,r_i^{++}), partial functions of size < r_i,
with trivial forcing on zero bits. Take their Easton product as this
lottery branch. The entire block lies below the next inaccessible.
The branch choice is only a choice of a ground object at this stage.

The usual size and closure induction works as follows. Every earlier
initial forcing has size below the next ground inaccessible, using
bounded presentations of names. At a Mahlo δ the direct limit has
size at most δ and is δ-cc: press down the bounds on supports cut
at inaccessible indices of a putative δ-antichain. Thin to a common
bounded part, then take a later index beyond one earlier support.
The two conditions are compatible. Thus δ remains regular, and it
remains strong limit by factoring at progressively closed tails,
with initial segments of size below δ. Earlier forcing of size at most
δ preserves GCH at and above δ by counting names. The block product
therefore preserves cardinals and sets 2^{r_i} to r_i^+ or r_i^{++}
according to the bit, by the ordinary Easton calculation. Only GCH
at and above δ is needed. All coordinates exceed the index length.
Every block is <δ^+-directed closed, including the lottery since
compatible nontrivial conditions lie on the same branch. Tails are
directed closed to their first active cardinal by coordinatewise
bounds, with supports still bounded at inaccessible direct limits.
In particular later blocks do not change the code or the cardinals
used to read it. The block itself does not change V_δ.

Here is the lift, to clarify that the coding works inside the rank.
The iteration is parameter-free and j-coherent. Build one condition
trivial below k_1. Given its prefix below k_n (n ≥ 1), that prefix
forces j''G_{n-1} contained in G_n, where G_i denotes the generic
below k_i. It does so by induction, starting with fixed conditions
below k_0. In the next interval the remainders of j''G_n are a
directed family of size at most k_n with all prefixes in G_n.
The block at k_n is even <k_n^+-directed closed and the later ones
in this interval suffice as well. Use a name for a joint lower bound.
This extends the induction. The union is a condition by inverse limit
at L. This is the master-condition argument of Lemma 3.6 there, here
with extra closure at the endpoints.

Below that condition the maps on names t[G_n] ↦ j(t)[G_{n+1}]
for t in ground V_{k_n} give the desired self-embedding. Indeed each
new rank V_{k_n} is precisely the evaluation of its small names by
the chain condition, regularity, and closure above it. In each ground
rank use the definable forcing relation for its class iteration.
For each fixed formula, atomic forcing is computed in an initial set
forcing containing the names and condition. Use no stronger condition
for negation, conjunction for conjunction and density of instances
for existential quantification. The truth lemma follows by induction:
all definable dense classes there are dense sets of the forcing below
k_n in the ground universe. Thus the ground elementary rank inclusions
lift to elementary inclusions, and j transfers forcing assertions
between adjacent ranks. The displayed maps agree on overlaps, fix
the new V_{k_0} and move k_0 by check names. Their union works on the
full new V_L. The k_n remain inaccessible, so L remains a cardinal.

Finally each x in this V_L belongs to some V_δ at an active δ (the
k_n suffice). From δ and the ordinal index of x we can recover x in
V_L by reading the continuum bits and collapsing the decoded relation.
Thus V_L satisfies V = HOD, giving the familiar parameter-free order
by least ordinal definitions over ranks. The coding parameters here
establish ordinal definability of individual sets, and none occur in
the predictor. This is a consistency answer, not a claim that the
extra well-order exists in every universe with I3.
-/

namespace OMA.S_mo_229809

open Set Function Order
open scoped Classical ZFSet

noncomputable section

/-! ## Finite rank bounds and graphs -/

section

variable {L ρ α β : O} {x y : Z}

lemma pair_small (h : IsSuccLimit L) (hx : x ∈ V_ L) (hy : y ∈ V_ L) :
    ZFSet.pair x y ∈ V_ L := by
  have a := h.succ_lt (ZFSet.mem_vonNeumann.mp hx)
  have b := h.succ_lt (ZFSet.mem_vonNeumann.mp hy)
  rw [ZFSet.mem_vonNeumann,ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_lt (h.succ_lt a) (h.succ_lt (max_lt a b))

lemma inside (h : α < L) (s : x ⊆ V_ α) : x ∈ V_ L :=
  ZFSet.mem_vonNeumann.mpr ((ZFSet.subset_vonNeumann.mp s).trans_lt h)

lemma cap_small (s : x ⊆ V_ α) (h : α < L) (y : Z) : x ∩ y ∈ V_ L :=
  inside h (fun {_} a => s (ZFSet.mem_inter.mp a).1)

lemma cap_in (x : Z) (A : Z) : x ∩ A ⊆ A :=
  fun {_} a => (ZFSet.mem_inter.mp a).2

lemma rank_empty_lt (lim : IsSuccLimit L) : (∅ : Z) ∈ V_ L := by
  rw [ZFSet.mem_vonNeumann,ZFSet.rank_empty]
  exact lim.bot_lt

lemma graph_pair {A B : Z} {f : Z → Z} :
    ZFSet.pair x y ∈ graph A B f ↔ x ∈ A ∧ y ∈ B ∧ y = f x := by
  rw [graph,ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a,h,b,k,e,u⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨h,k,u⟩
  · exact fun ⟨h,k,u⟩ => ⟨x,h,y,k,rfl,u⟩

end

/-! ## Clipping to a level -/

section

variable {L α β : O} {x y S : Z}

lemma toggle_small (lim : IsSuccLimit L) (h : α < L) (S : Z) :
    toggle (V_ α) S ∈ V_ L := by
  apply inside (lim.succ_lt (lim.succ_lt (lim.succ_lt h)))
  intro z hz
  obtain ⟨a,ha,b,hb,rfl,_⟩ := ZFSet.mem_pairSep.mp hz
  have a' := (ZFSet.mem_vonNeumann.mp ha).le
  have b' := ZFSet.subset_vonNeumann.mp (ZFSet.mem_powerset.mp hb)
  rw [ZFSet.mem_vonNeumann,ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_lt (succ_lt_succ (succ_lt_succ (a'.trans_lt (lt_succ _))))
    (succ_lt_succ (max_lt (succ_lt_succ (a'.trans_lt (lt_succ _)))
      (succ_lt_succ (b'.trans_lt (lt_succ _)))))

lemma toggle_empty (α : O) : toggle (V_ α) ∅ = trunc id α := by
  have key : ∀ x : Z, ZFSet.sep (fun y => ¬ (y ∈ x ↔ ZFSet.pair x y ∈ (∅ : Z))) (V_ α)
      = id x ∩ V_ α := by
    intro x
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep,ZFSet.mem_inter,id_eq]
    simp [and_comm]
  exact congrArg (graph (V_ α) (V_ α).powerset) (funext key)

lemma read_trunc {f : Z → Z} :
    ZFSet.pair x y ∈ trunc f α ↔ x ∈ V_ α ∧ y = f x ∩ V_ α := by
  rw [trunc,graph_pair,ZFSet.mem_powerset]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨a,b⟩ => ⟨a,b ▸ cap_in _ _,b⟩⟩

lemma domain_unique (f g : Z → Z) (h : trunc f α = trunc g β) : α = β := by
  apply ZFSet.vonNeumann_injective
  apply ZFSet.ext
  intro z
  constructor
  · intro a
    have b : ZFSet.pair z (f z ∩ V_ α) ∈ trunc f α := read_trunc.mpr ⟨a,rfl⟩
    rw [h] at b
    exact (read_trunc.mp b).1
  · intro a
    have b : ZFSet.pair z (g z ∩ V_ β) ∈ trunc g β := read_trunc.mpr ⟨a,rfl⟩
    rw [← h] at b
    exact (read_trunc.mp b).1

end

/-! ## Recovering the truncated function -/

section

variable {κ ρ γ : O} {j : Z → Z}

def delta (j : Z → Z) (α : O) : Z :=
  ZFSet.sep (fun z => ∃ x y : Z, z = ZFSet.pair x y ∧ ¬ (y ∈ j x ↔ y ∈ x)) (V_ α)

lemma read_delta {x y : Z} (h : ZFSet.pair x y ∈ V_ ρ) :
    ZFSet.pair x y ∈ delta j ρ ↔ ¬ (y ∈ j x ↔ y ∈ x) := by
  rw [delta,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,a,b,e,w⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact w
  · exact fun w => ⟨h,x,y,rfl,w⟩

lemma restrict_delta (h : γ ≤ ρ) : delta j ρ ∩ V_ γ = delta j γ := by
  apply ZFSet.ext
  intro z
  rw [delta,delta,ZFSet.mem_inter,ZFSet.mem_sep,ZFSet.mem_sep]
  exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨ZFSet.vonNeumann_subset_of_le h t.1,t.2⟩,t.1⟩⟩

lemma recover (j : Z → Z) (lim : IsSuccLimit γ) :
    toggle (V_ γ) (delta j γ) = trunc j γ := by
  unfold toggle trunc graph
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_pairSep,ZFSet.mem_pairSep]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have e : ZFSet.sep (fun y => ¬ (y ∈ x ↔ ZFSet.pair x y ∈ delta j γ)) (V_ γ) =
      j x ∩ V_ γ := by
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_sep,ZFSet.mem_inter,@and_comm (y ∈ j x) (y ∈ V_ γ)]
    apply and_congr_right
    intro hy
    rw [read_delta (pair_small lim hx hy)]
    tauto
  simp only [e]

lemma appears (hj : critical j κ) (h : κ < γ) (lim : IsSuccLimit γ) : delta j γ ≠ ∅ := by
  have u : κ.toZFSet ∈ V_ γ := by rw [ZFSet.mem_vonNeumann,Ordinal.rank_toZFSet]; exact h
  have w : ZFSet.pair κ.toZFSet κ.toZFSet ∈ delta j γ :=
    (read_delta (pair_small lim u u)).mpr fun r =>
      ZFSet.notMem_of_subset (fun {_} a => a) (r.mp hj.2)
  intro he
  rw [he] at w
  exact ZFSet.notMem_empty _ w

end

/-! ## The algebra below a critical point -/

section

variable {L κ ρ γ : O} {j f : Z → Z}

lemma visible (hj : critical j κ) (u : delta j γ ≠ ∅) : κ < γ := by
  by_contra! h
  apply u
  apply ZFSet.ext
  intro z
  constructor
  · intro a
    obtain ⟨hz,x,y,rfl,b⟩ := ZFSet.mem_sep.mp a
    have hx : x ∈ V_ γ := ZFSet.isTransitive_vonNeumann γ _
      (ZFSet.isTransitive_vonNeumann γ _ hz (ZFSet.mem_pair.mpr (Or.inl rfl)))
      (ZFSet.mem_singleton.mpr rfl)
    rw [hj.1 _ (ZFSet.vonNeumann_subset_of_le h hx)] at b
    exact (b Iff.rfl).elim
  · exact fun a => (ZFSet.notMem_empty _ a).elim

lemma invisible (hf : ∀ x ∈ V_ ρ, f x = x) (h : γ ≤ ρ) :
    trunc f γ = trunc id γ := by
  apply ZFSet.ext
  intro z
  simp only [trunc,graph,ZFSet.mem_pairSep]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [hf _ (ZFSet.vonNeumann_subset_of_le h hx),id_eq]

lemma distinct (hj : critical j κ) (h : κ < γ) : trunc id γ ≠ trunc j γ := by
  have u : κ.toZFSet ∈ V_ γ := by rw [ZFSet.mem_vonNeumann,Ordinal.rank_toZFSet]; exact h
  intro a
  have w : ZFSet.pair κ.toZFSet (j κ.toZFSet ∩ V_ γ) ∈ trunc j γ :=
    read_trunc.mpr ⟨u,rfl⟩
  rw [← a] at w
  have d : κ.toZFSet ∈ j κ.toZFSet ∩ V_ γ := ZFSet.mem_inter.mpr ⟨hj.2,u⟩
  rw [(read_trunc.mp w).2] at d
  exact ZFSet.notMem_of_subset (fun {_} t => t) (ZFSet.mem_inter.mp d).1

lemma term_fixes (lim : IsSuccLimit ρ) (hl : ρ < L) (hf : ∀ x ∈ V_ ρ, f x = x)
    (t : Term) : ∀ x ∈ V_ ρ, evaluate L f t x = x := by
  induction t with
  | var => exact hf
  | mul l r a b =>
    intro x hx
    let A := V_ (succ x.rank)
    have hz : succ x.rank < ρ := lim.succ_lt (ZFSet.mem_vonNeumann.mp hx)
    have sub : A ⊆ V_ ρ := ZFSet.vonNeumann_subset_of_le hz.le
    have key : graph A (V_ L) (evaluate L f r) = trunc id (succ x.rank) := by
      apply ZFSet.ext
      intro z
      simp only [trunc,graph,ZFSet.mem_pairSep,id_eq]
      apply exists_congr
      intro y
      apply and_congr_right
      intro hy
      have hh : y ⊆ A := fun {_} v => ZFSet.isTransitive_vonNeumann _ _ hy v
      rw [b _ (sub hy),ZFSet.inter_eq_left_of_subset hh]
      have m := ZFSet.vonNeumann_subset_of_le hl.le (sub hy)
      have n := ZFSet.mem_powerset.mpr hh
      exact ⟨fun ⟨_,_,w,e⟩ => ⟨y,n,e ▸ w,rfl⟩,fun ⟨_,_,w,e⟩ => ⟨y,m,e ▸ w,rfl⟩⟩
    have small := toggle_small lim hz ∅
    rw [toggle_empty] at small
    have xx : x ∈ A := ZFSet.mem_vonNeumann.mpr (lt_succ _)
    have cap : x ∩ A = x := ZFSet.inter_eq_left_of_subset
      (fun {_} v => ZFSet.isTransitive_vonNeumann _ _ xx v)
    simp only [evaluate,application,show V_ (succ x.rank) = A from rfl,key,a _ small]
    split
    next h => exact ((read_trunc.mp h.choose_spec).2).trans cap
    next h => exact (h ⟨x,read_trunc.mpr ⟨xx,cap.symm⟩⟩).elim

end

/-! ## The least fresh subset -/

section

def fresh (α : O) (u : ∀ β : O, β < α → Z → Prop) (s : Z) :=
  s ⊆ V_ α ∧ s ≠ ∅ ∧ ∀ β (h : β < α), IsSuccLimit β → ¬ u β h (s ∩ V_ β)

def selectAt (L : O) (p : Pure) (α : O) (u : ∀ β : O, β < α → Z → Prop) (s : Z) :=
  fresh α u s ∧ ∀ t ∈ V_ L, fresh α u t → ¬ prior L p t s

def guess (L : O) (p : Pure) : O → Z → Prop :=
  wellFounded_lt.fix (C := fun _ : O => Z → Prop) (selectAt L p)

variable {L α β : O} {p : Pure} {s t : Z}

lemma guess_iff : guess L p α s ↔ selectAt L p α (fun β _ => guess L p β) s := by
  unfold guess
  rw [WellFounded.fix_eq]

lemma guess_sub (g : guess L p α s) : s ⊆ V_ α :=
  (guess_iff.mp g).1.1

lemma guess_unique (wo : orders L p) (h : α < L) (g : guess L p α s)
    (k : guess L p α t) : s = t := by
  by_contra ne
  have a := inside h (guess_sub g)
  have b := inside h (guess_sub k)
  rcases wo.2 s a t b ne with z|z
  · exact (guess_iff.mp k).2 _ a (guess_iff.mp g).1 z
  · exact (guess_iff.mp g).2 _ b (guess_iff.mp k).1 z

lemma guess_exists (wo : orders L p) (h : α < L)
    (hs : fresh α (fun β _ => guess L p β) s) : ∃ t, guess L p α t := by
  obtain ⟨t,a,b⟩ := wo.1.has_min {y | fresh α (fun β _ => guess L p β) y} ⟨s,hs⟩
  exact ⟨t,guess_iff.mpr ⟨a,fun x hx u z => b x u ⟨hx,inside h a.1,z⟩⟩⟩

lemma selectAt_congr {u v : ∀ β : O, β < α → Z → Prop}
    (e : ∀ β (h : β < α), IsSuccLimit β → ∀ t ∈ V_ L, (u β h t ↔ v β h t)) (a : α < L) :
    selectAt L p α u s ↔ selectAt L p α v s := by
  have w : ∀ z, fresh α u z ↔ fresh α v z := by
    intro z
    unfold fresh
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    exact forall_congr' fun β => forall_congr' fun h =>
      forall_congr' fun k => not_congr (e β h k _ (inside (h.trans a) (cap_in _ _)))
  simp only [selectAt,w]

end

/-! ## A bounded record of the recursion -/

section

def entry (d : Z) (β : O) (s : Z) := ZFSet.pair (V_ β) s ∈ d

def runs (L : O) (p : Pure) (d : Z) (α : O) :=
  ∀ β < L, IsSuccLimit β → β ≤ α → ∀ s ∈ V_ L,
    entry d β s ↔ selectAt L p β (fun ξ _ => entry d ξ) s

def recorded (L : O) (p : Pure) (α : O) (s : Z) :=
  ∃ d ∈ V_ L, runs L p d α ∧ entry d α s

variable {L α β : O} {p : Pure} {d s : Z}

lemma eval_run (u : runs L p d α) (h : β < L) (k : IsSuccLimit β) (l : β ≤ α)
    (z : s ∈ V_ L) : entry d β s ↔ guess L p β s := by
  induction β using WellFoundedLT.induction generalizing s with
  | ind β ih =>
    rw [u β h k l s z,guess_iff]
    exact selectAt_congr (fun ξ e c y a => ih ξ e (e.trans h) c (e.le.trans l) a) h

def record (L : O) (p : Pure) (α : O) : Z :=
  ZFSet.pairSep (fun a b => ∃ β ≤ α, a = V_ β ∧ guess L p β b)
    (V_ (succ α)) (V_ (succ α))

lemma record_small (lim : IsSuccLimit L) (h : α < L) : record L p α ∈ V_ L := by
  apply inside (lim.succ_lt (lim.succ_lt (lim.succ_lt h)))
  intro z hz
  obtain ⟨a,ha,b,hb,rfl,_⟩ := ZFSet.mem_pairSep.mp hz
  have a' := succ_lt_succ (ZFSet.mem_vonNeumann.mp ha)
  have b' := succ_lt_succ (ZFSet.mem_vonNeumann.mp hb)
  rw [ZFSet.mem_vonNeumann,ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_lt (succ_lt_succ a') (succ_lt_succ (max_lt a' b'))

lemma record_iff (h : β ≤ α) : entry (record L p α) β s ↔ guess L p β s := by
  rw [entry,record,ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x,_,y,_,e,ξ,_,a,g⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain rfl := ZFSet.vonNeumann_injective a
    exact g
  · intro g
    have a := h.trans_lt (lt_succ _)
    exact ⟨_,ZFSet.vonNeumann_mem_of_lt a,s,inside a (guess_sub g),rfl,β,h,rfl,g⟩

lemma record_runs : runs L p (record L p α) α := by
  intro β h _ k s _
  rw [record_iff k,guess_iff]
  exact selectAt_congr (fun ξ e _ y _ => (record_iff (e.le.trans k)).symm) h

lemma recorded_iff (lim : IsSuccLimit L) (h : α < L) (k : IsSuccLimit α)
    (z : s ∈ V_ L) : recorded L p α s ↔ guess L p α s := by
  constructor
  · rintro ⟨d,_,u,w⟩
    exact (eval_run u h k le_rfl z).mp w
  · exact fun g => ⟨_,record_small lim h,record_runs,(record_iff le_rfl).mpr g⟩

end

/-! ## A formula referring to that record -/

section

def freshF (a d i : ℕ) : Formula :=
  .conj (.sub (.v i) (.v a)) (.conj (.neg (.eq (.v i) .empty))
    (.levels (.imp (.mem (.v 0) (.v (a+1)))
      (.neg (.mem (.pair (.v 0) (.cap (.v (i+1)) (.v 0))) (.v (d+1)))))))

def chosenF : Formula :=
  .conj (freshF 1 2 0) (.all (.imp (freshF 2 3 0) (.neg (.lt (.v 0) (.v 1)))))

def runsF : Formula :=
  .levels (.imp (.sub (.v 0) (.v 2)) (.all
    (.iff (.mem (.pair (.v 1) (.v 0)) (.v 2)) chosenF)))

def recordedF : Formula :=
  .ex (.conj runsF (.mem (.pair (.v 1) (.v 2)) (.v 0)))

variable {L α : O} {p : Pure} {v : List Z} {d s : Z}

lemma under_level (h : α < L) (q : O → Prop) :
    (∀ β < L, IsSuccLimit β → V_ β ∈ V_ α → q β) ↔
    (∀ β < α, IsSuccLimit β → q β) := by
  constructor
  · intro f β a b
    exact f β (a.trans h) b (ZFSet.vonNeumann_mem_of_lt a)
  · intro f β _ b a
    exact f β (ZFSet.vonNeumann_mem_vonNeumann_iff.mp a) b

lemma chosen_def (h : α < L) : holds L p chosenF (s :: V_ α :: d :: v) ↔
    selectAt L p α (fun β _ => entry d β) s := by
  simp only [chosenF,freshF,holds,val,atVar,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,under_level h,selectAt,fresh,entry]

lemma runs_def : holds L p runsF (d :: V_ α :: v) ↔ runs L p d α := by
  rw [runsF,holds,runs]
  apply forall_congr'
  intro β
  apply forall_congr'
  intro h
  apply forall_congr'
  intro _
  simp only [holds,val,atVar,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,ZFSet.vonNeumann_subset_vonNeumann_iff,
    entry,chosen_def h]

lemma recorded_def : holds L p recordedF (V_ α :: s :: v) ↔ recorded L p α s := by
  simp only [recordedF,holds,runs_def,val,atVar,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,recorded,entry]

end

/-! ## The critical point cannot carry a positive guess -/

section

variable {L κ ρ σ : O} {p : Pure} {e j : Z → Z} {s : Z}

lemma clip_image (c : critical e ρ) (he : elementary L p e) (r : ρ < L) (u : s ⊆ V_ ρ) :
    e s ∩ V_ ρ = s := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_inter]
  have key (hx : x ∈ V_ ρ) : x ∈ e s ↔ x ∈ s := by
    have vx := ZFSet.vonNeumann_subset_of_le r.le hx
    have vs := inside r u
    have w : e x ∈ e s ↔ x ∈ s := he.2 (.mem (.v 0) (.v 1)) [x,s] (by simp_all)
    rwa [c.1 _ hx] at w
  exact ⟨fun h => (key h.2).mp h.1,fun h => ⟨(key (u h)).mpr h,u h⟩⟩

lemma diagonal (lim : IsSuccLimit L) (a : ρ < σ) (b : σ < L) (r : IsSuccLimit ρ)
    (m : IsSuccLimit σ) (he : elementary L p e) (c : critical e ρ) (q : e (V_ ρ) = V_ σ) :
    ¬ guess L p ρ s := by
  intro g
  have h := a.trans b
  have vs := inside h (guess_sub g)
  have vρ := ZFSet.vonNeumann_mem_of_lt h
  have f : holds L p recordedF [V_ ρ,s] :=
    recorded_def.mpr ((recorded_iff lim h r vs).mpr g)
  have w : holds L p recordedF [e (V_ ρ),e s] :=
    (he.2 recordedF [V_ ρ,s] (by simp [vρ,vs])).mpr f
  rw [q] at w
  have moved := (recorded_iff lim b m (he.1 _ vs)).mp (recorded_def.mp w)
  have miss : ¬ guess L p ρ (e s ∩ V_ ρ) := (guess_iff.mp moved).1.2.2 ρ a r
  rw [clip_image c he h (guess_sub g)] at miss
  exact miss g

lemma hit (lim : IsSuccLimit L) (wo : orders L p) (k : κ < ρ) (a : ρ < σ) (b : σ < L)
    (r : IsSuccLimit ρ) (m : IsSuccLimit σ) (cj : critical j κ)
    (he : elementary L p e) (c : critical e ρ) (q : e (V_ ρ) = V_ σ) :
    ∃ γ, IsSuccLimit γ ∧ κ < γ ∧ γ < ρ ∧ guess L p γ (delta j γ) := by
  by_contra! no
  have all : fresh ρ (fun β _ => guess L p β) (delta j ρ) := by
    refine ⟨ZFSet.sep_subset,appears cj k r,?_⟩
    intro γ h w g
    rw [restrict_delta h.le] at g
    exact no γ w (visible cj (guess_iff.mp g).1.2.1) h g
  obtain ⟨s,g⟩ := guess_exists wo (a.trans b) all
  exact diagonal lim a b r m he c q g

end

/-! ## One parameter-free total function -/

section

def answer (L : O) (p : Pure) (y x : Z) :=
  ∃ s ∈ V_ L, ∃ α < L, IsSuccLimit α ∧ recorded L p α s ∧
    toggle (V_ α) ∅ = x ∧ toggle (V_ α) s = y

def answerF : Formula :=
  .ex (.someLevel (.conj recordedF (.conj (.eq (.flip (.v 0) .empty) (.v 3))
    (.eq (.flip (.v 0) (.v 1)) (.v 2)))))

def predict (L : O) (p : Pure) (x : Z) : Z :=
  if h : ∃ y ∈ V_ L, answer L p y x then h.choose else ∅

def existsF : Formula := .ex answerF

def outputF : Formula :=
  .conj (.imp existsF
    (.ex (.conj answerF (.eq (.v 0) (.v 2)))))
    (.imp (.neg existsF) (.eq .empty (.v 1)))

variable {L α : O} {p : Pure} {x y z : Z} {v : List Z}

lemma answer_def : holds L p answerF (y :: x :: v) ↔ answer L p y x := by
  simp only [answerF,holds,recorded_def,val,atVar,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,answer]

lemma output_def : holds L p outputF [x,y] ↔
    ((∃ z ∈ V_ L, answer L p z x) → ∃ z ∈ V_ L, answer L p z x ∧ z = y) ∧
    ((¬ ∃ z ∈ V_ L, answer L p z x) → ∅ = y) := by
  simp only [outputF,existsF,holds,answer_def,val,atVar,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]

lemma unique_answer (lim : IsSuccLimit L) (wo : orders L p) (u : answer L p y x)
    (v : answer L p z x) : y = z := by
  obtain ⟨s,hs,α,a,h,w,k,rfl⟩ := u
  obtain ⟨t,ht,β,b,m,q,f,rfl⟩ := v
  rw [toggle_empty] at k f
  obtain rfl := domain_unique id id (k.trans f.symm)
  have d := guess_unique wo a ((recorded_iff lim a h hs).mp w)
    ((recorded_iff lim b m ht).mp q)
  rw [d]

lemma predicts (lim : IsSuccLimit L) (wo : orders L p) (u : answer L p y x)
    (d : y ∈ V_ L) : predict L p x = y := by
  have a : ∃ z ∈ V_ L, answer L p z x := ⟨y,d,u⟩
  rw [predict,dif_pos a]
  exact unique_answer lim wo a.choose_spec.2 u

lemma parameter_free (lim : IsSuccLimit L) (wo : orders L p) :
    definable L p (predict L p) := by
  constructor
  · intro x _
    unfold predict
    split
    next a => exact a.choose_spec.1
    next => exact rank_empty_lt lim
  · refine ⟨outputF,?_⟩
    intro x _ y _
    rw [output_def]
    by_cases h : ∃ z ∈ V_ L, answer L p z x
    · have w := h.choose_spec
      rw [predict,dif_pos h]
      constructor
      · intro b
        obtain ⟨z,_,v,rfl⟩ := b.1 h
        exact unique_answer lim wo w.2 v
      · intro b
        exact ⟨fun _ => ⟨_,w.1,w.2,b⟩,fun n => (n h).elim⟩
    · simp [predict,h]

end

/-! ## The predicted output escapes every term -/

section

variable {L κ ρ γ : O} {p : Pure} {j f : Z → Z}

lemma transcendence (lim : IsSuccLimit L) (wo : orders L p) (r : IsSuccLimit ρ)
    (h : ρ < L) (a : IsSuccLimit γ) (b : κ < γ) (c : γ < ρ)
    (cj : critical j κ) (d : guess L p γ (delta j γ)) (s : ∀ x ∈ V_ ρ, f x = x) :
    beyondTerms L (predict L p) f j γ := by
  have g := c.trans h
  have v := inside g (guess_sub d)
  have y : answer L p (trunc j γ) (trunc id γ) :=
    ⟨_,v,γ,g,a,(recorded_iff lim g a v).mpr d,toggle_empty γ,recover j a⟩
  have x := toggle_small lim g ∅
  rw [toggle_empty] at x
  have z := toggle_small lim g (delta j γ)
  rw [recover j a] at z
  rw [beyondTerms,invisible s c.le]
  refine ⟨x,predicts lim wo y z,fun t => ?_⟩
  rw [invisible (term_fixes r h s t) c.le]
  exact distinct cj b

end

end

end OMA.S_mo_229809

open OMA.S_mo_229809

theorem OMA.solution : type_of% @OMA.S_mo_229809.main := by
  intro L p lim wo
  refine ⟨predict L p,parameter_free lim wo,?_⟩
  intro κ ρ σ j e k a b r m _ cj he c q
  obtain ⟨γ,w,h,t,g⟩ := hit lim wo k a b r m cj he c q
  exact ⟨γ,w,h,t,transcendence lim wo r (a.trans b) w h t cj g c.1,
    transcendence lim wo r (a.trans b) w h t cj g (fun _ _ => rfl)⟩
