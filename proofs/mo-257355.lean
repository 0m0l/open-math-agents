import OMAStatements.S_mo_257355

/-!
# The first disagreement need not even be a cardinal
Source: https://mathoverflow.net/questions/257355/what-large-cardinal-axioms-does-the-point-of-first-difference-between-elementary
Credit: @Cameron-Lyons

Relative to I3, in one extension every limit theta from the original
critical point up to (but excluding) the height occurs. Both maps can
have identical ordinal action. The example theta = kappa + omega rules
out cardinality itself. The lower bound in main works for other
embeddings as well on their common domain. The two tables necessarily
agree below the smaller critical point, exactly that far for unequal
critical points. Taking a supremum of such agreeing limits preserves
agreement by testing two elements at a time.

Here are the forcing details supplying liftingTree. The file checks the
passage from forcing truth and transport on names to the tree, the
assembly of full elementary maps, and the exact cuts. The construction
of the generic extension is the set-theoretic part of this proof.

Let j:V_L -> V_L have critical sequence k_0 = k, k_1 = r, ... cofinal
in L. Each k_n is measurable, and V_{k_n} is elementary in V_L:
for parameters below k the least possible rank of a witness is fixed by
j and therefore below k. Transport this scheme by j. In particular all
these ranks are models of ZFC.

Perform the parameter-free reverse Easton iteration up to L with
bounded support at ground inaccessibles, inverse limits elsewhere.
At each ground Mahlo cardinal d add a Cohen subset of the CURRENT V_d,
using partial functions to two of size less than d. It matters that the
index set here is V_d itself. Write G_n for the initial generic below
k_n, and G for the full source generic.

Here and below use ordinary bounded names in the iteration, or the
equivalent Boolean-valued presentations. Each earlier initial forcing
has size below the next ground inaccessible, by rank induction on
presentations of the names. At a Mahlo d the direct limit has size d
and is d-cc. For the latter index d conditions by d, press down the
bounds on their supports below inaccessible indices, make the bounded
parts equal, then choose a later index above one earlier support. The
two conditions can be combined. Each active d remains inaccessible:
regularity is by the chain condition and strong limit by factoring
above a given small cardinal into a forcing of size below d and a
sufficiently closed tail. This argument is simultaneous induction on
the stages. Active factors are <d-directed closed, by union. Tails
are directed closed to the first active cardinal: coordinatewise
lower bounds have admissible support, since only bounded unions occur
at inaccessible direct limits. Thus higher forcing preserves V_{k_n}
and each such rank in the extension is exactly the evaluation of the
names in ground V_{k_n}. For the latter assertion use the chain
condition and regularity to give objects of hereditary size below
k_n hereditarily small names by maximal antichains.

For clarity on elementarity, for each fixed formula use in V_{k_n}
the definable forcing relation of the iteration through its ordinals.
Atomic forcing on a tuple of names and a condition is computed in a
bounded initial set forcing containing them all, by complete initial
segments. Negation means no stronger condition forces the subformula,
conjunction is simultaneous forcing, and existential quantification
uses density below the condition of conditions forcing instances at
names. These are uniform first-order definitions, one per formula.
The truth lemma follows by induction because the initial generic meets
all definable dense classes there: each is a dense set of the initial
forcing in the ground universe. Consequently nested initial extensions
have elementary rank inclusions, by elementarity of the old levels and
transfer of each forcing assertion, including negations. Their union
is the full new V_L. The same argument with j transfers forcing
assertions from one level to the next.

At level m >= 1 take any target generic H_{m+1} below k_{m+1} which
contains j''G_m, has the same restrictions as G below k_1, and gives
the same ambient extensions as the corresponding source generics at
all its block boundaries. Send the value of a G_m-name t in V_{k_m}
to the H_{m+1}-value of j(t). The preceding paragraph and inclusion
of the image filter make this a partial elementary map on the new
V_{k_m}. The maps have the prescribed ordinal action by check names,
and fix V_k by small names. Extending the target preserves all old
values. These are exactly the name computations below.

To see that targets exist and extend, start with H_1 = G_1. At any
m >= 1, given H_m containing j''G_{m-1}, work in the common extension
by G_m and H_m. The remainders of j''G_m in the next block form a
directed family of size at most k_m. Their prefixes belong to H_m by
restriction at k_{m-1}. At the first coordinate k_m the union has
size strictly below k_m: the values are images of at most k_{m-1}
distinct source conditions at k_{m-1}, each image small. This follows
by the usual set-forcing lift through G_{m-1}, H_m. For m = 1 all
these values are fixed and use only coordinates in the new V_k.
Thus here we may additionally prescribe any pattern on V_beta minus
V_k, beta < r, a set of size below r. Above the first coordinate the
remaining iteration is closed under directed families of size k_m.
With the chosen first coordinate this supplies a joint master condition
in the block. Compare the block argument of Dimonte and Friedman,
Rank-into-rank hypotheses and the failure of GCH, Lemma 3.6.

The block in the common lower extension is the same forcing on both
sides. The stages and support bounds are fixed in the ground and
each factor is given intrinsically in the preceding extension. For
factorization, potential supports of a lower name have a ground Easton
cover: the lower forcing has size at most k_m and every relevant
inaccessible direct limit is greater than k_m. At each such limit
take the supremum of possible bounds. The block is weakly homogeneous:
recursively translate Cohen bits on the conflicts of two conditions,
using names over the earlier factors. Earlier translations preserve
the definition of the next factor. At limits support is unchanged and
the union of the two supports is admissible. Thus translates of the
cone below a master condition are dense. A translate of the actual
source block generic contains that master and gives the same extension.
Adjoin this translate to H_m. This proves both the first-step freedom
and that every node extends one more step. No genericity of a union
of target filters at the singular height is used.

The element g of the statement is the Cohen subset added at k and
its images are the target subsets at r. The labels in the Lean proof
are subsets of V_theta with V_theta itself adjoined. These have rank
theta+1, and their independent bits outnumber the possible truncated
tables by Cantor. To cover all remaining gaps in this same extension,
apply the argument with the shifted ground embeddings j_0 = j and
j_{i+1} the union of j(j_i restricted to V_{k_m}) for m >= i.
They map the elementary levels to their successors, have respective
critical points k_i, and the iteration is unchanged.

For the earlier consistency of distinct embeddings with identical
ordinal action, see Woodin's result reported by Laver, arXiv:math/9204204,
p. 14. The calculation here prescribes the first disagreement.
-/

namespace OMA.S_mo_257355

open Set Function Order
open scoped Classical ZFSet

noncomputable section

/-! ## The unavoidable agreement, including unequal critical points -/

section

variable {L κ μ θ : O} {j k : Z → Z}

lemma fix_low (hj : critical j κ) (hk : critical k μ) : agree j k (min κ μ) := by
  intro x hx y _
  have h : x ∈ V_ κ := ZFSet.vonNeumann_subset_of_le (min_le_left _ _) hx
  have h' : x ∈ V_ μ := ZFSet.vonNeumann_subset_of_le (min_le_right _ _) hx
  rw [hj.1 _ h,hk.1 _ h']

lemma stop_at (hj : critical j κ) (hk : critical k μ) (d : κ < μ) (w : agree j k θ) :
    θ ≤ κ := by
  by_contra! h
  have u : κ.toZFSet ∈ V_ θ := by rw [ZFSet.mem_vonNeumann,Ordinal.rank_toZFSet]; exact h
  have v : κ.toZFSet ∈ V_ μ := by rw [ZFSet.mem_vonNeumann,Ordinal.rank_toZFSet]; exact d
  have e := (w _ u _ u).mp hj.2
  rw [hk.1 _ v] at e
  exact ZFSet.notMem_of_subset (fun {_} h => h) e

lemma lower (hj : rankMap L κ j) (hk : rankMap L μ k) (a : IsSuccLimit κ)
    (b : IsSuccLimit μ) (h : cut L j k θ) :
    min κ μ ≤ θ ∧ (κ ≠ μ → θ = min κ μ) := by
  have m : IsSuccLimit (min κ μ) := by
    rcases le_total κ μ with q|q
    · rwa [min_eq_left q]
    · rwa [min_eq_right q]
  have v : min κ μ ≤ θ := h.2 ⟨(min_le_left _ _).trans_lt hj.1,m,fix_low hj.2.2 hk.2.2⟩
  refine ⟨v,fun ne => le_antisymm ?_ v⟩
  rcases lt_or_gt_of_ne ne with q|q
  · rw [min_eq_left q.le]
    exact stop_at hj.2.2 hk.2.2 q h.1.2.2
  · rw [min_eq_right q.le]
    exact stop_at hk.2.2 hj.2.2 q (fun x hx y hy => (h.1.2.2 x hx y hy).symm)

end

/-! ## Name transport and independence of representatives -/

section

variable {P N : Type*} {L δ : O} {I : Set N} {G H : Set P}
  {source target : N → Z} {move : N → N} {push : P → P}
  {forcing : P → Formula → List N → Prop}

lemma preserve_truth
    (read : ∀ φ (v : List N), (∀ τ ∈ v, τ ∈ I) → truth L φ (v.map source) →
      ∃ p ∈ G, forcing p φ v)
    (transport : ∀ p ∈ G, ∀ φ (v : List N), (∀ τ ∈ v, τ ∈ I) → forcing p φ v →
      forcing (push p) φ (v.map move))
    (incl : ∀ p ∈ G, push p ∈ H)
    (sound : ∀ p ∈ H, ∀ φ (v : List N), (∀ τ ∈ v, τ ∈ I) →
      forcing p φ (v.map move) → truth L φ (v.map (target ∘ move)))
    (φ : Formula) (v : List N) (hv : ∀ τ ∈ v, τ ∈ I) :
    truth L φ (v.map (target ∘ move)) ↔ truth L φ (v.map source) := by
  have fw : ∀ ψ, truth L ψ (v.map source) → truth L ψ (v.map (target ∘ move)) := by
    intro ψ he
    obtain ⟨p,hp,e⟩ := read ψ v hv he
    exact sound _ (incl p hp) ψ v hv (transport p hp ψ v hv e)
  refine ⟨fun h => ?_,fw φ⟩
  by_contra d
  have t := fw (.neg φ) (by rw [truth]; exact d)
  rw [truth] at t
  exact t h

lemma descend_names
    (names : ∀ x ∈ V_ δ, ∃ τ ∈ I, source τ = x)
    (bounded : ∀ τ ∈ I, (target ∘ move) τ ∈ V_ L)
    (pres : ∀ φ (v : List N), (∀ τ ∈ v, τ ∈ I) →
      (truth L φ (v.map (target ∘ move)) ↔ truth L φ (v.map source))) :
    ∃ k, elementaryOn L δ k ∧ ∀ τ ∈ I, k (source τ) = target (move τ) := by
  have consistent : ∀ a ∈ I, ∀ b ∈ I, source a = source b → target (move a) = target (move b) := by
    intro a ha b hb eq
    have h := pres (.eq 0 1) [a,b] (by simp [ha,hb])
    symm
    simpa [truth,eq] using h
  have pick : ∀ x : Z, ∃ y, ∀ τ ∈ I, source τ = x → y = target (move τ) := by
    intro x
    by_cases h : ∃ τ ∈ I, source τ = x
    · obtain ⟨σ,hσ,rfl⟩ := h
      exact ⟨target (move σ),fun τ hτ e => consistent σ hσ τ hτ e.symm⟩
    · exact ⟨x,fun τ hτ e => (h ⟨τ,hτ,e⟩).elim⟩
  choose k hk using pick
  refine ⟨k,⟨?_,?_⟩,fun τ h => hk _ τ h rfl⟩
  · intro x hx
    obtain ⟨τ,hτ,e⟩ := names x hx
    rw [hk _ τ hτ e]
    exact bounded τ hτ
  · intro φ w hw
    have tuples : ∀ l : List Z, (∀ x ∈ l, x ∈ V_ δ) →
        ∃ v, (∀ τ ∈ v, τ ∈ I) ∧ List.map source v = l := by
      intro l hl
      induction l with
      | nil => exact ⟨[],by simp,rfl⟩
      | cons a l ih =>
        obtain ⟨τ,hτ,e⟩ := names a (hl _ List.mem_cons_self)
        obtain ⟨v,t,rfl⟩ := ih fun x xh => hl _ (List.mem_cons_of_mem _ xh)
        exact ⟨τ::v,by simpa using And.intro hτ t,by simp [e]⟩
    obtain ⟨v,t,rfl⟩ := tuples w hw
    rw [List.map_map,List.map_congr_left (f := k ∘ source) (g := target ∘ move) (fun τ h => hk _ τ (t _ h) rfl)]
    exact pres φ v t

end

/-! ## Producing the lifting tree from initial generics -/

/-- A sufficient condition in terms of initial generics and forcing names.
G n is the source generic on the initial iteration up to δ n.
K n is a set of possible target generics up to the next cut.
All these generics are for truncated set forcings. -/
lemma tree_of_names {P N : Type*} {L κ ρ : O} {δ : ℕ → O}
    (size : Ordinal.omega0 ≤ κ ∧ κ + Ordinal.omega0 < ρ ∧ ρ < L ∧ IsSuccLimit ρ)
    (d0 : δ 0 = ρ) (mono : Monotone δ) (endpt : ∀ n, δ n < L)
    (cof : ∀ α < L, ∃ n, α < δ n)
    (I : ℕ → Set N) (inc : Monotone I)
    (G : ℕ → Set P) (K : ℕ → Set (Set P))
    (source : N → Z) (target : Set P → N → Z) (move : N → N) (push : P → P)
    (forcing : P → Formula → List N → Prop) (action : O → Z)
    (names : ∀ n, ∀ x ∈ V_ (δ n), ∃ τ ∈ I n, source τ = x)
    (read : ∀ n φ (v : List N), (∀ τ ∈ v, τ ∈ I n) → truth L φ (v.map source) →
      ∃ p ∈ G n, forcing p φ v)
    (transport : ∀ n, ∀ p ∈ G n, ∀ φ (v : List N), (∀ τ ∈ v, τ ∈ I n) →
      forcing p φ v → forcing (push p) φ (v.map move))
    (incl : ∀ n, ∀ H ∈ K n, ∀ p ∈ G n, push p ∈ H)
    (sound : ∀ n, ∀ H ∈ K n, ∀ p ∈ H, ∀ φ (v : List N), (∀ τ ∈ v, τ ∈ I n) →
      forcing p φ (v.map move) → truth L φ (v.map (target H ∘ move)))
    (bounded : ∀ n, ∀ H ∈ K n, ∀ τ ∈ I n, target H (move τ) ∈ V_ L)
    (fixed : ∀ n, ∀ H ∈ K n, ∀ x ∈ V_ κ, ∃ τ ∈ I n,
      source τ = x ∧ target H (move τ) = x)
    (image : action κ = ρ.toZFSet)
    (check : ∀ n, ∀ H ∈ K n, ∀ α < δ n, ∃ τ ∈ I n,
      source τ = α.toZFSet ∧ target H (move τ) = action α)
    (next : ∀ n, ∀ H ∈ K n, ∃ H' ∈ K (n+1),
      ∀ τ ∈ I n, target H' (move τ) = target H (move τ))
    (u : N) (hu : u ∈ I 0) (small : source u ⊆ V_ κ)
    (cohen : ∀ β < ρ, ∀ S : Set Z, ∃ H ∈ K 0,
      ∀ y ∈ V_ β, y ∉ V_ κ → (y ∈ target H (move u) ↔ y ∈ S)) :
    liftingTree L κ ρ := by
  have get : ∀ n, ∀ H ∈ K n, ∃ j, elementaryOn L (δ n) j ∧
      ∀ τ ∈ I n, j (source τ) = target H (move τ) := by
    intro n H h
    exact descend_names (target:=target H) (move:=move) (names n) (bounded n H h)
      (preserve_truth (read n) (transport n) (incl n H h) (sound n H h))
  let T : ℕ → Set (Z → Z) := fun n => {j | ∃ H ∈ K n, elementaryOn L (δ n) j ∧
    ∀ τ ∈ I n, j (source τ) = target H (move τ)}
  obtain ⟨a,b,c,d⟩ := size
  refine ⟨a,b,c,d,δ,T,source u,action,d0,mono,endpt,cof,small,image,?_,?_,?_⟩
  · rintro n j ⟨H,h,e,t⟩
    refine ⟨e,?_,?_⟩
    · intro x xh
      obtain ⟨τ,v,he,r⟩ := fixed n H h x xh
      exact (congrArg j he.symm).trans ((t τ v).trans r)
    · intro α ah
      obtain ⟨τ,v,he,r⟩ := check n H h α ah
      exact (congrArg j he.symm).trans ((t τ v).trans r)
  · rintro n j ⟨H,h,_,t⟩
    obtain ⟨H',h',agr⟩ := next n H h
    obtain ⟨k,e,r⟩ := get _ _ h'
    refine ⟨k,⟨H',h',e,r⟩,?_⟩
    intro x hx
    obtain ⟨τ,v,rfl⟩ := names n x hx
    exact (r τ (inc (Nat.le_succ n) v)).trans ((agr τ v).trans (t τ v).symm)
  · intro β ht S
    obtain ⟨H,h,v⟩ := cohen β ht S
    obtain ⟨j,e,t⟩ := get 0 H h
    refine ⟨j,⟨H,h,e,t⟩,?_⟩
    rw [t _ hu]
    exact v

/-! ## Successive extensions and finite parameter lists -/

section

variable {L : O} {δ : ℕ → O} {T : ℕ → Set (Z → Z)}

lemma choose_path (ext : ∀ n, ∀ j ∈ T n, ∃ k ∈ T (n+1), ∀ x ∈ V_ (δ n), k x = j x)
    {root : Z → Z} (h : root ∈ T 0) :
    ∃ u : ℕ → Z → Z, u 0 = root ∧ (∀ n, u n ∈ T n) ∧
      ∀ n, ∀ x ∈ V_ (δ n), u (n+1) x = u n x := by
  have e : ∀ n, ∀ j : T n, ∃ k : T (n+1), ∀ x ∈ V_ (δ n), k.val x = j.val x := by
    intro n j
    obtain ⟨k,v,t⟩ := ext n j.val j.property
    exact ⟨⟨k,v⟩,t⟩
  choose step hs using e
  let p : ∀ n, T n := Nat.rec (motive := fun n => ↥(T n)) ⟨root,h⟩ step
  exact ⟨fun n => (p n).val,rfl,fun n => (p n).property,fun n => hs n (p n)⟩

lemma glue (u : ℕ → Z → Z) (mono : Monotone δ)
    (e : ∀ n, ∀ x ∈ V_ (δ n), u (n+1) x = u n x) :
    ∃ j : Z → Z, ∀ n, ∀ x ∈ V_ (δ n), j x = u n x := by
  have stable : ∀ {n m : ℕ}, n ≤ m → ∀ x ∈ V_ (δ n), u m x = u n x := by
    intro n m le x hx
    induction m, le using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (e m x (ZFSet.vonNeumann_subset_of_le (mono h) hx)).trans ih
  have pick : ∀ x : Z, ∃ y, ∀ n, x ∈ V_ (δ n) → y = u n x := by
    intro x
    by_cases hx : ∃ n, x ∈ V_ (δ n)
    · obtain ⟨n,h⟩ := hx
      refine ⟨u n x,fun m t => ?_⟩
      exact (stable (le_max_left n m) _ h).symm.trans (stable (le_max_right n m) _ t)
    · exact ⟨x,fun n t => (hx ⟨n,t⟩).elim⟩
  choose j hj using pick
  exact ⟨j,fun n x h => hj x n h⟩

lemma list_bounded (mono : Monotone δ) (cof : ∀ α < L, ∃ n, α < δ n)
    (v : List Z) (hv : ∀ x ∈ v, x ∈ V_ L) :
    ∃ n, ∀ x ∈ v, x ∈ V_ (δ n) := by
  induction v with
  | nil => exact ⟨0,by simp⟩
  | cons a v ih =>
    obtain ⟨n,hn⟩ := cof _ (ZFSet.mem_vonNeumann.mp (hv a List.mem_cons_self))
    obtain ⟨m,hm⟩ := ih (fun x hx => hv _ (List.mem_cons_of_mem _ hx))
    refine ⟨max n m,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ZFSet.mem_vonNeumann.mpr (hn.trans_le (mono (le_max_left _ _)))
    · exact ZFSet.vonNeumann_subset_of_le (mono (le_max_right _ _)) (hm _ hx)

end

/-! ## A full elementary lift above each starting node -/

section

variable {L κ ρ : O} {δ : ℕ → O} {T : ℕ → Set (Z → Z)} {action : O → Z}

lemma lift_node (d0 : δ 0 = ρ) (mono : Monotone δ)
    (cof : ∀ α < L, ∃ n, α < δ n) (kl : κ < ρ) (rl : ρ < L)
    (img : action κ = ρ.toZFSet)
    (nodes : ∀ n, ∀ j ∈ T n, elementaryOn L (δ n) j ∧
      (∀ x ∈ V_ κ, j x = x) ∧ (∀ α < δ n, j α.toZFSet = action α))
    (ext : ∀ n, ∀ j ∈ T n, ∃ k ∈ T (n+1), ∀ x ∈ V_ (δ n), k x = j x)
    {root : Z → Z} (h : root ∈ T 0) :
    ∃ j : Z → Z, rankMap L κ j ∧ (∀ α < L, j α.toZFSet = action α) ∧
      ∀ x ∈ V_ ρ, j x = root x := by
  obtain ⟨u,eq,hu,cu⟩ := choose_path ext h
  obtain ⟨j,hj⟩ := glue u mono cu
  have start : ∀ x ∈ V_ ρ, j x = root x := by
    rw [← d0,← eq]
    exact hj 0
  have ord : ∀ α < L, j α.toZFSet = action α := by
    intro α hl
    obtain ⟨n,t⟩ := cof α hl
    rw [hj n _ (by rw [ZFSet.mem_vonNeumann,Ordinal.rank_toZFSet]; exact t)]
    exact (nodes n _ (hu n)).2.2 α t
  refine ⟨j,⟨kl.trans rl,⟨?_,?_⟩,?_,?_⟩,ord,start⟩
  · intro x hx
    obtain ⟨n,t⟩ := cof _ (ZFSet.mem_vonNeumann.mp hx)
    have xn := ZFSet.mem_vonNeumann.mpr t
    rw [hj n x xn]
    exact (nodes n _ (hu n)).1.1 _ xn
  · intro p v hv
    obtain ⟨n,t⟩ := list_bounded mono cof v hv
    rw [List.map_congr_left (fun x h => hj n x (t x h))]
    exact (nodes n _ (hu n)).1.2 p v t
  · intro x hx
    exact (start x (ZFSet.vonNeumann_subset_of_le kl.le hx)).trans ((nodes 0 _ h).2.1 x hx)
  · rw [ord _ (kl.trans rl),img]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr kl

end

/-! ## A new coordinate for each subset of the cut -/

section

abbrev Level (θ : O) := {x : Z // x ∈ V_ θ}
abbrev Parts (θ : O) := Set (Level θ)

variable {θ κ : O}

def label (S : Parts θ) : Z :=
  insert (V_ θ) (ZFSet.sep (fun x => ∃ y ∈ S, y.val = x) (V_ θ))

lemma label_read (S : Parts θ) (x : Level θ) : x.val ∈ label S ↔ x ∈ S := by
  rw [label,ZFSet.mem_insert_iff,ZFSet.mem_sep]
  constructor
  · rintro (h|⟨_,y,t,e⟩)
    · have w := x.property
      rw [h,ZFSet.vonNeumann_mem_vonNeumann_iff] at w
      exact (lt_irrefl _ w).elim
    · exact (Subtype.ext e : y = x) ▸ t
  · intro h
    exact Or.inr ⟨x.property,x,h,rfl⟩

lemma label_inj : Injective (label (θ:=θ)) := by
  intro S T e
  ext x
  rw [← label_read S x,e,label_read]

lemma label_small (S : Parts θ) : label S ∈ V_ (succ (succ θ)) := by
  rw [ZFSet.mem_vonNeumann,lt_succ_iff,← ZFSet.subset_vonNeumann]
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl|h
  · exact ZFSet.vonNeumann_mem_of_lt (lt_succ _)
  · exact ZFSet.vonNeumann_subset_of_le (le_succ θ) (ZFSet.mem_sep.mp h).1

lemma label_high (S : Parts θ) (h : κ ≤ θ) : label S ∉ V_ κ := by
  intro hm
  have y : V_ θ ∈ label S := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  exact h.not_gt (ZFSet.vonNeumann_mem_vonNeumann_iff.mp
    (ZFSet.isTransitive_vonNeumann κ _ hm y))

lemma pair_small (h : IsSuccLimit θ) {x y : Z} (hx : x ∈ V_ θ) (hy : y ∈ V_ θ) :
    ZFSet.pair x y ∈ V_ θ := by
  have a := h.succ_lt (ZFSet.mem_vonNeumann.mp hx)
  have b := h.succ_lt (ZFSet.mem_vonNeumann.mp hy)
  rw [ZFSet.mem_vonNeumann,ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_lt (h.succ_lt a) (h.succ_lt (max_lt a b))

end

/-! ## Counting truncated tables and checking maximality -/

section

variable {θ L κ : O}

def table (θ : O) (j : Z → Z) : Parts θ :=
  {p | ∃ x y : Z, p.val = ZFSet.pair x y ∧ y ∈ j x}

lemma table_read {x y : Z} (j : Z → Z) (h : ZFSet.pair x y ∈ V_ θ) :
    (⟨ZFSet.pair x y,h⟩ : Level θ) ∈ table θ j ↔ y ∈ j x := by
  constructor
  · rintro ⟨u,v,e,t⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact t
  · exact fun t => ⟨x,y,rfl,t⟩

lemma same_below {j k : Z → Z} (lim : IsSuccLimit θ) (e : table θ j = table θ k) :
    agree j k θ := by
  intro x hx y hy
  have h := pair_small lim hx hy
  rw [← table_read j h,e,table_read k h]

lemma collision (maps : Set (Parts θ) → Z → Z) :
    ∃ S T, table θ (maps S) = table θ (maps T) ∧ ∃ x, ¬ (x ∈ S ↔ x ∈ T) := by
  by_contra! h
  have inj : Injective (fun X => table θ (maps X)) := by
    intro S T e
    exact Set.ext (h S T e)
  have w := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_set] at w
  exact (Cardinal.cantor _).not_ge w

lemma exact_cut {j k : Z → Z} (lim : IsSuccLimit θ) (ht : θ < L) (e : agree j k θ)
    {x y : Z} (hx : x ∈ V_ (succ (succ θ))) (hy : y ∈ V_ (succ (succ θ)))
    (d : ¬ (y ∈ j x ↔ y ∈ k x)) : cut L j k θ := by
  refine ⟨⟨ht,lim,e⟩,?_⟩
  rintro β ⟨_,hb,v⟩
  by_contra! lt
  have sub := ZFSet.vonNeumann_subset_of_le (hb.succ_lt (hb.succ_lt lt)).le
  exact d (v _ (sub hx) _ (sub hy))

end

/-! ## Realization throughout the gap -/

section

variable {L κ ρ θ : O}

lemma realize_below (tree : liftingTree L κ ρ) (lim : IsSuccLimit θ)
    (low : κ ≤ θ) (up : θ < ρ) : realizes L κ θ := by
  obtain ⟨_,_,rl,limR,δ,T,g,action,d0,mono,_,cof,gb,img,nodes,ext,roots⟩ := tree
  have bound := limR.succ_lt (limR.succ_lt up)
  have hg : g ∈ V_ (succ (succ θ)) := by
    rw [ZFSet.mem_vonNeumann]
    exact ((ZFSet.subset_vonNeumann.mp gb).trans low).trans_lt ((lt_succ _).trans (lt_succ _))
  have lifts : ∀ S : Set (Parts θ), ∃ j, rankMap L κ j ∧
      (∀ α < L, j α.toZFSet = action α) ∧ ∀ x : Parts θ, (label x ∈ j g ↔ x ∈ S) := by
    intro S
    obtain ⟨root,hroot,code⟩ := roots _ bound (label '' S)
    obtain ⟨j,hj,ord,eq⟩ :=
      lift_node d0 mono cof (low.trans_lt up) rl img nodes ext hroot
    refine ⟨j,hj,ord,fun x => ?_⟩
    rw [eq _ (ZFSet.vonNeumann_subset_of_le bound.le hg),
      code _ (label_small x) (label_high x low)]
    exact label_inj.mem_set_image
  choose maps good ord bit using lifts
  obtain ⟨S,T',e,x,d⟩ := collision maps
  have diff : ¬ (label x ∈ maps S g ↔ label x ∈ maps T' g) := by
    rw [bit,bit]
    exact d
  exact ⟨maps S,maps T',good _,good _,fun α h => (ord S α h).trans (ord T' α h).symm,
    exact_cut lim (up.trans rl) (same_below lim e) hg (label_small x) diff,
    g,hg,label x,label_small x,diff⟩

lemma noncardinal (h : Ordinal.omega0 ≤ κ) : ¬ (κ + Ordinal.omega0).IsInitial := by
  intro hc
  have b := Ordinal.card_le_card h
  rw [Ordinal.card_omega0] at b
  have eq := hc.card_lt_card.mpr (lt_add_of_pos_right κ Ordinal.omega0_pos)
  rw [Ordinal.card_add,Ordinal.card_omega0,Cardinal.add_eq_left b b] at eq
  exact (lt_irrefl _ eq)

end

end

end OMA.S_mo_257355

open OMA.S_mo_257355

theorem OMA.solution : type_of% @OMA.S_mo_257355.main := by
  refine ⟨fun _ _ _ _ _ _ => lower, ?_⟩
  intro L κ ρ tree
  exact ⟨fun _ => realize_below tree,noncardinal tree.1,
    realize_below tree (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0)
      (lt_add_of_pos_right κ Ordinal.omega0_pos).le tree.2.1⟩
