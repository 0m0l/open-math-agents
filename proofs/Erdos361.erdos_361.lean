import FormalConjectures.ErdosProblems.«361»
-- Credit: @dyzz
-- Source: https://github.com/dyzz/erdos-361/blob/a27274845ab5c3d995cc07c37b3219f3b29c5247/E361/Erdos361/Model/DiscreteBridge.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263649
-- Source: https://www.erdosproblems.com/forum/thread/361
-- Source: https://arxiv.org/abs/2104.14766
-- Source: https://arxiv.org/abs/2611.17205
-- Source: https://arxiv.org/abs/2612.28414
-- Source: https://github.com/daizisheng/erdos-361/blob/5b5bfaf57d3d5776b5a2466ebcf630b7050a56e2/Erdos361/Model/DiscreteBridge.lean
-- Source: https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md
/-
Erdős 361. Exact values, uniformly subexponential search and sharp periods.

Read OMA.answer as follows. Set N = floor(c*n), truncated at zero.
The value at n = 0 is zero. For 0 < n <= N it is N - ceil(n/2).
For 0 <= N < n put b = n-N-1, h = floor(n/2), H = max(0,h-b).
Let r be the largest index with triangular number at most b and let q
be the first positive nondivisor of n. Write g = max(r, floor(b/q)).
Put k = max(4,1+floor(2*b/(g+1))). The answer is h-b+g whenever
n >= b*max(54,3*k+24) (moving). For fixed b the excess over H has
least eventual period lcm(1,...,floor(sqrt(b/2))) (least_cycle,
cycle_sqrt). For instance b=18 gives period 6. This does not assert
periodicity of the exact maximum itself at fixed c.

Here is a shorter equivalent formula for ALL remaining inputs
(OMA.finite_formula, value, evaluate, recover). Use floor division
and truncated subtraction. Let L = g for 2*b < n, otherwise put
  L = max(N/q, min(N,tri(n-1)), N - n/((n-1)/N+1)),
where tri(s) is the triangular inverse and division by zero gives 0.
Take R = b if n < 54*b, and R = 2*b/((n/b-36)/3) otherwise. Then
  answer = H + L + sum over L < u <= R of the bit passes(n,b,u).
To form that bit, take a from u through R, choose a labels from
[1,min(b,N)] and omit a-u labels from (b,h]. Read the union of the
chosen and unomitted labels in increasing order, beginning with D={0}.
At label x, if n-x>N, 2*x>=n or x is already in D, replace D by
(D union (x+D)) intersect [0,n]. The bit is 1 if any such word ends
without n in D, and 0 otherwise. In particular no optimization over
the original family appears on the right. Probe.solve evaluates the
same number with stronger starting values and pruning.

At the opposite end, if N >= 2048*(32*q)^4 and n >= 642*q*N the
answer is the greater of floor(N/q)+q-2 and the largest length of an
initial interval in [1,N] with sum less than n. This treats the entire
transition in the upper range of Theorem 1.7 of Conlon, Fox and Pham.
Theorem Large.all_maximizers classifies both types, including ties.

For N < n <= 2*N the sharp ceiling is floor(N/2)+1. For odd n
with N < n <= 2*N+1 and N >= 12 the result is floor(N/2) plus one precisely
when n-N is 2 or 4. For smaller N also take the maximum with the initial
interval, then change the three values at N=11 and n=17,19,21 to 6.
At N=floor(n/2) the result for every odd n is the greater of floor(n/4)
and the largest length of an initial interval with sum less than n.
This gives zero search budget for every odd n and every real c >= 1/2.
There is a second triangular band for both parities (Half.dense_exact).

The formula uses the original three families of constructions in a
strengthened integer form. In a closed interval staircase all internal
points may be kept. The two boundaries are optimized independently at
targets gcd(n,k) and gcd(n,k+1). The residue staircase for any modulus
p coprime to n has one boundary of target gcd(n,p-1). Only the first
missing prime and k from 1 through 10 need the endpoint routine. Each
inner call uses result, an independent finite formula. There is no
recursion through best.

A single dynamic program also optimizes a whole chain of nested label
sets, using max and min in place of Boolean union and intersection.
Chain.all_levels handles arbitrary priorities. For the actual starting
value the priority is the label, optimizing all occupied final intervals.
This polynomial step is part of the starter charge.

For the remaining inputs the finite correction counts feasible levels
by a truncated sum recurrence on occupied complementary pairs. A sparse
bound limits the number of initial entries. A second recurrence splits
a conflict at its first omitted entry. The third procedure uses a cover
obtained by reducing dense sum equations to graphs, followed by greedy
deletions and a scan of short lists of missing labels. For large n/N,
a structural dichotomy gives a fourth search on short edits of initial
intervals and sets of multiples. Finite cost bounds select the procedure.
The final formula Probe.solve takes just n and N. It tests additions
of 1, 3, 7, ... to the starter, then bisects the last bracket. Each
level uses the cheaper available word or cover test. If a full level
would exceed the remaining credit, it stops first and uses best.
No retry is needed on the word and cover branches. The number of
adaptive level tests is at most 1+2 floor(log2(1+Delta)), where Delta
is the actual excess over the starter. The code does not use Delta.
The correctness theorem is Probe.solve_exact.

For a query of size m, Pack.seek tests a hereditary family on occupied
labels. After the chosen labels S are fixed, two remaining labels
clash when appending both fails replay. Greedily remove m-1 cliques
when m more labels are needed. A solution meets the residue, so route
it to its largest label in that residue. Pack.route_sum injects all
child bins into the parent bin. Pack.count bounds even the full tree
by (m+1)*choose(h,m) nodes for h available labels. Use this algorithm
inside the cover and on the whole label space unless the prefix quota
is cheaper. Probe.packed_bound includes retries and the full tree costs.

Theorem Probe.packed_subexponential bounds the setup and testing budget of
this same formula. Put d = min(N,n-N-1) when N < n. For each fixed k,
eventually the k-th power of the budget is at most 2^d simultaneously
for ALL inputs of parameter d, even with an arbitrary fixed polynomial
cost per unit. This includes the endpoint subproblems, whose total
trial count is at most (n+1)^2+3069. Theorem Probe.packed_saving
compares the quotes to the previous per-level budget at the cited PR.
These are combinatorial bounds on search, not measurements of time.
The same cover gives computable lower and upper bounds without testing
omission lists. Their width is o(n) uniformly over all cutoffs N
(Cover.enclose, Cover.enclosure_width). Arithmetic removal enters the
asymptotic estimates only. The algorithm needs no removal constant, optimum,
asymptotic main term or definition from the problem.

Background and attribution. The complementary-pair bound was discussed
by StijnC in the Erdős Problems forum. The exchange decoder and the
earlier word/block prices are due to asieke in PR #263649. See also
Conlon, Fox and Pham on subset sums, Mateo Matijasevick on irregularity
and Cinna Davis on the least nondivisor and odd targets. The three constructions and the arithmetic removal argument
come from the work of Zhong Zhuang, Shisheng Li, Haijiao Cai and Xicheng
Yang. The removal section adapts their DiscreteBridge.lean, Lemmas 1
through 5, to the checker pin. It is used for the complexity estimate.
All proofs here use only the import above. The separate build against
the team's original Lean project identifies this exact sequence with
the one in their asymptotic theorem.
-/

namespace Gap361
open Finset

def tri (b : ℕ) := (Nat.sqrt (8*b+1) - 1) / 2

lemma tri_small (b : ℕ) : tri b * (tri b + 1) ≤ 2*b := by
  let r := tri b
  let s := Nat.sqrt (8*b+1)
  have h : 2*r+1 ≤ s := by
    have hp : 1 ≤ Nat.sqrt (8*b+1) := Nat.le_sqrt.mpr (by omega)
    unfold r tri s
    omega
  have h' := (Nat.mul_le_mul h h).trans (Nat.sqrt_le _)
  change r*(r+1) ≤ 2*b
  nlinarith

lemma tri_large (b : ℕ) : 2*b < (tri b + 1)*(tri b + 2) := by
  let r := tri b
  have h : (Nat.sqrt (8*b+1)).succ ≤ 2*r + 3 := by
    unfold r tri
    omega
  have h' := lt_of_lt_of_le (Nat.lt_succ_sqrt _) (Nat.mul_le_mul h h)
  change 2*b < (r+1)*(r+2)
  nlinarith

lemma tri_le (b : ℕ) : tri b ≤ b := by
  have h := tri_small b
  by_contra! he
  nlinarith

lemma tri_sum (b : ℕ) : ∑ x ∈ Icc 1 (tri b), x ≤ b := by
  have he : insert 0 (Icc 1 (tri b)) = range (tri b + 1) := by
    ext x
    simp only [mem_insert,mem_Icc,mem_range]
    omega
  have h := sum_range_id_mul_two (tri b + 1)
  rw [← he,sum_insert (by simp),zero_add,Nat.add_sub_cancel, mul_comm (tri b + 1)] at h
  have := tri_small b
  omega

lemma tri_min (S : Finset ℕ) (hp : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card+1) ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    let a := S.max' hs
    have ha : a ∈ S := S.max'_mem hs
    have hk : S.card ≤ a := by
      have sub : S ⊆ Icc 1 a := fun x hx => mem_Icc.mpr ⟨hp x hx,le_max' _ x hx⟩
      simpa using card_le_card sub
    have ih' := ih (S.erase a) (erase_ssubset ha)
      (fun x hx => hp x (mem_of_mem_erase hx))
    have hc := card_erase_add_one ha
    have he : a + ∑ x ∈ S.erase a, x = ∑ x ∈ S, x := add_sum_erase S id ha
    rw [← he, ← hc]
    rw [← hc] at hk
    nlinarith

lemma card_tri {b : ℕ} {S : Finset ℕ} (hp : ∀ x ∈ S, 1 ≤ x) (hs : ∑ x ∈ S, x ≤ b) :
    S.card ≤ tri b := by
  by_contra! h
  have he := Nat.mul_le_mul (show tri b+1 ≤ S.card by omega)
    (show tri b+2 ≤ S.card+1 by omega)
  have ht := tri_min S hp
  have := tri_large b
  omega

/-- A logarithmic bound on the search for a missing divisor. -/
def qcap (n : ℕ) := 2*(Nat.log 2 n+3)

lemma odd_le_power (j : ℕ) : 2*(j+3)+1 ≤ 2^(j+3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+3 = (j+3)+1 by omega,pow_succ]
    omega

lemma miss_exists {n : ℕ} (hn : 0 < n) :
    ((Icc 1 (qcap n)).filter fun x => ¬x ∣ n).Nonempty := by
  by_contra h
  have hd : Nat.lcmUpto (qcap n) ∣ n := by
    rw [Nat.lcmUpto,Finset.lcm_dvd_iff]
    intro x hx
    change x ∣ n
    by_contra he
    exact h ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  have hle := (Chebyshev.two_pow_le_mul_lcmUpto (qcap n)).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hn hd))
  unfold qcap at hle
  rw [two_mul,pow_add] at hle
  have hl : n < 2^(Nat.log 2 n+3) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hu := odd_le_power (Nat.log 2 n)
  rw [two_mul] at hu
  exact not_le_of_gt (Nat.mul_lt_mul_of_le_of_lt hu hl (by omega)) hle

def q (n : ℕ) : ℕ :=
  if hn : 0 < n then ((Icc 1 (qcap n)).filter fun x => ¬x ∣ n).min' (miss_exists hn) else 1

lemma q_spec {n : ℕ} (hn : 0 < n) : 0 < q n ∧ ¬q n ∣ n := by
  rw [q,dif_pos hn]
  exact ⟨(mem_Icc.mp (mem_filter.mp (min'_mem _ (miss_exists hn))).1).1,
    (mem_filter.mp (min'_mem _ (miss_exists hn))).2⟩

lemma q_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (h : ¬d ∣ n) : q n ≤ d := by
  rw [q,dif_pos hn]
  by_cases h' : d ≤ qcap n
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,h'⟩,h⟩)
  · exact le_trans (mem_Icc.mp (mem_filter.mp (min'_mem _ (miss_exists hn))).1).2 (by omega)

lemma q_bound {n : ℕ} (hn : 0 < n) : q n ≤ qcap n := by
  rw [q,dif_pos hn]
  exact (mem_Icc.mp (mem_filter.mp (min'_mem _ (miss_exists hn))).1).2

def mults (d b : ℕ) := (Icc 1 b).filter (fun x => d ∣ x)

lemma mults_card {d b : ℕ} (hd : 0 < d) : (mults d b).card = b / d := by
  have h : mults d b = (Icc 1 (b/d)).image (· * d) := by
    ext x
    simp only [mults,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hx,he⟩,hm⟩
      have h' := Nat.div_mul_cancel hm
      refine ⟨x/d,⟨?_,Nat.div_le_div_right he⟩,h'⟩
      by_contra! ht
      rw [show x / d = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht), zero_mul] at h'
      omega
    · rintro ⟨a,⟨ha,ha'⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos ha hd,(Nat.le_div_iff_mul_le hd).mp ha'⟩,dvd_mul_left d a⟩
  rw [h,card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right hd h),Nat.card_Icc]
  exact Nat.add_sub_cancel _ _

end Gap361


namespace Gap361
open Finset
open scoped Pointwise

section Expansion
variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def spanF (B : Finset G) : Finset G := by
  classical
  exact univ.filter fun x => x ∈ AddSubgroup.closure (B : Set G)

lemma mem_span {B : Finset G} {x : G} :
    x ∈ spanF B ↔ x ∈ AddSubgroup.closure (B : Set G) := by
  classical
  simp [spanF]

lemma gen_span {B : Finset G} {x : G} (hx : x ∈ B) : x ∈ spanF B :=
  mem_span.mpr (AddSubgroup.subset_closure hx)

lemma ad_span {B : Finset G} {x y : G} (hx : x ∈ spanF B) (hy : y ∈ spanF B) :
    x + y ∈ spanF B :=
  mem_span.mpr (add_mem (mem_span.mp hx) (mem_span.mp hy))

lemma sub_span {B : Finset G} {x y : G} (hx : x ∈ spanF B) (hy : y ∈ spanF B) :
    x - y ∈ spanF B :=
  mem_span.mpr (sub_mem (mem_span.mp hx) (mem_span.mp hy))

variable [DecidableEq G]

lemma plus_span {B X : Finset G} (h : X ⊆ spanF B) : X + B ⊆ spanF B := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact ad_span (h hx) (gen_span hy)

lemma fixed_set {B X : Finset G} (hx : X.Nonempty)
    (hf : ∀ b ∈ B, X + {b} = X) (hs : X ⊆ spanF B) : spanF B ⊆ X := by
  have fix : ∀ g ∈ spanF B, X + {g} = X := by
    intro g hg
    replace hg := mem_span.mp hg
    induction hg using AddSubgroup.closure_induction with
    | mem x hx => exact hf x hx
    | zero => exact add_zero X
    | add x y _ _ h1 h2 =>
      rw [← singleton_add_singleton, ← add_assoc, h1, h2]
    | neg x _ h =>
      calc
        X + {-x} = X + {x} + {-x} := congrArg (fun s => s + {-x}) h.symm
        _ = X := by rw [add_assoc, singleton_add_singleton, add_neg_cancel]; exact add_zero X
  intro y hy
  obtain ⟨x,hx'⟩ := hx
  rw [← fix (y-x) (sub_span hy (hs hx'))]
  exact mem_add.mpr ⟨x,hx',_,mem_singleton_self _,by abel⟩

/-- The elementary atom bound. A proper nonempty sum inside the generated group
gains at least half as many elements as there are generators. -/
theorem expand {B X : Finset G} (hz : 0 ∈ B) (hx : X.Nonempty) (hs : X ⊆ spanF B)
    (hp : X + B ≠ spanF B) :
    2 * X.card + B.card ≤ 2 * (X + B).card := by
  classical
  let U := spanF B
  let F := U.powerset.filter fun Y => Y.Nonempty ∧ (Y+B).card < U.card
  let bd (Y : Finset G) := (Y+B).card - Y.card
  have grows (Y : Finset G) : Y.card ≤ (Y+B).card :=
    card_le_card fun x h => mem_add.mpr ⟨x,h,0,hz,add_zero x⟩
  have hX : X ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hs,hx,
    lt_of_not_ge (fun h => hp (eq_of_subset_of_card_le (plus_span hs) h))⟩
  obtain ⟨R,hR,hmin⟩ := exists_min_image F bd ⟨X,hX⟩
  obtain ⟨Y,hY,hsmall⟩ := exists_min_image (F.filter fun Y => bd Y = bd R) card
    ⟨R,mem_filter.mpr ⟨hR,rfl⟩⟩
  obtain ⟨hy,he⟩ := mem_filter.mp hY
  obtain ⟨hyu,hn,hl⟩ := mem_filter.mp hy
  have hyU : Y ⊆ U := mem_powerset.mp hyu
  have best (Z : Finset G) (hZ : Z ∈ F) : bd Y ≤ bd Z := he ▸ hmin Z hZ
  have tiny (Z : Finset G) (hZ : Z ∈ F) (h : bd Z ≤ bd Y) : Y.card ≤ Z.card :=
    hsmall Z (mem_filter.mpr ⟨hZ,(le_antisymm h (best Z hZ)).trans he⟩)
  have hne := card_pos.mpr hn
  have hsize : Y.card + (Y+B).card ≤ U.card := by
    let Z := -(U \ (Y+B))
    have hc : Z.card + (Y+B).card = U.card := by
      unfold Z
      rw [card_neg,card_sdiff_add_card_eq_card (plus_span hyU)]
    have hZ : Z ⊆ U := by
      intro x h
      exact mem_span.mpr (neg_mem_iff.mp (mem_span.mp (mem_sdiff.mp (mem_neg'.mp h)).1))
    have hdis : Disjoint (Z+B) (-Y) := by
      apply disjoint_left.mpr
      intro x hv hw
      obtain ⟨z,hz',b,hb,rfl⟩ := mem_add.mp hv
      exact (mem_sdiff.mp (mem_neg'.mp hz')).2
        (mem_add.mpr ⟨_,mem_neg'.mp hw,b,hb,by abel⟩)
    have htotal : (Z+B).card + Y.card ≤ U.card := by
      have hun : (Z+B) ∪ (-Y) ⊆ U := by
        apply union_subset (plus_span hZ)
        intro x h
        exact mem_span.mpr (neg_mem_iff.mp (mem_span.mp (hyU (mem_neg'.mp h))))
      simpa only [card_union_of_disjoint hdis,card_neg] using card_le_card hun
    have hle := tiny Z (mem_filter.mpr ⟨mem_powerset.mpr hZ,
      card_pos.mp (by omega),by omega⟩) (by unfold bd; omega)
    omega
  have moved : ∃ b ∈ B, Y + {b} ≠ Y := by
    by_contra! h
    have hcc : U.card ≤ Y.card := card_le_card (fixed_set hn h hyU)
    have := grows Y
    omega
  obtain ⟨b,hb,hneq⟩ := moved
  let T := Y + {b}
  have hT : T ⊆ Y+B := add_subset_add Subset.rfl (singleton_subset_iff.mpr hb)
  have hTC : T.card = Y.card := card_add_singleton _ _
  have hTB : (T+B).card = (Y+B).card := by
    unfold T
    rw [add_right_comm,card_add_singleton]
  have dis : Disjoint Y T := by
    by_contra h
    have hi : (Y ∩ T).Nonempty := by
      obtain ⟨x,ha,hb'⟩ := not_disjoint_iff.mp h
      exact ⟨x,mem_inter.mpr ⟨ha,hb'⟩⟩
    have hsub : (Y ∩ T)+B ⊆ (Y+B) ∩ (T+B) :=
      subset_inter (add_subset_add inter_subset_left Subset.rfl)
        (add_subset_add inter_subset_right Subset.rfl)
    have hc := card_le_card hsub
    have hiF : Y ∩ T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans hyU),
      hi,lt_of_le_of_lt (card_le_card (hsub.trans inter_subset_left)) hl⟩
    have hlt : bd Y < bd (Y ∩ T) := by
      by_contra! h'
      have eq := eq_of_subset_of_card_le inter_subset_left (tiny _ hiF h')
      exact hneq (eq_of_subset_of_card_le
        (show Y ⊆ T from eq ▸ inter_subset_right) hTC.le).symm
    have ha := card_union_add_card_inter Y T
    have hd := card_union_add_card_inter (Y+B) (T+B)
    have hu : (Y ∪ T) + B = (Y+B) ∪ (T+B) := union_add
    have hg := grows Y
    unfold bd at hlt
    have huf : Y ∪ T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hyU (hT.trans (plus_span hyU))), hn.mono subset_union_left,
      by rw [hu]; omega⟩
    have hh := best _ huf
    have ht := Nat.sub_add_cancel (grows (Y ∪ T))
    unfold bd at hh
    rw [hu] at hh ht
    have hv := Nat.sub_add_cancel (grows (Y ∩ T))
    have hg2 := Nat.sub_add_cancel hg
    omega
  have hdouble : Y.card + T.card ≤ (Y+B).card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (fun x h => mem_add.mpr ⟨x,h,0,hz,add_zero x⟩) hT)
  obtain ⟨y,hyy⟩ := hn
  have hB : B.card ≤ (Y+B).card := by
    rw [← card_singleton_add y B]
    exact card_le_card (add_subset_add (singleton_subset_iff.mpr hyy) Subset.rfl)
  have endbd := best _ hX
  unfold bd at endbd
  omega

end Expansion
end Gap361


namespace Gap361
open Finset
open scoped Pointwise

def gens (m : ℕ) (A : Finset ℕ) := A.image (fun x : ℕ => (x : ZMod m))

lemma interval_inj {l m x y : ℕ} (hx : l < x ∧ x ≤ l+m)
    (hy : l < y ∧ y ≤ l+m) (he : (x : ZMod m) = y) : x = y := by
  have h : ((x-(l+1) : ℕ) : ZMod m) = ((y-(l+1) : ℕ) : ZMod m) := by
    rw [Nat.cast_sub (show l+1 ≤ x by omega), Nat.cast_sub (show l+1 ≤ y by omega), he]
  have he' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
    (by omega) (by omega)
  omega

lemma gens_count {m : ℕ} {A : Finset ℕ} (ha : A ⊆ Icc 1 m) :
    (gens m A).card = A.card := by
  unfold gens
  apply card_image_of_injOn
  intro x hx y hy e
  apply interval_inj (l:=0) _ _ e
  · have := mem_Icc.mp (ha hx); omega
  · have := mem_Icc.mp (ha hy); omega

lemma gen_zero {m : ℕ} {A : Finset ℕ} (ha : m ∈ A) : (0 : ZMod m) ∈ gens m A :=
  mem_image.mpr ⟨m,ha,ZMod.natCast_self m⟩

lemma span_nat {m : ℕ} [NeZero m] {B : Finset (ZMod m)}
    {a : ℕ} (ha : (a : ZMod m) ∈ spanF B) (k : ℕ) : ((a*k : ℕ) : ZMod m) ∈ spanF B := by
  induction k with
  | zero => simpa using ((mem_span (B:=B) (x:=0)).mpr (zero_mem _))
  | succ k ih =>
    rw [Nat.mul_succ, Nat.cast_add]
    exact ad_span ih ha

lemma missing_divisor {m n b : ℕ} [NeZero m] {A : Finset ℕ}
    (ha : A ⊆ Icc 1 b) (h : (n : ZMod m) ∉ spanF (gens m A)) :
    ∃ d : ℕ, 0 < d ∧ ¬d ∣ n ∧ A ⊆ mults d b := by
  classical
  let B := gens m A
  let T := (Icc 1 m).filter fun x : ℕ => (x : ZMod m) ∈ spanF B
  have hm : 0 < m := NeZero.pos _
  have ht : T.Nonempty := by
    exact ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,le_rfl⟩,
      by rw [ZMod.natCast_self]; exact mem_span.mpr (zero_mem _)⟩⟩
  let d := T.min' ht
  have hd : d ∈ T := min'_mem _ ht
  obtain ⟨hdi,hds⟩ := mem_filter.mp hd
  obtain ⟨hdp,hdm⟩ := mem_Icc.mp hdi
  have div : ∀ x ∈ A, d ∣ x := by
    intro x hx
    have hs : (x : ZMod m) ∈ spanF B := gen_span (mem_image.mpr ⟨x,hx,rfl⟩)
    apply Nat.dvd_of_mod_eq_zero
    by_contra h
    have he := Nat.mod_lt x hdp
    have hx' : x % d ∈ T := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h,he.le.trans hdm⟩,?_⟩
      have add : ((x % d : ℕ) : ZMod m) + ((d * (x / d) : ℕ) : ZMod m) = x := by
        rw [← Nat.cast_add,Nat.mod_add_div]
      rw [eq_sub_of_add_eq add]
      exact sub_span hs (span_nat hds _)
    exact (not_le_of_gt he) (min'_le T _ hx')
  refine ⟨d,hdp,?_,fun x hx => mem_filter.mpr ⟨ha hx,div x hx⟩⟩
  rintro ⟨j,rfl⟩
  exact h (span_nat hds j)

end Gap361


namespace Gap361
open Finset
open scoped Pointwise

def Escapes (b : ℕ) (A W : Finset ℕ) :=
  ∃ T ⊆ A, b < ∑ t ∈ T, t ∧ (∃ x ∈ A, ∑ t ∈ T, t ≤ b+x) ∧ (∑ t ∈ T, t) ∉ W

lemma escape_large {b : ℕ} {A W : Finset ℕ} (hp : A ⊆ Icc 1 b)
    (hsize : tri b + W.card < A.card) : Escapes b A W := by
  let L := A.powerset.filter fun T => ∑ x ∈ T, x ≤ b
  have hL : L.Nonempty := ⟨∅,by simp [L]⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image L card hL
  obtain ⟨hsub,hs⟩ := mem_filter.mp ht
  have hta := mem_powerset.mp hsub
  have ht' := card_tri (fun x hx => (mem_Icc.mp (hp (hta hx))).1) hs
  by_contra hbad
  have hw : (A \ T).image (fun x => x + ∑ y ∈ T, y) ⊆ W := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxA,hxT⟩ := mem_sdiff.mp hx
    have hu := insert_subset hxA hta
    have high : b < ∑ y ∈ insert x T, y := by
      by_contra! h
      have := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hu,h⟩)
      rw [card_insert_of_notMem hxT] at this
      omega
    have low : ∑ y ∈ insert x T, y ≤ b+x := by
      rw [sum_insert hxT]
      omega
    rw [← sum_insert hxT (f := fun y : ℕ => y)]
    exact of_not_not fun he => hbad ⟨_,hu,high,⟨_,hxA,low⟩,he⟩
  have hh := card_le_card hw
  rw [card_image_of_injective _ (fun x y e => add_right_cancel e),
    card_sdiff_of_subset hta] at hh
  omega

structure Flow (b m p : ℕ) (A S W : Finset ℕ) : Prop where
  fewer : W.card < A.card
  small : A ⊆ Icc 1 m
  top : m ∈ A
  bound : m ≤ b
  start : b+m ≤ p → ∃ T ⊆ A, b < ∑ x ∈ T, x ∧ ∑ x ∈ T, x ≤ b+m ∧ (∑ x ∈ T, x) ∈ S
  step : ∀ x ∈ S, b < x → ∀ a ∈ A, x+a ≤ p → x+a ∈ S ∨ x+a ∈ W

namespace Flow

variable {b m p : ℕ} {A S W : Finset ℕ}

variable [NeZero m]

noncomputable def rows (m : ℕ) [NeZero m] (A S : Finset ℕ) (l : ℕ) : Finset ℕ := by
  classical
  exact (Ioc l (l+m)).filter fun x : ℕ => x ∈ S ∧ (x : ZMod m) ∈ spanF (gens m A)

noncomputable def layer (m : ℕ) [NeZero m] (A S : Finset ℕ) (l : ℕ) :=
  gens m (rows m A S l)

lemma mem_rows {x l : ℕ} :
    x ∈ rows m A S l ↔ (l < x ∧ x ≤ l+m) ∧ x ∈ S ∧ (x : ZMod m) ∈ spanF (gens m A) := by
  classical
  simp only [rows,mem_filter,mem_Ioc]

lemma mem_layer {l : ℕ} {g : ZMod m} :
    g ∈ layer m A S l ↔ ∃ x ∈ rows m A S l, (x : ZMod m) = g := mem_image

lemma within (m : ℕ) [NeZero m] (A S : Finset ℕ) (l : ℕ) :
    layer m A S l ⊆ spanF (gens m A) := by
  intro g h
  obtain ⟨x,hx,rfl⟩ := mem_layer.mp h
  exact (mem_rows.mp hx).2.2

lemma layer_start (F : Flow b m p A S W) (hl : b+m ≤ p) :
    (layer m A S b).Nonempty := by
  obtain ⟨T,hta,hgt,hle,hs⟩ := F.start hl
  have he : ((∑ x ∈ T, x : ℕ) : ZMod m) ∈ spanF (gens m A) := by
    rw [Nat.cast_sum]
    apply mem_span.mpr
    exact AddSubgroup.sum_mem _ fun x hx =>
      AddSubgroup.subset_closure (show (x : ZMod m) ∈ gens m A from mem_image.mpr ⟨x,hta hx,rfl⟩)
  exact ⟨_,mem_layer.mpr ⟨_,mem_rows.mpr ⟨⟨hgt,hle⟩,hs,he⟩,rfl⟩⟩

lemma next_nonempty (F : Flow b m p A S W) {l : ℕ} (hl : b ≤ l) (hp : l+m+m ≤ p)
    (h : (layer m A S l).Nonempty) : (layer m A S (l+m)).Nonempty := by
  have hr : (rows m A S l).Nonempty := by
    obtain ⟨g,hg⟩ := h
    obtain ⟨x,hx,_⟩ := mem_layer.mp hg
    exact ⟨x,hx⟩
  let x := (rows m A S l).max' hr
  have hx : x ∈ rows m A S l := max'_mem _ hr
  obtain ⟨hx',hxS,hxH⟩ := mem_rows.mp hx
  by_contra bad
  have hw : A.image (x + ·) ⊆ W := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have ha' := mem_Icc.mp (F.small ha)
    apply (F.step _ hxS (by omega) _ ha (by omega)).resolve_left
    intro hh
    have he : ((x+a : ℕ) : ZMod m) ∈ spanF (gens m A) := by
      rw [Nat.cast_add]
      exact ad_span hxH (gen_span (mem_image.mpr ⟨a,ha,rfl⟩))
    by_cases he' : x+a ≤ l+m
    · have hu : x+a ≤ x := le_max' _ _ (mem_rows.mpr ⟨⟨by omega,he'⟩,hh,he⟩)
      omega
    · exact bad ⟨_,mem_layer.mpr ⟨x+a,mem_rows.mpr ⟨by omega,hh,he⟩,rfl⟩⟩
  have hcard := card_le_card hw
  rw [card_image_of_injective _ (fun _ _ he => add_left_cancel he)] at hcard
  exact (not_le_of_gt F.fewer) hcard

end Flow
end Gap361


namespace Gap361.Flow
open Finset
open scoped Pointwise

variable {b m p : ℕ} {A S W : Finset ℕ} [NeZero m]

def faults (W : Finset ℕ) (l m : ℕ) := W ∩ Ioc l (l+m+m)

lemma step_cover (F : Flow b m p A S W) {l : ℕ} (hl : b ≤ l) (hp : l+m+m ≤ p) :
    layer m A S l + gens m A ⊆ layer m A S (l+m) ∪ gens m (faults W l m) := by
  intro g hg
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hg
  obtain ⟨x,hx,rfl⟩ := mem_layer.mp hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  obtain ⟨hx',hxS,hxH⟩ := mem_rows.mp hx
  have ha' := mem_Icc.mp (F.small ha)
  have he : ((x+a : ℕ) : ZMod m) ∈ spanF (gens m A) := by
    rw [Nat.cast_add]
    exact ad_span hxH (gen_span (mem_image.mpr ⟨a,ha,rfl⟩))
  rw [← Nat.cast_add]
  rcases F.step _ hxS (by omega) _ ha (by omega) with yes|no
  · by_cases h : x+a ≤ l+m
    · have hm : ((x+a+m : ℕ) : ZMod m) = ↑(x+a : ℕ) := by
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      rcases F.step _ yes (by omega) _ F.top (by omega) with ok|bad
      · exact mem_union_left _ (mem_layer.mpr ⟨x+a+m,mem_rows.mpr
          ⟨by omega,ok,hm.symm ▸ he⟩,hm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨x+a+m,
          mem_inter.mpr ⟨bad,mem_Ioc.mpr (by omega)⟩,hm⟩)
    · exact mem_union_left _ (mem_layer.mpr ⟨x+a,mem_rows.mpr ⟨by omega,yes,he⟩,rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨x+a,mem_inter.mpr
      ⟨no,mem_Ioc.mpr (by omega)⟩,rfl⟩)

lemma step_count (F : Flow b m p A S W) {l : ℕ} (hl : b ≤ l) (hp : l+m+m ≤ p) :
    (layer m A S l + gens m A).card ≤ (layer m A S (l+m)).card + (faults W l m).card := by
  have h := card_le_card (F.step_cover hl hp)
  exact h.trans ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le))

lemma stay_full (F : Flow b m p A S W) {l : ℕ} (hl : b ≤ l) (hp : l+m+m ≤ p)
    (hfull : layer m A S l + gens m A = spanF (gens m A)) :
    layer m A S (l+m) + gens m A = spanF (gens m A) := by
  have h := F.step_count hl hp
  rw [hfull] at h
  have ferr : (faults W l m).card < (gens m A).card := by
    rw [gens_count F.small]
    exact lt_of_le_of_lt (card_le_card inter_subset_left) F.fewer
  apply Subset.antisymm (plus_span (within _ _ _ _))
  intro g hg
  by_contra hbad
  let V := (gens m A).image (g - ·)
  have hV : V ⊆ spanF (gens m A) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact sub_span hg (gen_span ha)
  have hd : Disjoint V (layer m A S (l+m)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact hbad (mem_add.mpr ⟨_,hz',a,ha,sub_add_cancel _ _⟩)
  have hc := card_le_card (union_subset hV (within m A S (l+m)))
  rw [card_union_of_disjoint hd] at hc
  have he : V.card = (gens m A).card := card_image_of_injective _ (by
    intro x y hxy
    change g - x = g - y at hxy
    simpa using hxy)
  omega

def atBlock (b m i : ℕ) := b+i*m

lemma next_block (b m i : ℕ) : atBlock b m (i+1) = atBlock b m i + m := by
  unfold atBlock
  rw [Nat.succ_mul,add_assoc]

lemma after_start (b m i : ℕ) : b ≤ atBlock b m i := Nat.le_add_right _ _

lemma nonempty (F : Flow b m p A S W) (i : ℕ) (hp : atBlock b m i + m ≤ p) :
    (layer m A S (atBlock b m i)).Nonempty := by
  induction i with
  | zero => simpa [atBlock] using F.layer_start (by simpa [atBlock] using hp)
  | succ i ih =>
    rw [next_block] at hp ⊢
    exact F.next_nonempty (after_start _ _ _) hp (ih (by omega))

def spent (W : Finset ℕ) (l : ℕ) := (W ∩ Iic l).card

lemma spent_le (W : Finset ℕ) (l : ℕ) : spent W l ≤ W.card :=
  card_le_card inter_subset_left

lemma spent_next (W : Finset ℕ) (l m : ℕ) :
    spent W l + (faults W l m).card = spent W (l+m+m) := by
  have hd : Disjoint (W ∩ Iic l) (faults W l m) := by
    apply disjoint_left.mpr
    intro x h k
    exact not_lt_of_ge (mem_Iic.mp (mem_inter.mp h).2)
      (mem_Ioc.mp (mem_inter.mp k).2).1
  have he : W ∩ Iic l ∪ faults W l m = W ∩ Iic (l+m+m) := by
    ext x
    simp only [faults,mem_union,mem_inter,mem_Iic,mem_Ioc]
    by_cases h : x ∈ W
    · simp only [h,true_and]
      omega
    · simp [h]
  unfold spent
  rw [← card_union_of_disjoint hd,he]

lemma accumulate (F : Flow b m p A S W) (i : ℕ) (hp : atBlock b m i + m ≤ p)
    (ht : layer m A S (atBlock b m i) + gens m A ≠ spanF (gens m A)) :
    i*A.card ≤ 2*(layer m A S (atBlock b m i)).card +
      2*(spent W (atBlock b m i) + spent W (atBlock b m i+m)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [next_block] at hp ht ⊢
    have hl := after_start b m i
    have hp' : atBlock b m i + m ≤ p := by omega
    have hbad := mt (F.stay_full hl hp) ht
    have hi := ih hp' hbad
    have hg := expand (gen_zero F.top) (F.nonempty i hp') (within _ _ _ _) hbad
    rw [gens_count F.small] at hg
    have hs := F.step_count hl hp
    have hw := spent_next W (atBlock b m i) m
    rw [Nat.succ_mul]
    omega

lemma full (F : Flow b m p A S W) (i : ℕ) (hp : atBlock b m i + m ≤ p)
    (hi : 2*m + 4*W.card < i*A.card) :
    layer m A S (atBlock b m i) + gens m A = spanF (gens m A) := by
  by_contra h
  have hh := F.accumulate i hp h
  have hu := card_le_univ (layer m A S (atBlock b m i))
  rw [ZMod.card] at hu
  have := spent_le W (atBlock b m i)
  have := spent_le W (atBlock b m i+m)
  omega

end Gap361.Flow


namespace Gap361

def gain (n b : ℕ) := max (tri b) (b/q n)
def depth (b u : ℕ) := max 4 (2*b/u+1)
def steps (n b : ℕ) := depth b (gain n b+1)

lemma depth_bound {b u m a w : ℕ} (hu : 0 < u) (hg : u + w ≤ a) (hm : m ≤ b) :
    2*m + 4*w < depth b u * a := by
  have h : 2*b < depth b u * u :=
    lt_of_not_ge fun he =>
      not_le_of_gt (show 2*b/u < depth b u by unfold depth; omega)
        ((Nat.le_div_iff_mul_le hu).mpr he)
  have hw := Nat.mul_le_mul_right w (show 4 ≤ depth b u from le_max_left _ _)
  have ha := Nat.mul_le_mul_left (depth b u) hg
  rw [Nat.mul_add _ _ w] at ha
  omega

lemma steps_q {n : ℕ} (hn : 0 < n) (b : ℕ) : steps n b ≤ 2*q n := by
  have hq := q_spec hn
  have h2 : 2 ≤ q n := by
    by_contra! h
    exact hq.2 (by rw [show q n = 1 by omega]; exact one_dvd _)
  have he : b < (gain n b + 1) * q n :=
    lt_of_not_ge fun h => not_le_of_gt
      (show b / q n < gain n b + 1 by unfold gain; omega)
      ((Nat.le_div_iff_mul_le hq.1).mpr h)
  apply max_le (by omega)
  have hm : 2*b < 2*q n * (gain n b+1) := by nlinarith
  exact lt_of_not_ge fun h =>
    not_le_of_gt hm ((Nat.le_div_iff_mul_le (by omega)).mp h)

lemma steps_tri (n b : ℕ) : steps n b ≤ max 4 (tri b + 2) := by
  unfold steps depth
  apply max_le_max_left
  have h : 2*b < (tri b+2)*(gain n b+1) := by
    have := tri_large b
    have hg : tri b ≤ gain n b := le_max_left _ _
    nlinarith
  exact lt_of_not_ge fun he =>
    not_le_of_gt h ((Nat.le_div_iff_mul_le (by omega)).mp he)

namespace Flow
open Finset
open scoped Pointwise

variable {b m p k : ℕ} {A S W : Finset ℕ} [NeZero m]

lemma late (F : Flow b m p A S W) (hg : 2*m + 4*W.card < k*A.card) {y : ℕ}
    (hy : b + k * m + m < y) (hp : y + m ≤ p)
    (hyH : (y : ZMod m) ∈ spanF (gens m A)) :
    y ∈ S ∨ y ∈ W ∨ y-m ∈ W := by
  have hm : 0 < m := NeZero.pos _
  let i := (y-b-m-1)/m
  have hi : k ≤ i := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hlo : atBlock b m i + m < y := by
    have hd : i*m ≤ y-b-m-1 := Nat.div_mul_le_self _ _
    unfold atBlock
    omega
  have hhi : y ≤ atBlock b m i + m + m := by
    have hd : y-b-m-1 < (i+1)*m := lt_of_not_ge fun h =>
      not_le_of_gt (Nat.lt_succ_self i) ((Nat.le_div_iff_mul_le hm).mpr h)
    rw [Nat.succ_mul] at hd
    unfold atBlock
    omega
  have fulli := F.full i (by omega)
    (hg.trans_le (Nat.mul_le_mul_right _ hi))
  have hc := F.step_cover (after_start b m i) (by omega)
  rw [fulli] at hc
  rcases mem_union.mp (hc hyH) with h|h
  · obtain ⟨z,hz,hcast⟩ := mem_layer.mp h
    obtain ⟨hz',hzS,_⟩ := mem_rows.mp hz
    have := interval_inj hz' ⟨hlo,hhi⟩ hcast
    exact .inl (this ▸ hzS)
  · obtain ⟨z,hz,hcast⟩ := mem_image.mp h
    obtain ⟨hzW,hz'⟩ := mem_inter.mp hz
    have hh := mem_Ioc.mp hz'
    by_cases hle : z ≤ atBlock b m i + m
    · have eq : ((z+m : ℕ) : ZMod m) = y := by rw [Nat.cast_add,ZMod.natCast_self,add_zero,hcast]
      have := interval_inj (l:=atBlock b m i+m) (by omega) ⟨hlo,hhi⟩ eq
      exact .inr (.inr (by rwa [show y-m = z by omega]))
    · have := interval_inj (l:=atBlock b m i+m) (by omega) ⟨hlo,hhi⟩ hcast
      exact .inr (.inl (this ▸ hzW))

end Flow
end Gap361


namespace Gap361

def cost (b k : ℕ) := max 54 (3*k+24) * b
def threshold (n b : ℕ) := cost b (steps n b)

namespace Flow
open Finset
open scoped Pointwise

variable {b m n k : ℕ} {A S W : Finset ℕ}

lemma escape {E : ℕ → ℕ → Prop} (hw : W.card < A.card)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ u, E a u → E a' u → a = a') :
    ∃ a ∈ A, ∀ u ∈ W, ¬ E a u := by
  classical
  by_contra! hb
  choose! f hf hm using hb
  have hh := card_le_card_of_injOn f (s:=A) (t:=W) (fun _ ha => hf _ ha)
    (fun x hx y hy he => h x hx y hy _ (hm x hx) (by rw [he]; exact hm y hy))
  omega

lemma anchor (hm : 0 < m) (hmb : m ≤ b) (h : cost b k ≤ n) :
    ∃ t : ℕ, m ∣ t ∧ 3*t ≤ n ∧ n < 3*t+3*m ∧ 18*m ≤ t ∧
      b + k*m + 6*m ≤ t := by
  let t := n/(3*m)*m
  have hp : 0 < 3*m := by omega
  have he : 3*t = n/(3*m)*(3*m) := by unfold t; ring
  have hm' : 18 ≤ n/(3*m) := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have ht := (Nat.mul_le_mul_right b (le_max_left 54 (3*k+24))).trans h
    omega
  refine ⟨t,dvd_mul_left _ _,he.trans_le (Nat.div_mul_le_self _ _),?_,
    Nat.mul_le_mul_right m hm',?_⟩
  · have hh : n < (n/(3*m)+1)*(3*m) :=
      lt_of_not_ge fun H => not_le_of_gt (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hp).mpr H)
    rw [Nat.succ_mul] at hh
    omega
  · have ht := (Nat.mul_le_mul_right b (le_max_right 54 (3*k+24))).trans h
    have hh : n < (n/(3*m)+1)*(3*m) :=
      lt_of_not_ge fun H => not_le_of_gt (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hp).mpr H)
    rw [Nat.succ_mul] at hh
    have hu := Nat.mul_le_mul_left (k) hmb
    nlinarith

lemma triple [NeZero m] (F : Flow b m ((n-1)/2) A S W)
    (hnH : (n : ZMod m) ∈ spanF (gens m A)) (hg : 2*m + 4*W.card < k*A.card) (h : cost b k ≤ n) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ x+y+z = n := by
  have hm : 0 < m := NeZero.pos _
  obtain ⟨t,htd,htl,htu,htm,htb⟩ := anchor hm F.bound h
  have ht0 : (t : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr htd
  have shift : ∀ (d : ℕ), m ∣ d → ∀ a ∈ A, ((d+a : ℕ) : ZMod m) ∈ spanF (gens m A) := by
    intro d hd a ha
    rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add]
    exact gen_span (mem_image.mpr ⟨a,ha,rfl⟩)
  obtain ⟨a,ha,hwa⟩ := escape
    (E:=fun j u => u = (t-5*m+j) ∨ u = (t-5*m+j)-m) F.fewer (by
      intro j hj k hk u h1 h2
      have := mem_Icc.mp (F.small hj)
      have := mem_Icc.mp (F.small hk)
      omega)
  let x := t-5*m+a
  have ha' := mem_Icc.mp (F.small ha)
  have hx : t-5*m < x ∧ x ≤ t-4*m := by unfold x; omega
  have hxH := shift _ (Nat.dvd_sub htd (dvd_mul_left m 5)) a ha
  have hxS : x ∈ S := by
    rcases F.late hg (y:=x) (by omega) (by omega) hxH with ok|h1|h2
    · exact ok
    · exact False.elim (hwa x h1 (.inl rfl))
    · exact False.elim (hwa (x-m) h2 (.inr rfl))
  obtain ⟨c,hc,hwc⟩ := escape (E:=fun j u =>
      u = t+j ∨ u = (t+j)-m ∨ u = n-(x+(t+j)) ∨ u = n-(x+(t+j))-m) F.fewer (by
    intro j hj k hk u h1 h2
    have := mem_Icc.mp (F.small hj)
    have := mem_Icc.mp (F.small hk)
    omega)
  let y := t+c
  let z := n-(x+y)
  have hc' := mem_Icc.mp (F.small hc)
  have hy : t < y ∧ y ≤ t+m := by unfold y; omega
  have hz : t+3*m ≤ z ∧ z < t+8*m ∧ x+y+z = n := by unfold z; omega
  have hyH := shift t htd c hc
  have hyS : y ∈ S := by
    rcases F.late hg (y:=y) (by omega) (by omega) hyH with ok|h1|h2
    · exact ok
    · exact False.elim (hwc y h1 (.inl rfl))
    · exact False.elim (hwc (y-m) h2 (.inr (.inl rfl)))
  have hzH : (z : ZMod m) ∈ spanF (gens m A) := by
    unfold z
    rw [Nat.cast_sub (show x+y ≤ n by omega), Nat.cast_add]
    exact sub_span hnH (ad_span hxH hyH)
  have hzS : z ∈ S := by
    rcases F.late hg (y:=z) (by omega) (by omega) hzH with ok|h1|h2
    · exact ok
    · exact False.elim (hwc z h1 (.inr (.inr (.inl rfl))))
    · exact False.elim (hwc (z-m) h2 (.inr (.inr (.inr rfl))))
  exact ⟨x,hxS,y,hyS,z,hzS,by omega⟩

end Flow
end Gap361


namespace Gap361
open Finset

abbrev Good (n : ℕ) (S : Finset ℕ) := Erdos361.AvoidsSubsetSum n S
abbrev F (n N : ℕ) := Erdos361.maxSubsetSumAvoidingCard N n

lemma mono_good {n : ℕ} {S A : Finset ℕ} (hg : Good n S) (h : A ⊆ S) : Good n A :=
  fun T ht => hg T (mem_powerset.mpr ((mem_powerset.mp ht).trans h))

lemma attained {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ S ⊆ Icc 1 N, Good n S ∧ S.card = F n N := by
  let T := (Icc 1 N).powerset.filter (Erdos361.AvoidsSubsetSum n)
  have h : T.Nonempty := ⟨∅,by simp [T,Erdos361.AvoidsSubsetSum, hn.ne']⟩
  obtain ⟨S,hs,he⟩ := exists_mem_eq_sup T h card
  obtain ⟨hS,hg⟩ := mem_filter.mp hs
  exact ⟨S,mem_powerset.mp hS,hg,he.symm⟩

lemma feasible {n N : ℕ} {S : Finset ℕ} (h : S ⊆ Icc 1 N) (hg : Good n S) :
    S.card ≤ F n N :=
  le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr h,hg⟩)

lemma not_single {n x : ℕ} {S : Finset ℕ} (hg : Good n S) (hx : x ∈ S) : n ≠ x := by
  simpa using hg {x} (mem_powerset.mpr (singleton_subset_iff.mpr hx))

lemma not_pair {n x y : ℕ} {S : Finset ℕ} (hg : Good n S)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : n ≠ x+y := by
  simpa [hne] using hg {x,y} (mem_powerset.mpr
    (insert_subset hx (singleton_subset_iff.mpr hy)))

lemma not_triple {n x y z : ℕ} {S : Finset ℕ} (hg : Good n S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hl : x < y) (hl' : y < z) :
    n ≠ x+y+z := by
  simpa [hl.ne,hl'.ne,(hl.trans hl').ne,add_assoc] using hg {x,y,z} (mem_powerset.mpr
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))))

def label (n x : ℕ) := min x (n-x)
def holes (n b : ℕ) (S : Finset ℕ) :=
  (Ioc b (n/2)).filter fun x => x ∉ S ∧ n-x ∉ S

lemma label_inj {n : ℕ} {S : Finset ℕ} (hg : Good n S) (hs : S ⊆ Icc 1 (n-1)) :
    Set.InjOn (label n) ↑S := by
  intro x hx y hy he
  have := mem_Icc.mp (hs hx)
  have := mem_Icc.mp (hs hy)
  by_contra h
  have := not_pair hg hx hy h
  unfold label at he
  omega

lemma capacity {n b : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 (n-b-1)) (hg : Good n S) :
    S.card + (holes n b S).card ≤ (S ∩ Icc 1 b).card + (n/2-b) := by
  let T := S \ Icc 1 b
  have hT : T ⊆ S := sdiff_subset
  have h' : S ⊆ Icc 1 (n-1) := hs.trans (Icc_subset_Icc le_rfl (by omega))
  have hL : T.image (label n) ⊆ Ioc b (n/2) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxs,hxb⟩ := mem_sdiff.mp hx
    have := mem_Icc.mp (hs hxs)
    rw [mem_Icc] at hxb
    rw [mem_Ioc]
    unfold label
    omega
  have hd : Disjoint (T.image (label n)) (holes n b S) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hx' := hT hx
    have := mem_Icc.mp (h' hx')
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hw
    by_cases he : x ≤ n-x
    · exact h1 (by rwa [label,min_eq_left he])
    · exact h2 (by rwa [show n-label n x = x by unfold label; omega])
  have hh := card_le_card (union_subset hL (show holes n b S ⊆ Ioc b (n/2) from filter_subset _ _))
  rw [card_union_of_disjoint hd,card_image_of_injOn (label_inj (mono_good hg hT)
    (hT.trans h')), Nat.card_Ioc] at hh
  have hc : T.card + (S ∩ Icc 1 b).card = S.card := card_sdiff_add_card_inter _ _
  omega

lemma sum_or_hole {n b : ℕ} {S T : Finset ℕ} (hg : Good n S) (ht : T ⊆ S)
    (hl : b < ∑ x ∈ T, x) (hu : ∑ x ∈ T, x ≤ (n-1)/2) :
    (∑ x ∈ T, x) ∈ S ∨ (∑ x ∈ T, x) ∈ holes n b S := by
  let y := ∑ x ∈ T, x
  by_cases h : y ∈ S
  · exact .inl h
  right
  apply mem_filter.mpr
  refine ⟨mem_Ioc.mpr ⟨hl,by omega⟩,h,?_⟩
  intro hb
  have hnt : n-y ∉ T := by
    intro hy
    have hle : n-y ≤ ∑ x ∈ T, x :=
      single_le_sum (f:=id) (by intros; exact Nat.zero_le _) hy
    unfold y at hle
    omega
  apply hg (insert (n-y) T) (mem_powerset.mpr (insert_subset hb ht))
  rw [sum_insert hnt]
  unfold y
  omega

/-- Any unblocked crossing of the initial cutoff forces a divisor
obstruction if there are sufficiently few empty pairs. -/
theorem force_from_escape {n b k : ℕ} {S : Finset ℕ}
    (hg : Good n S) (ht : cost b k ≤ n)
    (hu : (holes n b S).card < (S ∩ Icc 1 b).card)
    (he : Escapes b (S ∩ Icc 1 b) (holes n b S))
    (hb : 2*b + 4*(holes n b S).card < k * (S ∩ Icc 1 b).card) :
    ∃ d : ℕ, 0 < d ∧ ¬d ∣ n ∧ S ∩ Icc 1 b ⊆ mults d b := by
  let A := S ∩ Icc 1 b
  let W := holes n b S
  have hbig : W.card < A.card := hu
  have hne : A.Nonempty := card_pos.mp (by omega)
  let m := A.max' hne
  have hm : m ∈ A := max'_mem _ hne
  have hr := mem_Icc.mp (mem_inter.mp hm).2
  have : NeZero m := ⟨by omega⟩
  have flow : Flow b m ((n-1)/2) A S W := by
    refine ⟨hbig,?_,hm,hr.2,?_,?_⟩
    · exact fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (mem_inter.mp hx).2).1,le_max' _ _ hx⟩
    · intro hl
      obtain ⟨T,hT,hlo,⟨x,hx,hhi⟩,hw⟩ := he
      have hx' : x ≤ m := le_max' _ x hx
      exact ⟨T,hT,hlo,by omega,(sum_or_hole hg
        (hT.trans inter_subset_left) hlo (by omega)).resolve_right hw⟩
    · intro x hx hb a ha hu
      have ha' := (mem_inter.mp ha).1
      have hle := (mem_Icc.mp (mem_inter.mp ha).2).2
      have hj : (∑ t ∈ ({x,a} : Finset ℕ), t) = x+a := by
        simp [show x ≠ a by omega]
      rw [← hj] at hu ⊢
      exact sum_or_hole hg (insert_subset hx (singleton_subset_iff.mpr ha')) (by omega) hu
  have htgt : (n : ZMod m) ∉ spanF (gens m A) := by
    intro h
    obtain ⟨x,hx,y,hy,z,hz,h1,h2,h3⟩ := flow.triple h
      (k:=k) (by change 2*b + 4*W.card < k*A.card at hb; omega) ht
    exact not_triple hg hx hy hz h1 h2 h3.symm
  exact missing_divisor inter_subset_right htgt

/-- An economical set of empty pairs forces the initial segment into
a subgroup missing the target. The depth is allowed to depend on its size. -/
theorem force_divisor {n b k : ℕ} {S : Finset ℕ}
    (hg : Good n S) (ht : cost b k ≤ n)
    (hu : tri b + (holes n b S).card < (S ∩ Icc 1 b).card)
    (hb : 2*b + 4*(holes n b S).card < k * (S ∩ Icc 1 b).card) :
    ∃ d : ℕ, 0 < d ∧ ¬d ∣ n ∧ S ∩ Icc 1 b ⊆ mults d b := by
  exact force_from_escape hg ht (by omega) (escape_large inter_subset_right hu) hb

/-- Any surplus above the triangular construction concentrates on a
single divisor missing the target, once the displayed threshold is met. -/
theorem concentration {n b u : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 1 (n-b-1)) (hg : Good n S) (ht : cost b (depth b u) ≤ n)
    (hu : tri b < u) (he : n/2-b + u ≤ S.card) :
    ∃ d : ℕ, 0 < d ∧ ¬d ∣ n ∧ S ∩ Icc 1 b ⊆ mults d b ∧
      u + (holes n b S).card ≤ (S ∩ Icc 1 b).card := by
  let A := S ∩ Icc 1 b
  let W := holes n b S
  have hh : S.card + W.card ≤ A.card + (n/2-b) := capacity hs hg
  have hbig : u + W.card ≤ A.card := by omega
  obtain ⟨d,hd,hdn,hsub⟩ := force_divisor hg ht (by change tri b + W.card < A.card; omega)
    (depth_bound (by omega) hbig le_rfl)
  exact ⟨d,hd,hdn,hsub,hbig⟩

lemma upper {n b : ℕ} (hn : 0 < n) (ht : threshold n b ≤ n) :
    F n (n-b-1) ≤ n/2-b + gain n b := by
  obtain ⟨S,hs,hg,he⟩ := attained hn (n-b-1)
  by_contra! h
  obtain ⟨d,hd,hdn,hsub,hbig⟩ := concentration (u:=gain n b+1) hs hg ht
    (by unfold gain; omega) (by omega)
  have hle := card_le_card hsub
  rw [mults_card hd] at hle
  have hl : b / d ≤ b / q n := Nat.div_le_div_left (q_le hn hd hdn) (q_spec hn).1
  unfold gain at hbig
  omega

end Gap361


namespace Gap361
open Finset

/-- At most one upper element may be used. -/
lemma extend {n : ℕ} {A Y : Finset ℕ} (hg : Good n A)
    (hy : ∀ x ∈ Y, n ≤ 2*x)
    (hb : ∀ x ∈ Y, ∀ T ⊆ A, x + ∑ t ∈ T, t ≠ n) :
    Good n (A ∪ Y) := by
  intro B hB e
  have hs := mem_powerset.mp hB
  by_cases h : B ⊆ A
  · exact hg B (mem_powerset.mpr h) e
  obtain ⟨x,hx,ho⟩ := not_subset.mp h
  have hxy := (mem_union.mp (hs hx)).resolve_left ho
  have hx' := hy x hxy
  have he : x + ∑ y ∈ B.erase x, y = n := (add_sum_erase B id hx).trans e.symm
  apply hb _ hxy _ _ he
  intro z hz
  by_contra hn
  obtain ⟨hne,hz'⟩ := mem_erase.mp hz
  have hzy := hy z ((mem_union.mp (hs hz')).resolve_left hn)
  have hle : z ≤ ∑ y ∈ B.erase x, y := single_le_sum (f:=id) (by intros; exact Nat.zero_le _) hz
  omega

theorem intervals {n b : ℕ} (ha : 2*b < n) :
    n/2-b + tri b ≤ F n (n-b-1) := by
  let A := Icc 1 (tri b)
  let Y := Icc (n-n/2) (n-b-1)
  have ht := tri_le b
  have hA : ∀ T ⊆ A, ∑ t ∈ T, t ≤ b :=
    fun T hs => (sum_le_sum_of_subset hs).trans (tri_sum b)
  have hg : Good n A := by
    intro T hT
    have := hA T (mem_powerset.mp hT)
    omega
  have h : Good n (A ∪ Y) := by
    apply extend hg
    · intro x hx
      have := mem_Icc.mp hx
      omega
    · intro x hx T hs
      have := mem_Icc.mp hx
      have := hA T hs
      omega
  have sub : A ∪ Y ⊆ Icc 1 (n-b-1) :=
    union_subset (Icc_subset_Icc le_rfl (by omega)) (Icc_subset_Icc (by omega) le_rfl)
  have hd : Disjoint A Y := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    omega
  have hh := feasible sub h
  rw [card_union_of_disjoint hd] at hh
  unfold A Y at hh
  rw [Nat.card_Icc,Nat.card_Icc] at hh
  omega

def orient (n d x : ℕ) := if d ∣ x then x else n-x

lemma orient_label {n d x : ℕ} (h : x ≤ n/2) : label n (orient n d x) = x := by
  unfold orient label
  split <;> omega

lemma orient_inj {n d b : ℕ} : Set.InjOn (orient n d) ↑(Ioc b (n/2)) := by
  intro x hx y hy he
  exact (orient_label (d:=d) (mem_Ioc.mp hx).2).symm.trans
    ((congrArg (label n) he).trans (orient_label (mem_Ioc.mp hy).2))

lemma mult_sum {d k : ℕ} {T : Finset ℕ} (ht : T ⊆ mults d k) :
    d ∣ ∑ x ∈ T, x := dvd_sum fun _ h => (mem_filter.mp (ht h)).2

theorem modular_witness {n b d : ℕ} (ha : 2*b < n) (hd : 0 < d) (hmiss : ¬d ∣ n) :
    ∃ S ⊆ Icc 1 (n-b-1), Good n S ∧ S ∩ Icc 1 b = mults d b ∧ S.card = n/2-b + b/d := by
  let A := mults d (n/2)
  let Y := (Icc (n-n/2) (n-b-1)).filter fun y => ¬d ∣ n-y
  have hg : Good n A := by
    intro T hT e
    exact hmiss (e.symm ▸ mult_sum (mem_powerset.mp hT))
  have h : Good n (A ∪ Y) := by
    apply extend hg
    · intro x hx
      have := mem_Icc.mp (mem_filter.mp hx).1
      omega
    · intro x hx T hs e
      apply (mem_filter.mp hx).2
      rw [← show ∑ t ∈ T, t = n-x by omega]
      exact mult_sum hs
  let U := (Ioc b (n/2)).image (orient n d)
  have sub : U ∪ mults d b ⊆ A ∪ Y := by
    apply union_subset
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hx
      unfold orient
      split
      next hx' => exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h2⟩,hx'⟩)
      next hx' => exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr (by omega),
        by rwa [show n-(n-x) = x by omega]⟩)
    · intro x hx
      obtain ⟨hl,hd'⟩ := mem_filter.mp hx
      have := mem_Icc.mp hl
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hd'⟩)
  have ht : A ∪ Y ⊆ Icc 1 (n-b-1) :=
    union_subset ((filter_subset _ _).trans (Icc_subset_Icc le_rfl (by omega)))
      ((filter_subset _ _).trans (Icc_subset_Icc (by omega) le_rfl))
  have hdj : Disjoint U (mults d b) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have := mem_Ioc.mp hx
    have hv := mem_Icc.mp (mem_filter.mp hw).1
    unfold orient at hv
    split at hv <;> omega
  refine ⟨_,sub.trans ht,mono_good h sub,?_,?_⟩
  · apply Subset.antisymm
    · intro z hz
      obtain ⟨hh,hl⟩ := mem_inter.mp hz
      rcases mem_union.mp hh with hu|ha
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        have := mem_Ioc.mp hx
        have hv := mem_Icc.mp hl
        unfold orient at hv
        split at hv <;> omega
      · exact ha
    · exact fun z hz => mem_inter.mpr ⟨mem_union_right _ hz,(mem_filter.mp hz).1⟩
  · rw [card_union_of_disjoint hdj,mults_card hd]
    unfold U
    rw [card_image_of_injOn orient_inj,Nat.card_Ioc]

theorem modular {n b d : ℕ} (ha : 2*b < n) (hd : 0 < d) (hmiss : ¬d ∣ n) :
    n/2-b + b/d ≤ F n (n-b-1) := by
  obtain ⟨S,hs,hg,_,hc⟩ := modular_witness ha hd hmiss
  exact hc.symm.trans_le (feasible hs hg)

theorem moving {n b : ℕ} (hn : 0 < n) (ht : threshold n b ≤ n) :
    F n (n-b-1) = n/2-b + max (tri b) (b/q n) := by
  have h : 54*b ≤ n := (Nat.mul_le_mul_right b (le_max_left _ _)).trans ht
  have ha : 2*b < n := by omega
  apply le_antisymm (upper hn ht)
  rw [gain,add_max]
  exact max_le (intervals ha) (modular ha (q_spec hn).1 (q_spec hn).2)

end Gap361


namespace Gap361
open Finset

def scale (n b : ℕ) := (n/b-36)/3
def radius (n b : ℕ) := if 54*b ≤ n then 2*b/scale n b else b

lemma scale_lower {n b : ℕ} (hb : 0 < b) (hn : 54*b ≤ n) :
    6 ≤ scale n b := by
  have := (Nat.le_div_iff_mul_le hb).mpr hn
  unfold scale
  omega

lemma scale_cost {n b : ℕ} (hb : 0 < b) (hn : 54*b ≤ n) :
    cost b (scale n b+4) ≤ n := by
  apply (Nat.le_div_iff_mul_le hb).mp
  have := (Nat.le_div_iff_mul_le hb).mpr hn
  unfold scale
  omega

lemma radius_le (n b : ℕ) : radius n b ≤ b := by
  by_cases hb : b = 0
  · simp [hb,radius]
  rw [radius]
  split
  next hn =>
    have h := scale_lower (by omega) hn
    have he : 2*b/scale n b ≤ 2*b/2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  · exact le_rfl

lemma radius_cost (n b : ℕ) : radius n b * n ≤ 54*b*b := by
  by_cases hb : b = 0
  · simp [hb,radius]
  rw [radius]
  split
  next hn =>
    have hh := scale_lower (by omega) hn
    have he : n/b+1 ≤ 10*scale n b := by unfold scale at *; omega
    have hl : n ≤ 10*scale n b*b := by
      have := Nat.lt_mul_div_succ n (show 0 < b by omega)
      nlinarith
    calc
      _ ≤ (2*b/scale n b)*(10*scale n b*b) := Nat.mul_le_mul_left _ hl
      _ = 10*(2*b/scale n b*scale n b)*b := by ring
      _ ≤ 10*(2*b)*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 10 (Nat.div_mul_le_self _ _))
      _ ≤ _ := by nlinarith
  next hn => nlinarith

theorem sparse {n b : ℕ} {S : Finset ℕ} (hn : 0 < n) (hs : S ⊆ Icc 1 (n-b-1))
    (hg : Good n S) (he : n/2-b + gain n b < S.card) :
    (S ∩ Icc 1 b).card ≤ radius n b := by
  have hl := card_le_card (show S ∩ Icc 1 b ⊆ Icc 1 b from inter_subset_right)
  rw [Nat.card_Icc] at hl
  have hh := capacity hs hg
  unfold gain at he
  rw [radius]
  split
  next ht =>
    have hb : 0 < b := by omega
    have hd := scale_lower hb ht
    by_contra! hc
    have hw := (Nat.div_lt_iff_lt_mul (by omega)).mp hc
    obtain ⟨d,h1,h2,hsub⟩ := force_divisor hg (scale_cost hb ht) (by omega)
      (by have : (holes n b S).card < (S ∩ Icc 1 b).card := (by omega); rw [add_mul]; nlinarith)
    have hle := card_le_card hsub
    rw [mults_card h1] at hle
    have hq : b/d ≤ b/q n := Nat.div_le_div_left (q_le hn h1 h2) (q_spec hn).1
    omega
  · omega

theorem gain_lower {n b : ℕ} (ha : 2*b < n) :
    n/2-b + gain n b ≤ F n (n-b-1) := by
  have hn : 0 < n := by omega
  rw [gain,add_max]
  exact max_le (intervals ha) (modular ha (q_spec hn).1 (q_spec hn).2)

end Gap361


namespace Gap361
open Finset

def update (n x : ℕ) (R : Finset ℕ) :=
  R ∪ (R.image (x+·)).filter (· ≤ n)

def replay (n N : ℕ) (T : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 =>
    let R := replay n N T k
    if k+1 ∈ T ∧ (N < n-(k+1) ∨ n ≤ 2*(k+1) ∨ k+1 ∈ R)
    then update n (k+1) R else R

variable {n N k x y : ℕ} {R S T A : Finset ℕ}

lemma mem_update :
    y ∈ update n x R ↔ y ∈ R ∨ (∃ z ∈ R, x+z = y) ∧ y ≤ n := by
  simp only [update,mem_union,mem_filter,mem_image]

lemma replay_size (n N : ℕ) (T : Finset ℕ) (k : ℕ) :
    replay n N T k ⊆ range (n+1) := by
  induction k with
  | zero => simp [replay]
  | succ k ih =>
    rw [replay]
    split
    · intro y hy
      rcases mem_update.mp hy with h|h
      · exact ih h
      · exact mem_range.mpr (by omega)
    · exact ih

/-- The inductive invariant records both safety for every unchosen
small representative and necessity of each chosen one. -/
structure Trace (n N : ℕ) (T : Finset ℕ) (k : ℕ) (A : Finset ℕ) : Prop where
  sub : A ⊆ T
  bound : A ⊆ Icc 1 k
  sums : ∀ y, y ∈ replay n N T k ↔ y ≤ n ∧ ∃ B ⊆ A, ∑ z ∈ B, z = y
  forced : ∀ S ⊆ Icc 1 N, Good n S → T ⊆ S.image (label n) → A ⊆ S
  free : ∀ x ∈ T, 1 ≤ x → x ≤ k → x ∉ A →
    n-x ≤ N ∧ 2*x < n ∧ x ∉ replay n N T k

lemma trace_exists (n N : ℕ) (T : Finset ℕ) (k : ℕ) : ∃ A, Trace n N T k A := by
  induction k with
  | zero =>
    exact ⟨∅,empty_subset _,empty_subset _,by simp [replay]; intros; omega,
      fun _ _ _ _ => empty_subset _,by intros; omega⟩
  | succ k ih =>
    obtain ⟨A,ha⟩ := ih
    have hne : k+1 ∉ A := fun h => by have := mem_Icc.mp (ha.bound h); omega
    by_cases h : k+1 ∈ T ∧ (N < n-(k+1) ∨ n ≤ 2*(k+1) ∨ k+1 ∈ replay n N T k)
    · have hr : replay n N T (k+1) = update n (k+1) (replay n N T k) := by
        simp only [replay,if_pos h]
      refine ⟨insert (k+1) A,insert_subset h.1 ha.sub,
        insert_subset (mem_Icc.mpr (by omega)) (ha.bound.trans (Icc_subset_Icc le_rfl (by omega))),
        ?_,?_,?_⟩
      · intro y
        rw [hr,mem_update]
        constructor
        · rintro (hy|⟨⟨z,hz,rfl⟩,hyn⟩)
          · obtain ⟨hy',B,hB,he⟩ := (ha.sums _).mp hy
            exact ⟨hy',B,hB.trans (subset_insert _ _),he⟩
          · obtain ⟨_,B,hB,rfl⟩ := (ha.sums _).mp hz
            exact ⟨hyn,insert (k+1) B,insert_subset_insert _ hB,
              sum_insert (fun he => hne (hB he))⟩
        · rintro ⟨hy,B,hB,rfl⟩
          by_cases hx : k+1 ∈ B
          · have hs : B.erase (k+1) ⊆ A := by
              intro z hz
              exact (mem_insert.mp (hB (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
            have he : k+1 + ∑ z ∈ B.erase (k+1), z = ∑ z ∈ B, z := add_sum_erase B id hx
            exact .inr ⟨⟨_,(ha.sums _).mpr ⟨by omega,_,hs,rfl⟩,he⟩,hy⟩
          · exact .inl ((ha.sums _).mpr ⟨hy,B,fun z hz =>
              (mem_insert.mp (hB hz)).resolve_left (by rintro rfl; contradiction),rfl⟩)
      · intro S hS hg hT
        have hf := ha.forced S hS hg hT
        apply insert_subset _ hf
        obtain ⟨y,hy,hye⟩ := mem_image.mp (hT h.1)
        have hyl := mem_Icc.mp (hS hy)
        unfold label at hye
        by_contra hc
        have h' : k+1 ≠ y := fun e => hc (e.symm ▸ hy)
        have hm : k+1 ∈ replay n N T k := by
          rcases h.2 with h1|h1|h1
          · omega
          · omega
          · exact h1
        obtain ⟨_,B,hB,he⟩ := (ha.sums _).mp hm
        have hyB : y ∉ B := by
          intro h
          have := mem_Icc.mp (ha.bound (hB h))
          omega
        apply hg (insert y B) (mem_powerset.mpr (insert_subset hy (hB.trans hf)))
        rw [sum_insert hyB]
        omega
      · intro x hx h1 h2 hxa
        rw [mem_insert] at hxa
        obtain ⟨hu,hl,ho⟩ := ha.free x hx h1 (by omega) (fun hh => hxa (.inr hh))
        refine ⟨hu,hl,?_⟩
        rw [hr,mem_update]
        rintro (h'|⟨⟨z,_,he⟩,_⟩)
        · exact ho h'
        · omega
    · have hr : replay n N T (k+1) = replay n N T k := by simp only [replay,if_neg h]
      refine ⟨A,ha.sub,ha.bound.trans (Icc_subset_Icc le_rfl (by omega)),
        by rw [hr]; exact ha.sums,ha.forced,?_⟩
      intro x hx h1 h2 hxa
      rw [hr]
      by_cases hx' : x = k+1
      · subst x
        have := mt (And.intro hx) h
        grind
      · exact ha.free x hx h1 (by omega) hxa

end Gap361


namespace Gap361
open Finset

def accepts (n N : ℕ) (T : Finset ℕ) : Bool :=
  decide (n ∉ replay n N T (min N (n/2)))

variable {n N : ℕ} {S T : Finset ℕ}

theorem accepts_iff (hT : T ⊆ Icc 1 (min N (n/2))) :
    accepts n N T = true ↔ ∃ S ⊆ Icc 1 N, Good n S ∧ T ⊆ S.image (label n) := by
  obtain ⟨A,hA⟩ := trace_exists n N T (min N (n/2))
  simp only [accepts,decide_eq_true_eq]
  constructor
  · intro h
    let Y := (T \ A).image (n-·)
    have hy : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ N ∧ n < 2*y ∧ n-y ∉ replay n N T (min N (n/2)) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hxT,hxA⟩ := mem_sdiff.mp hx
      have hxl := mem_Icc.mp (hT hxT)
      obtain ⟨hu,hl,ho⟩ := hA.free x hxT hxl.1 hxl.2 hxA
      rw [show n-(n-x) = x by omega]
      exact ⟨by omega,hu,by omega,ho⟩
    have hg : Good n A := by
      intro B hb he
      exact h ((hA.sums n).mpr ⟨le_rfl,B,mem_powerset.mp hb,he.symm⟩)
    have hgood : Good n (A ∪ Y) := by
      apply extend hg (fun y hy' => (hy y hy').2.2.1.le)
      intro y hy' B hB he
      apply (hy y hy').2.2.2
      exact (hA.sums _).mpr ⟨by omega,B,hB,by omega⟩
    refine ⟨A ∪ Y,union_subset (hA.bound.trans (Icc_subset_Icc le_rfl (min_le_left _ _)))
      (fun y hh => mem_Icc.mpr ⟨(hy y hh).1,(hy y hh).2.1⟩),hgood,?_⟩
    intro x hx
    have hxl := mem_Icc.mp (hT hx)
    by_cases hxA : x ∈ A
    · exact mem_image.mpr ⟨x,mem_union_left _ hxA,by unfold label; omega⟩
    · exact mem_image.mpr ⟨n-x,mem_union_right _
        (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,hxA⟩,rfl⟩),by unfold label; omega⟩
  · rintro ⟨S,hS,hg,hs⟩ he
    obtain ⟨_,B,hB,hb⟩ := (hA.sums _).mp he
    exact hg B (mem_powerset.mpr (hB.trans (hA.forced S hS hg hs))) hb.symm

lemma accepts_le (hT : T ⊆ Icc 1 (min N (n/2))) (h : accepts n N T = true) :
    T.card ≤ F n N := by
  obtain ⟨S,hS,hg,hs⟩ := (accepts_iff hT).mp h
  exact (card_le_card hs).trans (card_image_le.trans (feasible hS hg))

lemma labels_bound (h : N < n) (hs : S ⊆ Icc 1 N) :
    S.image (label n) ⊆ Icc 1 (min N (n/2)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have := mem_Icc.mp (hs hy)
  rw [mem_Icc,label]
  omega

lemma labels_card (h : N < n) (hs : S ⊆ Icc 1 N) (hg : Good n S) :
    (S.image (label n)).card = S.card :=
  card_image_of_injOn (label_inj hg (hs.trans (Icc_subset_Icc le_rfl (by omega))))

theorem labels_opt {n N : ℕ} (hn : 0 < n) (h : N < n) :
    ∃ T ⊆ Icc 1 (min N (n/2)), accepts n N T = true ∧ T.card = F n N := by
  obtain ⟨S,hs,hg,he⟩ := attained hn N
  have ht := labels_bound h hs
  exact ⟨_,ht,(accepts_iff ht).mpr ⟨S,hs,hg,Subset.rfl⟩,(labels_card h hs hg).trans he⟩

theorem full_cap {n N : ℕ} (hn : 0 < n) (h : N < n) : F n N ≤ min N (n/2) := by
  obtain ⟨T,ht,_,he⟩ := labels_opt hn h
  have := card_le_card ht
  rw [Nat.card_Icc] at this
  omega

end Gap361

namespace Gap361
open Finset

def picks (k : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  if S.card < k then ∅ else if 2*k ≤ S.card then powersetCard k S
  else (powersetCard (S.card-k) S).image (S \ ·)

lemma picks_eq (k : ℕ) (S : Finset ℕ) : picks k S = powersetCard k S := by
  rw [picks]
  split
  next h =>
    ext T
    rw [mem_powersetCard]
    simp only [notMem_empty,false_iff]
    exact fun ⟨ht,he⟩ => not_le_of_gt h (he ▸ card_le_card ht)
  split
  · rfl
  next h =>
    ext T
    rw [mem_image,mem_powersetCard]
    constructor
    · rintro ⟨U,hu,rfl⟩
      obtain ⟨hl,he⟩ := mem_powersetCard.mp hu
      have := card_sdiff_add_card_eq_card hl
      exact ⟨sdiff_subset,by omega⟩
    · rintro ⟨ht,he⟩
      exact ⟨S \ T,mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset ht,he]⟩,
        Finset.sdiff_sdiff_eq_self ht⟩

lemma mem_picks {k : ℕ} {S T : Finset ℕ} :
    T ∈ picks k S ↔ T ⊆ S ∧ T.card = k := by rw [picks_eq,mem_powersetCard]

def coeff (n k : ℕ) := if k ≤ n then n.descFactorial k / k.factorial else 0

lemma coeff_eq (n k : ℕ) : coeff n k = n.choose k := by
  unfold coeff
  split
  · exact (Nat.choose_eq_descFactorial_div_factorial _ _).symm
  next h => exact (Nat.choose_eq_zero_of_lt (not_le.mp h)).symm

end Gap361


namespace Gap361
open Finset

def initial (n b : ℕ) := Icc 1 (min b (n-b-1))
def middle (n b : ℕ) := Ioc b (n/2)
def word (n b : ℕ) (A W : Finset ℕ) := A ∪ (middle n b \ W)

def passes (n b u : ℕ) : Bool := decide (
  ∃ a ∈ Icc u (radius n b),
  ∃ A ∈ picks a (initial n b),
  ∃ W ∈ picks (a-u) (middle n b), accepts n (n-b-1) (word n b A W) = true)

variable {n b u : ℕ} {S A W T : Finset ℕ}

lemma union_labels (n b : ℕ) :
    initial n b ∪ middle n b = Icc 1 (min (n-b-1) (n/2)) := by
  ext x
  simp only [initial,middle,mem_union,mem_Icc,mem_Ioc]
  omega

lemma word_bound (hA : A ⊆ initial n b) (W : Finset ℕ) :
    word n b A W ⊆ Icc 1 (min (n-b-1) (n/2)) := by
  rw [← union_labels]
  exact union_subset_union hA sdiff_subset

lemma word_card (hA : A ⊆ initial n b) (hW : W ⊆ middle n b) :
    (word n b A W).card + W.card = (n/2-b) + A.card := by
  have hd : Disjoint A (middle n b \ W) := by
    apply disjoint_left.mpr
    intro x hx hh
    have := mem_Icc.mp (hA hx)
    have := mem_Ioc.mp (mem_sdiff.mp hh).1
    omega
  have hh := card_le_card hW
  rw [word,card_union_of_disjoint hd,card_sdiff_of_subset hW]
  unfold middle at *
  rw [Nat.card_Ioc] at hh ⊢
  omega

lemma passes_le (h : passes n b u = true) : n/2-b + u ≤ F n (n-b-1) := by
  obtain ⟨a,ha,A,hA,W,hW,hw⟩ := of_decide_eq_true h
  have h1 := mem_Icc.mp ha
  obtain ⟨h2,h3⟩ := mem_picks.mp hA
  obtain ⟨h4,h5⟩ := mem_picks.mp hW
  have := word_card h2 h4
  have := accepts_le (word_bound h2 W) hw
  omega

lemma prefix_subset (hs : S ⊆ Icc 1 (n-b-1)) (ht : T ⊆ S.image (label n)) :
    T ∩ initial n b ⊆ S ∩ Icc 1 b := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  have hv := mem_Icc.mp h2
  obtain ⟨y,hy,he⟩ := mem_image.mp (ht h1)
  have := mem_Icc.mp (hs hy)
  unfold label at he
  rw [show x = y by omega]
  exact mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩

lemma passes_of_size (hn : 0 < n) (hu : gain n b < u ∨ n ≤ 2*b)
    (hsize : n/2-b + u ≤ F n (n-b-1)) : passes n b u = true := by
  obtain ⟨S,hs,hg,he⟩ := attained hn (n-b-1)
  have hlim : (S ∩ Icc 1 b).card ≤ radius n b := by
    rcases hu with hl|hl
    · exact sparse hn hs hg (by omega)
    · have := card_le_card (show S ∩ Icc 1 b ⊆ Icc 1 b from inter_subset_right)
      rw [Nat.card_Icc] at this
      rw [radius,if_neg (by omega)]
      omega
  have hh := labels_card (show n-b-1 < n by omega) hs hg
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show n/2-b+u ≤ (S.image (label n)).card by omega)
  let A := T ∩ initial n b
  let W := middle n b \ T
  have hA : A ⊆ initial n b := inter_subset_right
  have hW : W ⊆ middle n b := sdiff_subset
  have ht' := ht.trans (labels_bound (by omega) hs)
  have ht'' := ht'
  rw [← union_labels] at ht''
  have hword : word n b A W = T := by
    ext x
    have h : x ∈ T → x ∈ initial n b ∨ x ∈ middle n b := fun hx => mem_union.mp (ht'' hx)
    simp only [word,A,W,mem_union,mem_inter,mem_sdiff]
    tauto
  have hl : A.card ≤ radius n b := (card_le_card (prefix_subset hs ht)).trans hlim
  have hw := word_card hA hW
  rw [hword] at hw
  apply decide_eq_true
  refine ⟨A.card,mem_Icc.mpr ⟨by omega,hl⟩,A,mem_picks.mpr ⟨hA,rfl⟩,
    W,mem_picks.mpr ⟨hW,by omega⟩,?_⟩
  rw [hword]
  exact (accepts_iff ht').mpr ⟨S,hs,hg,ht⟩

end Gap361


namespace Gap361
open Finset

theorem zero_case (N : ℕ) : F 0 N = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro S hs
  have hg := (mem_filter.mp hs).2
  exact False.elim (hg ∅ (mem_powerset.mpr (empty_subset _)) (by simp))

theorem above {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    F n N = N - (n+1)/2 := by
  have hm : F n (n-1) = n/2 := by
    simpa [tri] using moving hn (b:=0) (by simp [threshold,cost])
  apply le_antisymm
  · obtain ⟨S,hs,hg,he⟩ := attained hn N
    have hu := feasible (N:=n-1) (S:=S ∩ Icc 1 (n-1)) inter_subset_right
      (mono_good hg inter_subset_left)
    have hl : S \ Icc 1 (n-1) ⊆ Ioc n N := by
      intro x hx
      obtain ⟨hxS,hxl⟩ := mem_sdiff.mp hx
      have := not_single hg hxS
      have := mem_Icc.mp (hs hxS)
      rw [mem_Icc] at hxl
      exact mem_Ioc.mpr (by omega)
    have hc := card_le_card hl
    rw [Nat.card_Ioc] at hc
    have := card_sdiff_add_card_inter S (Icc 1 (n-1))
    omega
  · obtain ⟨A,ha,hg,he⟩ := attained hn (n-1)
    have hd : Disjoint A (Ioc n N) := by
      apply disjoint_left.mpr
      intro x hx hy
      have := mem_Icc.mp (ha hx)
      have := mem_Ioc.mp hy
      omega
    have hs : A ∪ Ioc n N ⊆ Icc 1 N := by
      apply union_subset (ha.trans (Icc_subset_Icc le_rfl (by omega)))
      intro x hx
      have := mem_Ioc.mp hx
      exact mem_Icc.mpr (by omega)
    have hh : Good n (A ∪ Ioc n N) := by
      apply extend hg
      · intro x hx; have := mem_Ioc.mp hx; omega
      · intro x hx T ht; have := mem_Ioc.mp hx; omega
    have := feasible hs hh
    rw [card_union_of_disjoint hd,Nat.card_Ioc] at this
    omega

lemma low_mult {n : ℕ} (hn : 0 < n) (N : ℕ) : N/q n ≤ F n N := by
  have hg : Good n (mults (q n) N) := by
    intro T hT e
    have h : q n ∣ ∑ x ∈ T, x := mult_sum (d:=q n) (k:=N) (mem_powerset.mp hT)
    exact (q_spec hn).2 (e.symm ▸ h)
  exact (mults_card (b:=N) (q_spec hn).1).symm.trans_le
    (feasible (N:=N) (filter_subset _ _) hg)

lemma low_tri {n : ℕ} (hn : 0 < n) (N : ℕ) : min N (tri (n-1)) ≤ F n N := by
  let A := Icc 1 (min N (tri (n-1)))
  have hg : Good n A := by
    intro T hT
    have h : T ⊆ Icc 1 (tri (n-1)) := (mem_powerset.mp hT).trans
      (Icc_subset_Icc le_rfl (min_le_right _ _))
    have := (sum_le_sum_of_subset h).trans (tri_sum (n-1))
    omega
  have h := feasible (N:=N) (Icc_subset_Icc le_rfl (min_le_left _ _)) hg
  simpa [A] using h

def tailSize (n N : ℕ) := N - n/((n-1)/N+1)

lemma low_tail {n : ℕ} (hn : 0 < n) (N : ℕ) : tailSize n N ≤ F n N := by
  let j := (n-1)/N
  let A := Ioc (n/(j+1)) N
  have hg : Good n A := by
    intro T hT e
    have hh : T ⊆ A := mem_powerset.mp hT
    by_cases hc : T.card ≤ j
    · have h : ∑ x ∈ T, x ≤ ∑ _x ∈ T, N :=
        sum_le_sum fun x hx => (mem_Ioc.mp (hh hx)).2
      rw [sum_const,smul_eq_mul] at h
      have hl := (Nat.mul_le_mul_right N hc).trans (Nat.div_mul_le_self (n-1) N)
      omega
    · have h : ∑ _x ∈ T, (n/(j+1)+1) ≤ ∑ x ∈ T, x :=
        sum_le_sum fun x hx => (mem_Ioc.mp (hh hx)).1
      rw [sum_const,smul_eq_mul] at h
      have hl := Nat.mul_le_mul_right (n/(j+1)+1) (show j+1 ≤ T.card by omega)
      have hlt := (Nat.lt_mul_div_succ n (Nat.succ_pos j)).trans_le (hl.trans h)
      omega
  have sub : A ⊆ Icc 1 N := fun x hx =>
    mem_Icc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2⟩
  have := feasible sub hg
  rwa [show A = Ioc (n/(j+1)) N from rfl,Nat.card_Ioc] at this

end Gap361


namespace Gap361
open Finset

def seed (n b : ℕ) :=
  if 2*b < n then gain n b else
    let N := n-b-1
    max (N/q n) (max (min N (tri (n-1))) (tailSize n N))

def correction (n b L : ℕ) :=
  ((Ioc L (radius n b)).filter fun u => passes n b u = true).card

def evaluate (n b : ℕ) :=
  if threshold n b ≤ n then n/2-b + gain n b
  else n/2-b + seed n b + correction n b (seed n b)

def value (n N : ℕ) :=
  if n = 0 then 0 else if n ≤ N then N-(n+1)/2 else evaluate n (n-N-1)

lemma seed_le {n : ℕ} (hn : 0 < n) (b : ℕ) :
    n/2-b + seed n b ≤ F n (n-b-1) := by
  rw [seed]
  split
  next h => exact gain_lower h
  next h =>
    rw [show n/2-b = 0 by omega,zero_add]
    exact max_le (low_mult hn _) (max_le (low_tri hn _) (low_tail hn _))

lemma pass_level {n b u : ℕ} (hn : 0 < n) (hu : seed n b < u) :
    passes n b u = true ↔ n/2-b + u ≤ F n (n-b-1) := by
  refine ⟨passes_le,passes_of_size hn ?_⟩
  rw [seed] at hu
  split at hu
  · exact .inl hu
  · exact .inr (by omega)

lemma pass_cap {n b u : ℕ} (h : passes n b u = true) : u ≤ radius n b := by
  obtain ⟨a,ha,_⟩ := of_decide_eq_true h
  exact (mem_Icc.mp ha).1.trans (mem_Icc.mp ha).2

/-- Any independently certified lower bound can truncate the correction. -/
theorem recover {n b L : ℕ} (hn : 0 < n) (hs : seed n b ≤ L)
    (hl : n/2-b + L ≤ F n (n-b-1)) :
    F n (n-b-1) = n/2-b + L + correction n b L := by
  have h : ((Ioc L (radius n b)).filter fun u => passes n b u = true) =
      Ioc L (F n (n-b-1) - (n/2-b)) := by
    ext u
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨h1,_⟩,hp⟩
      have := passes_le hp
      omega
    · rintro ⟨h1,h2⟩
      have hp := (pass_level hn (hs.trans_lt h1)).mpr (by omega)
      exact ⟨⟨h1,pass_cap hp⟩,hp⟩
  rw [correction,h,Nat.card_Ioc]
  omega

theorem evaluate_eq {n : ℕ} (hn : 0 < n) (b : ℕ) :
    F n (n-b-1) = evaluate n b := by
  rw [evaluate]
  split
  next ht => exact moving hn ht
  · exact recover hn le_rfl (seed_le hn b)

theorem exact_value (n N : ℕ) : F n N = value n N := by
  rw [value]
  split
  next h => subst n; exact zero_case _
  next h =>
    split
    next hle => exact above (by omega) hle
    next hle =>
      have he := evaluate_eq (show 0 < n by omega) (n-N-1)
      rwa [show n-(n-N-1)-1 = N by omega] at he

end Gap361


namespace Gap361
open Finset

def width (b t : ℕ) := b/(t+1)
def cycle (b : ℕ) := Nat.lcmUpto (width b (tri b))
def stable (b : ℕ) := cost b (max 4 (tri b+2))
def excess (n b : ℕ) := F n (n-b-1) - (n/2-b)

theorem threshold_le (n b : ℕ) : threshold n b ≤ stable b :=
  Nat.mul_le_mul_right _ (max_le_max_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (steps_tri n b)) _))

lemma excess_eq {n b : ℕ} (hn : 0 < n) (ht : threshold n b ≤ n) :
    excess n b = gain n b := by
  unfold excess
  rw [moving hn ht,Nat.add_sub_cancel_left]
  rfl

lemma lcm_test {n j : ℕ} (hn : 0 < n) :
    Nat.lcmUpto j ∣ n ↔ j < q n := by
  rw [Nat.lcmUpto,Finset.lcm_dvd_iff]
  constructor
  · intro h
    by_contra! he
    exact (q_spec hn).2 (h _ (mem_Icc.mpr ⟨(q_spec hn).1,he⟩))
  · intro h d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    change d ∣ n
    by_contra he
    have := q_le hn h1 he
    omega

theorem gain_test {n b t : ℕ} (hn : 0 < n) (ht : tri b ≤ t) :
    gain n b ≤ t ↔ Nat.lcmUpto (width b t) ∣ n := by
  rw [gain,max_le_iff,and_iff_right ht,lcm_test hn,width,
    Nat.div_lt_iff_lt_mul (by omega),mul_comm (q n)]
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (q_spec hn).1]

theorem sublevel {n b t : ℕ} (hn : 0 < n) (hs : threshold n b ≤ n) (ht : tri b ≤ t) :
    excess n b ≤ t ↔ Nat.lcmUpto (width b t) ∣ n := by
  rw [excess_eq hn hs,gain_test hn ht]

lemma cycle_pos (b : ℕ) : 0 < cycle b := Nat.lcmUpto_pos _

lemma level_dvd {b t : ℕ} (ht : tri b ≤ t) :
    Nat.lcmUpto (width b t) ∣ cycle b :=
  lcm_mono (Icc_subset_Icc le_rfl (Nat.div_le_div_left (by omega) (by omega)))

theorem gain_period {n b p : ℕ} (hn : 0 < n) (hp : cycle b ∣ p) :
    gain (n+p) b = gain n b := by
  have he : ∀ t, tri b ≤ t → (gain (n+p) b ≤ t ↔ gain n b ≤ t) := by
    intro t ht
    rw [gain_test (by omega) ht,gain_test hn ht]
    exact (Nat.dvd_add_iff_left (dvd_trans (level_dvd ht) hp)).symm
  exact le_antisymm ((he _ (le_max_left _ _)).mpr le_rfl)
    ((he _ (le_max_left _ _)).mp le_rfl)

/-- An integer is an eventual period of the exact excess precisely when
it is a multiple of the given cycle. This includes the constant case. -/
theorem least_cycle (b p : ℕ) :
    (∃ N, ∀ n : ℕ, N ≤ n → excess (n+p) b = excess n b) ↔ cycle b ∣ p := by
  constructor
  · rintro ⟨N,h⟩
    let n := cycle b * (N+stable b+1)
    have hn : N + stable b + 1 ≤ n := Nat.le_mul_of_pos_left _ (cycle_pos b)
    have hd : cycle b ∣ n := dvd_mul_right _ _
    have he : excess n b ≤ tri b := (sublevel (by omega)
      ((threshold_le _ _).trans (by omega)) le_rfl).mpr hd
    rw [← h n (by omega)] at he
    exact (Nat.dvd_add_iff_right hd).mpr ((sublevel (by omega)
      ((threshold_le _ _).trans (by omega)) le_rfl).mp he)
  · intro hp
    refine ⟨stable b+1,?_⟩
    intro n hn
    rw [excess_eq (by omega) ((threshold_le _ _).trans (by omega)),
      excess_eq (by omega) ((threshold_le _ _).trans (by omega))]
    exact gain_period (by omega) hp

/-- The sublevel count on any interval beyond the effective cutoff. -/
theorem sublevel_count {lo hi b t : ℕ} (hs : stable b ≤ lo) (hh : lo ≤ hi) (ht : tri b ≤ t) :
    ((Ioc lo hi).filter fun n => excess n b ≤ t).card =
      hi / Nat.lcmUpto (width b t) - lo / Nat.lcmUpto (width b t) := by
  let d := Nat.lcmUpto (width b t)
  have h : ((Ioc lo hi).filter fun n => excess n b ≤ t) = mults d hi \ mults d lo := by
    ext n
    simp only [mem_filter,mem_Ioc,mults,mem_sdiff,mem_Icc]
    by_cases h0 : lo < n
    · rw [sublevel (by omega) ((threshold_le _ _).trans (by omega)) ht]
      unfold d
      grind
    · grind
  have hsub : mults d lo ⊆ mults d hi :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl hh)
  rw [h,card_sdiff_of_subset hsub,mults_card (Nat.lcmUpto_pos _),mults_card (Nat.lcmUpto_pos _)]

theorem cycle_growth (b : ℕ) :
    2^width b (tri b) ≤ (width b (tri b)+1)*cycle b :=
  Chebyshev.two_pow_le_mul_lcmUpto _

theorem cycle_unbounded (k : ℕ) : ∃ b, k < cycle b := by
  let j := k+1
  let b := 2*j*(2*j+1)
  have ht : tri b < 4*j := by
    have h := tri_small b
    by_contra! ha
    unfold b at h
    nlinarith [show 0 < j by unfold j; omega]
  have hw : j ≤ width b (tri b) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    unfold b
    nlinarith
  have hd : j ∣ cycle b := dvd_lcm (f:=id) (mem_Icc.mpr ⟨show 1 ≤ j by omega,hw⟩)
  exact ⟨b,Nat.le_of_dvd (cycle_pos b) hd⟩

end Gap361

namespace Gap361
open Finset

theorem rigid {n b u : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hs : S ⊆ Icc 1 (n-b-1)) (hg : Good n S) (ht : cost b (depth b u) ≤ n)
    (hu : tri b < u) (ho : b/(q n+1) < u) (he : n/2-b + u ≤ S.card) :
    S ∩ Icc 1 b ⊆ mults (q n) b ∧
    (mults (q n) b \ (S ∩ Icc 1 b)).card + (holes n b S).card ≤ b/q n-u := by
  obtain ⟨d,hd,hdn,hsub,hbig⟩ := concentration hs hg ht hu he
  have hle := card_le_card hsub
  rw [mults_card hd] at hle
  have hq := q_le hn hd hdn
  have heq : d = q n := by
    by_contra h
    have hl : b/d ≤ b/(q n+1) := Nat.div_le_div_left (by omega) (by omega)
    omega
  rw [heq] at hsub hle
  refine ⟨hsub,?_⟩
  rw [card_sdiff_of_subset hsub,mults_card (q_spec hn).1]
  omega

lemma unique_modulus {n b : ℕ} (hn : 0 < n) (hu : tri b < b/q n) :
    b/(q n+1) < b/q n := by
  have hq := q_spec hn
  have h1 := (Nat.le_div_iff_mul_le hq.1).mp (show tri b+1 ≤ b/q n by omega)
  have h2 := tri_large b
  have h3 : q n < b/q n := by
    by_contra! hc
    nlinarith
  have h4 := Nat.lt_mul_div_succ b hq.1
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  nlinarith

theorem modular_core {n b : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hs : S ⊆ Icc 1 (n-b-1)) (hg : Good n S)
    (ht : cost b (depth b (b/q n)) ≤ n) (hu : tri b < b/q n)
    (he : n/2-b + b/q n ≤ S.card) :
    S ∩ Icc 1 b = mults (q n) b ∧ holes n b S = ∅ := by
  obtain ⟨h1,h2⟩ := rigid hn hs hg ht hu (unique_modulus hn hu) he
  rw [card_sdiff_of_subset h1,mults_card (q_spec hn).1] at h2
  refine ⟨eq_of_subset_of_card_le h1 ?_,card_eq_zero.mp (by omega)⟩
  rw [mults_card (q_spec hn).1]
  omega

end Gap361


namespace Gap361
open Finset

abbrev Trial := Σ _u : ℕ, Σ _a : ℕ, Finset ℕ × Finset ℕ

def trials (n b L : ℕ) : Finset Trial :=
  (Ioc L (radius n b)).sigma fun u =>
    (Icc u (radius n b)).sigma fun a =>
      (powersetCard a (initial n b)) ×ˢ (powersetCard (a-u) (middle n b))

def binTail (h d : ℕ) := ∑ i ∈ range (d+1), h.choose i

def ball (S : Finset ℕ) (r : ℕ) := (range (r+1)).biUnion fun i => picks i S

lemma mem_ball {A S : Finset ℕ} {r : ℕ} : A ∈ ball S r ↔ A ⊆ S ∧ A.card ≤ r := by
  simp only [ball,mem_biUnion,mem_picks,mem_range]
  constructor
  · rintro ⟨i,hi,hA,rfl⟩
    exact ⟨hA,by omega⟩
  · rintro ⟨hA,hc⟩
    exact ⟨_,by omega,hA,rfl⟩

lemma card_ball (S : Finset ℕ) (r : ℕ) : (ball S r).card = binTail S.card r := by
  unfold ball
  simp_rw [picks_eq]
  rw [card_biUnion]
  · simp only [card_powersetCard,binTail]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro T h1 h2
    exact hij ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)

theorem trials_count (n b L : ℕ) :
    (trials n b L).card =
    ∑ u ∈ Ioc L (radius n b), ∑ a ∈ Icc u (radius n b),
      (min b (n-b-1)).choose a * (n/2-b).choose (a-u) := by
  simp [trials,card_sigma,initial,middle]

variable {n b L u a : ℕ} {A W : Finset ℕ}

lemma mem_trials : (⟨u,a,A,W⟩ : Trial) ∈ trials n b L ↔
    (L < u ∧ u ≤ radius n b) ∧ (u ≤ a ∧ a ≤ radius n b) ∧
    (A ⊆ initial n b ∧ A.card = a) ∧ (W ⊆ middle n b ∧ W.card = a-u) := by
  simp only [trials,mem_sigma,mem_product,mem_powersetCard,mem_Ioc,mem_Icc]

def encode (t : Trial) := t.2.2

lemma encode_inj (n b L : ℕ) : Set.InjOn encode ↑(trials n b L) := by
  rintro ⟨u,a,A,W⟩ hx ⟨v,c,B,V⟩ hy e
  obtain ⟨_,hh,⟨_,h1⟩,⟨_,h2⟩⟩ := mem_trials.mp hx
  obtain ⟨_,hh',⟨_,h3⟩,⟨_,h4⟩⟩ := mem_trials.mp hy
  change (A,W) = (B,V) at e
  cases e
  have hv : v = u := by omega
  have hc : c = a := by omega
  rw [hv,hc]

/-- Profile with two independent short lists. -/
theorem trials_sparse (n b L : ℕ) :
    (trials n b L).card ≤ binTail (min b (n-b-1)) (radius n b) *
      binTail (n/2-b) (radius n b-(L+1)) := by
  let X := ball (initial n b) (radius n b)
  let Y := ball (middle n b) (radius n b-(L+1))
  have h : Set.MapsTo encode ↑(trials n b L) ↑(X ×ˢ Y) := by
    rintro ⟨u,a,A,W⟩ hx
    obtain ⟨h1,h2,⟨h3,h4⟩,⟨h5,h6⟩⟩ := mem_trials.mp hx
    change (A,W) ∈ X ×ˢ Y
    rw [mem_product]; change A ∈ X ∧ W ∈ Y
    exact ⟨mem_ball.mpr ⟨h3,by omega⟩,mem_ball.mpr ⟨h5,by omega⟩⟩
  have := card_le_card_of_injOn encode h (encode_inj n b L)
  simpa only [card_product,X,Y,card_ball,initial,middle,Nat.card_Icc,Nat.card_Ioc,
    Nat.add_sub_cancel] using this

def absent (n b : ℕ) (t : Trial) := (initial n b \ (encode t).1) ∪ (encode t).2

lemma absent_decode {t : Trial} (h : t ∈ trials n b L) :
    (initial n b \ absent n b t, middle n b ∩ absent n b t) = encode t := by
  obtain ⟨u,a,A,W⟩ := t
  obtain ⟨_,_,⟨hA,_⟩,⟨hW,_⟩⟩ := mem_trials.mp h
  have hd : ∀ x ∈ initial n b, x ∉ middle n b := by
    intro x hx hx'
    have := mem_Icc.mp hx
    have := mem_Ioc.mp hx'
    omega
  apply Prod.ext
  · change initial n b \ ((initial n b \ A) ∪ W) = A
    ext x
    simp only [mem_sdiff,mem_union]
    have h1 : x ∈ A → x ∈ initial n b := @hA x
    have h2 : x ∈ W → x ∈ middle n b := @hW x
    have := hd x
    tauto
  · change middle n b ∩ ((initial n b \ A) ∪ W) = W
    ext x
    simp only [mem_inter,mem_sdiff,mem_union]
    have h2 : x ∈ W → x ∈ middle n b := @hW x
    have := hd x
    tauto

/-- The same trials inject into the defects among all complementary pairs. -/
theorem trials_defect (n b L : ℕ) :
    (trials n b L).card ≤ binTail (min (n-b-1) (n/2)) (min b (n-b-1)-(L+1)) := by
  let X := ball (initial n b ∪ middle n b) (min b (n-b-1)-(L+1))
  have h : Set.MapsTo (absent n b) ↑(trials n b L) ↑X := by
    rintro ⟨u,a,A,W⟩ hx
    obtain ⟨h1,h2,⟨h3,h4⟩,⟨h5,h6⟩⟩ := mem_trials.mp hx
    change (initial n b \ A) ∪ W ∈ X
    apply mem_ball.mpr
    refine ⟨union_subset_union sdiff_subset h5,?_⟩
    have hh := card_union_le (initial n b \ A) W
    have hl := card_le_card h3
    rw [card_sdiff_of_subset h3] at hh
    unfold initial at hh hl ⊢
    rw [Nat.card_Icc] at hh hl
    omega
  have hi : Set.InjOn (absent n b) ↑(trials n b L) := by
    intro t ht v hv e
    apply encode_inj n b L ht hv
    rw [← absent_decode ht,← absent_decode hv,e]
  have := card_le_card_of_injOn _ h hi
  simpa only [X,card_ball,union_labels,Nat.card_Icc,Nat.add_sub_cancel] using this

end Gap361


namespace Gap361
open Finset

lemma tail_le_full (h r : ℕ) : binTail h r ≤ 2^h := by
  have hs : ball (range h) r ⊆ (range h).powerset :=
    fun _ hh => mem_powerset.mpr (mem_ball.mp hh).1
  simpa only [card_ball,card_range,card_powerset] using card_le_card hs

lemma choose_blocks {h b d r k : ℕ} (hh : h ≤ b*d) (hk : k ≤ r) :
    h.choose k ≤ (b+r).choose k * d^k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  rw [← mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ h^k := Nat.descFactorial_le_pow _ _
    _ ≤ (b*d)^k := Nat.pow_le_pow_left hh k
    _ = b^k*d^k := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_sub_le_descFactorial (b+r) k))

theorem binTail_blocks {h b d r : ℕ} (hh : h ≤ b*d) (hd : 0 < d) :
    binTail h r ≤ 2^(b+r) * d^r := by
  apply le_trans _ (Nat.mul_le_mul_right (d^r) (tail_le_full (b+r) r))
  unfold binTail
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (choose_blocks hh hi').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hi'))

lemma tight_radius {n b : ℕ} (hb : 0 < b) (hn : 54*b ≤ n) :
    3*radius n b ≤ b := by
  rw [radius,if_pos hn]
  have hh : 2*b/scale n b ≤ 2*b/6 :=
    Nat.div_le_div_left (scale_lower hb hn) (by decide)
  omega

lemma budget_power {n b : ℕ} (hb : 0 < b) (hn : 54*b ≤ n) :
    (n/2/b+1)^radius n b ≤ 2^(3*b) := by
  let d := n/2/b+1
  let r := radius n b
  have hr : 3*r ≤ b := tight_radius hb hn
  have hc : r*n ≤ 54*b*b := radius_cost _ _
  have hd : 2*d*b ≤ n + 2*b := by
    have hh := Nat.div_mul_le_self (n/2) b
    unfold d
    nlinarith [show 2*(n/2) ≤ n by omega]
  have hm : d*r ≤ 28*b := by
    apply Nat.le_of_mul_le_mul_right _ hb
    nlinarith [Nat.mul_le_mul_right r hd,Nat.mul_le_mul_right b hr]
  have hp : d ≤ 2^(5+d/32) := by
    have h : d/32 < 2^(d/32) := Nat.lt_two_pow_self
    rw [pow_add]
    norm_num
    omega
  have he : (5+d/32)*r ≤ 3*b := by
    have h := Nat.mul_le_mul_right r (Nat.div_mul_le_self d 32)
    nlinarith
  exact (Nat.pow_le_pow_left hp r).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) he)

theorem far_bound {n b : ℕ} (L : ℕ) (hb : 0 < b) (hn : 54*b ≤ n) :
    (trials n b L).card ≤ 2^(6*b) := by
  let d := n/2/b+1
  let t := radius n b - (L+1)
  have hr := radius_le n b
  have ht : t ≤ radius n b := Nat.sub_le _ _
  have hh : n/2-b ≤ b*d := (Nat.sub_le _ _).trans (Nat.lt_mul_div_succ (n/2) hb).le
  have hd : 0 < d := Nat.succ_pos _
  have h1 := (tail_le_full (min b (n-b-1)) (radius n b)).trans
    (Nat.pow_le_pow_right (by decide) (min_le_left _ _))
  have h2 := (binTail_blocks (r:=t) hh hd).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (show b+t ≤ 2*b by omega))
    ((Nat.pow_le_pow_right hd ht).trans (budget_power hb hn)))
  have he := (trials_sparse n b L).trans (Nat.mul_le_mul h1 h2)
  rwa [← pow_add,← pow_add,show b+(2*b+3*b) = 6*b by omega] at he

/-- The number of trials is bounded solely by the gap, uniformly in n. -/
theorem single_exp (n b L : ℕ) : (trials n b L).card ≤ 2^(7*b) := by
  by_cases h : n ≤ 54*b
  · let r := min b (n-b-1)-(L+1)
    have hr : r ≤ b := (Nat.sub_le _ _).trans (min_le_left _ _)
    have hh : min (n-b-1) (n/2) ≤ b*27 := by omega
    have he := (trials_defect n b L).trans (binTail_blocks hh (by decide))
    have h1 : 27^r ≤ 2^(5*b) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by decide) hr).trans (Nat.pow_le_pow_left (by decide) b)
    have h2 : 2^(b+r) ≤ 2^(2*b) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh' := he.trans (Nat.mul_le_mul h2 h1)
    rwa [← pow_add,show 2*b+5*b = 7*b by omega] at hh'
  · by_cases hb : b = 0
    · subst b
      simp [trials,radius]
    · exact (far_bound L (by omega) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Gap361


namespace Gap361

lemma width_test (b j : ℕ) : j ≤ width b (tri b) ↔ 2*j*j ≤ b := by
  rw [width,Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  constructor
  · intro h
    have hl := tri_large b
    have h1 : 2*j ≤ tri b+1 := by
      by_contra! hu
      have := Nat.mul_le_mul_right (tri b+1) (show tri b+2 ≤ 2*j by omega)
      nlinarith
    nlinarith [Nat.mul_le_mul_left j h1]
  · intro h
    have hs := tri_small b
    by_cases hj : tri b + 1 ≤ 2*j
    · nlinarith [Nat.mul_le_mul_left j hj]
    · have he := Nat.mul_le_mul_right (tri b+1) (show 2*j ≤ tri b by omega)
      nlinarith

theorem cycle_sqrt (b : ℕ) : cycle b = Nat.lcmUpto (Nat.sqrt (b/2)) := by
  suffices width b (tri b) = Nat.sqrt (b/2) by rw [cycle,this]
  apply le_antisymm
  · rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide)]
    have := (width_test b (width b (tri b))).mp le_rfl
    nlinarith
  · rw [width_test]
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (Nat.sqrt_le (b/2))
    nlinarith

theorem transition {n : ℕ} (hn : 0 < n) (b : ℕ) :
    tri b < b/q n ↔ 2*q n*q n ≤ b := by
  rw [← width_test, width, Nat.le_div_iff_mul_le (Nat.succ_pos _),
    mul_comm (q n),← Nat.le_div_iff_mul_le (q_spec hn).1]
  rfl

theorem gain_price {n : ℕ} (hn : 0 < n) (b : ℕ) :
    2*q n*gain n b + q n ≤ 2*b + q n*q n := by
  have hq := (q_spec hn).1
  rw [gain]
  rcases le_total (tri b) (b/q n) with h|h
  · rw [max_eq_right h]
    nlinarith [Nat.mul_div_le b (q n)]
  · rw [max_eq_left h]
    have ht := tri_small b
    rcases lt_or_ge (tri b) (q n) with hl|hl
    · nlinarith
    · nlinarith

def peakGap (d : ℕ) := (d-1)*d/2

theorem peak_identity {d : ℕ} (hd : 0 < d) :
    2*peakGap d + d = d*d ∧ tri (peakGap d) + 1 = d := by
  have he : 2*peakGap d + d = d*d := by
    have hv : 2 ∣ (d-1)*d := by
      by_cases h : 2 ∣ d
      · exact dvd_mul_of_dvd_right h _
      · exact dvd_mul_of_dvd_left (by omega) _
    unfold peakGap
    rw [Nat.mul_div_cancel' hv]
    have h := congrArg (· * d) (show d-1+1=d by omega)
    nlinarith
  refine ⟨he,?_⟩
  have h1 := tri_small (peakGap d)
  have h2 := tri_large (peakGap d)
  rcases lt_trichotomy (tri (peakGap d)+1) d with hl|hl|hl
  · nlinarith
  · exact hl
  · nlinarith

theorem gain_peak {n : ℕ} (hn : 0 < n) :
    gain n (peakGap (q n)) + 1 = q n := by
  have hq := (q_spec hn).1
  have h := peak_identity hq
  have he : peakGap (q n)/q n < q n := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  unfold gain
  omega

def slope (n : ℕ) := max 54 (6*q n+24)

theorem threshold_slope {n : ℕ} (hn : 0 < n) (b : ℕ) :
    threshold n b ≤ slope n * b := by
  have := steps_q hn b
  apply Nat.mul_le_mul_right
  unfold slope
  omega

theorem effective {n b : ℕ} (hn : 0 < n) (ht : slope n*b ≤ n) :
    F n (n-b-1) = n/2-b + gain n b := moving hn ((threshold_slope hn _).trans ht)

end Gap361


namespace Gap361

def budget (b : ℕ) := (24*Nat.log 2 b + 156)*b

lemma preliminary_bound (n b : ℕ) : threshold n b ≤ 54*(b+1)*b := by
  apply Nat.mul_le_mul_right
  have := steps_tri n b
  have := tri_le b
  omega

theorem residual_size {n b : ℕ} (hn : 0 < n) (hs : n < threshold n b) :
    n < budget b := by
  have h1 := hs.trans_le (preliminary_bound n b)
  have hb : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at h1
    simp at h1
  have hb' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  change b < 2^(Nat.log 2 b+1) at hb'
  have h2 : n < 2^(2*Nat.log 2 b + 9) := by
    rw [show 2*Nat.log 2 b + 9 = 7 + ((Nat.log 2 b+1)+(Nat.log 2 b+1)) by omega,
      pow_add,pow_add]
    apply h1.trans_le
    norm_num
    nlinarith [Nat.mul_le_mul (show b+1 ≤ 2^(Nat.log 2 b+1) from hb') hb'.le]
  have hl := Nat.log_lt_of_lt_pow hn.ne' h2
  have hq := q_bound hn
  unfold qcap at hq
  have h3 : slope n ≤ 24*Nat.log 2 b+156 := by unfold slope; omega
  exact hs.trans_le ((threshold_slope hn b).trans (Nat.mul_le_mul_right b h3))

theorem uniform_moving {n b : ℕ} (hn : 0 < n) (ht : budget b ≤ n) :
    F n (n-b-1) = n/2-b + gain n b :=
  moving hn (le_of_not_gt fun h => not_le_of_gt (residual_size hn h) ht)

def tests (n b L : ℕ) :=
  if threshold n b ≤ n then 0 else (trials n b L).card

theorem complexity {n : ℕ} (hn : 0 < n) (b L : ℕ) :
    (tests n b L = 0 ∨ n < budget b) ∧
    tests n b L ≤ min (2^(7*b)) (binTail (min (n-b-1) (n/2)) (min b (n-b-1)-(L+1))) := by
  rw [tests]
  split
  · exact ⟨Or.inl rfl,Nat.zero_le _⟩
  next h => exact ⟨Or.inr (residual_size hn (lt_of_not_ge h)),
    le_min (single_exp n b L) (trials_defect n b L)⟩

end Gap361


namespace Gap361

noncomputable def gap (c : ℝ) (n : ℕ) := n - ⌊c * n⌋₊ - 1
def Near (c : ℝ) (n : ℕ) : Prop := c < 1 ∧ (1-c) * (slope n : ℝ) ≤ 1
noncomputable def line (c : ℝ) (n : ℕ) := c - 1/2 + (1-c)/(q n : ℝ)
noncomputable def premium (n : ℕ) : ℝ := ((q n : ℝ)+1)/2 - 1/(q n : ℝ) - ((n%2 : ℕ) : ℝ)/2
noncomputable def center (n : ℕ) : ℝ := 1 - ((peakGap (q n) : ℝ)+1)/n

lemma q_two {n : ℕ} (hn : 0 < n) : 2 ≤ q n := by
  have h := q_spec hn
  by_contra! h1
  exact h.2 (by rw [show q n = 1 by omega]; exact one_dvd _)

lemma near_half {c : ℝ} {n : ℕ} (hc : Near c n) : 1/2 < c := by
  have hs : (54 : ℝ) ≤ slope n := by exact_mod_cast (show 54 ≤ slope n from le_max_left _ _)
  nlinarith [hc.1,hc.2]

lemma gap_eq {c : ℝ} {n : ℕ} (hn : 0 < n) (hc : c < 1) :
    ⌊c * n⌋₊ + gap c n + 1 = n := by
  have hl : ⌊c * n⌋₊ < n :=
    (Nat.floor_lt' hn.ne').mpr (by nlinarith [show (0 : ℝ) < n by positivity])
  unfold gap
  omega

lemma gap_bounds {c : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) :
    (gap c n : ℝ) < (1-c)*n ∧ (1-c)*n ≤ (gap c n : ℝ)+1 := by
  have he : (⌊c * n⌋₊ : ℝ) + gap c n + 1 = n := by exact_mod_cast gap_eq hn hc1
  have hl := Nat.floor_le (show 0 ≤ c*n by positivity)
  have hu := Nat.lt_floor_add_one (c*n)
  constructor <;> linarith

lemma near_threshold {c : ℝ} {n : ℕ} (hn : 0 < n) (hc : Near c n) :
    threshold n (gap c n) ≤ n := by
  have hh := near_half hc
  have hl := (gap_bounds hn (by linarith) hc.1).1
  apply (threshold_slope hn _).trans
  have ht : (slope n : ℝ) * gap c n ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) (slope n)),
      mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast ht

theorem near_value {c : ℝ} {n : ℕ} (hn : 0 < n) (hc : Near c n) :
    F n ⌊c * n⌋₊ = n/2-gap c n + gain n (gap c n) := by
  have h := gap_eq hn hc.1
  have he := moving hn (near_threshold hn hc)
  rwa [show n-gap c n-1 = ⌊c * n⌋₊ by omega] at he

lemma near_error_identity {c : ℝ} {n : ℕ} (hn : 0 < n) (hc : Near c n) :
    (q n : ℝ) * ((F n ⌊c*n⌋₊ : ℝ) - n*line c n) =
      ((q n : ℝ) - 1) * ((1-c)*n - gap c n) +
      ((q n : ℝ)*gain n (gap c n) - gap c n) - (q n : ℝ)*((n%2 : ℕ) : ℝ)/2 := by
  have hq : (q n : ℝ) ≠ 0 := by exact_mod_cast (q_spec hn).1.ne'
  have ht : 54*gap c n ≤ n := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans
    (near_threshold hn hc)
  have hu : 2*((n/2 : ℕ) : ℝ) + ((n%2 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 2*(n/2)+n%2=n by omega)
  rw [near_value hn hc,Nat.cast_add,Nat.cast_sub (by omega),line]
  field_simp
  nlinarith [congrArg (fun x : ℝ => (q n : ℝ)*x) hu]

theorem near_error {c : ℝ} {n : ℕ} (hn : 0 < n) (hc : Near c n) :
    -1 < (F n ⌊c*n⌋₊ : ℝ) - n*line c n ∧
    (F n ⌊c*n⌋₊ : ℝ) - n*line c n ≤ premium n := by
  have hqp : (0 : ℝ) < q n := by exact_mod_cast (q_spec hn).1
  have hq : (2 : ℝ) ≤ q n := by exact_mod_cast q_two hn
  have hh := near_half hc
  obtain ⟨hl,hu⟩ := gap_bounds hn (by linarith) hc.1
  constructor
  · apply lt_of_mul_lt_mul_left _ hqp.le
    rw [near_error_identity hn hc]
    have h0 : (gap c n : ℝ)+1 ≤ (q n : ℝ)*(gain n (gap c n)+1 : ℝ) := by
      have hm := (Nat.lt_mul_div_succ (gap c n) (q_spec hn).1).trans_le (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (show gap c n/q n ≤ gain n (gap c n) from le_max_right _ _) 1))
      exact_mod_cast (show gap c n + 1 ≤ q n * (gain n (gap c n)+1) from hm)
    have hp : (q n : ℝ) * ((n%2 : ℕ) : ℝ) ≤ 2 := by
      by_cases he : 2 ∣ n
      · simp [Nat.mod_eq_zero_of_dvd he]
      · have := q_le hn (by decide : 0 < 2) he
        exact_mod_cast (show q n*(n%2) ≤ 2 by rw [show n%2 = 1 by omega]; omega)
    nlinarith [mul_pos (show (0 : ℝ) < q n - 1 by linarith) (sub_pos.mpr hl)]
  · apply le_of_mul_le_mul_left _ hqp
    rw [near_error_identity hn hc,premium]
    have he : (2 : ℝ)*q n*gain n (gap c n) + q n ≤ 2*gap c n + (q n : ℝ)*q n :=
      by exact_mod_cast gain_price hn (gap c n)
    have h1 : (q n : ℝ) * (1/(q n : ℝ)) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ (q n : ℝ)-1)]

end Gap361


namespace Gap361

def fits (n : ℕ) := slope n * (peakGap (q n)+1) ≤ n

lemma center_near {n : ℕ} (hn : 0 < n) (h : fits n) : Near (center n) n := by
  have hn' : (0 : ℝ) < n := by positivity
  have hm : (slope n : ℝ)*((peakGap (q n) : ℝ)+1) ≤ n := by
    unfold fits at h
    exact_mod_cast h
  unfold Near center
  have ht : (0 : ℝ) < ((peakGap (q n) : ℝ)+1)/n := by positivity
  refine ⟨by linarith,?_⟩
  rw [sub_sub_cancel,div_mul_eq_mul_div,div_le_iff₀ hn']
  linarith

lemma center_spec {n : ℕ} (hn : 0 < n) (h : fits n) :
    (1-center n)*n = (peakGap (q n) : ℝ)+1 ∧ gap (center n) n = peakGap (q n) := by
  have he : (1-center n)*n = (peakGap (q n) : ℝ)+1 := by
    rw [center,sub_sub_cancel,div_mul_cancel₀ _ (by positivity)]
  have hc := center_near hn h
  obtain ⟨h1,h2⟩ := gap_bounds hn (by linarith [near_half hc]) hc.1
  rw [he] at h1 h2
  have hl : gap (center n) n < peakGap (q n)+1 := by exact_mod_cast h1
  have hu : peakGap (q n)+1 ≤ gap (center n) n+1 := by exact_mod_cast h2
  exact ⟨he,by omega⟩

theorem near_peak {n : ℕ} (hn : 0 < n) (h : fits n) :
    (F n ⌊center n*n⌋₊ : ℝ) - n*line (center n) n = premium n := by
  have hqp : (0 : ℝ) < q n := by exact_mod_cast (q_spec hn).1
  have h1 : (q n : ℝ) * (1/(q n : ℝ)) = 1 := by field_simp
  have h2 : (2 : ℝ)*peakGap (q n)+q n = (q n : ℝ)*q n :=
    by exact_mod_cast (peak_identity (q_spec hn).1).1
  have h3 : (gain n (peakGap (q n)) : ℝ)+1 = q n := by exact_mod_cast gain_peak hn
  obtain ⟨h4,h5⟩ := center_spec hn h
  apply mul_left_cancel₀ hqp.ne'
  rw [near_error_identity hn (center_near hn h),h4,h5,premium]
  nlinarith

/-- A progression preserving both the nondivisor and any specified period. -/
lemma same_q {n : ℕ} (hn : 0 < n) (k : ℕ) : q (n+n*(q n*k)) = q n := by
  let m := n + n*(q n*k)
  have hm : 0 < m := by unfold m; omega
  have hq := q_spec hn
  have hmiss : ¬q n ∣ m := by
    have hd : q n ∣ n*(q n*k) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact fun h => hq.2 ((Nat.dvd_add_iff_left hd).mpr h)
  apply le_antisymm (q_le hm hq.1 hmiss)
  apply q_le hn (q_spec hm).1
  exact fun h => (q_spec hm).2 (dvd_add h (dvd_mul_of_dvd_left h _))

end Gap361


namespace Gap361
open Finset

variable {b : ℕ} {A T W : Finset ℕ}

lemma tri_pos (hb : 0 < b) : 0 < tri b := by
  have h := tri_large b
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he] at h
  omega

lemma just_over (h : ∀ x ∈ A, 1 ≤ x) (ha : A.card = tri b+1)
    (hs : ∑ x ∈ A, x ≤ b+1) : A = Icc 1 (tri b+1) ∧ (∑ x ∈ A, x) = b+1 := by
  have hm : b < ∑ x ∈ A, x := lt_of_not_ge fun he => by have := card_tri h he; omega
  refine ⟨?_,by omega⟩
  have hc : (Icc 1 (tri b+1)).card = tri b+1 := by simp
  by_contra hh
  have h1 : ¬ A ⊆ Icc 1 (tri b+1) :=
    fun he => hh (eq_of_subset_of_card_le he (by omega))
  have h2 : ¬ Icc 1 (tri b+1) ⊆ A :=
    fun he => hh (eq_of_subset_of_card_le he (by omega)).symm
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h2
  have hl := h x hx
  have := mem_Icc.mp hy
  rw [mem_Icc] at hx'
  have hn : y ∉ A.erase x := fun he => hy' (mem_of_mem_erase he)
  have hu : ∑ t ∈ insert y (A.erase x), t ≤ b := by
    have hv : x + ∑ t ∈ A.erase x, t = ∑ t ∈ A, t := add_sum_erase A id hx
    rw [sum_insert hn]
    omega
  have hp : ∀ t ∈ insert y (A.erase x), 1 ≤ t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|he
    · omega
    · exact h t (mem_of_mem_erase he)
  have he := card_tri hp hu
  rw [card_insert_of_notMem hn,card_erase_add_one hx] at he
  omega

def cross (A T : Finset ℕ) := (A \ T).image fun x => x + ∑ y ∈ T, y

lemma cross_card (hT : T ⊆ A) : (cross A T).card = A.card - T.card := by
  rw [cross,card_image_of_injective _ (fun x y e => add_right_cancel e),card_sdiff_of_subset hT]

lemma cross_subset (he : ¬ Escapes b A W)
    (hT : T ⊆ A) (hs : ∑ t ∈ T, t ≤ b)
    (hmax : ∀ B ⊆ A, ∑ t ∈ B, t ≤ b → B.card ≤ T.card) : cross A T ⊆ W := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hxA,hxT⟩ := mem_sdiff.mp hx
  have hu := insert_subset hxA hT
  have high : b < ∑ t ∈ insert x T, t := by
    by_contra! h
    have := hmax _ hu h
    rw [card_insert_of_notMem hxT] at this
    omega
  have low : ∑ t ∈ insert x T, t ≤ b+x := by rw [sum_insert hxT]; omega
  rw [← sum_insert hxT (f:=fun y : ℕ => y)]
  exact of_not_not fun h => he ⟨_,hu,high,⟨_,hxA,low⟩,h⟩

lemma cross_sum (hT : T ⊆ A) (h : cross A T = W) :
    (∑ w ∈ W, w) + (∑ t ∈ T, t) = (∑ x ∈ A, x) + W.card * ∑ t ∈ T, t := by
  have hc : (A \ T).card = W.card := by rw [← h,cross_card hT,card_sdiff_of_subset hT]
  have hu : (∑ t ∈ A \ T, t) + (∑ t ∈ T, t) = ∑ t ∈ A, t := sum_sdiff hT
  conv_lhs => rw [← h,cross,sum_image (fun x _ y _ he => add_right_cancel he)]
  rw [sum_add_distrib,sum_const,smul_eq_mul,hc]
  omega

lemma blocked_seed (ha : A ⊆ Icc 1 b) (he : ¬ Escapes b A W)
    (hh : tri b + W.card ≤ A.card) :
    A.card = tri b + W.card ∧
    ∃ T ⊆ A, (∑ t ∈ T, t) ≤ b ∧ T.card = tri b ∧ cross A T = W := by
  let L := A.powerset.filter fun T => ∑ x ∈ T, x ≤ b
  have hL : L.Nonempty := ⟨∅,by simp [L]⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image L card hL
  obtain ⟨hs,hu⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp hs
  have hl := card_tri (fun x hx => (mem_Icc.mp (ha (ht' hx))).1) hu
  have hc := cross_subset he ht' hu (fun B hB hsum =>
    hm B (mem_filter.mpr ⟨mem_powerset.mpr hB,hsum⟩))
  have hle := card_le_card hc
  have hd := cross_card ht'
  exact ⟨by omega,T,ht',hu,by omega,eq_of_subset_of_card_le hc (by omega)⟩

lemma exchange_blocked {x : ℕ} (ha : A ⊆ Icc 1 b) (he : ¬ Escapes b A W)
    (hh : A.card = tri b + W.card) (hT : T ⊆ A) (hs : (∑ t ∈ T, t) ≤ b)
    (ht : T.card = tri b) (hw : cross A T = W)
    (hx : x ∈ A \ T) (hmin : ∀ z ∈ A \ T, x ≤ z) :
    ∀ y ∈ T, (∑ t ∈ insert x (T.erase y), t) ≤ b ∧ cross A (insert x (T.erase y)) = W := by
  intro y hy
  obtain ⟨hxA,hxT⟩ := mem_sdiff.mp hx
  have hx' : x ∉ T.erase y := fun h => hxT (mem_of_mem_erase h)
  have hy' := (mem_Icc.mp (ha (hT hy))).1
  let U := insert x (T.erase y)
  have hU : U ⊆ A := insert_subset hxA (erase_subset _ _ |>.trans hT)
  have hc : U.card = tri b := by
    rw [show U = insert x (T.erase y) from rfl,card_insert_of_notMem hx',card_erase_add_one hy,ht]
  have hsum : y + ∑ t ∈ T.erase y, t = ∑ t ∈ T, t := add_sum_erase T id hy
  have hu : (∑ t ∈ U, t) = x + ∑ t ∈ T.erase y, t := sum_insert hx'
  have hl : (∑ t ∈ U, t) ≤ b := by
    by_contra! hb
    have hz : (∑ t ∈ U, t) ∈ W :=
      of_not_not fun hn => he ⟨U,hU,hb,⟨x,hxA,by omega⟩,hn⟩
    rw [← hw] at hz
    obtain ⟨z,hz',hg⟩ := mem_image.mp hz
    have := hmin z hz'
    omega
  have hsub := cross_subset he hU hl (fun B hB hsum =>
    (card_tri (fun z hz => (mem_Icc.mp (ha (hB hz))).1) hsum).trans_eq hc.symm)
  have := cross_card hU
  have hle : W.card ≤ (cross A U).card := by omega
  exact ⟨hl,eq_of_subset_of_card_le hsub hle⟩

end Gap361


namespace Gap361
open Finset

variable {b : ℕ} {A T W : Finset ℕ}

lemma cross_equal_sum {U : Finset ℕ} (hT : T ⊆ A) (hU : U ⊆ A)
    (hw : cross A T = W) (hu : cross A U = W) (hh : 1 < W.card) :
    (∑ t ∈ T, t) = ∑ t ∈ U, t := by
  have he := cross_sum hT hw
  have he' := cross_sum hU hu
  have h : ∀ z : ℕ, W.card*z = (W.card-1)*z + z := by
    intro z
    rw [← Nat.succ_mul,show (W.card-1).succ = W.card by omega]
  rw [h] at he he'
  exact Nat.eq_of_mul_eq_mul_left (show 0 < W.card-1 by omega) (by omega)

lemma lone_hole (hb : 0 < b) (ha : A ⊆ Icc 1 b) (he : ¬ Escapes b A W)
    (hh : A.card = tri b + W.card) (hT : T ⊆ A) (hs : (∑ t ∈ T, t) ≤ b)
    (ht : T.card = tri b) (hw : cross A T = W) : W.card ≤ 1 := by
  by_contra! h
  have hd : (A \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hT]; omega)
  have ht' : T.Nonempty := card_pos.mp (ht.symm ▸ tri_pos hb)
  let x := (A \ T).min' hd
  have hx : x ∈ A \ T := min'_mem _ hd
  obtain ⟨y,hy⟩ := ht'
  have hxc := mem_sdiff.mp hx
  have hne : x ∉ T.erase y := fun hm => hxc.2 (mem_of_mem_erase hm)
  have hu := (exchange_blocked ha he hh hT hs ht hw hx
    (fun z hz => min'_le _ _ hz) _ hy).2
  have hU : insert x (T.erase y) ⊆ A := insert_subset hxc.1 ((erase_subset _ _).trans hT)
  have hs' := cross_equal_sum hT hU hw hu h
  have hsy : y + ∑ t ∈ T.erase y, t = ∑ t ∈ T, t := add_sum_erase T id hy
  rw [sum_insert hne] at hs'
  have hxy : x = y := by omega
  exact hxc.2 (hxy.symm ▸ hy)

lemma lone_form (hb : 0 < b) (ha : A ⊆ Icc 1 b) (he : ¬ Escapes b A W)
    (hh : A.card = tri b + W.card) (hT : T ⊆ A) (hs : (∑ t ∈ T, t) ≤ b)
    (ht : T.card = tri b) (hw : cross A T = W) (h1 : W.card = 1) :
    A = Icc 1 (tri b+1) ∧ (∑ t ∈ A, t) = b+1 ∧ W = {b+1} := by
  have hd : (A \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hT]; omega)
  let x := (A \ T).min' hd
  have hx : x ∈ A \ T := min'_mem _ hd
  obtain ⟨hxa,hxt⟩ := mem_sdiff.mp hx
  have heq : insert x T = A := eq_of_subset_of_card_le (insert_subset hxa hT)
    (by rw [card_insert_of_notMem hxt]; omega)
  have hn : A.Nonempty := ⟨x,hxa⟩
  let y := A.min' hn
  have hy : y ∈ A := min'_mem _ hn
  have hy' : ∑ z ∈ A.erase y, z ≤ b := by
    by_cases e : y = x
    · rw [← heq,e,erase_insert hxt]
      exact hs
    have hym : y ∈ T := (mem_insert.mp (show y ∈ insert x T by rwa [heq])).resolve_left e
    have hswap := exchange_blocked ha he hh hT hs ht hw hx (fun z hz => min'_le _ _ hz) y hym
    rw [← heq,erase_insert_of_ne (Ne.symm e)]
    exact hswap.1
  have hmin : ∀ z ∈ A.erase y, y < z := by
    intro z hz
    obtain ⟨hne,hm⟩ := mem_erase.mp hz
    exact lt_of_le_of_ne (min'_le _ _ hm) hne.symm
  have hyp := (mem_Icc.mp (ha hy)).1
  have hn1 : 1 ∉ A.erase y := fun h => by have := hmin _ h; omega
  have hj := just_over (A:=insert 1 (A.erase y)) (b:=b)
    (by
      intro z hz
      rcases mem_insert.mp hz with rfl|h
      · omega
      · exact (mem_Icc.mp (ha (mem_of_mem_erase h))).1)
    (by rw [card_insert_of_notMem hn1,card_erase_add_one hy]; omega)
    (by rw [sum_insert hn1]; omega)
  have h2 : 2 ∈ insert 1 (A.erase y) := by
    rw [hj.1]
    exact mem_Icc.mpr ⟨by omega,by have := tri_pos hb; omega⟩
  have h3 := hmin 2 ((mem_insert.mp h2).resolve_left (by decide))
  have h4 : insert 1 (A.erase y) = A := by
    rw [show (1:ℕ) = y by omega]
    exact insert_erase hy
  rw [h4] at hj
  refine ⟨hj.1,hj.2,?_⟩
  have hv : b+1 ∈ W := by
    rw [← hw,cross,← hj.2]
    refine mem_image.mpr ⟨x,hx,?_⟩
    exact (sum_insert hxt (f:=id)).symm.trans (by rw [heq]; rfl)
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simpa using h1.le)).symm

theorem blocked (hb : 0 < b) (ha : A ⊆ Icc 1 b) (he : ¬ Escapes b A W)
    (hh : tri b + W.card ≤ A.card) :
    (A.card = tri b ∧ (∑ t ∈ A, t) ≤ b ∧ W = ∅) ∨
    (A = Icc 1 (tri b+1) ∧ (∑ t ∈ A, t) = b+1 ∧ W = {b+1}) := by
  obtain ⟨hf,T,ht,hs,hc,hw⟩ := blocked_seed ha he hh
  have h := lone_hole hb ha he hf ht hs hc hw
  by_cases h0 : W.card = 0
  · have e : T = A := eq_of_subset_of_card_le ht (by omega)
    rw [e] at hs
    exact .inl ⟨by omega,hs,card_eq_zero.mp h0⟩
  · exact .inr (lone_form hb ha he hf ht hs hc hw (by omega))

end Gap361


namespace Gap361
open Finset

def inverseLimit (n b : ℕ) := cost b (depth b (gain n b))

def Pattern (n b : ℕ) (A W : Finset ℕ) :=
  A ⊆ Icc 1 b ∧ (
    (gain n b = tri b ∧ A.card = tri b ∧ (∑ x ∈ A, x) ≤ b ∧ W = ∅) ∨
    (gain n b = b/q n ∧ A = mults (q n) b ∧ W = ∅) ∨
    (gain n b = tri b ∧ A = Icc 1 (tri b+1) ∧ (∑ x ∈ A, x) = b+1 ∧ W = {b+1}))

def Realized (n b : ℕ) (A W : Finset ℕ) :=
  ∃ S ⊆ Icc 1 (n-b-1), Good n S ∧ S.card = F n (n-b-1) ∧ S ∩ Icc 1 b = A ∧ holes n b S = W

variable {n b d : ℕ} {A W : Finset ℕ}

lemma inverse_moving (hb : 0 < b) (ht : inverseLimit n b ≤ n) :
    F n (n-b-1) = n/2-b + gain n b := by
  have hl : 54*b ≤ n := (Nat.mul_le_mul_right b (le_max_left _ _)).trans ht
  have hp : 0 < gain n b := (tri_pos hb).trans_le (le_max_left _ _)
  apply moving (by omega)
  apply le_trans _ ht
  apply Nat.mul_le_mul_right
  apply max_le_max_left
  have he : 2*b/(gain n b+1) ≤ 2*b/gain n b := Nat.div_le_div_left (by omega) hp
  unfold steps depth
  omega

lemma strict_other (hb : 0 < b) (hn : 0 < n) :
    b/(q n+1) < gain n b := by
  by_contra! h
  have hr := tri_pos hb
  have hl := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp h
  have hu := Nat.lt_mul_div_succ b (q_spec hn).1
  have hg : b/q n ≤ gain n b := le_max_right _ _
  have hg' : tri b ≤ gain n b := le_max_left _ _
  have hd : gain n b < q n := by
    nlinarith [Nat.mul_le_mul_left (q n) hg]
  have := tri_large b
  have ht := Nat.mul_le_mul hg' (show tri b+2 ≤ q n+1 by omega)
  nlinarith

lemma modular_pattern (hb : 0 < b) (hn : 0 < n) (hd : 0 < d) (hdn : ¬ d ∣ n)
    (ha : A ⊆ mults d b) (hl : gain n b + W.card ≤ A.card) :
    gain n b = b/q n ∧ A = mults (q n) b ∧ W = ∅ := by
  have hu := card_le_card ha
  rw [mults_card hd] at hu
  have hq := q_le hn hd hdn
  have he : d = q n := by
    by_contra he
    have hh : b/d ≤ b/(q n+1) := Nat.div_le_div_left (by omega) (by omega)
    have := strict_other hb hn
    omega
  subst d
  have hg : b/q n ≤ gain n b := le_max_right _ _
  exact ⟨by omega,eq_of_subset_of_card_le ha (by rw [mults_card hd]; omega),
    card_eq_zero.mp (by omega)⟩

theorem pattern_of_optimal (hb : 0 < b) (ht : inverseLimit n b ≤ n)
    (hr : Realized n b A W) : Pattern n b A W := by
  obtain ⟨S,hs,hg,hc,rfl,rfl⟩ := hr
  have h54 : 54*b ≤ n := (Nat.mul_le_mul_right b (le_max_left _ _)).trans ht
  rw [inverse_moving hb ht] at hc
  have hu := capacity hs hg
  have hbig : gain n b + (holes n b S).card ≤ (S ∩ Icc 1 b).card := by omega
  have hp := tri_pos hb
  have hg' : tri b ≤ gain n b := le_max_left _ _
  refine ⟨inter_subset_right,?_⟩
  by_cases he : Escapes b (S ∩ Icc 1 b) (holes n b S)
  · obtain ⟨d,hd,hdn,hsub⟩ := force_from_escape hg ht (by omega) he
      (depth_bound (by omega) hbig le_rfl)
    exact .inr (.inl (modular_pattern hb (by omega) hd hdn hsub hbig))
  · rcases blocked hb inter_subset_right he (by omega) with h|h
    · exact .inl ⟨by omega,h⟩
    · have h1 := h.1
      have h2 := h.2.2
      rw [h1,h2,Nat.card_Icc,card_singleton] at hbig
      exact .inr (.inr ⟨by omega,h⟩)

lemma interval_profile {j : ℕ} (hj : b ≤ j) (h : 2*j < n)
    (ha : A ⊆ Icc 1 b) (hs : (∑ t ∈ A, t) ≤ j)
    (he : F n (n-b-1) = n/2-j + A.card) : Realized n b A (Ioc b j) := by
  let Y := Icc (n-n/2) (n-j-1)
  have hA : ∀ T ⊆ A, ∑ t ∈ T, t ≤ j := fun T hT => (sum_le_sum_of_subset hT).trans hs
  have hg : Good n A := by
    intro T hT
    have := hA T (mem_powerset.mp hT)
    omega
  have hex : Good n (A ∪ Y) := by
    apply extend hg
    · intro x hx; have := mem_Icc.mp hx; omega
    · intro x hx T hT; have := mem_Icc.mp hx; have := hA T hT; omega
  have hd : Disjoint A Y := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_Icc.mp (ha hx)
    have := mem_Icc.mp hy
    omega
  refine ⟨A ∪ Y,union_subset (ha.trans (Icc_subset_Icc le_rfl (by omega)))
    (Icc_subset_Icc (by omega) (by omega)),hex,?_,?_,?_⟩
  · rw [he,card_union_of_disjoint hd]
    unfold Y
    rw [Nat.card_Icc]
    omega
  · ext x
    have hx : x ∈ A → 1 ≤ x ∧ x ≤ b := fun h => mem_Icc.mp (ha h)
    simp only [Y,mem_inter,mem_Icc,mem_union]
    grind
  · ext x
    have hx : x ∈ A → 1 ≤ x ∧ x ≤ b := fun h => mem_Icc.mp (ha h)
    have hy : n-x ∈ A → 1 ≤ n-x ∧ n-x ≤ b := fun h => mem_Icc.mp (ha h)
    simp only [holes,Y,mem_filter,mem_Ioc,mem_union,mem_Icc]
    grind

theorem optimal_of_pattern (hb : 0 < b) (ht : inverseLimit n b ≤ n)
    (hp : Pattern n b A W) : Realized n b A W := by
  have h54 : 54*b ≤ n := (Nat.mul_le_mul_right b (le_max_left _ _)).trans ht
  have hn : 0 < n := by omega
  have hf := inverse_moving hb ht
  obtain ⟨ha,h⟩ := hp
  rcases h with ⟨hg,hc,hs,rfl⟩ | ⟨hg,rfl,rfl⟩ | ⟨hg,hc,hs,rfl⟩
  · have := interval_profile (j:=b) le_rfl (by omega : 2*b < n) ha hs (by omega)
    simpa using this
  · obtain ⟨S,h1,h2,h3,h4⟩ := modular_witness (by omega : 2*b < n)
      (q_spec hn).1 (q_spec hn).2
    have he := capacity h1 h2
    rw [h3,mults_card (q_spec hn).1] at he
    exact ⟨S,h1,h2,by omega,h3,card_eq_zero.mp (by omega)⟩
  · have hc' : A.card = tri b+1 := by rw [hc]; simp
    have hW : Ioc b (b+1) = ({b+1} : Finset ℕ) := by
      ext x
      simp only [mem_Ioc,mem_singleton]
      omega
    rw [← hW]
    exact interval_profile (by omega) (by omega) ha hs.le (by omega)

/-- A necessary and sufficient description of every realizable pair
(initial segment, empty middle pairs) of an optimal set. -/
theorem profiles (hb : 0 < b) (ht : inverseLimit n b ≤ n) :
    Realized n b A W ↔ Pattern n b A W :=
  ⟨pattern_of_optimal hb ht,optimal_of_pattern hb ht⟩

end Gap361


namespace Gap361
open Finset

def Short (n : ℕ) (S : Finset ℕ) :=
  ∀ T ⊆ S, T.card ≤ 3 → n ≠ ∑ z ∈ T, z

variable {n b x y : ℕ} {S T : Finset ℕ}

lemma short_step (hs : Short n S) (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (hp : 0 < x) (hp' : 0 < y)
    (hl : b < x+y) (hu : x+y ≤ n/2) (hw : x+y ∉ holes n b S) : x+y ∈ S := by
  by_contra h
  have hn : n-(x+y) ∈ S := of_not_not fun hbad =>
    hw (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,h,hbad⟩)
  have h1 : x ≠ n-(x+y) := by omega
  have h2 : y ≠ n-(x+y) := by omega
  apply hs {x,y,n-(x+y)} (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hn)))
  · simp [hne,h1,h2]
  · simp [hne,h1,h2]
    omega

lemma fresh_pair (hb : T ⊆ Icc 1 (n-b-1)) (ht : 4 ≤ T.card) (hn : ∑ z ∈ T, z = n) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u+v ≤ n/2 ∧ u+v ∉ T ∧
      (b+1 < u+v ∨ ∃ t ∈ T, T.erase t ⊆ Icc 1 b) := by
  have h0 : T.Nonempty := card_pos.mp (by omega)
  let t := T.max' h0
  have hT : t ∈ T := max'_mem _ h0
  have hcard := card_erase_add_one hT
  have h1 : (T.erase t).Nonempty := card_pos.mp (by omega)
  let z := (T.erase t).max' h1
  have hz' : z ∈ T.erase t := max'_mem _ h1
  have hz : z ∈ T := mem_of_mem_erase hz'
  have hzt : z < t := lt_of_le_of_ne (le_max' _ _ hz) (mem_erase.mp hz').1
  have hh := card_erase_add_one hz'
  let R := (T.erase t).erase z
  have hr : 1 < R.card := by unfold R; omega
  have hxy : ∃ x ∈ R, ∃ y ∈ R, x < y := by
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hr
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨u,hu,v,hv,h⟩
    · exact ⟨v,hv,u,hu,h⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hxy
  have hsub : R ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have hx' := hsub hx
  have hy' := hsub hy
  have hyz : y < z := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hy)) (mem_erase.mp hy).1
  have hxp := (mem_Icc.mp (hb hx')).1
  have sumle : x + y + z + t ≤ n := by
    have hm : {x,y,z,t} ⊆ T :=
      insert_subset hx' (insert_subset hy' (insert_subset hz (singleton_subset_iff.mpr hT)))
    have hs := sum_le_sum_of_subset (f:=id) hm
    simp only [sum_insert,mem_insert,mem_singleton,hxy.ne,hyz.ne,hzt.ne,(hxy.trans hyz).ne,
      (hyz.trans hzt).ne,(hxy.trans (hyz.trans hzt)).ne,or_self,not_false_eq_true,
      sum_singleton,id_eq] at hs
    omega
  have high : ∀ s : ℕ, z < s → (b+1 < s ∨ ∃ t ∈ T, T.erase t ⊆ Icc 1 b) := by
    intro s hs
    by_cases he : b < z
    · exact .inl (by omega)
    · right
      refine ⟨t,hT,?_⟩
      intro a ha
      have hl := (mem_Icc.mp (hb (mem_of_mem_erase ha))).1
      have hu : a ≤ z := le_max' _ _ ha
      exact mem_Icc.mpr (by omega)
  have gap : ∀ s : ℕ, z < s → s ≠ t → s ∉ T := by
    intro s hs he hm
    have hu : s ≤ z := le_max' _ _ (mem_erase.mpr ⟨he,hm⟩)
    omega
  by_cases hl : x+t ≤ n/2
  · exact ⟨x,hx',t,hT,by omega,hl,gap _ (by omega) (by omega),high _ (by omega)⟩
  by_cases he : y+z = t
  · exact ⟨x,hx',z,hz,by omega,by omega,gap _ (by omega) (by omega),high _ (by omega)⟩
  · exact ⟨y,hy',z,hz,by omega,by omega,gap _ (by omega) he,high _ (by omega)⟩

lemma compress_shorter (ht : T ⊆ S) (he : ∑ z ∈ T, z = n)
    (hx : x ∈ T) (hy : y ∈ T) (hh : x ≠ y) (ho : x+y ∉ T) (hz : x+y ∈ S) :
    ∃ U ⊆ S, U.card < T.card ∧ ∑ z ∈ U, z = n := by
  let B := (T.erase x).erase y
  have hy' : y ∈ T.erase x := mem_erase.mpr ⟨hh.symm,hy⟩
  have hb : B ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have hne : x+y ∉ B := fun h => ho (hb h)
  refine ⟨insert (x+y) B,insert_subset hz (hb.trans ht),?_,?_⟩
  · have := card_erase_add_one hx
    have h : B.card + 1 = (T.erase x).card := card_erase_add_one hy'
    rw [card_insert_of_notMem hne]
    omega
  · have h1 : x + ∑ t ∈ T.erase x, t = ∑ t ∈ T, t := add_sum_erase T id hx
    have h2 : y + ∑ t ∈ B, t = ∑ t ∈ T.erase x, t := add_sum_erase _ id hy'
    rw [sum_insert hne]
    omega

end Gap361


namespace Gap361
open Finset

variable {n b : ℕ} {S T : Finset ℕ}

lemma profile_holes (hp : Pattern n b (S ∩ Icc 1 b) (holes n b S)) :
    holes n b S ⊆ {b+1} := by
  rcases hp.2 with h|h|h
  · rw [h.2.2.2]; exact empty_subset _
  · rw [h.2.2]; exact empty_subset _
  · rw [h.2.2.2]

lemma profile_exception (hs : S ⊆ Icc 1 (n-b-1))
    (hp : Pattern n b (S ∩ Icc 1 b) (holes n b S))
    (ht : T ⊆ S) (he : ∑ z ∈ T, z = n)
    (hm : ∃ t ∈ T, T.erase t ⊆ Icc 1 b) :
    S ∩ Icc 1 b = mults (q n) b ∧ holes n b S = ∅ := by
  obtain ⟨t,ht',hh⟩ := hm
  have hu : T.erase t ⊆ S ∩ Icc 1 b := subset_inter ((erase_subset _ _).trans ht) hh
  have hl := sum_le_sum_of_subset (f:=fun x : ℕ => x) hu
  have hy := mem_Icc.mp (hs (ht ht'))
  have hx : t + ∑ z ∈ T.erase t, z = ∑ z ∈ T, z := add_sum_erase _ id ht'
  rcases hp.2 with h|h|h
  · have := h.2.2.1
    omega
  · exact h.2
  · have h1 := h.2.2.1
    have h2 : b+1 ∈ holes n b S := by rw [h.2.2.2]; simp
    have h3 := (mem_filter.mp h2).2.2
    exact False.elim (h3 (by rw [show n-(b+1) = t by omega]; exact ht ht'))

lemma short_good (hs : S ⊆ Icc 1 (n-b-1))
    (hp : Pattern n b (S ∩ Icc 1 b) (holes n b S)) (hsht : Short n S) : Good n S := by
  intro B hB hb
  let K := S.powerset.filter fun T => (∑ x ∈ T, x) = n
  have hk : K.Nonempty := ⟨B,mem_filter.mpr ⟨hB,hb.symm⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image K card hk
  obtain ⟨ht,he⟩ := mem_filter.mp hT
  have ht' := mem_powerset.mp ht
  have h4 : 4 ≤ T.card := by
    by_contra! h
    exact hsht T ht' (by omega) he.symm
  obtain ⟨x,hx,y,hy,hne,hle,hout,hcase⟩ := fresh_pair (ht'.trans hs) h4 he
  have hx' := mem_Icc.mp (hs (ht' hx))
  have hy' := mem_Icc.mp (hs (ht' hy))
  have hyx : x+y ∈ S := by
    rcases hcase with h|h
    · apply short_step (b:=b) hsht (ht' hx) (ht' hy) hne hx'.1 hy'.1 (by omega) hle
      intro hh
      have := mem_singleton.mp (profile_holes hp hh)
      omega
    · obtain ⟨ha,hw⟩ := profile_exception hs hp ht' he h
      by_cases hb : b < x+y
      · exact short_step hsht (ht' hx) (ht' hy) hne hx'.1 hy'.1 hb hle (by simp [hw])
      · have div : ∀ z ∈ T, z ≤ b → q n ∣ z := by
          intro z hz hu
          have h1 := (mem_Icc.mp (hs (ht' hz))).1
          have hz' : z ∈ S ∩ Icc 1 b := mem_inter.mpr ⟨ht' hz,mem_Icc.mpr ⟨h1,hu⟩⟩
          rw [ha] at hz'
          exact (mem_filter.mp hz').2
        have hz : x+y ∈ mults (q n) b := mem_filter.mpr ⟨mem_Icc.mpr (by omega),
          dvd_add (div _ hx (by omega)) (div _ hy (by omega))⟩
        rw [← ha] at hz
        exact (mem_inter.mp hz).1
  obtain ⟨U,hu,hlt,hue⟩ := compress_shorter ht' he hx hy hne hout hyx
  exact (not_le_of_gt hlt) (hmin U (mem_filter.mpr ⟨mem_powerset.mpr hu,hue⟩))

lemma capacity_lower {n b : ℕ} (S : Finset ℕ) :
    (S ∩ Icc 1 b).card + (n/2-b) ≤ S.card + (holes n b S).card := by
  let U := S \ Icc 1 b
  have hsub : Ioc b (n/2) ⊆ U.image (label n) ∪ holes n b S := by
    intro x hx
    have := mem_Ioc.mp hx
    by_cases h : x ∈ S
    · exact mem_union_left _ (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨h,
        by rw [mem_Icc]; omega⟩,by unfold label; omega⟩)
    by_cases h' : n-x ∈ S
    · exact mem_union_left _ (mem_image.mpr ⟨n-x,mem_sdiff.mpr ⟨h',
        by rw [mem_Icc]; omega⟩,by unfold label; omega⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h,h'⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at h
  have h1 : (U.image (label n)).card ≤ U.card := card_image_le
  have h2 : U.card + (S ∩ Icc 1 b).card = S.card := card_sdiff_add_card_inter _ _
  omega

lemma count_pattern (hn : 0 < n) (hp : Pattern n b (S ∩ Icc 1 b) (holes n b S)) :
    (S ∩ Icc 1 b).card = gain n b + (holes n b S).card := by
  rcases hp.2 with h|h|h
  · rw [h.1,h.2.1,h.2.2.2,card_empty,add_zero]
  · rw [h.1,h.2.1,h.2.2,card_empty,add_zero,mults_card (q_spec hn).1]
  · rw [h.1,h.2.1,h.2.2.2,card_singleton,Nat.card_Icc,Nat.add_sub_cancel]

/-- A complete recognition criterion for the maximizing sets. -/
theorem local_optimality (hb : 0 < b) (ht : inverseLimit n b ≤ n)
    (hs : S ⊆ Icc 1 (n-b-1)) :
    (Good n S ∧ S.card = F n (n-b-1)) ↔
    (Short n S ∧ Pattern n b (S ∩ Icc 1 b) (holes n b S)) := by
  constructor
  · rintro ⟨hg,hc⟩
    exact ⟨fun T hT _ => hg T (mem_powerset.mpr hT),
      pattern_of_optimal hb ht ⟨S,hs,hg,hc,rfl,rfl⟩⟩
  · rintro ⟨h,hp⟩
    have hg := short_good hs hp h
    have h54 : 54*b ≤ n := (Nat.mul_le_mul_right b (le_max_left _ _)).trans ht
    have := count_pattern (by omega) hp
    have := capacity_lower (n:=n) (b:=b) S
    refine ⟨hg,le_antisymm (feasible hs hg) ?_⟩
    rw [inverse_moving hb ht]
    omega

end Gap361


namespace Gap361
open Finset

def safe (n : ℕ) (S : Finset ℕ) : Bool := decide (n ∉ replay n 0 S n)

def trim (n : ℕ) : Finset ℕ → List ℕ → Finset ℕ
  | A, [] => A
  | A, x::xs => if safe n (A ∪ xs.toFinset) then trim n (insert x A) xs else trim n A xs

def conflict (n : ℕ) (A U : Finset ℕ) := trim n A (U.sort (· ≤ ·)) \ A

variable {n m x : ℕ} {A U S J : Finset ℕ}

lemma safe_iff (hs : S ⊆ Icc 1 (n-1)) : safe n S = true ↔ Good n S := by
  obtain ⟨T,hT⟩ := trace_exists n 0 S n
  have he : S ⊆ T := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hs hx)
    by_contra ho
    have := (hT.free x hx hl (by omega) ho).1
    omega
  simp only [safe,decide_eq_true_eq,hT.sums,le_refl,true_and]
  constructor
  · intro h B hb e
    exact h ⟨B,(mem_powerset.mp hb).trans he,e.symm⟩
  · rintro hg ⟨B,hb,e⟩
    exact hg B (mem_powerset.mpr (hb.trans hT.sub)) e.symm

lemma trim_spec (xs : List ℕ) (hs : A ∪ xs.toFinset ⊆ Icc 1 (n-1))
    (hb : ¬Good n (A ∪ xs.toFinset)) :
    A ⊆ trim n A xs ∧ trim n A xs ⊆ A ∪ xs.toFinset ∧ ¬Good n (trim n A xs) ∧
      ∀ x ∈ trim n A xs \ A, Good n ((trim n A xs).erase x) := by
  induction xs generalizing A with
  | nil => simpa [trim] using hb
  | cons y ys ih =>
    rw [List.toFinset_cons,union_insert] at hs hb ⊢
    rw [trim]
    split
    next h =>
      rw [← insert_union] at hs hb
      obtain ⟨h1,h2,h3,h4⟩ := ih hs hb
      refine ⟨(subset_insert _ _).trans h1,by rw [insert_union] at h2; exact h2,h3,?_⟩
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
      by_cases e : x = y
      · subst x
        rw [insert_union] at hs h2
        have hg := (safe_iff ((subset_insert _ _).trans hs)).mp h
        apply mono_good hg
        intro z hz
        exact (mem_insert.mp (h2 (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
      · exact h4 x (mem_sdiff.mpr ⟨hx1,by simp [e,hx2]⟩)
    next h =>
      have hsub := (subset_insert y (A ∪ ys.toFinset)).trans hs
      obtain ⟨h1,h2,h3,h4⟩ := ih hsub (mt (safe_iff hsub).mpr h)
      exact ⟨h1,h2.trans (subset_insert _ _),h3,h4⟩

lemma conflict_spec (hs : A ∪ U ⊆ Icc 1 (n-1)) (hb : ¬ Good n (A ∪ U)) :
    conflict n A U ⊆ U ∧ ¬ Good n (A ∪ conflict n A U) ∧
      ∃ B, conflict n A U ⊆ B ∧ (∑ x ∈ B, x) = n := by
  have h := trim_spec (n:=n) (A:=A) (U.sort (· ≤ ·)) (by rwa [sort_toFinset])
    (by rwa [sort_toFinset])
  rw [sort_toFinset] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  let T := trim n A (U.sort (· ≤ ·))
  have he : A ∪ conflict n A U = T := union_sdiff_of_subset h1
  rw [he]
  refine ⟨?_,h3,?_⟩
  · intro x hx
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (h2 hx1)).resolve_left hx2
  · change ¬ ∀ B ∈ T.powerset, n ≠ ∑ x ∈ B, x at h3
    push Not at h3
    obtain ⟨B,hB,he⟩ := h3
    refine ⟨B,?_,he.symm⟩
    intro x hx
    by_contra h
    apply h4 _ hx B _ he
    exact mem_powerset.mpr (fun z hz => mem_erase.mpr
      ⟨by rintro rfl; contradiction,mem_powerset.mp hB hz⟩)

lemma conflict_width (hs : A ∪ U ⊆ Icc 1 (n-1)) (hb : ¬ Good n (A ∪ U))
    (hu : ∀ x ∈ U, m < x) : (conflict n A U).card ≤ n/(m+1) := by
  obtain ⟨hj,_,B,hb',he⟩ := conflict_spec hs hb
  have hl : (∑ _x ∈ conflict n A U, (m+1)) ≤ ∑ x ∈ conflict n A U, x :=
    sum_le_sum fun x hx => hu x (hj hx)
  rw [sum_const,smul_eq_mul] at hl
  exact (Nat.le_div_iff_mul_le (by omega)).mpr
    ((hl.trans (sum_le_sum_of_subset hb')).trans_eq he)

end Gap361


namespace Gap361
open Finset

def earlier (J : Finset ℕ) (x : ℕ) := J.filter (· < x)
def through (J : Finset ℕ) (x : ℕ) := J.filter (· ≤ x)
def keep (J : Finset ℕ) (x : ℕ) (A : Finset ℕ) := A ∪ earlier J x
def rest (J : Finset ℕ) (x : ℕ) (U : Finset ℕ) := U \ through J x

def levels (n : ℕ) : ℕ → Finset ℕ → Finset ℕ → Finset ℕ
  | 0, A, U => if safe n (A ∪ U) then range (A ∪ U).card else ∅
  | r+1, A, U =>
    if safe n (A ∪ U) then range (A ∪ U).card
    else
      let J := conflict n A U
      J.biUnion fun x => levels n r (keep J x A) (rest J x U)

def splitValue (n N m : ℕ) :=
  ((Icc 1 m).powerset.biUnion fun A => levels n (N-m) A (Ioc m N)).card

variable {n N m r x i : ℕ} {A U S J : Finset ℕ}

lemma rest_sub (J : Finset ℕ) (x : ℕ) (U : Finset ℕ) : rest J x U ⊆ U := sdiff_subset

lemma child_subset (h : J ⊆ U) (A : Finset ℕ) (x : ℕ) :
    keep J x A ∪ rest J x U ⊆ A ∪ U :=
  union_subset (union_subset subset_union_left ((filter_subset _ J).trans
    (h.trans subset_union_right))) ((rest_sub _ _ _).trans subset_union_right)

lemma rest_card (h : J ⊆ U) (x : ℕ) :
    (rest J x U).card + (through J x).card = U.card :=
  card_sdiff_add_card_eq_card ((filter_subset _ J).trans h)

lemma through_pos (hx : x ∈ J) : 0 < (through J x).card :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩

lemma rest_lt (h : J ⊆ U) (hx : x ∈ J) : (rest J x U).card < U.card := by
  have := rest_card h x
  have := through_pos hx
  omega

lemma force_branch (ha : A ⊆ S) (hs : S ⊆ A ∪ U) (hb : ¬ J ⊆ S) :
    ∃ x ∈ J, keep J x A ⊆ S ∧ S ⊆ keep J x A ∪ rest J x U := by
  have hd : (J \ S).Nonempty := sdiff_nonempty.mpr hb
  let x := (J \ S).min' hd
  obtain ⟨hx,ho⟩ := mem_sdiff.mp (min'_mem (J \ S) hd)
  change x ∈ J at hx
  change x ∉ S at ho
  refine ⟨x,hx,union_subset ha ?_,?_⟩
  · intro y hy
    obtain ⟨hy',hlt⟩ := mem_filter.mp hy
    by_contra he
    have hle : x ≤ y := min'_le _ _ (mem_sdiff.mpr ⟨hy',he⟩)
    omega
  · intro y hy
    rcases mem_union.mp (hs hy) with hh|hh
    · exact mem_union_left _ (mem_union_left _ hh)
    by_cases h : y ∈ through J x
    · obtain ⟨hy',hle⟩ := mem_filter.mp h
      have hne : y ≠ x := fun e => ho (e ▸ hy)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy',by omega⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hh,h⟩)

lemma all_safe (h : Good n (A ∪ U)) :
    i ∈ range (A ∪ U).card ↔ ∃ S, A ⊆ S ∧ S ⊆ A ∪ U ∧ Good n S ∧ i < S.card := by
  rw [mem_range]
  constructor
  · exact fun hi => ⟨_,subset_union_left,Subset.rfl,h,hi⟩
  · rintro ⟨S,_,hs,_,hi⟩
    exact hi.trans_le (card_le_card hs)

theorem levels_spec (hs : A ∪ U ⊆ Icc 1 (n-1)) (hr : U.card ≤ r) :
    i ∈ levels n r A U ↔ ∃ S, A ⊆ S ∧ S ⊆ A ∪ U ∧ Good n S ∧ i < S.card := by
  induction r generalizing A U with
  | zero =>
    rw [levels]
    split
    next h => exact all_safe ((safe_iff hs).mp h)
    next h =>
      have he : U = ∅ := card_eq_zero.mp (by omega)
      subst U
      rw [union_empty] at hs h ⊢
      simp only [notMem_empty,false_iff]
      rintro ⟨S,ha,_,hg,_⟩
      exact h ((safe_iff hs).mpr (mono_good hg ha))
  | succ r ih =>
    rw [levels]
    split
    next h => exact all_safe ((safe_iff hs).mp h)
    next h =>
      let J := conflict n A U
      obtain ⟨hj,hbad,_⟩ := conflict_spec hs (mt (safe_iff hs).mpr h)
      have step : ∀ x ∈ J,
          i ∈ levels n r (keep J x A) (rest J x U) ↔
          ∃ S, keep J x A ⊆ S ∧ S ⊆ keep J x A ∪ rest J x U ∧ Good n S ∧ i < S.card := by
        intro x hx
        exact ih ((child_subset hj _ _).trans hs) (Nat.le_of_lt_succ ((rest_lt hj hx).trans_le hr))
      change i ∈ J.biUnion (fun x => levels n r (keep J x A) (rest J x U)) ↔ _
      rw [mem_biUnion]
      constructor
      · rintro ⟨x,hx,hi⟩
        obtain ⟨S,h1,h2,h3,h4⟩ := (step x hx).mp hi
        exact ⟨S,subset_union_left.trans h1,h2.trans (child_subset hj _ _),h3,h4⟩
      · rintro ⟨S,h1,h2,h3,h4⟩
        have hn : ¬J ⊆ S := fun he => hbad (mono_good h3 (union_subset h1 he))
        obtain ⟨x,hx,hl,hu⟩ := force_branch h1 h2 hn
        exact ⟨x,hx,(step x hx).mpr ⟨S,hl,hu,h3,h4⟩⟩

lemma split_spec (hn : 0 < n) (hN : N < n) (hm : m ≤ N) : splitValue n N m = F n N := by
  let U := Ioc m N
  have hu : U ⊆ Icc 1 N := by
    intro x hx
    have := mem_Ioc.mp hx
    exact mem_Icc.mpr (by omega)
  have hsub : ∀ A ∈ (Icc 1 m).powerset, A ∪ U ⊆ Icc 1 N :=
    fun A ha => union_subset ((mem_powerset.mp ha).trans (Icc_subset_Icc le_rfl hm)) hu
  have eq : ((Icc 1 m).powerset.biUnion fun A => levels n (N-m) A U) = range (F n N) := by
    ext i
    rw [mem_biUnion,mem_range]
    constructor
    · rintro ⟨A,ha,hl⟩
      have hv := (hsub A ha).trans (Icc_subset_Icc le_rfl (show N ≤ n-1 by omega))
      obtain ⟨S,_,h1,h2,h3⟩ := (levels_spec hv (by simp [U])).mp hl
      exact h3.trans_le (feasible (h1.trans (hsub A ha)) h2)
    · intro hi
      obtain ⟨S,hs,hg,he⟩ := attained hn N
      let A := S ∩ Icc 1 m
      have ha : A ∈ (Icc 1 m).powerset := mem_powerset.mpr inter_subset_right
      have hv := (hsub A ha).trans (Icc_subset_Icc le_rfl (show N ≤ n-1 by omega))
      refine ⟨A,ha,(levels_spec hv (by simp [U])).mpr ⟨S,inter_subset_left,?_,hg,by omega⟩⟩
      intro x hx
      have := mem_Icc.mp (hs hx)
      rcases le_or_gt x m with hl|hl
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩)
      · exact mem_union_right _ (mem_Ioc.mpr ⟨hl,this.2⟩)
  exact (congrArg card eq).trans (card_range _)

end Gap361


namespace Gap361
open Finset

def atPos (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0

def row (k : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | s+1 =>
    let xs := row k s
    (∑ i ∈ range k, atPos xs i) :: xs

def cap (k s : ℕ) := atPos (row k s) 0

variable {k s : ℕ}

lemma cap_zero (k : ℕ) : cap k 0 = 1 := rfl

lemma row_entry (k s i : ℕ) :
    atPos (row k s) i = if i ≤ s then cap k (s-i) else 0 := by
  induction s generalizing i with
  | zero => cases i <;> simp [row,atPos,cap_zero]
  | succ s ih =>
    cases i with
    | zero => simp [cap]
    | succ i => simpa [row,atPos] using ih i

lemma cap_step (k s : ℕ) :
    cap k (s+1) = ∑ i ∈ range k, if i ≤ s then cap k (s-i) else 0 := by
  change (∑ i ∈ range k, atPos (row k s) i) = _
  simp_rw [row_entry]

lemma cap_increase (hk : 0 < k) (s : ℕ) : cap k s ≤ cap k (s+1) := by
  rw [cap_step]
  have h := single_le_sum (f:=fun i => if i ≤ s then cap k (s-i) else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  simpa using h

lemma cap_pos (hk : 0 < k) (s : ℕ) : 0 < cap k s := by
  induction s with
  | zero => exact Nat.one_pos
  | succ s ih => exact ih.trans_le (cap_increase hk _)

lemma cap_next (k s : ℕ) :
    cap (k+1) (s+2) + (if k ≤ s then cap (k+1) (s-k) else 0) = 2 * cap (k+1) (s+1) := by
  let f := fun i => if i ≤ s then cap (k+1) (s-i) else 0
  have he : cap (k+1) (s+1) = (∑ i ∈ range k, f i) + f k := by
    rw [cap_step,sum_range_succ]
  have ht : cap (k+1) (s+2) = (∑ i ∈ range k, f i) + cap (k+1) (s+1) := by
    rw [cap_step,sum_range_succ']
    simp [f]
  change cap (k+1) (s+2) + f k = _
  omega

lemma cap_double (hk : 0 < k) (s : ℕ) : cap k (s+1) ≤ 2*cap k s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  cases s with
  | zero =>
    rw [cap_step,cap_zero,sum_range_succ']
    simp [cap_zero]
  | succ s =>
    have h := cap_next j s
    exact le_trans (Nat.le_add_right _ _) h.le

lemma cap_shift (hk : 0 < k) (s t : ℕ) : cap k (s+t) ≤ 2^t*cap k s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc,pow_succ',mul_assoc]
    exact (cap_double hk _).trans (Nat.mul_le_mul_left _ ih)

theorem cap_binary (hk : 0 < k) (s : ℕ) : cap k s ≤ 2^s := by
  simpa only [zero_add,cap_zero,mul_one] using cap_shift hk 0 s

lemma cap_loss (hk : 0 < k) (s : ℕ) :
    cap k (s+k+1) + cap k s = 2*cap k (s+k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := cap_next j (s+j)
  simp only [if_pos (Nat.le_add_left j s),Nat.add_sub_cancel] at h
  exact h

/-- One conflict of width k costs at most a k-step Fibonacci recurrence.
Even the weaker block-by-block comparison holds for every shift. -/
theorem cap_block (hk : 0 < k) (s : ℕ) : cap k (s+k) ≤ (2^k-1)*cap k s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.add_succ,cap_step]
  calc
    _ ≤ ∑ i ∈ range (j+1), 2^(j-i) * cap (j+1) s := by
      apply sum_le_sum
      intro i hi
      have h : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [if_pos (by omega),show s+j-i = s+(j-i) by omega]
      exact cap_shift (Nat.succ_pos _) _ _
    _ = (2^(j+1)-1)*cap (j+1) s := by
      rw [← sum_mul]
      have h : (∑ i ∈ range (j+1), 2^(j-i)) = 2^(j+1)-1 := by
        rw [show (∑ i ∈ range (j+1), 2^(j-i)) =
            ∑ i ∈ range (j+1), (2:ℕ)^i from sum_range_reflect (fun i => (2:ℕ)^i) (j+1)]
        have h : ∀ u, (∑ i ∈ range u, (2:ℕ)^i) + 1 = 2^u := by
          intro u
          induction u with
          | zero => simp
          | succ u ih => rw [sum_range_succ,pow_succ]; omega
        have := h (j+1)
        omega
      rw [h]

theorem cap_packed (hk : 0 < k) (s j : ℕ) :
    cap k (s + j*k) ≤ (2^k-1)^j * 2^s := by
  induction j with
  | zero => simpa using cap_binary hk s
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,pow_succ',mul_assoc]
    exact (cap_block hk _).trans (Nat.mul_le_mul_left _ ih)

end Gap361


namespace Gap361
open Finset

def terminals (n : ℕ) : ℕ → Finset ℕ → Finset ℕ → ℕ
  | 0, _, _ => 1
  | r+1, A, U =>
    if safe n (A ∪ U) then 1
    else
      let J := conflict n A U
      max 1 (∑ x ∈ J, terminals n r (keep J x A) (rest J x U))

def treeCount (n N m : ℕ) :=
  ∑ A ∈ (Icc 1 m).powerset, terminals n (N-m) A (Ioc m N)

def parts (n m : ℕ) := max 1 (n/(m+1))
def treePrice (n N m : ℕ) := 2^m * cap (parts n m) (N-m)

def place (J : Finset ℕ) (x : ℕ) := (through J x).card - 1

variable {n N m k r x y : ℕ} {A U J : Finset ℕ}

lemma place_lt (hx : x ∈ J) : place J x < J.card := by
  have hl : (through J x).card ≤ J.card := card_filter_le _ _
  have := through_pos hx
  unfold place
  omega

lemma place_strict (hx : x ∈ J) (hy : y ∈ J) (he : x < y) : place J x < place J y := by
  have hh : through J x ⊆ through J y := by
    intro a ha
    obtain ⟨ha',hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha',by omega⟩
  have hl : (through J x).card < (through J y).card := by
    apply card_lt_card
    refine ⟨hh,fun h => ?_⟩
    have ht := (mem_filter.mp (h (mem_filter.mpr ⟨hy,le_rfl⟩))).2
    omega
  have := through_pos hx
  unfold place
  omega

lemma place_inj (J : Finset ℕ) : Set.InjOn (place J) ↑J := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((place_strict hx hy h).ne he)
  · exact h
  · exact False.elim ((place_strict hy hx h).ne he.symm)

lemma child_sum (hJ : J ⊆ U) (hk : J.card ≤ k) :
    (∑ x ∈ J, cap k (rest J x U).card) ≤ cap k U.card := by
  rcases Nat.eq_zero_or_pos U.card with hu|hu
  · have hj : J = ∅ := card_eq_zero.mp (by have := card_le_card hJ; omega)
    simp [hj]
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  let f := fun i => if i ≤ s then cap k (s-i) else 0
  have sub : J.image (place J) ⊆ range k := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr ((place_lt hx).trans_le hk)
  have hh : (∑ x ∈ J, cap k (rest J x U).card) = ∑ i ∈ J.image (place J), f i := by
    rw [sum_image (place_inj J)]
    apply sum_congr rfl
    intro x hx
    have := rest_card hJ x
    have := through_pos hx
    unfold f place
    rw [if_pos (by omega),show s-((through J x).card-1) = (rest J x U).card by omega]
  rw [hh,hs,cap_step]
  exact sum_le_sum_of_subset sub

theorem terminal_bound (r : ℕ) (hk : 0 < k) (hm : n/(m+1) ≤ k)
    (hs : A ∪ U ⊆ Icc 1 (n-1)) (hu : ∀ x ∈ U, m < x) :
    terminals n r A U ≤ cap k U.card := by
  induction r generalizing A U with
  | zero => exact cap_pos hk _
  | succ r ih =>
    rw [terminals]
    split
    · exact cap_pos hk _
    next h =>
      let J := conflict n A U
      have hb := mt (safe_iff hs).mpr h
      have hJ : J ⊆ U := (conflict_spec hs hb).1
      have hwidth : J.card ≤ k := (conflict_width hs hb hu).trans hm
      apply max_le (cap_pos hk _)
      apply le_trans _ (child_sum hJ hwidth)
      apply sum_le_sum
      intro x _
      exact ih ((child_subset hJ _ x).trans hs) (fun y hy => hu y (rest_sub _ _ _ hy))

theorem tree_cost (hN : N < n) (hm : m ≤ N) :
    treeCount n N m ≤ treePrice n N m := by
  have hs : Ioc m N ⊆ Icc 1 (n-1) := by
    intro x hx
    have := mem_Ioc.mp hx
    exact mem_Icc.mpr (by omega)
  calc
    _ ≤ ∑ _A ∈ (Icc 1 m).powerset, cap (parts n m) (Ioc m N).card := by
      apply sum_le_sum
      intro A hA
      exact terminal_bound _ (show 0 < parts n m by unfold parts; omega)
        (show n/(m+1) ≤ parts n m from le_max_right _ _)
        (union_subset ((mem_powerset.mp hA).trans (Icc_subset_Icc le_rfl (by omega))) hs)
        (fun x hx => (mem_Ioc.mp hx).1)
    _ = _ := by simp [sum_const,smul_eq_mul,treePrice]

theorem width_mono {j : ℕ} (h : j ≤ k) (s : ℕ) : cap j s ≤ cap k s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    cases s with
    | zero => exact le_rfl
    | succ s =>
      rw [cap_step,cap_step]
      refine le_trans ?_ (sum_le_sum_of_subset (range_mono h))
      apply sum_le_sum
      intro i _
      split
      · exact ih _ (by omega)
      · exact le_rfl

theorem tree_packed (n N m k j : ℕ) (hw : parts n m ≤ k) (hj : j*k ≤ N-m) :
    treePrice n N m ≤ 2^m * ((2^k-1)^j * 2^(N-m-j*k)) := by
  apply Nat.mul_le_mul_left
  apply (width_mono hw (N-m)).trans
  have hk : 0 < k := lt_of_lt_of_le (show 0 < parts n m by unfold parts; omega) hw
  have hh := cap_packed hk (N-m-j*k) j
  rwa [Nat.sub_add_cancel hj] at hh

end Gap361


namespace Gap361
open Finset

variable {k : ℕ}

lemma cap_sum (hk : 0 < k) (s : ℕ) :
    cap k (s+k) = ∑ j ∈ range k, cap k (s+j) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.add_succ,cap_step,← sum_range_reflect (fun j => cap (l+1) (s+j)) (l+1)]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [if_pos (by omega),show s+l-j = s+(l+1-1-j) by omega]

lemma cap_decay (hk : 0 < k) (s j : ℕ) :
    cap k (s+k+j) + 2^j*cap k s ≤ 2^j*cap k (s+k) + cap k s := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := cap_loss hk (s+j)
    rw [show s+j+k = s+k+j by omega] at hh
    have hl := monotone_nat_of_le_succ (cap_increase hk) (Nat.le_add_right s j)
    rw [← add_assoc,pow_succ',mul_assoc,mul_assoc]
    omega

lemma pow_sum (k : ℕ) : (∑ i ∈ range k, (2:ℕ)^i) = 2^k-1 := by
  have h : ∀ u, (∑ i ∈ range u, (2:ℕ)^i) + 1 = 2^u := by
    intro u
    induction u with
    | zero => simp
    | succ u ih => rw [sum_range_succ,pow_succ]; omega
  have := h k
  omega

def doubleCost (k : ℕ) := (2^k-1)^2 + k - (2^k-1)

theorem two_blocks (hk : 0 < k) (s : ℕ) :
    cap k (s+2*k) ≤ doubleCost k * cap k s := by
  have hs := sum_le_sum (s:=range k) (fun j _ => cap_decay hk s j)
  rw [sum_add_distrib,sum_add_distrib,← cap_sum hk (s+k),← sum_mul,← sum_mul,
    pow_sum,sum_const,smul_eq_mul,card_range] at hs
  have hh := Nat.mul_le_mul_left (2^k-1) (cap_block hk s)
  rw [doubleCost,Nat.sub_mul,add_mul,pow_two,mul_assoc,show s+2*k = s+k+k by omega]
  omega

lemma double_strict (hk : 2 ≤ k) : doubleCost k < (2^k-1)^2 := by
  have he : k+2 ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hp : 0 < (2^k-1)^2 := pow_pos (by omega) _
  unfold doubleCost
  omega

theorem pack_two (hk : 0 < k) (s j : ℕ) :
    cap k (s+j*(2*k)) ≤ doubleCost k ^ j * 2^s := by
  induction j with
  | zero => simpa using cap_binary hk s
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,pow_succ',mul_assoc]
    exact (two_blocks hk _).trans (Nat.mul_le_mul_left _ ih)

end Gap361


namespace Gap361
open Finset

def bestCut (n N : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let m := bestCut n N j
    if treePrice n N m ≤ treePrice n N (j+1) then m else j+1

lemma bestCut_le (n N j : ℕ) : bestCut n N j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [bestCut]
    split <;> omega

lemma bestCut_spec (n N : ℕ) {j m : ℕ} (h : m ≤ j) :
    treePrice n N (bestCut n N j) ≤ treePrice n N m := by
  induction j generalizing m with
  | zero => simp [show m = 0 by omega,bestCut]
  | succ j ih =>
    rw [bestCut]
    split
    next he =>
      rcases Nat.eq_or_lt_of_le h with rfl|hl
      · exact he
      · exact ih (by omega)
    next he =>
      rcases Nat.eq_or_lt_of_le h with rfl|hl
      · exact le_rfl
      · exact (le_of_not_ge he).trans (ih (by omega))

def wordPrice (n b L : ℕ) :=
  ∑ u ∈ Ioc L (radius n b), ∑ a ∈ Icc u (radius n b),
    coeff (min b (n-b-1)) a * coeff (n/2-b) (a-u)

lemma wordPrice_eq (n b L : ℕ) : (trials n b L).card = wordPrice n b L := by
  rw [trials_count,wordPrice]
  simp_rw [coeff_eq]

def direct (n N b : ℕ) : Prop :=
  threshold n b ≤ n ∨ N ≤ tri (n-1) ∨ min b N ≤ seed n b ∨ radius n b ≤ seed n b

instance (n N b : ℕ) : Decidable (direct n N b) := by unfold direct; infer_instance

def solveGap (n N b : ℕ) :=
  if threshold n b ≤ n then n/2-b + gain n b
  else if N ≤ tri (n-1) then N
  else if min b N ≤ seed n b ∨ radius n b ≤ seed n b then n/2-b + seed n b
  else
    let m := bestCut n N N
    if wordPrice n b (seed n b) ≤ treePrice n N m then
      n/2-b + seed n b + correction n b (seed n b)
    else splitValue n N m

def result (n N : ℕ) :=
  if n = 0 then 0 else if n ≤ N then N-(n+1)/2 else solveGap n N (n-N-1)

def work (n N : ℕ) :=
  let b := n-N-1
  let m := bestCut n N N
  if N ≥ n ∨ direct n N b then 0
  else if wordPrice n b (seed n b) ≤ treePrice n N m then (trials n b (seed n b)).card
  else treeCount n N m

variable {n N b : ℕ}

lemma pass_initial {u : ℕ} (h : passes n b u = true) : u ≤ min b (n-b-1) := by
  obtain ⟨a,ha,A,hA,_⟩ := of_decide_eq_true h
  obtain ⟨h1,h2⟩ := mem_picks.mp hA
  have h3 := card_le_card h1
  have h4 := (mem_Icc.mp ha).1
  simp only [initial,Nat.card_Icc,Nat.add_sub_cancel] at h3
  omega

lemma no_correction {L : ℕ} (h : min b (n-b-1) ≤ L ∨ radius n b ≤ L) :
    correction n b L = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨h1,h2⟩ := mem_filter.mp hu
  have := (mem_Ioc.mp h1).1
  have := pass_initial h2
  have := pass_cap h2
  omega

lemma solveGap_eq (hn : 0 < n) (hN : N < n) (hb : n-b-1 = N) :
    solveGap n N b = F n N := by
  have hr := (recover hn le_rfl (seed_le hn b)).symm
  rw [hb] at hr
  rw [solveGap]
  split
  next h =>
    have he := moving hn h
    rw [hb] at he
    exact he.symm
  split
  next h =>
    have hu := full_cap hn hN
    have hl := low_tri hn N
    omega
  split
  next h =>
    rw [no_correction (by rwa [hb]),add_zero] at hr
    exact hr
  dsimp only
  split
  · exact hr
  · exact split_spec hn hN (bestCut_le _ _ _)

theorem result_exact (n N : ℕ) : F n N = result n N := by
  rw [result]
  split
  next h => subst n; exact zero_case _
  split
  next h => exact above (by omega) h
  next h => exact (solveGap_eq (by omega) (by omega) (by omega)).symm

theorem work_bound (hN : N < n) {m : ℕ} (hm : m ≤ N) :
    work n N ≤ min (tests n (n-N-1) (seed n (n-N-1))) (treePrice n N m) := by
  let b := n-N-1
  let j := bestCut n N N
  have ht : treePrice n N j ≤ treePrice n N m := bestCut_spec _ _ hm
  have hp : (trials n b (seed n b)).card = wordPrice n b (seed n b) := wordPrice_eq _ _ _
  have h : (if N ≥ n ∨ direct n N b then 0
      else if wordPrice n b (seed n b) ≤ treePrice n N j then (trials n b (seed n b)).card
      else treeCount n N j) ≤ min (tests n b (seed n b)) (treePrice n N m) := by
    split
    · exact Nat.zero_le _
    next he =>
      have hth : ¬ threshold n b ≤ n := fun ha => he (.inr (.inl ha))
      rw [tests,if_neg hth]
      split
      · omega
      · have hc : treeCount n N j ≤ treePrice n N j := tree_cost hN (bestCut_le _ _ _)
        omega
  exact h

theorem work_gap (hN : N < n) :
    (work n N = 0 ∨ n < budget (n-N-1)) ∧ work n N ≤ 2^(7*(n-N-1)) := by
  have hw := (work_bound hN (le_refl N)).trans (min_le_left _ _)
  have hc := complexity (show 0 < n by omega) (n-N-1) (seed n (n-N-1))
  omega

theorem work_blocks (hN : N < n) {m k j : ℕ} (hm : m ≤ N) (hk : parts n m ≤ k)
    (hj : j*k ≤ N-m) :
    work n N ≤ 2^m * ((2^k-1)^j * 2^(N-m-j*k)) :=
  ((work_bound hN hm).trans (min_le_right _ _)).trans (tree_packed _ _ _ _ _ hk hj)

theorem work_double (hN : N < n) {m k j : ℕ} (hm : m ≤ N) (hk : parts n m ≤ k)
    (hj : j*(2*k) ≤ N-m) :
    work n N ≤ 2^m * (doubleCost k ^ j * 2^(N-m-j*(2*k))) := by
  have hw := (work_bound hN hm).trans (min_le_right _ _)
  apply hw.trans
  apply Nat.mul_le_mul_left
  apply (width_mono hk (N-m)).trans
  have h : 0 < k := by unfold parts at hk; omega
  have hl := pack_two h (N-m-j*(2*k)) j
  rwa [Nat.sub_add_cancel hj] at hl

end Gap361

namespace Gap361.Cover
open Finset

def base (n : ℕ) := Nat.sqrt (Nat.sqrt n)
def mass (n : ℕ) := n / base n + 1
def limit (a : ℕ) := 16*a^2 + 1

variable {n a d l : ℕ}

lemma base_bounds (n : ℕ) : base n ^ 4 ≤ n ∧ n < (base n + 1)^4 := by
  have h1 := Nat.sqrt_le (Nat.sqrt n)
  have h2 := Nat.sqrt_le n
  have h3 := Nat.lt_succ_sqrt (Nat.sqrt n)
  have h4 := Nat.lt_succ_sqrt n
  unfold base
  constructor
  · rw [show 4 = 2*2 from rfl, pow_mul,pow_two,pow_two]
    exact (Nat.mul_le_mul h1 h1).trans h2
  · rw [show 4 = 2*2 from rfl, pow_mul,pow_two,pow_two]
    exact h4.trans_le (Nat.mul_le_mul h3 h3)

lemma base_pos (hn : 0 < n) : 0 < base n := by
  have h := (base_bounds n).2
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh] at h
  simp at h
  omega

lemma width_left (hn : 0 < n) : n < mass n * base n := Nat.lt_mul_div_succ n (base_pos hn) |>.trans_eq (by unfold mass; ring)

lemma width_right (hn : 0 < n) : mass n ≤ limit (base n) * base n := by
  let a := base n
  have ha : 0 < a := base_pos hn
  have h : n < (2*a)^4 := (base_bounds n).2.trans_le (Nat.pow_le_pow_left (by unfold a; omega) 4)
  have hh : n / a < limit a * a := by
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    exact h.trans_le (by unfold limit; nlinarith)
  exact hh

lemma base_sq (hn : 0 < n) : base n ^ 2 ≤ mass n := by
  have ha := base_pos hn
  have h : base n^2 * base n ≤ n := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right ha (by decide : 3 ≤ 4)).trans (base_bounds n).1
  exact ((Nat.le_div_iff_mul_le ha).mpr h).trans (Nat.le_succ _)

lemma base_mass (hn : 0 < n) : base n ≤ mass n := by
  have ha := base_pos hn
  exact (show base n ≤ base n ^ 2 by nlinarith).trans (base_sq hn)

lemma mass_pos (n : ℕ) : 0 < mass n := Nat.succ_pos _

lemma sq_limit (a : ℕ) : a^2 ≤ limit a := by unfold limit; omega
lemma self_limit (a : ℕ) : a ≤ limit a := by unfold limit; nlinarith

def reach (G : ℕ → Finset ℕ) (R : Finset ℕ) := R.biUnion G

def exposed (C : Finset ℕ) (a : ℕ) (G : ℕ → Finset ℕ) (B : Finset ℕ) :=
  C.filter fun y => a ≤ (G y \ B).card

def shave (C : Finset ℕ) (a d : ℕ) (G : ℕ → Finset ℕ) (R : Finset ℕ) :=
  let B := reach G R
  if d ≤ B.card then B else B ∪ exposed C a G B

variable {C S R B : Finset ℕ} {G : ℕ → Finset ℕ}

lemma reach_sub (h : ∀ x, G x ⊆ C) (R : Finset ℕ) : reach G R ⊆ C := by
  intro y hy
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
  exact h x hx

lemma shave_sub (h : ∀ x, G x ⊆ C) (a d : ℕ) (R : Finset ℕ) :
    shave C a d G R ⊆ C := by
  unfold shave
  dsimp only
  split
  · exact reach_sub h _
  · exact union_subset (reach_sub h _) (filter_subset _ _)

lemma pivots (G : ℕ → Finset ℕ) (S : Finset ℕ) (a l : ℕ) :
    ∃ R ⊆ S, R.card ≤ l ∧ (l*a ≤ (reach G R).card ∨ ∀ y ∈ S, (G y \ reach G R).card < a) := by
  induction l with
  | zero => exact ⟨∅,empty_subset _,by simp,Or.inl (by simp)⟩
  | succ l ih =>
    obtain ⟨R,hR,hc,hr⟩ := ih
    by_cases h : ∀ y ∈ S, (G y \ reach G R).card < a
    · exact ⟨R,hR,by omega,Or.inr h⟩
    push Not at h
    obtain ⟨y,hy,he⟩ := h
    have hh : l*a ≤ (reach G R).card := hr.resolve_right fun h => not_lt_of_ge he (h y hy)
    refine ⟨insert y R,insert_subset hy hR,(card_insert_le _ _).trans (by omega),Or.inl ?_⟩
    have eq : reach G (insert y R) = (G y \ reach G R) ∪ reach G R := by
      unfold reach; rw [biUnion_insert,sdiff_union_self_eq_union]
    rw [eq,card_union_of_disjoint sdiff_disjoint,Nat.succ_mul]
    omega

lemma shave_avoids (h : ∀ x ∈ S, ∀ y ∈ G x, y ∉ S) (hl : d ≤ l*a) (C : Finset ℕ) :
    ∃ R ⊆ S, R.card ≤ l ∧ Disjoint S (shave C a d G R) := by
  obtain ⟨R,hs,hc,hr⟩ := pivots G S a l
  have hb : Disjoint S (reach G R) := by
    apply disjoint_left.mpr
    intro y hy hw
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hw
    exact h x (hs hx) y he hy
  refine ⟨R,hs,hc,?_⟩
  unfold shave
  dsimp only
  split
  · exact hb
  next he =>
    refine disjoint_union_right.mpr ⟨hb,disjoint_left.mpr ?_⟩
    intro y hy hw
    have ha := (mem_filter.mp hw).2
    exact not_lt_of_ge ha ((hr.resolve_left fun hh => he (hl.trans hh)) _ hy)

end Gap361.Cover

namespace Gap361.Cover
open Finset

def high (C : Finset ℕ) (d : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, t => C.filter fun y => y ≤ t ∧ t-y ∈ C
  | j+1, t => C.filter fun x => x ≤ t ∧ 8*d ≤ (high C d j (t-x)).card

def link (C P T : Finset ℕ) (t y : ℕ) :=
  C.filter fun z => ∃ x ∈ T, x+y+z = t ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ y ∉ P ∧ z ∉ P

def spare (C O : Finset ℕ) (t : ℕ) :=
  (high C 0 0 t) \ (insert (t/2) (O ∪ O.image (t-·)))

variable {n a d j t x y z : ℕ} {C P T S R B O : Finset ℕ}

lemma high_sub (C : Finset ℕ) (d j t : ℕ) : high C d j t ⊆ C := by
  cases j <;> rw [high] <;> exact filter_subset _ _

lemma link_sub (C P T : Finset ℕ) (t y : ℕ) : link C P T t y ⊆ C := filter_subset _ _

lemma spare_mem (h : y ∈ spare C O t) :
    y ≤ t ∧ y ∈ C ∧ t-y ∈ C ∧ y ∉ O ∧ t-y ∉ O ∧ y ≠ t-y := by
  obtain ⟨hy,ho⟩ := mem_sdiff.mp h
  rw [high] at hy
  obtain ⟨hy',hle,hc⟩ := mem_filter.mp hy
  simp only [mem_insert,mem_union,not_or] at ho
  refine ⟨hle,hy',hc,ho.2.1,?_,by omega⟩
  intro hh
  exact ho.2.2 (mem_image.mpr ⟨_,hh,by omega⟩)

lemma spare_many (_hd : 0 < d) (ho : O.card ≤ 2*d + 1)
    (hs : 8*d ≤ (high C d 0 t).card) : d ≤ (spare C O t).card := by
  have hb := (card_insert_le (t/2) (O ∪ O.image (t-·))).trans
    (Nat.succ_le_succ (card_union_le _ _))
  have hi : (O.image (t-·)).card ≤ O.card := card_image_le
  have h := le_card_sdiff (insert (t/2) (O ∪ O.image (t-·))) (high C 0 0 t)
  rw [high] at hs
  unfold spare
  rw [high] at h ⊢
  omega

lemma link_avoids (hg : Good n S) (hp : P ⊆ S) (ht : T ⊆ S \ P)
    (he : t + ∑ z ∈ P, z = n) :
    ∀ y ∈ S, ∀ z ∈ link C P T t y, z ∉ S := by
  intro y hy z hz hs
  obtain ⟨_,x,hx,h0,h1,h2,h3,h4,h5⟩ := mem_filter.mp hz
  obtain ⟨hx',hxP⟩ := mem_sdiff.mp (ht hx)
  apply hg (insert x (insert y (insert z P))) (mem_powerset.mpr
    (insert_subset hx' (insert_subset hy (insert_subset hs hp))))
  rw [sum_insert (by simp [h1,h2,hxP]),sum_insert (by simp [h3,h4]),sum_insert h5]
  omega

def directed (C P T B : Finset ℕ) (t a : ℕ) :=
  C.sigma fun y => if a ≤ (link C P T t y \ B).card then ∅ else link C P T t y \ B

lemma directed_card (C P T B : Finset ℕ) (t a : ℕ) :
    (directed C P T B t a).card ≤ C.card * a := by
  rw [directed,card_sigma]
  apply le_trans _ (show ∑ _y ∈ C, a = C.card * a by simp).le
  apply sum_le_sum
  intro y _
  split
  · simp
  · omega

def arcs (C P T O : Finset ℕ) (t : ℕ) :=
  T.sigma fun x => spare C (insert x (O ∪ P)) (t-x)

def rotate (t : ℕ) (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨p.2,t-p.1-p.2⟩

lemma rotate_inj (ht : ∀ x ∈ T, x ≤ t) (C P O : Finset ℕ) :
    Set.InjOn (rotate t) ↑(arcs C P T O t) := by
  rintro ⟨x,y⟩ p ⟨x',y'⟩ q e
  obtain ⟨hx,hy⟩ := mem_sigma.mp p
  obtain ⟨hx',hy'⟩ := mem_sigma.mp q
  have h1 := ht _ hx
  have h2 := ht _ hx'
  have h3 := (spare_mem hy).1
  have h4 := (spare_mem hy').1
  dsimp only at h1 h2 h3 h4
  simp only [rotate,Sigma.mk.injEq,heq_eq_eq] at e
  simp only [Sigma.mk.injEq,heq_eq_eq]
  omega

lemma shave_progress (ha : 0 < a) (hd : 0 < d) (hn : C.card < d*a) (hp : P.card ≤ d)
    (ht : T ⊆ high C d 1 t) (hc : T.card = a^2) (R : Finset ℕ) :
    d ≤ (shave C a d (link C P T t) R).card := by
  have hs : ∀ x ∈ T, x ≤ t ∧ 8*d ≤ (high C d 0 (t-x)).card := by
    intro x hx
    have hx' := ht hx
    rw [high] at hx'
    exact (mem_filter.mp hx').2
  let G := link C P T t
  let B := reach G R
  let O := B ∪ exposed C a G B
  rw [shave]
  split
  · assumption
  change d ≤ O.card
  by_contra! ho
  have hl : T.card * d ≤ (arcs C P T O t).card := by
    rw [arcs,card_sigma]
    apply le_trans (by simp : T.card * d ≤ ∑ _x ∈ T, d)
    apply sum_le_sum
    intro x hx
    exact spare_many hd (by have := card_insert_le x (O ∪ P); have := card_union_le O P; omega)
      (hs x hx).2
  have hm : Set.MapsTo (rotate t) ↑(arcs C P T O t) ↑(directed C P T B t a) := by
    rintro ⟨x,y⟩ hy
    obtain ⟨hx,hy'⟩ := mem_sigma.mp hy
    obtain ⟨hl,hyc,hz,hyO,hzO,hne⟩ := spare_mem hy'
    simp only [mem_insert,mem_union,not_or] at hyO hzO
    have hu : ¬ a ≤ (link C P T t y \ B).card :=
      fun he => hyO.2.1 (mem_union_right _ (mem_filter.mpr ⟨hyc,he⟩))
    have hzb : t-x-y ∉ B := fun h => hzO.2.1 (mem_union_left _ h)
    change (⟨y,t-x-y⟩ : Σ _ : ℕ, ℕ) ∈ directed C P T B t a
    rw [directed,mem_sigma]
    refine ⟨hyc,?_⟩
    rw [if_neg hu]
    unfold link
    have heq : x+y+(t-x-y) = t := by
      change y ≤ t-x at hl
      have := (hs x hx).1
      omega
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hz,x,hx,heq,
      Ne.symm hyO.1,Ne.symm hzO.1,hne,hyO.2.2,hzO.2.2⟩,hzb⟩
  have h := (hl.trans (card_le_card_of_injOn (rotate t) hm
    (rotate_inj (fun x hx => (hs x hx).1) C P O))).trans (directed_card _ _ _ _ _ _)
  rw [hc,show a^2*d = d*a*a by ring] at h
  exact not_le_of_gt (Nat.mul_lt_mul_of_pos_right hn ha) h

end Gap361.Cover

namespace Gap361.Cover
open Finset

def thin (n : ℕ) (C : Finset ℕ) :=
  ∀ j ∈ range (base n), (high C (mass n) (j+1) n).card < 8*mass n

instance (n : ℕ) (C : Finset ℕ) : Decidable (thin n C) :=
  if h : C.card < 8*mass n then
    isTrue (fun _ _ => (card_le_card (high_sub _ _ _ _)).trans_lt h)
  else by unfold thin; infer_instance

def cut (n : ℕ) (C P T R : Finset ℕ) (i : ℕ) :=
  let t := n - ∑ z ∈ P, z
  if i = 0 then shave C (base n) (mass n) (link C P T t) R
  else high C (mass n) i t \ (P ∪ T)

def cuts (n : ℕ) (C : Finset ℕ) : Finset (Finset ℕ) :=
  let Q := ball C (limit (base n))
  Q.biUnion fun P => Q.biUnion fun T => Q.biUnion fun R =>
    (range (base n + 1)).image (cut n C P T R)

variable {n j t i : ℕ} {C S P T U R : Finset ℕ}

lemma cut_in (hp : P ∈ ball C (limit (base n))) (ht : T ∈ ball C (limit (base n)))
    (hr : R ∈ ball C (limit (base n))) (hi : i ≤ base n) :
    cut n C P T R i ∈ cuts n C := by
  exact mem_biUnion.mpr ⟨P,hp,mem_biUnion.mpr ⟨T,ht,mem_biUnion.mpr
    ⟨R,hr,mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩⟩⟩⟩

lemma cuts_sub (h : U ∈ cuts n C) : U ⊆ C := by
  obtain ⟨P,_,h⟩ := mem_biUnion.mp h
  obtain ⟨T,_,h⟩ := mem_biUnion.mp h
  obtain ⟨R,_,h⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rw [cut]
  split
  · exact shave_sub (link_sub _ _ _ _) _ _ _
  · exact sdiff_subset.trans (high_sub _ _ _ _)

lemma empty_ball (C : Finset ℕ) (l : ℕ) : ∅ ∈ ball C l :=
  mem_ball.mpr ⟨empty_subset _,by simp⟩

theorem descent (hn : 0 < n) (hc : C.card ≤ n) (hs : S ⊆ C) (hg : Good n S)
    (hp : P ⊆ S) (hj : P.card + j < base n) (he : t + ∑ z ∈ P, z = n)
    (hd : 8*mass n ≤ (high C (mass n) (j+1) t).card) :
    ∃ U ∈ cuts n C, mass n ≤ U.card ∧ Disjoint S U := by
  induction j using Nat.strong_induction_on generalizing t P with
  | _ j ih =>
    let H := high C (mass n) (j+1) t
    let A := (S \ P) ∩ H
    have hA : A ⊆ S \ P := inter_subset_left
    have hH : A ⊆ H := inter_subset_right
    have hPS : P ∈ ball C (limit (base n)) :=
      mem_ball.mpr ⟨hp.trans hs,le_trans (by omega) (self_limit _)⟩
    have hpd : P.card ≤ mass n := le_trans (by omega) (base_mass hn)
    have et : n - ∑ z ∈ P, z = t := by omega
    by_cases h : A.card < base n ^ 2
    · have hAc : A ∈ ball C (limit (base n)) :=
        mem_ball.mpr ⟨(hA.trans sdiff_subset).trans hs,h.le.trans (sq_limit _)⟩
      refine ⟨_,cut_in hPS hAc (empty_ball _ _) (by omega : j+1 ≤ base n),?_⟩
      have ee : cut n C P A ∅ (j+1) = H \ (P ∪ A) := by simp [cut,et,H]
      rw [ee]
      constructor
      · have := (card_union_le P A).trans (Nat.add_le_add hpd (h.le.trans (base_sq hn)))
        have := le_card_sdiff (P ∪ A) H
        change 8*mass n ≤ H.card at hd
        omega
      · apply disjoint_left.mpr
        intro x hx ho
        obtain ⟨hy,he'⟩ := mem_sdiff.mp ho
        have hxp : x ∉ P := fun hh => he' (mem_union_left _ hh)
        exact he' (mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,hxp⟩,hy⟩))
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq (not_lt.mp h)
    have hts := hT.trans hA
    have htc := hT.trans hH
    cases j with
    | zero =>
      obtain ⟨R,hr,hrc,hdis⟩ := shave_avoids (link_avoids (C:=C) hg hp hts he)
        (width_right hn) C
      have htb : T ∈ ball C (limit (base n)) :=
        mem_ball.mpr ⟨(hts.trans sdiff_subset).trans hs,hcard.trans_le (sq_limit _)⟩
      have hrb : R ∈ ball C (limit (base n)) := mem_ball.mpr ⟨hr.trans hs,hrc⟩
      refine ⟨_,cut_in hPS htb hrb (Nat.zero_le _),?_⟩
      have ee : cut n C P T R 0 = shave C (base n) (mass n) (link C P T t) R := by simp [cut,et]
      rw [ee]
      exact ⟨shave_progress (base_pos hn) (mass_pos n) (hc.trans_lt (width_left hn))
        hpd htc hcard R,hdis⟩
    | succ j =>
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [hcard]; exact pow_pos (base_pos hn) _)
      obtain ⟨hxS,hxP⟩ := mem_sdiff.mp (hts hx)
      have hh := htc hx
      unfold H at hh
      rw [high] at hh
      obtain ⟨_,hxt,hh'⟩ := mem_filter.mp hh
      exact ih j (by omega) (t:=t-x) (insert_subset hxS hp) (by rw [card_insert_of_notMem hxP]; omega)
        (by rw [sum_insert hxP]; omega) hh'

end Gap361.Cover

namespace Gap361.Cover
open Finset

def children (n : ℕ) (C : Finset ℕ) :=
  if thin n C then {C}
  else ((cuts n C).filter (fun U => mass n ≤ U.card)).image (C \ ·)

def grow (n : ℕ) : ℕ → Finset ℕ → Finset (Finset ℕ)
  | 0, C => {C}
  | l+1, C => (children n C).biUnion (grow n l)

def family (n N : ℕ) := grow n (base n) (Icc 1 N)

variable {n N l : ℕ} {C S U V : Finset ℕ}

lemma child_bound (h : U ∈ children n C) :
    U ⊆ C ∧ (thin n U ∨ U.card + mass n ≤ C.card) := by
  rw [children] at h
  split at h
  next ht =>
    obtain rfl := mem_singleton.mp h
    exact ⟨Subset.rfl,Or.inl ht⟩
  next =>
    obtain ⟨D,hd,rfl⟩ := mem_image.mp h
    obtain ⟨hD,hc⟩ := mem_filter.mp hd
    have := card_sdiff_add_card_eq_card (cuts_sub hD)
    exact ⟨sdiff_subset,Or.inr (by omega)⟩

lemma child_exists (hn : 0 < n) (hc : C.card ≤ n) (hs : S ⊆ C) (hg : Good n S) :
    ∃ U ∈ children n C, S ⊆ U := by
  rw [children]
  split
  · exact ⟨C,mem_singleton_self _,hs⟩
  next ht =>
    unfold thin at ht
    push Not at ht
    obtain ⟨j,hj,hh⟩ := ht
    obtain ⟨U,hu,hc',hd⟩ := descent hn hc hs hg (empty_subset _)
      (by simpa using mem_range.mp hj : (∅ : Finset ℕ).card + j < base n) (by simp) hh
    refine ⟨_,mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,hc'⟩,rfl⟩,?_⟩
    exact fun x hx => mem_sdiff.mpr ⟨hs hx,disjoint_left.mp hd hx⟩

lemma grow_bound (h : U ∈ grow n l C) :
    U ⊆ C ∧ (thin n U ∨ U.card + mass n * l ≤ C.card) := by
  induction l generalizing C with
  | zero =>
    rw [grow,mem_singleton] at h
    subst C
    exact ⟨Subset.rfl,Or.inr (by simp)⟩
  | succ l ih =>
    rw [grow] at h
    obtain ⟨V,hv,hu⟩ := mem_biUnion.mp h
    obtain ⟨hvC,hv'⟩ := child_bound hv
    obtain ⟨huV,hu'⟩ := ih hu
    refine ⟨huV.trans hvC,?_⟩
    by_cases ht : thin n C
    · rw [children,if_pos ht,mem_singleton] at hv
      subst V
      have same : ∀ k, grow n k C = {C} := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [grow,children,ht,ih]
      rw [same,mem_singleton] at hu
      exact .inl (hu.symm ▸ ht)
    · rw [children,if_neg ht] at hv
      obtain ⟨D,hd,rfl⟩ := mem_image.mp hv
      obtain ⟨hD,hc⟩ := mem_filter.mp hd
      have := card_sdiff_add_card_eq_card (cuts_sub hD)
      rw [Nat.mul_succ]
      exact hu'.imp_right fun h => by omega

lemma grow_cover (hn : 0 < n) (hc : C.card ≤ n) (hs : S ⊆ C) (hg : Good n S) (l : ℕ) :
    ∃ U ∈ grow n l C, S ⊆ U := by
  induction l generalizing C with
  | zero => exact ⟨C,mem_singleton_self _,hs⟩
  | succ l ih =>
    obtain ⟨V,hV,hS⟩ := child_exists hn hc hs hg
    obtain ⟨U,hU,hu⟩ := ih ((card_le_card (child_bound hV).1).trans hc) hS
    exact ⟨U,mem_biUnion.mpr ⟨V,hV,hU⟩,hu⟩

theorem family_covers (hN : N < n) (hs : S ⊆ Icc 1 N) (hg : Good n S) :
    ∃ U ∈ family n N, S ⊆ U :=
  grow_cover (by omega) (by simpa using hN.le) hs hg _

theorem family_sparse (hN : N < n) (h : U ∈ family n N) :
    U ⊆ Icc 1 N ∧ thin n U := by
  obtain ⟨hs,ht⟩ := grow_bound h
  refine ⟨hs,ht.resolve_right ?_⟩
  have := width_left (by omega : 0 < n)
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  omega

end Gap361.Cover

namespace Gap361.Cover
open Finset

def ways (C : Finset ℕ) (k t : ℕ) :=
  (Fintype.piFinset fun _ : Fin k => C).filter fun f => ∑ i, f i = t

variable {C : Finset ℕ} {n k j d t : ℕ}

lemma mem_ways {f : Fin k → ℕ} :
    f ∈ ways C k t ↔ (∀ i, f i ∈ C) ∧ ∑ i, f i = t := by
  simp only [ways,mem_filter,Fintype.mem_piFinset]

def decomp {k : ℕ} (f : Fin (k+1) → ℕ) : Σ _ : ℕ, Fin k → ℕ :=
  ⟨f 0,fun i => f i.succ⟩

lemma ways_split (C : Finset ℕ) (k t : ℕ) :
    (ways C (k+1) t).card ≤ ∑ x ∈ C, if x ≤ t then (ways C k (t-x)).card else 0 := by
  let A := C.filter (· ≤ t)
  let E := A.sigma fun x => ways C k (t-x)
  have hm : Set.MapsTo (decomp (k:=k)) ↑(ways C (k+1) t) ↑E := by
    intro f hf
    obtain ⟨ha,he⟩ := mem_ways.mp hf
    rw [Fin.sum_univ_succ] at he
    change (⟨f 0,fun i => f i.succ⟩ : Σ _ : ℕ, Fin k → ℕ) ∈ E
    unfold E; rw [mem_sigma]
    refine ⟨mem_filter.mpr ⟨ha _,?_⟩,mem_ways.mpr ⟨fun i => ha _,?_⟩⟩
    · change f 0 ≤ t
      omega
    · change ∑ i : Fin k, f i.succ = t-f 0
      omega
  have hi : Function.Injective (decomp (k:=k)) := by
    intro f g h
    simp only [decomp,Sigma.mk.injEq,heq_eq_eq] at h
    funext i
    refine Fin.cases h.1 (fun j => ?_) i
    exact congrFun h.2 j
  have h := card_le_card_of_injOn decomp hm hi.injOn
  simpa only [E,A,card_sigma,sum_filter] using h

lemma ways_le (hc : C.card ≤ n) (k t : ℕ) : (ways C (k+1) t).card ≤ n^k := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero,card_le_one]
    intro f hf g hg
    have he : (∑ i : Fin 1, f i) = ∑ i : Fin 1, g i := (mem_ways.mp hf).2.trans (mem_ways.mp hg).2.symm
    simp only [Fin.sum_univ_one] at he
    funext i
    rw [show i = 0 by omega]; exact he
  | succ k ih =>
    calc
      _ ≤ _ := ways_split C (k+1) t
      _ ≤ ∑ _x ∈ C, n^k := by
        apply sum_le_sum
        intro x _
        split
        · exact ih _
        · exact Nat.zero_le _
      _ ≤ _ := by rw [sum_const,smul_eq_mul,pow_succ']; exact Nat.mul_le_mul_right _ hc

lemma ways_two (C : Finset ℕ) (t d : ℕ) :
    (ways C 2 t).card ≤ (high C d 0 t).card := by
  have h {f : Fin 2 → ℕ} (hf : f ∈ ways C 2 t) : f 0 + f 1 = t := by
    simpa only [Fin.sum_univ_two] using (mem_ways.mp hf).2
  apply card_le_card_of_injOn (fun f => f 0)
  · intro f hf
    obtain ⟨ha,_⟩ := mem_ways.mp hf
    have := h hf
    change f 0 ∈ high C d 0 t
    rw [high]
    exact mem_filter.mpr ⟨ha _,by omega,by rw [show t-f 0 = f 1 by omega]; exact ha _⟩
  · intro f hf g hg he
    have := h hf
    have := h hg
    change f 0 = g 0 at he
    funext i
    fin_cases i <;> simp <;> omega

lemma ways_est (hc : C.card ≤ n) (d j t : ℕ) :
    (ways C (j+2) t).card ≤ ((high C d j t).card + 8*d*j) * n^j := by
  induction j generalizing t with
  | zero => simpa using ways_two C t d
  | succ j ih =>
    let H := high C d (j+1) t
    let z := 8*d*(j+1) * n^j
    calc
      _ ≤ _ := ways_split C (j+2) t
      _ ≤ ∑ x ∈ C, ((if x ∈ H then n^(j+1) else 0) + z) := by
        apply sum_le_sum
        intro x hx
        by_cases h : x ∈ H
        · rw [if_pos h]
          split
          · exact (ways_le hc (j+1) _).trans (Nat.le_add_right _ _)
          · exact Nat.zero_le _
        rw [if_neg h,zero_add]
        split
        next hl =>
          have hh : (high C d j (t-x)).card < 8*d := by
            by_contra! hh
            exact h (by unfold H; rw [high]; exact mem_filter.mpr ⟨hx,hl,hh⟩)
          exact (ih _).trans (Nat.mul_le_mul_right _ (by rw [Nat.mul_succ]; omega))
        · exact Nat.zero_le _
      _ = H.card * n^(j+1) + C.card * z := by
        have he : C.filter (· ∈ H) = H :=
          filter_mem_eq_inter.trans (inter_eq_right.mpr (high_sub _ _ _ _))
        rw [sum_add_distrib,← sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      _ ≤ H.card * n^(j+1) + n * z := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
      _ = _ := by change _ = (H.card + 8*d*(j+1)) * n^(j+1); unfold z; ring

theorem few_ways (hc : C.card ≤ n) (ht : thin n C) (hj : j < base n) :
    (ways C (j+3) n).card ≤ 8 * mass n * (j+2) * n^(j+1) := by
  have h := ht j (mem_range.mpr hj)
  apply (ways_est hc (mass n) (j+1) n).trans
  apply Nat.mul_le_mul_right
  rw [show j+2 = (j+1)+1 from rfl, Nat.mul_succ (8*mass n) (j+1)]
  omega

end Gap361.Cover

namespace Gap361.Cover
open Finset

def reps (n : ℕ) (C : Finset ℕ) :=
  C.filter fun x => 2*x ≤ n ∨ n-x ∉ C

def scrub (n : ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => ∅
  | l+1, V => if safe n V then V else scrub n l (V \ conflict n ∅ V)

def bundle (n : ℕ) (C : Finset ℕ) (J : ℕ) :=
  scrub n n (reps n C \ Icc 1 (n/J))

def hints (n : ℕ) (C : Finset ℕ) :=
  (Icc 1 n).biUnion fun J => range (bundle n C J).card

def loss (n : ℕ) (C : Finset ℕ) :=
  (C.image (label n)).card - (hints n C).card

variable {n N J l : ℕ} {S C V D : Finset ℕ}

lemma reps_sub (n : ℕ) (C : Finset ℕ) : reps n C ⊆ C := filter_subset _ _

lemma reps_inj (hc : C ⊆ Icc 1 (n-1)) : Set.InjOn (label n) ↑(reps n C) := by
  intro x hx y hy e
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨ha',hb'⟩ := mem_filter.mp hy
  have := mem_Icc.mp (hc ha)
  have := mem_Icc.mp (hc ha')
  unfold label at e
  rcases hb with h|h <;> rcases hb' with h'|h'
  · omega
  · by_contra hne; exact h' (by rwa [show n-y = x by omega])
  · by_contra hne; exact h (by rwa [show n-x = y by omega])
  · by_contra hne; exact h (by rwa [show n-x = y by omega])

lemma reps_card (hc : C ⊆ Icc 1 (n-1)) :
    (reps n C).card = (C.image (label n)).card := by
  rw [← card_image_of_injOn (reps_inj hc)]
  apply congrArg card
  refine Subset.antisymm (image_mono _ (reps_sub _ _)) ?_
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  by_cases h : 2*x ≤ n ∨ n-x ∉ C
  · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  push Not at h
  exact mem_image.mpr ⟨n-x,mem_filter.mpr ⟨h.2,Or.inl (by omega)⟩,by unfold label; omega⟩

lemma scrub_good (hn : 0 < n) (hv : V ⊆ Icc 1 (n-1)) (l : ℕ) :
    scrub n l V ⊆ V ∧ Good n (scrub n l V) := by
  induction l generalizing V with
  | zero =>
    rw [scrub]
    exact ⟨empty_subset _,by simp [Good,Erdos361.AvoidsSubsetSum,hn.ne']⟩
  | succ l ih =>
    rw [scrub]
    split
    next h => exact ⟨Subset.rfl,(safe_iff hv).mp h⟩
    next =>
      obtain ⟨h1,h2⟩ := ih (V:=V \ conflict n ∅ V) (sdiff_subset.trans hv)
      exact ⟨h1.trans sdiff_subset,h2⟩

lemma conflict_hits (hv : V ⊆ Icc 1 (n-1)) (h : ¬ Good n V) (hg : Good n (V \ D)) :
    (V \ conflict n ∅ V) ∩ D ⊂ V ∩ D := by
  have hb := conflict_spec (A:=∅) (U:=V) (by rwa [empty_union]) (by rwa [empty_union])
  have hh : ¬ Good n (conflict n ∅ V) := by simpa using hb.2.1
  refine ⟨inter_subset_inter sdiff_subset Subset.rfl,?_⟩
  intro hs
  apply hh
  apply mono_good hg
  intro x hx
  have hxv := hb.1 hx
  exact mem_sdiff.mpr ⟨hxv,fun h' =>
    (mem_sdiff.mp (mem_inter.mp (hs (mem_inter.mpr ⟨hxv,h'⟩))).1).2 hx⟩

lemma scrub_loss (hj : 0 < J) (hv : V ⊆ Icc 1 (n-1)) (hlo : ∀ x ∈ V, n/J < x)
    (hg : Good n (V \ D)) (hl : V.card ≤ l) :
    V.card ≤ (scrub n l V).card + J * (V ∩ D).card := by
  induction l generalizing V with
  | zero => omega
  | succ l ih =>
    rw [scrub]
    split
    · omega
    next h =>
      have hb := mt (safe_iff hv).mpr h
      have hit := card_lt_card (conflict_hits hv hb hg)
      have h1 := (conflict_spec (A:=∅) (U:=V) (by rwa [empty_union]) (by rwa [empty_union] : ¬ Good n (∅ ∪ V))).1
      have h2 := conflict_width (A:=∅) (U:=V) (by rwa [empty_union])
        (by rwa [empty_union] : ¬ Good n (∅ ∪ V)) hlo
      have h3 : n/(n/J+1) < J := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_mul_div_succ n hj)
      have h4 := card_sdiff_add_card_eq_card h1
      have h5 := card_le_card (s:=V \ conflict n ∅ V) (t:=V) sdiff_subset
      have h6 : (V \ conflict n ∅ V).card ≤ l := by
        by_contra! he
        have he' : V \ conflict n ∅ V = V := eq_of_subset_of_card_le sdiff_subset (by omega)
        rw [he'] at hit
        omega
      have hh := ih (sdiff_subset.trans hv) (fun x hx => hlo _ (mem_sdiff.mp hx).1)
        (mono_good hg (sdiff_subset_sdiff sdiff_subset Subset.rfl)) h6
      have hm := Nat.mul_le_mul_left J hit
      rw [Nat.mul_succ] at hm
      omega

lemma hints_lower (hN : N < n) (hc : C ⊆ Icc 1 N) : (hints n C).card ≤ F n N := by
  apply le_trans _ (card_range (F n N)).le
  apply card_le_card
  intro i hi
  obtain ⟨J,_,hu⟩ := mem_biUnion.mp hi
  let V := reps n C \ Icc 1 (n/J)
  have hv : V ⊆ Icc 1 N := (sdiff_subset.trans (reps_sub _ _)).trans hc
  have h := scrub_good (by omega : 0 < n) (hv.trans (Icc_subset_Icc le_rfl (by omega))) n
  exact mem_range.mpr ((mem_range.mp hu).trans_le (feasible (h.1.trans hv) h.2))

lemma loss_small (hN : N < n) (hc : C ⊆ Icc 1 N) (hj : J ∈ Icc 1 n)
    (hg : Good n ((reps n C \ Icc 1 (n/J)) \ D)) :
    loss n C ≤ n/J + J * D.card := by
  let V := reps n C \ Icc 1 (n/J)
  have hv : V ⊆ Icc 1 N := (sdiff_subset.trans (reps_sub _ _)).trans hc
  have hlo : ∀ x ∈ V, n/J < x := by
    intro x hx
    have := mem_Icc.mp (hv hx)
    by_contra! he
    exact (mem_sdiff.mp hx).2 (mem_Icc.mpr ⟨by omega,he⟩)
  have h := scrub_loss (mem_Icc.mp hj).1 (hv.trans (Icc_subset_Icc le_rfl (by omega))) hlo hg
    ((card_le_card hv).trans (by simpa using hN.le))
  have hh : (scrub n n V).card ≤ (hints n C).card := by
    apply le_trans (card_range _).ge
    exact card_le_card fun i hi => mem_biUnion.mpr ⟨J,hj,hi⟩
  have h1 : (reps n C).card - n/J ≤ V.card := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using le_card_sdiff (Icc 1 (n/J)) (reps n C)
  have h2 : (V ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have := Nat.mul_le_mul_left J h2
  rw [reps_card (hc.trans (Icc_subset_Icc le_rfl (by omega : N ≤ n-1)))] at h1
  unfold loss
  have hh2 := h.trans (Nat.add_le_add hh this)
  have hh3 := (Nat.sub_le_iff_le_add).mp (h1.trans hh2)
  exact (Nat.sub_le_iff_le_add).mpr (by simpa only [add_comm,add_left_comm,add_assoc] using hh3)

end Gap361.Cover

namespace Gap361.Cover
open Finset

def mark (n L : ℕ) (C : Finset ℕ) := max L (hints n C).card

def masks (n L : ℕ) (C : Finset ℕ) :=
  let H := C.image (label n)
  if mark n L C < H.card then ball H (H.card - (mark n L C + 1)) else ∅

def sizes (n N L : ℕ) (C : Finset ℕ) :=
  range (mark n L C) ∪ ((masks n L C).biUnion fun W =>
    let T := C.image (label n) \ W
    if accepts n N T then range T.card else ∅)

def scan (n N L : ℕ) := ((family n N).biUnion (sizes n N L)).card

def maskPrice (n L : ℕ) (C : Finset ℕ) :=
  let h := (C.image (label n)).card
  if mark n L C < h then ∑ i ∈ range (h-(mark n L C+1)+1), coeff h i else 0

def charge (n N L : ℕ) := ∑ C ∈ family n N, maskPrice n L C

variable {n N L k : ℕ} {C S W : Finset ℕ}

lemma mem_masks : W ∈ masks n L C ↔
    W ⊆ C.image (label n) ∧ mark n L C + W.card < (C.image (label n)).card := by
  let H := C.image (label n)
  change (W ∈ if mark n L C < H.card then ball H (H.card-(mark n L C+1)) else ∅) ↔
    W ⊆ H ∧ mark n L C + W.card < H.card
  split
  · rw [mem_ball]
    exact and_congr_right fun _ => by omega
  · simp only [notMem_empty,false_iff]
    exact fun h => by have := h.2; omega

lemma mark_le (hN : N < n) (hL : L ≤ F n N) (hc : C ⊆ Icc 1 N) :
    mark n L C ≤ F n N := max_le hL (hints_lower hN hc)

lemma sizes_sub (hN : N < n) (hL : L ≤ F n N) (hc : C ⊆ Icc 1 N) :
    sizes n N L C ⊆ range (F n N) := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact range_mono (mark_le hN hL hc) h
  obtain ⟨W,_,h⟩ := mem_biUnion.mp h
  dsimp only at h
  split at h
  next ha =>
    exact range_mono (accepts_le (sdiff_subset.trans (labels_bound hN hc)) ha) h
  next => exact False.elim (notMem_empty _ h)

lemma sizes_cover (hN : N < n) (hc : C ⊆ Icc 1 N) (hs : S ⊆ C) (hg : Good n S)
    (L : ℕ) : range S.card ⊆ sizes n N L C := by
  by_cases hm : S.card ≤ mark n L C
  · exact (range_mono hm).trans subset_union_left
  let H := C.image (label n)
  let T := S.image (label n)
  let W := H \ T
  have ht : T ⊆ H := image_mono _ hs
  have hcard : T.card = S.card := labels_card hN (hs.trans hc) hg
  have hw : W ∈ masks n L C := by
    rw [mem_masks]
    have hh : W.card + T.card = H.card := card_sdiff_add_card_eq_card ht
    exact ⟨sdiff_subset,by change mark n L C + W.card < H.card; omega⟩
  have he : H \ W = T := Finset.sdiff_sdiff_eq_self ht
  have ha : accepts n N T = true := (accepts_iff (labels_bound hN (hs.trans hc))).mpr
    ⟨S,hs.trans hc,hg,Subset.rfl⟩
  intro i hi
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨W,hw,?_⟩
  change i ∈ if accepts n N (H \ W) then range (H \ W).card else ∅
  rwa [he,if_pos ha,hcard]

theorem scan_exact (hN : N < n) (hL : L ≤ F n N) :
    scan n N L = F n N := by
  have h : (family n N).biUnion (sizes n N L) = range (F n N) := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨C,hC,hi⟩ := mem_biUnion.mp hi
      exact sizes_sub hN hL (family_sparse hN hC).1 hi
    · obtain ⟨S,hs,hg,he⟩ := attained (by omega : 0 < n) N
      obtain ⟨C,hC,hsc⟩ := family_covers hN hs hg
      intro i hi
      rw [← he] at hi
      exact mem_biUnion.mpr ⟨C,hC,sizes_cover hN (family_sparse hN hC).1 hsc hg L hi⟩
  exact (congrArg card h).trans (card_range _)

theorem charge_eq (n N L : ℕ) :
    ((family n N).sigma (masks n L)).card = charge n N L := by
  rw [card_sigma,charge]
  apply sum_congr rfl
  intro C _
  rw [masks,maskPrice]
  split <;> simp [card_ball,binTail,coeff_eq]

lemma mask_cost (n L : ℕ) (C : Finset ℕ) :
    maskPrice n L C ≤ binTail (C.image (label n)).card (loss n C) := by
  have ht : (masks n L C).card = maskPrice n L C := by
    rw [masks,maskPrice]; split <;> simp [card_ball,binTail,coeff_eq]
  rw [← ht,← card_ball]
  apply card_le_card
  intro W hw
  obtain ⟨h1,h2⟩ := mem_masks.mp hw
  apply mem_ball.mpr
  unfold loss
  unfold mark at h2
  exact ⟨h1,by omega⟩

end Gap361.Cover

namespace Gap361.Cover
open Finset

def factor (n : ℕ) := (n+1) ^ (3 * (limit (base n) + 1) + 1)
def setup (n : ℕ) := factor n ^ base n

variable {n N k r : ℕ} {C : Finset ℕ}

lemma ball_cost (hc : C.card ≤ n) (r : ℕ) :
    (ball C r).card ≤ (n+1)^(r+1) := by
  rw [card_ball]
  induction r with
  | zero => simp [binTail]
  | succ r ih =>
    have h : C.card.choose (r+1) ≤ n * (n+1)^(r+1) := by
      apply (Nat.choose_le_pow _ _).trans
      apply (Nat.pow_le_pow_left hc _).trans
      rw [pow_succ' n]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ r)
        |>.trans' (Nat.pow_le_pow_left (Nat.le_succ n) r))
    rw [binTail,sum_range_succ]
    change binTail C.card r + C.card.choose (r+1) ≤ _
    rw [pow_succ' (n+1) (r+1),add_mul,one_mul,add_comm (binTail _ _)]
    exact Nat.add_le_add h ih

lemma union_price {α β : Type} [DecidableEq β] {A : Finset α} {g : α → Finset β}
    {l t : ℕ} (hc : A.card ≤ l) (hh : ∀ a ∈ A, (g a).card ≤ t) :
    (A.biUnion g).card ≤ l * t := by
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum hh)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

lemma local_price (hc : C.card ≤ n) : (cuts n C).card ≤ factor n := by
  let L := (n+1)^(limit (base n)+1)
  have hL : (ball C (limit (base n))).card ≤ L := ball_cost hc _
  have hh : base n + 1 ≤ n+1 := Nat.succ_le_succ
    ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
  have he : factor n = L * (L * (L * (n+1))) := by
    unfold factor L
    rw [pow_succ, mul_comm 3,pow_mul]
    ring
  rw [he]
  refine union_price hL fun P _ => union_price hL fun T _ => union_price hL fun R _ => ?_
  exact card_image_le.trans ((card_range _).trans_le hh)

lemma spread (hc : C.card ≤ n) : (children n C).card ≤ factor n := by
  rw [children]
  split
  · rw [card_singleton]
    exact Nat.one_le_pow _ _ (by omega)
  · exact card_image_le.trans ((card_filter_le _ _).trans (local_price hc))

lemma grow_count (hc : C.card ≤ n) (l : ℕ) :
    (grow n l C).card ≤ factor n ^ l := by
  induction l generalizing C with
  | zero => simp [grow]
  | succ l ih =>
    rw [grow,pow_succ']
    exact union_price (spread hc) fun U hU =>
      ih ((card_le_card (child_bound hU).1).trans hc)

theorem family_count (hN : N < n) :
    (family n N).card ≤ setup n := grow_count (by simpa using hN.le) _

lemma setup_small (hn : 0 < n) :
    setup n ≤ (n+1) ^ (55*base n^3) := by
  rw [setup,factor,← pow_mul]
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  have ha := base_pos hn
  have h : base n ≤ base n^3 := by
    simpa using Nat.pow_le_pow_right ha (by decide : 1 ≤ 3)
  unfold limit
  nlinarith

end Gap361.Cover

namespace Gap361.Far
open Finset Cover

def pool (R : Finset ℕ) (N W : ℕ) :=
  (Icc 1 (2*N)).filter fun t => 4*W ≤ (high R 0 0 t).card

variable {N W a t : ℕ} {R C B : Finset ℕ}

lemma incidence (hr : R ⊆ Icc 1 N) :
    R.card * R.card ≤ ∑ t ∈ Icc 1 (2*N), (high R 0 0 t).card := by
  let f (p : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.1+p.2,p.1⟩
  let S := (Icc 1 (2*N)).sigma fun t => high R 0 0 t
  have hm : Set.MapsTo f ↑(R ×ˢ R) ↑S := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have h1 := mem_Icc.mp (hr hx)
    have h2 := mem_Icc.mp (hr hy)
    change (⟨x+y,x⟩ : Σ _ : ℕ, ℕ) ∈ S
    unfold S
    rw [mem_sigma]
    change x+y ∈ Icc 1 (2*N) ∧ x ∈ high R 0 0 (x+y)
    rw [high]
    exact ⟨mem_Icc.mpr (by omega),mem_filter.mpr ⟨hx,by omega,by simpa using hy⟩⟩
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨s,t⟩ e
    simp only [f,Sigma.mk.injEq,heq_eq_eq] at e
    exact Prod.ext e.2 (by dsimp; omega)
  simpa only [S,card_sigma,card_product] using card_le_card_of_injOn f hm hi.injOn

lemma density (hr : R ⊆ Icc 1 N) (W : ℕ) :
    R.card * R.card ≤ R.card * (pool R N W).card + 8*W*N := by
  let T := Icc 1 (2*N)
  let B := pool R N W
  have hb : B ⊆ T := filter_subset _ _
  have h1 : ∑ t ∈ T \ B, (high R 0 0 t).card ≤ 8*W*N := by
    have hh : ∀ t ∈ T \ B, (high R 0 0 t).card ≤ 4*W := by
      intro t ht
      obtain ⟨ht',ho⟩ := mem_sdiff.mp ht
      exact (lt_of_not_ge fun h => ho (mem_filter.mpr ⟨ht',h⟩)).le
    apply (sum_le_sum hh).trans
    rw [sum_const,smul_eq_mul]
    have he : T.card = 2*N := by simp [T]
    exact (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans he.le)).trans_eq (by ring)
  have h2 : ∑ t ∈ B, (high R 0 0 t).card ≤ R.card * B.card := by
    apply (sum_le_sum (s:=B) fun t _ => card_le_card (high_sub R 0 0 t)).trans
    rw [sum_const,smul_eq_mul,mul_comm]
  apply (incidence hr).trans
  rw [← sum_sdiff hb,add_comm]
  exact Nat.add_le_add h2 h1

theorem pool_many (ha : 0 < a) (hr : R ⊆ Icc 1 N) (hsize : N < R.card * a)
    (hbig : 16*W*a^2 ≤ N) :
    2*N < 4*a*(pool R N W).card := by
  have h0 : 16*W*N < R.card * R.card := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a^2)
    calc
      _ = 16*W*a^2*N := by ring
      _ ≤ N*N := Nat.mul_le_mul_right _ hbig
      _ < (R.card*a)*(R.card*a) := Nat.mul_lt_mul_of_lt_of_lt hsize hsize
      _ = _ := by ring
  have h1 := density hr W
  have hh : R.card < 2*(pool R N W).card := by
    by_contra! he
    have := Nat.mul_le_mul_left R.card he
    nlinarith
  nlinarith [Nat.mul_lt_mul_of_pos_right hh ha]

lemma new_pair (hc : C.card+2 ≤ 2*W) (ht : t ∈ pool R N W) :
    ∃ x ∈ R, ∃ y ∈ R, x ∉ C ∧ y ∉ C ∧ x ≠ y ∧ x+y = t := by
  have hb := (card_insert_le (t/2) (C ∪ C.image (t-·))).trans
    (Nat.succ_le_succ (card_union_le _ _))
  have hi : (C.image (t-·)).card ≤ C.card := card_image_le
  have h := le_card_sdiff (insert (t/2) (C ∪ C.image (t-·))) (high R 0 0 t)
  have he := (mem_filter.mp ht).2
  have hn : 0 < (spare R C t).card := by unfold spare; omega
  obtain ⟨x,hx⟩ := card_pos.mp hn
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := spare_mem hx
  exact ⟨x,h2,t-x,h3,h4,h5,h6,by omega⟩

theorem realize_pairs {l : List ℕ} (hl : l.length ≤ W)
    (he : ∀ t ∈ l, t ∈ pool R N W) :
    ∃ A ⊆ R, (∑ x ∈ A, x) = l.sum ∧ A.card = 2*l.length := by
  induction l with
  | nil => exact ⟨∅,empty_subset _,by simp⟩
  | cons y l ih =>
    rw [List.length_cons] at hl
    obtain ⟨C,hC,hh,hcard⟩ := ih (by omega) (fun t ht => he _ (List.mem_cons_of_mem _ ht))
    obtain ⟨u,hu,v,hv,huC,hvC,hne,sum⟩ :=
      new_pair (by omega : C.card+2 ≤ 2*W) (he y (List.mem_cons_self))
    have ho : u ∉ insert v C := by simp [hne,huC]
    refine ⟨insert u (insert v C),insert_subset hu (insert_subset hv hC),?_⟩
    rw [sum_insert ho,sum_insert hvC,card_insert_of_notMem ho,card_insert_of_notMem hvC,
      List.length_cons,List.sum_cons]
    omega

end Gap361.Far

namespace Gap361.Far
open Finset
open scoped Pointwise

variable {m N k j W t : ℕ} {B R : Finset ℕ}

noncomputable def cloud (m : ℕ) (B : Finset ℕ) : ℕ → Finset (ZMod m)
  | 0 => {0}
  | i+1 => cloud m B i + gens m B

section
variable [NeZero m]

lemma cloud_sub (B : Finset ℕ) (j : ℕ) :
    cloud m B j ⊆ spanF (gens m B) := by
  induction j with
  | zero => exact singleton_subset_iff.mpr (mem_span.mpr (zero_mem _))
  | succ j ih => rw [cloud]; exact plus_span ih

omit [NeZero m] in
lemma cloud_grows (hm : m ∈ B) (j : ℕ) :
    cloud m B j ⊆ cloud m B (j+1) := by
  rw [cloud]
  exact fun x hx => mem_add.mpr ⟨x,hx,0,gen_zero hm,add_zero x⟩

omit [NeZero m] in
lemma cloud_pos (hm : m ∈ B) (j : ℕ) : 0 ∈ cloud m B j := by
  induction j with
  | zero => exact mem_singleton_self _
  | succ j ih => exact cloud_grows hm j ih

lemma cloud_size (hm : m ∈ B) (hb : B ⊆ Icc 1 m)
    (hh : cloud m B j ≠ spanF (gens m B)) :
    j * B.card ≤ 2 * (cloud m B j).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : cloud m B j ≠ spanF (gens m B) := by
      intro h
      apply hh
      exact Subset.antisymm (cloud_sub _ _) (h ▸ cloud_grows hm j)
    have h := expand (gen_zero hm) ⟨0,cloud_pos hm j⟩ (cloud_sub B j)
      (by rwa [← cloud] : cloud m B j + gens m B ≠ _)
    rw [gens_count hb,← cloud] at h
    rw [Nat.succ_mul]
    exact (Nat.add_le_add (ih he) le_rfl).trans h

lemma cloud_full (hm : m ∈ B) (hb : B ⊆ Icc 1 m) (hs : m < k * B.card) :
    cloud m B (2*k) = spanF (gens m B) := by
  by_contra he
  have h := cloud_size hm hb he
  have hl : (cloud m B (2*k)).card ≤ m := by
    simpa [ZMod.card] using (card_le_univ (cloud m B (2*k)))
  rw [mul_assoc] at h
  omega

omit [NeZero m] in
lemma cloud_list {x : ZMod m} (h : x ∈ cloud m B j) :
    ∃ L : List ℕ, L.length = j ∧ (∀ t ∈ L, t ∈ B) ∧ (L.sum : ZMod m) = x := by
  induction j generalizing x with
  | zero =>
    rw [cloud,mem_singleton] at h
    exact ⟨[],by simp [h]⟩
  | succ j ih =>
    rw [cloud] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨L,hl,he,hv⟩ := ih hy
    refine ⟨a::L,by simp [hl],?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact ha
      · exact he _ h
    · rw [List.sum_cons,Nat.cast_add,hv,add_comm]

omit [NeZero m] in
lemma list_bound {L : List ℕ} (h : ∀ t ∈ L, t ≤ m) : L.sum ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

lemma pad_list (hm : m ∈ B) (hb : B ⊆ Icc 1 m) (hs : m < k * B.card)
    (hlo : 2*k*m ≤ t) (ht : (t : ZMod m) ∈ spanF (gens m B)) :
    ∃ L : List ℕ, L.length ≤ 2*k + t/m ∧ (∀ x ∈ L, x ∈ B) ∧ L.sum = t := by
  rw [← cloud_full hm hb hs] at ht
  obtain ⟨L,hl,he,hv⟩ := cloud_list ht
  have hu : L.sum ≤ t := by
    apply (list_bound (fun x hx => (mem_Icc.mp (hb (he x hx))).2)).trans
    rwa [hl]
  have hdiv : m ∣ t-L.sum := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hu,hv,sub_self]
  let v := (t-L.sum)/m
  have eq : v * m = t-L.sum := Nat.div_mul_cancel hdiv
  have vle : v ≤ t/m := Nat.div_le_div_right (Nat.sub_le _ _)
  refine ⟨L ++ List.replicate v m,?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate,hl]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact he _ hx
    · exact (List.mem_replicate.mp hx).2.symm ▸ hm
  · rw [List.sum_append,List.sum_replicate,smul_eq_mul]; omega

theorem reserve_fill (hm : m ∈ pool R N (8*k^2)) (hb : pool R N (8*k^2) ⊆ Icc 1 m)
    (hs : 2*N < k * (pool R N (8*k^2)).card) (hk : 0 < k)
    (hlo : 4*k*N ≤ t) (hhi : t ≤ (5*k+1)*N)
    (ht : (t : ZMod m) ∈ spanF (gens m (pool R N (8*k^2)))) :
    ∃ A ⊆ R, (∑ x ∈ A, x) = t := by
  have hm' := (mem_Icc.mp (mem_filter.mp hm).1).2
  have hc : (pool R N (8*k^2)).card ≤ m := by simpa using card_le_card hb
  have hu : N ≤ k*m := le_trans (by omega) (Nat.mul_le_mul_left k hc)
  have hl : 2*k*m ≤ t := by
    apply le_trans _ hlo
    nlinarith [Nat.mul_le_mul_left (2*k) hm']
  have hd : t/m ≤ (5*k+1)*k := by
    have ht' : t ≤ ((5*k+1)*k)*m := by
      rw [mul_assoc]
      exact hhi.trans (Nat.mul_le_mul_left _ hu)
    exact (Nat.div_le_div_right ht').trans (by rw [Nat.mul_div_cancel _ (NeZero.pos m)])
  obtain ⟨L,hl',he,hv⟩ := pad_list hm hb (hm'.trans_lt hs) hl ht
  have hcap : L.length ≤ 8*k^2 := by nlinarith
  obtain ⟨A,hA,hq,_⟩ := realize_pairs hcap he
  exact ⟨A,hA,hq.trans hv⟩

end
end Gap361.Far

namespace Gap361.Far
open Finset
open scoped Pointwise

noncomputable def reachMod (m : ℕ) [NeZero m] (B P : Finset ℕ) : Finset (ZMod m) := by
  classical
  exact univ.filter fun z => ∃ T ⊆ P, z - ((∑ x ∈ T, x : ℕ) : ZMod m) ∈ spanF (gens m B)

variable {m : ℕ} [NeZero m] {B P V T : Finset ℕ} {x : ℕ} {z g : ZMod m}

lemma mem_reach :
    z ∈ reachMod m B P ↔ ∃ T ⊆ P, z - ((∑ x ∈ T, x : ℕ) : ZMod m) ∈ spanF (gens m B) := by
  simp [reachMod]

lemma reach_zero (B P : Finset ℕ) : (0 : ZMod m) ∈ reachMod m B P :=
  mem_reach.mpr ⟨∅,empty_subset _,by simp [mem_span]⟩

lemma reach_mono (h : P ⊆ V) : reachMod m B P ⊆ reachMod m B V := by
  intro y hy
  obtain ⟨A,hA,he⟩ := mem_reach.mp hy
  exact mem_reach.mpr ⟨A,hA.trans h,he⟩

lemma reach_plus (h : z ∈ reachMod m B P) (hx : x ∉ P) :
    z + x ∈ reachMod m B (insert x P) := by
  obtain ⟨T,hT,he⟩ := mem_reach.mp h
  refine mem_reach.mpr ⟨insert x T,insert_subset_insert x hT,?_⟩
  rw [sum_insert (fun e => hx (hT e)),Nat.cast_add,add_comm (x : ZMod m) _,add_sub_add_right_eq_sub]
  exact he

lemma reach_translate (h : z ∈ reachMod m B P) (hg : g ∈ spanF (gens m B)) :
    z + g ∈ reachMod m B P := by
  obtain ⟨T,hT,he⟩ := mem_reach.mp h
  refine mem_reach.mpr ⟨T,hT,?_⟩
  rw [add_sub_right_comm]
  exact ad_span he hg

lemma reach_gain (hb : B ⊆ Icc 1 m) (hx : x ∉ P) (h : z ∈ reachMod m B P)
    (hz : z+x ∉ reachMod m B P) :
    (reachMod m B P).card + B.card ≤ (reachMod m B (insert x P)).card := by
  let U := gens m B + {z+(x:ZMod m)}
  have hs : U ⊆ reachMod m B (insert x P) := by
    intro t ht
    obtain ⟨g,hg,y,hy,rfl⟩ := mem_add.mp ht
    obtain rfl := mem_singleton.mp hy
    rw [add_comm]
    exact reach_translate (reach_plus h hx) (gen_span hg)
  have hd : Disjoint (reachMod m B P) U := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨g,hg,y,hy,rfl⟩ := mem_add.mp hu
    obtain rfl := mem_singleton.mp hy
    have hh : -g ∈ spanF (gens m B) :=
      mem_span.mpr (neg_mem (mem_span.mp (gen_span hg)))
    exact hz (by simpa only [add_comm g,add_assoc,add_neg_cancel,neg_add_cancel,add_zero] using reach_translate ht hh)
  have hh := card_le_card (union_subset (reach_mono (subset_insert x P)) hs)
  rwa [card_union_of_disjoint hd,show U.card = B.card by
    unfold U; rw [card_add_singleton,gens_count hb]] at hh

lemma bounded_pivots {k : ℕ} (hb : B ⊆ Icc 1 m) (hs : m < k * B.card) (V : Finset ℕ) :
    ∃ P ⊆ V, P.card ≤ k ∧
      ∀ x ∈ V \ P, ∀ z ∈ reachMod m B P, z + (x:ZMod m) ∈ reachMod m B P := by
  classical
  let A := V.powerset.filter fun P => P.card * B.card ≤ (reachMod m B P).card
  have hne : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image A (fun P => (reachMod m B P).card) hne
  obtain ⟨hp,hc⟩ := mem_filter.mp hP
  have hV := mem_powerset.mp hp
  have hle : (reachMod m B P).card ≤ m := by simpa [ZMod.card] using card_le_univ (reachMod m B P)
  have hx : P.card ≤ k := by
    by_contra! he
    exact not_le_of_gt hs ((Nat.mul_le_mul_right B.card he.le).trans (hc.trans hle))
  refine ⟨P,hV,hx,?_⟩
  intro x hx z hz
  by_contra hh
  obtain ⟨hxV,ho⟩ := mem_sdiff.mp hx
  have hu := reach_gain hb ho hz hh
  have hnew : insert x P ∈ A := by
    apply mem_filter.mpr
    rw [card_insert_of_notMem ho,Nat.succ_mul]
    exact ⟨mem_powerset.mpr (insert_subset hxV hV),(Nat.add_le_add hc le_rfl).trans hu⟩
  have hlt : 0 < B.card := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hs; omega)
  have := hmax _ hnew
  omega

lemma stable_set {U A : Finset (ZMod m)} (h : ∀ a ∈ A, ∀ z ∈ U, z+a ∈ U)
    (hg : g ∈ spanF A) : U + {g} = U := by
  replace hg := mem_span.mp hg
  induction hg using AddSubgroup.closure_induction with
  | mem x hx =>
    apply eq_of_subset_of_card_le _ (card_add_singleton _ _).ge
    intro y hy
    obtain ⟨z,hz,u,hu,rfl⟩ := mem_add.mp hy
    obtain rfl := mem_singleton.mp hu
    exact h _ hx _ hz
  | zero => exact add_zero _
  | add x y _ _ h1 h2 => rw [← singleton_add_singleton,← add_assoc,h1,h2]
  | neg x _ h1 =>
    calc
      _ = U + {x} + {-x} := congrArg (fun S => S + {-x}) h1.symm
      _ = _ := by rw [add_assoc,singleton_add_singleton,add_neg_cancel]; exact add_zero _

lemma stable_gens (h : ∀ x ∈ V, ∀ z ∈ reachMod m B P, z + (x:ZMod m) ∈ reachMod m B P)
    (hg : g ∈ spanF (gens m V)) (hz : z ∈ reachMod m B P) : z + g ∈ reachMod m B P := by
  have he : reachMod m B P + {g} = reachMod m B P := by
    apply stable_set _ hg
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h y hy
  rw [← he]
  exact mem_add.mpr ⟨_,hz,_,mem_singleton_self _,rfl⟩

lemma stable_residual (h : ∀ x ∈ V, ∀ z ∈ reachMod m B P, z + (x:ZMod m) ∈ reachMod m B P)
    (hT : T ⊆ V) (hz : z ∈ reachMod m B P) :
    z - ((∑ x ∈ T, x : ℕ) : ZMod m) ∈ reachMod m B P := by
  rw [sub_eq_add_neg,Nat.cast_sum]
  apply stable_gens h _ hz
  apply mem_span.mpr
  exact neg_mem (sum_mem fun x hx => mem_span.mp (gen_span (mem_image.mpr ⟨x,hT hx,rfl⟩)))

lemma stable_miss {N n : ℕ} (hV : V ⊆ Icc 1 N)
    (h : ∀ x ∈ V, ∀ z ∈ reachMod m B P, z + (x:ZMod m) ∈ reachMod m B P)
    (hn : (n : ZMod m) ∉ reachMod m B P) :
    ∃ d : ℕ, 0 < d ∧ ¬ d ∣ n ∧ V ⊆ mults d N := by
  apply missing_divisor (m:=m) hV
  intro he
  exact hn (by simpa using stable_gens h he (reach_zero _ _))

end Gap361.Far

namespace Gap361.Far
open Finset

variable {N n t k m a : ℕ} {R P V A : Finset ℕ}

lemma sum_bound (h : A ⊆ Icc 1 N) : ∑ x ∈ A, x ≤ A.card * N := by
  simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s:=A) (f:=fun x => x) (g:=fun _ => N)
    (fun x hx => (mem_Icc.mp (h hx)).2))

lemma sum_partition (A B : Finset ℕ) :
    ∑ x ∈ A, x ≤ (∑ x ∈ A \ B, x) + ∑ x ∈ B, x := by
  apply le_trans (sum_le_sum_of_subset (show A ⊆ (A \ B) ∪ B from
    fun x hx => by
      by_cases h : x ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)))
  rw [sum_union sdiff_disjoint]

lemma select_total (h : V ⊆ Icc 1 N) (ht : t ≤ ∑ x ∈ V, x) :
    ∃ T ⊆ V, (∑ x ∈ T, x) ≤ t ∧ t ≤ (∑ x ∈ T, x) + N := by
  let F := V.powerset.filter fun T => (∑ x ∈ T, x) ≤ t
  obtain ⟨T,hT,hmax⟩ := exists_max_image F (fun T => ∑ x ∈ T, x) ⟨∅,by simp [F]⟩
  obtain ⟨hs,hu⟩ := mem_filter.mp hT
  have hs' := mem_powerset.mp hs
  refine ⟨T,hs',hu,?_⟩
  by_contra! he
  have hh : ¬ V ⊆ T := by
    intro hsub
    have := sum_le_sum_of_subset (f:=fun x => x) hsub
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hh
  have := mem_Icc.mp (h hx)
  have hinc : insert x T ∈ F := by
    apply mem_filter.mpr
    rw [sum_insert hx']
    exact ⟨mem_powerset.mpr (insert_subset hx hs'),by omega⟩
  have hz := hmax _ hinc
  rw [sum_insert hx'] at hz
  omega

lemma stable_hit [NeZero m] (hk : 0 < k) (hn : 5*k*N ≤ n)
    (hr : R ⊆ A) (ha : A ⊆ Icc 1 N) (hp : P ⊆ A \ R) (hkp : P.card ≤ k)
    (hV : V = (A \ R) \ P) (hlarge : n + (∑ x ∈ R, x) ≤ ∑ x ∈ A, x)
    (hm : m ∈ pool R N (8*k^2)) (hb : pool R N (8*k^2) ⊆ Icc 1 m)
    (hs : 2*N < k * (pool R N (8*k^2)).card)
    (hstable : ∀ x ∈ V, ∀ z ∈ reachMod m (pool R N (8*k^2)) P,
      z + (x:ZMod m) ∈ reachMod m (pool R N (8*k^2)) P)
    (hreach : (n:ZMod m) ∈ reachMod m (pool R N (8*k^2)) P) :
    ¬ Good n A := by
  have hsub : V ⊆ A \ R := by rw [hV]; exact sdiff_subset
  have hpa := hp.trans sdiff_subset
  have hv := (hsub.trans sdiff_subset).trans ha
  have hps := (sum_bound (hpa.trans ha)).trans (Nat.mul_le_mul_right N hkp)
  have hvsum : n-5*k*N ≤ ∑ x ∈ V, x := by
    have h2 := sum_partition A R
    have h3 := sum_partition (A \ R) P
    rw [hV]
    rw [mul_assoc 5] at hn ⊢
    omega
  obtain ⟨T,hT,hl,hu⟩ := select_total hv hvsum
  obtain ⟨U,hU,hmod⟩ := mem_reach.mp (stable_residual hstable hT hreach)
  have hsU := (sum_le_sum_of_subset (f:=fun i => i) hU).trans hps
  let v := n-(∑ x ∈ T, x)-(∑ x ∈ U, x)
  have hi : 4*k*N ≤ v ∧ v ≤ (5*k+1)*N := by
    unfold v
    rw [mul_assoc 5] at hn hl hu
    rw [add_mul,one_mul,mul_assoc 4,mul_assoc 5]
    omega
  have hmod' : (v:ZMod m) ∈ spanF (gens m (pool R N (8*k^2))) := by
    have h0 : (∑ x ∈ T, x) ≤ n := by omega
    have h1 : (∑ x ∈ U, x) ≤ n - ∑ x ∈ T, x := by
      rw [mul_assoc 5] at hn hl
      omega
    unfold v; rwa [Nat.cast_sub h1,Nat.cast_sub h0]
  obtain ⟨D,hD,he⟩ := reserve_fill hm hb hs hk hi.1 hi.2 hmod'
  have ht : T ⊆ (A \ R) \ P := by rwa [← hV]
  have htu : Disjoint T U := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (ht hx)).2 (hU hy)
  have hmid : T ∪ U ⊆ A \ R := union_subset (hT.trans hsub) (hU.trans hp)
  have hd : Disjoint (T ∪ U) D :=
    disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hmid hx)).2 (hD hy)
  intro hg
  apply hg ((T ∪ U) ∪ D) (mem_powerset.mpr (union_subset
    (hmid.trans sdiff_subset) (hD.trans hr)))
  rw [sum_union hd,sum_union htu,he]
  rw [mul_assoc 5] at hn hl
  unfold v
  omega

lemma alternative (hk : 0 < k) (hn : 5*k*N ≤ n)
    (hr : R ⊆ A) (ha : A ⊆ Icc 1 N) (hg : Good n A) (hlarge : n + (∑ x ∈ R, x) ≤ ∑ x ∈ A, x)
    (hs : 2*N < k * (pool R N (8*k^2)).card) :
    ∃ d : ℕ, 0 < d ∧ ¬ d ∣ n ∧ (A \ mults d N).card ≤ R.card + k := by
  let B := pool R N (8*k^2)
  have hne : B.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro he
    change 2*N < k * B.card at hs
    rw [he,mul_zero] at hs
    omega))
  let m := B.max' hne
  have hm : m ∈ B := max'_mem _ _
  have hmp := mem_Icc.mp (mem_filter.mp hm).1
  let h0 : NeZero m := ⟨by omega⟩
  have hb : B ⊆ Icc 1 m := by
    intro x hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,le_max' _ _ hx⟩
  obtain ⟨P,hp,hkp,hstable⟩ := bounded_pivots hb (hmp.2.trans_lt hs) (A \ R)
  let V := (A \ R) \ P
  have hmiss : (n:ZMod m) ∉ reachMod m B P :=
    fun he => stable_hit hk hn hr ha hp hkp rfl hlarge hm hb hs hstable he hg
  have hv : V ⊆ Icc 1 N := (sdiff_subset.trans sdiff_subset).trans ha
  obtain ⟨d,hd,hdn,hdiv⟩ := stable_miss hv hstable hmiss
  refine ⟨d,hd,hdn,?_⟩
  have hsub : A \ mults d N ⊆ R ∪ P := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    by_contra h
    have hh := not_or.mp (mt mem_union.mpr h)
    exact ho (hdiv (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hh.1⟩,hh.2⟩))
  exact (card_le_card hsub).trans ((card_union_le R P).trans (Nat.add_le_add le_rfl hkp))

theorem dichotomy (ha : 0 < a) (hN : 2048*a^4 ≤ N) (hn : 20*a*N ≤ n)
    (hs : A ⊆ Icc 1 N) (hg : Good n A) :
    (∑ x ∈ A, x) < n+(N/a+1)*N ∨
      ∃ d : ℕ, 0 < d ∧ ¬ d ∣ n ∧ (A \ mults d N).card ≤ N/a+1 + 4*a := by
  by_cases h : (∑ x ∈ A, x) < n+(N/a+1)*N
  · exact Or.inl h
  have hsize : N/a+1 ≤ A.card := by
    by_contra! he
    have hu := (sum_bound hs).trans (Nat.mul_le_mul_right N he.le)
    have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    omega
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hsize
  have hR : N < R.card * a := by rw [hc,mul_comm]; exact Nat.lt_mul_div_succ _ ha
  have hs' : 2*N < 4*a*(pool R N (8*(4*a)^2)).card :=
    pool_many ha (hr.trans hs) hR (by convert hN using 1; ring)
  rw [← hc]
  exact Or.inr (alternative (by omega : 0 < 4*a) (by nlinarith) hr hs hg
    (by have hx := sum_bound (hr.trans hs); rw [hc] at hx; omega) hs')

end Gap361.Far

namespace Gap361.Far
open Finset

variable {N n p a t : ℕ} {A S : Finset ℕ}

lemma beyond (hs : ∀ x ∈ S, a < x) :
    S.card * (S.card+1) + 2*(S.card*a) ≤ 2 * ∑ x ∈ S, x := by
  let U := S.image (·-a)
  have hi : Set.InjOn (·-a) ↑S := by
    intro x hx y hy he
    have h1 := hs x hx
    have h2 := hs y hy
    change x-a = y-a at he
    omega
  have hc : U.card = S.card := card_image_of_injOn hi
  have hU : ∀ y ∈ U, 1 ≤ y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := hs x hx
    omega
  have he : (∑ y ∈ U, y) + S.card*a = ∑ x ∈ S, x := by
    unfold U
    rw [sum_image hi,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (hs x hx).le
  have h := tri_min U hU
  rw [hc] at h
  omega

lemma displacement (hs : A ⊆ Icc 1 N) :
    A.card * (A.card+1) + 2*(A \ Icc 1 A.card).card^2 ≤ 2 * ∑ x ∈ A, x := by
  let X := A ∩ Icc 1 A.card
  let Y := A \ Icc 1 A.card
  have hx := tri_min X (fun x h => (mem_Icc.mp (mem_inter.mp h).2).1)
  have hy : ∀ y ∈ Y, A.card < y := by
    intro y h
    obtain ⟨ha,ho⟩ := mem_sdiff.mp h
    have := mem_Icc.mp (hs ha)
    exact lt_of_not_ge fun he => ho (mem_Icc.mpr ⟨this.1,he⟩)
  have hu := beyond hy
  have hc : Y.card + X.card = A.card := card_sdiff_add_card_inter _ _
  have he : (∑ y ∈ Y, y) + ∑ x ∈ X, x = ∑ z ∈ A, z := by
    have hxy : Y = A \ X := by ext x; simp [X,Y]
    rw [hxy,sum_sdiff (show X ⊆ A from inter_subset_left)]
  change A.card * (A.card+1) + 2*Y.card^2 ≤ _
  rw [← he]
  have h : A.card * (A.card+1) + 2*Y.card^2 =
      X.card*(X.card+1) + (Y.card*(Y.card+1) + 2*(Y.card*A.card)) := by
    nth_rw 1 [← hc]
    nth_rw 1 [← hc]
    nth_rw 1 [← hc]
    ring
  rw [h]
  omega

def scale (p : ℕ) := 4*p^2

def ready (n N p : ℕ) := 0 < p ∧ 2048*(scale p)^4 ≤ N ∧ 20*scale p*N ≤ n

instance (n N p : ℕ) : Decidable (ready n N p) := by unfold ready; infer_instance

lemma size_floor (h : ready n N p) : 0 < N ∧ N < n := by
  obtain ⟨hp,hN,hn⟩ := h
  have ha : 0 < scale p := by unfold scale; positivity
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  exact ⟨h0,lt_of_lt_of_le (by nlinarith) hn⟩

lemma slack (h : ready n N p) :
    scale p * (N/scale p+1+4*scale p) ≤ 2*N := by
  obtain ⟨hp,hN,hn⟩ := h
  let a := scale p
  have ha : 0 < a := by unfold a scale; positivity
  have h1 : a ≤ a^4 := by simpa using Nat.pow_le_pow_right ha (by decide : 1 ≤ 4)
  have h2 : a^2 ≤ a^4 := Nat.pow_le_pow_right ha (by decide)
  have h3 : a*(N/a) ≤ N := Nat.mul_div_le N a
  change 2048*a^4 ≤ N at hN
  change a * (N/a+1+4*a) ≤ 2*N
  nlinarith

lemma linear_slack (h : ready n N p) : N/scale p+1+4*scale p ≤ N/p := by
  have hp := h.1
  have hh : 2*p ≤ scale p := by unfold scale; nlinarith
  have hu := (Nat.mul_le_mul_right _ hh).trans (slack h)
  rw [Nat.le_div_iff_mul_le hp]
  nlinarith

lemma square_slack (h : ready n N p) (he : t^2 ≤ 2*(N/scale p+3)*N) : t ≤ N/p := by
  have hp := h.1
  have hh : 0 < scale p := by unfold scale; positivity
  have hv : scale p * (N/scale p+3) ≤ 2*N :=
    (Nat.mul_le_mul_left _ (by omega : N/scale p+3 ≤ N/scale p+1+4*scale p)).trans (slack h)
  have he2 : (t*p)^2 ≤ N^2 := by
    have hx := Nat.mul_le_mul_right (p^2) he
    have hy := Nat.mul_le_mul_right N hv
    unfold scale at hx hy
    nlinarith
  rw [Nat.le_div_iff_mul_le hp]
  by_contra! ht
  exact not_le_of_gt (Nat.pow_lt_pow_left ht (by decide)) he2

lemma target_slack (h : ready n N p) (hs : A ⊆ Icc 1 N)
    (hl : tri (n-1) ≤ A.card)
    (ht : (∑ x ∈ A, x) < n + (N/scale p+1)*N) :
    (A \ Icc 1 A.card).card ≤ N/p ∧ A.card ≤ tri (n-1) + N/p := by
  have hN := (size_floor h).1
  have hn := (size_floor h).2
  have ha : A.card ≤ N := by simpa using card_le_card hs
  have h0 := tri_large (n-1)
  have h1 := displacement hs
  have h2 := Nat.mul_le_mul (show tri (n-1)+1 ≤ A.card+1 by omega)
    (show tri (n-1)+2 ≤ A.card+2 by omega)
  have h3 : 2*n ≤ (tri (n-1)+1)*(tri (n-1)+2) + 1 := by omega
  have h4 : 2*n ≤ A.card*(A.card+1)+5*N := by nlinarith
  constructor
  · apply square_slack h
    nlinarith
  · have hu : (A.card - tri (n-1))^2 ≤ 2*(N/scale p+3)*N := by
      let u := A.card-tri (n-1)
      have he : A.card = u + tri (n-1) := (Nat.sub_add_cancel hl).symm
      have h5 : A.card*(A.card+1) ≥ u^2 + tri (n-1)*(tri (n-1)+1) := by
        rw [he]; nlinarith
      change u^2 ≤ _
      nlinarith
    have := square_slack h hu
    omega

end Gap361.Far

namespace Gap361.Far
open Finset

def shapes (N : ℕ) := ((range (N+1)).image (Icc 1 ·)) ∪
  ((Icc 1 N).image fun d => mults d N)

def rough (n N : ℕ) := max (min N (tri (n-1))) (N/q n)

variable {n N p d : ℕ} {A B : Finset ℕ}

lemma shape_sub (hb : B ∈ shapes N) : B ⊆ Icc 1 N := by
  rcases mem_union.mp hb with hh|hh
  · obtain ⟨m,hm,rfl⟩ := mem_image.mp hh
    exact Icc_subset_Icc le_rfl (Nat.le_of_lt_succ (mem_range.mp hm))
  · obtain ⟨m,_,rfl⟩ := mem_image.mp hh
    exact filter_subset _ _

lemma shape_count (N : ℕ) : (shapes N).card ≤ 2*N+1 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_range,Nat.card_Icc,Nat.add_sub_cancel]
  omega

lemma shape_mod (hd : 0 < d) (N : ℕ) : mults d N ∈ shapes N := by
  by_cases h : d ≤ N
  · exact mem_union_right _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,h⟩,rfl⟩)
  have he : mults d N = ∅ :=
    card_eq_zero.mp (by rw [mults_card hd,Nat.div_eq_of_lt (by omega)])
  exact mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [he]⟩)

lemma shape_gap (h : B.card ≤ A.card) : (B \ A).card ≤ (A \ B).card := by
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  omega

lemma rough_le (hn : 0 < n) (N : ℕ) : rough n N ≤ F n N :=
  max_le (low_tri hn N) (low_mult hn N)

theorem near_shape (h : ready n N p) (hs : A ⊆ Icc 1 N) (hg : Good n A)
    (hl : rough n N ≤ A.card) :
    (∃ B ∈ shapes N, (B \ A).card ≤ N/p ∧ (A \ B).card ≤ N/p) ∧
    A.card ≤ rough n N + N/p := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (size_floor h).2
  have hsize : A.card ≤ N := by simpa using card_le_card hs
  have hi : Icc 1 A.card ∈ shapes N := mem_union_left _
    (mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩)
  have ht : min N (tri (n-1)) ≤ rough n N := le_max_left _ _
  have hpre : (Icc 1 A.card).card = A.card := by simp
  have hx := shape_gap hpre.le
  have hnn : 0 ≤ N/p := Nat.zero_le _
  by_cases hbig : N ≤ tri (n-1)
  · have h0 : A.card = N := by omega
    have he : A = Icc 1 N := eq_of_subset_of_card_le hs (by simp [h0])
    have hh : (A \ Icc 1 A.card).card = 0 := by rw [h0,he]; simp
    exact ⟨⟨_,hi,by omega,by omega⟩,by omega⟩
  have ha : 0 < scale p := by have := h.1; unfold scale; positivity
  rcases dichotomy ha h.2.1 h.2.2 hs hg with he|he
  · obtain ⟨h1,h2⟩ := target_slack h hs (by omega) he
    exact ⟨⟨_,hi,hx.trans h1,h1⟩,by omega⟩
  · obtain ⟨d,hd,hdn,hh⟩ := he
    have hu := hh.trans (linear_slack h)
    have hq : (mults d N).card ≤ rough n N := by
      rw [mults_card hd]
      exact (Nat.div_le_div_left (q_le hn hd hdn) (q_spec hn).1).trans (le_max_right _ _)
    have := le_card_sdiff (mults d N) A
    refine ⟨⟨_,shape_mod hd _,(shape_gap (hq.trans hl)).trans hu,hu⟩,?_⟩
    omega

theorem estimate (h : ready n N p) :
    rough n N ≤ F n N ∧ F n N ≤ rough n N + N/p := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (size_floor h).2
  have hl := rough_le hn N
  obtain ⟨A,hs,hg,he⟩ := attained hn N
  exact ⟨hl,he ▸ (near_shape h hs hg (by rwa [he])).2⟩

end Gap361.Far

namespace Gap361.Far
open Finset

def knob (n N : ℕ) := Nat.sqrt (min (Nat.sqrt (Nat.sqrt (N/2048))) (n/N/20) / 4)
def reachRadius (n N : ℕ) := if knob n N = 0 then N else N / knob n N

def candidates (n N : ℕ) := ball (Icc 1 N) (reachRadius n N)

def price (n N : ℕ) :=
  (2*N+1) * (∑ i ∈ range (reachRadius n N+1), coeff N i)^2

def rangeFor (n : ℕ) (A : Finset ℕ) := if safe n A then range A.card else ∅

def solve (n N : ℕ) :=
  let H := candidates n N
  ((shapes N).biUnion fun B => H.biUnion fun U =>
    H.biUnion fun V => rangeFor n ((B \ U) ∪ V)).card

variable {n N p : ℕ} {A B : Finset ℕ}

lemma knob_spec (hN : 0 < N) (hp : 0 < p) : p ≤ knob n N ↔ ready n N p := by
  unfold knob ready scale
  rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide),le_min_iff,Nat.le_sqrt,Nat.le_sqrt,
    Nat.le_div_iff_mul_le (by decide),Nat.le_div_iff_mul_le (by decide),Nat.le_div_iff_mul_le hN]
  simp only [hp,true_and]
  ring_nf

lemma radius_le (h : ready n N p) : reachRadius n N ≤ N/p := by
  have hi := (knob_spec (size_floor h).1 h.1).mpr h
  rw [reachRadius,if_neg (by have := h.1; omega)]
  exact Nat.div_le_div_left hi h.1

lemma close_to_shape (hN : N < n) (hs : A ⊆ Icc 1 N) (hg : Good n A) (he : A.card = F n N) :
    ∃ B ∈ shapes N, (B \ A).card ≤ reachRadius n N ∧ (A \ B).card ≤ reachRadius n N := by
  rw [reachRadius]
  split
  next h =>
    have h0 : ∅ ∈ shapes N :=
      mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩)
    have hc : A.card ≤ N := by simpa using card_le_card hs
    exact ⟨_,h0,by simp,by simpa using hc⟩
  next h =>
    have h0 : 0 < N := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at h
      simp [knob] at h
    have hk := (knob_spec (n:=n) h0 (Nat.pos_of_ne_zero h)).mp le_rfl
    exact (near_shape hk hs hg (by rw [he]; exact rough_le (by omega) _)).1

theorem solve_exact (hN : N < n) : solve n N = F n N := by
  let H := candidates n N
  let S := (shapes N).biUnion fun B => H.biUnion fun U =>
    H.biUnion fun V => rangeFor n ((B \ U) ∪ V)
  have he : S = range (F n N) := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨B,hB,hi⟩ := mem_biUnion.mp hi
      obtain ⟨U,_,hi⟩ := mem_biUnion.mp hi
      obtain ⟨V,hV,hi⟩ := mem_biUnion.mp hi
      have hs : (B \ U) ∪ V ⊆ Icc 1 N := union_subset (sdiff_subset.trans (shape_sub hB)) (mem_ball.mp hV).1
      rw [rangeFor] at hi
      split at hi
      next h =>
        have hv := (safe_iff (hs.trans (Icc_subset_Icc le_rfl (by omega : N ≤ n-1)))).mp h
        exact range_mono (feasible hs hv) hi
      next => exact False.elim (notMem_empty _ hi)
    · obtain ⟨A,hs,hg,hc⟩ := attained (by omega : 0 < n) N
      obtain ⟨B,hB,hl,hu⟩ := close_to_shape hN hs hg hc
      have hh : B \ (B \ A) ∪ (A \ B) = A := by ext; simp; tauto
      have ha : safe n A = true := (safe_iff (hs.trans (Icc_subset_Icc le_rfl (by omega)))).mpr hg
      intro i hi
      refine mem_biUnion.mpr ⟨B,hB,mem_biUnion.mpr ⟨B \ A,mem_ball.mpr
        ⟨sdiff_subset.trans (shape_sub hB),hl⟩,mem_biUnion.mpr ⟨A \ B,
        mem_ball.mpr ⟨sdiff_subset.trans hs,hu⟩,?_⟩⟩⟩
      rwa [hh,rangeFor,if_pos ha,hc]
  exact (congrArg card he).trans (card_range _)

def attempts (n N : ℕ) := (shapes N) ×ˢ ((candidates n N) ×ˢ (candidates n N))

lemma price_eq (n N : ℕ) :
    price n N = (2*N+1) * (binTail N (reachRadius n N))^2 := by
  simp only [price,coeff_eq,binTail]

theorem attempt_bound (n N : ℕ) : (attempts n N).card ≤ price n N := by
  rw [attempts,card_product,card_product,price_eq,candidates,card_ball,Nat.card_Icc,
    Nat.add_sub_cancel,pow_two]
  exact Nat.mul_le_mul_right _ (shape_count N)

end Gap361.Far

namespace Gap361.Large
open Finset
open Gap361.Far
variable {m n z t N : ℕ} {A B : Finset ℕ}

lemma reverse_good (hg : Good n A) (he : n+t = ∑ x ∈ A, x) : Good t A := by
  intro T ht h
  have hs := mem_powerset.mp ht
  have := sum_sdiff hs (f:=fun x => x)
  exact hg (A \ T) (mem_powerset.mpr sdiff_subset) (by omega)

lemma dense_pair (hm : 64 ≤ m) (hb : 8*(Icc 1 m \ B).card ≤ m)
    (hl : m/3 ≤ z) (hu : z ≤ m/2+m) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x+y = z := by
  let D := Icc 1 m \ B
  let J := Icc (max 1 (z-m)) (min m (z-1))
  let E := insert (z/2) (D ∪ D.image (z-·))
  have he : E.card < J.card := by
    have h := (card_insert_le (z/2) (D ∪ D.image (z-·))).trans
      (Nat.succ_le_succ (card_union_le _ _))
    have h' : (D.image (z-·)).card ≤ D.card := card_image_le
    change 8*D.card ≤ m at hb
    unfold J E
    rw [Nat.card_Icc]
    omega
  obtain ⟨x,hx,ho⟩ := not_subset.mp (show ¬ J ⊆ E from fun h => not_le_of_gt he (card_le_card h))
  have hl' := mem_Icc.mp hx
  simp only [E,mem_insert,mem_union,not_or] at ho
  have hxB : x ∈ B := by
    by_contra h
    exact ho.2.1 (mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),h⟩)
  have hyB : z-x ∈ B := by
    by_contra h
    have hy : z-x ∈ D := mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),h⟩
    exact ho.2.2 (mem_image.mpr ⟨_,hy,by omega⟩)
  exact ⟨x,hxB,z-x,hyB,by omega,by omega⟩

lemma upper_stock (hm : 64 ≤ m) (hb : 16*(Icc 1 m \ A).card ≤ m)
    (ht : 256*t ≤ m^2) :
    ∃ T ⊆ A, (∑ x ∈ T, x) ≤ t - m/2 ∧ t - m/2 ≤ (∑ x ∈ T, x) + m ∧ 32*T.card ≤ m := by
  let V := A ∩ Ioc (m/2) m
  have hv : V ⊆ Icc 1 m := inter_subset_right.trans (by
    intro x hx
    have := mem_Ioc.mp hx
    exact mem_Icc.mpr (by omega))
  have hsize : m ≤ 4*V.card := by
    have hs : Ioc (m/2) m ⊆ V ∪ (Icc 1 m \ A) := by
      intro x hx
      by_cases h : x ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨h,hx⟩)
      · have := mem_Ioc.mp hx
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),h⟩)
    have h := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at h
    omega
  have lower : ∀ T ⊆ V, m*T.card ≤ 2*∑ x ∈ T, x := by
    intro T hT
    rw [mul_sum]
    have h : ∑ _x ∈ T, m ≤ ∑ x ∈ T, 2*x := by
      apply sum_le_sum
      intro x hx
      have := mem_Ioc.mp (mem_inter.mp (hT hx)).2
      omega
    simpa [sum_const,smul_eq_mul,mul_comm] using h
  have hsum : t-m/2 ≤ ∑ x ∈ V, x := by
    apply (Nat.sub_le t _).trans
    nlinarith [Nat.mul_le_mul_left m hsize, lower _ Subset.rfl]
  obtain ⟨T,hT,h1,h2⟩ := select_total hv hsum
  refine ⟨T,hT.trans inter_subset_left,h1,h2,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m)
  nlinarith [lower T hT,Nat.sub_le t (m/2)]

lemma middle_fill (hm : 64 ≤ m) (hb : 16*(Icc 1 m \ A).card ≤ m)
    (ht : 256*t ≤ m^2) (hl : m/3 < t) : ¬ Good t A := by
  obtain ⟨T,hT,h1,h2,h3⟩ := upper_stock hm hb ht
  have hsmall : 8*(Icc 1 m \ (A \ T)).card ≤ m := by
    have hs : Icc 1 m \ (A \ T) ⊆ (Icc 1 m \ A) ∪ T := by
      intro x hx
      simp only [mem_sdiff,mem_union] at hx ⊢
      tauto
    have := (card_le_card hs).trans (card_union_le _ _)
    omega
  obtain ⟨x,hx,y,hy,hne,he⟩ :=
    dense_pair (z:=t-∑ u ∈ T, u) hm hsmall (by omega) (by omega)
  obtain ⟨hxA,hxT⟩ := mem_sdiff.mp hx
  obtain ⟨hyA,hyT⟩ := mem_sdiff.mp hy
  intro hg
  apply hg (insert x (insert y T)) (mem_powerset.mpr (insert_subset hxA (insert_subset hyA hT)))
  rw [sum_insert (by simp [hne,hxT]),sum_insert hyT]
  omega

lemma near_total (ha : A ⊆ Icc 1 N) (hm : m = A.card) (hm0 : 64 ≤ m)
    (hn : 2*n ≤ m*(m+1)) (hg : Good n A) :
    n ≤ ∑ x ∈ A, x ∧ m^2 < 256*((∑ x ∈ A, x) - n) := by
  have hd := displacement ha
  rw [← hm] at hd
  have hs : n ≤ ∑ x ∈ A, x := by omega
  let t := (∑ x ∈ A, x) - n
  have hr : Good t A := reverse_good hg (Nat.add_sub_of_le hs)
  refine ⟨hs,?_⟩
  change m^2 < 256*t
  have he : n+t = ∑ x ∈ A, x := Nat.add_sub_of_le hs
  by_contra! ht
  by_cases hl : t ≤ m/2
  · have h0 : 0 < t := Nat.pos_of_ne_zero (by
      intro h
      exact hr ∅ (mem_powerset.mpr (empty_subset _)) (by simp [h]))
    have ho : t ∉ A := fun hh => not_single hr hh rfl
    have hi : ∀ x ∈ insert t A, 1 ≤ x := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact h0
      · exact (mem_Icc.mp (ha hx)).1
    have hu := tri_min (insert t A) hi
    rw [card_insert_of_notMem ho,sum_insert ho,← hm] at hu
    nlinarith [show 2*t ≤ m by omega]
  have hgap : (Icc 1 m \ A).card = (A \ Icc 1 m).card := by
    have h := card_sdiff_add_card_inter (Icc 1 m) A
    rw [inter_comm,Nat.card_Icc,Nat.add_sub_cancel] at h
    have := card_sdiff_add_card_inter A (Icc 1 m)
    omega
  have hb : 16*(Icc 1 m \ A).card ≤ m := by
    rw [hgap]
    by_contra! h
    have h1 := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith
  exact middle_fill hm0 hb ht (by omega) hr
end Gap361.Large

namespace Gap361.Large
open Finset
open Gap361.Far
variable {A R V : Finset ℕ} {r m a n t N d e : ℕ}

lemma disjoint_chunks (_hs : R ⊆ A)
    (hl : ∀ S ⊆ A, S.card = R.card → (∑ x ∈ R, x) ≤ ∑ x ∈ S, x)
    (k : ℕ) (hv : V ⊆ A) (hk : k*R.card ≤ V.card) :
    k*(∑ x ∈ R, x) ≤ ∑ x ∈ V, x := by
  induction k generalizing V with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hk ⊢
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq (show R.card ≤ V.card by omega)
    have hc := card_sdiff_add_card_eq_card hu
    exact (Nat.add_le_add (ih (sdiff_subset.trans hv) (by omega))
      (hl U (hu.trans hv) he)).trans_eq (sum_sdiff hu)

lemma light_chunk (h : 4*r ≤ A.card) :
    ∃ R ⊆ A, R.card = r ∧ 4*(∑ x ∈ R, x) ≤ ∑ x ∈ A, x := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
  obtain ⟨R,hR,hmin⟩ := exists_min_image (powersetCard r A) (fun S => ∑ x ∈ S, x)
    ⟨T,mem_powersetCard.mpr ⟨hT,ht⟩⟩
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hR
  exact ⟨R,hs,hc,disjoint_chunks hs (fun S hS he =>
    hmin S (mem_powersetCard.mpr ⟨hS,he.trans hc⟩)) 4 Subset.rfl (by omega)⟩

def allowance (N a : ℕ) := N/a+1+4*a

lemma heavy_target (ha : 0 < a) (hN : 2048*a^4 ≤ N) (hn : 20*a*N ≤ n)
    (hs : A ⊆ Icc 1 N) (hg : Good n A) (hc : 4*(N/a+1) ≤ A.card)
    (he : 4*n ≤ 3*(∑ x ∈ A, x)) :
    ∃ d : ℕ, 0 < d ∧ ¬d ∣ n ∧ (A \ mults d N).card ≤ allowance N a := by
  obtain ⟨R,hr,hc',hu⟩ := light_chunk hc
  have hR : N < R.card * a := by rw [hc',mul_comm]; exact Nat.lt_mul_div_succ _ ha
  have hpool : 2*N < 4*a*(pool R N (8*(4*a)^2)).card :=
    pool_many ha (hr.trans hs) hR (by convert hN using 1; ring)
  unfold allowance
  rw [← hc']
  exact alternative (by omega : 0 < 4*a) (by nlinarith) hr hs hg (by omega) hpool

lemma either_side (ha : 0 < a) (hN : 2048*a^4 ≤ N) (hn : 20*a*N ≤ n)
    (hs : A ⊆ Icc 1 N) (hg : Good n A) (hc : 4*(N/a+1) ≤ A.card)
    (hgap : n+20*a*N ≤ ∑ x ∈ A, x) :
    ∃ d : ℕ, 2 ≤ d ∧ (A \ mults d N).card ≤ allowance N a := by
  have hh : n ≤ ∑ x ∈ A, x := by omega
  let t := (∑ x ∈ A, x)-n
  have ht : 20*a*N ≤ t := by unfold t;omega
  have h0 : ∃ v : ℕ, 20*a*N ≤ v ∧ Good v A ∧ 4*v ≤ 3*(∑ x ∈ A, x) := by
    by_cases h : 2*n ≤ ∑ x ∈ A, x
    · exact ⟨n,hn,hg,by omega⟩
    · exact ⟨t,ht,reverse_good hg (Nat.add_sub_of_le hh),by unfold t;omega⟩
  obtain ⟨v,hv,hg',he⟩ := h0
  obtain ⟨d,hd,hdv,hc'⟩ := heavy_target ha hN hv hs hg' hc he
  exact ⟨d,by by_contra! hu'; exact hdv (by rw [show d=1 by omega];exact one_dvd _),hc'⟩

lemma dense_multiples (hd : 2 ≤ d) (hv : V ⊆ mults d N) :
    V.card*(V.card+1) ≤ ∑ x ∈ V, x := by
  have hf : ∀ x ∈ V, d*(x/d) = x := fun x hx => Nat.mul_div_cancel' (mem_filter.mp (hv hx)).2
  have hI : Set.InjOn (fun x => x/d) (↑V : Set ℕ) := by
    intro x hx y hy he
    exact (hf x hx).symm.trans ((congrArg (d*·) he).trans (hf y hy))
  have hm := tri_min (V.image (·/d)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_Icc.mp (mem_filter.mp (hv hx)).1
    have hp := hf x hx
    by_contra! h
    rw [Nat.eq_zero_of_le_zero (by omega : x/d ≤ 0),mul_zero] at hp
    omega)
  rw [card_image_of_injOn hI,sum_image hI] at hm
  apply hm.trans
  apply (Nat.mul_le_mul_right _ hd).trans
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl hf)

lemma multiples_again (ha : 0 < a) (hN : 2048*a^4 ≤ N) (hn : 20*a*N ≤ n)
    (hv : V ⊆ mults d N) (hg : Good n V) (hd : 2 ≤ d)
    (h64 : 64 ≤ m) (hwidth : 16*allowance N a ≤ m)
    (htri : 2*n ≤ (m+1)*(m+2)) (hbig : m ≤ V.card + 2*allowance N a) :
    ∃ e : ℕ, 0 < e ∧ ¬e ∣ n ∧ (V \ mults e N).card ≤ allowance N a := by
  have h1 : 7*m ≤ 8*V.card := by omega
  have h2 : 4*(N/a+1) ≤ V.card := by unfold allowance at *;omega
  apply heavy_target ha hN hn (hv.trans (filter_subset _ _)) hg h2
  have ht := dense_multiples hd hv
  nlinarith [Nat.mul_le_mul h1 h1,Nat.mul_le_mul_right m h64]

end Gap361.Large

namespace Gap361.Large
open Finset
variable {n N a Q m d : ℕ}

structure Window (n N Q a : ℕ) : Prop where
  hn : 0 < n
  hq : Q = q n
  h2 : 2 ≤ Q
  ha : 0 < a
  hN : 2048*a^4 ≤ N
  room : 20*a*N + 2*Q*N ≤ n
  low : 1024 ≤ N/Q
  reserve : 16*allowance N a ≤ N/Q
  width : 512*(20*a*N) ≤ (N/Q)^2
  halfgap : N/(2*Q) + 3*allowance N a < N/Q
  separation : N/(Q+1) + 2*Q < N/Q
  blocks : Q*Q ≤ N

def regime (n N : ℕ) : Prop :=
  2048*(32*q n)^4 ≤ N ∧ 642*q n*N ≤ n

instance (n N : ℕ) : Decidable (regime n N) := by unfold regime; infer_instance

lemma of_regime (hn : 0 < n) (h : regime n N) : Window n N (q n) (32*q n) := by
  let Q := q n
  let M := N/Q
  have h2 : 2 ≤ Q := q_two hn
  have hQ : 0 < Q := by omega
  have hN : 2048*(32*Q)^4 ≤ N := h.1
  have hx : 1000000*Q^2*Q ≤ N := by
    have hh : (32*Q)^3 ≤ (32*Q)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [Nat.zero_le (Q^3)]
  have hl : 1000000*Q^2 ≤ M := (Nat.le_div_iff_mul_le hQ).mpr hx
  have hM : 1024 ≤ M := by nlinarith
  have hsq : Q*Q ≤ N := by nlinarith [Nat.mul_le_mul_left (1000000*Q^2) hQ]
  have hu : N < Q*(M+1) := Nat.lt_mul_div_succ N hQ
  have hc : 16*allowance N (32*Q) ≤ M := by
    have hh : 32*(N/(32*Q)) ≤ M := by
      apply (Nat.le_div_iff_mul_le hQ).mpr
      nlinarith [Nat.div_mul_le_self N (32*Q)]
    unfold allowance
    nlinarith
  have hw : 512*(20*(32*Q)*N) ≤ M^2 := by
    nlinarith [Nat.mul_le_mul_left Q hu.le,Nat.mul_le_mul_right M hl]
  have hf : 2*(N/(2*Q)) ≤ M := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    nlinarith [Nat.div_mul_le_self N (2*Q)]
  have hs : N/(Q+1)+2*Q < M := by
    by_contra! he
    nlinarith [Nat.mul_le_mul_right (Q+1) he,Nat.div_mul_le_self N (Q+1)]
  exact ⟨hn,rfl,h2,by omega,hN,by convert h.2 using 1;ring,hM,hc,hw,
    show N/(2*Q)+3*allowance N (32*Q) < M by omega,hs,hsq⟩

lemma Window.large (w : Window n N Q a) : 20*a*N ≤ n := by have := w.room;omega

lemma Window.short (w : Window n N Q a) (_hd : 0 < d)
    (hb : N/Q ≤ m) (hc : m ≤ N/d + 3*allowance N a) : d < 2*Q := by
  by_contra! hh
  have h1 : N/d ≤ N/(2*Q) := Nat.div_le_div_left hh (show 0 < 2*Q from by have := w.h2;omega)
  have := w.halfgap
  omega
end Gap361.Large

namespace Gap361.Large
open Finset

def ray (Q r l : ℕ) := (range l).image fun i => Q*i+r

variable {Q r l n N : ℕ} {D A B C : Finset ℕ}

lemma ray_card (hQ : 0 < Q) (r l : ℕ) : (ray Q r l).card = l := by
  rw [ray,card_image_of_injective,card_range]
  exact fun i j he => Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel he)

lemma ray_bounds (_hQ : 0 < Q) (hr : 0 < r) (hr' : r < Q) (hl : l ≤ Q)
    (hN : Q*Q ≤ N) : ray Q r l ⊆ Icc 1 N := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := Nat.mul_le_mul_left Q (show i+1 ≤ Q from (mem_range.mp hi).trans_le hl)
  rw [Nat.mul_succ] at this
  exact mem_Icc.mpr (by omega)

lemma ray_mod {x : ℕ} (hx : x ∈ ray Q r l) (hr : r < Q) : x % Q = r := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

lemma ray_cast [NeZero Q] {x : ℕ} (hx : x ∈ ray Q r l) : (x:ZMod Q) = r := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  simp

lemma signed_good [NeZero Q] (_hQ : 2 ≤ Q) (_h0 : 0 < n%Q)
    (hA : ∀ x ∈ A, (x:ZMod Q) = 0) (hB : ∀ x ∈ B, (x:ZMod Q) = 1)
    (hC : ∀ x ∈ C, (x:ZMod Q) = -1) (hBC : Disjoint B C)
    (hd : Disjoint A (B ∪ C)) (hl : B.card < n%Q) (hu : C.card + n%Q < Q) :
    Good n (A ∪ (B ∪ C)) := by
  intro T ht he
  have hs := mem_powerset.mp ht
  have hu' := (card_le_card (inter_subset_right (s₁:=T) (s₂:=C))).trans (le_refl C.card)
  have hl' := card_le_card (inter_subset_right (s₁:=T) (s₂:=B))
  have e : (n:ZMod Q) = ((T ∩ B).card:ZMod Q) - ((T ∩ C).card:ZMod Q) := by
    nth_rw 1 [he]
    have hT : T = (T ∩ A) ∪ ((T ∩ B) ∪ (T ∩ C)) := by
      rw [← inter_union_distrib_left,← inter_union_distrib_left,inter_eq_left.mpr hs]
    rw [Nat.cast_sum]
    nth_rw 1 [hT]
    have h1 : Disjoint (T ∩ A) ((T ∩ B) ∪ (T ∩ C)) :=
      hd.mono inter_subset_right (union_subset_union inter_subset_right inter_subset_right)
    have h2 : Disjoint (T ∩ B) (T ∩ C) := hBC.mono inter_subset_right inter_subset_right
    rw [sum_union h1,sum_union h2,
      sum_congr (s₂:=T ∩ A) rfl (fun x hx => hA x (mem_inter.mp hx).2),
      sum_congr (s₂:=T ∩ B) rfl (fun x hx => hB x (mem_inter.mp hx).2),
      sum_congr (s₂:=T ∩ C) rfl (fun x hx => hC x (mem_inter.mp hx).2)]
    simp [sub_eq_add_neg]
  have he' : (((n%Q)+(T ∩ C).card:ℕ):ZMod Q) = ((T ∩ B).card:ZMod Q) := by
    rw [Nat.cast_add,ZMod.natCast_mod,e,sub_add_cancel]
  have h1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he').eq_of_lt_of_lt
    (by omega) (by omega)
  omega

theorem modular_plus (hn : 0 < n) (hQ : Q = q n) (hN : Q*Q ≤ N) :
    N/Q + (Q-2) ≤ F n N := by
  have hQ0 : 0 < Q := by rw [hQ];exact (q_spec hn).1
  have hQn : ¬Q ∣ n := by rw [hQ];exact (q_spec hn).2
  have h0 : 0 < n%Q := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hQn)
  have h1 := Nat.mod_lt n hQ0
  have hQ2 : 2 ≤ Q := by omega
  have inst : NeZero Q := ⟨hQ0.ne'⟩
  let A := mults Q N
  let B := ray Q 1 (n%Q-1)
  let C := ray Q (Q-1) (Q-n%Q-1)
  have hb : B.card = n%Q-1 := ray_card hQ0 _ _
  have hc : C.card = Q-n%Q-1 := ray_card hQ0 _ _
  have hB : ∀ x ∈ B, x%Q = 1 := fun _ hx => ray_mod hx (by omega)
  have hC : ∀ x ∈ C, x%Q = Q-1 := fun _ hx => ray_mod hx (by omega)
  have hBC : Disjoint B C := by
    apply disjoint_left.mpr
    intro x hx hy
    have := hB x hx
    have := hC x hy
    have h := card_pos.mpr (show B.Nonempty from ⟨x,hx⟩)
    omega
  have hd : Disjoint A (B ∪ C) := by
    apply disjoint_left.mpr
    intro x hx hy
    have ha := Nat.mod_eq_zero_of_dvd (mem_filter.mp hx).2
    rcases mem_union.mp hy with h|h
    · have := hB x h;omega
    · have := hC x h;omega
  have hs : A ∪ (B ∪ C) ⊆ Icc 1 N :=
    union_subset (filter_subset _ _) (union_subset
      (ray_bounds hQ0 (by omega) (by omega) (by omega) hN)
      (ray_bounds hQ0 (by omega) (by omega) (by omega) hN))
  have hg : Good n (A ∪ (B ∪ C)) := by
    apply signed_good hQ2 h0 _ _ _ hBC hd (by omega) (by omega)
    · exact fun x hx => (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hx).2
    · intro x hx
      rw [ray_cast hx,Nat.cast_one]
    · intro x hx
      rw [ray_cast hx,Nat.cast_sub (by omega : 1 ≤ Q),ZMod.natCast_self,Nat.cast_one,zero_sub]
  have hu := feasible hs hg
  rw [card_union_of_disjoint hd,card_union_of_disjoint hBC,show A.card = N/Q from mults_card hQ0] at hu
  omega
end Gap361.Large

namespace Gap361.Large
open Finset
open Gap361.Far
variable {n q₀ N : ℕ} {U : Finset ℕ}

lemma missing_target [NeZero q₀] (_hn : 0 < n) (hq : ∀ d : ℕ, 0 < d → d ∣ q₀ → ¬ d ∣ n → q₀ ≤ d)
    (hU : U ⊆ Icc 1 N) (hu : ∀ x ∈ U, ¬q₀ ∣ x)
    (h : (n:ZMod q₀) ∉ reachMod q₀ ∅ U) :
    U.card + 1 ≤ (reachMod q₀ ∅ U).card := by
  induction U using Finset.induction_on with
  | empty => exact card_pos.mpr ⟨_,reach_zero _ _⟩
  | @insert x U hx ih =>
    have hsub := (subset_insert x U).trans hU
    have he := reach_mono (B:=∅) (m:=q₀) (subset_insert x U)
    have hl := ih hsub (fun y hy => hu y (mem_insert_of_mem hy)) (fun ha => h (he ha))
    rw [card_insert_of_notMem hx]
    suffices reachMod q₀ ∅ U ⊂ reachMod q₀ ∅ (insert x U) from
      Nat.succ_le_of_lt (hl.trans_lt (card_lt_card this))
    refine ⟨he,?_⟩
    intro hback
    let V : Finset ℕ := {x,q₀}
    have hv : V ⊆ Icc 1 (N+q₀) := by
      have h0 : 0 < q₀ := NeZero.pos _
      have hx' := mem_Icc.mp (hU (mem_insert_self x U))
      intro y hy
      simp only [V,mem_insert,mem_singleton] at hy
      exact mem_Icc.mpr (by omega)
    have ht : ∀ y ∈ V, ∀ z ∈ reachMod q₀ ∅ U, z + (y:ZMod q₀) ∈ reachMod q₀ ∅ U := by
      intro y hy z hz
      simp only [V,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hback (reach_plus hz hx)
      · simpa using hz
    obtain ⟨d,hd,hdn,hdiv⟩ := stable_miss hv ht (fun ha => h (he ha))
    have hdq : d ∣ q₀ := (mem_filter.mp (hdiv (by simp [V]))).2
    have hdx : d ∣ x := (mem_filter.mp (hdiv (by simp [V]))).2
    have h0 : d = q₀ := le_antisymm (Nat.le_of_dvd (NeZero.pos _) hdq)
      (hq d hd hdq hdn)
    exact hu _ (mem_insert_self x U) (h0 ▸ hdx)

theorem hit_residue [NeZero q₀] (hn : 0 < n) (hq : ∀ d : ℕ, 0 < d → d ∣ q₀ → ¬ d ∣ n → q₀ ≤ d)
    (hU : U ⊆ Icc 1 N) (hu : ∀ x ∈ U, ¬q₀ ∣ x) (hc : q₀-1 ≤ U.card) :
    ∃ T ⊆ U, T.card ≤ q₀-1 ∧ (n : ZMod q₀) = ((∑ x ∈ T, x:ℕ):ZMod q₀) := by
  obtain ⟨V,hV,hcV⟩ := exists_subset_card_eq hc
  have hh : (n:ZMod q₀) ∈ reachMod q₀ ∅ V := by
    by_contra h
    have hg := missing_target hn hq (hV.trans hU) (fun x hx => hu x (hV hx)) h
    have hlt : (reachMod q₀ ∅ V).card < q₀ := by
      have hs : reachMod q₀ ∅ V ⊂ univ := ⟨subset_univ _,fun he => h (he (mem_univ _))⟩
      simpa [ZMod.card] using card_lt_card hs
    omega
  obtain ⟨T,hT,he⟩ := mem_reach.mp hh
  refine ⟨T,hT.trans hV,(card_le_card hT).trans_eq hcV,?_⟩
  simpa [mem_span,gens,sub_eq_zero] using he

end Gap361.Large

namespace Gap361.Large
open Finset
open Gap361.Far
variable {n N a Q m d e t : ℕ} {A V T : Finset ℕ}

lemma few_extra (he : (A \ mults d N).card ≤ e) :
    A.card ≤ (A ∩ mults d N).card + e := by
  have := card_sdiff_add_card_inter A (mults d N)
  omega

lemma near_div (w : Window n N Q a) (hs : A ⊆ Icc 1 N) (hg : Good n A)
    (hm : N/Q ≤ A.card) (ht : 2*n ≤ (A.card+1)*(A.card+2)) :
    ∀ _ : n+20*a*N ≤ ∑ x ∈ A, x, ∃ d : ℕ, Q ≤ d ∧ d < 2*Q ∧ ¬ d ∣ n ∧
      (A \ mults d N).card ≤ 2*allowance N a := by
  intro hgap
  have h64 : 64 ≤ A.card := (by decide : 64 ≤ 1024) |>.trans (w.low.trans hm)
  have he := w.reserve.trans hm
  have hc : 4*(N/a+1) ≤ A.card := by unfold allowance at he;omega
  obtain ⟨l,hl,hsize⟩ := either_side w.ha w.hN w.large hs hg hc hgap
  let V := A ∩ mults l N
  have hbig : A.card ≤ V.card + allowance N a := few_extra hsize
  have hv : V ⊆ mults l N := inter_subset_right
  obtain ⟨d,hd,hdn,hdV⟩ := multiples_again w.ha w.hN w.large hv
    (mono_good hg inter_subset_left) hl h64 he ht (by omega)
  have hsub : A \ mults d N ⊆ (A \ mults l N) ∪ (V \ mults d N) := by
    intro x hx
    simp only [V,mem_sdiff,mem_union,mem_inter] at hx ⊢
    tauto
  have hE : (A \ mults d N).card ≤ 2*allowance N a := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hQ := w.hq.trans_le (q_le w.hn hd hdn)
  have h1 : (A ∩ mults d N).card ≤ N/d :=
    (card_le_card inter_subset_right).trans_eq (mults_card hd)
  exact ⟨d,hQ,w.short hd hm (by have := few_extra hE;omega),hdn,hE⟩

lemma short_multiple (hd : Q ≤ d) (h : d ∣ e) (he : 0 < e) (hl : e < 2*Q) : e = d := by
  obtain ⟨j,rfl⟩ := h
  rcases j with _|(_|j)
  · simp at he
  · simp
  · have := Nat.mul_le_mul_left d (show 2 ≤ j+1+1 by omega)
    omega

lemma forced_div (w : Window n N Q a) (hm : N/Q ≤ m)
    (h64 : 64 ≤ m) (ht : 2*t ≤ (m+1)*(m+2)) (ht' : 20*a*N ≤ t)
    (hd : Q ≤ d) (hv : V ⊆ mults d N) (hb : m ≤ V.card + 2*allowance N a)
    (hg : Good t V) : ¬ d ∣ t := by
  have h2 := w.h2.trans hd
  obtain ⟨e,he,het,hE⟩ := multiples_again w.ha w.hN ht' hv hg h2 h64 (w.reserve.trans hm) ht hb
  let l := Nat.lcm d e
  have h0 : 0 < l := Nat.lcm_pos (by omega) he
  have hsub : V ∩ mults e N ⊆ mults l N := by
    intro x hx
    obtain ⟨hV,hx'⟩ := mem_inter.mp hx
    obtain ⟨hi,he'⟩ := mem_filter.mp hx'
    exact mem_filter.mpr ⟨hi,Nat.lcm_dvd (mem_filter.mp (hv hV)).2 he'⟩
  have hu := (card_le_card hsub).trans_eq (mults_card h0)
  have hlt : l < 2*Q := w.short h0 hm (by have := few_extra hE;omega)
  have hl : l = d := short_multiple hd (Nat.dvd_lcm_left _ _) h0 hlt
  exact fun h => het (dvd_trans (show e ∣ d from hl ▸ (Nat.dvd_lcm_right d e : e ∣ l)) h)

lemma reserve_obstruction (w : Window n N Q a) (hs : A ⊆ Icc 1 N) (hg : Good n A)
    (hm : N/Q ≤ A.card) (ht : 2*n ≤ (A.card+1)*(A.card+2))
    (hd : Q ≤ d) (hl : d < 2*Q) (he : (A \ mults d N).card ≤ 2*allowance N a)
    (hT : T ⊆ A \ mults d N) (hc : T.card ≤ d-1) :
    ¬ d ∣ n-(∑ x ∈ T, x) := by
  let V := A ∩ mults d N
  let S := ∑ x ∈ T, x
  have hsum : S ≤ 2*Q*N := (sum_bound (hT.trans (sdiff_subset.trans hs))).trans
    (Nat.mul_le_mul_right _ (by omega))
  have hr := w.room
  have h0 : 20*a*N ≤ n-S := by omega
  apply forced_div w hm ((by decide : 64 ≤ 1024).trans (w.low.trans hm)) (by omega) h0 hd (V:=V) inter_subset_right (few_extra he)
  intro Y hy h
  have hY := mem_powerset.mp hy
  have hh : Disjoint T Y := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (hT hx)).2 (mem_inter.mp (hY hy)).2
  have hbad := hg (T ∪ Y) (mem_powerset.mpr (union_subset (hT.trans sdiff_subset)
    (hY.trans inter_subset_left)))
  rw [sum_union hh] at hbad
  change n ≠ S + _ at hbad
  omega

theorem large_center (w : Window n N Q a) (hs : A ⊆ Icc 1 N) (hg : Good n A)
    (hm : N/Q ≤ A.card) (ht : 2*n ≤ (A.card+1)*(A.card+2)) :
    ∀ _ : n+20*a*N ≤ ∑ x ∈ A, x, (A \ mults Q N).card ≤ Q-2 ∧
      ∀ T ⊆ A \ mults Q N, ¬ Q ∣ n-(∑ x ∈ T, x) := by
  intro hgap
  obtain ⟨d,hd,hl,hdn,he⟩ := near_div w hs hg hm ht hgap
  have h2 := w.h2.trans hd
  have inst : NeZero d := ⟨by omega⟩
  have hbound : (A \ mults d N).card ≤ d-2 := by
    by_contra! h
    have hq : ∀ e : ℕ, 0 < e → e ∣ d → ¬e ∣ n → d ≤ e := by
      intro e he' hed hen
      exact (short_multiple (w.hq.trans_le (q_le w.hn he' hen)) hed (by omega) hl).le
    have hu : ∀ x ∈ A \ mults d N, ¬d ∣ x := by
      intro x hx hd'
      obtain ⟨hx',ho⟩ := mem_sdiff.mp hx
      exact ho (mem_filter.mpr ⟨hs hx',hd'⟩)
    obtain ⟨T,hT,hc,hres⟩ := hit_residue w.hn hq (sdiff_subset.trans hs) hu (by omega)
    have hsum : (∑ x ∈ T, x) ≤ n := by
      have hx := w.room
      have hv := (sum_bound (hT.trans (sdiff_subset.trans hs))).trans
        (Nat.mul_le_mul_right N (show T.card ≤ 2*Q by omega))
      omega
    apply reserve_obstruction w hs hg hm ht hd hl he hT hc
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hsum,hres,sub_self]
  have h1 : (A ∩ mults d N).card ≤ N/d :=
    (card_le_card inter_subset_right).trans_eq (mults_card (by omega : 0 < d))
  have hQ : d = Q := by
    by_contra! h
    have hv : N/d ≤ N/(Q+1) := Nat.div_le_div_left (by omega) (by omega)
    have := w.separation
    have := few_extra hbound
    omega
  subst d
  exact ⟨hbound,fun _ hT => reserve_obstruction w hs hg hm ht le_rfl hl he hT
    ((card_le_card hT).trans (by omega))⟩

theorem large_inverse (w : Window n N Q a) (hs : A ⊆ Icc 1 N) (hg : Good n A)
    (hm : N/Q ≤ A.card) (ht : 2*n ≤ A.card*(A.card+1)) :
    (A \ mults Q N).card ≤ Q-2 ∧
      ∀ T ⊆ A \ mults Q N, ¬ Q ∣ n-(∑ x ∈ T, x) := by
  obtain ⟨hh,hu⟩ := near_total hs rfl ((by decide : 64 ≤ 1024).trans (w.low.trans hm)) ht hg
  have hw := w.width.trans (Nat.pow_le_pow_left hm _)
  exact large_center w hs hg hm (by nlinarith) (by omega)

end Gap361.Large

namespace Gap361.Large
open Finset

def arithmetic (n N : ℕ) := max (min N (tri (n-1))) (N/q n+(q n-2))

variable {n N a Q m : ℕ} {A : Finset ℕ}

lemma ground_sum (m : ℕ) : 2 * ∑ i ∈ Icc 1 m, i = m*(m+1) := by
  have he : insert 0 (Icc 1 m) = range (m+1) := by
    ext x
    simp only [mem_insert,mem_Icc,mem_range]
    omega
  have h := sum_range_id_mul_two (m+1)
  rw [← he,sum_insert (by simp),zero_add,Nat.add_sub_cancel] at h
  nlinarith

lemma tri_cut (hm : tri (n-1) < m) : 2*n ≤ m*(m+1) := by
  by_contra! h
  have := ground_sum m
  have hl := card_tri (S:=Icc 1 m) (fun x hx => (mem_Icc.mp hx).1)
    (show ∑ x ∈ Icc 1 m, x ≤ n-1 by omega)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hl
  omega

lemma residue_bound (hQ : 0 < Q) (he : (A \ mults Q N).card ≤ Q-2) :
    A.card ≤ N/Q+(Q-2) := by
  have h := few_extra he
  exact h.trans (Nat.add_le_add_right ((card_le_card inter_subset_right).trans_eq (mults_card hQ)) _)

theorem exact_large (hn : 0 < n) (hw : regime n N) : F n N = arithmetic n N := by
  have w := of_regime hn hw
  apply le_antisymm
  · obtain ⟨A,hs,hg,hc⟩ := attained hn N
    rw [← hc,arithmetic]
    have ha : A.card ≤ N := by simpa using card_le_card hs
    by_cases hl : A.card ≤ tri (n-1)
    · exact le_max_of_le_left (le_min ha hl)
    apply le_max_of_le_right
    by_cases hm : N/q n ≤ A.card
    · exact residue_bound (q_spec hn).1 (large_inverse w hs hg hm (tri_cut (by omega))).1
    omega
  · exact max_le (low_tri hn _) (modular_plus hn rfl w.blocks)

end Gap361.Large

namespace Gap361.Large
open Finset
open Gap361.Far
variable {n N Q a m t : ℕ} {A : Finset ℕ}

lemma tiny_remainder (hs : A ⊆ Icc 1 N) (hm : m = A.card) (hm0 : 1024 ≤ m)
    (ht : 512*t ≤ m^2) (he : n+t = ∑ x ∈ A, x)
    (hn : 2*n ≤ (m+1)*(m+2)) (hg : Good n A) :
    (t = 1 ∨ t = 2) ∧ t ∉ A := by
  have hrev := reverse_good hg he
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hrev ∅ (mem_powerset.mpr (empty_subset _)) (by simp))
  have ho : t ∉ A := fun h => not_single hrev h rfl
  have hd := displacement hs
  rw [← hm] at hd
  have hgap : (Icc 1 m \ A).card = (A \ Icc 1 m).card := by
    have h := card_sdiff_add_card_inter (Icc 1 m) A
    rw [inter_comm,Nat.card_Icc,Nat.add_sub_cancel] at h
    have := card_sdiff_add_card_inter A (Icc 1 m)
    omega
  have hb : 16*(Icc 1 m \ A).card ≤ m := by
    rw [hgap]
    by_contra! h
    have h1 := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith [Nat.mul_le_mul_right m hm0]
  have hu : t ≤ m/3 := le_of_not_gt fun h => middle_fill (by omega) hb (by omega) h hrev
  have hi : ∀ y : ℕ, 0 < y → y < t → y ∈ A := by
    intro y hy hyt
    by_contra hyA
    have hnot : y ∉ insert t A := by simp [hyt.ne,hyA]
    have hl := tri_min (insert y (insert t A)) (by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact hy
      rcases mem_insert.mp hx with rfl|hx
      · exact ht0
      · exact (mem_Icc.mp (hs hx)).1)
    rw [card_insert_of_notMem hnot,card_insert_of_notMem ho,sum_insert hnot,sum_insert ho,← hm] at hl
    nlinarith [show 3*t ≤ m by omega]
  refine ⟨?_,ho⟩
  by_contra! h
  exact not_pair hrev (hi 1 (by omega) (by omega)) (hi (t-1) (by omega) (by omega)) (by omega) (by omega)

def closeTotal (n : ℕ) (A : Finset ℕ) : Prop :=
  (∑ x ∈ A, x) < n ∨ ∃ t : ℕ, (t = 1 ∨ t = 2) ∧ t ∉ A ∧ n+t = ∑ x ∈ A, x

def modularTest (n N Q : ℕ) (A : Finset ℕ) : Prop :=
  (A \ mults Q N).card ≤ Q-2 ∧ ∀ T ⊆ A \ mults Q N, ¬ Q ∣ n-(∑ x ∈ T, x)

lemma close_good (hs : A ⊆ Icc 1 N) (hc : closeTotal n A) : Good n A := by
  intro S hS he
  have hsub := mem_powerset.mp hS
  rcases hc with hl|⟨t,ht,ho,hh⟩
  · exact not_le_of_gt hl (he.trans_le (sum_le_sum_of_subset hsub))
  let T := A \ S
  have hv : T ⊆ A := sdiff_subset
  have he' : ∑ x ∈ T, x = t := by
    have := sum_sdiff hsub (f:=fun x => x)
    unfold T;omega
  have hk := tri_min T (fun x hx => (mem_Icc.mp (hs (hv hx))).1)
  have ht' : T.card ≤ 1 := by nlinarith [show t ≤ 2 by omega]
  rcases Nat.eq_zero_or_pos T.card with h0|h0
  · rw [card_eq_zero.mp h0,sum_empty] at he';omega
  obtain ⟨x,hx⟩ := card_eq_one.mp (show T.card = 1 by omega)
  rw [hx,sum_singleton] at he'
  exact ho (hv (by rw [hx,he']; exact mem_singleton_self _))

lemma modular_good (hc : modularTest n N Q A) : Good n A := by
  intro S hS he
  have hsub := mem_powerset.mp hS
  have hl := sum_sdiff (show S ∩ mults Q N ⊆ S from inter_subset_left) (f:=fun x => x)
  rw [show S \ (S ∩ mults Q N) = S \ mults Q N by ext; simp] at hl
  apply hc.2 (S \ mults Q N) (sdiff_subset_sdiff hsub Subset.rfl)
  rw [show n-(∑ x ∈ S \ mults Q N, x) = ∑ x ∈ S ∩ mults Q N, x by omega]
  exact mult_sum inter_subset_right

theorem at_threshold (w : Window n N Q a) (hs : A ⊆ Icc 1 N) (hm : N/Q ≤ A.card)
    (ht : 2*n ≤ (A.card+1)*(A.card+2)) :
    Good n A ↔ closeTotal n A ∨ modularTest n N Q A := by
  constructor
  · intro hg
    by_cases h : n+20*a*N ≤ ∑ x ∈ A, x
    · exact Or.inr (large_center w hs hg hm ht h)
    left
    by_cases hl : (∑ x ∈ A, x) < n
    · exact Or.inl hl
    have hp : n+((∑ x ∈ A, x)-n) = ∑ x ∈ A, x := Nat.add_sub_of_le (by omega)
    have hw := w.width.trans (Nat.pow_le_pow_left hm _)
    obtain ⟨hu,ho⟩ := tiny_remainder hs rfl (w.low.trans hm) (by omega) hp ht hg
    exact Or.inr ⟨_,hu,ho,hp⟩
  · exact fun h => h.elim (close_good hs) modular_good

theorem all_maximizers (hn : 0 < n) (hw : regime n N) (hs : A ⊆ Icc 1 N) :
    (Good n A ∧ A.card = F n N) ↔
      A.card = arithmetic n N ∧ (closeTotal n A ∨ modularTest n N (q n) A) := by
  rw [exact_large hn hw]
  have w := of_regime hn hw
  constructor
  · rintro ⟨hg,he⟩
    refine ⟨he,?_⟩
    by_cases ht : N ≤ tri (n-1)
    · have hh := sum_le_sum_of_subset (hs.trans (Icc_subset_Icc le_rfl ht)) (f:=fun x => x)
      exact Or.inl (Or.inl (lt_of_le_of_lt (hh.trans (tri_sum _)) (by omega)))
    unfold arithmetic at he
    exact (at_threshold w hs (by omega) (tri_cut (by omega))).mp hg
  · rintro ⟨he,h⟩
    exact ⟨h.elim (close_good hs) modular_good,he⟩
end Gap361.Large

namespace Gap361.Half
open Finset
variable {A B : Finset ℕ} {n N r m l t x y u v : ℕ}

lemma pair (hs : B ⊆ Icc 1 (r-1)) (hc : r/2 < B.card) :
    ∃ x ∈ B, ∃ y ∈ B, x < y ∧ x+y = r := by
  by_contra! h
  have hi : Set.InjOn (label r) ↑B := by
    intro x hx y hy he
    have := mem_Icc.mp (hs hx)
    have := mem_Icc.mp (hs hy)
    have h1 := h x hx y hy
    have h2 := h y hy x hx
    unfold label at he
    omega
  have hu : B.image (label r) ⊆ Icc 1 (r/2) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have := mem_Icc.mp (hs hx)
    rw [mem_Icc,label]
    omega
  have hh := card_le_card hu
  rw [Nat.card_Icc,card_image_of_injOn hi] at hh
  omega

lemma cross (hg : Good n A) (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (h1 : x < y) (h2 : u < v) (hs : x+y+(u+v) = n) :
    x = u ∨ x = v ∨ y = u ∨ y = v := by
  by_contra! h
  obtain ⟨hxu,hxv,hyu,hyv⟩ := h
  apply hg {x,y,u,v} (mem_powerset.mpr (insert_subset hx
    (insert_subset hy (insert_subset hu (singleton_subset_iff.mpr hv)))))
  simpa [h1.ne,h2.ne,hxu,hxv,hyu,hyv,add_assoc] using hs.symm

lemma after_erase (hs : B ⊆ Icc 1 (r-1)) (hc : r/2+2 ≤ B.card) (z : ℕ) :
    ∃ x ∈ B, ∃ y ∈ B, x < y ∧ x+y = r ∧ x ≠ z ∧ y ≠ z := by
  have hl : B.card ≤ (B.erase z).card+1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨x,hx,y,hy,h1,h2⟩ := pair ((erase_subset z B).trans hs) (show r/2 < (B.erase z).card by omega)
  exact ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,h1,h2,
    (mem_erase.mp hx).1,(mem_erase.mp hy).1⟩

lemma incompatible (hg : Good (N+r) A) (hr : r ≤ N) (hs : A ⊆ Icc 1 (N-1))
    (hb : B ⊆ Icc 1 (r-1)) (hba : B ⊆ A) (hm : N/2+2 ≤ A.card) (hc : r/2+2 ≤ B.card) :
    False := by
  obtain ⟨x,hx,y,hy,h1,h2⟩ := pair hb (by omega)
  obtain ⟨u,hu,v,hv,h3,h4,hu',hv'⟩ := after_erase hs hm y
  obtain ⟨s,hs',t,ht,h5,h6,hs0,ht0⟩ := after_erase hs hm x
  obtain ⟨a,ha,b,hb',h7,h8,ha0,hb0⟩ := after_erase hb hc x
  have p1 := cross hg hu hv (hba hx) (hba hy) h3 h1 (by omega)
  have p2 := cross hg hs' ht (hba hx) (hba hy) h5 h1 (by omega)
  have p3 := cross hg hu hv (hba ha) (hba hb') h3 h7 (by omega)
  have p4 := cross hg hs' ht (hba ha) (hba hb') h5 h7 (by omega)
  have hu0 : u = x := by omega
  have hv0 : y < v := by omega
  have ht1 : b = v := by omega
  have hat : a < x := by omega
  omega

lemma with_last (hs : A ⊆ Icc 1 N) (hg : Good n A) (hl : N < n) (hu : n ≤ 2*N)
    (hx : N ∈ A) :
    A.card + (n-N-1) ≤ n/2 + (n-N)/2 := by
  let r := n-N
  have he : n = N+r := by unfold r;omega
  have hr : r ≤ N := by omega
  have h0 : 0 < r := by omega
  let C := A ∩ Icc 1 (r-1)
  have hh : Good r C := by
    intro T ht ht'
    have htA : T ⊆ A := (mem_powerset.mp ht).trans inter_subset_left
    have hnot : N ∉ T := by
      intro h
      have := mem_Icc.mp (mem_inter.mp (mem_powerset.mp ht h)).2
      omega
    exact hg (insert N T) (mem_powerset.mpr (insert_subset hx htA))
      (by rw [sum_insert hnot];omega)
  have hc := (feasible (N:=r-1) (show C ⊆ Icc 1 (r-1) from inter_subset_right) hh).trans
    (full_cap h0 (by omega))
  have ha := capacity (b:=r-1) (n:=n) (by rwa [show n-(r-1)-1=N by omega]) hg
  unfold C r at *
  omega

theorem half_cap (hs : A ⊆ Icc 1 N) (hg : Good n A) (hl : N < n) (hu : n ≤ 2*N) :
    A.card ≤ N/2+1 := by
  let r := n-N
  have he : n = N+r := by unfold r;omega
  have hr : r ≤ N := by omega
  have h0 : 0 < r := by omega
  let B := A ∩ Icc 1 r
  by_contra! hm
  have hN : N ∉ A := by
    intro hx
    have := with_last hs hg hl hu hx
    omega
  have hs' : A ⊆ Icc 1 (N-1) := by
    intro x hx
    have hne : x ≠ N := fun e => hN (e ▸ hx)
    have := mem_Icc.mp (hs hx)
    exact mem_Icc.mpr (by omega)
  have hnr : r ∉ A := by
    intro hx
    obtain ⟨u,hu,v,hv,h1,h2,hu',hv'⟩ := after_erase hs' (by omega) r
    apply hg {r,u,v} (mem_powerset.mpr (insert_subset hx (insert_subset hu (singleton_subset_iff.mpr hv))))
    simp [Ne.symm hu',Ne.symm hv',h1.ne]
    omega
  have hb : B ⊆ Icc 1 (r-1) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_inter.mp hx
    have hne : x ≠ r := fun e => hnr (e ▸ hx)
    have := mem_Icc.mp h
    exact mem_Icc.mpr (by omega)
  have ha := capacity (b:=r) (n:=n) (by rwa [show n-r-1=N-1 by omega]) hg
  exact incompatible (by rwa [← he]) hr hs' hb inter_subset_left (by omega)
    (by unfold B;omega)

theorem ceiling (hl : N < n) (hu : n ≤ 2*N) : F n N ≤ N/2+1 := by
  obtain ⟨A,hs,hg,hc⟩ := attained (by omega : 0 < n) N
  exact hc.symm.trans_le (half_cap hs hg hl hu)

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A : Finset ℕ} {n N : ℕ}

theorem odd_even (hl : N < n) (hu : n+2 ≤ 2*N) (hn : n%2 = 1) (hN : N%2 = 0) :
    F n N = N/2 := by
  have h0 : 0 < n := by omega
  have he : q n = 2 := le_antisymm (q_le h0 (by decide) (by omega)) (q_two h0)
  apply le_antisymm _ (by simpa [he] using low_mult h0 N)
  obtain ⟨A,hs,hg,hc⟩ := attained h0 N
  by_cases hx : N ∈ A
  · have := with_last hs hg hl (by omega) hx
    omega
  have hs' : A ⊆ Icc 1 (N-1) := by
    intro x h
    have := mem_Icc.mp (hs h)
    have hne : x ≠ N := fun e => hx (e ▸ h)
    exact mem_Icc.mpr (by omega)
  have := half_cap hs' hg (by omega) (by omega)
  omega

/-- The extra unit cannot be removed uniformly. -/
theorem sharp (N : ℕ) : F (N+1) N = N/2 + N%2 := by
  have ht := moving (n:=N+1) (b:=0) (by omega) (by simp [threshold,cost])
  simp only [Nat.add_sub_cancel,Nat.sub_zero,tri,Nat.zero_div] at ht
  norm_num at ht
  omega

end Gap361.Half

namespace Gap361.Half
open Finset Large Far
variable {A : Finset ℕ} {n N m l t : ℕ}

lemma weight_cap (hs : A ⊆ Icc 1 N) (hl : N = A.card+l) :
    2*(∑ x ∈ A, x) + l*(l+1) ≤ N*(N+1) := by
  have hh := tri_min (Icc 1 N \ A) (fun x hx => (mem_Icc.mp (mem_sdiff.mp hx).1).1)
  have hc := card_sdiff_add_card_eq_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  rw [show (Icc 1 N \ A).card = l by omega] at hh
  have := sum_sdiff hs (f:=fun x => x)
  have := ground_sum N
  omega

lemma near_end (hs : A ⊆ Icc 1 N) (hg : Good n A) (he : n+t = ∑ x ∈ A, x)
    (hl : N = A.card+l) (hm : l+3 ≤ A.card) (hn : l*(3*l+5) ≤ 2*n) :
    t ≤ 2*l := by
  induction A using Finset.strongInductionOn generalizing N t with
  | _ A ih =>
    have ht := reverse_good hg he
    by_contra! hh
    have hu : 2*N < t := by
      by_contra! h
      by_cases h' : t ≤ N
      · have h1 := feasible hs ht
        rw [above (by omega) h'] at h1
        omega
      have := half_cap hs ht (by omega) h
      omega
    have hm' : l+4 ≤ A.card := by
      by_contra! h
      have hw := weight_cap hs hl
      rw [show N = l+3+l by omega] at hw hu
      nlinarith
    have hA : A.Nonempty := card_pos.mp (by omega)
    let x := A.max' hA
    have hx : x ∈ A := max'_mem _ _
    have hxN := mem_Icc.mp (hs hx)
    have hs' : A.erase x ⊆ Icc 1 (N-1) := by
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      have hxy : y ≤ x := le_max' _ _ hy
      have := mem_Icc.mp (hs hy)
      exact mem_Icc.mpr (by omega)
    have hsum : (∑ u ∈ A.erase x, u) + x = ∑ u ∈ A, u := sum_erase_add _ id hx
    have hcard := card_erase_add_one hx
    have hstep := ih _ (erase_ssubset hx) hs'
      (mono_good hg (erase_subset _ _)) (show n + (t-x) = ∑ u ∈ A.erase x, u by omega) (by omega) (by omega)
    omega

lemma cost_short (hs : A ⊆ Icc 1 N) (ht : 0 < t) (hg : Good t A) :
    ∃ X Y : ℕ, X+Y = A.card ∧ 2*X ≤ t ∧
      A.card*(A.card+1)+2*Y*(t-X) ≤ 2*(∑ x ∈ A, x) := by
  let B := A ∩ Icc 1 t
  let C := A \ Icc 1 t
  have hu := feasible (N:=t) (show B ⊆ Icc 1 t from inter_subset_right)
    (mono_good hg inter_subset_left)
  rw [above ht le_rfl] at hu
  have hc : C.card+B.card = A.card := card_sdiff_add_card_inter _ _
  have hb := tri_min B (fun x hx => (mem_Icc.mp (mem_inter.mp hx).2).1)
  have hC := beyond (S:=C) (a:=t) (by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge fun h => h2 (mem_Icc.mpr ⟨(mem_Icc.mp (hs h1)).1,h⟩))
  have hh : (∑ x ∈ C, x) + (∑ x ∈ B, x) = ∑ x ∈ A, x := by
    rw [show C = A \ B by ext;simp [B,C],sum_sdiff (show B ⊆ A from inter_subset_left)]
  refine ⟨B.card,C.card,by omega,by omega,?_⟩
  have h1 : A.card*(A.card+1)+2*C.card*(t-B.card) =
      B.card*(B.card+1)+(C.card*(C.card+1)+2*(C.card*t)) := by
    rw [← hc]
    nlinarith [congrArg (fun u => C.card*u) (Nat.sub_add_cancel (by omega : B.card ≤ t))]
  omega

theorem dense_hit (hs : A ⊆ Icc 1 N) (hl : N = A.card+l)
    (hm : l+3 ≤ A.card) (hn : l*(3*l+5) ≤ 2*n) (hn' : 2*n ≤ A.card*(A.card+1)) :
    ¬Good n A := by
  intro hg
  have hmin := tri_min A (fun x hx => (mem_Icc.mp (hs hx)).1)
  let t := (∑ x ∈ A, x)-n
  have he : n+t = ∑ x ∈ A, x := Nat.add_sub_of_le (by omega)
  have hu := near_end hs hg he hl hm hn
  have hr := reverse_good hg he
  have ht : 0 < t := Nat.pos_of_ne_zero (fun hh =>
    hr ∅ (mem_powerset.mpr (empty_subset _)) (by simp [hh]))
  obtain ⟨X,Y,hc,hX,hY⟩ := cost_short hs ht hr
  have hyl : 3 ≤ Y := by omega
  have := Nat.mul_le_mul_right (t-X) hyl
  nlinarith [show 2*t < 6*(t-X) by omega]

theorem dense_structure (hs : A ⊆ Icc 1 N) (hl : N = A.card+l)
    (hm : l+8 ≤ A.card) (hn : l*(3*l+5) ≤ 2*n) (hn' : 2*n ≤ (A.card+1)*(A.card+2)) :
    Good n A ↔ closeTotal n A := by
  refine ⟨fun hg => ?_,close_good hs⟩
  by_cases hs0 : (∑ x ∈ A, x) < n
  · exact .inl hs0
  let t := (∑ x ∈ A, x)-n
  have he : n+t = ∑ x ∈ A, x := Nat.add_sub_of_le (by omega)
  have hu := near_end hs hg he hl (by omega) hn
  have hr := reverse_good hg he
  have ht : 0 < t := Nat.pos_of_ne_zero (fun hh =>
    hr ∅ (mem_powerset.mpr (empty_subset _)) (by simp [hh]))
  refine .inr ⟨t,?_, fun hx => not_single hr hx rfl,he⟩
  obtain ⟨X,Y,hc,hX,hY⟩ := cost_short hs ht hr
  by_contra! h
  have hyl : 8 ≤ Y := by omega
  have hmul := Nat.mul_le_mul_right (t-X-1) hyl
  have h1 : Y*(t-X-1)+Y = Y*(t-X) := by
    rw [← Nat.mul_succ, show (t-X-1).succ = t-X by omega]
  nlinarith [show 8*(t-X-1) > X+t+1 by omega]

def dense (n N : ℕ) : Prop :=
  let m := tri (n-1)+1
  let l := N-m
  l+3 ≤ m ∧ l*(3*l+5) ≤ 2*n

instance (n N : ℕ) : Decidable (dense n N) := by unfold dense;infer_instance

theorem dense_exact (h0 : 0 < n) (hd : dense n N) : F n N = min N (tri (n-1)) := by
  refine le_antisymm ?_ (low_tri h0 _)
  obtain ⟨A,hs,hg,hc⟩ := attained h0 N
  have hN : A.card ≤ N := by simpa using card_le_card hs
  rw [← hc]
  refine le_min hN (le_of_not_gt ?_)
  intro hm
  have hl : N-A.card ≤ N-(tri (n-1)+1) := Nat.sub_le_sub_left hm _
  dsimp [dense] at hd
  exact dense_hit hs (Nat.add_sub_of_le hN).symm (by omega)
    ((Nat.mul_le_mul hl (by omega : 3*(N-A.card)+5 ≤ 3*(N-(tri (n-1)+1))+5)).trans hd.2)
    (tri_cut hm) hg

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A C : Finset ℕ} {n N k x t : ℕ}

lemma below (hg : Good n A) (hx : x ∈ A) (hs : C ⊆ A)
    (hh : x ∉ C) (hl : x ≤ n) : Good (n-x) C := by
  intro T ht he
  have hT := mem_powerset.mp ht
  apply hg (insert x T) (mem_powerset.mpr (insert_subset hx (hT.trans hs)))
  rw [sum_insert (fun h => hh (hT h))]
  omega

lemma filled (he : (holes n t A).card = 0) (hl : t < x) (hu : t < n-x)
    (hx : x ∉ A) : n-x ∈ A := by
  by_contra h
  have hh := card_eq_zero.mp he
  by_cases hx' : 2*x ≤ n
  · have : x ∈ holes n t A := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hx,h⟩
    simp [hh] at this
  have : n-x ∈ holes n t A := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,by omega⟩,h,by
    rw [show n-(n-x) = x by omega]; exact hx⟩
  simp [hh] at this

structure Saturated (k : ℕ) (C : Finset ℕ) : Prop where
  sub : C ⊆ Icc 1 (2*k-1)
  safe : Good (2*k) C
  full : k ≤ C.card

lemma Saturated.flip (h : Saturated k C) (hl : 0 < x) (hu : x < 2*k)
    (hx : x ∉ C) : 2*k-x ∈ C := by
  have hcap := capacity (b:=0) (n:=2*k) (by simpa using h.sub : C ⊆ Icc 1 (2*k-0-1)) h.safe
  have hf := h.full
  simp at hcap
  exact filled (by omega : (holes (2*k) 0 C).card = 0) hl (by omega) hx

lemma Saturated.center (h : Saturated k C) (hk : 0 < k) : k ∈ C := by
  by_contra h'
  have := h.flip hk (by omega) h'
  rw [show 2*k-k = k by omega] at this
  exact h' this

lemma Saturated.step_down (h : Saturated k C) (ht : Good (2*k+t) C)
    (htx : t < x) (hu : x ≤ k) (hp : 0 < t) (hx : x ∈ C) : x-t ∈ C := by
  by_contra h'
  have hy := h.flip (by omega : 0 < x-t) (by omega) h'
  exact not_pair ht hx hy (by omega) (by omega)

lemma Saturated.one (h : Saturated k C) (h1 : 1 ∈ C)
    (hl : 2 ≤ x) (hu : x < k) : x ∉ C := by
  suffices ∀ i, 0 < i → i < k → 2 ≤ k-i → k-i ∉ C by
    simpa [show k-(k-x)=x by omega] using this (k-x) (by omega) (by omega) (by omega)
  intro i hi
  -- The argument only starts one step below the center.
  have hbase := h.center (by omega)
  have hstep : ∀ j, j+1 < k → 2 ≤ k-(j+1) → k-(j+1) ∉ C := by
    intro j
    induction j with
    | zero =>
      intro _ hj hm
      exact not_triple h.safe h1 hm hbase (by omega) (by omega) (by omega)
    | succ j ih =>
      intro _ hj hm
      have hv := h.flip (by omega : 0 < k-(j+1)) (by omega) (ih (by omega) (by omega))
      exact not_triple h.safe h1 hm hv (by omega) (by omega) (by omega)
  cases i with
  | zero => exact fun _ _ _ => False.elim (by omega)
  | succ i => exact hstep i

/-- If the least element is at least t, the sole obstruction is the saturated
four-element set containing 2, 4, 5 and 7, with missing sum 10. -/
lemma Saturated.no_one (h : Saturated k C) (hk : 3 ≤ k) (hp : 0 < t)
    (hs : ∀ y ∈ C, t ≤ y) (ht : Good (2*k+t) C) :
    k = 4 ∧ t = 2 ∧ 2 ∈ C ∧ 4 ∈ C ∧ 5 ∈ C ∧ 7 ∈ C := by
  have hc := h.center (by omega)
  have hl := hs k hc
  have ht' : t ∈ C := by
    have hh : C.Nonempty := ⟨k,hc⟩
    have hy := min'_mem C hh
    have hy' := min'_le C k hc
    have h1 := hs _ hy
    by_cases he : t < C.min' hh
    · have := min'_le _ _ (h.step_down ht he hy' hp hy)
      omega
    rwa [show t = C.min' hh by omega]
  have han : ∀ x, 0 < x → x < t → 2*k-x ∈ C := fun x hx hx' =>
    h.flip hx (by omega) (fun H => (not_le_of_gt hx') (hs x H))
  have hlt : t < k := by
    by_contra! hh
    have h1 := han 1 (by omega) (by omega)
    have h2 := han (k-1) (by omega) (by omega)
    exact not_pair ht h1 h2 (by omega) (by omega)
  have hmt := h.step_down ht hlt le_rfl hp hc
  have he : k = 2*t := by
    have := hs _ hmt
    by_contra h'
    exact not_triple h.safe ht' hmt hc (by omega) (by omega) (by omega)
  have hu : ∀ y, t < y → y < k → 2*k-y ∈ C := by
    intro y hy hy'
    apply h.flip (by omega) (by omega)
    intro h'
    have := hs _ (h.step_down ht hy hy'.le hp h')
    omega
  have h1 := hu (k-1) (by omega) (by omega)
  have h2 := hu (t+1) (by omega) (by omega)
  have hl' : t = 2 := by
    by_contra h'
    exact not_pair ht h1 h2 (by omega) (by omega)
  subst t
  have h3 := han 1 (by omega) (by omega)
  subst k
  exact ⟨rfl,rfl,ht',hc,h1,h3⟩

lemma Saturated.has_one (h : Saturated k C) (hk : 3 ≤ k) (hp : 0 < t)
    (hl : t ≤ k) (ht : Good (2*k+t) C) (h1 : 1 ∈ C) : k = 3 := by
  have hc := h.center (by omega)
  have hh : k ≤ t+1 := by
    by_contra! h'
    exact h.one h1 (by omega : 2 ≤ k-t) (by omega) (h.step_down ht (by omega) le_rfl hp hc)
  by_contra! h'
  have hu := h.flip (by omega : 0 < k-1) (by omega) (h.one h1 (by omega) (by omega))
  have hv := h.flip (by omega : 0 < 2) (by omega) (h.one h1 (by omega) (by omega))
  by_cases he : k = t
  · exact not_triple ht h1 hu hv (by omega) (by omega) (by omega)
  exact not_pair ht hu hv (by omega) (by omega)

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A C : Finset ℕ} {n N k t L : ℕ}

lemma first_gap (hg : Good n A) (hn : n = 4*k+2*L+1) (hl : 1 ≤ L) :
    ∃ t, 0 < t ∧ t ≤ L+1 ∧ 2*k+t ∉ A ∧ ∀ i, 0 < i → i < t → 2*k+i ∈ A := by
  let D := (Icc 1 (L+1)).filter fun i => 2*k+i ∉ A
  have hd : D.Nonempty := by
    by_cases h : 2*k+L ∈ A
    · exact ⟨L+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,fun hh =>
        not_pair hg h hh (by omega) (by omega)⟩⟩
    exact ⟨L,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩⟩
  obtain ⟨hh,he⟩ := mem_filter.mp (min'_mem D hd)
  obtain ⟨h0,h1⟩ := mem_Icc.mp hh
  refine ⟨_,h0,h1,he,fun i hi hi' => ?_⟩
  by_contra h'
  have := min'_le D i (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,h'⟩)
  omega

lemma avoid_four (hg : Good n A) (hn : n = 17+2*L) (hl : 2 ≤ L)
    (hh : (holes n 7 A).card = 0) (h2 : 2 ∈ A) (h4 : 4 ∈ A) (h5 : 5 ∈ A) (h7 : 7 ∈ A) :
    False := by
  have forced : ∀ i, 3 ≤ i → i ≤ L+1 → 8+i ∈ A := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hu
      by_contra h'
      have hm := filled hh (by omega : 7 < 8+i) (by omega) h'
      by_cases hi' : i = 3
      · exact not_triple hg h4 h7 hm (by omega) (by omega) (by omega)
      by_cases hj : i = 4
      · exact not_triple hg h5 h7 hm (by omega) (by omega) (by omega)
      have hv := ih (i-2) (by omega) (by omega) (by omega)
      exact not_triple hg h2 hv hm (by omega) (by omega) (by omega)
  by_cases h : L = 2
  · have h9 : 9 ∈ A := by
      by_contra he
      have hm := filled hh (by omega : 7 < 9) (by omega) he
      exact not_triple hg h4 h5 hm (by omega) (by omega) (by omega)
    exact not_triple hg h5 h7 h9 (by omega) (by omega) (by omega)
  exact not_pair hg (forced L (by omega) (by omega)) (forced (L+1) (by omega) (by omega))
    (by omega) (by omega)

lemma no_full_layer (hg : Good n A) (hn : n = 4*k+2*L+1) (hk : 3 ≤ k)
    (hl : 2 ≤ L) (hl' : k = 3 → 3 ≤ L) (hh : (holes n (2*k-1) A).card = 0)
    (hA : C ⊆ A) (h : Saturated k C) : False := by
  obtain ⟨t,hp,hu,ht,prior⟩ := first_gap hg hn (by omega)
  have hm := filled hh (by omega : 2*k-1 < 2*k+t) (by omega) ht
  have hx : Good (2*k+t) C := by
    have hn' : n-(2*k+t) ∉ C := fun hv => by have := mem_Icc.mp (h.sub hv);omega
    have hv := below hg hm hA hn' (by omega)
    rwa [show n-(n-(2*k+t)) = 2*k+t by omega] at hv
  have hd : ∀ y ∈ C, y < t → y = 1 ∧ t = L+1 := by
    intro y hy hy'
    have := mem_Icc.mp (h.sub hy)
    have hf := prior (t-y) (by omega) (by omega)
    by_contra h'
    exact not_triple hg (hA hy) hf hm (by omega) (by omega) (by omega)
  have htk : t ≤ k := by
    have := hd k (h.center (by omega))
    omega
  by_cases h1 : 1 ∈ C
  · have he := h.has_one hk hp htk hx h1
    have hL := hl' he
    have ht1 : t = 1 := by have := hd 1 h1; omega
    exact h.one h1 (by omega : 2 ≤ k-t) (by omega)
      (h.step_down hx (by omega) le_rfl hp (h.center (by omega)))
  have ht' : ∀ y ∈ C, t ≤ y := by
    intro y hy
    by_contra! h'
    exact h1 ((hd y hy h').1 ▸ hy)
  obtain ⟨rfl,_,h2,h4,h5,h7⟩ := h.no_one hk hp ht' hx
  exact avoid_four hg (by omega : n = 17+2*L) hl hh (hA h2) (hA h4) (hA h5) (hA h7)

end Gap361.Half

namespace Gap361.Half
open Finset
variable {n N k L : ℕ} {A : Finset ℕ}

lemma odd_last (hg : Good n A) (hs : A ⊆ Icc 1 N) (he : N ∈ A) (ha : N/2 < A.card)
    (hn : n = N+2*k) (hN : N = 2*k+2*L+1) (hk : 3 ≤ k)
    (hl : 2 ≤ L) (hl' : k = 3 → 3 ≤ L) : False := by
  let C := A ∩ Icc 1 (2*k-1)
  have hc : C ⊆ Icc 1 (2*k-1) := inter_subset_right
  have hA : C ⊆ A := inter_subset_left
  have hC : Good (2*k) C := by
    have hm := below hg he hA (fun hx => by have := mem_Icc.mp (hc hx);omega) (by omega)
    rwa [show n-N = 2*k by omega] at hm
  have hh := capacity (n:=n) (b:=2*k-1) (S:=A) (by rwa [show n-(2*k-1)-1 = N by omega]) hg
  change A.card+(holes n (2*k-1) A).card ≤ C.card+(n/2-(2*k-1)) at hh
  have hle := (feasible hc hC).trans (full_cap (by omega : 0 < 2*k) (by omega))
  exact no_full_layer hg (by omega : n = 4*k+2*L+1) hk hl hl' (by omega) hA ⟨hc,hC,by omega⟩

theorem odd_middle (hN : 13 ≤ N) (hl : N+6 ≤ n) (hu : n+5 ≤ 2*N) (hn : n%2 = 1) :
    F n N = N/2 := by
  by_cases he : N%2 = 0
  · exact odd_even (by omega) (by omega) hn he
  have h0 : 0 < n := by omega
  have hq : q n = 2 := le_antisymm (q_le h0 (by decide) (by omega)) (q_two h0)
  apply le_antisymm _ (by simpa [hq] using low_mult h0 N)
  obtain ⟨A,hs,hg,hc⟩ := attained h0 N
  by_contra! ha
  by_cases h : N ∈ A
  · exact odd_last (k:=(n-N)/2) (L:=(2*N-n)/2) hg hs h (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hs' : A ⊆ Icc 1 (N-1) := by
    intro y hy
    have := mem_Icc.mp (hs hy)
    have hne : y ≠ N := fun e => h (e ▸ hy)
    exact mem_Icc.mpr (by omega)
  have hh := feasible hs' hg
  rw [odd_even (by omega) (by omega) hn (by omega)] at hh
  omega

theorem odd_range (hN : 13 ≤ N) (hl : N < n) (hu : n+5 ≤ 2*N) (hn : n%2 = 1) :
    F n N = N/2 + if N%2 = 1 ∧ n ≤ N+4 then 1 else 0 := by
  split
  next hh =>
    apply le_antisymm (ceiling hl (by omega))
    have h1 : 2*(n-N-1) < n := by omega
    have h2 := intervals h1
    rw [show n-(n-N-1)-1=N by omega] at h2
    rcases show n-N-1 = 1 ∨ n-N-1 = 3 by omega with h|h
    · rw [h] at h2
      have : 1 ≤ tri 1 := by nlinarith [tri_large 1]
      omega
    · rw [h] at h2
      have : 2 ≤ tri 3 := by nlinarith [tri_large 3]
      omega
  next hh =>
    rw [Nat.add_zero]
    by_cases h : N%2 = 0
    · exact odd_even hl (by omega) hn h
    exact odd_middle hN (by omega) hu hn

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A B : Finset ℕ} {k x y n : ℕ}

lemma Saturated.far (h : Saturated k B) (hk : 6 ≤ k) (hg : Good (4*k+1) B) : False := by
  have hc := h.center (by omega)
  have block : ∀ i j, 0 < i → i < j → i+j = k-1 → i ∈ B ∨ j ∈ B := by
    intro i j hi hij he
    by_contra! hh
    have h1 := h.flip hi (by omega) hh.1
    have h2 := h.flip (by omega : 0 < j) (by omega) hh.2
    exact not_triple hg hc h2 h1 (by omega) (by omega) (by omega)
  have hn : 1 ∉ B := by
    intro h1
    have hh := block 2 (k-3) (by omega) (by omega) (by omega)
    exact h.one h1 (by omega : 2 ≤ 2) (by omega) (hh.resolve_right (h.one h1 (by omega) (by omega)))
  have h1 := h.flip (by omega : 0 < 1) (by omega) hn
  have ht : 2 ∉ B := by
    intro h2
    have hh := (block 1 (k-2) (by omega) (by omega) (by omega)).resolve_left hn
    exact not_triple h.safe h2 hh hc (by omega) (by omega) (by omega)
  have grow : ∀ i, 4 ≤ i → i ≤ k → i ∈ B → i-2 ∈ B := by
    intro i hi hl hh
    by_contra he
    have hu := h.flip (by omega : 0 < i-2) (by omega) he
    exact not_triple hg hh hu h1 (by omega) (by omega) (by omega)
  have h3 : 3 ∉ B := by
    intro h3
    by_cases hk' : k = 6
    · have hh := (block 1 (k-2) (by omega) (by omega) (by omega)).resolve_left hn
      have hu := grow (k-2) (by omega) (by omega) hh
      rw [show k-2-2 = 2 by omega] at hu
      contradiction
    have hh := (block 2 (k-3) (by omega) (by omega) (by omega)).resolve_left ht
    exact not_triple h.safe h3 hh hc (by omega) (by omega) (by omega)
  have hstep : ∀ i, 2 ≤ i → i < k → i ∉ B := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hl hh
      rcases (show i=2 ∨ i=3 ∨ 4 ≤ i by omega) with rfl|rfl|hi'
      · exact ht hh
      · exact h3 hh
      exact ih (i-2) (by omega) (by omega) (by omega) (grow _ hi' hl.le hh)
  exact hstep (k-2) (by omega) (by omega) ((block 1 (k-2) (by omega) (by omega) (by omega)).resolve_left hn)

lemma odd_top (hs : A ⊆ Icc 1 (2*k+1)) (hk : 6 ≤ k) (hg : Good (4*k+1) A)
    (ha : k < A.card) (hx : 2*k+1 ∈ A) : False := by
  let B := A.erase (2*k+1)
  have hb := below hg hx (erase_subset _ A) (notMem_erase _ _) (by omega)
  rw [show 4*k+1-(2*k+1) = 2*k by omega] at hb
  have h1 : B ⊆ Icc 1 (2*k-1) := by
    intro z hz
    have := mem_Icc.mp (hs (mem_of_mem_erase hz))
    have hv := (mem_erase.mp hz).1
    have hu := not_single hb hz
    exact mem_Icc.mpr (by omega)
  have h2 : k ≤ B.card := by unfold B;have := card_erase_add_one hx;omega
  exact (Saturated.far ⟨h1,hb,h2⟩ hk (mono_good hg (erase_subset _ _)))

lemma odd_even_top (hs : A ⊆ Icc 1 (2*k)) (hk : 6 ≤ k) (hg : Good (4*k+1) A)
    (ha : k < A.card) (hx : 2*k ∈ A) : False := by
  let B := A.erase (2*k)
  have hb : Good (2*k+1) B := by
    have h := below hg hx (erase_subset _ A) (notMem_erase _ _) (by omega)
    rwa [show 4*k+1-2*k = 2*k+1 by omega] at h
  have h1 : B ⊆ Icc 1 (2*k-1) := by
    intro z hz
    have := mem_Icc.mp (hs (mem_of_mem_erase hz))
    have hv := (mem_erase.mp hz).1
    exact mem_Icc.mpr (by omega)
  have h2 : k ≤ B.card := by unfold B;have := card_erase_add_one hx;omega
  have hcap := capacity (b:=0) (n:=2*k+1) (S:=B) (by
    intro z hz;have := mem_Icc.mp (h1 hz);exact mem_Icc.mpr (by omega)) hb
  have he : (holes (2*k+1) 0 B).card = 0 := by simp at hcap;omega
  have flip : ∀ i, 0 < i → i ≤ 2*k → i ∉ B → 2*k+1-i ∈ B :=
    fun i hi hu => filled he hi (by omega)
  have hb1 : 1 ∈ B := by
    by_contra h
    have := mem_Icc.mp (h1 (flip 1 (by decide) (by omega) h))
    omega
  have hg' : Good (4*k+1) B := mono_good hg (erase_subset _ _)
  have grow : ∀ i, 2 ≤ i → i < k → i ∈ B → i+1 ∈ B := by
    intro i hi hu hv
    by_contra h
    have hh := flip (i+1) (by omega) (by omega) h
    exact not_triple hb hb1 hv hh (by omega) (by omega) (by omega)
  have h3 : 3 ∉ B := by
    intro ht
    have hfull : ∀ j, 3 ≤ j → j ≤ k → j ∈ B := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro h0 h1'
        rcases (show j+1=3 ∨ 3 ≤ j by omega) with hh|hh
        · exact hh.symm ▸ ht
        exact grow j (by omega) h1' (ih hh (by omega))
    exact not_triple hb ht (hfull (k-2) (by omega) (by omega))
      (hfull k (by omega) le_rfl) (by omega) (by omega) (by omega)
  have ht : 2 ∉ B := fun h => h3 (grow 2 le_rfl (by omega) h)
  have hv := flip 2 (by omega) (by omega) ht
  have small : ∀ i, 2 ≤ i → i ≤ k → i ∉ B := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hl h
      rcases (show i=1 ∨ i=2 ∨ 3 ≤ i by omega) with rfl|rfl|h0
      · exact ht h
      · exact h3 h
      have hh := flip i (by omega) (by omega) (ih (by omega) (by omega))
      exact not_triple hg' h hh hv (by omega) (by omega) (by omega)
  have hh := flip k (by omega) (by omega) (small k (by omega) (by omega))
  have hi := flip (k-1) (by omega) (by omega) (small (k-1) (by omega) (by omega))
  have hj := flip 3 (by omega) (by omega) h3
  exact not_triple hg' hh hi hj (by omega) (by omega) (by omega)

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A B : Finset ℕ} {k x y n N a : ℕ}

lemma below_top (hs : A ⊆ Icc 1 N) (hx : N ∉ A) : A ⊆ Icc 1 (N-1) := by
  intro y hy
  have := mem_Icc.mp (hs hy)
  have hne : y ≠ N := fun h => hx (h ▸ hy)
  exact mem_Icc.mpr (by omega)

lemma tight (hs : A ⊆ Icc 1 N) (hg : Good n A) (ha : N/2 < A.card)
    (hn : n = N+2*a) (hk : 0 < a) (ho : N%2=1) (hbad : n ≤ 2*N) (hx : N ∈ A) :
    Saturated a (A ∩ Icc 1 (2*a-1)) ∧ (holes n (2*a-1) A).card = 0 := by
  let C := A ∩ Icc 1 (2*a-1)
  have hc : C ⊆ Icc 1 (2*a-1) := inter_subset_right
  have hA : C ⊆ A := inter_subset_left
  have hC : Good (2*a) C := by
    have hm := below hg hx hA (fun hy => by have := mem_Icc.mp (hc hy);omega) (by omega)
    rwa [show n-N = 2*a by omega] at hm
  have hh := capacity (n:=n) (b:=2*a-1) (S:=A) (by rwa [show n-(2*a-1)-1 = N by omega]) hg
  change A.card+(holes n (2*a-1) A).card ≤ C.card+(n/2-(2*a-1)) at hh
  have hle := (feasible hc hC).trans (full_cap (by omega : 0 < 2*a) (by omega))
  exact ⟨⟨hc,hC,by change a ≤ C.card; omega⟩,by omega⟩

lemma tight_top (hs : A ⊆ Icc 1 N) (hg : Good n A) (ha : N/2 < A.card)
    (hl : N < n) (hu : n+4 ≤ 2*N) (ho : N%2=1) (hn : n%2=1) : N ∈ A := by
  by_contra hx
  have hh := feasible (below_top hs hx) hg
  rw [odd_even (by omega) (by omega) hn (by omega)] at hh
  omega

lemma small_eight (hs : B ⊆ Icc 1 11) (hb : Good 17 B)
    (ha : 6 ≤ B.card) (he : 8 ∉ B) : False := by
  have hx := tight_top hs hb (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hc,hh⟩ := tight (a:=3) hs hb (by omega) (by omega) (by omega) (by omega) (by omega) hx
  let C := B ∩ Icc 1 (2*3-1)
  have hs' : C ⊆ B := inter_subset_left
  have h9 := filled hh (by omega : 2*3-1 < 8) (by omega) he
  have hx' : Good (2*3+2) C := below hb h9 hs'
    (by intro h; have := mem_Icc.mp (mem_inter.mp h).2;omega) (by omega)
  have h3 : 3 ∈ C := hc.center (by omega)
  have h1 : 1 ∈ C := hc.step_down hx' (by omega) le_rfl (by omega) h3
  have h4 := hc.flip (by omega : 0 < 2) (by omega) (hc.one h1 (by omega) (by omega))
  exact not_triple hx' h1 h3 h4 (by omega) (by omega) (by omega)

lemma skip_even (hs : A ⊆ Icc 1 (2*k-1)) (hk : 6 ≤ k) (hg : Good (4*k+1) A)
    (ha : k < A.card) (hx : x ∈ A) (h0 : x%2=0) (h1 : 8 ≤ x) (h2 : x ≤ 2*k-4) : False := by
  have hb := below hg hx (erase_subset _ A) (notMem_erase _ _) (by omega)
  have hh := card_erase_add_one hx
  have hs' := (erase_subset x A).trans hs
  by_cases h : k = 6
  · have hx8 : x=8 := by omega
    subst k x
    exact small_eight hs' hb (by omega) (notMem_erase _ _)
  have hv := feasible hs' hb
  rw [odd_middle (by omega) (by omega) (by omega) (by omega)] at hv
  omega

lemma skip_high_even (hs : A ⊆ Icc 1 (2*k-1)) (hk : 6 ≤ k) (hg : Good (4*k+1) A)
    (ha : k < A.card) (hx : 2*k-2 ∈ A) : False := by
  let B := A.erase (2*k-2)
  have hb : Good (2*k+3) B := by
    have h := below hg hx (erase_subset _ A) (notMem_erase _ _) (by omega)
    rwa [show 4*k+1-(2*k-2) = 2*k+3 by omega] at h
  have hm : (2*k-1)/2 < B.card := by unfold B;have := card_erase_add_one hx;omega
  have hs' : B ⊆ Icc 1 (2*k-1) := (erase_subset _ A).trans hs
  have hM := tight_top hs' hb hm (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hc,hh⟩ := tight (a:=2) hs' hb hm (by omega) (by omega) (by omega) (by omega) hM
  have h2 : 2 ∈ B := (mem_inter.mp (hc.center (by omega))).1
  have h5 : 5 ∈ B := by
    have h := filled hh (by omega : 2*2-1 < 2*k-2) (by omega) (show 2*k-2 ∉ B from notMem_erase _ _)
    rwa [show 2*k+3-(2*k-2)=5 by omega] at h
  have h8 : 8 ∉ B := fun h => skip_even hs hk hg ha (mem_of_mem_erase h) (by omega) (by omega) (by omega)
  have h7 := filled hh (by omega : 2*2-1 < 8) (by omega) h8
  have h6 : 6 ∉ B := fun h => not_triple hb h2 h h7 (by omega) (by omega) (by omega)
  have h3 : 3 ∉ B := fun h => not_triple hb h h5 h7 (by omega) (by omega) (by omega)
  have hu := filled hh (by omega : 2*2-1 < 6) (by omega) h6
  have h1 : 1 ∈ B := (mem_inter.mp (hc.flip (by omega : 0 < 3) (by omega)
    (fun h => h3 (mem_inter.mp h).1))).1
  exact not_triple hb h1 h5 hu (by omega) (by omega) (by omega)

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A B : Finset ℕ} {k n N : ℕ}

/-- Avoiding either neighboring target at this size would force both
largest positions. Removing a large entry otherwise contradicts the
half-density ceiling on the shortened interval. -/
lemma must_fill (hs : A ⊆ Icc 1 (2*k-1)) (hg : Good n A)
    (hk : 6 ≤ k) (ha : k < A.card) (hl : 4*k-1 ≤ n) (hu : n ≤ 4*k+1) :
    2*k-1 ∈ A ∧ 2*k-2 ∈ A := by
  by_contra hh
  have large : ∃ x ∈ A, 7 ≤ x := by
    by_contra! h
    have hsub : A ⊆ Icc 1 6 := fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hs hx)).1,by have := h x hx;omega⟩
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  obtain ⟨x,hx,hx'⟩ := large
  let z := A.max' ⟨x,hx⟩
  have hz : z ∈ A := max'_mem _ _
  have hz' : x ≤ z := le_max' _ _ hx
  have hm := mem_Icc.mp (hs hz)
  have hs' : A.erase z ⊆ Icc 1 (2*k-3) := by
    intro y hy
    have hy' := mem_of_mem_erase hy
    have h1 : y ≤ z := le_max' _ _ hy'
    have h2 := (mem_erase.mp hy).1
    have h3 := mem_Icc.mp (hs hy')
    by_cases h : y=2*k-2
    · exact (hh ⟨(show z=2*k-1 by omega) ▸ hz,h ▸ hy'⟩).elim
    exact mem_Icc.mpr (by omega)
  have hv := below hg hz (erase_subset _ A) (notMem_erase _ _) (by omega)
  have hcap := half_cap hs' hv (by omega) (by omega)
  have := card_erase_add_one hz
  omega

lemma twin_right (hs : A ⊆ Icc 1 (2*k+1)) (hg : Good (4*k+1) A) (hk : 6 ≤ k) :
    A.card ≤ k := by
  by_contra! ha
  have h1 : 2*k+1 ∉ A := odd_top hs hk hg ha
  have hs1 : A ⊆ Icc 1 (2*k) := by simpa using below_top hs h1
  have h2 : 2*k ∉ A := odd_even_top hs1 hk hg ha
  have hs2 := below_top hs1 h2
  exact skip_high_even hs2 hk hg ha (must_fill hs2 hg hk ha (by omega) le_rfl).2

lemma twin_left (hs : A ⊆ Icc 1 (2*k)) (hg : Good (4*k-1) A) (hk : 6 ≤ k) :
    A.card ≤ k := by
  by_contra! ha
  have h1 : 2*k ∉ A := by
    intro h
    have := with_last hs hg (by omega) (by omega) h
    omega
  have hs1 := below_top hs h1
  have hx := (must_fill hs1 hg hk ha le_rfl (by omega)).1
  let B := A.erase (2*k-1)
  have hb : Good (2*k) B := by
    have h := below hg hx (erase_subset _ A) (notMem_erase _ _) (by omega)
    rwa [show 4*k-1-(2*k-1)=2*k by omega] at h
  have h2 : Saturated k B := ⟨(erase_subset _ A).trans hs1,hb,
    by unfold B;have := card_erase_add_one hx;omega⟩
  have hy : 1 ∈ B := by
    by_contra! he
    exact (show 2*k-1 ∉ B from notMem_erase _ _) (h2.flip (by omega) (by omega) he)
  have hu := h2.flip (by omega : 0 < k-1) (by omega) (h2.one hy (by omega) (by omega))
  have hv := h2.flip (by omega : 0 < 2) (by omega) (h2.one hy (by omega) (by omega))
  exact not_triple (mono_good hg (show B ⊆ A from erase_subset _ _)) (h2.center (by omega))
    hu hv (by omega) (by omega) (by omega)

lemma outer_left (hs : A ⊆ Icc 1 (2*k+1)) (hg : Good (4*k-1) A) (hk : 6 ≤ k) :
    A.card ≤ k := by
  by_contra! ha
  have hx : 2*k+1 ∈ A := by
    by_contra h
    have hs' : A ⊆ Icc 1 (2*k) := by simpa using below_top hs h
    exact ha.not_ge (twin_left hs' hg hk)
  let a := k-1
  have ha' : 5 ≤ a := by unfold a;omega
  have hn : 4*k-1 = 4*a+2*1+1 := by unfold a;omega
  obtain ⟨hc,hh⟩ := tight (a:=a) hs hg (by omega) (by omega) (by omega) (by omega) (by omega) hx
  let B := A ∩ Icc 1 (2*a-1)
  have hB : B ⊆ A := inter_subset_left
  obtain ⟨t,hp,hu,ht,_⟩ := first_gap (k:=a) (L:=1) hg hn le_rfl
  have hm := filled hh (by omega : 2*a-1 < 2*a+t) (by omega) ht
  have hbad : Good (2*a+t) B := by
    have hm' := below hg hm hB (fun h => by have := mem_Icc.mp (hc.sub h);omega) (by omega)
    rwa [show 4*k-1-(4*k-1-(2*a+t))=2*a+t by omega] at hm'
  have h0 : 1 ∉ B := fun h => by have := hc.has_one (by omega) hp (by omega) hbad h;omega
  have hlow : ∀ y ∈ B, t ≤ y := by
    intro y hy
    have := mem_Icc.mp (hc.sub hy)
    have h : y ≠ 1 := fun h => h0 (h ▸ hy)
    omega
  have := (hc.no_one (by omega) hp hlow hbad).1
  omega

theorem odd_interval (hN : 12 ≤ N) (hl : N < n) (hu : n ≤ 2*N+1)
    (hend : N%2=1 → n < 2*N) (hn : n%2 = 1) :
    F n N = N/2 + if N%2 = 1 ∧ n ≤ N+4 then 1 else 0 := by
  by_cases h : n+5 ≤ 2*N
  · by_cases ho : N%2=0
    · rw [odd_even hl (by omega) hn ho,if_neg (by omega),add_zero]
    · exact odd_range (by omega) hl h hn
  rw [if_neg (by omega),add_zero]
  by_cases he : N%2=0 ∧ n+2 ≤ 2*N
  · exact odd_even hl he.2 hn he.1
  have h0 : 0 < n := by omega
  have hq : q n = 2 := le_antisymm (q_le h0 (by decide) (by omega)) (q_two h0)
  apply le_antisymm _ (by simpa [hq] using low_mult h0 N)
  obtain ⟨A,hs,hg,hc⟩ := attained h0 N
  rw [← hc]
  have hk : 6 ≤ N/2 := by omega
  have hs' : A ⊆ Icc 1 (2*(N/2)+1) := hs.trans (Icc_subset_Icc le_rfl (by omega))
  rcases (show n = 4*(N/2)+1 ∨ n = 4*(N/2)-1 by omega) with hh|hh
  · rw [hh] at hg
    exact twin_right hs' hg hk
  · rw [hh] at hg
    exact outer_left hs' hg hk
/-- No exceptional targets remain at either end of the doubled interval. -/
theorem odd_full (hN : 12 ≤ N) (hl : N < n) (hu : n ≤ 2*N) (hn : n%2 = 1) :
    F n N = N/2 + if n-N=2 ∨ n-N=4 then 1 else 0 := by
  rw [odd_interval hN hl (by omega) (by omega) hn]
  split_ifs <;> omega

/-- The uniform threshold on N cannot be decreased. -/
theorem odd_exception : F 17 11 = 6 := by
  let A : Finset ℕ := {1,3,4,7,8,11}
  have hh : A ⊆ Icc 1 11 := by decide
  have hg : Good 17 A := by decide +kernel
  have hc : A.card = 6 := by decide
  have hl := feasible hh hg
  have hu := ceiling (by decide : 11 < 17) (by decide)
  omega
end Gap361.Half

namespace Gap361.Half
open Finset
variable {A B : Finset ℕ} {k n N x y : ℕ}

lemma strip_pairs (hs : B ⊆ Icc 2 (n-2)) (hg : Good n B)
    (hc : n/2-1 ≤ B.card) (hn : 2 ≤ n)
    (hl : 2 ≤ x) (hu : x ≤ n-2) (hx : x ∉ B) : n-x ∈ B := by
  have hh := capacity (b:=1) (n:=n) (S:=B) (by
    intro i hi;have := mem_Icc.mp (hs hi);exact mem_Icc.mpr (by omega)) hg
  have he : B ∩ Icc 1 1 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have := mem_Icc.mp (hs (mem_inter.mp hi).1)
    have := mem_Icc.mp (mem_inter.mp hi).2
    omega
  rw [he,card_empty] at hh
  exact filled (by omega : (holes n 1 B).card=0) (by omega) (by omega) hx

lemma no_one_strip (hk : 7 ≤ k) (hs : B ⊆ Icc 2 (2*k-2)) (hc : k-1 ≤ B.card)
    (ht : Good (2*k) B) (hf : Good (4*k-1) B) : False := by
  have flip : ∀ i, 2 ≤ i → i ≤ 2*k-2 → i ∉ B → 2*k-i ∈ B :=
    fun _ hl hu => strip_pairs hs ht (by omega) (by omega) hl hu
  have hmid : k ∈ B := by
    by_contra h
    have hv := flip k (by omega) (by omega) h
    rw [show 2*k-k=k by omega] at hv
    contradiction
  have h2 : 2 ∈ B := by
    by_contra he
    have hv := flip 2 le_rfl (by omega) he
    have small : ∀ i, 3 ≤ i → i ≤ k → i ∈ B := by
      intro i hi hu
      suffices ∀ j, 3 ≤ k-j → k-j ∈ B by
        simpa [show k-(k-i)=i by omega] using this (k-i) (by omega)
      intro j
      induction j with
      | zero => simpa using fun _ : 3 ≤ k => hmid
      | succ j ih =>
        intro hj
        have hh := ih (by omega)
        by_contra h
        have hm := flip _ (by omega) (by omega) h
        exact not_triple hf hh hm hv (by omega) (by omega) (by omega)
    exact not_triple ht (small 3 le_rfl (by omega)) (small (k-3) (by omega) (by omega)) hmid
      (by omega) (by omega) (by omega)
  have step : ∀ i, 2 ≤ i → 2*i < k-1 → i ∈ B → i+1 ∈ B := by
    intro i hi hu he
    have h1 : k-i ∉ B := fun h => not_triple ht he h hmid (by omega) (by omega) (by omega)
    have h3 := flip (k-i) (by omega) (by omega) h1
    by_contra h
    have h4 := flip (i+1) (by omega) (by omega) h
    exact not_triple hf hmid h3 h4 (by omega) (by omega) (by omega)
  have h3 := step 2 le_rfl (by omega) h2
  have add : ∀ i, 3 ≤ i → i+2 < k → i ∈ B → i+2 ∈ B := by
    intro i hi hu hh
    by_contra h
    have hm := flip (i+2) (by omega) (by omega) h
    exact not_triple ht h2 hh hm (by omega) (by omega) (by omega)
  by_cases h : k=7
  · exact not_triple ht h2 (add 3 le_rfl (by omega) h3) hmid (by omega) (by omega) (by omega)
  have h4 := step 3 (by omega) (by omega) h3
  have belowK : ∀ i, 3 ≤ i → i < k → i ∈ B := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hu
      rcases (show i=3 ∨ i=4 ∨ 5 ≤ i by omega) with rfl|rfl|hi'
      · exact h3
      · exact h4
      have hv := add (i-2) (by omega) (by omega) (ih (i-2) (by omega) (by omega) (by omega))
      rwa [show i-2+2=i by omega] at hv
  exact not_triple ht h2 (belowK (k-2) (by omega) (by omega)) hmid (by omega) (by omega) (by omega)

lemma one_strip (hk : 6 ≤ k) (hs : B ⊆ Icc 2 (2*k-1)) (hc : k-1 ≤ B.card)
    (ht : Good (2*k+1) B) (ht' : Good (2*k+2) B) (hf : Good (4*k+3) B) : False := by
  have flip : ∀ i, 2 ≤ i → i ≤ 2*k-1 → i ∉ B → 2*k+1-i ∈ B := by
    intro i hl hu
    exact strip_pairs (hs.trans (Icc_subset_Icc le_rfl (by omega))) ht
      (by omega) (by omega) hl (by omega)
  have down : ∀ i, 3 ≤ i → i ≤ k → i ∈ B → i-1 ∈ B := by
    intro i hi hu he
    by_contra h
    have hm := flip (i-1) (by omega) (by omega) h
    exact not_pair ht' he hm (by omega) (by omega)
  have h3 : 3 ∉ B := by
    intro he
    have h2 := down 3 le_rfl (by omega) he
    have all : ∀ i, 3 ≤ i → i ≤ k → i ∈ B := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro hi hu
        rcases (show i+1=3 ∨ 3 ≤ i by omega) with h|h
        · exact h.symm ▸ he
        by_contra hn
        have hv := flip (i+1) (by omega) (by omega) hn
        exact not_triple ht' h2 (ih h (by omega)) hv (by omega) (by omega) (by omega)
    exact not_triple ht h2 (all (k-1) (by omega) (by omega)) (all k (by omega) le_rfl)
      (by omega) (by omega) (by omega)
  have gap : ∀ i, 3 ≤ i → i ≤ k → i ∉ B := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hu he
      rcases (show i+1=3 ∨ 3 ≤ i by omega) with h|h
      · exact h3 (h ▸ he)
      exact ih h (by omega) (down _ hi hu he)
  have force : ∀ i, 3 ≤ i → i ≤ k → 2*k+1-i ∈ B :=
    fun i hi hu => flip i (by omega) (by omega) (gap i hi hu)
  exact not_triple hf (force (k-1) (by omega) (by omega)) (force (k-2) (by omega) (by omega))
    (force 3 le_rfl (by omega)) (by omega) (by omega) (by omega)

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A B : Finset ℕ} {k n N x y : ℕ}

lemma small_nine (hs : A ⊆ Icc 1 11) (hg : Good 27 A) (ha : 6 < A.card) (hx : 10 ∈ A) : False := by
  let B := A.erase 10
  have hb : Good 17 B := below hg hx (erase_subset _ _) (notMem_erase _ _) (by omega)
  have hc : 6 ≤ B.card := by unfold B; have := card_erase_add_one hx;omega
  have hs' : B ⊆ Icc 1 11 := (erase_subset _ _).trans hs
  have h8 : 8 ∈ B := by by_contra he;exact small_eight hs' hb hc he
  have h11 := tight_top hs' hb (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ht,_⟩ := tight (a:=3) hs' hb (by omega) (by omega) (by omega) (by omega) (by omega) h11
  let C := B ∩ Icc 1 (2*3-1)
  have hC : C ⊆ B := inter_subset_left
  have h8' : Good (2*3+2) C :=
    below (below (mono_good hg (show B ⊆ A from erase_subset _ _)) h11 (insert_subset h8 hC)
      (by simp [C]) (by omega)) (mem_insert_self _ _) (subset_insert 8 C) (by simp [C]) (by omega)
  have h3 : 3 ∈ C := ht.center (by omega)
  have h1 : 1 ∈ C := ht.step_down h8' (by omega) le_rfl (by omega) h3
  have h4 := ht.flip (by omega : 0 < 2) (by omega) (ht.one h1 (by omega) (by omega))
  exact not_triple h8' h1 h3 h4 (by omega) (by omega) (by omega)

lemma middle_short (hs : A ⊆ Icc 1 (2*k-1)) (hk : 6 ≤ k) (hg : Good (4*k+3) A)
    (ha : k < A.card) : False := by
  have large : ∃ x ∈ A, 9 ≤ x := by
    by_contra! h
    have hsub : A ⊆ Icc 1 8 := fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (hs hx)).1,by have := h x hx;omega⟩
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    have he := feasible hsub hg
    rcases (show k=6 ∨ k=7 by omega) with rfl|rfl
    · have ht : tri (4*6+3-1) = 6 := by
        have h1 := tri_small (4*6+3-1)
        have h2 := tri_large (4*6+3-1)
        by_contra! h;rcases lt_or_gt_of_ne h with h|h <;> nlinarith
      rw [dense_exact (by decide) (by unfold dense;dsimp;rw [ht];decide),ht] at he
      omega
    · have ht : tri (4*7+3-1) = 7 := by
        have h1 := tri_small (4*7+3-1)
        have h2 := tri_large (4*7+3-1)
        by_contra! h;rcases lt_or_gt_of_ne h with h|h <;> nlinarith
      rw [dense_exact (by decide) (by unfold dense;dsimp;rw [ht];decide),ht] at he
      omega
  have htop : 2*k-2 ∈ A := by
    by_contra h
    obtain ⟨x,hx,hx'⟩ := large
    let z := A.max' ⟨x,hx⟩
    have hz : z ∈ A := max'_mem _ _
    have hz' : x ≤ z := le_max' _ _ hx
    have hm := mem_Icc.mp (hs hz)
    have hs' : A.erase z ⊆ Icc 1 (2*k-3) := by
      intro y hy
      have hy' := mem_of_mem_erase hy
      have h1 : y ≤ z := le_max' _ _ hy'
      have h2 := (mem_erase.mp hy).1
      have h3 := mem_Icc.mp (hs hy')
      have h4 : y ≠ 2*k-2 := fun he => h (he ▸ hy')
      exact mem_Icc.mpr (by omega)
    have hv := below hg hz (erase_subset _ A) (notMem_erase _ _) (by omega)
    have hcap := half_cap hs' hv (by omega) (by omega)
    have := card_erase_add_one hz
    omega
  by_cases he : k=6
  · subst k
    exact small_nine hs hg ha htop
  have he' := below hg htop (erase_subset _ A) (notMem_erase _ _) (by omega)
  have hv := feasible ((erase_subset _ A).trans hs) he'
  have := card_erase_add_one htop
  rw [odd_full (by omega) (by omega) (by omega) (by omega),if_neg (by omega)] at hv
  omega

lemma middle_second (hs : A ⊆ Icc 1 (2*k)) (hk : 6 ≤ k) (hg : Good (4*k+3) A)
    (ha : k < A.card) (hx : 2*k ∈ A) : False := by
  let B := A.erase (2*k)
  have hs' : B ⊆ Icc 1 (2*k-1) := by
    intro z hz
    have := mem_Icc.mp (hs (mem_of_mem_erase hz))
    have hv := (mem_erase.mp hz).1
    exact mem_Icc.mpr (by omega)
  have hb : Good (2*k+3) B := by
    have h := below hg hx (erase_subset _ A) (notMem_erase _ _) (by omega)
    rwa [show 4*k+3-2*k=2*k+3 by omega] at h
  have hc : (2*k-1)/2 < B.card := by unfold B;have := card_erase_add_one hx;omega
  have hM := tight_top hs' hb hc (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hC,hh⟩ := tight (a:=2) hs' hb hc (by omega) (by omega) (by omega) (by omega) hM
  have h2 := (mem_inter.mp (hC.center (by omega))).1
  have hg' := mono_good hg (show B ⊆ A from erase_subset _ _)
  have down : ∀ i, 5 < i → i ≤ k+1 → i ∈ B → i-1 ∈ B := by
    intro i hi hu he
    by_contra h
    have ht := filled hh (by omega : 2*2-1 < i-1) (by omega) h
    exact not_triple hg' he ht hM (by omega) (by omega) (by omega)
  have up : ∀ i, 5 ≤ i → i < k → i ∈ B → i+2 ∈ B := by
    intro i hi hu he
    by_contra h
    have ht := filled hh (by omega : 2*2-1 < i+2) (by omega) h
    exact not_triple hb h2 he ht (by omega) (by omega) (by omega)
  have h5 : 5 ∉ B := by
    intro h
    have hu : ∀ j, 5 ≤ j → j ≤ k → j ∈ B := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro h1 h3
        rcases (show j+1=5 ∨ 5 ≤ j by omega) with he|he
        · exact he.symm ▸ h
        exact down (j+2) (by omega) (by omega) (up j he (by omega) (ih he (by omega)))
    have h6 := hu 6 (by omega) hk
    have h7 := up 5 le_rfl (by omega) h
    rcases (show k=6 ∨ k=7 ∨ 8 ≤ k by omega) with he|he|he
    · exact not_triple hb h2 h6 h7 (by omega) (by omega) (by omega)
    · have ht := cross hg' h h6 h7 hM (by omega) (by omega) (by omega)
      omega
    · exact not_triple hb h (hu (k-2) (by omega) (by omega))
        (hu k (by omega) le_rfl) (by omega) (by omega) (by omega)
  have hnone : ∀ i, 5 ≤ i → i ≤ k+1 → i ∉ B := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hu he
      rcases (show i+1=5 ∨ 5 ≤ i by omega) with h|h
      · exact h5 (h ▸ he)
      exact ih h (by omega) (down _ (by omega) hu he)
  have f : ∀ i, 5 ≤ i → i ≤ k+1 → 2*k+3-i ∈ B :=
    fun i hi hu => filled hh (by omega) (by omega) (hnone i hi hu)
  exact not_triple hg' (f (k+1) (by omega) le_rfl) (f k (by omega) (by omega))
    (f 5 le_rfl (by omega)) (by omega) (by omega) (by omega)

end Gap361.Half

namespace Gap361.Half
open Finset
variable {A B : Finset ℕ} {k i : ℕ}

lemma strip_three (hk : 6 ≤ k) (hs : B ⊆ Icc 3 (2*k-1)) (hc : k-2 ≤ B.card)
    (h1 : Good (2*k+1) B) (h2 : Good (2*k+2) B) (h3 : Good (2*k+3) B)
    (hf : Good (4*k+3) B) : False := by
  let D := holes (2*k+2) 2 B
  have hd : D.card ≤ 1 := by
    have hh := capacity (n:=2*k+2) (b:=2) (S:=B) (by
      intro x hx
      have := mem_Icc.mp (hs hx)
      exact mem_Icc.mpr (by omega)) h2
    have he : B ∩ Icc 1 2 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have := mem_Icc.mp (hs (mem_inter.mp hx).1)
      have := mem_Icc.mp (mem_inter.mp hx).2
      omega
    rw [he,card_empty] at hh
    unfold D
    omega
  have hm : k ∈ D ∨ k+1 ∈ D := by
    by_cases hx : k+1 ∈ B
    · have h0 : k ∉ B := fun h => not_pair h1 h hx (by omega) (by omega)
      have h4 : 2*k+2-k ∉ B := fun h => not_pair h3 hx h (by omega) (by omega)
      exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr (by omega),h0,h4⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hx,
        by rwa [show 2*k+2-(k+1)=k+1 by omega]⟩)
  have unique : ∀ i ∈ D, ∀ j ∈ D, i=j := by
    intro i hi j hj
    by_contra hn
    exact hd.not_gt (one_lt_card.mpr ⟨_,hi,_,hj,hn⟩)
  have pairwise : ∀ i, 3 ≤ i → i < k → i ∈ B ∨ 2*k+2-i ∈ B := by
    intro i hi hu
    by_contra! h
    have hv : i ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr (by omega),h⟩
    rcases hm with h'|h' <;> have := unique _ hv _ h' <;> omega
  have center : k ∈ B ∨ k+1 ∈ B ∨ k+2 ∈ B := by
    by_contra! h
    have hl : k ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr (by omega),h.1,
      by rw [show 2*k+2-k=k+2 by omega];exact h.2.2⟩
    have hu : k+1 ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr (by omega),h.2.1,
      by rw [show 2*k+2-(k+1)=k+1 by omega];exact h.2.1⟩
    have := unique _ hl _ hu
    omega
  rcases pairwise 3 le_rfl (by omega) with hlo|hhi
  · have low : ∀ i, 3 ≤ i → i < k → i ∈ B := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro hi hu
        rcases (show i+1=3 ∨ 3 ≤ i by omega) with h|h
        · exact h.symm ▸ hlo
        exact (pairwise _ hi hu).resolve_right (fun ht =>
          not_pair h1 (ih h (by omega)) ht (by omega) (by omega))
    have h4 := low (k-2) (by omega) (by omega)
    have h5 := low (k-1) (by omega) (by omega)
    rcases center with h|h|h
    · exact not_triple h1 hlo h4 h (by omega) (by omega) (by omega)
    · exact not_triple h2 hlo h4 h (by omega) (by omega) (by omega)
    · exact not_pair h1 h5 h (by omega) (by omega)
  · have high : ∀ i, 3 ≤ i → i < k → 2*k+2-i ∈ B := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro hi hu
        rcases (show i+1=3 ∨ 3 ≤ i by omega) with h|h
        · rwa [h]
        exact (pairwise _ hi hu).resolve_left (fun ht =>
          not_pair h3 ht (ih h (by omega)) (by omega) (by omega))
    have h4 := high 4 (by omega) (by omega)
    have h5 := high (k-1) (by omega) (by omega)
    rcases center with h|h|h
    · exact not_pair h3 h h5 (by omega) (by omega)
    · exact not_triple hf h h5 hhi (by omega) (by omega) (by omega)
    · exact not_triple hf h h5 h4 (by omega) (by omega) (by omega)

lemma middle_first (hs : A ⊆ Icc 1 (2*k+1)) (hk : 6 ≤ k) (hg : Good (4*k+3) A)
    (ha : k < A.card) (hx : 2*k+1 ∈ A) : False := by
  let C := A.erase (2*k+1)
  have h1 : C ⊆ Icc 1 (2*k) := by
    intro z hz
    have := mem_Icc.mp (hs (mem_of_mem_erase hz))
    have hv := (mem_erase.mp hz).1
    exact mem_Icc.mpr (by omega)
  have hc : k ≤ C.card := by unfold C;have := card_erase_add_one hx;omega
  have ht : Good (2*k+2) C := by
    have h := below hg hx (erase_subset _ A) (notMem_erase _ _) (by omega)
    rwa [show 4*k+3-(2*k+1)=2*k+2 by omega] at h
  have hf := mono_good hg (show C ⊆ A from erase_subset _ _)
  by_cases ho : 1 ∈ C
  case neg =>
    have hs' : C ⊆ Icc 2 (2*(k+1)-2) := by
      intro z hz
      have := mem_Icc.mp (h1 hz)
      have hv : z ≠ 1 := fun h => ho (h ▸ hz)
      exact mem_Icc.mpr (by omega)
    exact no_one_strip (k:=k+1) (by omega) hs' (by omega)
      (by rwa [show 2*(k+1)=2*k+2 by omega]) (by rwa [show 4*(k+1)-1=4*k+3 by omega])
  let V := C.erase 1
  have hV : V ⊆ C := erase_subset _ _
  have h2 : V ⊆ Icc 2 (2*k) := by
    intro z hz
    have := mem_Icc.mp (h1 (hV hz))
    have hv := (mem_erase.mp hz).1
    exact mem_Icc.mpr (by omega)
  have hv : k-1 ≤ V.card := by unfold V;have := card_erase_add_one ho;omega
  have hleft : Good (2*k+1) V := by
    have h := below ht ho hV (notMem_erase _ _) (by omega)
    rwa [show 2*k+2-1=2*k+1 by omega] at h
  by_cases hy : 2*k ∈ V
  case neg =>
    have hs' : V ⊆ Icc 2 (2*k-1) := by
      intro z hz
      have := mem_Icc.mp (h2 hz)
      have h : z ≠ 2*k := fun he => hy (he ▸ hz)
      exact mem_Icc.mpr (by omega)
    exact one_strip hk hs' hv hleft (mono_good ht hV) (mono_good hf hV)
  let B := V.erase (2*k)
  have hB : B ⊆ V := erase_subset _ _
  have hsub : B ⊆ Icc 3 (2*k-1) := by
    intro z hz
    have := mem_Icc.mp (h2 (hB hz))
    have h0 := (mem_erase.mp hz).1
    have h := not_pair ht (hV (hB hz)) (hV hy) h0
    exact mem_Icc.mpr (by omega)
  have hright : Good (2*k+3) B := by
    have h := below (mono_good hf hV) hy hB (notMem_erase _ _) (by omega)
    rwa [show 4*k+3-2*k=2*k+3 by omega] at h
  have hb : k-2 ≤ B.card := by unfold B;have := card_erase_add_one hy;omega
  exact strip_three hk hsub hb (mono_good hleft hB) (mono_good ht (hB.trans hV))
    hright (mono_good hf (hB.trans hV))

end Gap361.Half

namespace Gap361.Half
open Finset
variable {n N k : ℕ}

theorem last_odd (hk : 6 ≤ k) : F (4*k+3) (2*k+1) = k := by
  have h0 : 0 < 4*k+3 := by omega
  have hq : q (4*k+3) = 2 := le_antisymm (q_le h0 (by decide) (by omega)) (q_two h0)
  have hh := low_mult h0 (2*k+1)
  rw [hq] at hh
  apply le_antisymm _ (by omega)
  obtain ⟨A,hs,hg,he⟩ := attained h0 (2*k+1)
  rw [← he]
  by_contra! ha
  have ht : 2*k+1 ∉ A := middle_first hs hk hg ha
  have hs' : A ⊆ Icc 1 (2*k) := by simpa using below_top hs ht
  have ht' : 2*k ∉ A := middle_second hs' hk hg ha
  exact middle_short (below_top hs' ht') hk hg ha

theorem odd_law (hN : 12 ≤ N) (hl : N < n) (hu : n ≤ 2*N+1) (hn : n%2=1) :
    F n N = N/2 + if n-N=2 ∨ n-N=4 then 1 else 0 := by
  by_cases hend : N%2=1 → n < 2*N
  · rw [odd_interval hN hl hu hend hn]
    split_ifs <;> omega
  push Not at hend
  rw [if_neg (by omega),add_zero]
  convert last_odd (by omega : 6 ≤ N/2) using 2 <;> omega

theorem exactly_half (hn : 25 ≤ n) (ho : n%2=1) : F n (n/2) = n/4 := by
  rw [odd_law (by omega) (by omega) (by omega) ho,if_neg (by omega)]
  omega

end Gap361.Half

namespace Gap361.Half
open Finset
variable {n N R k x : ℕ} {S : Finset ℕ}

def oddValue (n N : ℕ) :=
  if N=11 ∧ (n=17 ∨ n=19 ∨ n=21) then 6 else
    max (N/2 + if n-N=2 ∨ n-N=4 then 1 else 0) (min N (tri (n-1)))

namespace BitCheck
def Enc (R : ℕ) (S : Finset ℕ) :=
  ∀ j, R.testBit j = true ↔ ∃ T ⊆ S, ∑ y ∈ T, y = j

def plus (R x : ℕ) := R ||| (R <<< x)

lemma init_enc : Enc 1 ∅ := by
  intro j
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp only [Finset.subset_empty, exists_eq_left, sum_empty,eq_comm (a:=j) (b:=0)]

lemma grow (h : Enc R S) (hx : x ∉ S) : Enc (plus R x) (insert x S) := by
  intro j
  unfold Enc at h
  simp only [plus,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,h]
  constructor
  · rintro (⟨T,ht,rfl⟩|⟨hj,T,ht,hj'⟩)
    · exact ⟨T,ht.trans (subset_insert _ _),rfl⟩
    · refine ⟨insert x T,insert_subset_insert x ht,?_⟩
      rw [sum_insert (show x ∉ T from fun he => hx (ht he)),hj']
      omega
  · rintro ⟨T,ht,rfl⟩
    by_cases hT : x ∈ T
    · have he : x + ∑ y ∈ T.erase x, y = ∑ y ∈ T, y := add_sum_erase T id hT
      refine .inr ⟨by omega,T.erase x,?_,by omega⟩
      intro y hy
      exact (mem_insert.mp (ht (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
    · exact .inl ⟨T,fun y hy => (mem_insert.mp (ht hy)).resolve_left
        (fun e => hT (e ▸ hy)),rfl⟩

lemma avoids (h : Enc R S) : Good n S ↔ R.testBit n ≠ true := by
  rw [Ne,h]
  constructor
  · rintro hg ⟨T,ht,he⟩
    exact hg T (mem_powerset.mpr ht) he.symm
  · exact fun a T ht he => a ⟨T,mem_powerset.mp ht,he.symm⟩

def count (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,R =>
    let B := plus R (k+1)
    let d := count n k R
    if B.testBit n then d else max d (count n k B+1)

lemma spec (k : ℕ) (h : Enc R S) (hg : Good n S) (hs : ∀ x ∈ S, k < x) (t : ℕ) :
    t ≤ count n k R ↔ ∃ T ⊆ Icc 1 k, t ≤ T.card ∧ Good n (S ∪ T) := by
  induction k generalizing R S t with
  | zero => simp [count,hg]
  | succ k ih =>
    have hi := ih h hg (fun x hx => (hs x hx).trans' (by omega)) t
    have he := grow h (show k+1 ∉ S from fun hx => lt_irrefl _ (hs _ hx))
    have hb : ∀ x ∈ insert (k+1) S, k < x := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · omega
      · exact Nat.lt_of_succ_lt (hs x hm)
    have ho : Icc 1 k ⊆ Icc 1 (k+1) := fun x hx =>
      mem_Icc.mpr (by have := mem_Icc.mp hx; omega)
    rw [count]
    constructor
    · intro ha
      by_cases hz : t ≤ count n k R
      · obtain ⟨T,ht,hc,hg'⟩ := hi.mp hz
        exact ⟨T,ht.trans ho,hc,hg'⟩
      split at ha
      · contradiction
      next ha' =>
        obtain ⟨T,ht,hc,hg'⟩ := (ih he ((avoids he).mpr ha') hb (t-1)).mp (by omega)
        refine ⟨insert (k+1) T,insert_subset (mem_Icc.mpr (by omega)) (ht.trans ho),?_,?_⟩
        · rw [card_insert_of_notMem (show k+1 ∉ T from fun hx => by have := mem_Icc.mp (ht hx);omega)]
          omega
        · simpa using hg'
    · rintro ⟨T,ht,hc,hg'⟩
      by_cases hx : k+1 ∈ T
      · have hp : Good n (insert (k+1) S ∪ T.erase (k+1)) := by
          simpa [← union_insert, insert_erase hx] using hg'
        have hg'' := mono_good hp (subset_union_left)
        have hv : T.erase (k+1) ⊆ Icc 1 k := by
          intro x h'
          obtain ⟨h1,h2⟩ := mem_erase.mp h'
          have := mem_Icc.mp (ht h2)
          exact mem_Icc.mpr (by omega)
        rw [if_neg ((avoids he).mp hg'')]
        have := (ih he hg'' hb (t-1)).mpr ⟨_,hv,by have := card_erase_add_one hx;omega,hp⟩
        omega
      · have hv : T ⊆ Icc 1 k := by
          intro x h'
          have hn : x ≠ k+1 := fun e => hx (e ▸ h')
          have := mem_Icc.mp (ht h')
          exact mem_Icc.mpr (by omega)
        have := hi.mpr ⟨_,hv,hc,hg'⟩
        split <;> omega

theorem exact_count (hn : 0 < n) (N : ℕ) : count n N 1 = F n N := by
  have h := spec N init_enc (show Good n ∅ by simp [Good,Erdos361.AvoidsSubsetSum,hn.ne'])
    (by simp)
  simp only [empty_union] at h
  obtain ⟨S,hs,hg,hc⟩ := attained hn N
  obtain ⟨T,ht,hc',hg'⟩ := (h _).mp le_rfl
  exact le_antisymm (hc'.trans (feasible ht hg')) ((h _).mpr ⟨_,hs,hc.ge,hg⟩)

set_option maxHeartbeats 4000000 in
theorem small : ∀ N ∈ range 12, ∀ n ∈ Icc (N+1) (2*N+1),
    n%2 = 1 → count n N 1 = oddValue n N := by decide +kernel

end BitCheck
end Gap361.Half

namespace Gap361.Half
open Finset
variable {n N : ℕ}

theorem odd_global (hl : N < n) (hu : n ≤ 2*N+1) (hn : n%2=1) :
    F n N = oddValue n N := by
  by_cases hN : 12 ≤ N
  · have ht : tri (n-1) ≤ N/2 := by
      by_contra! h
      have hp := (Nat.mul_le_mul (show N/2+1 ≤ tri (n-1) by omega)
        (show N/2+2 ≤ tri (n-1)+1 by omega)).trans (tri_small _)
      have ha : N ≤ 2*(N/2)+1 := by omega
      have hb : n-1 ≤ 2*N := by omega
      nlinarith [Nat.mul_le_mul_right (N/2) (by omega : 6 ≤ N/2)]
    rw [odd_law hN hl hu hn,oddValue,if_neg (by omega : ¬(N=11 ∧ (n=17 ∨ n=19 ∨ n=21))),max_eq_left (by omega)]
  rw [← BitCheck.exact_count (by omega)]
  exact BitCheck.small N (mem_range.mpr (by omega)) n (mem_Icc.mpr ⟨hl,hu⟩) hn

theorem odd_half (hn : n%2=1) : F n (n/2) = max (n/4) (tri (n-1)) := by
  have ht : tri (n-1) ≤ n/2 := by
    by_contra! h
    have hp := (Nat.mul_le_mul (show n/2+1 ≤ tri (n-1) by omega)
      (show n/2+2 ≤ tri (n-1)+1 by omega)).trans (tri_small _)
    have he : n-1 = 2*(n/2) := by omega
    by_cases hs : n/2=0
    · rw [he,hs] at hp
      norm_num at hp
    nlinarith [Nat.mul_le_mul_right (n/2) (by omega : 1 ≤ n/2)]
  rw [odd_global (by omega) (by omega) hn,oddValue,if_neg (by omega),min_eq_right ht]
  split
  next h =>
    rcases show n=3 ∨ n=7 by omega with rfl|rfl <;> decide +kernel
  · omega

lemma upper_half {c : ℝ} (hc : 1/2 ≤ c) (n : ℕ) : n ≤ 2*⌊c*n⌋₊+1 := by
  have he : (n:ℝ) < 2*(⌊c*n⌋₊:ℝ)+2 := by
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) n),Nat.lt_floor_add_one (c*n)]
  have he' : n < 2*⌊c*n⌋₊+2 := by exact_mod_cast he
  omega

theorem odd_c {c : ℝ} (hc : 1/2 ≤ c) (hn : n%2=1) :
    F n ⌊c*n⌋₊ = if n ≤ ⌊c*n⌋₊ then ⌊c*n⌋₊-(n+1)/2 else oddValue n ⌊c*n⌋₊ := by
  split
  next h => exact above (by omega) h
  next h => exact odd_global (by omega) (upper_half hc _) hn
end Gap361.Half

namespace Gap361.Stair
open Finset
variable {n N d f g x : ℕ} {A B : Finset ℕ}

def edge (n N d : ℕ) := (Icc 1 N).filter (fun x => n ∣ d*x)

def gridSize (n N d : ℕ) := N/(n/n.gcd d)
def edgeValue (n N d : ℕ) := result (n.gcd d) (gridSize n N d)

def Optimal (n : ℕ) (S : Finset ℕ) (v : ℕ) : Prop :=
  (∃ A ⊆ S, Good n A ∧ A.card = v) ∧ ∀ A ⊆ S, Good n A → A.card ≤ v

lemma edge_sub (n N d : ℕ) : edge n N d ⊆ Icc 1 N := filter_subset _ _

lemma stride_pos (hn : 0 < n) (d : ℕ) : 0 < n/n.gcd d :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n d)) (Nat.gcd_pos_of_pos_left _ hn)

lemma stride_dvd (hn : 0 < n) : n ∣ d*x ↔ n/n.gcd d ∣ x := by
  have hg := Nat.gcd_pos_of_pos_left d hn
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)
  have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)
  have he : n ∣ d*x ↔ n/n.gcd d ∣ d/n.gcd d*x := by
    constructor
    · intro h
      apply Nat.dvd_of_mul_dvd_mul_left hg
      rwa [← mul_assoc,h1,h2]
    · intro h
      have := Nat.mul_dvd_mul_left (n.gcd d) h
      rwa [← mul_assoc,h1,h2] at this
  exact he.trans ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

lemma edge_eq (hn : 0 < n) (N d : ℕ) :
    edge n N d = (Icc 1 (gridSize n N d)).image (fun x => (n/n.gcd d)*x) := by
  have hf := stride_pos hn d
  ext x
  simp only [edge,mem_filter,mem_Icc,mem_image,stride_dvd hn,gridSize,
    Nat.le_div_iff_mul_le hf]
  constructor
  · rintro ⟨⟨hx,hu⟩,y,rfl⟩
    exact ⟨y,⟨Nat.pos_of_mul_pos_left hx,by rwa [mul_comm]⟩,rfl⟩
  · rintro ⟨y,⟨hy,hu⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hf hy,by rwa [mul_comm]⟩,dvd_mul_right _ _⟩

lemma grid_inj (hf : 0 < f) : Set.InjOn (fun x => f*x) ↑A :=
  fun _ _ _ _ he => Nat.mul_left_cancel hf he

lemma scale_good (hf : 0 < f) (he : f*g = n) :
    Good n (A.image (fun x => f*x)) ↔ Good g A := by
  constructor
  · intro hg S hs h
    apply hg (S.image (fun x => f*x)) (mem_powerset.mpr (image_mono _ (mem_powerset.mp hs)))
    rw [sum_image (grid_inj hf),← mul_sum,← h,he]
  · intro hg S hs h
    obtain ⟨B,hB,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hs)
    rw [sum_image (grid_inj hf),← mul_sum,← he] at h
    exact hg B (mem_powerset.mpr hB) (Nat.mul_left_cancel hf h)

theorem edge_exact (hn : 0 < n) (N d : ℕ) : Optimal n (edge n N d) (edgeValue n N d) := by
  rw [edge_eq hn,edgeValue,← result_exact]
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hf := stride_pos hn d
  constructor
  · obtain ⟨A,hs,hg,hc⟩ := attained (Nat.gcd_pos_of_pos_left d hn) (gridSize n N d)
    exact ⟨_,image_mono _ hs,(scale_good hf he).mpr hg,(card_image_of_injOn (grid_inj hf)).trans hc⟩
  · intro A hs hg
    obtain ⟨B,hB,rfl⟩ := subset_image_iff.mp hs
    rw [card_image_of_injOn (grid_inj hf)]
    exact feasible hB ((scale_good hf he).mp hg)

lemma grid_small (hn : 0 < n) (hN : N < n) (d : ℕ) : gridSize n N d < n.gcd d := by
  by_contra! he
  have h := (Nat.le_div_iff_mul_le (stride_pos hn d)).mp he
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)] at h
  omega
end Gap361.Stair

namespace Gap361.Stair
open Finset
variable {A B C T S : Finset ℕ} {n a b : ℕ}

lemma separated (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hA : Optimal n A a) (hB : Optimal n B b)
    (h : ∀ T ⊆ S, n = ∑ x ∈ T, x → T ⊆ A ∨ T ⊆ B) :
    Optimal n S ((S \ (A ∪ B)).card + (a+b)) := by
  let C := S \ (A ∪ B)
  constructor
  · obtain ⟨X,hX,hgX,hx⟩ := hA.1
    obtain ⟨Y,hY,hgY,hy⟩ := hB.1
    have hxy : Disjoint X Y := hd.mono hX hY
    have hc : Disjoint C (X ∪ Y) :=
      disjoint_sdiff_self_left.mono_right (union_subset_union hX hY)
    have hs : C ∪ (X ∪ Y) ⊆ S :=
      union_subset sdiff_subset (union_subset (hX.trans ha) (hY.trans hb))
    refine ⟨_,hs,?_,by rw [card_union_of_disjoint hc,card_union_of_disjoint hxy,hx,hy]⟩
    intro T hT he
    have hsub := mem_powerset.mp hT
    rcases h T (hsub.trans hs) he with h1|h2
    · apply hgX T _ he
      apply mem_powerset.mpr
      intro x hx
      have hxA := h1 hx
      rcases mem_union.mp (hsub hx) with hu|hu
      · exact False.elim ((mem_sdiff.mp hu).2 (mem_union_left _ hxA))
      · exact (mem_union.mp hu).resolve_right (fun hy => disjoint_left.mp hd hxA (hY hy))
    · apply hgY T _ he
      apply mem_powerset.mpr
      intro x hx
      have hxB := h2 hx
      rcases mem_union.mp (hsub hx) with hu|hu
      · exact False.elim ((mem_sdiff.mp hu).2 (mem_union_right _ hxB))
      · exact (mem_union.mp hu).resolve_left (fun hx => disjoint_left.mp hd (hX hx) hxB)
  · intro T ht hg
    have ha' := hA.2 (T ∩ A) inter_subset_right (mono_good hg inter_subset_left)
    have hb' := hB.2 (T ∩ B) inter_subset_right (mono_good hg inter_subset_left)
    have hu : T ⊆ C ∪ ((T ∩ A) ∪ (T ∩ B)) := by
      intro x hx
      by_cases h : x ∈ A ∪ B
      · exact mem_union_right _ (by rw [← inter_union_distrib_left];exact mem_inter.mpr ⟨hx,h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht hx,h⟩)
    exact (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add ha' hb')) _))

lemma optimal_empty (hn : 0 < n) : Optimal n ∅ 0 := by
  have h : Good n ∅ := by
    intro T ht he
    rw [subset_empty.mp (mem_powerset.mp ht),sum_empty] at he
    omega
  exact ⟨⟨_,Subset.rfl,h,rfl⟩,fun T ht _ => by rw [subset_empty.mp ht,card_empty]⟩

lemma Optimal.le {N : ℕ} (ho : Optimal n S a) (hs : S ⊆ Icc 1 N) : a ≤ F n N := by
  obtain ⟨T,ht,hg,hc⟩ := ho.1
  exact hc.symm.trans_le (feasible (ht.trans hs) hg)
end Gap361.Stair

namespace Gap361.Stair
open Finset
variable {n N k x j : ℕ} {A : Finset ℕ}

def bands (n N k : ℕ) := (Icc 1 N).filter (fun x =>
  0 < ((range (k+2)).filter fun j => k*x ≤ j*n ∧ j*n ≤ (k+1)*x).card)

def bandValue (n N k : ℕ) :=
  (bands n N k \ (edge n N k ∪ edge n N (k+1))).card +
    (edgeValue n N k + edgeValue n N (k+1))

lemma mem_bands (hn : 0 < n) (hN : N < n) :
    x ∈ bands n N k ↔ (1 ≤ x ∧ x ≤ N) ∧ ∃ j : ℕ, k*x ≤ j*n ∧ j*n ≤ (k+1)*x := by
  simp only [bands,mem_filter,mem_Icc,mem_range,card_pos,Finset.Nonempty]
  constructor
  · rintro ⟨h,j,_,hj⟩
    exact ⟨h,j,hj⟩
  rintro ⟨h,j,h1,h2⟩
  have h3 := Nat.le_of_mul_le_mul_right (h2.trans
    (Nat.mul_le_mul_left _ (show x ≤ n by omega))) hn
  exact ⟨h,j,by omega,h1,h2⟩

lemma band_hit (hn : 0 < n) (hN : N < n) (hs : A ⊆ bands n N k)
    (he : n = ∑ x ∈ A, x) : A ⊆ edge n N k ∨ A ⊆ edge n N (k+1) := by
  have hall := fun x (hx : x ∈ A) => ((mem_bands hn hN).mp (hs hx)).2
  choose! u hu using hall
  have h1 : ∀ x ∈ A, k*x ≤ u x*n := fun x hx => (hu x hx).1
  have h2 : ∀ x ∈ A, u x*n ≤ (k+1)*x := fun x hx => (hu x hx).2
  have h3 := sum_le_sum h1
  have h4 := sum_le_sum h2
  rw [← mul_sum,← sum_mul,← he] at h3
  rw [← mul_sum,← sum_mul,← he] at h4
  have hl := Nat.le_of_mul_le_mul_right h3 hn
  have hh := Nat.le_of_mul_le_mul_right h4 hn
  have ha : A ⊆ Icc 1 N := hs.trans (filter_subset _ _)
  rcases (by omega : ∑ x ∈ A, u x = k ∨ ∑ x ∈ A, u x = k+1) with h|h
  · left
    have hx := (sum_eq_sum_iff_of_le h1).mp (by rw [← mul_sum,← sum_mul,← he,h])
    intro x hX
    exact mem_filter.mpr ⟨ha hX, u x,(hx x hX).trans (mul_comm _ _)⟩
  · right
    have hx := (sum_eq_sum_iff_of_le h2).mp (by rw [← mul_sum,← sum_mul,← he,h])
    intro x hX
    exact mem_filter.mpr ⟨ha hX, u x,(hx x hX).symm.trans (mul_comm _ _)⟩

theorem bands_optimal (hn : 0 < n) (hN : N < n) (k : ℕ) :
    Optimal n (bands n N k) (bandValue n N k) := by
  refine separated ?_ ?_ ?_ (edge_exact hn N k) (edge_exact hn N (k+1))
    (fun _ hs he => band_hit hn hN hs he)
  · intro x hx
    obtain ⟨hx,j,hj⟩ := mem_filter.mp hx
    rw [mul_comm n] at hj
    exact (mem_bands hn hN).mpr ⟨mem_Icc.mp hx,j,hj.le,
      hj.ge.trans (Nat.mul_le_mul_right x (by omega))⟩
  · intro x hx
    obtain ⟨hx,j,hj⟩ := mem_filter.mp hx
    rw [mul_comm n] at hj
    exact (mem_bands hn hN).mpr ⟨mem_Icc.mp hx,j,
      (Nat.mul_le_mul_right x (by omega)).trans hj.le,hj.ge⟩
  · apply disjoint_left.mpr
    intro x hx hy
    have hd := Nat.dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hx).2
    rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hd
    have h1 := mem_Icc.mp (mem_filter.mp hx).1
    have := Nat.le_of_dvd h1.1 hd
    omega

end Gap361.Stair

namespace Gap361.Stair
open Finset
variable {n N p x : ℕ} {A : Finset ℕ}

def residues (n N p : ℕ) := (Icc 1 N).filter (fun x =>
  0 < ((range p).filter fun j => p ∣ x+j*n ∧ j*n ≤ (p-1)*x).card)

def residueValue (n N p : ℕ) :=
  (residues n N p \ edge n N (p-1)).card + edgeValue n N (p-1)

lemma mem_residues (hn : 0 < n) (hN : N < n) (hp : 2 ≤ p) :
    x ∈ residues n N p ↔ (1 ≤ x ∧ x ≤ N) ∧ ∃ j : ℕ, p ∣ x+j*n ∧ j*n ≤ (p-1)*x := by
  simp only [residues,mem_filter,mem_Icc,mem_range,card_pos,Finset.Nonempty]
  constructor
  · rintro ⟨h,j,_,hj⟩
    exact ⟨h,j,hj⟩
  rintro ⟨h,j,h1,h2⟩
  have h3 := Nat.le_of_mul_le_mul_right (h2.trans
    (Nat.mul_le_mul_left _ (show x ≤ n by omega))) hn
  exact ⟨h,j,by omega,h1,h2⟩

lemma residue_hit (hn : 0 < n) (hN : N < n) (hp : 2 ≤ p) (hc : p.Coprime n)
    (hs : A ⊆ residues n N p) (he : n = ∑ x ∈ A, x) : A ⊆ edge n N (p-1) := by
  have hall := fun x (hx : x ∈ A) => ((mem_residues hn hN hp).mp (hs hx)).2
  choose! u hu using hall
  have h1 : ∀ x ∈ A, u x*n ≤ (p-1)*x := fun x hx => (hu x hx).2
  have h2 : p ∣ ∑ x ∈ A, (x+u x*n) := dvd_sum fun x hx => (hu x hx).1
  rw [sum_add_distrib,← he,← sum_mul,add_comm,← Nat.succ_mul] at h2
  have h3 := Nat.le_of_dvd (Nat.succ_pos _) (hc.dvd_of_dvd_mul_right h2)
  have h4 := sum_le_sum h1
  rw [← sum_mul,← mul_sum,← he] at h4
  have h5 := Nat.le_of_mul_le_mul_right h4 hn
  have h6 : ∑ x ∈ A, u x = p-1 := by omega
  have hx := (sum_eq_sum_iff_of_le h1).mp (by rw [← mul_sum,← sum_mul,← he,h6])
  intro x hX
  exact mem_filter.mpr ⟨(mem_filter.mp (hs hX)).1,u x,(hx x hX).symm.trans (mul_comm _ _)⟩

theorem residues_optimal (hn : 0 < n) (hN : N < n) (hp : 2 ≤ p) (hc : p.Coprime n) :
    Optimal n (residues n N p) (residueValue n N p) := by
  have he : edge n N (p-1) ⊆ residues n N p := by
    intro x hx
    obtain ⟨hx,j,hj⟩ := mem_filter.mp hx
    rw [mul_comm n] at hj
    refine (mem_residues hn hN hp).mpr ⟨mem_Icc.mp hx,j,?_,hj.ge⟩
    rw [← hj,add_comm,← Nat.succ_mul,show (p-1).succ = p by omega]
    exact dvd_mul_right _ _
  simpa only [union_empty,add_zero,residueValue] using separated he (empty_subset _)
    (disjoint_empty_right _) (edge_exact hn N (p-1)) (optimal_empty hn)
    (fun _ hs h => Or.inl (residue_hit hn hN hp hc hs h))
end Gap361.Stair

namespace Gap361.Stair
open Finset
variable {n N k b : ℕ} {A T : Finset ℕ}

lemma reflected (hN : N < n) (hb : b = n-N-1)
    (hs : T ⊆ Icc 1 (min N b)) (P : ℕ → Prop) (hp : ∀ x ∈ T, P x)
    (ha : ∀ x y, P x → P y → P (x+y)) (hn : ¬P n) :
    n/2-b + T.card ≤ F n N := by
  classical
  let A := (Icc 1 (min N (n/2))).filter P
  let Y := (Icc (n-n/2) N).filter fun y => ¬P (n-y)
  have hh : ∀ B : Finset ℕ, B ⊆ A → (∑ x ∈ B, x) = 0 ∨ P (∑ x ∈ B, x) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert x B hx ih =>
      intro h
      have h1 := (mem_filter.mp (h (mem_insert_self _ _))).2
      rw [sum_insert hx]
      rcases ih ((subset_insert _ _).trans h) with h2|h2
      · exact .inr (by rwa [h2,add_zero])
      · exact .inr (ha _ _ h1 h2)
  have hg : Good n A := by
    intro B hB e
    have := hh B (mem_powerset.mp hB)
    rw [← e] at this
    exact hn (this.resolve_left (by omega))
  have hY : ∀ y ∈ Y, n ≤ 2*y ∧ y ≤ N := by
    intro y hy
    have := mem_Icc.mp (mem_filter.mp hy).1
    omega
  have hu : Good n (A ∪ Y) := by
    apply extend hg (fun y hy => (hY y hy).1)
    intro y hy B hB he
    have := (hY y hy).2
    exact (mem_filter.mp hy).2 (by rw [show n-y = ∑ x ∈ B, x by omega];exact (hh B hB).resolve_left (by omega))
  have hs' : A ∪ Y ⊆ Icc 1 N := by
    apply union_subset
    · exact (filter_subset _ _).trans (Icc_subset_Icc le_rfl (min_le_left _ _))
    · exact (filter_subset _ _).trans (Icc_subset_Icc (by omega) le_rfl)
  have hl : (Ioc b (n/2) ∪ T) ⊆ (A ∪ Y).image (label n) := by
    intro x hx
    have hx' : 1 ≤ x ∧ x ≤ N ∧ x ≤ n/2 ∧ (b < x ∨ P x) := by
      rcases mem_union.mp hx with h|h
      · have := mem_Ioc.mp h
        exact ⟨by omega,by omega,by omega,.inl this.1⟩
      · have := mem_Icc.mp (hs h)
        exact ⟨by omega,by omega,by omega,.inr (hp x h)⟩
    by_cases h : P x
    · exact mem_image.mpr ⟨x,mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr (by omega),h⟩),
        by unfold label;omega⟩
    have := hx'.2.2.2.resolve_right h
    exact mem_image.mpr ⟨n-x,mem_union_right _ (mem_filter.mpr
      ⟨mem_Icc.mpr (by omega),by rwa [show n-(n-x) = x by omega]⟩),by unfold label;omega⟩
  have hd : Disjoint (Ioc b (n/2)) T := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_Ioc.mp hx
    have := mem_Icc.mp (hs hy)
    omega
  have hr := (card_le_card hl).trans (card_image_le.trans (feasible hs' hu))
  rwa [card_union_of_disjoint hd,Nat.card_Ioc] at hr

def single (n D k : ℕ) := min D ((n-1)/k) - n/(k+1)

def singles (n D : ℕ) := ((Icc 1 n).biUnion fun k => range (single n D k)).card

lemma singles_le (hN : N < n) (hb : b = n-N-1) :
    n/2-b + singles n (min N b) ≤ F n N := by
  have h : ∀ k ∈ Icc 1 n, n/2-b + single n (min N b) k ≤ F n N := by
    intro k hk
    have hk' := (mem_Icc.mp hk).1
    let T := Ioc (n/(k+1)) (min (min N b) ((n-1)/k))
    have he : T.card = single n (min N b) k := Nat.card_Ioc _ _
    rw [← he]
    apply reflected hN hb (P:=fun x => ∃ j : ℕ, k*x < j*n ∧ j*n < (k+1)*x)
    · intro x hx
      have := mem_Ioc.mp hx
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt this.1,(le_min_iff.mp this.2).1⟩
    · intro x hx
      obtain ⟨hu,hl⟩ := mem_Ioc.mp hx
      have h1 := (Nat.le_div_iff_mul_le hk').mp (le_min_iff.mp hl).2
      have h2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hu
      exact ⟨1,by rw [one_mul,mul_comm];omega,by rwa [one_mul,mul_comm (k+1)]⟩
    · rintro x y ⟨i,h1,h2⟩ ⟨j,h3,h4⟩
      exact ⟨i+j,by rw [mul_add,add_mul];omega,by rw [mul_add,add_mul];omega⟩
    · rintro ⟨j,h1,h2⟩
      have := Nat.lt_of_mul_lt_mul_right h1
      have := Nat.lt_of_mul_lt_mul_right h2
      omega
  have h0 := h 1 (mem_Icc.mpr (by omega))
  have hi : ((Icc 1 n).biUnion fun k => range (single n (min N b) k)) ⊆ range (F n N-(n/2-b)) := by
    intro i hi
    obtain ⟨k,hk,hu⟩ := mem_biUnion.mp hi
    exact range_mono (by have := h k hk;omega) hu
  have := card_le_card hi
  rw [card_range] at this
  unfold singles
  omega

lemma single_le (n D k : ℕ) (hk : 0 < k) : single n D k ≤ singles n D := by
  by_cases hl : k ≤ n
  · have ht : range (single n D k) ⊆ (Icc 1 n).biUnion (fun j => range (single n D j)) :=
      fun _ hx => mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk,hl⟩,hx⟩
    simpa [singles] using card_le_card ht
  · rw [single,Nat.div_eq_of_lt (show n-1 < k by omega)]
    simp
end Gap361.Stair

namespace Gap361.Stair
open Finset
variable {n N p k D b : ℕ}

def primeList (n : ℕ) := (Icc 2 (n+1)).filter (fun p => Nat.Prime p ∧ ¬p ∣ n)

lemma exists_prime (hn : 0 < n) : (primeList n).Nonempty := by
  let p := (n+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hle : p ≤ n+1 := Nat.minFac_le (by omega)
  have hd : ¬p ∣ n := by
    intro hd
    have h1 := (Nat.dvd_add_iff_right hd).mpr (Nat.minFac_dvd (n+1))
    exact hp.ne_one (Nat.dvd_one.mp h1)
  exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp,hd⟩⟩

def prime (n : ℕ) :=
  if hn : 0 < n then (primeList n).min' (exists_prime hn) else 0

lemma prime_spec (hn : 0 < n) : (prime n).Prime ∧ ¬prime n ∣ n := by
  rw [prime,dif_pos hn]
  exact (mem_filter.mp (min'_mem _ (exists_prime hn))).2

lemma prime_le (hn : 0 < n) (hp : p.Prime) (hd : ¬p ∣ n) : prime n ≤ p := by
  rw [prime,dif_pos hn]
  by_cases hl : p ≤ n+1
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hl⟩,hp,hd⟩)
  · exact (mem_Icc.mp (mem_filter.mp (min'_mem _ (exists_prime hn))).1).2.trans (by omega)

def small (n D : ℕ) := max (D/q n) (singles n D)
def shortBands (n N : ℕ) := ((Icc 1 10).biUnion fun k => range (bandValue n N k)).card
def standard (n N : ℕ) := n/2-(n-N-1) + seed n (n-N-1)
def addMod (n N : ℕ) :=
  if q n * q n ≤ N then N/q n + (q n-2) else N/q n

def guess (n N : ℕ) :=
  let b := n-N-1
  max (standard n N) (max (min N (tri (n-1))) (max (addMod n N)
    (max (n/2-b + small n (min N b))
      (max (shortBands n N) (residueValue n N (prime n))))))

lemma small_mono (n : ℕ) {D D' : ℕ} (h : D ≤ D') : small n D ≤ small n D' := by
  apply max_le_max (Nat.div_le_div_right h)
  apply card_le_card
  intro x hx
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨k,hk,range_mono ?_ hx⟩
  exact Nat.sub_le_sub_right (min_le_min h le_rfl) _

lemma standard_le (hN : N < n) : standard n N ≤ F n N := by
  have h := seed_le (show 0 < n by omega) (n-N-1)
  rwa [show n-(n-N-1)-1 = N by omega] at h

lemma small_feasible (hN : N < n) (hb : b = n-N-1) :
    n/2-b + small n (min N b) ≤ F n N := by
  have hn : 0 < n := by omega
  rw [small,add_max]
  refine max_le ?_ (singles_le hN hb)
  by_cases hh : 2*b < n
  · have he := modular hh (q_spec hn).1 (q_spec hn).2
    rw [show n-b-1=N by omega] at he
    rw [min_eq_right (by omega : b ≤ N)]
    exact he
  rw [show n/2-b=0 by omega,zero_add]
  exact (Nat.div_le_div_right (min_le_left N b)).trans (low_mult hn _)

lemma guess_le (hN : N < n) : guess n N ≤ F n N := by
  have hn : 0 < n := by omega
  have hp := prime_spec hn
  refine max_le (standard_le hN) (max_le (low_tri hn _) (max_le ?_
    (max_le (small_feasible hN rfl) (max_le ?_
      ((residues_optimal hn hN hp.1.two_le (hp.1.coprime_iff_not_dvd.mpr hp.2)).le (filter_subset _ _))))))
  · rw [addMod]
    split
    next h => exact Large.modular_plus hn rfl h
    · exact low_mult hn _
  · have hl : ((Icc 1 10).biUnion fun k => range (bandValue n N k)) ⊆ range (F n N) := by
      intro x hx
      obtain ⟨k,_,hx⟩ := mem_biUnion.mp hx
      exact range_mono ((bands_optimal hn hN k).le (filter_subset _ _)) hx
    simpa [shortBands] using card_le_card hl

lemma standard_guess (n N : ℕ) : standard n N ≤ guess n N := le_max_left _ _

lemma small_guess (n N : ℕ) :
    n/2-(n-N-1) + small n (min N (n-N-1)) ≤ guess n N := by unfold guess;dsimp; omega

lemma prime_guess (n N : ℕ) : residueValue n N (prime n) ≤ guess n N := by unfold guess;dsimp;omega

lemma prefix_guess (n N : ℕ) : min N (tri (n-1)) ≤ guess n N := by unfold guess;dsimp;omega

lemma band_guess (n N : ℕ) (hk : k ∈ Icc 1 10) : bandValue n N k ≤ guess n N := by
  have hh : range (bandValue n N k) ⊆ (Icc 1 10).biUnion (fun j => range (bandValue n N j)) :=
    fun _ hx => mem_biUnion.mpr ⟨_,hk,hx⟩
  have hl : bandValue n N k ≤ shortBands n N := by simpa [shortBands] using card_le_card hh
  unfold guess
  dsimp
  omega
end Gap361.Stair

namespace Gap361.Stair
open Finset
variable {n r p : ℕ}

lemma primes_product {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    (hd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S ho ih =>
    have h1 := hp p (mem_insert_self _ _)
    have h2 := hd p (mem_insert_self _ _)
    have h3 : ∀ y ∈ S, Nat.Prime y := fun y hy => hp y (mem_insert_of_mem hy)
    have hc : p.Coprime (∏ x ∈ S, x) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro x hx
      exact (Nat.coprime_primes h1 (h3 x hx)).mpr (by rintro rfl;contradiction)
    rw [prod_insert ho]
    exact hc.mul_dvd_of_dvd_of_dvd h2 (ih h3 (fun x hx => hd x (mem_insert_of_mem hx)))

lemma primorial_low (hn : 0 < n) (hr : r < prime n) : (∏ p ∈ r.primesLE, p) ≤ n := by
  apply Nat.le_of_dvd hn
  apply primes_product (fun _ h => (Nat.mem_primesLE.mp h).2)
  intro p hp
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  exact by_contra fun h => (not_le_of_gt (hl.trans_lt hr)) (prime_le hn hp h)

lemma lcm_bound (hn : 0 < n) (hr : r < prime n) :
    2^r ≤ n * (r+1)^(r.sqrt+1) := by
  have h1 := Chebyshev.two_pow_le_mul_lcmUpto r
  rw [Nat.lcmUpto_eq_prod_pow_log] at h1
  have he : (∏ p ∈ r.primesLE, p^Nat.log p r) ≤
      ∏ p ∈ r.primesLE, p * (if p ≤ r.sqrt then r+1 else 1) := by
    apply prod_le_prod (by intros;exact Nat.zero_le _)
    intro p hp
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
    have hp0 := hp.pos
    have hh := Nat.pow_log_le_self p (by omega : r ≠ 0)
    split
    · exact hh.trans (Nat.le_succ r |>.trans (Nat.le_mul_of_pos_left _ hp0))
    next h =>
      have hg : Nat.log p r < 2 := Nat.log_lt_of_lt_pow (by omega) (by
        rw [pow_two]
        exact Nat.sqrt_lt.mp (lt_of_not_ge h))
      rw [mul_one]
      exact (Nat.pow_le_pow_right hp0 (show Nat.log p r ≤ 1 by omega)).trans_eq (pow_one _)
  rw [prod_mul_distrib,← prod_filter,prod_const] at he
  have hc : (r.primesLE.filter (· ≤ r.sqrt)).card ≤ r.sqrt := by
    have hs : r.primesLE.filter (· ≤ r.sqrt) ⊆ Icc 1 r.sqrt := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h1).2.pos,h2⟩
    simpa using card_le_card hs
  have h3 := he.trans (Nat.mul_le_mul (primorial_low hn hr) (Nat.pow_le_pow_right (by omega) hc))
  exact h1.trans ((Nat.mul_le_mul_left _ h3).trans_eq (by ring))


lemma ninth (m : ℕ) (h : 20 ≤ m) : (m+1)^9 ≤ 2^(2*m) := by
  induction m,h using Nat.le_induction with
  | base => norm_num
  | succ m h ih =>
    have hh := Nat.pow_le_pow_left (show 8*(m+1+1) ≤ 9*(m+1) by omega) 9
    rw [mul_pow,mul_pow 9] at hh
    norm_num at hh
    rw [mul_add,mul_one,pow_add,show (2:ℕ)^2=4 by decide]
    omega

lemma residual_power (hr : 400 ≤ r) : ((r+1)^(r.sqrt+1))^2 ≤ 2^r := by
  let z := r.sqrt
  have hz : 20 ≤ z := Nat.le_sqrt.mpr (by omega)
  have hl : r+1 ≤ (z+1)^2 := by
    rw [pow_two]; exact Nat.lt_succ_sqrt r
  apply le_of_not_gt
  intro ht
  have hh := Nat.pow_lt_pow_left ht (by decide : 9 ≠ 0)
  have ha := hh.trans_le (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hl (z+1)) 2) 9)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    show 2*((z+1)*(2*9)) = 9*(4*(z+1)) by ring,pow_mul (z+1) 9] at ha
  have hu := ha.trans_le (Nat.pow_le_pow_left (ninth z hz) _)
  rw [← pow_mul] at hu
  have hm : 2*z*(4*(z+1)) ≤ r*9 := by
    nlinarith [show z*z ≤ r from Nat.sqrt_le _,Nat.mul_le_mul_left z hz]
  exact not_le_of_gt hu (Nat.pow_le_pow_right (by decide) hm)

lemma prime_small (hn : 0 < n) (hr : r < prime n) (hu : r ≤ 400) : 2^r ≤ (n+1)^2 := by
  have step : ∀ t s : ℕ, t ≤ r → r ≤ 2*s → 2^s ≤ (∏ p ∈ t.primesLE, p) + 1 → 2^r ≤ (n+1)^2 := by
    intro t s ht hs hh
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (hh.trans (Nat.add_le_add_right (primorial_low hn (ht.trans_lt hr)) _)) _
  by_cases h191 : 191 ≤ r
  · exact step 191 200 h191 (by omega) (by decide +kernel)
  by_cases h101 : 101 ≤ r
  · exact step 101 95 h101 (by omega) (by decide +kernel)
  by_cases h47 : 47 ≤ r
  · exact step 47 50 h47 (by omega) (by decide +kernel)
  by_cases h23 : 23 ≤ r
  · exact step 23 23 h23 (by omega) (by decide +kernel)
  by_cases h13 : 13 ≤ r
  · exact step 13 11 h13 (by omega) (by decide +kernel)
  by_cases h7 : 7 ≤ r
  · exact step 7 6 h7 (by omega) (by decide +kernel)
  by_cases h5 : 5 ≤ r
  · exact step 5 3 h5 (by omega) (by decide +kernel)
  by_cases h3 : 3 ≤ r
  · exact step 3 2 h3 (by omega) (by decide +kernel)
  by_cases h2 : 2 ≤ r
  · exact step 2 1 h2 (by omega) (by decide +kernel)

  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2 by omega)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem prime_polynomial (hn : 0 < n) : 2^(prime n-1) ≤ (n+1)^2 := by
  let r := prime n-1
  have hr : r < prime n := by have := (prime_spec hn).1.two_le;omega
  by_cases h : r ≤ 400
  · exact prime_small hn hr h
  have h1 := Nat.pow_le_pow_left (lcm_bound hn hr) 2
  rw [mul_pow,pow_two (2^r)] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left _ (residual_power (by omega)))
  have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity : 0 < 2^r)
  exact h3.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
end Gap361.Stair

namespace Gap361.Chain
open Finset
variable {n N k x y t : ℕ} {w : ℕ → ℕ}

def active (n N : ℕ) (w : ℕ → ℕ) (t : ℕ) :=
  (Icc 1 (min N (n/2))).filter (fun x => t ≤ w x)

def readAt (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def priority (n N x : ℕ) (w : ℕ → ℕ) (a : Array ℕ) :=
  min (w x) (if N < n-x ∨ n ≤ 2*x then n else readAt a x)

def table (n N : ℕ) (w : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => Array.ofFn fun j : Fin (n+1) => if j.val = 0 then n else 0
  | k+1 =>
    let a := table n N w k
    let r := priority n N (k+1) w a
    Array.ofFn fun j : Fin (n+1) =>
      if k+1 ≤ j.val then max (readAt a j.val) (min r (readAt a (j.val-(k+1))))
      else readAt a j.val

lemma read_row {f : Fin (n+1) → ℕ} (hy : y ≤ n) :
    readAt (Array.ofFn f) y = f ⟨y,by omega⟩ := by
  rw [readAt,Array.getElem?_ofFn,dif_pos (by omega)]
  rfl

lemma update_iff {R : Finset ℕ} (hy : y ≤ n) :
    y ∈ update n x R ↔ y ∈ R ∨ x ≤ y ∧ y-x ∈ R := by
  rw [mem_update]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,_⟩
    exact ⟨by omega,by simpa using hz⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨_,hb,by omega⟩,hy⟩

theorem table_spec (ht : 0 < t) (ht' : t ≤ n) (hk : k ≤ min N (n/2)) (hy : y ≤ n) :
    y ∈ replay n N (active n N w t) k ↔ t ≤ readAt (table n N w k) y := by
  induction k generalizing y with
  | zero =>
    rw [replay,mem_singleton,table,read_row hy]
    change y = 0 ↔ t ≤ if y=0 then n else 0
    split <;> omega
  | succ k ih =>
    have hi := fun {y : ℕ} => ih (y:=y) (by omega)
    let a := table n N w k
    let T := active n N w t
    have ha : k+1 ∈ T ↔ t ≤ w (k+1) := by simp [T,active,hk]
    have hp : t ≤ priority n N (k+1) w a ↔
        k+1 ∈ T ∧ (N < n-(k+1) ∨ n ≤ 2*(k+1) ∨ k+1 ∈ replay n N T k) := by
      rw [priority,le_min_iff,ha]
      have hm := hi (y:=k+1) (by omega)
      unfold a T
      rw [hm]
      split <;> omega
    rw [table,read_row hy,replay]
    by_cases hx : k+1 ≤ y
    · rw [if_pos hx,le_max_iff,le_min_iff,hp,← hi hy,← hi (by omega : y-(k+1) ≤ n)]
      unfold T
      split
      · rw [update_iff hy]
        tauto
      · tauto
    · rw [if_neg hx,← hi hy]
      split
      · rw [update_iff hy]
        tauto
      · rfl

def barrier (n N : ℕ) (w : ℕ → ℕ) := readAt (table n N w (min N (n/2))) n

theorem all_levels (ht : 0 < t) (ht' : t ≤ n) :
    (∃ S ⊆ Icc 1 N, Good n S ∧ active n N w t ⊆ S.image (label n)) ↔
      barrier n N w < t := by
  rw [← accepts_iff (T:=active n N w t) (filter_subset _ _),accepts,decide_eq_true_eq,table_spec ht ht' le_rfl le_rfl]
  exact not_le

def suffix (n N : ℕ) := min N (n/2) - barrier n N id

lemma active_id (n N t : ℕ) :
    active n N id (t+1) = Ioc t (min N (n/2)) := by
  ext
  simp only [active,mem_filter,mem_Icc,mem_Ioc,id]
  omega

theorem interval_iff (ht : t < n) :
    (∃ S ⊆ Icc 1 N, Good n S ∧ Ioc t (min N (n/2)) ⊆ S.image (label n)) ↔
      barrier n N id ≤ t := by
  rw [← active_id,all_levels (Nat.succ_pos t) ht]
  omega

lemma suffix_le (hn : 0 < n) (N : ℕ) : suffix n N ≤ F n N := by
  by_cases hh : barrier n N id < min N (n/2)
  · have he := (interval_iff (by omega : barrier n N id < n)).mpr le_rfl
    have hs : Ioc (barrier n N id) (min N (n/2)) ⊆ Icc 1 (min N (n/2)) :=
      fun x hx => mem_Icc.mpr (by have := mem_Ioc.mp hx; omega)
    simpa only [Nat.card_Ioc,suffix] using accepts_le hs ((accepts_iff hs).mpr he)
  unfold suffix
  omega

theorem best_suffix (ht : t < n) {A : Finset ℕ} (hs : A ⊆ Icc 1 N) (hg : Good n A)
    (ha : Ioc t (min N (n/2)) ⊆ A.image (label n)) :
    min N (n/2)-t ≤ suffix n N :=
  Nat.sub_le_sub_left ((interval_iff ht).mp ⟨A,hs,hg,ha⟩) _
end Gap361.Chain

namespace Gap361
open Finset
variable {n N m z : ℕ}

def special (n N : ℕ) : Option ℕ :=
  if N < n then
    if n%2=1 ∧ n ≤ 2*N+1 then some (Half.oddValue n N)
    else if Large.regime n N then some (Large.arithmetic n N)
    else if Half.dense n N then some (min N (tri (n-1)))
    else if direct n N (n-N-1) then some (result n N)
    else none
  else some (result n N)

lemma special_correct (h : special n N = some z) : F n N = z := by
  rw [special] at h
  split at h
  next hN =>
    split at h
    next ho => exact (Half.odd_global hN ho.2 ho.1).trans (Option.some.inj h)
    split at h
    next h1 => exact (Large.exact_large (by omega) h1).trans (Option.some.inj h)
    split at h
    next h2 => exact (Half.dense_exact (by omega) h2).trans (Option.some.inj h)
    split at h
    · exact (result_exact _ _).trans (Option.some.inj h)
    · contradiction
  · exact (result_exact _ _).trans (Option.some.inj h)

lemma remaining (h : special n N = none) :
    N < n ∧ ¬ Large.regime n N ∧ ¬ direct n N (n-N-1) := by
  rw [special] at h
  split_ifs at h
  solve_by_elim

def start (n N : ℕ) :=
  match special n N with
  | some x => x
  | none => max (Stair.guess n N) (Chain.suffix n N)

lemma start_le (_hN : N < n) : start n N ≤ F n N := by
  rw [start]
  split
  next _ h => exact (special_correct h).ge
  next h =>
    have hN := (remaining h).1
    exact max_le (Stair.guess_le hN) (Chain.suffix_le (by omega) _)

lemma guess_start (hN : N < n) : Stair.guess n N ≤ start n N := by
  rw [start]
  split
  next _ h => exact (Stair.guess_le hN).trans_eq (special_correct h)
  · exact le_max_left _ _

lemma suffix_start (hn : 0 < n) (N : ℕ) : Chain.suffix n N ≤ start n N := by
  rw [start]
  split
  next _ h => exact (Chain.suffix_le hn N).trans_eq (special_correct h)
  next _ => exact le_max_right _ _

def settled (n N : ℕ) : Bool :=
  if (special n N).isSome then true else decide (n ≤ 2*N ∧ N/2+1 ≤ start n N)

lemma start_exact (h : settled n N = true) : F n N = start n N := by
  cases he : special n N with
  | some z => simpa [start,he] using special_correct he
  | none =>
    have hN := (remaining he).1
    have : n ≤ 2*N ∧ N/2+1 ≤ start n N := by simpa only
      [settled,he,Option.isSome_none,Bool.false_eq_true,if_false,decide_eq_true_eq] using h
    exact le_antisymm ((Half.ceiling hN this.1).trans this.2) (start_le hN)

lemma not_settled (h : ¬ settled n N = true) : special n N = none := by
  cases he : special n N with
  | none => rfl
  | some z => simp [settled,he] at h

def offset (n N : ℕ) := start n N - (n/2-(n-N-1))

lemma offset_spec (hN : N < n) :
    seed n (n-N-1) ≤ offset n N ∧ n/2-(n-N-1) + offset n N = start n N := by
  have h := (Stair.standard_guess n N).trans (guess_start hN)
  unfold Stair.standard at h
  unfold offset
  omega

theorem started_formula (hN : N < n) :
    F n N = start n N + correction n (n-N-1) (offset n N) := by
  obtain ⟨h1,h2⟩ := offset_spec hN
  have he := recover (show 0 < n by omega) h1
  rw [show n-(n-N-1)-1=N by omega, h2] at he
  exact he (start_le hN)

lemma wordPrice_anti {b i j : ℕ} (h : i ≤ j) : wordPrice n b j ≤ wordPrice n b i := by
  rw [wordPrice,wordPrice]
  apply sum_le_sum_of_subset
  intro u hu
  exact mem_Ioc.mpr ⟨h.trans_lt (mem_Ioc.mp hu).1,(mem_Ioc.mp hu).2⟩
end Gap361

namespace Gap361
open Finset

def oldQuote (n N : ℕ) :=
  let b := n-N-1
  if N ≥ n ∨ direct n N b then 0
  else min (wordPrice n b (seed n b)) (treePrice n N (bestCut n N N))

variable {n N m : ℕ}

lemma old_min (_hN : N < n) (hm : m ≤ N) :
    oldQuote n N ≤ min (tests n (n-N-1) (seed n (n-N-1))) (treePrice n N m) := by
  rw [oldQuote]
  split
  · exact Nat.zero_le _
  next he =>
    have hth : ¬ threshold n (n-N-1) ≤ n := fun ha => he (.inr (.inl ha))
    rw [tests,if_neg hth,wordPrice_eq]
    exact min_le_min le_rfl (bestCut_spec _ _ hm)


def hybridQuote (n N : ℕ) :=
  if settled n N then 0 else min (wordPrice n (n-N-1) (offset n N))
    (treePrice n N (bestCut n N N))

def beforeFar (n N : ℕ) :=
  if settled n N then start n N
  else if wordPrice n (n-N-1) (offset n N) ≤ treePrice n N (bestCut n N N) then
    start n N + correction n (n-N-1) (offset n N)
  else splitValue n N (bestCut n N N)

def beforeChecks (n N : ℕ) :=
  if settled n N then 0
  else if wordPrice n (n-N-1) (offset n N) ≤ treePrice n N (bestCut n N N) then
    (trials n (n-N-1) (offset n N)).card
  else treeCount n N (bestCut n N N)

lemma hybrid_le (n N : ℕ) : hybridQuote n N ≤ oldQuote n N := by
  rw [hybridQuote]
  split
  · exact Nat.zero_le _
  next h =>
    obtain ⟨hN,_,hd⟩ := remaining (not_settled h)
    rw [oldQuote,if_neg (not_or.mpr ⟨not_le.mpr hN,hd⟩)]
    exact min_le_min (wordPrice_anti (offset_spec hN).1) le_rfl

lemma hybrid_min (hN : N < n) (hm : m ≤ N) :
    hybridQuote n N ≤ min (tests n (n-N-1) (seed n (n-N-1))) (treePrice n N m) :=
  (hybrid_le _ _).trans (old_min hN hm)


lemma hybrid_bound (n N : ℕ) : beforeChecks n N ≤ hybridQuote n N := by
  rw [beforeChecks,hybridQuote]
  split
  · exact le_rfl
  next h =>
    have hN := (remaining (not_settled h)).1
    split
    next hl => rw [wordPrice_eq,min_eq_left hl]
    next hl =>
      rw [min_eq_right (le_of_not_ge hl)]
      exact tree_cost hN (bestCut_le _ _ _)

lemma before_exact (n N : ℕ) : F n N = beforeFar n N := by
  rw [beforeFar]
  split
  next h => exact start_exact h
  next h =>
    have hN := (remaining (not_settled h)).1
    split
    · exact started_formula hN
    · exact (split_spec (by omega) hN (bestCut_le _ _ _)).symm

def useFar (n N : ℕ) : Bool :=
  if hybridQuote n N = 0 then false else decide (Far.price n N < hybridQuote n N)

def quoteWork (n N : ℕ) :=
  if useFar n N then Far.price n N else hybridQuote n N

def fallback (n N : ℕ) := if useFar n N then Far.solve n N else beforeFar n N

def fallbackChecks (n N : ℕ) :=
  if useFar n N then (Far.attempts n N).card else beforeChecks n N

lemma quote_eq (n N : ℕ) : quoteWork n N = min (hybridQuote n N) (Far.price n N) := by
  rw [quoteWork,useFar]
  by_cases h : hybridQuote n N = 0
  · simp [h]
  simp only [if_neg h,decide_eq_true_eq]
  split <;> omega

lemma quote_min (hN : N < n) (hm : m ≤ N) :
    quoteWork n N ≤ min (tests n (n-N-1) (seed n (n-N-1))) (treePrice n N m) := by
  rw [quote_eq]
  exact (min_le_left _ _).trans (hybrid_min hN hm)

lemma work_quote (n N : ℕ) : fallbackChecks n N ≤ quoteWork n N := by
  rw [fallbackChecks,quoteWork]
  split
  · exact Far.attempt_bound _ _
  · exact hybrid_bound _ _

lemma hybrid_zero (h : n ≤ N) : hybridQuote n N = 0 := by
  exact Nat.eq_zero_of_le_zero ((hybrid_le n N).trans (by rw [oldQuote,if_pos (.inl h)]))

lemma fallback_exact (n N : ℕ) : F n N = fallback n N := by
  rw [fallback]
  split
  next h =>
    have hN : N < n := by
      by_contra! he
      simp [useFar,hybrid_zero he] at h
    exact (Far.solve_exact hN).symm
  · exact before_exact _ _

lemma quote_small (hN : N < n) :
    (quoteWork n N = 0 ∨ n < budget (n-N-1)) ∧ quoteWork n N ≤ 2^(7*(n-N-1)) := by
  have h := (quote_min hN (le_refl N)).trans (min_le_left _ _)
  have := complexity (show 0 < n by omega) (n-N-1) (seed n (n-N-1))
  omega

namespace Cover

def fee (n N : ℕ) := if N < 8*mass n then 1 else setup n

def buildCover (n N : ℕ) : Bool :=
  if quoteWork n N = 0 then false else decide (fee n N ≤ quoteWork n N)

def useCover (n N L : ℕ) : Bool :=
  if buildCover n N then decide (charge n N L < quoteWork n N) else false

def fast (n N L : ℕ) :=
  if useCover n N L then scan n N L else fallback n N

def enumerated (n N L : ℕ) :=
  if useCover n N L then charge n N L else fallbackChecks n N

/-- The selected precomputed budget, including a tree bound when that
method is selected. It does not require traversing the tree. -/
def checks (n N L : ℕ) :=
  if useCover n N L then charge n N L else quoteWork n N

lemma enumerated_le (n N L : ℕ) : enumerated n N L ≤ checks n N L := by
  rw [enumerated,checks]
  split
  · exact le_rfl
  · exact work_quote _ _

def paid (n N L : ℕ) :=
  (if buildCover n N then fee n N else 0) + checks n N L

lemma fee_small (n N : ℕ) : fee n N ≤ setup n := by
  rw [fee]
  split
  · have hh : 0 < setup n := by unfold setup factor; positivity
    exact hh
  · exact le_rfl

lemma fee_count (hN : N < n) : (family n N).card ≤ fee n N := by
  rw [fee]
  split
  next hn =>
    let C := Icc 1 N
    have ht : thin n C := by
      intro j _
      exact (card_le_card (high_sub _ _ _ _)).trans_lt (by simpa [C] using hn)
    have he : ∀ l, grow n l C = {C} := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih => simp [grow,children,ht,ih]
    rw [family,show Icc 1 N = C from rfl,he,card_singleton]
  · exact family_count hN

lemma build_iff (n N : ℕ) :
    buildCover n N = true ↔ 0 < quoteWork n N ∧ fee n N ≤ quoteWork n N := by
  rw [buildCover]
  split
  next h => simp [h]
  next h => simp [Nat.pos_of_ne_zero h]

lemma use_iff (n N L : ℕ) :
    useCover n N L = true ↔ buildCover n N = true ∧ charge n N L < quoteWork n N := by
  rw [useCover]
  split <;> simp_all

theorem fast_correct (hN : N < n) {L : ℕ} (hL : L ≤ F n N) : fast n N L = F n N := by
  rw [fast]
  split
  · exact scan_exact hN hL
  · exact (fallback_exact _ _).symm

lemma checks_le (n N L : ℕ) : checks n N L ≤ quoteWork n N := by
  rw [checks]
  split
  next h => exact ((use_iff n N L).mp h).2.le
  · exact le_rfl

theorem paid_le (n N L : ℕ) :
    paid n N L ≤ min (2*quoteWork n N) (setup n + charge n N L) := by
  have h := fee_small n N
  have h1 := checks_le n N L
  rw [paid]
  split
  next ha =>
    have h2 := ((build_iff n N).mp ha).2
    have h3 : checks n N L ≤ charge n N L := by
      by_cases hc : charge n N L < quoteWork n N
      · rw [checks,if_pos ((use_iff _ _ _).mpr ⟨ha,hc⟩)]
      · omega
    omega
  next ha => rw [build_iff] at ha; omega

end Cover

def best (n N : ℕ) := Cover.fast n N (start n N)

theorem best_exact (n N : ℕ) : F n N = best n N := by
  by_cases h : N < n
  · exact (Cover.fast_correct h (start_le h)).symm
  · have he : quoteWork n N = 0 := by rw [quote_eq,hybrid_zero (by omega),Nat.zero_min]
    have h0 : Cover.buildCover n N = false := by simp [Cover.buildCover,he]
    simpa only [best,Cover.fast,Cover.useCover,h0,Bool.false_eq_true,if_false] using fallback_exact n N

end Gap361

namespace Gap361.Probe
open Finset

inductive Plan where
  | done (v : ℕ)
  | ask (i : ℕ) (more : Bool → Plan)

variable {P : ℕ → Bool} {w : ℕ → ℕ} {x y e k d r : ℕ} {t : Plan}

def full (P : ℕ → Bool) : Plan → ℕ × Finset ℕ
  | .done v => (v,∅)
  | .ask i f =>
    let R := full P (f (P i))
    (R.1,insert i R.2)

def fresh (P : ℕ → Bool) : Plan → Prop
  | .done _ => True
  | .ask i f => i ∉ (full P (f (P i))).2 ∧ fresh P (f (P i))

def walk (P : ℕ → Bool) (w : ℕ → ℕ) : Plan → ℕ → Option ℕ × Finset ℕ
  | .done v, _ => (some v,∅)
  | .ask i f, b =>
    if w i ≤ b then
      let R := walk P w (f (P i)) (b-w i)
      (R.1,insert i R.2)
    else (none,∅)

def cost (w : ℕ → ℕ) (J : Finset ℕ) := ∑ j ∈ J, w j

theorem walk_spec (P : ℕ → Bool) (w : ℕ → ℕ) (t : Plan) (b : ℕ) (hf : fresh P t) :
    (walk P w t b).2 ⊆ (full P t).2 ∧ cost w (walk P w t b).2 ≤ b ∧
    (walk P w t b).1 = if cost w (full P t).2 ≤ b then some (full P t).1 else none := by
  induction t generalizing b with
  | done v => simp [walk,full,cost]
  | ask i f ih =>
    rw [fresh] at hf
    obtain ⟨hs,hc,hr⟩ := ih (P i) (b-w i) hf.2
    have hi : i ∉ (walk P w (f (P i)) (b-w i)).2 := fun h => hf.1 (hs h)
    rw [walk,full]
    split
    next h =>
      dsimp only
      refine ⟨insert_subset_insert i hs,?_,?_⟩
      · rw [cost,sum_insert hi]
        unfold cost at hc
        omega
      rw [cost,sum_insert hf.1,hr,cost]
      split_ifs <;> first | rfl | omega
    next h =>
      dsimp only
      rw [cost,cost,sum_insert hf.1,if_neg (by omega)]
      simp

def refinePlan : ℕ → ℕ → Plan
  | 0, x => .done x
  | e+1, x => .ask (x+2^e) (fun b => refinePlan e (if b then x+2^e else x))

def bracket : ℕ → ℕ → Plan
  | 0, e => .done (2^e-1)
  | k+1, e => .ask (2^(e+1)-1) (fun b =>
    if b then bracket k (e+1) else refinePlan e (2^e-1))

def exactAt (P : ℕ → Bool) (d : ℕ) := ∀ i : ℕ, 0 < i → (P i = true ↔ i ≤ d)

theorem refine_spec (hp : exactAt P d) (hx : x ≤ d) (hy : d < x+2^e) :
    let R := full P (refinePlan e x)
    R.1 = d ∧ R.2.card = e ∧ R.2 ⊆ Ioo x (x+2^e) ∧ fresh P (refinePlan e x) := by
  induction e generalizing x with
  | zero =>
    have : x = d := by simp at hy;omega
    simp [refinePlan,full,fresh,this]
  | succ e ih =>
    have h0 : 0 < 2^e := by positivity
    rw [pow_succ] at hy
    let y := if P (x+2^e) then x+2^e else x
    have hs : (y = x+2^e ∧ x+2^e ≤ d) ∨ (y = x ∧ d < x+2^e) := by
      have hh := hp (x+2^e) (by omega)
      unfold y;split
      next h => exact .inl ⟨rfl,hh.mp h⟩
      next h => exact .inr ⟨rfl,lt_of_not_ge (mt hh.mpr h)⟩
    obtain ⟨hh,hc,hu,hf⟩ := ih (x:=y) (by omega) (by omega)
    have he : x+2^e ∉ (full P (refinePlan e y)).2 := by
      intro h
      have := mem_Ioo.mp (hu h)
      omega
    rw [refinePlan,full,fresh]
    dsimp only
    refine ⟨hh,?_,?_,he,hf⟩
    · exact (card_insert_of_notMem he).trans (by rw [hc])
    · rw [pow_succ]
      refine insert_subset (mem_Ioo.mpr (by omega)) ?_
      exact hu.trans (Ioo_subset_Ioo (by omega) (by omega))

theorem bracket_spec (hp : exactAt P d) (hl : 2^e ≤ d+1) (hu : d+1 < 2^(e+k)) :
    let R := full P (bracket k e)
    R.1 = d ∧ R.2.card + e = 2*Nat.log 2 (d+1)+1 ∧
      R.2 ⊆ Ioc (2^e-1) (2*d+1) ∧ fresh P (bracket k e) := by
  induction k generalizing e with
  | zero => rw [add_zero] at hu;omega
  | succ k ih =>
    have he : 0 < 2^e := by positivity
    have hj : 0 < 2^(e+1)-1 := by rw [pow_succ];omega
    have ht : 2^(e+1)-1 ≤ 2*d+1 := by rw [pow_succ];omega
    have hl' : 2^e-1 < 2^(e+1)-1 := by rw [pow_succ];omega
    have hj' := mem_Ioc.mpr ⟨hl',ht⟩
    rw [bracket,full,fresh]
    dsimp only
    have hjd := hp _ hj
    split
    next h =>
      have := hjd.mp h
      rw [show e+(k+1) = e+1+k by omega] at hu
      obtain ⟨hh,hc,hs,hf⟩ := ih (e:=e+1) (by omega) hu
      have h0 : 2^(e+1)-1 ∉ (full P (bracket k (e+1))).2 :=
        fun h' => (lt_irrefl _ (mem_Ioc.mp (hs h')).1)
      refine ⟨hh,?_,insert_subset hj' (hs.trans (Ioc_subset_Ioc hl'.le le_rfl)),h0,hf⟩
      rw [card_insert_of_notMem h0]
      omega
    next h =>
      have := mt hjd.mpr h
      have heq : 2^e-1+2^e = 2^(e+1)-1 := by rw [pow_succ];omega
      have hlog : Nat.log 2 (d+1) = e :=
        Nat.log_eq_of_pow_le_of_lt_pow hl (by omega)
      obtain ⟨hh,hc,hs,hf⟩ := refine_spec (x:=2^e-1) (e:=e) hp (by omega) (by omega)
      rw [heq] at hs
      have h0 : 2^(e+1)-1 ∉ (full P (refinePlan e (2^e-1))).2 :=
        fun h' => (lt_irrefl _ (mem_Ioo.mp (hs h')).2)
      refine ⟨hh,?_,insert_subset hj' (hs.trans ?_),h0,hf⟩
      · rw [card_insert_of_notMem h0]
        omega
      · intro i hi
        have := mem_Ioo.mp hi
        exact mem_Ioc.mpr (by omega)

def schedule (N : ℕ) := bracket (Nat.log 2 (N+1)+1) 0

theorem schedule_spec (hp : exactAt P d) (hd : d ≤ x) :
    let R := full P (schedule x)
    R.1 = d ∧ R.2.card = 2*Nat.log 2 (d+1)+1 ∧ R.2 ⊆ Icc 1 (2*d+1) ∧ fresh P (schedule x) := by
  have h1 : d+1 < 2^(Nat.log 2 (x+1)+1) :=
    lt_of_le_of_lt (Nat.succ_le_succ hd) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  obtain ⟨hh,hc,hs,hf⟩ := bracket_spec (e:=0) (k:=Nat.log 2 (x+1)+1) hp (by simp) (by rwa [zero_add])
  exact ⟨hh,hc,fun i hi => by
    have h := mem_Ioc.mp (hs hi)
    exact mem_Icc.mpr ⟨h.1,h.2⟩,hf⟩

end Gap361.Probe

namespace Gap361.Pack
open Finset

def bits (n N : ℕ) (T : Finset ℕ) : ℕ → ℕ
  | 0 => 1
  | x+1 =>
    let R := bits n N T x
    if x+1 ∈ T ∧ (N < n-(x+1) ∨ n ≤ 2*(x+1) ∨ R.testBit (x+1))
    then R ||| (R <<< (x+1)) else R

lemma bits_iff (n N : ℕ) (T : Finset ℕ) (k j : ℕ) (hk : k ≤ n) (hj : j ≤ n) :
    (bits n N T k).testBit j = true ↔ j ∈ replay n N T k := by
  induction k generalizing j with
  | zero => simp [bits,replay,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k ih =>
    simp only [bits,replay,ih (k+1) (by omega) hk]
    split
    · simp only [mem_update,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,ih j (by omega) hj,ih (j-(k+1)) (by omega) (by omega)]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨h,he⟩
        exact ⟨⟨_,he,by omega⟩,hj⟩
      · rintro ⟨⟨z,hz,he⟩,_⟩
        exact ⟨by omega,by rwa [show j-(k+1)=z by omega]⟩
    · exact ih _ (by omega) hj

def check (n N : ℕ) (S : Finset ℕ) := !(bits n N S (min N (n/2))).testBit n

theorem check_eq (n N : ℕ) (S : Finset ℕ) : check n N S = accepts n N S := by
  simp [check,accepts,← bits_iff n N S (min N (n/2)) n (by omega) le_rfl]

end Gap361.Pack

namespace Gap361.Pack
open Finset
variable {n N k x y : ℕ} {S U T V : Finset ℕ}

lemma down (h : V ⊆ Icc 1 (min N (n/2))) (he : accepts n N V = true) (hs : T ⊆ V) :
    accepts n N T = true := by
  obtain ⟨A,ha,hg,hv⟩ := (accepts_iff h).mp he
  exact (accepts_iff (hs.trans h)).mpr ⟨A,ha,hg,hs.trans hv⟩

def clash (n N : ℕ) (S : Finset ℕ) (x y : ℕ) := !(check n N (insert x (insert y S)))

def fill (n N : ℕ) (S : Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ
  | [], C => C
  | x::xs, C =>
    fill n N S xs (if ∀ y ∈ C, clash n N S x y = true then insert x C else C)

def free (n N : ℕ) (S U : Finset ℕ) :=
  U.filter fun x => n-x ≤ N ∧ 2*x < n ∧ (bits n N S (min N (n/2))).testBit x = false

def batch (n N : ℕ) (S U : Finset ℕ) :=
  let Y := free n N S U
  if hy : Y.Nonempty then fill n N S (U.sort (· ≤ ·)) {Y.max' hy}
  else if hu : U.Nonempty then fill n N S (U.sort (· ≤ ·)).reverse {U.min' hu}
  else ∅

def peel (n N : ℕ) (S : Finset ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, U => U
  | k+1, U => peel n N S k (U \ batch n N S U)

lemma fill_one (h : S ∪ T ⊆ Icc 1 (min N (n/2))) (he : accepts n N (S ∪ T) = true)
    (l : List ℕ) (C : Finset ℕ) (hc : (C ∩ T).card ≤ 1) :
    (fill n N S l C ∩ T).card ≤ 1 := by
  induction l generalizing C with
  | nil => exact hc
  | cons x xs ih =>
    rw [fill]
    apply ih
    split
    next ha =>
      by_cases hx : x ∈ T
      · apply card_le_one.mpr
        have hm : ∀ z ∈ insert x C ∩ T, z = x := by
          intro z hz
          obtain ⟨hc',ht⟩ := mem_inter.mp hz
          refine (mem_insert.mp hc').resolve_right fun hz' => ?_
          have hh := down h he (insert_subset (mem_union_right _ hx)
            (insert_subset (mem_union_right _ ht) (subset_union_left (s₁:=S) (s₂:=T))))
          have := ha z hz'
          simp [clash,check_eq,hh] at this
        exact fun a ha b hb => (hm a ha).trans (hm b hb).symm
      · exact (card_le_card (show insert x C ∩ T ⊆ C ∩ T by
          intro z hz
          obtain ⟨h1,h2⟩ := mem_inter.mp hz
          exact mem_inter.mpr ⟨(mem_insert.mp h1).resolve_left (by rintro rfl;contradiction),h2⟩)).trans hc
    exact hc

lemma batch_one (h : S ∪ T ⊆ Icc 1 (min N (n/2))) (he : accepts n N (S ∪ T) = true)
    (U : Finset ℕ) : (batch n N S U ∩ T).card ≤ 1 := by
  simp only [batch]
  split_ifs
  · exact fill_one h he _ _ ((card_le_card inter_subset_left).trans (card_singleton _).le)
  · exact fill_one h he _ _ ((card_le_card inter_subset_left).trans (card_singleton _).le)
  · simp

lemma peel_sub (n N : ℕ) (S : Finset ℕ) (k : ℕ) (U : Finset ℕ) :
    peel n N S k U ⊆ U := by
  induction k generalizing U with
  | zero => exact Subset.rfl
  | succ k ih => exact (ih _).trans sdiff_subset

lemma peel_count (h : S ∪ T ⊆ Icc 1 (min N (n/2))) (he : accepts n N (S ∪ T) = true)
    (k : ℕ) (U : Finset ℕ) : (T ∩ U).card ≤ (T ∩ peel n N S k U).card + k := by
  induction k generalizing U with
  | zero => simp [peel]
  | succ k ih =>
    let B := batch n N S U
    have hm : T ∩ U ⊆ (T ∩ (U \ B)) ∪ (B ∩ T) := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      by_cases hb : x ∈ B
      · exact mem_union_right _ (mem_inter.mpr ⟨hb,h1⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨h1,mem_sdiff.mpr ⟨h2,hb⟩⟩)
    have ha : (B ∩ T).card ≤ 1 := batch_one h he U
    exact (card_le_card hm).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (ih _) ha).trans_eq (Nat.add_assoc _ _ _)))

end Gap361.Pack

namespace Gap361.Pack
open Finset
variable {n N k x y : ℕ} {S U T V P : Finset ℕ}

def live (n N : ℕ) (S U : Finset ℕ) :=
  U.filter fun x => check n N (insert x S) = true

def nextSet (V P : Finset ℕ) (x : ℕ) :=
  V.filter fun y => y ∈ P → y < x

def route (V P : Finset ℕ) (k : ℕ) :=
  P.filter fun x => k ≤ (nextSet V P x).card

lemma carry (h : S ∪ U ⊆ Icc 1 (min N (n/2))) (ht : T ⊆ U)
    (he : accepts n N (S ∪ T) = true) (hk : T.card = k+1) :
    let V := live n N S U
    let P := peel n N S k V
    ∃ x ∈ route V P k, ∃ Q ⊆ nextSet V P x, Q.card = k ∧ insert x S ∪ Q = S ∪ T := by
  intro V P
  have hb := (union_subset_union (Subset.refl S) ht).trans h
  have hv : T ⊆ V := by
    intro y hy
    exact mem_filter.mpr ⟨ht hy,(check_eq _ _ _).trans (down hb he
      (insert_subset (mem_union_right _ hy) subset_union_left))⟩
  have hd : (T ∩ P).Nonempty := by
    have hd' : (T ∩ V).card ≤ (T ∩ P).card + k := peel_count hb he k V
    rw [inter_eq_left.mpr hv] at hd'
    exact card_pos.mp (by omega)
  let x := (T ∩ P).max' hd
  obtain ⟨hx,hp⟩ : x ∈ T ∧ x ∈ P := mem_inter.mp (max'_mem _ hd)
  have hm : T.erase x ⊆ nextSet V P x := by
    intro y hy
    obtain ⟨hne,hty⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨hv hty,fun hpy => lt_of_le_of_ne
      (le_max' _ y (mem_inter.mpr ⟨hty,hpy⟩)) hne⟩
  have hq : (T.erase x).card = k := by rw [card_erase_of_mem hx,hk];omega
  refine ⟨x,mem_filter.mpr ⟨hp,hq.symm.le.trans (card_le_card hm)⟩,_,hm,hq,?_⟩
  rw [insert_union,← union_insert,insert_erase hx]

lemma next_sub (V P : Finset ℕ) (x : ℕ) : nextSet V P x ⊆ V := filter_subset _ _

lemma next_fresh (hx : x ∈ P) (V : Finset ℕ) : x ∉ nextSet V P x :=
  fun he => lt_irrefl _ ((mem_filter.mp he).2 hx)

def join (a : Σ _ : ℕ, Finset ℕ) := insert a.1 a.2

theorem route_sum (hp : P ⊆ V) (k : ℕ) :
    ∑ x ∈ route V P k, (nextSet V P x).card.choose k ≤ V.card.choose (k+1) := by
  let G := (route V P k).sigma fun x => picks k (nextSet V P x)
  have hm : Set.MapsTo join ↑G ↑(picks (k+1) V) := by
    rintro ⟨x,Q⟩ hx
    obtain ⟨he,hq⟩ := mem_sigma.mp hx
    have ha := (mem_filter.mp he).1
    have hb := mem_picks.mp hq
    exact mem_picks.mpr ⟨insert_subset (hp ha) (hb.1.trans (next_sub V P x)),
      (card_insert_of_notMem (fun ht => next_fresh ha V (hb.1 ht))).trans (by rw [hb.2])⟩
  have hi : Set.InjOn join ↑G := by
    rintro ⟨x,Q⟩ hx ⟨y,R⟩ hy h
    obtain ⟨he,hq⟩ := mem_sigma.mp hx
    obtain ⟨hf,hr⟩ := mem_sigma.mp hy
    have ha := (mem_filter.mp he).1
    have hb := (mem_filter.mp hf).1
    have hc := (mem_picks.mp hq).1
    have hd := (mem_picks.mp hr).1
    change insert x Q = insert y R at h
    have heq : x = y := by
      by_contra hne
      have hxy := (mem_filter.mp (hd ((mem_insert.mp
        (h ▸ mem_insert_self x Q : x ∈ insert y R)).resolve_left hne))).2 ha
      have hyx := (mem_filter.mp (hc ((mem_insert.mp
        (h.symm ▸ mem_insert_self y R : y ∈ insert x Q)).resolve_left (Ne.symm hne)))).2 hb
      exact (lt_asymm hxy hyx)
    subst y
    have h1 := congrArg (fun Z : Finset ℕ => Z.erase x) h
    have hh : Q = R := by
      simpa only [erase_insert (fun hh => next_fresh ha V (hc hh)),
        erase_insert (fun hh => next_fresh ha V (hd hh))] using h1
    rw [hh]
  simpa only [G,card_sigma,picks_eq,card_powersetCard] using card_le_card_of_injOn join hm hi

end Gap361.Pack

namespace Gap361.Pack
open Finset
variable {n N k x y : ℕ} {S U T V P : Finset ℕ}

def easy (n N k : ℕ) (S U : Finset ℕ) : Bool :=
  let Y := free n N S U
  decide (k ≤ Y.card) && check n N (S ∪ Y)

def seek (n N : ℕ) : ℕ → Finset ℕ → Finset ℕ → Bool
  | 0, S, _ => check n N S
  | k+1, S, U =>
    if U.card ≤ k then false else if easy n N (k+1) S U then true else
    let V := live n N S U
    let P := peel n N S k V
    decide (∃ x ∈ route V P k, seek n N k (insert x S) (nextSet V P x) = true)

theorem seek_iff (n N k : ℕ) (S U : Finset ℕ) (h : S ∪ U ⊆ Icc 1 (min N (n/2))) :
    seek n N k S U = true ↔ ∃ T ⊆ U, T.card = k ∧ accepts n N (S ∪ T) = true := by
  induction k generalizing S U with
  | zero => simp [seek,check_eq]
  | succ k ih =>
    rw [seek]
    split
    next hk =>
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨T,ht,he,_⟩
      have := card_le_card ht
      omega
    split
    next he =>
      obtain ⟨hk,ha⟩ := Bool.and_eq_true_iff.mp he
      rw [check_eq] at ha
      obtain ⟨T,ht,hk'⟩ := exists_subset_card_eq (of_decide_eq_true hk)
      have hf : free n N S U ⊆ U := filter_subset _ _
      exact iff_of_true rfl ⟨T,ht.trans hf,hk',down
        ((union_subset_union (Subset.refl S) hf).trans h) ha
        (union_subset_union (Subset.refl S) ht)⟩
    rw [decide_eq_true_eq]
    let V := live n N S U
    let P := peel n N S k V
    have hv : V ⊆ U := filter_subset _ _
    have hp : P ⊆ V := peel_sub _ _ _ _ _
    have hb : ∀ x ∈ route V P k, insert x S ∪ nextSet V P x ⊆ Icc 1 (min N (n/2)) := by
      intro x hx
      exact (union_subset (insert_subset (mem_union_right _ (hv (hp (mem_filter.mp hx).1)))
        subset_union_left) (((next_sub V P x).trans hv).trans subset_union_right)).trans h
    constructor
    · rintro ⟨x,hx,ha⟩
      obtain ⟨Q,hq,hc,ht⟩ := (ih _ _ (hb x hx)).mp ha
      have ha' : x ∈ P := (mem_filter.mp hx).1
      refine ⟨insert x Q,insert_subset (hv (hp ha')) (hq.trans ((next_sub V P x).trans hv)),
        (card_insert_of_notMem (fun hq' => next_fresh ha' V (hq hq'))).trans (by rw [hc]),?_⟩
      rwa [union_insert,← insert_union]
    · rintro ⟨T,ht,hk,he⟩
      obtain ⟨x,hx,Q,hq,hc,hh⟩ := carry h ht he hk
      exact ⟨x,hx,(ih _ _ (hb x hx)).mpr ⟨Q,hq,hc,by rw [hh];exact he⟩⟩

/-- Full tree size, including every alternative, even after success. -/
def nodes (n N : ℕ) : ℕ → Finset ℕ → Finset ℕ → ℕ
  | 0, _, _ => 1
  | k+1, S, U =>
    if U.card ≤ k then 0 else if easy n N (k+1) S U then 1 else
    let V := live n N S U
    let P := peel n N S k V
    1 + ∑ x ∈ route V P k, nodes n N k (insert x S) (nextSet V P x)

theorem count (n N k : ℕ) (S U : Finset ℕ) :
    nodes n N k S U ≤ (k+1)*U.card.choose k := by
  induction k generalizing S U with
  | zero => simp [nodes]
  | succ k ih =>
    rw [nodes]
    split
    · exact Nat.zero_le _
    next hk =>
      have hc : 1 ≤ U.card.choose (k+1) := Nat.choose_pos (by omega)
      rw [Nat.succ_mul]
      split
      · omega
      let V := live n N S U
      let P := peel n N S k V
      have hv : V ⊆ U := filter_subset _ _
      have hh := (route_sum (show P ⊆ V from peel_sub _ _ _ _ _) k).trans
        (Nat.choose_le_choose _ (card_le_card hv))
      rw [Nat.add_comm]
      apply Nat.add_le_add _ hc
      apply le_trans _ (Nat.mul_le_mul_left (k+1) hh)
      rw [Finset.mul_sum]
      exact sum_le_sum fun i _ => ih _ _

end Gap361.Pack

namespace Gap361.Probe
open Finset Cover
variable {n N L m j b u : ℕ} {C S W : Finset ℕ}

def row (n b u : ℕ) :=
  ∑ a ∈ Icc u (radius n b), coeff (min b (n-b-1)) a * coeff (n/2-b) (a-u)

def wordList (n b u : ℕ) :=
  (Icc u (radius n b)).sigma (fun a => picks a (initial n b) ×ˢ picks (a-u) (middle n b))

lemma row_count (n b u : ℕ) : (wordList n b u).card = row n b u := by
  simp [wordList,card_sigma,picks_eq,initial,middle,row,coeff_eq]

def tax (n L m : ℕ) (C : Finset ℕ) :=
  let h := (C.image (label n)).card
  if mark n L C < m ∧ m ≤ h then coeff h (h-m) else 0

def amount (n N L m : ℕ) := ∑ C ∈ family n N, tax n L m C

def screen (n N L m : ℕ) : Bool :=
  decide (∃ C ∈ family n N, m ≤ mark n L C ∨
    Pack.seek n N m ∅ (C.image (label n)) = true)

lemma search_in (h : C ⊆ Icc 1 (min N (n/2))) :
    Pack.seek n N m ∅ C = true ↔ ∃ T ⊆ C, T.card = m ∧ accepts n N T = true := by
  simpa using Pack.seek_iff n N m ∅ C (by simpa)

theorem screen_iff (hN : N < n) (hL : L ≤ F n N) :
    screen n N L m = true ↔ m ≤ F n N := by
  rw [screen,decide_eq_true_eq]
  constructor
  · rintro ⟨C,hC,h|h⟩
    · exact h.trans (mark_le hN hL (family_sparse hN hC).1)
    have hb := labels_bound hN (family_sparse hN hC).1
    obtain ⟨T,ht,hm,ha⟩ := (search_in hb).mp h
    exact hm.symm.le.trans (accepts_le (ht.trans hb) ha)
  intro h
  obtain ⟨S,hs,hg,he⟩ := attained (by omega : 0 < n) N
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (h.trans_eq he.symm)
  obtain ⟨C,hC,hS⟩ := family_covers hN hs hg
  refine ⟨C,hC,Or.inr ((search_in (labels_bound hN (family_sparse hN hC).1)).mpr
    ⟨T.image (label n),image_mono _ (ht.trans hS),
      (labels_card hN (ht.trans hs) (mono_good hg ht)).trans hc,
      (accepts_iff (labels_bound hN (ht.trans hs))).mpr
        ⟨T,ht.trans hs,mono_good hg ht,Subset.rfl⟩⟩)⟩

def slots (n N : ℕ) := Icc 1 (min N (n/2))

lemma whole_iff (hN : N < n) : Pack.seek n N m ∅ (slots n N) = true ↔ m ≤ F n N := by
  rw [search_in (Subset.refl (slots n N))]
  constructor
  · rintro ⟨T,ht,hm,ha⟩
    exact hm.symm.le.trans (accepts_le ht ha)
  intro h
  obtain ⟨T,ht,ha,hc⟩ := labels_opt (by omega : 0 < n) hN
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq (h.trans_eq hc.symm)
  exact ⟨U,hu.trans ht,he,Pack.down ht ha hu⟩

def excess (n N : ℕ) := F n N - start n N

lemma word_iff (hN : N < n) (hj : 0 < j) :
    passes n (n-N-1) (offset n N+j) = true ↔ j ≤ excess n N := by
  obtain ⟨hs,he⟩ := offset_spec hN
  rw [pass_level (by omega) (by omega),← add_assoc,he,show n-(n-N-1)-1 = N by omega,excess]
  omega

def takeCover (n N j : ℕ) : Bool :=
  if buildCover n N then decide (amount n N (start n N) (start n N+j) <
    row n (n-N-1) (offset n N+j)) else false

def test (n N j : ℕ) : Bool :=
  if takeCover n N j then screen n N (start n N) (start n N+j)
  else if coeff (min N (n/2)) (start n N+j) ≤ row n (n-N-1) (offset n N+j) then
    Pack.seek n N (start n N+j) ∅ (slots n N)
  else passes n (n-N-1) (offset n N+j)

def rate (n N j : ℕ) : ℕ :=
  if buildCover n N then min (row n (n-N-1) (offset n N+j))
    (amount n N (start n N) (start n N+j))
  else row n (n-N-1) (offset n N+j)

lemma rate_eq (n N j : ℕ) : rate n N j =
    if takeCover n N j then amount n N (start n N) (start n N+j)
    else row n (n-N-1) (offset n N+j) := by
  rw [rate,takeCover]
  split
  · simp only [decide_eq_true_eq];split <;> omega
  · simp

theorem test_exact (hN : N < n) : exactAt (test n N) (excess n N) := by
  intro j hj
  rw [test]
  split
  · rw [screen_iff hN (start_le hN),excess]
    omega
  split
  · rw [whole_iff hN,excess]
    omega
  exact word_iff hN hj

/-- Tree cost over all containers, or over the full label space.
If the earlier radius bound wins, charge one per old word. -/
def screenNodes (n N L m : ℕ) :=
  ∑ C ∈ family n N,
    if m ≤ mark n L C then 0 else Pack.nodes n N m ∅ (C.image (label n))

def tests (n N j : ℕ) :=
  if takeCover n N j then screenNodes n N (start n N) (start n N+j)
  else if coeff (min N (n/2)) (start n N+j) ≤ row n (n-N-1) (offset n N+j) then
    Pack.nodes n N (start n N+j) ∅ (slots n N)
  else row n (n-N-1) (offset n N+j)

theorem tests_le (n N j : ℕ) : tests n N j ≤ (start n N+j+1)*rate n N j := by
  rw [tests,rate_eq]
  split
  · rw [screenNodes,amount,Finset.mul_sum]
    apply sum_le_sum
    intro C _
    split
    · exact Nat.zero_le _
    next ha =>
      have hh := Pack.count n N (start n N+j) ∅ (C.image (label n))
      apply hh.trans
      apply Nat.mul_le_mul_left
      simp only [tax]
      split
      next h => rw [coeff_eq,Nat.choose_symm h.2]
      next h => rw [Nat.choose_eq_zero_of_lt (by omega)]
  split
  next he =>
    have hh := Pack.count n N (start n N+j) ∅ (slots n N)
    simp only [slots,Nat.card_Icc,Nat.add_sub_cancel] at hh
    rw [coeff_eq] at he
    exact hh.trans (Nat.mul_le_mul_left _ he)
  rw [Nat.succ_mul]
  omega

lemma excess_le (hN : N < n) : excess n N ≤ N := by
  obtain ⟨S,hs,_,he⟩ := attained (by omega : 0 < n) N
  have h := card_le_card hs
  rw [Nat.card_Icc] at h
  unfold excess
  omega
end Gap361.Probe

namespace Gap361.Probe
open Finset Cover
variable {n N L b : ℕ} {J : Finset ℕ}

lemma row_total (n b L : ℕ) (hJ : ∀ j ∈ J, 0 < j) :
    ∑ j ∈ J, row n b (L+j) ≤ wordPrice n b L := by
  let T := J.filter (fun j => L+j ≤ radius n b)
  let g := fun j => L+j
  have hinj : Set.InjOn g ↑T := by intro i _ j _ h;unfold g at h;omega
  have hs : T.image g ⊆ Ioc L (radius n b) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right (hJ j h1),h2⟩
  have he : ∑ j ∈ J, row n b (L+j) = ∑ u ∈ T.image g, row n b u := by
    rw [sum_image hinj]
    apply Eq.symm
    apply sum_subset (filter_subset _ _)
    intro i hi ht
    have h : radius n b < L+i := lt_of_not_ge fun ha => ht (mem_filter.mpr ⟨hi,ha⟩)
    simp [row,g,Icc_eq_empty_of_lt h]
  rw [he]
  exact sum_le_sum_of_subset hs

lemma one_tax (n L : ℕ) (C : Finset ℕ) (J : Finset ℕ) :
    ∑ j ∈ J, tax n L (L+j) C ≤ maskPrice n L C := by
  let h := (C.image (label n)).card
  let T := J.filter fun i => mark n L C < L+i ∧ L+i ≤ h
  let g := fun i => h-(L+i)
  have hinj : Set.InjOn g ↑T := by
    intro i hi j hj h'
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    unfold g at h'
    omega
  have he : ∑ j ∈ J, tax n L (L+j) C = ∑ u ∈ T.image g, coeff h u := by
    rw [sum_image hinj]
    unfold T
    rw [sum_filter]
    rfl
  rw [he,maskPrice]
  split
  next hh =>
    apply sum_le_sum_of_subset
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have h1 := (mem_filter.mp hi).2
    change h-(L+i) ∈ range (h-(mark n L C+1)+1)
    rw [mem_range]
    omega
  next hh =>
    have ht : T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have h1 := (mem_filter.mp hi).2
      unfold h at h1
      omega
    simp [ht]

lemma cost_rows (n N : ℕ) (hJ : ∀ j ∈ J, 0 < j) :
    cost (rate n N) J ≤ wordPrice n (n-N-1) (offset n N) := by
  apply le_trans _ (row_total _ _ _ hJ)
  apply sum_le_sum
  intro j _
  rw [rate];split <;> omega

lemma cost_masks (J : Finset ℕ) (h : buildCover n N = true) :
    cost (rate n N) J ≤ charge n N (start n N) := by
  have hb : cost (rate n N) J ≤ ∑ j ∈ J, amount n N (start n N) (start n N+j) := by
    apply sum_le_sum
    intro j _
    rw [rate,if_pos h]
    exact min_le_right _ _
  apply hb.trans
  unfold amount
  rw [sum_comm]
  exact sum_le_sum fun C _ => one_tax _ _ _ _

end Gap361.Probe

namespace Gap361.Probe
open Finset Cover
variable {n N : ℕ}

/-- A polynomial calculation of the previous single-level quote. -/
def comparator (n N : ℕ) :=
  let h := min N (n/2)
  let r := parts n (N/2)
  let j := (N-N/2)/r
  let z := ((Icc 1 h).filter fun x => n-x ∉ (Ioc (n/2) N).erase n).card
  min (∑ i ∈ range (z+1), coeff h i) (2^(N/2) * ((2^r-1)^j * 2^(N-N/2-j*r)))

def baseline (n N : ℕ) := checks n N (start n N)

def insured (n N : ℕ) : Bool :=
  if useCover n N (start n N) then true
  else decide (wordPrice n (n-N-1) (offset n N) ≤ baseline n N)

def credit (n N : ℕ) :=
  if insured n N then baseline n N else min (baseline n N) (comparator n N - baseline n N)

def path (n N : ℕ) := (full (test n N) (schedule N)).2
def tariff (n N : ℕ) := cost (rate n N) (path n N)

def tryLevels (n N : ℕ) :=
  if settled n N then (some 0, (∅ : Finset ℕ))
  else walk (test n N) (rate n N) (schedule N) (credit n N)

def solve (n N : ℕ) :=
  match (tryLevels n N).1 with
  | some x => start n N + x
  | none => best n N

def calls (n N : ℕ) := (tryLevels n N).2.card
def volume (n N : ℕ) :=
  cost (rate n N) (tryLevels n N).2 + if (tryLevels n N).1 = none then baseline n N else 0

lemma path_spec (hN : N < n) :
    (path n N).card = 2*Nat.log 2 (excess n N+1)+1 ∧
      path n N ⊆ Icc 1 (2*excess n N+1) := by
  obtain ⟨_,hc,hi,_⟩ := schedule_spec (test_exact hN) (excess_le hN)
  exact ⟨hc,hi⟩

theorem probe_spec (hN : N < n) :
    (tryLevels n N).2 ⊆ path n N ∧ cost (rate n N) (tryLevels n N).2 ≤ credit n N ∧
    (tryLevels n N).1 =
      if settled n N ∨ tariff n N ≤ credit n N then some (excess n N) else none := by
  rw [tryLevels]
  split
  next h => simp [h,excess,start_exact h,cost]
  next h =>
    obtain ⟨hh,_,_,hf⟩ := schedule_spec (test_exact hN) (excess_le hN)
    obtain ⟨hs,hc,he⟩ := walk_spec _ (rate n N) _ (credit n N) hf
    rw [hh] at he
    simp only [or_iff_right h]
    exact ⟨hs,hc,he⟩

theorem solve_exact (n N : ℕ) : F n N = solve n N := by
  rw [solve]
  split
  next x h =>
    by_cases hs : settled n N = true
    · have he : x = 0 := by simpa [tryLevels,hs,eq_comm] using h
      rw [he,add_zero,start_exact hs]
    have hN := (remaining (not_settled hs)).1
    rw [(probe_spec hN).2.2] at h
    split at h
    · have := Option.some.inj h
      unfold excess at this
      have := start_le hN
      omega
    · contradiction
  · exact best_exact n N

theorem calls_bound (hN : N < n) :
    calls n N ≤ 2*Nat.log 2 (excess n N+1)+1 := by
  rw [← (path_spec hN).1]
  exact card_le_card (probe_spec hN).1

theorem no_retry (hN : N < n) (hi : insured n N = true) :
    (tryLevels n N).1 = some (excess n N) := by
  rw [(probe_spec hN).2.2,credit,if_pos hi]
  apply if_pos
  right
  rw [insured] at hi
  split at hi
  next hu =>
    rw [baseline,checks,if_pos hu]
    exact cost_masks _ ((use_iff _ _ _).mp hu).1
  next =>
    have hh : ∀ j ∈ path n N, 0 < j := fun j hj => (mem_Icc.mp ((path_spec hN).2 hj)).1
    exact (cost_rows _ _ hh).trans (of_decide_eq_true hi)

lemma credit_le (n N : ℕ) : credit n N ≤ baseline n N := by rw [credit];split <;> omega

lemma full_credit (h : 2*baseline n N ≤ comparator n N) : credit n N = baseline n N := by
  rw [credit];split <;> omega

theorem cost_bounds (hN : N < n) (h : baseline n N ≤ comparator n N) :
    volume n N ≤ 2*baseline n N ∧ volume n N ≤ comparator n N := by
  have h1 := (probe_spec hN).2.1
  have h2 := credit_le n N
  rw [volume]
  split
  next he =>
    have hi : ¬insured n N = true := by
      intro hi
      rw [no_retry hN hi] at he
      contradiction
    rw [credit,if_neg hi] at h1
    omega
  · omega

theorem active_bound (hN : N < n) (h : 2*baseline n N ≤ comparator n N) :
    volume n N ≤ 2 * min (baseline n N) (tariff n N) := by
  obtain ⟨hs,hv,he⟩ := probe_spec hN
  rw [full_credit h] at hv he
  have hc : cost (rate n N) (tryLevels n N).2 ≤ tariff n N := sum_le_sum_of_subset hs
  rw [volume]
  split
  next h0 => rw [he] at h0;split at h0 <;> first | contradiction | omega
  · omega

end Gap361.Probe
/-
Arithmetic removal. Adapted from the Erdős 361 team's DiscreteBridge.lean,
Lemmas 1 to 5, revision 5b5bfaf57d3d5776b5a2466ebcf630b7050a56e2.
Only the transfer of the asymptotic cost estimate needs this section.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Topology
namespace Gap361.Removal

section Graph

/-- Lemma 1 (M): equitable regularity with a size bound independent of the graph.
This is Mathlib's `szemeredi_regularity`, so it is proved. -/
theorem lemma1_regularity {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    ∃ T : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], l ≤ Fintype.card α →
      ∃ P : Finpartition (Finset.univ : Finset α), P.IsEquipartition ∧
        l ≤ P.parts.card ∧ P.parts.card ≤ T ∧ P.IsUniform G ε :=
  ⟨SzemerediRegularity.bound ε l, fun _ _ _ G _ hl => szemeredi_regularity G hε hl⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Lemma 2A (E): few vertices of `U` have low degree into a large `Y ⊆ V`. -/
theorem lemma2A_few_low_degree (G : SimpleGraph α) [DecidableRel G.Adj]
    {U V Y : Finset α} {β : ℝ} (hβ : 0 < β) (hU : U.Nonempty)
    (hreg : G.IsUniform β U V) (hY : Y ⊆ V) (hYsz : (V.card : ℝ) * β ≤ Y.card) :
    (((U.filter fun x =>
        ((Y.filter (G.Adj x)).card : ℝ) < ((G.edgeDensity U V : ℝ) - β) * Y.card).card : ℕ)
        : ℝ) < β * U.card := by
  classical
  set X := U.filter fun x =>
    ((Y.filter (G.Adj x)).card : ℝ) < ((G.edgeDensity U V : ℝ) - β) * Y.card with hX
  by_contra hcon
  push Not at hcon
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le (by positivity) hcon
  have hXne : X.Nonempty := Finset.card_pos.1 (by exact_mod_cast hXpos)
  have hYne : Y.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Y with h | h
    · exfalso
      obtain ⟨x, hx⟩ := hXne
      have := (Finset.mem_filter.1 hx).2
      simp [h] at this
    · exact h
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  have hcountN : (G.interedges X Y).card = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
    rw [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  have hcount : ((G.interedges X Y).card : ℝ) = ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ) := by
    rw [hcountN, Nat.cast_sum]
  have hlt : ((G.interedges X Y).card : ℝ) <
      X.card * (((G.edgeDensity U V : ℝ) - β) * Y.card) := by
    rw [hcount]
    calc ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)
        < ∑ _x ∈ X, (((G.edgeDensity U V : ℝ) - β) * Y.card) :=
          Finset.sum_lt_sum_of_nonempty hXne fun x hx => (Finset.mem_filter.1 hx).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hdens : (G.edgeDensity X Y : ℝ) < (G.edgeDensity U V : ℝ) - β := by
    rw [SimpleGraph.edgeDensity_def]; push_cast
    rw [div_lt_iff₀ (by positivity)]
    calc _ < _ := hlt
      _ = _ := by ring
  have hu := hreg (Finset.filter_subset _ _) hY (by linarith [hcon] : (U.card : ℝ) * β ≤ X.card)
    hYsz
  rw [abs_lt] at hu
  linarith [hu.1]

omit [Fintype α] [DecidableEq α] in
/-- Lemma 2B (E): restriction of a uniform pair to large subsets. -/
theorem lemma2B_restrict (G : SimpleGraph α) [DecidableRel G.Adj]
    {U V U' V' : Finset α} {γ β s : ℝ} (hreg : G.IsUniform γ U V)
    (hU' : U' ⊆ U) (hV' : V' ⊆ V)
    (hUs : (U.card : ℝ) * s ≤ U'.card) (hVs : (V.card : ℝ) * s ≤ V'.card)
    (hγβs : γ ≤ β * s) (h2γ : 2 * γ ≤ β) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    G.IsUniform β U' V' ∧
      |(G.edgeDensity U' V' : ℝ) - (G.edgeDensity U V : ℝ)| < γ := by
  have hγ : ∀ (W W' X : Finset α), (W.card : ℝ) * s ≤ W'.card → (W'.card : ℝ) * β ≤ X.card →
      (W.card : ℝ) * γ ≤ X.card := by
    intro W W' X hW hX
    have h0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    calc (W.card : ℝ) * γ ≤ W.card * (β * s) := mul_le_mul_of_nonneg_left hγβs h0
      _ = β * (W.card * s) := by ring
      _ ≤ β * W'.card := mul_le_mul_of_nonneg_left hW hβ.le
      _ = W'.card * β := by ring
      _ ≤ X.card := hX
  have hself : ∀ W : Finset α, (W.card : ℝ) * β ≤ W.card := fun W =>
    mul_le_of_le_one_right (Nat.cast_nonneg _) hβ1
  have hd := hreg hU' hV' (hγ U U' U' hUs (hself U')) (hγ V V' V' hVs (hself V'))
  refine ⟨fun X hX Y hY hXs hYs => ?_, hd⟩
  have h := hreg (hX.trans hU') (hY.trans hV') (hγ U U' X hUs hXs) (hγ V V' Y hVs hYs)
  have h3 := abs_sub_le (G.edgeDensity X Y : ℝ) (G.edgeDensity U V : ℝ) (G.edgeDensity U' V' : ℝ)
  rw [abs_sub_comm (G.edgeDensity U V : ℝ)] at h3
  linarith

/-- Canonical `k`-cycles through the parts `W 0, …, W (k-1)` (cyclically). -/
def canonCycles {k : ℕ} (G : SimpleGraph α) (W : Fin k → Finset α) :
    Finset (Fin k → α) := by
  classical
  exact (Fintype.piFinset W).filter fun x => ∀ i, G.Adj (x i) (x (finRotate k i))

theorem mem_canonCycles {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (G : SimpleGraph α) (W : Fin k → Finset α) (x : Fin k → α) :
    x ∈ canonCycles G W ↔ (∀ i, x i ∈ W i) ∧ ∀ i, G.Adj (x i) (x (finRotate k i)) := by
  classical
  unfold canonCycles
  rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem canonCycles_mono {k : ℕ} (G : SimpleGraph α) {W V : Fin k → Finset α}
    (h : ∀ i, W i ⊆ V i) : canonCycles G W ⊆ canonCycles G V := by
  intro x hx
  rw [mem_canonCycles] at hx ⊢
  exact ⟨fun i => h i (hx.1 i), hx.2⟩

/-- Paths `x 0 ∈ Y, x 1, …, x r ∈ Z` with `x t ∈ U t` and consecutive vertices adjacent. -/
def pathSet (G : SimpleGraph α) (U : ℕ → Finset α) (r : ℕ) (Y Z : Finset α) :
    Finset (Fin (r + 1) → α) := by
  classical
  exact (Fintype.piFinset fun t : Fin (r + 1) => U t.val).filter fun x =>
    x 0 ∈ Y ∧ x (Fin.last r) ∈ Z ∧ ∀ t : Fin r, G.Adj (x t.castSucc) (x t.succ)

omit [Fintype α] in
theorem mem_pathSet (G : SimpleGraph α) (U : ℕ → Finset α) (r : ℕ) (Y Z : Finset α)
    (x : Fin (r + 1) → α) :
    x ∈ pathSet G U r Y Z ↔ (∀ t : Fin (r + 1), x t ∈ U t.val) ∧
      (x 0 ∈ Y ∧ x (Fin.last r) ∈ Z ∧ ∀ t : Fin r, G.Adj (x t.castSucc) (x t.succ)) := by
  classical
  unfold pathSet
  rw [Finset.mem_filter, Fintype.mem_piFinset]

/-- Non-dependent `Fin.cons`. -/
def consF {n : ℕ} (x : α) (tl : Fin n → α) : Fin (n + 1) → α := Fin.cons x tl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem consF_zero {n : ℕ} (x : α) (tl : Fin n → α) : consF x tl 0 = x := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] theorem consF_succ {n : ℕ} (x : α) (tl : Fin n → α) (i : Fin n) :
    consF x tl i.succ = tl i := rfl

omit [Fintype α] [DecidableEq α] in
theorem consF_injective {n : ℕ} (x : α) : Function.Injective (consF (n := n) x) := by
  intro tl tl' h
  funext i
  have := congrFun h i.succ
  simpa using this

/-- Low-degree vertices of `U` towards `V` (the exceptional set of Lemma 2A). -/
def lowDeg (G : SimpleGraph α) [DecidableRel G.Adj] (U V : Finset α) (β : ℝ) : Finset α :=
  U.filter fun x => ((V.filter (G.Adj x)).card : ℝ) < ((G.edgeDensity U V : ℝ) - β) * V.card

omit [Fintype α] [DecidableEq α] in
theorem lowDeg_card (G : SimpleGraph α) [DecidableRel G.Adj] {U V : Finset α} {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hU : U.Nonempty) (hreg : G.IsUniform β U V) :
    ((lowDeg G U V β).card : ℝ) < β * U.card :=
  lemma2A_few_low_degree G hβ hU hreg (Finset.Subset.refl V)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hβ1)

omit [Fintype α] [DecidableEq α] in
theorem not_lowDeg (G : SimpleGraph α) [DecidableRel G.Adj] {U V : Finset α} {β : ℝ} {x : α}
    (hxU : x ∈ U) (hx : x ∉ lowDeg G U V β) :
    ((G.edgeDensity U V : ℝ) - β) * V.card ≤ ((V.filter (G.Adj x)).card : ℝ) := by
  by_contra h
  push Not at h
  exact hx (Finset.mem_filter.2 ⟨hxU, h⟩)

omit [Fintype α] [DecidableEq α] in
theorem pathConst_nonneg {p β : ℝ} (h1 : 0 ≤ p / 2 - β) (h2 : 0 ≤ p - β) (s : ℕ)
    (f : ℕ → Finset α) (n : ℕ) :
    0 ≤ (p / 2 - β) ^ s * (p - β) * (p / 2) ^ 2 * ∏ t ∈ Finset.range n, ((f t).card : ℝ) :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 _) h2) (sq_nonneg _))
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

omit [Fintype α] in
/-- Path counting along a chain of uniform dense pairs (induction on the length). -/
theorem path_count (G : SimpleGraph α) [DecidableRel G.Adj] {p β : ℝ} (hp : 0 < p)
    (hβ : 0 < β) (hβp : β ≤ p / 4) (hp1 : p ≤ 1) :
    ∀ (s : ℕ) (U : ℕ → Finset α), (∀ t ≤ s + 1, (U t).Nonempty) →
      (∀ t ≤ s, G.IsUniform β (U t) (U (t + 1)) ∧ p ≤ (G.edgeDensity (U t) (U (t + 1)) : ℝ)) →
      ∀ Y Z : Finset α, Y ⊆ U 0 → Z ⊆ U (s + 1) →
        ((U 0).card : ℝ) * (p / 2) ≤ Y.card → ((U (s + 1)).card : ℝ) * (p / 2) ≤ Z.card →
        (p / 2 - β) ^ s * (p - β) * (p / 2) ^ 2 * ∏ t ∈ Finset.range (s + 2), ((U t).card : ℝ) ≤
          (pathSet G U (s + 1) Y Z).card := by
  classical
  have hβ1 : β ≤ 1 := by linarith
  have hpb1 : 0 ≤ p / 2 - β := by linarith
  have hpb2 : 0 ≤ p - β := by linarith
  intro s
  induction s with
  | zero =>
    intro U hne hch Y Z hY hZ hYc hZc
    obtain ⟨hu, hd⟩ := hch 0 le_rfl
    simp only [zero_add] at hu hd hZ hZc
    have hU0 : (0 : ℝ) < (U 0).card := by exact_mod_cast (hne 0 (by omega)).card_pos
    have hU1 : (0 : ℝ) < (U 1).card := by exact_mod_cast (hne 1 le_rfl).card_pos
    have hYpos : (0 : ℝ) < Y.card := lt_of_lt_of_le (by positivity) hYc
    have hZpos : (0 : ℝ) < Z.card := lt_of_lt_of_le (by positivity) hZc
    have hYβ : ((U 0).card : ℝ) * β ≤ Y.card :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hU0.le) hYc
    have hZβ : ((U 1).card : ℝ) * β ≤ Z.card :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hU1.le) hZc
    have hu' := hu hY hZ hYβ hZβ
    rw [abs_lt] at hu'
    have hdYZ : p - β < (G.edgeDensity Y Z : ℝ) := by linarith [hu'.1]
    have hcount : ((G.interedges Y Z).card : ℝ) =
        (G.edgeDensity Y Z : ℝ) * ((Y.card : ℝ) * Z.card) := by
      rw [SimpleGraph.edgeDensity_def]; push_cast; field_simp
    have hinj : (G.interedges Y Z).card ≤ (pathSet G U 1 Y Z).card := by
      apply Finset.card_le_card_of_injOn (fun e : α × α => ![e.1, e.2])
      · intro e he
        rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at he
        rw [Finset.mem_coe, mem_pathSet]
        refine ⟨fun t => ?_, ?_, ?_, fun t => ?_⟩
        · fin_cases t
          · exact hY he.1
          · exact hZ he.2.1
        · simpa using he.1
        · simpa using he.2.1
        · fin_cases t; simpa using he.2.2
      · intro e _ e' _ h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        exact Prod.ext h0 h1
    calc (p / 2 - β) ^ 0 * (p - β) * (p / 2) ^ 2 * ∏ t ∈ Finset.range (0 + 2), ((U t).card : ℝ)
        = (p - β) * (((U 0).card : ℝ) * (p / 2)) * (((U 1).card : ℝ) * (p / 2)) := by
          simp [Finset.prod_range_succ]; ring
      _ ≤ (p - β) * Y.card * Z.card := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hYc hpb2) hZc (by positivity)
            (by positivity)
      _ ≤ (G.edgeDensity Y Z : ℝ) * ((Y.card : ℝ) * Z.card) := by
          have : (p - β) * Y.card * Z.card = (p - β) * ((Y.card : ℝ) * Z.card) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hdYZ.le (by positivity)
      _ = (G.interedges Y Z).card := hcount.symm
      _ ≤ _ := by exact_mod_cast hinj
  | succ s ih =>
    intro U hne hch Y Z hY hZ hYc hZc
    obtain ⟨hu, hd⟩ := hch 0 (by omega)
    simp only [zero_add] at hu hd
    have hU0ne := hne 0 (by omega)
    have hL := lowDeg_card G hβ hβ1 hU0ne hu
    obtain ⟨good, hgood⟩ : ∃ g : Finset α, g = Y \ lowDeg G (U 0) (U 1) β := ⟨_, rfl⟩
    have hgood_lb : (p / 2 - β) * ((U 0).card : ℝ) ≤ good.card := by
      have h1 : Y.card ≤ (Y \ lowDeg G (U 0) (U 1) β).card + (lowDeg G (U 0) (U 1) β).card :=
        Finset.card_le_card_sdiff_add_card
      have h2 : (Y.card : ℝ) ≤ good.card + (lowDeg G (U 0) (U 1) β).card := by
        rw [hgood]; exact_mod_cast h1
      nlinarith
    let U' : ℕ → Finset α := fun t => U (t + 1)
    have hne' : ∀ t ≤ s + 1, (U' t).Nonempty := fun t ht => hne (t + 1) (by omega)
    have hch' : ∀ t ≤ s, G.IsUniform β (U' t) (U' (t + 1)) ∧
        p ≤ (G.edgeDensity (U' t) (U' (t + 1)) : ℝ) := fun t ht => hch (t + 1) (by omega)
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (p / 2 - β) ^ s * (p - β) * (p / 2) ^ 2 *
        ∏ t ∈ Finset.range (s + 2), ((U' t).card : ℝ) := ⟨_, rfl⟩
    have hCnn : 0 ≤ C := by rw [hC]; exact pathConst_nonneg hpb1 hpb2 s U' (s + 2)
    have hfib : ∀ x ∈ good,
        C ≤ (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).card := by
      intro x hx
      rw [hgood, Finset.mem_sdiff] at hx
      have hx' := not_lowDeg G (hY hx.1) hx.2
      rw [hC]
      apply ih U' hne' hch' _ Z (Finset.filter_subset _ _) hZ _ hZc
      show ((U 1).card : ℝ) * (p / 2) ≤ _
      have hU1 : (0 : ℝ) ≤ (U 1).card := Nat.cast_nonneg _
      have : ((U 1).card : ℝ) * (p / 2) ≤ ((G.edgeDensity (U 0) (U 1) : ℝ) - β) * (U 1).card := by
        nlinarith [hd]
      linarith
    have hsub : good.biUnion (fun x =>
        (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).image (consF x)) ⊆
          pathSet G U (s + 1 + 1) Y Z := by
      intro c hc
      obtain ⟨x, hx, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨tl, htl, rfl⟩ := Finset.mem_image.1 hc
      rw [hgood] at hx
      have hxY : x ∈ Y := (Finset.mem_sdiff.1 hx).1
      rw [mem_pathSet] at htl ⊢
      obtain ⟨hmem, h0, hlast, hadj⟩ := htl
      refine ⟨fun t => ?_, by simpa using hxY, ?_, fun t => ?_⟩
      · refine Fin.cases ?_ (fun t' => ?_) t
        · simpa using hY hxY
        · simpa using hmem t'
      · rw [← Fin.succ_last, consF_succ]; exact hlast
      · refine Fin.cases ?_ (fun t' => ?_) t
        · rw [Fin.castSucc_zero, consF_zero, consF_succ]
          exact (Finset.mem_filter.1 h0).2
        · rw [← Fin.succ_castSucc, consF_succ, consF_succ]; exact hadj t'
    have hcardU : (good.biUnion (fun x =>
        (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).image (consF x))).card =
          ∑ x ∈ good, (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun x _ =>
          Finset.card_image_of_injective _ (consF_injective x)
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro c hcx hcy
        obtain ⟨tl, -, rfl⟩ := Finset.mem_image.1 hcx
        obtain ⟨tl', -, h⟩ := Finset.mem_image.1 hcy
        have := congrFun h 0
        simp only [consF_zero] at this
        exact hxy this.symm
    have hprod : ∏ t ∈ Finset.range (s + 1 + 2), ((U t).card : ℝ) =
        (∏ t ∈ Finset.range (s + 2), ((U' t).card : ℝ)) * (U 0).card := by
      rw [show s + 1 + 2 = (s + 2) + 1 by ring, Finset.prod_range_succ']
    calc (p / 2 - β) ^ (s + 1) * (p - β) * (p / 2) ^ 2 *
          ∏ t ∈ Finset.range (s + 1 + 2), ((U t).card : ℝ)
        = ((p / 2 - β) * ((U 0).card : ℝ)) * C := by rw [hprod, hC]; ring
      _ ≤ (good.card : ℝ) * C := mul_le_mul_of_nonneg_right hgood_lb hCnn
      _ = ∑ _x ∈ good, C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ good, ((pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).card : ℝ) :=
          Finset.sum_le_sum hfib
      _ = _ := by rw [← Nat.cast_sum, ← hcardU]
      _ ≤ (pathSet G U (s + 1 + 1) Y Z).card := by exact_mod_cast Finset.card_le_card hsub

/-- Lemma 3 (E): counting canonical cycles in a cyclic chain of `β`-uniform pairs of
density `≥ p` (`k = m + 3` parts, `β ≤ p/4`). Constant: `(1/2)(p/2-β)^m (p-β)(p/2)^2`. -/
theorem lemma3_cycle_count (G : SimpleGraph α) [DecidableRel G.Adj] {m : ℕ} {p β : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hβ : 0 < β) (hβp : β ≤ p / 4)
    (W : Fin (m + 3) → Finset α) (hne : ∀ i, (W i).Nonempty)
    (hreg : ∀ i, G.IsUniform β (W i) (W (finRotate (m + 3) i)))
    (hdens : ∀ i, p ≤ (G.edgeDensity (W i) (W (finRotate (m + 3) i)) : ℝ)) :
    (1 / 2) * ((p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2) * ∏ i, ((W i).card : ℝ) ≤
      (canonCycles G W).card := by
  classical
  have hβ1 : β ≤ 1 := by linarith
  have hpb1 : 0 ≤ p / 2 - β := by linarith
  have hpb2 : 0 ≤ p - β := by linarith
  have hrot : ∀ i : Fin (m + 3), finRotate (m + 3) i = i + 1 := fun i => finRotate_apply i
  obtain ⟨U, hUdef⟩ : ∃ U : ℕ → Finset α,
      U = fun t => if h : t + 1 < m + 3 then W ⟨t + 1, h⟩ else ∅ := ⟨_, rfl⟩
  have hUt : ∀ t (h : t + 1 < m + 3), U t = W ⟨t + 1, h⟩ := fun t h => by
    rw [hUdef]; exact dif_pos h
  have hUs : ∀ t : Fin (m + 2), U t.val = W t.succ := fun t => hUt t.val (by omega)
  have hsucc : ∀ t (h : t + 2 < m + 3),
      (⟨t + 1, by omega⟩ : Fin (m + 3)) + 1 = ⟨t + 2, h⟩ := by
    intro t h
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]
  have hne' : ∀ t ≤ m + 1, (U t).Nonempty := fun t ht => by
    rw [hUt t (by omega)]; exact hne _
  have hch : ∀ t ≤ m, G.IsUniform β (U t) (U (t + 1)) ∧
      p ≤ (G.edgeDensity (U t) (U (t + 1)) : ℝ) := by
    intro t ht
    rw [hUt t (by omega), hUt (t + 1) (by omega)]
    have h1 := hreg ⟨t + 1, by omega⟩
    have h2 := hdens ⟨t + 1, by omega⟩
    rw [hrot, hsucc t (by omega)] at h1 h2
    exact ⟨h1, h2⟩
  have hlast0 : Fin.last (m + 2) + 1 = 0 := Fin.last_add_one _
  have hreg1 : G.IsUniform β (W 0) (W 1) := by
    have := hreg 0; rwa [hrot, zero_add] at this
  have hd1 : p ≤ (G.edgeDensity (W 0) (W 1) : ℝ) := by
    have := hdens 0; rwa [hrot, zero_add] at this
  have hreg2 : G.IsUniform β (W 0) (W (Fin.last (m + 2))) := by
    have := hreg (Fin.last (m + 2)); rw [hrot, hlast0] at this; exact this.symm
  have hd2 : p ≤ (G.edgeDensity (W 0) (W (Fin.last (m + 2))) : ℝ) := by
    have := hdens (Fin.last (m + 2)); rw [hrot, hlast0, SimpleGraph.edgeDensity_comm] at this
    exact this
  have hL1 := lowDeg_card G hβ hβ1 (hne 0) hreg1
  have hL2 := lowDeg_card G hβ hβ1 (hne 0) hreg2
  obtain ⟨good, hgood⟩ : ∃ g : Finset α, g = W 0 \ (lowDeg G (W 0) (W 1) β ∪
      lowDeg G (W 0) (W (Fin.last (m + 2))) β) := ⟨_, rfl⟩
  have hgood_lb : ((W 0).card : ℝ) / 2 ≤ good.card := by
    have h1 := (Finset.card_le_card_sdiff_add_card (s := W 0)
      (t := lowDeg G (W 0) (W 1) β ∪ lowDeg G (W 0) (W (Fin.last (m + 2))) β)).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h2 : ((W 0).card : ℝ) ≤ good.card + (((lowDeg G (W 0) (W 1) β).card : ℝ) +
        (lowDeg G (W 0) (W (Fin.last (m + 2))) β).card) := by
      rw [hgood]; exact_mod_cast h1
    have hb : β * ((W 0).card : ℝ) ≤ (W 0).card / 4 := by
      have : β ≤ 1 / 4 := by linarith
      have : (0 : ℝ) ≤ (W 0).card := Nat.cast_nonneg _
      nlinarith
    linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2 *
      ∏ t ∈ Finset.range (m + 2), ((U t).card : ℝ) := ⟨_, rfl⟩
  have hCnn : 0 ≤ C := by rw [hC]; exact pathConst_nonneg hpb1 hpb2 m U (m + 2)
  have hU0 : U 0 = W 1 := by rw [hUt 0 (by omega)]; rfl
  have hUl : U (m + 1) = W (Fin.last (m + 2)) := by rw [hUt (m + 1) (by omega)]; rfl
  have hfib : ∀ x ∈ good, C ≤ (pathSet G U (m + 1) ((U 0).filter (G.Adj x))
      ((U (m + 1)).filter (G.Adj x))).card := by
    intro x hx
    rw [hgood, Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    have h1 := not_lowDeg G hx.1 hx.2.1
    have h2 := not_lowDeg G hx.1 hx.2.2
    rw [hC]
    apply path_count G hp hβ hβp hp1 m U hne' hch _ _ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    · rw [hU0]
      have : 0 ≤ ((W 1).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [hUl]
      have : 0 ≤ ((W (Fin.last (m + 2))).card : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hsub : good.biUnion (fun x => (pathSet G U (m + 1) ((U 0).filter (G.Adj x))
      ((U (m + 1)).filter (G.Adj x))).image (consF x)) ⊆ canonCycles G W := by
    intro c hc
    obtain ⟨x, hx, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨tl, htl, rfl⟩ := Finset.mem_image.1 hc
    rw [hgood] at hx
    have hxW : x ∈ W 0 := (Finset.mem_sdiff.1 hx).1
    rw [mem_pathSet] at htl
    obtain ⟨hmem, h0, hlast, hadj⟩ := htl
    rw [hU0] at h0
    rw [hUl] at hlast
    rw [mem_canonCycles]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun t => ?_) i
      · simpa using hxW
      · rw [consF_succ, ← hUs t]; exact hmem t
    · rw [hrot]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hlast0, consF_zero, ← Fin.succ_last, consF_succ]
        exact ((Finset.mem_filter.1 hlast).2).symm
      · rw [Fin.coeSucc_eq_succ, consF_succ]
        refine Fin.cases ?_ (fun j' => ?_) j
        · rw [Fin.castSucc_zero, consF_zero]
          exact (Finset.mem_filter.1 h0).2
        · rw [← Fin.succ_castSucc, consF_succ]; exact hadj j'
  have hcardU : (good.biUnion (fun x => (pathSet G U (m + 1) ((U 0).filter (G.Adj x))
      ((U (m + 1)).filter (G.Adj x))).image (consF x))).card = ∑ x ∈ good, (pathSet G U (m + 1)
      ((U 0).filter (G.Adj x)) ((U (m + 1)).filter (G.Adj x))).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ =>
        Finset.card_image_of_injective _ (consF_injective x)
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro c hcx hcy
      obtain ⟨tl, -, rfl⟩ := Finset.mem_image.1 hcx
      obtain ⟨tl', -, h⟩ := Finset.mem_image.1 hcy
      have := congrFun h 0
      simp only [consF_zero] at this
      exact hxy this.symm
  have hprod : ∏ i, ((W i).card : ℝ) =
      (W 0).card * ∏ t ∈ Finset.range (m + 2), ((U t).card : ℝ) := by
    rw [Fin.prod_univ_succ, ← Fin.prod_univ_eq_prod_range (fun t => ((U t).card : ℝ)) (m + 2)]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by rw [hUs t]
  calc (1 / 2) * ((p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2) * ∏ i, ((W i).card : ℝ)
      = ((W 0).card / 2 : ℝ) * C := by rw [hprod, hC]; ring
    _ ≤ (good.card : ℝ) * C := mul_le_mul_of_nonneg_right hgood_lb hCnn
    _ = ∑ _x ∈ good, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ good, ((pathSet G U (m + 1) ((U 0).filter (G.Adj x))
          ((U (m + 1)).filter (G.Adj x))).card : ℝ) := Finset.sum_le_sum hfib
    _ = _ := by rw [← Nat.cast_sum, ← hcardU]
    _ ≤ (canonCycles G W).card := by exact_mod_cast Finset.card_le_card hsub

end Graph

/-- Part-size lower bound for an equipartition of `univ` (cf. Mathlib's private `card_bound`). -/
theorem part_card_lb {α : Type*} [Fintype α] [DecidableEq α]
    {P : Finpartition (Finset.univ : Finset α)} (hP : P.IsEquipartition) {U : Finset α}
    (hU : U ∈ P.parts) : (Fintype.card α : ℝ) / (2 * P.parts.card) ≤ U.card := by
  have ht : 0 < P.parts.card := Finset.card_pos.2 ⟨U, hU⟩
  have htv : P.parts.card ≤ Fintype.card α := by simpa using P.card_parts_le_card
  have h1 := hP.average_le_card_part hU
  rw [Finset.card_univ] at h1
  have h2 : Fintype.card α < 2 * P.parts.card * (Fintype.card α / P.parts.card) := by
    have hq : 1 ≤ Fintype.card α / P.parts.card := (Nat.one_le_div_iff ht).2 htv
    have e1 := Nat.mod_add_div (Fintype.card α) P.parts.card
    have e2 := Nat.mod_lt (Fintype.card α) ht
    nlinarith
  have htR : (0 : ℝ) < P.parts.card := by exact_mod_cast ht
  rw [div_le_iff₀ (by positivity)]
  have h2' : (Fintype.card α : ℝ) < 2 * P.parts.card * ((Fintype.card α / P.parts.card : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h3 : ((Fintype.card α / P.parts.card : ℕ) : ℝ) ≤ U.card := by exact_mod_cast h1
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Lemma 4 (H): canonical-cycle removal for `k = m + 3` parts covering the vertex set;
the constant `δ` depends only on `(m, κ)`. -/
theorem lemma4_cycle_removal {m : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (V : Fin (m + 3) → Finset α) (N : ℕ), 1 ≤ N → (∀ i, (V i).card = N) →
      Pairwise (fun i j => Disjoint (V i) (V j)) → (∀ x, ∃ i, x ∈ V i) →
      ((canonCycles G V).card : ℝ) ≤ δ * (N : ℝ) ^ (m + 3) →
      ∃ E : Finset (Sym2 α), (E.card : ℝ) ≤ κ * (N : ℝ) ^ 2 ∧
        ∀ x ∈ canonCycles G V, ∃ i, s(x i, x (finRotate (m + 3) i)) ∈ E := by
  have hkR : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 3)
  obtain ⟨kR, hkRdef⟩ : ∃ kR : ℝ, kR = ((m + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hkRdef] at hkR hk1
  obtain ⟨κ', hκ'def⟩ : ∃ κ' : ℝ, κ' = min κ 1 := ⟨_, rfl⟩
  have hκ'0 : 0 < κ' := by rw [hκ'def]; exact lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := by rw [hκ'def]; exact min_le_right _ _
  have hκ'κ : κ' ≤ κ := by rw [hκ'def]; exact min_le_left _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = κ' / (16 * kR ^ 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = κ' / (16 * kR ^ 3) := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = κ' / (4 * kR ^ 2) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = θ * s / 16 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hk2 : (1 : ℝ) ≤ kR ^ 2 := one_le_pow₀ hk1
  have hk3 : (1 : ℝ) ≤ kR ^ 3 := one_le_pow₀ hk1
  have hθ1 : θ ≤ 1 / 16 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]; nlinarith
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌈4 / ε'⌉₊ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl]; exact Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; have : (0 : ℝ) < 4 / ε' := by positivity
      linarith)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = SzemerediRegularity.bound γ l := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; exact SzemerediRegularity.bound_pos _ _
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT0
  -- counting-lemma parameters
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = θ / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = p / 4 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hp1 : p ≤ 1 := by rw [hp]; linarith
  have hβ1 : β ≤ 1 := by rw [hβ]; linarith
  have hγβs : γ ≤ β * s := by rw [hγ, hβ, hp]; nlinarith
  have h2γ : 2 * γ ≤ β := by rw [hγ, hβ, hp]; nlinarith
  have hγθ : γ ≤ θ / 2 := by rw [hγ]; nlinarith
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = (1 / 2) * ((p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2) :=
    ⟨_, rfl⟩
  have hc3pos : 0 < c3 := by
    have h1 : 0 < p / 2 - β := by rw [hβ]; linarith
    have h2 : 0 < p - β := by rw [hβ]; linarith
    rw [hc3]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = c3 * (s * kR / (2 * T)) ^ (m + 3) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  refine ⟨min (lam / 2) (1 / (2 * (l : ℝ) ^ (m + 3))), by positivity, ?_⟩
  intro α _ _ G V N hN hV hdisj hcov hcyc
  classical
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- `card α = k N`
  have hcardα : Fintype.card α = (m + 3) * N := by
    have huniv : (Finset.univ : Finset α) = Finset.univ.biUnion V := by
      ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]; exact hcov x
    rw [← Finset.card_univ, huniv, Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
    simp [hV]
  have hvR : (Fintype.card α : ℝ) = kR * N := by rw [hcardα, hkRdef]; push_cast; ring
  by_cases hsmallN : (m + 3) * N < l
  · -- too few vertices: there are no canonical cycles at all
    refine ⟨∅, by simp; positivity, fun x hx => ?_⟩
    exfalso
    have hNl : (N : ℝ) < l := by
      have : N < l := lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by omega)) hsmallN
      exact_mod_cast this
    have hpow : (N : ℝ) ^ (m + 3) < (l : ℝ) ^ (m + 3) :=
      pow_lt_pow_left₀ hNl (by positivity) (by omega)
    have h1 : ((canonCycles G V).card : ℝ) < 1 := by
      calc ((canonCycles G V).card : ℝ) ≤ min (lam / 2) (1 / (2 * (l : ℝ) ^ (m + 3))) *
            (N : ℝ) ^ (m + 3) := hcyc
        _ ≤ (1 / (2 * (l : ℝ) ^ (m + 3))) * (N : ℝ) ^ (m + 3) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ < 1 := by
            have hl0 : (0 : ℝ) < (l : ℝ) ^ (m + 3) := by positivity
            rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    have h0 : (canonCycles G V).card = 0 := by
      have : (canonCycles G V).card < 1 := by exact_mod_cast h1
      omega
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hx
    exact absurd hx (Finset.notMem_empty _)
  push Not at hsmallN
  have : Nonempty α := Fintype.card_pos_iff.1 (by rw [hcardα]; positivity)
  obtain ⟨P, hPeq, hPl, hPT, hPu⟩ :=
    szemeredi_regularity G hγ0 (by rw [hcardα]; exact hsmallN : l ≤ Fintype.card α)
  rw [← hT] at hPT
  have hPl' : 4 / ε' ≤ (P.parts.card : ℝ) := by
    calc 4 / ε' ≤ (l : ℝ) := by rw [hl]; exact Nat.le_ceil _
      _ ≤ P.parts.card := by exact_mod_cast hPl
  -- vertices in small slices
  obtain ⟨small, hsmall⟩ : ∃ S : Finset α, S = P.parts.biUnion fun U =>
      (Finset.univ : Finset (Fin (m + 3))).biUnion fun i =>
        (U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card := ⟨_, rfl⟩
  have hsmall_card : (small.card : ℝ) ≤ kR * s * Fintype.card α := by
    have h1 : small.card ≤ ∑ U ∈ P.parts, ∑ i : Fin (m + 3),
        ((U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card).card := by
      rw [hsmall]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun U _ => Finset.card_biUnion_le)
    have h2 : ∀ U ∈ P.parts, ∀ i : Fin (m + 3),
        (((U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card).card : ℝ) ≤ s * U.card := by
      intro U _ i
      by_cases hc : ((U ∩ V i).card : ℝ) < s * U.card
      · rw [Finset.filter_true_of_mem (fun _ _ => hc)]; exact hc.le
      · rw [Finset.filter_false_of_mem (fun _ _ => hc)]; simp; positivity
    calc (small.card : ℝ) ≤ ∑ U ∈ P.parts, ∑ i : Fin (m + 3),
          (((U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ U ∈ P.parts, ∑ _i : Fin (m + 3), s * (U.card : ℝ) :=
          Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun i _ => h2 U hU i
      _ = kR * s * ∑ U ∈ P.parts, (U.card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hkRdef]; ring
      _ = kR * s * Fintype.card α := by
          rw [← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
  -- the "good" ordered pairs
  let Good : α → α → Prop := fun x y => x ∉ small ∧ y ∉ small ∧ P.part x ≠ P.part y ∧
    G.IsUniform γ (P.part x) (P.part y) ∧ θ ≤ (G.edgeDensity (P.part x) (P.part y) : ℝ)
  obtain ⟨B, hB⟩ : ∃ B : Finset (α × α), B = (Finset.univ ×ˢ Finset.univ).filter
      fun e => G.Adj e.1 e.2 ∧ ¬ Good e.1 e.2 := ⟨_, rfl⟩
  have hpartmem : ∀ x : α, P.part x ∈ P.parts := fun x => P.part_mem.2 (Finset.mem_univ x)
  have hmempart : ∀ x : α, x ∈ P.part x := fun x => P.mem_part (Finset.mem_univ x)
  obtain ⟨X1, hX1d⟩ : ∃ X : Finset (α × α),
      X = (P.nonUniforms G γ).biUnion fun UV => UV.1 ×ˢ UV.2 := ⟨_, rfl⟩
  obtain ⟨X2, hX2d⟩ : ∃ X : Finset (α × α), X = P.parts.biUnion Finset.offDiag := ⟨_, rfl⟩
  obtain ⟨X3, hX3d⟩ : ∃ X : Finset (α × α),
      X = (P.sparsePairs G θ).biUnion fun UV => G.interedges UV.1 UV.2 := ⟨_, rfl⟩
  obtain ⟨X4, hX4d⟩ : ∃ X : Finset (α × α), X = small ×ˢ Finset.univ := ⟨_, rfl⟩
  obtain ⟨X5, hX5d⟩ : ∃ X : Finset (α × α), X = Finset.univ ×ˢ small := ⟨_, rfl⟩
  have hBsub : B ⊆ X1 ∪ X2 ∪ X3 ∪ (X4 ∪ X5) := by
    rw [hX1d, hX2d, hX3d, hX4d, hX5d]
    rintro ⟨x, y⟩ he
    rw [hB, Finset.mem_filter] at he
    obtain ⟨-, hadj, hng⟩ := he
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    by_cases hxs : x ∈ small
    · exact Or.inr (Or.inl hxs)
    by_cases hys : y ∈ small
    · exact Or.inr (Or.inr hys)
    by_cases hUV : P.part x = P.part y
    · refine Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨P.part x, hpartmem x, ?_⟩)))
      rw [Finset.mem_offDiag]
      exact ⟨hmempart x, hUV ▸ hmempart y, G.ne_of_adj hadj⟩
    by_cases hu : G.IsUniform γ (P.part x) (P.part y)
    · have hd : (G.edgeDensity (P.part x) (P.part y) : ℝ) < θ := by
        by_contra hd; push Not at hd; exact hng ⟨hxs, hys, hUV, hu, hd⟩
      refine Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨(P.part x, P.part y), ?_, ?_⟩))
      · rw [Finpartition.mk_mem_sparsePairs]
        exact ⟨hpartmem x, hpartmem y, hUV, hd⟩
      · rw [SimpleGraph.mem_interedges_iff]; exact ⟨hmempart x, hmempart y, hadj⟩
    · refine Or.inl (Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨(P.part x, P.part y), ?_, ?_⟩)))
      · rw [Finpartition.mk_mem_nonUniforms]
        exact ⟨hpartmem x, hpartmem y, hUV, hu⟩
      · exact Finset.mem_product.2 ⟨hmempart x, hmempart y⟩
  have hX1 : (X1.card : ℝ) < 4 * γ * (Fintype.card α : ℝ) ^ 2 := by
    have := hPeq.sum_nonUniforms_lt (G := G) Finset.univ_nonempty hγ0 hPu
    rw [Finset.card_univ] at this
    rw [hX1d]; exact this
  have hX2 : (X2.card : ℝ) ≤ ε' / 2 * (Fintype.card α : ℝ) ^ 2 := by
    have := hPeq.card_biUnion_offDiag_le hε'0 hPl'
    rw [Finset.card_univ] at this
    rw [hX2d]; exact this
  have hX3 : (X3.card : ℝ) ≤ 4 * θ * (Fintype.card α : ℝ) ^ 2 := by
    have := hPeq.card_interedges_sparsePairs_le (G := G) hθ0.le
    rw [Finset.card_univ] at this
    rw [hX3d]; exact this
  have hX4 : (X4.card : ℝ) = small.card * Fintype.card α := by
    rw [hX4d, Finset.card_product, Finset.card_univ]; push_cast; ring
  have hX5 : (X5.card : ℝ) = small.card * Fintype.card α := by
    rw [hX5d, Finset.card_product, Finset.card_univ]; push_cast; ring
  have hBcard : (B.card : ℝ) ≤ (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) *
      (Fintype.card α : ℝ) ^ 2 := by
    have h1 := Finset.card_le_card hBsub
    have u1 := Finset.card_union_le (X1 ∪ X2 ∪ X3) (X4 ∪ X5)
    have u2 := Finset.card_union_le (X1 ∪ X2) X3
    have u3 := Finset.card_union_le X1 X2
    have u4 := Finset.card_union_le X4 X5
    have h3 : (B.card : ℝ) ≤ X1.card + X2.card + X3.card + (X4.card + X5.card) := by
      have : B.card ≤ X1.card + X2.card + X3.card + (X4.card + X5.card) := by omega
      exact_mod_cast this
    rw [hX4, hX5] at h3
    have hv0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    have h4 : (small.card : ℝ) * Fintype.card α ≤ kR * s * Fintype.card α * Fintype.card α :=
      mul_le_mul_of_nonneg_right hsmall_card hv0
    nlinarith
  obtain ⟨E, hE⟩ : ∃ E : Finset (Sym2 α), E = B.image fun e => s(e.1, e.2) := ⟨_, rfl⟩
  refine ⟨E, ?_, ?_⟩
  · have h1 : (E.card : ℝ) ≤ B.card := by rw [hE]; exact_mod_cast Finset.card_image_le
    have h2 : (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * kR ^ 2 ≤ κ' := by
      have e1 : 4 * θ * kR ^ 2 = κ' / 4 := by rw [hθ]; field_simp; ring
      have e2 : ε' / 2 * kR ^ 2 = κ' / 8 := by rw [hε']; field_simp; ring
      have e3 : 2 * kR * s * kR ^ 2 = κ' / 8 := by rw [hs]; field_simp; ring
      have e4 : 4 * γ * kR ^ 2 = κ' / 64 * s := by rw [hγ, hθ]; field_simp; ring
      have e5 : (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * kR ^ 2 =
          4 * γ * kR ^ 2 + ε' / 2 * kR ^ 2 + 4 * θ * kR ^ 2 + 2 * kR * s * kR ^ 2 := by ring
      rw [e5, e1, e2, e3, e4]
      have : κ' / 64 * s ≤ κ' / 64 := mul_le_of_le_one_right (by positivity) hs1
      linarith
    calc (E.card : ℝ) ≤ B.card := h1
      _ ≤ (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * (Fintype.card α : ℝ) ^ 2 := hBcard
      _ = ((4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * kR ^ 2) * (N : ℝ) ^ 2 := by rw [hvR]; ring
      _ ≤ κ' * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ κ * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hκ'κ (by positivity)
  · intro x hx
    by_contra hno
    push Not at hno
    rw [mem_canonCycles] at hx
    obtain ⟨hxV, hxadj⟩ := hx
    have hGood : ∀ i, Good (x i) (x (finRotate (m + 3) i)) := by
      intro i
      by_contra hg
      apply hno i
      rw [hE]
      refine Finset.mem_image.2 ⟨(x i, x (finRotate (m + 3) i)), ?_, rfl⟩
      rw [hB, Finset.mem_filter]
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxadj i, hg⟩
    let W : Fin (m + 3) → Finset α := fun i => P.part (x i) ∩ V i
    have hWx : ∀ i, x i ∈ W i := fun i => Finset.mem_inter.2 ⟨hmempart _, hxV i⟩
    have hWsize : ∀ i, ((P.part (x i)).card : ℝ) * s ≤ (W i).card := by
      intro i
      by_contra hc
      push Not at hc
      apply (hGood i).1
      rw [hsmall]
      refine Finset.mem_biUnion.2 ⟨P.part (x i), hpartmem _, Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hWx i, ?_⟩⟩⟩
      linarith
    have h2B : ∀ i, G.IsUniform β (W i) (W (finRotate (m + 3) i)) ∧
        p ≤ (G.edgeDensity (W i) (W (finRotate (m + 3) i)) : ℝ) := by
      intro i
      obtain ⟨-, -, -, hu, hd⟩ := hGood i
      obtain ⟨hu', hd'⟩ := lemma2B_restrict G hu Finset.inter_subset_left
        Finset.inter_subset_left (hWsize i) (hWsize _) hγβs h2γ hβ0 hβ1
      refine ⟨hu', ?_⟩
      rw [abs_lt] at hd'
      rw [hp]; linarith [hd'.1]
    have hcount := lemma3_cycle_count G hp0 hp1 hβ0 (le_of_eq hβ) W
      (fun i => ⟨x i, hWx i⟩) (fun i => (h2B i).1) (fun i => (h2B i).2)
    rw [← hc3] at hcount
    have hWlb : ∀ i, s * kR * N / (2 * T) ≤ ((W i).card : ℝ) := by
      intro i
      have h1 := part_card_lb hPeq (hpartmem (x i))
      rw [hvR] at h1
      have hPT' : (P.parts.card : ℝ) ≤ T := by exact_mod_cast hPT
      have hPpos : (0 : ℝ) < P.parts.card := by
        exact_mod_cast Finset.card_pos.2 ⟨_, hpartmem (x i)⟩
      have h3 : kR * N / (2 * T) ≤ kR * N / (2 * P.parts.card) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      calc s * kR * N / (2 * T) = s * (kR * N / (2 * T)) := by ring
        _ ≤ s * ((P.part (x i)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (h3.trans h1) hs0.le
        _ = ((P.part (x i)).card : ℝ) * s := by ring
        _ ≤ (W i).card := hWsize i
    have hprod : (s * kR * N / (2 * T)) ^ (m + 3) ≤ ∏ i, ((W i).card : ℝ) := by
      calc (s * kR * N / (2 * T)) ^ (m + 3) = ∏ _i : Fin (m + 3), (s * kR * N / (2 * T)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i, ((W i).card : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hWlb i
    have hfin : lam * (N : ℝ) ^ (m + 3) ≤ lam / 2 * (N : ℝ) ^ (m + 3) := by
      calc lam * (N : ℝ) ^ (m + 3) = c3 * (s * kR * N / (2 * T)) ^ (m + 3) := by
            rw [hlam]; rw [show s * kR * N / (2 * T) = (s * kR / (2 * T)) * N by ring, mul_pow]
            ring
        _ ≤ c3 * ∏ i, ((W i).card : ℝ) := mul_le_mul_of_nonneg_left hprod hc3pos.le
        _ ≤ (canonCycles G W).card := hcount
        _ ≤ (canonCycles G V).card := by
            exact_mod_cast Finset.card_le_card (canonCycles_mono G fun i => Finset.inter_subset_right)
        _ ≤ min (lam / 2) (1 / (2 * (l : ℝ) ^ (m + 3))) * (N : ℝ) ^ (m + 3) := hcyc
        _ ≤ lam / 2 * (N : ℝ) ^ (m + 3) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hNpow : (0 : ℝ) < (N : ℝ) ^ (m + 3) := by positivity
    nlinarith

/-- Number of solutions of `a 0 + ⋯ + a (j-1) = b` with all `a i ∈ A`, in `ZMod N`. -/
def solCount (N j : ℕ) [NeZero N] (A : Finset (ZMod N)) (b : ZMod N) : ℕ :=
  ((Fintype.piFinset fun _ : Fin j => A).filter fun a => ∑ i, a i = b).card


section Lemma5

variable {N : ℕ} [NeZero N]

theorem rot_eq (m : ℕ) (i : Fin (m + 3)) : finRotate (m + 3) i = i + 1 :=
  finRotate_apply i

theorem fin_add_one_ne (m : ℕ) (i : Fin (m + 3)) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin (m + 3)) = 0 := by
    have : i + 1 = i + 0 := by rw [add_zero]; exact h
    exact add_left_cancel this
  have := congrArg Fin.val h1
  simp at this

theorem fin_add_two_ne (m : ℕ) (i : Fin (m + 3)) : i + 1 + 1 ≠ i := by
  intro h
  have h2 : (1 : Fin (m + 3)) + 1 = 2 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one, Fin.val_two]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (2 : Fin (m + 3)) = 0 := by
    have : i + 2 = i + 0 := by
      rw [add_zero, ← h2, ← add_assoc]; exact h
    exact add_left_cancel this
  have := congrArg Fin.val h1
  rw [Fin.val_two, Fin.val_zero] at this
  omega

/-- Shift constant: `b` on the wrap-around edge `last → 0`, else `0`. -/
def wrapC (m : ℕ) (b : ZMod N) (i : Fin (m + 3)) : ZMod N :=
  if i = Fin.last (m + 2) then b else 0

/-- Oriented relation: `(i,x) → (i+1,y)` labelled `y - x + wrapC i ∈ A`. -/
def cycRel (m : ℕ) (A : Finset (ZMod N)) (b : ZMod N) (u v : Fin (m + 3) × ZMod N) : Prop :=
  v.1 = u.1 + 1 ∧ v.2 - u.2 + wrapC m b u.1 ∈ A

def cycGraph (m : ℕ) (A : Finset (ZMod N)) (b : ZMod N) : SimpleGraph (Fin (m + 3) × ZMod N) :=
  SimpleGraph.fromRel (cycRel m A b)

def cpart (N : ℕ) [NeZero N] (m : ℕ) (i : Fin (m + 3)) : Finset (Fin (m + 3) × ZMod N) :=
  Finset.univ.filter fun u => u.1 = i

theorem cpart_card (m : ℕ) (i : Fin (m + 3)) : (cpart N m i).card = N := by
  have : cpart N m i = (Finset.univ : Finset (ZMod N)).map
      ⟨fun x => (i, x), fun x y h => (Prod.mk.inj h).2⟩ := by
    ext u
    simp only [cpart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨u.2, by rw [← h]; rfl⟩
    · rintro ⟨x, rfl⟩; rfl
  rw [this, Finset.card_map, Finset.card_univ, ZMod.card]

theorem cpart_disj (m : ℕ) : Pairwise fun i j => Disjoint (cpart N m i) (cpart N m j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [cpart, Finset.mem_filter] at hu hu'
  exact hij (hu.2.symm.trans hu'.2)

/-- A canonical cycle of `cycGraph` has `x i = (i, _)` and labels in `A`. -/
theorem cyc_props {m : ℕ} {A : Finset (ZMod N)} {b : ZMod N} {x : Fin (m + 3) → Fin (m + 3) × ZMod N}
    (hx : x ∈ canonCycles (cycGraph m A b) (cpart N m)) :
    (∀ i, (x i).1 = i) ∧ ∀ i, (x (i + 1)).2 - (x i).2 + wrapC m b i ∈ A := by
  rw [mem_canonCycles] at hx
  have h1 : ∀ i, (x i).1 = i := fun i => by
    have := hx.1 i
    simp only [cpart, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  refine ⟨h1, fun i => ?_⟩
  have hadj := hx.2 i
  rw [rot_eq] at hadj
  simp only [cycGraph, SimpleGraph.fromRel_adj, cycRel] at hadj
  rcases hadj.2 with ⟨-, h⟩ | ⟨h, -⟩
  · rw [h1 i] at h; exact h
  · exfalso
    rw [h1, h1] at h
    exact fin_add_two_ne m i h.symm

theorem ccount_le (m : ℕ) (A : Finset (ZMod N)) (b : ZMod N) :
    (canonCycles (cycGraph m A b) (cpart N m)).card ≤ N * solCount N (m + 3) A b := by
  classical
  let φ : (Fin (m + 3) → Fin (m + 3) × ZMod N) → ZMod N × (Fin (m + 3) → ZMod N) :=
    fun x => ((x 0).2, fun i => (x (i + 1)).2 - (x i).2 + wrapC m b i)
  have hsumw : ∑ i : Fin (m + 3), wrapC m b i = b := by
    simp [wrapC]
  have hshift : ∀ f : Fin (m + 3) → ZMod N, ∑ i, f (i + 1) = ∑ i, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight 1) f
  calc (canonCycles (cycGraph m A b) (cpart N m)).card
      ≤ ((Finset.univ : Finset (ZMod N)) ×ˢ
          ((Fintype.piFinset fun _ : Fin (m + 3) => A).filter fun a => ∑ i, a i = b)).card := by
        apply Finset.card_le_card_of_injOn φ
        · intro x hx
          obtain ⟨h1, h2⟩ := cyc_props hx
          refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
          · exact Fintype.mem_piFinset.2 h2
          · show ∑ i, ((x (i + 1)).2 - (x i).2 + wrapC m b i) = b
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              hshift (fun i => (x i).2), sub_self, zero_add, hsumw]
        · intro x hx x' hx' he
          obtain ⟨h1, -⟩ := cyc_props hx
          obtain ⟨h1', -⟩ := cyc_props hx'
          have he1 : (x 0).2 = (x' 0).2 := congrArg Prod.fst he
          have he2 : ∀ i, (x (i + 1)).2 - (x i).2 + wrapC m b i =
              (x' (i + 1)).2 - (x' i).2 + wrapC m b i := fun i => congrFun (congrArg Prod.snd he) i
          have hall : ∀ i : Fin (m + 3), (x i).2 = (x' i).2 := by
            intro i
            induction i using Fin.induction with
            | zero => exact he1
            | succ i ih =>
              have := he2 i.castSucc
              rw [Fin.coeSucc_eq_succ] at this
              rw [ih] at this
              linear_combination this
          funext i
          exact Prod.ext ((h1 i).trans (h1' i).symm) (hall i)
    _ = N * solCount N (m + 3) A b := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]; rfl

/-- Edges of the matching with position `i`, label `a`, start `x`. -/
def cedge (m : ℕ) (b : ZMod N) (i : Fin (m + 3)) (a x : ZMod N) :
    Sym2 (Fin (m + 3) × ZMod N) :=
  s((i, x), (i + 1, x + a - wrapC m b i))

omit [NeZero N] in
theorem cedge_inj {m : ℕ} {b : ZMod N} {i i' : Fin (m + 3)} {a a' x x' : ZMod N}
    (h : cedge m b i a x = cedge m b i' a' x') : i = i' ∧ a = a' ∧ x = x' := by
  unfold cedge at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, by linear_combination h2.2, rfl⟩
  · simp only [Prod.mk.injEq] at h1 h2
    exfalso
    apply fin_add_two_ne m i'
    rw [← h1.1]; exact h2.1

omit [NeZero N] in
theorem exists_potential (m : ℕ) (b : ZMod N) (a : Fin (m + 3) → ZMod N)
    (hsum : ∑ i, a i = b) :
    ∃ z : Fin (m + 3) → ZMod N, ∀ i, z (i + 1) - z i + wrapC m b i = a i := by
  classical
  let a' : ℕ → ZMod N := fun l => if h : l < m + 3 then a ⟨l, h⟩ else 0
  have ha' : ∀ i : Fin (m + 3), a' i.val = a i := fun i => by simp [a', i.isLt]
  refine ⟨fun i => ∑ l ∈ Finset.range i.val, a' l, fun i => ?_⟩
  by_cases hi : i = Fin.last (m + 2)
  · subst hi
    have hs : ∑ l ∈ Finset.range (m + 3), a' l = b := by
      rw [← hsum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => ha' i
    rw [Finset.sum_range_succ] at hs
    have hl : a' (m + 2) = a (Fin.last (m + 2)) := ha' (Fin.last (m + 2))
    rw [hl] at hs
    have hw : wrapC m b (Fin.last (m + 2)) = b := if_pos rfl
    rw [hw]
    simp only [Fin.last_add_one, Fin.val_zero, Finset.range_zero, Finset.sum_empty, Fin.val_last]
    linear_combination -hs
  · have hlt : i < Fin.last (m + 2) := lt_of_le_of_ne (Fin.le_last i) hi
    have hval : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt hlt
    simp only [hval, Finset.sum_range_succ, wrapC, if_neg hi, ha']
    ring

end Lemma5

/-- Lemma 5 (E from 4): arithmetic removal for one equation in `ZMod N`. -/
theorem lemma5_arith_removal {j : ℕ} (hj : 3 ≤ j) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N] (b : ZMod N) (A : Finset (ZMod N)),
      (solCount N j A b : ℝ) ≤ δ * (N : ℝ) ^ (j - 1) →
      ∃ D ⊆ A, (D.card : ℝ) ≤ η * N ∧ solCount N j (A \ D) b = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  have hjR : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  obtain ⟨δ, hδ, h4⟩ := lemma4_cycle_removal (m := m)
    (κ := η / ((m + 3 : ℕ) : ℝ)) (by positivity)
  refine ⟨δ, hδ, fun N _ b A hA => ?_⟩
  classical
  have hNR : (0 : ℝ) < N := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    positivity
  have hcyc : ((canonCycles (cycGraph m A b) (cpart N m)).card : ℝ) ≤ δ * (N : ℝ) ^ (m + 3) := by
    have h := ccount_le m A b
    calc ((canonCycles (cycGraph m A b) (cpart N m)).card : ℝ)
        ≤ N * (solCount N (m + 3) A b : ℝ) := by exact_mod_cast h
      _ ≤ N * (δ * (N : ℝ) ^ (m + 3 - 1)) := mul_le_mul_of_nonneg_left hA hNR.le
      _ = δ * (N : ℝ) ^ (m + 3) := by rw [show m + 3 - 1 = m + 2 by omega]; ring
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  obtain ⟨E, hEcard, hE⟩ := h4 (Fin (m + 3) × ZMod N) (cycGraph m A b) (cpart N m) N hN1
    (cpart_card m) (cpart_disj m) (fun u => ⟨u.1, by simp [cpart]⟩) hcyc
  -- matchings and their deleted-edge counts
  let M : Fin (m + 3) → ZMod N → Finset (Sym2 (Fin (m + 3) × ZMod N)) :=
    fun i a => Finset.univ.image (cedge m b i a)
  let cnt : Fin (m + 3) → ZMod N → ℕ := fun i a => (E.filter fun e => e ∈ M i a).card
  have hsumE : ∑ i, ∑ a ∈ A, cnt i a ≤ E.card := by
    rw [← Finset.sum_product']
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro e he
      obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 he
      exact (Finset.mem_filter.1 hp).1
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro e hep heq
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hep).2
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (Finset.mem_filter.1 heq).2
      obtain ⟨h1, h2, -⟩ := cedge_inj hy
      exact hpq (Prod.ext h1.symm h2.symm)
  set jR : ℝ := ((m + 3 : ℕ) : ℝ) with hjR_def
  let Dset : Fin (m + 3) → Finset (ZMod N) := fun i => A.filter fun a => (N : ℝ) / jR ≤ cnt i a
  refine ⟨Finset.univ.biUnion Dset, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ha
    exact (Finset.mem_filter.1 hi).1
  · have h1 : ((Finset.univ.biUnion Dset).card : ℝ) ≤ ∑ i, ((Dset i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ i, (N : ℝ) / jR * (Dset i).card ≤ ∑ a ∈ A, (cnt i a : ℝ) := by
      intro i
      calc (N : ℝ) / jR * (Dset i).card = ∑ _a ∈ Dset i, (N : ℝ) / jR := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ Dset i, (cnt i a : ℝ) :=
            Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2
        _ ≤ ∑ a ∈ A, (cnt i a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : (N : ℝ) / jR * ∑ i, ((Dset i).card : ℝ) ≤ η / jR * (N : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ i, (N : ℝ) / jR * (Dset i).card ≤ ∑ i, ∑ a ∈ A, (cnt i a : ℝ) :=
            Finset.sum_le_sum fun i _ => h2 i
        _ ≤ E.card := by exact_mod_cast hsumE
        _ ≤ η / jR * (N : ℝ) ^ 2 := hEcard
    have h4' : ∑ i, ((Dset i).card : ℝ) ≤ η * N := by
      have e1 : (N : ℝ) / jR * ∑ i, ((Dset i).card : ℝ) =
          ((N : ℝ) / jR) * (∑ i, ((Dset i).card : ℝ)) := rfl
      have e2 : η / jR * (N : ℝ) ^ 2 = ((N : ℝ) / jR) * (η * N) := by ring
      rw [e2] at h3
      exact le_of_mul_le_mul_left h3 (by positivity)
    linarith
  · by_contra hne
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    obtain ⟨ha1, hsum⟩ := Finset.mem_filter.1 ha
    have haA : ∀ i, a i ∈ A ∧ a i ∉ Finset.univ.biUnion Dset := fun i =>
      Finset.mem_sdiff.1 (Fintype.mem_piFinset.1 ha1 i)
    obtain ⟨z, hz⟩ := exists_potential m b a hsum
    -- every translate is a canonical cycle, hence meets `E`
    have hcycle : ∀ t : ZMod N, (fun i => (i, t + z i)) ∈ canonCycles (cycGraph m A b) (cpart N m) := by
      intro t
      rw [mem_canonCycles]
      refine ⟨fun i => by simp [cpart], fun i => ?_⟩
      rw [rot_eq]
      simp only [cycGraph, SimpleGraph.fromRel_adj, cycRel]
      refine ⟨fun h => fin_add_one_ne m i (congrArg Prod.fst h).symm, Or.inl ⟨by first | rfl | trivial, ?_⟩⟩
      have : t + z (i + 1) - (t + z i) + wrapC m b i = a i := by rw [← hz i]; ring
      rw [this]; exact (haA i).1
    have hedge : ∀ t : ZMod N, ∀ i, s(((i, t + z i) : Fin (m + 3) × ZMod N),
        (finRotate (m + 3) i, t + z (finRotate (m + 3) i))) = cedge m b i (a i) (t + z i) := by
      intro t i
      rw [rot_eq]
      unfold cedge
      have : t + z (i + 1) = t + z i + a i - wrapC m b i := by rw [← hz i]; ring
      rw [this]
    let T : Fin (m + 3) → Finset (ZMod N) := fun i =>
      Finset.univ.filter fun t => cedge m b i (a i) (t + z i) ∈ E
    have hcover : (N : ℝ) ≤ ∑ i, ((T i).card : ℝ) := by
      have hsub : (Finset.univ : Finset (ZMod N)) ⊆ Finset.univ.biUnion T := by
        intro t _
        obtain ⟨i, hi⟩ := hE _ (hcycle t)
        rw [hedge] at hi
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      rw [Finset.card_univ, ZMod.card] at this
      exact_mod_cast this
    have hT : ∀ i, (T i).card ≤ cnt i (a i) := by
      intro i
      apply Finset.card_le_card_of_injOn (fun t => cedge m b i (a i) (t + z i))
      · intro t ht
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).2,
          Finset.mem_image.2 ⟨t + z i, Finset.mem_univ _, rfl⟩⟩
      · intro t _ t' _ h
        exact add_right_cancel (cedge_inj h).2.2
    have hsmall : ∀ i, (cnt i (a i) : ℝ) < (N : ℝ) / jR := by
      intro i
      by_contra hc
      push Not at hc
      exact (haA i).2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨(haA i).1, hc⟩⟩)
    have hlt : ∑ i, ((T i).card : ℝ) < N := by
      calc ∑ i, ((T i).card : ℝ) ≤ ∑ i, (cnt i (a i) : ℝ) :=
            Finset.sum_le_sum fun i _ => by exact_mod_cast hT i
        _ < ∑ _i : Fin (m + 3), (N : ℝ) / jR :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hsmall i
        _ = N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hjR_def]
            field_simp
    linarith

theorem natCast_inj_of_lt {N u v : ℕ} (hu : u < N) (hv : v < N)
    (h : (u : ZMod N) = (v : ZMod N)) : u = v := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
  exact h


end Gap361.Removal
end
namespace Gap361.Cover
open Finset Filter Gap361.Removal

variable {n N m k j : ℕ} {C S : Finset ℕ}

lemma base_grows : Tendsto base atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [eventually_ge_atTop (r^4)] with n hn
  by_contra! he
  exact not_lt_of_ge hn ((base_bounds n).2.trans_le (Nat.pow_le_pow_left he _))

lemma base_le_target (n : ℕ) : base n ≤ n := by
  unfold base
  exact (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)

lemma mass_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (mass n : ℝ) ≤ ε*n := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/ε)
  filter_upwards [eventually_gt_atTop 0,base_grows.eventually (eventually_ge_atTop r)] with n hn hb
  have ha : 0 < (base n : ℝ) := by exact_mod_cast base_pos hn
  have h1 : mass n * base n ≤ 2*n := by
    rw [mass,Nat.succ_mul]
    have := Nat.div_mul_le_self n (base n)
    have := base_le_target n
    omega
  have h2 : 2 ≤ ε * (base n : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp (hr.trans_le (by exact_mod_cast hb))).le
  apply le_of_mul_le_mul_right _ ha
  calc
    _ ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    _ ≤ ε * base n * (n : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

lemma cyclic_le [NeZero m] (hs : C ⊆ Icc 1 N) (hN : N < n)
    (hm : n < m) (hk : k*n < m) :
    solCount m k (C.image fun x : ℕ => (x : ZMod m)) n ≤ (ways C k n).card := by
  unfold solCount
  apply card_le_card_of_injOn (fun f i => (f i).val)
  · intro f hf
    obtain ⟨ha,he⟩ := mem_filter.mp hf
    have hx : ∀ i, (f i).val ∈ C := by
      intro i
      obtain ⟨x,hx,eq⟩ := mem_image.mp (Fintype.mem_piFinset.mp ha i)
      have := mem_Icc.mp (hs hx)
      rwa [← eq,ZMod.val_natCast_of_lt (by omega)]
    have hl : ∑ i, (f i).val < m := by
      apply lt_of_le_of_lt _ hk
      calc
        _ ≤ ∑ _i : Fin k, n := sum_le_sum fun i _ => ((mem_Icc.mp (hs (hx i))).2.trans hN.le)
        _ = _ := by simp
    apply mem_ways.mpr
    refine ⟨hx,natCast_inj_of_lt hl hm ?_⟩
    simpa only [Nat.cast_sum,ZMod.natCast_zmod_val] using he
  · intro f _ g _ he
    funext i
    exact ZMod.val_injective m (congrFun he i)

lemma small_counts {δ : ℝ} (hδ : 0 < δ) (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ C ⊆ Icc 1 N, thin n C →
      ((ways C k n).card : ℝ) ≤ δ*(n:ℝ)^(k-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  let c : ℝ := 8*((j:ℝ)+2)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [base_grows.eventually (eventually_gt_atTop j),mass_small (div_pos hδ hc)]
    with n h1 h2 N hN C hC ht
  have hh := few_ways ((card_le_card hC).trans (by simpa using hN.le : (Icc 1 N).card ≤ n)) ht h1
  have he : (mass n : ℝ) * c ≤ δ*n := by
    have hu := mul_le_mul_of_nonneg_right h2 hc.le
    simpa only [mul_right_comm (δ/c) (n:ℝ) c,div_mul_cancel₀ _ hc.ne'] using hu
  calc
    _ ≤ (8:ℝ)*mass n*((j:ℝ)+2)*(n:ℝ)^(j+1) := by exact_mod_cast hh
    _ = ((mass n:ℝ) * c) * (n:ℝ)^(j+1) := by unfold c; ring
    _ ≤ (δ*n)*(n:ℝ)^(j+1) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [show j+3-1 = j+2 by omega]; ring

lemma no_set_of_zero [NeZero m] {D : Finset (ZMod m)} (hz : solCount m k D n = 0)
    (hs : ∀ x ∈ S, (x : ZMod m) ∈ D) (hk : S.card = k) : ∑ x ∈ S, x ≠ n := by
  intro he
  let e := (Finset.equivFinOfCardEq hk).symm
  let f (i : Fin k) : ZMod m := ((e i).val : ZMod m)
  have hh : ∑ i, f i = (n : ZMod m) := by
    calc
      _ = ∑ x : S, ((x.val:ℕ) : ZMod m) := e.sum_comp (fun x : S => ((x.val:ℕ) : ZMod m))
      _ = ∑ x ∈ S, (x:ZMod m) := sum_attach S (fun x => (x:ZMod m))
      _ = _ := by rw [← Nat.cast_sum,he]
  have hp : 0 < solCount m k D n :=
    card_pos.mpr ⟨f,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hs _ (e i).property),hh⟩⟩
  exact hp.ne' hz

end Gap361.Cover

namespace Gap361.Cover
open Finset Filter Gap361.Removal

variable {n N k J : ℕ} {C S : Finset ℕ}

theorem clear_k (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ C ⊆ Icc 1 N, thin n C →
      ∃ D : Finset ℕ, (D.card : ℝ) ≤ ε*n ∧
        ∀ S ⊆ C \ D, S.card = k → ∑ x ∈ S, x ≠ n := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  obtain ⟨δ,hδ,hr⟩ := lemma5_arith_removal hk (div_pos hε hp)
  filter_upwards [small_counts hδ hk] with n h N hN C hc ht
  let m := (k+1)*n
  have hn : 0 < n := by omega
  have hm : n < m := by unfold m; nlinarith
  have hk' : k*n < m := by unfold m; nlinarith
  let : NeZero m := ⟨by omega⟩
  let A := C.image fun x : ℕ => (x : ZMod m)
  have he : (solCount m k A n : ℝ) ≤ δ*(m : ℝ)^(k-1) :=
    le_trans (Nat.cast_le.mpr (cyclic_le hc hN hm hk'))
      ((h N hN C hc ht).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm.le) _) hδ.le))
  obtain ⟨D,_,hd,hz⟩ := hr m (n : ZMod m) A he
  let B := C.filter fun x : ℕ => (x : ZMod m) ∈ D
  have hB : B.card ≤ D.card := by
    apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod m))
    · exact fun _ hx => (mem_filter.mp hx).2
    · intro x hx y hy heq
      have := mem_Icc.mp (hc (mem_filter.mp hx).1)
      have := mem_Icc.mp (hc (mem_filter.mp hy).1)
      exact natCast_inj_of_lt (by omega) (by omega) heq
  refine ⟨B,?_,?_⟩
  · calc
      _ ≤ (D.card : ℝ) := by exact_mod_cast hB
      _ ≤ _ := hd
      _ = _ := by unfold m; push_cast; field_simp
  · intro S hs heq
    apply no_set_of_zero hz _ heq
    intro x hx
    obtain ⟨hx',ho⟩ := mem_sdiff.mp (hs hx)
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ hx',fun h => ho (mem_filter.mpr ⟨hx',h⟩)⟩

theorem clear_all (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ C ⊆ Icc 1 N, thin n C →
      ∃ D : Finset ℕ, (D.card : ℝ) ≤ ε*n ∧
        ∀ S ⊆ C \ D, 3 ≤ S.card → S.card ≤ J → ∑ x ∈ S, x ≠ n := by
  let K := Icc 3 J
  let δ := ε/((J:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ K, ∀ N < n, ∀ C ⊆ Icc 1 N, thin n C →
      ∃ D : Finset ℕ, (D.card : ℝ) ≤ δ*n ∧
        ∀ S ⊆ C \ D, S.card = k → ∑ x ∈ S, x ≠ n :=
    (eventually_all_finset K).mpr fun k hk => clear_k (mem_Icc.mp hk).1 hδ
  filter_upwards [hall] with n h N hN C hc ht
  have ha := fun k hk => h k hk N hN C hc ht
  choose! D hD havoid using ha
  refine ⟨K.biUnion D,?_,?_⟩
  · calc
      _ ≤ ((∑ k ∈ K, (D k).card : ℕ) : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=D))
      _ = ∑ k ∈ K, ((D k).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _k ∈ K, δ*n := sum_le_sum hD
      _ = (K.card:ℝ)*(δ*n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((J:ℝ)+1)*(δ*n) := by
        have : K.card ≤ J+1 := by unfold K; rw [Nat.card_Icc]; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = _ := by unfold δ; field_simp
  · intro S hs h3 hj
    have hk : S.card ∈ K := mem_Icc.mpr ⟨h3,hj⟩
    refine havoid S.card hk S ?_ rfl
    intro x hx
    obtain ⟨hx',ho⟩ := mem_sdiff.mp (hs hx)
    exact mem_sdiff.mpr ⟨hx',fun h => ho (mem_biUnion.mpr ⟨_,hk,h⟩)⟩

end Gap361.Cover

namespace Gap361.Cover
open Finset Filter

variable {n N k J : ℕ} {C S V : Finset ℕ}

lemma representatives (C : Finset ℕ) (n : ℕ) :
    ∃ V ⊆ C, Set.InjOn (label n) ↑V ∧ V.card = (C.image (label n)).card := by
  classical
  let L := C.image (label n)
  have hx : ∀ x ∈ L, ∃ y ∈ C, label n y = x := fun _ h => mem_image.mp h
  choose! f hf hg using hx
  have hi : Set.InjOn f ↑L := fun x h y h' he =>
    (hg x h).symm.trans ((congrArg (label n) he).trans (hg y h'))
  refine ⟨L.image f,image_subset_iff.mpr hf,?_,card_image_of_injOn hi⟩
  intro x hx y hy e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact congrArg f ((hg a ha).symm.trans (e.trans (hg b hb)))

lemma all_sizes_avoided (hN : N < n) (hj : 0 < J) (hs : V ⊆ Icc 1 N)
    (hi : Set.InjOn (label n) ↑V) (hlo : ∀ x ∈ V, n/J < x)
    (he : ∀ S ⊆ V, 3 ≤ S.card → S.card ≤ J → ∑ x ∈ S, x ≠ n) : Good n V := by
  intro S hS hsum
  have h := mem_powerset.mp hS
  have h0 : 0 < S.card := by
    by_contra! hh
    rw [card_eq_zero.mp (by omega : S.card = 0),sum_empty] at hsum
    omega
  have hu : S.card ≤ J := by
    by_contra! hu
    have h1 : S.card * (n/J+1) ≤ ∑ x ∈ S, x := by
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s:=S) (f:=fun _ => n/J+1) (g:=fun x => x) (fun x hx => hlo x (h hx)))
    have h2 := Nat.lt_mul_div_succ n hj
    have h3 := Nat.mul_le_mul_right (n/J+1) hu.le
    omega
  by_cases h3 : 3 ≤ S.card
  · exact he S h h3 hu hsum.symm
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1|h2
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    have := mem_Icc.mp (hs (h (mem_singleton_self _)))
    rw [sum_singleton] at hsum
    omega
  · obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp h2
    rw [sum_pair hne] at hsum
    exact hne (hi (h (mem_insert_self _ _)) (h (mem_insert_of_mem (mem_singleton_self _)))
      (by unfold label; omega))

lemma after_deletion (hN : N < n) (hj : 0 < J) (hc : C ⊆ Icc 1 N)
    (D : Finset ℕ) (hd : ∀ S ⊆ C \ D, 3 ≤ S.card → S.card ≤ J → ∑ x ∈ S, x ≠ n) :
    (C.image (label n)).card ≤ F n N + (D.card + n/J) := by
  let E := D ∪ Icc 1 (n/J)
  obtain ⟨V,hV,hi,he⟩ := representatives C n
  have hU := (show V \ E ⊆ V from sdiff_subset).trans hV
  have hg : Good n (V \ E) := by
    apply all_sizes_avoided hN hj (hU.trans hc) (hi.mono (show ↑(V \ E) ⊆ (↑V : Set ℕ) from
      fun x h => (mem_sdiff.mp h).1))
    · intro x hx
      have ho := (mem_sdiff.mp hx).2
      have hp := mem_Icc.mp (hc (hU hx))
      by_contra! h
      exact ho (mem_union_right _ (mem_Icc.mpr ⟨hp.1,h⟩))
    · intro T ht
      exact hd T (fun x hx => mem_sdiff.mpr ⟨hU (ht hx),fun h =>
        (mem_sdiff.mp (ht hx)).2 (mem_union_left _ h)⟩)
  have hu := feasible (hU.trans hc) hg
  have hh := le_card_sdiff E V
  have he' : E.card ≤ D.card + n/J := by simpa using card_union_le D (Icc 1 (n/J))
  omega

/-- Uniform over all integer cutoffs below n, and all terminal containers. -/
theorem capacity_close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ C ∈ family n N,
      ((C.image (label n)).card : ℝ) ≤ (F n N:ℝ) + ε*n := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
  have hJR : (0:ℝ) < J := (by positivity : (0:ℝ) < 2/ε).trans hJ
  have hj : 0 < J := by exact_mod_cast hJR
  filter_upwards [clear_all J (half_pos he)] with n h N hN C hC
  obtain ⟨hs,ht⟩ := family_sparse hN hC
  obtain ⟨D,hd,hh⟩ := h N hN C hs ht
  have hm : ((n/J : ℕ) : ℝ) ≤ (ε/2)*n := by
    have hl : ((n/J : ℕ) : ℝ) * J ≤ n := by exact_mod_cast Nat.div_mul_le_self n J
    have hv : (1:ℝ) ≤ (ε/2)*J := by linarith [(div_lt_iff₀ he).mp hJ]
    apply le_of_mul_le_mul_right _ hJR
    rw [mul_right_comm (ε/2)]
    exact hl.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hv)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (after_deletion hN hj hs D hh)
  push_cast at hu
  linarith

end Gap361.Cover

namespace Gap361.Cover
open Finset Filter

variable {n N J : ℕ} {C D : Finset ℕ}

lemma greedy_charge (hN : N < n) (hj : J ∈ Icc 1 n) (hc : C ⊆ Icc 1 N)
    (hd : ∀ S ⊆ C \ D, 3 ≤ S.card → S.card ≤ J → ∑ x ∈ S, x ≠ n) :
    loss n C ≤ n/J + J * D.card := by
  have hsub : (reps n C \ Icc 1 (n/J)) \ D ⊆ reps n C := sdiff_subset.trans sdiff_subset
  have hu := hsub.trans (reps_sub n C)
  apply loss_small hN hc hj (D:=D)
  apply all_sizes_avoided hN (mem_Icc.mp hj).1 (hu.trans hc)
  · exact (reps_inj (hc.trans (Icc_subset_Icc le_rfl (by omega : N ≤ n-1)))).mono
      (show ↑((reps n C \ Icc 1 (n/J)) \ D) ⊆ (↑(reps n C) : Set ℕ) from fun _ h => hsub h)
  · intro x hx
    have := mem_Icc.mp (hc (hu hx))
    by_contra! h
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (mem_Icc.mpr ⟨by omega,h⟩)
  · intro S hs
    exact hd S fun x hx => Finset.mem_sdiff.mpr ⟨hu (hs hx),(Finset.mem_sdiff.mp (hs hx)).2⟩

theorem loss_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ C ∈ family n N, (loss n C : ℝ) ≤ ε*n := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
  have hJR : (0:ℝ) < J := (by positivity : (0:ℝ) < 2/ε).trans hJ
  have hj : 0 < J := by exact_mod_cast hJR
  let η := ε/(2*(J:ℝ))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [clear_all J hη,eventually_ge_atTop J] with n h hl N hN C hC
  obtain ⟨hs,ht⟩ := family_sparse hN hC
  obtain ⟨D,hd,hh⟩ := h N hN C hs ht
  have hm : ((n/J : ℕ) : ℝ) ≤ (ε/2)*n := by
    have h1 : ((n/J : ℕ) : ℝ) * J ≤ n := by exact_mod_cast Nat.div_mul_le_self n J
    have hv : (1:ℝ) ≤ (ε/2)*J := by linarith [(div_lt_iff₀ he).mp hJ]
    apply le_of_mul_le_mul_right _ hJR
    rw [mul_right_comm (ε/2)]
    exact h1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hv)
  have hu : (J : ℝ)*D.card ≤ (ε/2)*n := by
    refine (mul_le_mul_of_nonneg_left hd hJR.le).trans_eq ?_
    unfold η; field_simp
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (greedy_charge hN (mem_Icc.mpr ⟨hj,hl⟩) hs hh)
  push_cast at hv
  linarith

end Gap361.Cover

namespace Gap361.Cover
open Finset Filter

variable {n N p u h k : ℕ}

lemma polynomial_discount (s : ℕ) :
    ∀ᶠ a : ℕ in atTop, (a+1)^s ≤ 2^a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt s (by norm_num : (1:ℝ) < 2)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  filter_upwards [eventually_ge_atTop K] with a ha
  have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(a+1))).mp (hK (a+1) (by omega))
  have h1 : ((a:ℝ)+1)^s ≤ (2:ℝ)^a := by
    rw [pow_succ,Nat.cast_add,Nat.cast_one] at h
    linarith
  exact_mod_cast h1

theorem setup_subexp (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, setup n ^ k ≤ 2^n := by
  filter_upwards [eventually_gt_atTop 0,
    base_grows.eventually (polynomial_discount (4*55*k))] with n hn h
  let a := base n
  calc
    _ ≤ ((n+1)^(55*a^3))^k := Nat.pow_le_pow_left (setup_small hn) _
    _ ≤ (((a+1)^4)^(55*a^3))^k :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (base_bounds n).2 _) _
    _ = ((a+1)^(4*55*k))^(a^3) := by rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ (2^a)^(a^3) := Nat.pow_le_pow_left h _
    _ = 2^(a^4) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (base_bounds n).1

lemma small_tail (hp : 0 < p) (hpk : 3*k ≤ p) (hpn : p ≤ n)
    (hh : h ≤ n) (hu : p*(p+1)*u ≤ n) :
    (binTail h u)^k ≤ 2^n := by
  let b := n/p+1
  have h1 : h ≤ b*p := hh.trans ((Nat.lt_mul_div_succ n hp).le.trans_eq (by unfold b; ring))
  have h2 : b*p ≤ 2*n := by
    unfold b
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self n p
    omega
  have h3 : (b+u+p*u)*k ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    calc
      _ = (b+u+p*u)*(3*k) := by ring
      _ ≤ (b+u+p*u)*p := Nat.mul_le_mul_left _ hpk
      _ = b*p + p*(p+1)*u := by ring
      _ ≤ _ := by omega
  have hp' : p ≤ 2^p := (Nat.lt_two_pow_self).le
  calc
    _ ≤ (2^(b+u)*p^u)^k := Nat.pow_le_pow_left (binTail_blocks h1 hp) _
    _ ≤ (2^(b+u)*(2^p)^u)^k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp' _)) _
    _ = 2^((b+u+p*u)*k) := by rw [← pow_mul,← pow_add,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h3

theorem mask_subexp (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ C ∈ family n N, ∀ L : ℕ, maskPrice n L C ^ k ≤ 2^n := by
  let p := 3*k+1
  have hp : 0 < p := Nat.succ_pos _
  let D := p*(p+1)
  have hD : (0:ℝ) < D := by unfold D; positivity
  filter_upwards [loss_uniform (one_div_pos.mpr hD),eventually_ge_atTop p]
    with n h hn N hN C hC L
  have hv := h N hN C hC
  have hh : D * loss n C ≤ n := by
    have h1 := mul_le_mul_of_nonneg_left hv hD.le
    rw [← mul_assoc,mul_one_div_cancel hD.ne',one_mul] at h1
    exact_mod_cast h1
  have hc : C.card ≤ n := (card_le_card (family_sparse hN hC).1).trans (by simpa using hN.le)
  exact (Nat.pow_le_pow_left (mask_cost n L C) k).trans
    (small_tail hp (by unfold p; omega) hn (card_image_le.trans hc) hh)

lemma mul_price {x y : ℕ} (hx : x^(k*2) ≤ 2^n) (hy : y^(k*2) ≤ 2^n) :
    (x*y)^k ≤ 2^n := by
  have h : ((x*y)^k)^2 ≤ (2^n)^2 := by
    rw [← pow_mul,mul_pow,pow_two (2^n)]
    exact Nat.mul_le_mul hx hy
  by_contra! hh
  exact not_le_of_gt (Nat.pow_lt_pow_left hh (by decide)) h

theorem charge_subexp (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ L : ℕ, charge n N L ^ k ≤ 2^n := by
  filter_upwards [mask_subexp (k*2),setup_subexp (k*2)] with n h h0 N hN L
  obtain ⟨S,hs,hg,_⟩ := attained (by omega : 0 < n) N
  obtain ⟨A,ha,_⟩ := family_covers hN hs hg
  obtain ⟨C,hC,hc⟩ := exists_max_image (family n N) (maskPrice n L) ⟨A,ha⟩
  have he : charge n N L ≤ setup n * maskPrice n L C := by
    apply le_trans (sum_le_sum hc)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (family_count hN)
  exact (Nat.pow_le_pow_left he _).trans (mul_price h0 (h N hN C hC L))

lemma add_price {x y : ℕ} (hx : x^(k*2) ≤ 2^n) (hy : y^(k*2) ≤ 2^n) (hn : k*2 ≤ n) :
    (x+y)^k ≤ 2^n := by
  have h : (max x y)^(k*2) ≤ 2^n := by
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact (Nat.pow_le_pow_left (by omega : x+y ≤ 2*max x y) _).trans
    (mul_price (Nat.pow_le_pow_right (by decide) hn) h)

/-- Setup and search together. The same bound works for all N and all
global lower bounds, including the choice L = 0. -/
theorem subexponential (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, ∀ L : ℕ, (setup n + charge n N L)^k ≤ 2^n := by
  filter_upwards [setup_subexp (k*2), charge_subexp (k*2), eventually_ge_atTop (k*2)]
    with n h1 h2 hn N hN L
  exact add_price h1 (h2 N hN L) hn

end Gap361.Cover

namespace Gap361
open Filter

def tested (n N : ℕ) := Cover.checks n N (start n N)
def effort (n N : ℕ) := Cover.paid n N (start n N)

theorem search_bound {n N m : ℕ} (hN : N < n) (hm : m ≤ N) :
    tested n N ≤ min (tests n (n-N-1) (seed n (n-N-1))) (treePrice n N m) :=
  (Cover.checks_le _ _ _).trans (quote_min hN hm)

theorem search_gap {n N : ℕ} (hN : N < n) :
    (effort n N = 0 ∨ n < budget (n-N-1)) ∧
    tested n N ≤ 2^(7*(n-N-1)) ∧ effort n N ≤ 2 * 2^(7*(n-N-1)) := by
  obtain ⟨h1,h2⟩ := quote_small hN
  have hh := Cover.checks_le n N (start n N)
  have hu := (Cover.paid_le n N (start n N)).trans (min_le_left _ _)
  unfold effort tested
  omega

theorem search_double {n N m k j : ℕ} (hN : N < n) (hm : m ≤ N) (hk : parts n m ≤ k)
    (hj : j*(2*k) ≤ N-m) :
    tested n N ≤ 2^m * (doubleCost k ^ j * 2^(N-m-j*(2*k))) := by
  have hw := (search_bound hN hm).trans (min_le_right _ _)
  apply hw.trans
  apply Nat.mul_le_mul_left
  apply (width_mono hk (N-m)).trans
  have h : 0 < k := by unfold parts at hk; omega
  have hl := pack_two h (N-m-j*(2*k)) j
  rwa [Nat.sub_add_cancel hj] at hl

theorem uniform_search (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N < n, effort n N ^ k ≤ 2^n := by
  filter_upwards [Cover.subexponential k] with n h N hN
  exact (Nat.pow_le_pow_left ((Cover.paid_le _ _ _).trans (min_le_right _ _)) k).trans
    (h N hN (start n N))

end Gap361

namespace Gap361
open Filter Finset

lemma cost_far (n N : ℕ) :
    effort n N ≤ 2 * Far.price n N := by
  have h := (Cover.paid_le n N (start n N)).trans (min_le_left _ _)
  rw [quote_eq] at h
  exact h.trans (Nat.mul_le_mul_left _ (min_le_right _ _))

lemma cost_above {n N : ℕ} (h : n ≤ N) : effort n N = 0 := by
  have hu := (Cover.paid_le n N (start n N)).trans (min_le_left _ _)
  rw [quote_eq,hybrid_zero h,Nat.zero_min,mul_zero] at hu
  exact Nat.eq_zero_of_le_zero hu

namespace Far

lemma far_tail {n N p r k : ℕ} (hr : 0 < r) (hk : 3*(k*2*2) ≤ r) (hN : r ≤ N)
    (hp : p = r*(r+1)) (ha : ready n N p) :
    (binTail N (reachRadius n N)^2)^(k*2) ≤ 2^N := by
  have hu : r * (r+1) * reachRadius n N ≤ N :=
    (Nat.mul_le_mul_left _ (radius_le ha)).trans (by rw [← hp]; exact Nat.mul_div_le _ _)
  rw [← pow_mul,show 2*(k*2) = k*2*2 by ring]
  exact Cover.small_tail hr hk hN le_rfl hu

lemma shape_factor (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (2*(2*N+1))^(k*2) ≤ 2^N := by
  filter_upwards [Cover.polynomial_discount (3*(k*2)),eventually_gt_atTop 0] with N h hn
  have hh : 2*(2*N+1) ≤ (N+1)^3 := by nlinarith [Nat.mul_le_mul_left N (show 1 ≤ N by omega)]
  exact (Nat.pow_le_pow_left hh _).trans (by rw [← pow_mul]; exact h)

theorem far_cost (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, C*N ≤ n → effort n N ^ k ≤ 2^N := by
  let r := 3*(k*2*2)+1
  let p := r*(r+1)
  have hr : 0 < r := Nat.succ_pos _
  have hp : 0 < p := by unfold p; positivity
  refine ⟨20*scale p,by unfold scale; positivity,?_⟩
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (2048*(scale p)^4),
    shape_factor k] with N hN hsize hh n hn
  have ha : ready n N p := ⟨hp,hsize,hn⟩
  have ht := far_tail hr (by unfold r; omega : 3*(k*2*2) ≤ r) hN rfl ha
  apply (Nat.pow_le_pow_left (cost_far n N) k).trans
  rw [price_eq,← mul_assoc]
  exact Cover.mul_price hh ht

theorem scale_law (p : ℕ) (hp : 0 < p) :
    ∃ D : ℕ, ∀ N ≥ D, ∀ n : ℕ, D*N ≤ n →
      (rough n N ≤ F n N ∧ F n N ≤ rough n N + N/p) ∧
      ∀ A ⊆ Icc 1 N, Good n A → rough n N ≤ A.card →
        ∃ B ∈ shapes N, (B \ A).card ≤ N/p ∧ (A \ B).card ≤ N/p := by
  let D := max (2048*(scale p)^4) (20*scale p)
  refine ⟨D,?_⟩
  intro N hN n hn
  have ha : ready n N p :=
    ⟨hp,(le_max_left _ _).trans hN,(Nat.mul_le_mul_right N (le_max_right _ _)).trans hn⟩
  exact ⟨estimate ha,fun _ hs hg hl => (near_shape ha hs hg hl).1⟩

end Far

/-- The same algorithm is subexponential uniformly in the numeric cutoff N.
The quantifier on n has no upper bound and is inside the eventual statement. -/
theorem uniform_ground (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, effort n N ^ k ≤ 2^N := by
  obtain ⟨C,hC,hf⟩ := Far.far_cost k
  obtain ⟨M,hM⟩ := eventually_atTop.mp (uniform_search (k*C))
  filter_upwards [hf,eventually_ge_atTop M] with N h hN n
  by_cases hs : n ≤ N
  · rw [cost_above hs]
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide)
    · rw [zero_pow hk.ne']; exact Nat.zero_le _
  by_cases hn : C*N ≤ n
  · exact h n hn
  have hh : (effort n N ^ k)^C ≤ (2^N)^C := by
    rw [← pow_mul,← pow_mul,mul_comm N C]
    exact (hM n (by omega) N (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! he
  exact not_le_of_gt (Nat.pow_lt_pow_left he hC.ne') hh

end Gap361

namespace Gap361
open Filter

lemma alphabet_discount {p : ℕ} (hp : 0 < p) :
    ∀ᶠ t : ℕ in atTop, t*p ≤ 2^(t/(55*p)) := by
  let M := 55*p
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨D,hD⟩ := eventually_atTop.mp (Cover.polynomial_discount 2)
  filter_upwards [eventually_ge_atTop (M * (D + M*p))] with t ht
  have h : D + M*p ≤ t/M := (Nat.le_div_iff_mul_le hM).mpr (by rwa [mul_comm])
  calc
    _ ≤ (M*(t/M+1))*p := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ t hM).le
    _ = (M*p)*(t/M+1) := by ring
    _ ≤ (t/M+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := hD _ (by omega)

lemma sparse_list {n b t p h r k : ℕ} (hp : 0 < p) (hk : 4*k ≤ p)
    (hb : p ≤ b) (ht : t = n/b+1) (ht' : 55*p ≤ t) (ha : t*p ≤ 2^(t/(55*p)))
    (hh : h ≤ n) (hr : r ≤ radius n b) : (binTail h r)^k ≤ 2^b := by
  let u := t/(55*p)
  let B := b/p+1
  have hb0 : 0 < b := by omega
  have hn : h ≤ B*(t*p) := by
    calc
      _ ≤ n := hh
      _ ≤ b*t := by rw [ht]; exact (Nat.lt_mul_div_succ n hb0).le
      _ ≤ p*B*t := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ b hp).le
      _ = _ := by ring
  have hB : B*p ≤ 2*b := by
    unfold B
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self b p
    omega
  have htr : t*r ≤ 55*b := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    have hx := (Nat.mul_le_mul_right n hr).trans (radius_cost _ _)
    have hy := hr.trans (radius_le n b)
    have hz : t*b ≤ n+b := by
      rw [ht,Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self n b) _
    nlinarith [Nat.mul_le_mul_right r hz,Nat.mul_le_mul_right b hy]
  have hpr : r*p ≤ b := by
    nlinarith [Nat.mul_le_mul_right r ht']
  have hur : u*r*p ≤ b := by
    have h0 : u*(55*p) ≤ t := Nat.div_mul_le_self _ _
    nlinarith [Nat.mul_le_mul_right r h0]
  have he : (B+r+u*r)*k ≤ b := by
    nlinarith [Nat.mul_le_mul_left (B+r+u*r) hk]
  apply (Nat.pow_le_pow_left (binTail_blocks hn (show 0 < t*p by
    have : 0 < t := by omega
    positivity)) k).trans
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^(B+r)) (Nat.pow_le_pow_left ha r)) k).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) he

lemma near_end_cost (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ n > b, C*b ≤ n →
      effort n (n-b-1) ^ k ≤ 2^b := by
  let p := 4*(k*2*2)+1
  have hp : 0 < p := Nat.succ_pos _
  obtain ⟨D,hD⟩ := eventually_atTop.mp (alphabet_discount hp)
  refine ⟨D+55*p,by omega,?_⟩
  filter_upwards [eventually_ge_atTop p] with b hb n hn hs
  have hb0 : 0 < b := by omega
  have h : D+55*p ≤ n/b := (Nat.le_div_iff_mul_le hb0).mpr hs
  have ht := fun {h r : ℕ} => sparse_list (h:=h) (r:=r) (n:=n) hp (show 4*(k*2*2) ≤ p by unfold p;omega) hb
    (show n/b+1 = n/b+1 from rfl) (by omega) (hD _ (by omega))
  have h1 := ht (h:=min b (n-b-1)) (by omega) (le_refl _)
  have h2 := ht (h:=n/2-b) (by omega)
    (Nat.sub_le (radius n b) (seed n b+1))
  have hu := (Cover.paid_le n (n-b-1) (start n (n-b-1))).trans (min_le_left _ _)
  have hw := (quote_min (show n-b-1 < n by omega) (le_refl _)).trans (min_le_left _ _)
  rw [show n-(n-b-1)-1 = b by omega] at hw
  have hw' : tests n b (seed n b) ≤ (trials n b (seed n b)).card := by
    rw [tests]; split <;> omega
  apply (Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_left _ (hw.trans
    (hw'.trans (trials_sparse _ _ _))))) k).trans
  exact Cover.mul_price (Nat.pow_le_pow_right (by decide) (by unfold p at hb; omega))
    (Cover.mul_price h1 h2)

theorem uniform_gap (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ n > b, effort n (n-b-1) ^ k ≤ 2^b := by
  obtain ⟨C,hC,hf⟩ := near_end_cost k
  obtain ⟨M,hM⟩ := eventually_atTop.mp (uniform_search (k*C))
  filter_upwards [hf,eventually_ge_atTop M] with b h hb n hn
  by_cases he : C*b ≤ n
  · exact h n hn he
  have hh : (effort n (n-b-1) ^ k)^C ≤ (2^b)^C := by
    rw [← pow_mul,← pow_mul,mul_comm b C]
    exact (hM n (by omega) _ (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! hu
  exact not_le_of_gt (Nat.pow_lt_pow_left hu hC.ne') hh

def distance (n N : ℕ) := min N (n-N-1)

theorem uniform_both (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d → effort n N ^ k ≤ 2^d := by
  filter_upwards [uniform_ground k, uniform_gap k, eventually_gt_atTop 0] with d hg hb hd n N he
  unfold distance at he
  rcases le_total N (n-N-1) with h|h
  · rw [min_eq_left h] at he
    rw [he]; exact hg n
  · rw [min_eq_right h] at he
    have := hb n (by omega)
    rwa [show n-d-1 = N by omega] at this

end Gap361

namespace Gap361
open Filter

theorem kernel_size {n N : ℕ} (h : 0 < effort n N) :
    N < n ∧ n ≤ 180 * (distance n N)^2 := by
  have hN : N < n := by
    by_contra! he
    rw [cost_above he] at h
    omega
  have hb : 0 < n := by omega
  have hq := (Cover.paid_le n N (start n N)).trans (min_le_left _ _)
  rw [quote_eq] at hq
  have hp := lt_of_lt_of_le h (hq.trans (Nat.mul_le_mul_left _ (min_le_left _ _)))
  have hp := hp.trans_le (Nat.mul_le_mul_left _ (hybrid_le n N))
  have ht : tri (n-1) < N := by
    by_contra! he
    have hc : direct n N (n-N-1) := .inr (.inl he)
    simp only [oldQuote,hc,or_true,if_true,mul_zero] at hp
    omega
  have hh := Nat.mul_le_mul (show tri (n-1)+1 ≤ N by omega)
    (show tri (n-1)+2 ≤ N+1 by omega)
  have h1 := (tri_large (n-1)).trans_le hh
  have h2 := (search_gap hN).1.resolve_left (Nat.ne_of_gt h)
  let b := n-N-1
  change n < (24*Nat.log 2 b+156)*b at h2
  have h3 : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at h2
    omega
  refine ⟨hN,?_⟩
  change n ≤ 180 * (min N b)^2
  rcases le_total N b with he|he
  · rw [min_eq_left he]
    have h4 : 0 < N := by omega
    nlinarith [Nat.mul_le_mul_right N h4, show n-1+1 = n by omega]
  · rw [min_eq_right he]
    have h4 := Nat.log_le_self 2 b
    nlinarith [Nat.mul_le_mul_right b h4,Nat.mul_le_mul_right b h3]

theorem uniform_overhead (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      ((n+1)^s * effort n N)^k ≤ 2^d := by
  filter_upwards [uniform_both (k*2), Cover.polynomial_discount (3*s*(k*2)),
    eventually_ge_atTop 180] with d hb hp hd n N he
  rcases Nat.eq_zero_or_pos (effort n N) with h|h
  · rw [h,mul_zero]
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide)
    · rw [zero_pow hk.ne']; exact Nat.zero_le _
  have hn := (kernel_size h).2
  rw [he] at hn
  have hh : n+1 ≤ (d+1)^3 := by
    nlinarith [Nat.mul_le_mul_right (d^2) hd]
  refine Cover.mul_price ?_ (hb n N he)
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hh s) _).trans
    (by rw [← pow_mul,← pow_mul,← mul_assoc]; exact hp)

end Gap361

namespace Gap361
open Finset Filter

def looseLabels (n N : ℕ) :=
  (Icc 1 (min N (n/2))).filter fun x => n-x ∉ (Ioc (n/2) N).erase n

def priorWords (n N : ℕ) :=
  binTail (min N (n/2)) (looseLabels n N).card

def priorBlocks (n N : ℕ) :=
  let r := parts n (N/2)
  let j := (N-N/2)/r
  2^(N/2) * ((2^r-1)^j * 2^(N-N/2-j*r))

def priorPrice (n N : ℕ) := min (priorWords n N) (priorBlocks n N)

variable {n N : ℕ}

lemma loose_initial (n N : ℕ) :
    Icc 1 (distance n N) ⊆ looseLabels n N := by
  intro x hx
  rw [mem_Icc,distance] at hx
  simp only [looseLabels,mem_filter,mem_Icc,mem_erase,mem_Ioc]
  omega

lemma loose_many (n N : ℕ) : distance n N ≤ (looseLabels n N).card := by
  simpa using card_le_card (loose_initial n N)

lemma quote_prior (hN : N < n) : quoteWork n N ≤ priorPrice n N := by
  let m := N/2
  let k := parts n m
  have h := quote_min hN (show m ≤ N by unfold m; omega)
  apply le_trans h
  apply min_le_min
  · have hl := loose_many n N
    rw [distance,min_comm N] at hl
    have hc := (complexity (show 0 < n by omega) (n-N-1) (seed n (n-N-1))).2
    apply (hc.trans (min_le_right _ _)).trans
    rw [show n-(n-N-1)-1 = N by omega,priorWords]
    exact sum_le_sum_of_subset (range_mono (by omega))
  · exact tree_packed n N m k ((N-m)/k) le_rfl (Nat.div_mul_le_self _ _)

theorem compare_budgets (hN : N < n) :
    tested n N ≤ priorPrice n N ∧ effort n N ≤ 2*priorPrice n N :=
  ⟨(Cover.checks_le _ _ _).trans (quote_prior hN),
    ((Cover.paid_le _ _ _).trans (min_le_left _ _)).trans (Nat.mul_le_mul_left _ (quote_prior hN))⟩

lemma prior_lower (n N : ℕ) : 2^(distance n N/2) ≤ priorPrice n N := by
  apply le_min
  · have h1 := (loose_initial n N).trans (show looseLabels n N ⊆ _ from filter_subset _ _)
    have hh : (Icc 1 (distance n N)).powerset ⊆
        ball (Icc 1 (min N (n/2))) (looseLabels n N).card := by
      intro A hA
      have hs := mem_powerset.mp hA
      exact mem_ball.mpr ⟨hs.trans h1,card_le_card (hs.trans (loose_initial _ _))⟩
    have hu := card_le_card hh
    rw [card_powerset,card_ball,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at hu
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2)).trans hu
  · apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_le_div_right (show distance n N ≤ N from min_le_left _ _) : distance n N/2 ≤ N/2))
    unfold priorBlocks
    apply Nat.le_mul_of_pos_right
    have hp : 0 < 2^parts n (N/2)-1 :=
      Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by unfold parts; omega))
    positivity

theorem exponential_saving (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      2^(d/3) * ((n+1)^s * effort n N)^k ≤ priorPrice n N := by
  filter_upwards [uniform_overhead s (k*8),eventually_ge_atTop 24] with d h hd n N he
  apply le_trans _ (prior_lower _ _)
  rw [he]
  by_contra! hgt
  have hh := Nat.pow_lt_pow_left hgt (by decide : 8 ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at hh
  have hu := hh.trans_le (Nat.mul_le_mul_left _ (h n N he))
  rw [← pow_add] at hu
  exact not_le_of_gt hu (Nat.pow_le_pow_right (by decide) (by omega))
end Gap361

namespace Gap361.Large
open Filter
variable {n N d r : ℕ}

def logCap (N : ℕ) := 4*Nat.log 2 N + 8
def highCut (N : ℕ) := 642 * logCap N * N
def closed (n N : ℕ) := min N (max (tri (n-1)) (N/q n+(q n-2)))

lemma q_log (hn : 0 < n) (ht : tri (n-1) < N) : q n ≤ logCap N := by
  have hl := tri_cut ht
  have hN : 0 < N := by omega
  have hu : n ≤ N^2 := by nlinarith
  have hs : N^2 < 2^((Nat.log 2 N+1)*2) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N) (by decide)
  have h := Nat.log_lt_of_lt_pow hn.ne' (hu.trans_lt hs)
  exact (q_bound hn).trans (by unfold qcap logCap; omega)

lemma log_room (hr : 64 ≤ r) : 2048*(32*(4*r+8))^4 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hs : (32*(4*(r+1)+8))^4 ≤ 2*(32*(4*r+8))^4 := by
      have ha := Nat.pow_le_pow_left
        (show 8*(32*(4*(r+1)+8)) ≤ 9*(32*(4*r+8)) by omega) 4
      rw [mul_pow,mul_pow 9] at ha
      norm_num at ha
      omega
    rw [pow_succ 2 r]
    omega

lemma easy_room (hN : 2^64 ≤ N) : 2048*(32*logCap N)^4 ≤ N :=
  (log_room (Nat.le_log_of_pow_le (by decide : 1 < 2) hN)).trans
    (Nat.pow_log_le_self _ (by omega))

lemma free_old (h : oldQuote n N = 0) : effort n N = 0 := by
  have hh := (Cover.paid_le n N (start n N)).trans (min_le_left _ _)
  have he := Nat.eq_zero_of_le_zero ((hybrid_le n N).trans h.le)
  rw [quote_eq,he,Nat.zero_min,mul_zero] at hh
  exact Nat.eq_zero_of_le_zero hh

theorem free_large (hw : regime n N) : effort n N = 0 := by
  by_cases h : n ≤ N
  · exact cost_above h
  have hh := (Cover.paid_le n N (start n N)).trans (min_le_left _ _)
  have he : hybridQuote n N = 0 := by
    cases e : special n N with
    | none => exact ((remaining e).2.1 hw).elim
    | some z => simp [hybridQuote,settled,e]
  rw [quote_eq,he,Nat.zero_min,mul_zero] at hh
  exact Nat.eq_zero_of_le_zero hh

theorem high_band (hN : 2^64 ≤ N) (hn : highCut N ≤ n) :
    F n N = closed n N ∧ effort n N = 0 := by
  have h0 : N < n := by
    unfold highCut logCap at hn
    nlinarith
  by_cases ht : N ≤ tri (n-1)
  · have hc : direct n N (n-N-1) := .inr (.inl ht)
    refine ⟨?_,free_old (by simp [oldQuote,hc])⟩
    have hl := low_tri (show 0 < n by omega) N
    have hu := full_cap (show 0 < n by omega) h0
    unfold closed
    omega
  have hq := q_log (show 0 < n by omega) (lt_of_not_ge ht)
  have hw : regime n N :=
    ⟨(Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 hq) 4)).trans
      (easy_room hN), (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 642 hq)).trans hn⟩
  refine ⟨?_,free_large hw⟩
  have hu := full_cap (show 0 < n by omega) h0
  have he := exact_large (show 0 < n by omega) hw
  unfold closed
  unfold arithmetic at he
  omega

theorem high_asymptotic :
    ∀ᶠ N : ℕ in atTop, ∀ n ≥ highCut N, F n N = closed n N ∧ effort n N = 0 := by
  filter_upwards [eventually_ge_atTop (2^64)] with N hN _ hn
  exact high_band hN hn

theorem kernel_log (he : 0 < effort n N) (hd : 2^64 ≤ distance n N) :
    n < highCut (distance n N) := by
  have hN := (kernel_size he).1
  have hb := (search_gap hN).1.resolve_left (Nat.ne_of_gt he)
  unfold distance at hd ⊢
  rcases le_total N (n-N-1) with hh|hh
  · rw [min_eq_left hh]
    exact lt_of_not_ge fun h => (Nat.ne_of_gt he) (high_band (by omega) h).2
  rw [min_eq_right hh]
  apply hb.trans_le
  unfold budget highCut logCap
  exact Nat.mul_le_mul_right _ (by omega)

end Gap361.Large

namespace Gap361
open Finset Filter Stair
variable {n N d k p : ℕ}

def edgeWork (n N k : ℕ) := work (n.gcd k) (gridSize n N k)
def boundaryWork (n N : ℕ) :=
  (∑ k ∈ Icc 1 10, (edgeWork n N k + edgeWork n N (k+1))) + edgeWork n N (prime n-1)

def auxiliary (n N : ℕ) := if (special n N).isSome then 0 else 1 + boundaryWork n N
def totalWork (n N : ℕ) := auxiliary n N + effort n N

lemma edge_bound (hN : N < n) (hk : 0 < k) : edgeWork n N k ≤ 2^(k-1) := by
  have ht := grid_small (by omega : 0 < n) hN k
  have hh := (work_bound ht (le_refl _)).trans (min_le_right _ _)
  rw [treePrice,Nat.sub_self,cap_zero,mul_one] at hh
  have := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem boundary_bound (hN : N < n) : boundaryWork n N ≤ 3069 + (n+1)^2 := by
  have hn : 0 < n := by omega
  have hp := (prime_spec hn).1.two_le
  unfold boundaryWork
  apply Nat.add_le_add
  · have he : ∑ k ∈ Icc 1 10, (2^(k-1)+2^k : ℕ) = 3069 := by decide +kernel
    rw [← he]
    apply sum_le_sum
    intro k hk
    have h1 := (mem_Icc.mp hk).1
    exact Nat.add_le_add (edge_bound hN h1) (by simpa using edge_bound hN (Nat.succ_pos k))
  · exact (edge_bound hN (show 0 < prime n-1 by omega)).trans
      ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)).trans (prime_polynomial hn))

lemma free_special (h : (special n N).isSome = true) : totalWork n N = 0 := by
  have h1 : hybridQuote n N = 0 := by simp [hybridQuote,settled,h]
  have h2 := (Cover.paid_le n N (start n N)).trans (min_le_left _ _)
  rw [quote_eq,h1,Nat.zero_min,mul_zero] at h2
  rw [totalWork,auxiliary,if_pos h,zero_add]
  exact Nat.eq_zero_of_le_zero h2

lemma needs_search (h : 0 < totalWork n N) : special n N = none := by
  cases he : special n N with
  | none => rfl
  | some z =>
    have := free_special (n:=n) (N:=N) (by simp [he])
    omega

theorem new_kernel (h : 0 < totalWork n N) :
    N < n ∧ n ≤ 180*(distance n N)^2 ∧
      (2^64 ≤ distance n N → n < Large.highCut (distance n N)) := by
  obtain ⟨hN,hl,hd⟩ := remaining (needs_search h)
  have hn : 0 < n := by omega
  have ht : tri (n-1) < N := lt_of_not_ge fun he => hd (.inr (.inl he))
  have hb := residual_size hn (b:=n-N-1) (lt_of_not_ge fun he => hd (.inl he))
  have hx := Large.tri_cut ht
  let b := n-N-1
  change n < (24*Nat.log 2 b + 156)*b at hb
  have h1 : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hb
    omega
  refine ⟨hN,?_⟩
  change n ≤ 180*(min N b)^2 ∧ (2^64 ≤ min N b → n < Large.highCut (min N b))
  rcases le_total N b with he|he
  · rw [min_eq_left he]
    refine ⟨by nlinarith,?_⟩
    intro hu
    have hq := Large.q_log hn ht
    apply lt_of_not_ge
    intro h'
    exact hl ⟨(Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 hq) 4)).trans
      (Large.easy_room hu), (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 642 hq)).trans h'⟩
  rw [min_eq_right he]
  have hlog := Nat.log_le_self 2 b
  refine ⟨by nlinarith [Nat.mul_le_mul_right b hlog,Nat.mul_le_mul_right b h1],fun _ => hb.trans_le ?_⟩
  unfold Large.highCut Large.logCap
  exact Nat.mul_le_mul_right _ (by omega)

theorem total_comparison (hN : N < n) :
    totalWork n N ≤ 3070 + (n+1)^2 + 2*priorPrice n N := by
  apply Nat.add_le_add _ (compare_budgets hN).2
  have := boundary_bound hN
  rw [auxiliary]
  split <;> omega

theorem total_subexponential (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      ((n+1)^s * totalWork n N)^k ≤ 2^d := by
  filter_upwards [uniform_overhead s (k*2), Cover.polynomial_discount ((3*s+7)*(k*2)),
    eventually_ge_atTop 180,eventually_ge_atTop (k*2)] with d hh hp hd hk n N he
  rcases Nat.eq_zero_or_pos (totalWork n N) with h|h
  · rw [h,mul_zero]
    rcases Nat.eq_zero_or_pos k with rfl|h'
    · rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide)
    · rw [zero_pow h'.ne']; exact Nat.zero_le _
  have hb := new_kernel h
  have hl := hb.2.1
  rw [he] at hl
  have hu : n+1 ≤ (d+1)^3 := by nlinarith [Nat.mul_le_mul_right (d^2) hd]
  have ha : auxiliary n N ≤ (d+1)^7 := by
    have h1 := boundary_bound hb.1
    have h2 : auxiliary n N ≤ 3070+(n+1)^2 := by rw [auxiliary];split <;> omega
    have h3 := Nat.pow_le_pow_left hu 2
    rw [← pow_mul] at h3
    have h4 : 3070 ≤ (d+1)^6 := by
      exact (by decide : 3070 ≤ (180+1)^6).trans (Nat.pow_le_pow_left (by omega) _)
    rw [show 7 = 6+1 by rfl,pow_succ]
    nlinarith [Nat.mul_le_mul_left ((d+1)^6) (by omega : 2 ≤ d+1)]
  rw [totalWork,mul_add]
  refine Cover.add_price ?_ (hh n N he) hk
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hu s) ha) _).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact hp

theorem total_saving (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      2^(d/3) * ((n+1)^s * totalWork n N)^k ≤ priorPrice n N := by
  filter_upwards [total_subexponential s (k*8),eventually_ge_atTop 24] with d h hd n N he
  apply le_trans _ (prior_lower _ _)
  rw [he]
  by_contra! hgt
  have hh := Nat.pow_lt_pow_left hgt (by decide : 8 ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at hh
  have hu := hh.trans_le (Nat.mul_le_mul_left _ (h n N he))
  rw [← pow_add] at hu
  exact not_le_of_gt hu (Nat.pow_le_pow_right (by decide) (by omega))
end Gap361

namespace Gap361.Probe
open Finset Cover Filter
variable {n N d s k : ℕ}

def work (n N : ℕ) :=
  auxiliary n N + ((if buildCover n N then fee n N else 0) + volume n N)

lemma comparator_eq (n N : ℕ) : comparator n N = priorPrice n N := by
  simp only [comparator,coeff_eq,priorPrice,priorWords,priorBlocks,looseLabels,binTail]

lemma base_le (hN : N < n) : baseline n N ≤ comparator n N := by
  rw [comparator_eq]
  exact (compare_budgets hN).1

theorem finite_comparison (hN : N < n) :
    volume n N ≤ priorPrice n N ∧
    work n N ≤ 3070+(n+1)^2 + 2*priorPrice n N := by
  have hh := (cost_bounds hN (base_le hN)).2
  rw [comparator_eq] at hh
  have h1 := boundary_bound hN
  have h2 : auxiliary n N ≤ 3070+(n+1)^2 := by rw [auxiliary];split <;> omega
  refine ⟨hh,?_⟩
  rw [work]
  split
  next h =>
    have h3 := ((build_iff n N).mp h).2.trans (quote_prior hN)
    omega
  · omega

theorem twice (hN : N < n) : work n N ≤ 2*totalWork n N := by
  have h := (cost_bounds hN (base_le hN)).1
  unfold baseline at h
  unfold work totalWork effort paid
  omega

theorem kernel (h : 0 < work n N) :
    N < n ∧ n ≤ 180*(distance n N)^2 ∧
      (2^64 ≤ distance n N → n < Large.highCut (distance n N)) := by
  have hN : N < n := by
    by_contra! hm
    have ha : (special n N).isSome = true := by simp [special,hm.not_gt]
    have hb : quoteWork n N = 0 := by rw [quote_eq,hybrid_zero hm,Nat.zero_min]
    have ht : settled n N = true := by simp [settled,ha]
    simp [work,auxiliary,ha,buildCover,hb,volume,tryLevels,ht,cost] at h
  have h1 := twice hN
  exact new_kernel (by omega)

lemma absorb (s : ℕ) (hN : N < n) :
    (n+1)^s * work n N ≤ (n+1)^(s+1) * totalWork n N := by
  rw [pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ ((twice hN).trans (Nat.mul_le_mul_right _ (by omega)))

theorem subexponential (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      ((n+1)^s * work n N)^k ≤ 2^d := by
  filter_upwards [total_subexponential (s+1) k,eventually_gt_atTop 0] with d h hd n N e
  have hN : N < n := by unfold distance at e;omega
  exact (Nat.pow_le_pow_left (absorb s hN) k).trans (h n N e)

theorem saving (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      2^(d/3) * ((n+1)^s * work n N)^k ≤ priorPrice n N := by
  filter_upwards [total_saving (s+1) k,eventually_gt_atTop 0] with d h hd n N e
  have hN : N < n := by unfold distance at e;omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (absorb s hN) k)).trans (h n N e)

theorem eventually_funded :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d → 2*baseline n N ≤ comparator n N := by
  filter_upwards [total_saving 0 1,eventually_ge_atTop 3] with d h hd n N e
  have h0 : baseline n N ≤ totalWork n N := by
    unfold baseline totalWork effort paid
    omega
  have h1 : 2 ≤ 2^(d/3) := Nat.le_self_pow (by omega : d/3 ≠ 0) _
  have h2 := h n N e
  rw [pow_zero,one_mul,pow_one] at h2
  rw [comparator_eq]
  exact (Nat.mul_le_mul h1 h0).trans h2

theorem output_sensitive :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      volume n N ≤ 2 * min (baseline n N) (tariff n N) := by
  filter_upwards [eventually_funded,eventually_gt_atTop 0] with d h hd n N he
  exact active_bound (by unfold distance at he;omega) (h n N he)

theorem level_bound {K B : ℕ} (hN : N < n) (hc : 2*baseline n N ≤ comparator n N)
    (hk : excess n N ≤ K) (hb : ∀ j ∈ Icc 1 (2*K+1), rate n N j ≤ B) :
    volume n N ≤ 2 * ((2*Nat.log 2 (K+1)+1) * B) := by
  obtain ⟨he,hs⟩ := path_spec hN
  have h1 : tariff n N ≤ ∑ _ ∈ path n N, B := by
    apply sum_le_sum
    intro j hj
    exact hb _ ((Icc_subset_Icc (le_refl 1) (by omega : 2*excess n N+1 ≤ 2*K+1)) (hs hj))
  rw [sum_const,smul_eq_mul,he] at h1
  have h2 : Nat.log 2 (excess n N+1) ≤ Nat.log 2 (K+1) := Nat.log_mono_right (Nat.succ_le_succ hk)
  apply (active_bound hN hc).trans
  exact Nat.mul_le_mul_left _ (((min_le_right _ _).trans h1).trans
    (Nat.mul_le_mul_right _ (by omega)))

theorem first (hN : N < n) (hc : 2*baseline n N ≤ comparator n N)
    (he : F n N = start n N) :
    calls n N ≤ 1 ∧ volume n N ≤ 2*rate n N 1 := by
  have hh : excess n N ≤ 0 := by simp [excess,he]
  have h1 := calls_bound hN
  have h2 := level_bound (K:=0) (B:=rate n N 1) hN hc hh (by
    intro j hj;rw [show j=1 by have := mem_Icc.mp hj;omega])
  simp [Nat.eq_zero_of_le_zero hh] at h1 h2
  exact ⟨h1,h2⟩

end Gap361.Probe

namespace Gap361.Probe
open Finset Cover Filter
variable {n N : ℕ}

def packedVolume (n N : ℕ) :=
  cost (tests n N) (tryLevels n N).2 + if (tryLevels n N).1 = none then baseline n N else 0

def packedWork (n N : ℕ) :=
  auxiliary n N + ((if buildCover n N then fee n N else 0) + packedVolume n N)

theorem packed_bound (hN : N < n) :
    packedVolume n N ≤ (2*n)*volume n N ∧ packedWork n N ≤ (2*n)*work n N := by
  have hv : cost (tests n N) (tryLevels n N).2 ≤ 2*n*cost (rate n N) (tryLevels n N).2 := by
    rw [cost,cost,Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    have hh := (mem_Icc.mp ((path_spec hN).2 ((probe_spec hN).1 hj))).2
    have ha := start_le hN
    have hb := full_cap (show 0 < n by omega) hN
    unfold excess at hh
    exact (tests_le n N j).trans (Nat.mul_le_mul_right _ (by omega))
  have hl (b : ℕ) : b ≤ 2*n*b := Nat.le_mul_of_pos_left b (by omega)
  have h : packedVolume n N ≤ 2*n*volume n N := by
    rw [packedVolume,volume,Nat.mul_add]
    exact Nat.add_le_add hv (hl _)
  refine ⟨h,?_⟩
  rw [packedWork,work,Nat.mul_add,Nat.mul_add (2*n)]
  exact Nat.add_le_add (hl _) (Nat.add_le_add (hl _) h)

theorem packed_saving (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      2^(d/3) * ((n+1)^s * packedWork n N)^k ≤ priorPrice n N := by
  filter_upwards [saving (s+2) k,eventually_gt_atTop 0] with d h hd n N he
  have hN : N < n := by unfold distance at he;omega
  apply le_trans _ (h n N he)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ ((packed_bound hN).2.trans
    (Nat.mul_le_mul_right _ (by nlinarith)))

theorem packed_subexponential (s k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n N, distance n N = d →
      ((n+1)^s * packedWork n N)^k ≤ 2^d := by
  filter_upwards [subexponential (s+2) k,eventually_gt_atTop 0] with d h hd n N he
  have hN : N < n := by unfold distance at he;omega
  apply le_trans _ (h n N he)
  apply Nat.pow_le_pow_left
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ ((packed_bound hN).2.trans
    (Nat.mul_le_mul_right _ (by nlinarith)))

end Gap361.Probe

namespace Gap361.Probe
theorem odd_free {n N : ℕ} (hn : n%2=1) (h : n ≤ 2*N+1) : work n N = 0 := by
  by_contra! hw
  have hN := (kernel (Nat.pos_of_ne_zero hw)).1
  have ht := twice hN
  rw [free_special (by simp [special,hN,hn,h])] at ht
  omega

theorem upper_half_free {c : ℝ} (hc : 1/2 ≤ c) {n : ℕ} (hn : n%2=1) :
    work n ⌊c*n⌋₊ = 0 := odd_free hn (Half.upper_half hc _)

end Gap361.Probe

namespace Gap361.Cover
open Finset Filter

def greedyLower (n N : ℕ) : ℕ :=
  if n ≤ N then N-(n+1)/2 else
    ((family n N).biUnion fun C => range (hints n C).card).card

def labelUpper (n N : ℕ) : ℕ :=
  if n ≤ N then N-(n+1)/2 else
    ((family n N).biUnion fun C => range (C.image (label n)).card).card

variable {n N : ℕ}

theorem enclose (hn : 0 < n) (N : ℕ) :
    greedyLower n N ≤ F n N ∧ F n N ≤ labelUpper n N := by
  rcases le_or_gt n N with h|h
  · simp [greedyLower,labelUpper,h,above hn h]
  rw [greedyLower,labelUpper,if_neg (not_le.mpr h),if_neg (not_le.mpr h)]
  constructor
  · apply le_trans _ (card_range (F n N)).le
    apply card_le_card
    intro i hi
    obtain ⟨C,hC,hi⟩ := mem_biUnion.mp hi
    exact range_mono (hints_lower h (family_sparse h hC).1) hi
  · obtain ⟨S,hs,hg,he⟩ := attained hn N
    obtain ⟨C,hC,hsc⟩ := family_covers h hs hg
    have ht := card_le_card (image_mono (label n) hsc)
    rw [labels_card h hs hg,he] at ht
    apply le_trans ht
    apply le_trans (card_range _).ge
    exact card_le_card (subset_biUnion_of_mem (fun D => range (D.image (label n)).card) hC)

theorem enclosure_width {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N,
      (labelUpper n N : ℝ) - greedyLower n N ≤ ε*n := by
  filter_upwards [loss_uniform he] with n h N
  rcases le_or_gt n N with hN|hN
  · simp only [labelUpper,greedyLower,if_pos hN,sub_self]
    positivity
  have hv : labelUpper n N ≤ greedyLower n N + ⌊ε*n⌋₊ := by
    rw [labelUpper,if_neg (not_le.mpr hN)]
    apply le_trans _ (card_range _).le
    apply card_le_card
    intro i hi
    obtain ⟨C,hC,hi⟩ := mem_biUnion.mp hi
    have hc : (hints n C).card ≤ greedyLower n N := by
      rw [greedyLower,if_neg (not_le.mpr hN)]
      exact (card_range _).ge.trans (card_le_card
        (subset_biUnion_of_mem (fun D => range (hints n D).card) hC))
    have hd := Nat.le_floor (h N hN C hC)
    unfold loss at hd
    exact range_mono (by omega : (C.image (label n)).card ≤ greedyLower n N + ⌊ε*n⌋₊) hi
  have hu := (Nat.cast_le (α:=ℝ)).mpr hv
  rw [Nat.cast_add] at hu
  linarith [Nat.floor_le (show 0 ≤ ε*n by positivity)]

end Gap361.Cover

noncomputable def OMA.answer (c : ℝ) (n : ℕ) : ℕ :=
  Gap361.Probe.solve n ⌊c * n⌋₊

/-- Equality with the finite sum of threshold bits described above. -/
theorem OMA.finite_formula (c : ℝ) (n : ℕ) :
    OMA.answer c n = Gap361.value n ⌊c * n⌋₊ :=
  (Gap361.Probe.solve_exact n ⌊c * n⌋₊).symm.trans (Gap361.exact_value _ _)

theorem OMA.unconditional (c : ℝ) :
    Erdos361.subsetSumAvoidanceNumber c = OMA.answer c := by
  funext n
  exact Gap361.Probe.solve_exact n ⌊c * n⌋₊

theorem OMA.solution : Erdos361.erdos_361.answer = OMA.answer → type_of% @Erdos361.erdos_361 := by
  intro h
  rw [h]
  exact fun c _ => OMA.unconditional c
