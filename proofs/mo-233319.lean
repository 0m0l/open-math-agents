import OMAStatements.S_mo_233319

/-!
# A non-polynomial union-closed intersection threshold

Source: https://mathoverflow.net/questions/233319
Credit: @Cameron-Lyons

The counterexample is c = 14. Write M(k) for the extremal size below the
threshold. Subtract from M(k) the number of subsets of a (k+3)-set whose
complements have size at most three. If M were polynomial, the resulting
function would be nonnegative of degree at most two. Its values at 0, 1,
and 2 force a negative value at 12.

This proof uses @DTitovAI's conditional disproof, compression and search
ideas, with the desk references below. In particular note #1982928 gives
the residual pair bound, the small range of ground sizes and a proposed
projection search with symmetry. Here the finite bound is proved in Lean
using pair covers and two nested decision trees.

* Extremal reduces the problem to 35 rows separated on 6 to 10 points.
* Sieve14 encodes rows and families by natural numbers. Layout and Model
  put a smallest row last among the coordinates, maximizing the code of
  the outside traces. Ready gives the invariant at a search node.
* The first tree selects nonempty outside traces in decreasing order.
  Charges to pairs bound the possible contributions of entire groups
  of traces. A second tree on individual rows suffices at the remaining
  leaves. The cut and tree checkers have one-sided soundness proofs.
* Each hexadecimal numeral following certify is a certificate. Low bits
  are read first. The kernel checks each run and the reference list
  allows short subtrees to be checked separately.
-/

/-! The polynomial obstruction and the compression lemma below are due to @DTitovAI.
The note numbers refer to the public problem desk for mo-233319. -/

-- uses note #1804243
namespace Extremal
open Finset
open OMA.S_mo_233319
abbrev Fam := Finset (Finset ℕ)
def Closed (F : Fam) := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def up (F : Fam) (S : Finset ℕ) : Fam := F.filter (S ⊆ ·)
def Safe (F : Fam) (k : ℕ) := ∀ S : Finset ℕ, k ≤ S.card → (up F S).card ≤ 13
def col (F : Fam) (i : ℕ) := F.filter (i ∈ ·)

lemma union_big {F G : Fam} (h : Closed F) (g : G ⊆ F) (ne : G.Nonempty) :
    G.biUnion id ∈ F := by
  induction G using Finset.induction_on with
  | empty => simp at ne
  | @insert x G hx ih =>
    rw [biUnion_insert]
    rcases G.eq_empty_or_nonempty with rfl|hn
    · simpa using g (mem_insert_self x ∅)
    · exact h _ (g (mem_insert_self _ _)) _ (ih ((subset_insert _ _).trans g) hn)

lemma drop_one {F : Fam} (h : Closed F) {W : Finset ℕ}
    (sep : Set.InjOn (col F) W) (hw : 2 ≤ W.card) :
    ∃ i ∈ W, (up F W).card < (up F (W.erase i)).card := by
  obtain ⟨i,hi,hm⟩ := W.exists_min_image (fun j => (col F j).card)
    (card_pos.mp (by omega))
  refine ⟨i,hi,card_lt_card ⟨?_,?_⟩⟩
  · intro A ha
    obtain ⟨a,b⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨a,(erase_subset _ _).trans b⟩
  · let H := F.filter (fun A => i ∉ A)
    let B := H.biUnion id
    have incl : W.erase i ⊆ B := by
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have hn : ¬ col F j ⊆ col F i := fun hs =>
        hne (sep hj' hi (eq_of_subset_of_card_le hs (hm j hj')))
      obtain ⟨A,ha,na⟩ := not_subset.mp hn
      obtain ⟨a,b⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨a,fun e => na (mem_filter.mpr ⟨a,e⟩)⟩,b⟩
    have hH : H.Nonempty := by
      have hp : 0 < (W.erase i).card := by rw [card_erase_of_mem hi]; omega
      obtain ⟨j,hj⟩ := card_pos.mp hp
      obtain ⟨A,ha,_⟩ := mem_biUnion.mp (incl hj)
      exact ⟨A,ha⟩
    have hb : B ∈ F := union_big h (filter_subset _ _) hH
    intro hsub
    have hiB := (mem_filter.mp (hsub (show B ∈ up F (W.erase i) from
        mem_filter.mpr ⟨hb,incl⟩))).2 hi
    obtain ⟨A,ha,ia⟩ := mem_biUnion.mp hiB
    exact (mem_filter.mp ha).2 ia

lemma width {F : Fam} {k : ℕ} (hk : 0 < k) (h : Closed F) (s : Safe F k)
    (W : Finset ℕ) (sep : Set.InjOn (col F) W) (incl : W ⊆ F.biUnion id) :
    W.card ≤ k + 12 := by
  suffices ∀ V : Finset ℕ, V ⊆ W → k ≤ V.card →
      V.card + (up F V).card ≤ k + 13 by
    by_cases hw : k ≤ W.card
    · have hn : F.Nonempty := by
        obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le hk hw)
        obtain ⟨A,a,_⟩ := mem_biUnion.mp (incl hi)
        exact ⟨A,a⟩
      have hp : 0 < (up F W).card := card_pos.mpr
        ⟨_,mem_filter.mpr ⟨union_big h Subset.rfl hn,incl⟩⟩
      have := this W Subset.rfl hw
      omega
    · omega
  intro V
  induction V using Finset.strongInductionOn
  · rename_i V ih
    intro hs hv
    by_cases eq : k = V.card
    · have := s V hv
      omega
    obtain ⟨i,hi,he⟩ := drop_one h (sep.mono hs) (by omega)
    have hc := card_erase_of_mem hi
    have ha := ih (V.erase i) (erase_ssubset hi) ((erase_subset i V).trans hs) (by omega)
    omega

-- uses note #1804251
lemma small {F : Fam} {k : ℕ} (h : Closed F) (s : Safe F k)
    (sz : ∀ A ∈ F, k ≤ A.card) {T : Finset ℕ} (ht : F.Shatters T) :
    T.card ≤ 3 := by
  obtain ⟨A,ha,he⟩ := ht (empty_subset T)
  have hh : (up F A).Shatters T := by
    intro V hv
    obtain ⟨B,hb,hb'⟩ := ht hv
    exact ⟨A ∪ B, mem_filter.mpr ⟨h _ ha _ hb, subset_union_left⟩, by
      rw [inter_union_distrib_left,he,empty_union,hb']⟩
  have hc := card_image_le (s := up F A) (f := fun U => T ∩ U)
  rw [shatters_iff.mp hh, card_powerset] at hc
  by_contra! h4
  have : 2^4 ≤ 2^T.card := Nat.pow_le_pow_right (by decide) h4
  have := s A (sz A ha)
  omega

def bound (n : ℕ) := ∑ j ∈ range 4, n.choose j

lemma size_le {F : Fam} {k : ℕ} (hk : 0 < k) (h : Closed F) (s : Safe F k)
    (sz : ∀ A ∈ F, k ≤ A.card) : F.card ≤ bound (k+12) := by
  let U := F.biUnion id
  let pick := Function.invFun (col F)
  let W := U.image (fun i => pick (col F i))
  have rp (i : ℕ) : col F (pick (col F i)) = col F i :=
    Function.invFun_eq ⟨i,rfl⟩
  have move {i A} (ha : A ∈ F) : pick (col F i) ∈ A ↔ i ∈ A := by
    have h0 := Finset.ext_iff.mp (rp i) A
    unfold col at h0
    rw [mem_filter,mem_filter,and_iff_right ha,and_iff_right ha] at h0
    exact h0
  have wi : W ⊆ F.biUnion id := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨A,ha,ia⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨A,ha,(move ha).mpr ia⟩
  have wc : W.card ≤ k+12 := by
    apply width hk h s W _ wi
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [rp i,rp j] at hab
    rw [hab]
  let G := F.image (fun A => W ∩ A)
  have cg : G.card = F.card := by
    apply card_image_iff.mpr
    intro A ha B hb he
    ext i
    by_cases hi : i ∈ U
    · have hp : pick (col F i) ∈ W := mem_image_of_mem _ hi
      simpa [hp,move ha,move hb] using Finset.ext_iff.mp he (pick (col F i))
    · exact iff_of_false (fun hiA => hi (mem_biUnion.mpr ⟨A,ha,hiA⟩))
        (fun hiB => hi (mem_biUnion.mpr ⟨B,hb,hiB⟩))
  rw [← cg]
  apply (card_le_card_shatterer G).trans
  have cov : G.shatterer ⊆ (range 4).biUnion (fun j => W.powersetCard j) := by
    intro T ht
    have ht' := mem_shatterer.mp ht
    obtain ⟨X,hx,tx⟩ := ht'.exists_superset
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    have tw := tx.trans inter_subset_left
    have tf : F.Shatters T := by
      intro S hs
      obtain ⟨Y,hy,ty⟩ := ht' hs
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
      exact ⟨B,hb,by rwa [← inter_assoc,inter_eq_left.mpr tw] at ty⟩
    exact mem_biUnion.mpr ⟨T.card,mem_range.mpr (by have := small h s sz tf; omega),
      mem_powersetCard.mpr ⟨tw,rfl⟩⟩
  apply ((card_le_card cov).trans card_biUnion_le).trans
  exact sum_le_sum fun j _ => by rw [card_powersetCard]; exact Nat.choose_le_choose j wc

lemma works_big (k : ℕ) (hk : 0 < k) : Works 14 k (bound (k+12)+1) := by
  intro F h hu
  let G := F.filter (fun A => k ≤ A.card)
  have hc : Closed G := by
    intro A ha B hb
    obtain ⟨a,u⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h _ a _ (mem_filter.mp hb).1,
      le_trans u (card_le_card subset_union_left)⟩
  by_contra bad
  have hs : Safe G k := by
    intro S hS
    by_contra! gt
    obtain ⟨T,ht,cc⟩ := exists_subset_card_eq (show 14 ≤ (up G S).card by omega)
    exact bad ⟨T,(ht.trans (filter_subset _ _)).trans (filter_subset _ _),
      cc,S,hS,fun A ha => (mem_filter.mp (ht ha)).2⟩
  exact Nat.not_succ_le_self _ (hu.trans (size_le hk hc hs fun A a => (mem_filter.mp a).2))

-- uses note #1804259
lemma bound_rec (n : ℕ) : 6 * bound (n+3) = n^3 + 9*n^2 + 32*n + 48 := by
  simp only [bound, sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right]
  have c1 := Nat.choose_succ_right_eq (n+3) 1
  have c2 := Nat.choose_succ_right_eq (n+3) 2
  simp at c1 c2
  nlinarith

lemma avoid {F : Fam} {s k : ℕ} (h : Closed F) (sz : ∀ A ∈ F, k ≤ A.card)
    (hs : Safe F k) (hw : Works 14 k s) : F.card < s := by
  by_contra! hh
  have eq : F.filter (fun A => k ≤ A.card) = F := filter_eq_self.mpr sz
  obtain ⟨T,ht,hc,S,hS,ha⟩ := hw F h (by rwa [eq])
  have inc : T ⊆ up F S := fun A a => mem_filter.mpr ⟨ht a, ha A a⟩
  have := (card_le_card inc).trans (hs S hS)
  omega

lemma lower {s k : ℕ} (hw : Works 14 k s) : bound (k+3) < s := by
  let U := range (k+3)
  let F := U.powerset.filter (fun A => k ≤ A.card)
  have hu : U.card = k+3 := card_range _
  have sf : ∀ A ∈ F, A ⊆ U := fun A a => mem_powerset.mp (mem_filter.mp a).1
  have sz : ∀ A ∈ F, k ≤ A.card := fun A a => (mem_filter.mp a).2
  have hc : Closed F := by
    intro A a B b
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (sf A a) (sf B b)),
      le_trans (sz A a) (card_le_card subset_union_left)⟩
  have hs : Safe F k := by
    intro S hS
    by_cases hh : S ⊆ U
    · have hi : Set.MapsTo (fun A => U \ A) (up F S) (U \ S).powerset :=
        fun A a => mem_powerset.mpr (sdiff_subset_sdiff_right _ (mem_filter.mp a).2)
      have inj : Set.InjOn (fun A => U \ A) (up F S) := by
        intro A a B b he
        simpa only [Finset.sdiff_sdiff_eq_self (sf A (mem_filter.mp a).1),
          Finset.sdiff_sdiff_eq_self (sf B (mem_filter.mp b).1)] using congrArg (fun X => U \ X) he
      apply (card_le_card_of_injOn _ hi inj).trans
      rw [card_powerset,card_sdiff_of_subset hh,hu]
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show k + 3 - S.card ≤ 3 by omega)) (by decide)
    · have e : up F S = ∅ := eq_empty_iff_forall_notMem.mpr fun A a =>
        hh ((mem_filter.mp a).2.trans (sf A (mem_filter.mp a).1))
      simp [e]
  apply lt_of_le_of_lt _ (avoid hc sz hs hw)
  let G := (range 4).biUnion fun j => U.powersetCard j
  have count : G.card = bound (k+3) := by
    unfold G
    rw [card_biUnion]
    · simp only [card_powersetCard,hu,bound]
    · apply Finset.pairwiseDisjoint_iff.mpr
      rintro i _ j _ ⟨A,ha⟩
      exact (mem_powersetCard.mp (mem_inter.mp ha).1).2.symm.trans
        (mem_powersetCard.mp (mem_inter.mp ha).2).2
  have props {A} (a : A ∈ G) : A ⊆ U ∧ A.card < 4 := by
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp a
    exact ⟨(mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2 ▸ mem_range.mp hj⟩
  rw [← count]
  apply card_le_card_of_injOn (fun A => U \ A)
  · intro A a
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      by rw [card_sdiff_of_subset (props a).1,hu]; have := (props a).2; omega⟩
  · intro A a B b he
    simpa only [Finset.sdiff_sdiff_eq_self (props a).1,Finset.sdiff_sdiff_eq_self (props b).1]
      using congrArg (fun X => U \ X) he

def demo : Fam :=
  {{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
   {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3},
   {0,1,4},{2,3,4},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}

-- uses note #1804270
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma one {s : ℕ} (hw : Works 14 1 s) : 22 < s := by
  have hc : Closed demo := by unfold Closed; decide +kernel
  have sz : ∀ A ∈ demo, 1 ≤ A.card := by decide +kernel
  have cnt : ∀ i ∈ demo.biUnion id, (col demo i).card ≤ 13 := by
    unfold col
    decide +kernel
  have hs : Safe demo 1 := by
    intro S hS
    obtain ⟨i,hi⟩ := card_pos.mp hS
    have sub : up demo S ⊆ col demo i := fun A a =>
      mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2 hi⟩
    rcases (up demo S).eq_empty_or_nonempty with eq|⟨A,a⟩
    · simp [eq]
    · exact (card_le_card sub).trans (cnt i (mem_biUnion.mpr
        ⟨A,(mem_filter.mp a).1,(mem_filter.mp a).2 hi⟩))
  have n : demo.card = 22 := by decide +kernel
  exact n ▸ avoid hc sz hs hw

lemma zero : Works 14 0 14 := by
  intro F _ h
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq h
  exact ⟨T,ht.trans (filter_subset _ _),he,∅,by simp,fun A _ => empty_subset A⟩

open Polynomial Filter
open scoped Topology

lemma quadratic (g : Polynomial ℚ)
    (hg : ∀ k : ℕ, 0 < k → 0 < g.eval (k:ℚ) ∧ g.eval (k:ℚ) ≤ 3000*(k:ℚ)^2) :
    g.natDegree ≤ 2 := by
  rw [natDegree_le_iff_degree_le]
  by_contra! hh
  have ht := (div_tendsto_atTop_zero_of_degree_lt ((X : Polynomial ℚ)^2) g
    (by rwa [degree_X_pow])).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℚ) < 1 / 3000 by norm_num)))).exists
  simp only [Function.comp_apply,eval_pow,eval_X] at he
  have h := hg m hm
  have he' : (m:ℚ)^2 < 1 / 3000 * g.eval (m:ℚ) := (div_lt_iff₀ h.1).mp he
  linarith [h.2]

lemma obstruct (g : Polynomial ℚ) (h : g.natDegree ≤ 2) (h₀ : g.eval 0 ≤ 31)
    (h₁ : 43 ≤ g.eval 1) (h₂ : g.eval 2 ≤ 49) (hl : 0 < g.eval 12) : False := by
  have iden : g.eval 12 = 55 * g.eval 0 - 120 * g.eval 1 + 66 * g.eval 2 := by
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    conv_rhs => rw [g.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp only [sum_range_succ, sum_range_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X,eval_zero]
    ring
  linarith

theorem finite_gate (gap : Works 14 2 35) :
    ¬ (∀ c : ℕ, 1 ≤ c → ∃ f : Polynomial ℚ, ∀ k : ℕ,
      ∃ s : ℕ, (s : ℚ) = f.eval (k:ℚ) ∧ IsLeast {s | Works c k s} s) := by
  intro hp
  obtain ⟨f,hf⟩ := hp 14 (by decide)
  let g : Polynomial ℚ := 6 * f - (X^3 + 9*X^2 + 32*X + 48) - 5
  have gf (n : ℕ) : g.eval (n:ℚ) =
      6 * f.eval (n:ℚ) - ((n:ℚ)^3 + 9*(n:ℚ)^2 + 32*(n:ℚ) + 48) - 5 := by
    simp [g]
  have hg (n : ℕ) (hn : 0 < n) : 0 < g.eval (n:ℚ) ∧ g.eval (n:ℚ) ≤ 3000*(n:ℚ)^2 := by
    obtain ⟨s,hs,hh⟩ := hf n
    rw [gf, ← hs]
    have hlo : 6 * bound (n+3) + 6 ≤ 6*s := by have := lower hh.1; omega
    have hup : 6*s ≤ 6 * bound ((n+9)+3) + 6 := by
      have hx : s ≤ bound (n+9+3)+1 := hh.2 (works_big n hn)
      omega
    rw [bound_rec] at hlo hup
    have a : (n:ℚ)^3 + 9*(n:ℚ)^2 + 32*(n:ℚ) + 48 + 6 ≤ 6*(s:ℚ) := by exact_mod_cast hlo
    have b : 6*(s:ℚ) ≤ ((n:ℚ)+9)^3 + 9*((n:ℚ)+9)^2 + 32*((n:ℚ)+9) + 48 + 6 := by
      exact_mod_cast hup
    have nn : 1 ≤ (n:ℚ) := by exact_mod_cast hn
    constructor
    · linarith
    · nlinarith
  obtain ⟨a,ha,la⟩ := hf 0
  obtain ⟨b,hb,lb⟩ := hf 1
  obtain ⟨c,hc,lc⟩ := hf 2
  have ga := gf 0
  have gb := gf 1
  have gc := gf 2
  have gt := (hg 12 (by decide)).1
  have ax : (a:ℚ) ≤ 14 := by exact_mod_cast (show a ≤ 14 from la.2 zero)
  have bx : 23 ≤ (b:ℚ) := by exact_mod_cast (show 23 ≤ b from one lb.1)
  have cx : (c:ℚ) ≤ 35 := by exact_mod_cast (show c ≤ 35 from lc.2 gap)
  norm_num at ha hb hc ga gb gc gt
  exact obstruct g (quadratic g hg) (by linarith) (by linarith) (by linarith) gt
end Extremal

-- uses note #1804543
namespace Extremal
open Finset
lemma compress_pairs {F : Fam} (h : Closed F) (sz : ∀ A ∈ F, 2 ≤ A.card)
    (s : Safe F 2) (mf : 35 ≤ F.card) :
    ∃ G : Fam, Closed G ∧ (∀ A ∈ G, 2 ≤ A.card) ∧ Safe G 2 ∧
      (G.biUnion id).card ≤ 14 ∧ G.card = F.card ∧ Set.InjOn (col G) (G.biUnion id) := by
  let U := F.biUnion id
  let pick := Function.invFun (col F)
  let W := U.image (fun i => pick (col F i))
  have rp (i : ℕ) : col F (pick (col F i)) = col F i :=
    Function.invFun_eq ⟨i,rfl⟩
  have move {i A} (ha : A ∈ F) : pick (col F i) ∈ A ↔ i ∈ A := by
    have h0 := Finset.ext_iff.mp (rp i) A
    unfold col at h0
    rw [mem_filter,mem_filter,and_iff_right ha,and_iff_right ha] at h0
    exact h0
  have wi : W ⊆ F.biUnion id := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨A,ha,ia⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨A,ha,(move ha).mpr ia⟩
  have wc : W.card ≤ 14 := by
    apply width (by decide : 0 < 2) h s W _ wi
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [rp i,rp j] at hab
    rw [hab]
  let G := F.image (fun A => W ∩ A)
  have cg : G.card = F.card := by
    apply card_image_iff.mpr
    intro A ha B hb he
    ext i
    by_cases hi : i ∈ U
    · have hp : pick (col F i) ∈ W := mem_image_of_mem _ hi
      simpa [hp,move ha,move hb] using Finset.ext_iff.mp he (pick (col F i))
    · exact iff_of_false (fun hiA => hi (mem_biUnion.mpr ⟨A,ha,hiA⟩))
        (fun hiB => hi (mem_biUnion.mpr ⟨B,hb,hiB⟩))
  have cgU : Closed G := by
    intro A a B b
    obtain ⟨A',a',rfl⟩ := mem_image.mp a
    obtain ⟨B',b',rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨_,h _ a' _ b',inter_union_distrib_left _ _ _⟩
  have cgw : G.biUnion id ⊆ W := by
    intro i hi
    obtain ⟨A,a,ia⟩ := mem_biUnion.mp hi
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    exact (mem_inter.mp ia).1
  have gs : Safe G 2 := by
    intro S hS
    have sub : up G S ⊆ (up F S).image (fun A => W ∩ A) := by
      intro A a
      obtain ⟨u,v⟩ := mem_filter.mp a
      obtain ⟨B,b,rfl⟩ := mem_image.mp u
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨b,v.trans inter_subset_right⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (s S hS))
  have g2 : ∀ A ∈ G, 2 ≤ A.card := by
    intro A a
    by_contra! ha
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    have any : ∀ C ∈ F, B ⊆ C ∨ Disjoint B C := by
      intro C c
      by_cases bc : Disjoint B C
      · exact Or.inr bc
      left
      obtain ⟨i,ib,ic⟩ := not_disjoint_iff.mp bc
      intro j jb
      have mem {u} (hub : u ∈ B) : pick (col F u) ∈ W ∩ B :=
        mem_inter.mpr ⟨mem_image_of_mem _ (mem_biUnion.mpr ⟨B,b,hub⟩), (move b).mpr hub⟩
      have same := card_le_one.mp (show (W ∩ B).card ≤ 1 by omega) _ (mem ib) _ (mem jb)
      apply (move c).mp
      rw [← same]
      exact (move c).mpr ic
    let D := F \ up F B
    have dd {C} (c : C ∈ D) : Disjoint B C :=
      (any C (mem_sdiff.mp c).1).resolve_left (fun e =>
        (mem_sdiff.mp c).2 (mem_filter.mpr ⟨(mem_sdiff.mp c).1,e⟩))
    have bd : D.card ≤ (up F B).card := by
      apply card_le_card_of_injOn (fun C => B ∪ C)
      · intro C c
        exact mem_filter.mpr ⟨h _ b _ (mem_sdiff.mp c).1,subset_union_left⟩
      · intro A a C c eq
        ext i
        by_cases ib : i ∈ B
        · exact iff_of_false (disjoint_left.mp (dd a) ib) (disjoint_left.mp (dd c) ib)
        · simpa [ib] using Finset.ext_iff.mp eq i
    have bu := s B (sz _ b)
    have be : D.card + (up F B).card = F.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  refine ⟨G,cgU,g2,gs,(card_le_card cgw).trans wc,cg,?_⟩
  intro i hi j hj eq
  have hi' := cgw hi
  have hj' := cgw hj
  have heq : col F i = col F j := by
    ext A
    by_cases a : A ∈ F
    · have ga : W ∩ A ∈ G := mem_image_of_mem _ a
      simpa only [col, mem_filter, ga, a, mem_inter, hi', hj', true_and] using
        Finset.ext_iff.mp eq (W ∩ A)
    · simp [col,a]
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi'
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj'
  rw [rp u,rp v] at heq
  rw [heq]
end Extremal

-- uses note #1982928
namespace Extremal
open Finset OMA.S_mo_233319

abbrev Row := Finset ℕ
abbrev ground (F : Fam) := F.biUnion id

def miss (F : Fam) (i : ℕ) := (F.filter fun A => i ∉ A).biUnion id
def major (F : Fam) := insert (ground F) ((ground F).image (miss F))
def core (F : Fam) := F \ major F
def quota (F : Fam) := 14 - (ground F).card

structure Packed (F : Fam) : Prop where
  closed : Closed F
  size : ∀ A ∈ F, 2 ≤ A.card
  safe : Safe F 2
  sep : Set.InjOn (col F) (ground F)
  wide : (ground F).card ≤ 14
  many : 35 ≤ F.card

variable {F : Fam} {A B S : Row} {i j : ℕ}

lemma within (hA : A ∈ F) : A ⊆ ground F :=
  fun _ hx => mem_biUnion.mpr ⟨A,hA,hx⟩

lemma Packed.top (h : Packed F) : ground F ∈ F :=
  union_big h.closed Subset.rfl (card_pos.mp (by have := h.many; omega))

lemma miss_out (F : Fam) (i : ℕ) : i ∉ miss F i := by
  intro m
  obtain ⟨A,a,ia⟩ := mem_biUnion.mp m
  exact (mem_filter.mp a).2 ia

lemma miss_contains (hA : A ∈ F) (hi : i ∉ A) : A ⊆ miss F i :=
  fun _ hx => mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨hA,hi⟩,hx⟩

lemma Packed.miss_mem (h : Packed F) (hA : A ∈ F) (hi : i ∉ A) : miss F i ∈ F :=
  union_big h.closed (filter_subset _ _) ⟨A,mem_filter.mpr ⟨hA,hi⟩⟩

lemma Packed.distinct (h : Packed F) : Set.InjOn (miss F) (ground F) := by
  intro i hi j hj eq
  apply h.sep hi hj
  ext A
  simp only [col, mem_filter]
  constructor
  · rintro ⟨ha,m⟩
    refine ⟨ha,Classical.byContradiction fun n => miss_out F i ?_⟩
    rw [eq]
    exact miss_contains ha n m
  · rintro ⟨ha,m⟩
    refine ⟨ha,Classical.byContradiction fun n => miss_out F j ?_⟩
    rw [← eq]
    exact miss_contains ha n m

lemma top_notin (F : Fam) : ground F ∉ (ground F).image (miss F) := by
  intro v
  obtain ⟨i,h,e⟩ := mem_image.mp v
  exact miss_out F i (e.symm ▸ h)

lemma Packed.leftover (h : Packed F) : 34 ≤ (core F).card + (ground F).card := by
  have m : (major F).card = (ground F).card + 1 := by
    rw [major,card_insert_of_notMem (top_notin _),card_image_iff.mpr h.distinct]
  have := le_card_sdiff (major F) F
  unfold core
  have := h.many
  omega

lemma Packed.upper (h : Packed F) (hs : S ⊆ ground F) (h2 : 2 ≤ S.card) :
    S.card + (up F S).card ≤ 15 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S.card = 2
    · have := h.safe S h2
      omega
    obtain ⟨i,hi,he⟩ := drop_one h.closed (h.sep.mono hs) h2
    have hc := card_erase_of_mem hi
    have hyp := ih _ (erase_ssubset hi) ((erase_subset i _).trans hs) (by omega)
    omega

/-- Besides the top row, all the distinct maxima missing a column outside
the common intersection consume a slot in the upper interval. -/
lemma Packed.capacity (h : Packed F) (h2 : 2 ≤ S.card) :
    (up (core F) S).card ≤ quota F := by
  classical
  let H := up F S
  let I := (ground F).filter fun i => ∀ A ∈ H, i ∈ A
  have incl : up (core F) S ⊆ H := by
    intro A a
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp a).1).1,(mem_filter.mp a).2⟩
  by_cases emp : (up (core F) S).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp emp]
  obtain ⟨B,b⟩ := emp
  have su : S ⊆ ground F := (mem_filter.mp b).2.trans (within (mem_filter.mp (incl b)).1)
  have si : S ⊆ I := fun i m =>
    mem_filter.mpr ⟨su m,fun _ a => (mem_filter.mp a).2 m⟩
  have iu : I ⊆ ground F := filter_subset _ _
  have le : H ⊆ up F I := by
    intro A a
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,fun _ m => (mem_filter.mp m).2 _ a⟩
  have upper := (Nat.add_le_add_left (card_le_card le) _).trans
    (h.upper iu (h2.trans (card_le_card si)))
  let J := ground F \ I
  let T := insert (ground F) (J.image (miss F))
  have ju : J ⊆ ground F := sdiff_subset
  have cnt : T.card = J.card + 1 := by
    unfold T
    rw [card_insert_of_notMem (fun a => top_notin F (image_mono (miss F) ju a)),
      card_image_iff.mpr (h.distinct.mono ju)]
  have sub : T ⊆ H \ up (core F) S := by
    intro A a
    have out (ma : A ∈ major F) : A ∉ up (core F) S :=
      fun v => (mem_sdiff.mp (mem_filter.mp v).1).2 ma
    rcases mem_insert.mp a with rfl|r
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.top,su⟩,out (mem_insert_self _ _)⟩
    refine mem_sdiff.mpr ⟨?_,out (mem_insert_of_mem (image_mono (miss F) ju r))⟩
    obtain ⟨i,v,rfl⟩ := mem_image.mp r
    obtain ⟨ii,n⟩ := mem_sdiff.mp v
    have nn : ¬ ∀ C ∈ H, i ∈ C := fun e => n (mem_filter.mpr ⟨ii,e⟩)
    push Not at nn
    obtain ⟨C,c,nc⟩ := nn
    obtain ⟨cf,cs⟩ := mem_filter.mp c
    exact mem_filter.mpr ⟨h.miss_mem cf nc,cs.trans (miss_contains cf nc)⟩
  have lim := card_le_card sub
  have hcnt := card_sdiff_add_card_eq_card incl
  have hju : J.card + I.card = (ground F).card := card_sdiff_add_card_eq_card iu
  unfold quota
  omega

end Extremal

namespace Extremal
open Finset OMA.S_mo_233319
variable {F : Fam} {i j : ℕ} {A B : Row}

lemma subcore {F : Fam} : core F ⊆ F := sdiff_subset

lemma incidence (L D : Fam) :
    ∑ S ∈ L, (up D S).card = ∑ R ∈ D, (L.filter (· ⊆ R)).card := by
  simp only [up, card_filter]
  rw [sum_comm]

lemma Packed.pair_cost (h : Packed F) (X : Row) :
    ∑ R ∈ core F, (R ∩ X).card.choose 2 ≤ X.card.choose 2 * quota F := by
  have le : (∑ S ∈ X.powersetCard 2, (up (core F) S).card) ≤
      ∑ _S ∈ X.powersetCard 2, quota F :=
    sum_le_sum fun _ m => h.capacity (mem_powersetCard.mp m).2.ge
  rw [incidence,sum_const,smul_eq_mul,card_powersetCard] at le
  refine le_trans (sum_le_sum fun R _ => ?_) le
  rw [← card_powersetCard]
  exact card_le_card fun S m => mem_filter.mpr
    ⟨powersetCard_mono inter_subset_right m,(mem_powersetCard.mp m).1.trans inter_subset_left⟩

lemma Packed.min_points (h : Packed F) : 6 ≤ (ground F).card := by
  have sub : F ⊆ (ground F).powerset := fun _ a => mem_powerset.mpr (within a)
  by_contra! sm
  have le := h.many.trans (card_le_card sub)
  rw [card_powerset] at le
  have : 35 ≤ 2^5 := le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  omega

lemma Packed.small_min (h : Packed F) (minA : ∀ R ∈ F, A.card ≤ R.card) :
    A.card ≤ 4 ∧ (4 ≤ A.card → 8 ≤ (ground F).card) := by
  have mom : (34 - (ground F).card) * A.card.choose 2 ≤
      (ground F).card.choose 2 * quota F := by
    refine le_trans ?_ (h.pair_cost (ground F))
    refine le_trans (Nat.mul_le_mul_right _ (show 34 - (ground F).card ≤ (core F).card by
      have := h.leftover; omega)) ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun R r => ?_
    rw [inter_eq_left.mpr (within (subcore r))]
    exact Nat.choose_le_choose _ (minA R (subcore r))
  have lo := h.min_points
  have hi := h.wide
  unfold quota at mom
  generalize (ground F).card = n at *
  constructor
  · by_contra! big
    have v := le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 big)) mom
    interval_cases n <;> norm_num [Nat.choose_two_right] at v
  · intro big
    by_contra! sm
    have v := le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 big)) mom
    interval_cases n <;> norm_num [Nat.choose_two_right] at v

lemma Packed.two_cost (h : Packed F) (x y : ℕ) (ne : x ≠ y) :
    ((core F).filter fun R => x ∈ R ∧ y ∈ R).card ≤ quota F := by
  refine le_trans ?_ (h.capacity (S := {x,y}) (card_pair ne).ge)
  exact card_le_card fun R r => mem_filter.mpr
    ⟨(mem_filter.mp r).1,insert_subset (mem_filter.mp r).2.1
      (singleton_subset_iff.mpr (mem_filter.mp r).2.2)⟩

/-- No column can occur in all the remaining rows. Such a column
would leave at most n - 1 rows with just one other point. -/
lemma Packed.avoids (h : Packed F) (hi : i ∈ ground F) : ∃ A ∈ core F, i ∉ A := by
  by_contra! common
  let W := (ground F).erase i
  let Q := (core F).filter fun R => R.card = 2
  have wm : W.card + 1 = (ground F).card := card_erase_add_one hi
  have er {R} (r : R ∈ core F) : R.erase i ⊆ W :=
    erase_subset_erase i (within (subcore r))
  have qc : Q.card ≤ W.card := by
    have sub : Set.MapsTo (fun R : Row => R.erase i) Q (W.powersetCard 1) := by
      intro R m
      obtain ⟨r,t⟩ := mem_filter.mp m
      exact mem_powersetCard.mpr ⟨er r,by rw [card_erase_of_mem (common R r),t]⟩
    have inj : Set.InjOn (fun R : Row => R.erase i) Q := by
      intro R r S s eq
      have e := congrArg (insert i) eq
      simpa only [insert_erase (common R (mem_filter.mp r).1),
        insert_erase (common S (mem_filter.mp s).1)] using e
    simpa using card_le_card_of_injOn _ sub inj
  have bd : ∑ R ∈ core F, (R.erase i).card ≤ W.card * quota F := by
    have v : ∑ x ∈ W, ((core F).filter (fun R => x ∈ R)).card ≤ ∑ _x ∈ W, quota F := by
      apply sum_le_sum
      intro x m
      refine le_trans ?_ (h.two_cost x i (mem_erase.mp m).1)
      exact card_le_card fun R r => mem_filter.mpr ⟨(mem_filter.mp r).1,
        (mem_filter.mp r).2, common _ (mem_filter.mp r).1⟩
    simp only [card_filter,sum_const,smul_eq_mul] at v
    rw [sum_comm] at v
    refine le_trans (sum_le_sum fun R r => ?_) v
    rw [← card_filter]
    exact card_le_card fun x m => mem_filter.mpr ⟨er r m,(mem_erase.mp m).2⟩
  have lo : 2 * (core F).card ≤ W.card * quota F + W.card := by
    refine le_trans ?_ (Nat.add_le_add bd qc)
    rw [Nat.mul_comm,← smul_eq_mul,← sum_const,show Q = (core F).filter (fun R => R.card = 2) from rfl,
      card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro R r
    have := card_erase_add_one (common R r)
    have := h.size R (subcore r)
    split <;> omega
  have l := h.leftover
  have m := h.wide
  have g : quota F + W.card = 13 := by unfold quota; omega
  nlinarith [sq_nonneg ((W.card : ℤ) - 8)]

end Extremal

namespace Extremal
open Finset OMA.S_mo_233319
variable {F : Fam} {i j : ℕ} {A B P : Row}

lemma Packed.hit (h : Packed F) (hi : i ∈ ground F) (hj : j ∈ ground F)
    (ne : i ≠ j) (le : (col F i).card ≤ (col F j).card) :
    j ∈ miss F i := by
  have hn : ¬ col F j ⊆ col F i := fun sub =>
    ne (h.sep hj hi (eq_of_subset_of_card_le sub le)).symm
  obtain ⟨R,r,n⟩ := not_subset.mp hn
  obtain ⟨a,b⟩ := mem_filter.mp r
  exact miss_contains a (fun e => n (mem_filter.mpr ⟨a,e⟩)) b

lemma Packed.pivot (h : Packed F) (ha : A ∈ F) (sa : A.card ≤ 4) :
    ∃ P ∈ (ground F \ A).powersetCard 2,
      (ground F).card ≤ (up F (A ∪ P)).card + A.card + 1 := by
  let W := ground F \ A
  have cw : W.card + A.card = (ground F).card := card_sdiff_add_card_eq_card (within ha)
  have c := h.min_points
  have sw : W ⊆ ground F := sdiff_subset
  obtain ⟨x,hx,fx⟩ := W.exists_max_image (fun u => (col F u).card) (card_pos.mp (by omega))
  obtain ⟨y,hy,fy⟩ := (W.erase x).exists_max_image (fun u => (col F u).card)
    (card_pos.mp (by have := card_erase_add_one hx; omega))
  obtain ⟨ne,hwy⟩ := mem_erase.mp hy
  let P : Row := {y,x}
  have sp : P ⊆ W := insert_subset hwy (singleton_subset_iff.mpr hx)
  have cp : P.card = 2 := card_pair ne
  refine ⟨P,mem_powersetCard.mpr ⟨sp,cp⟩,?_⟩
  let J := W \ P
  have ju : J ⊆ ground F := sdiff_subset.trans sw
  have bad : ground F ∉ J.image (miss F) :=
    fun e => top_notin _ (image_mono (miss F) ju e)
  have sub : insert (ground F) (J.image (miss F)) ⊆ up F (A ∪ P) := by
    intro R r
    rcases mem_insert.mp r with rfl|v
    · exact mem_filter.mpr ⟨h.top,union_subset (within ha) (sp.trans sw)⟩
    obtain ⟨i,ii,rfl⟩ := mem_image.mp v
    obtain ⟨iw,ip⟩ := mem_sdiff.mp ii
    have ia := (mem_sdiff.mp iw).2
    have ix : i ≠ x := fun e => ip (by simp [P,e])
    have iy : i ≠ y := fun e => ip (by simp [P,e])
    refine mem_filter.mpr ⟨h.miss_mem ha ia,union_subset (miss_contains ha ia) ?_⟩
    exact insert_subset (h.hit (ju ii) (sw hwy) iy (fy _ (mem_erase.mpr ⟨ix,iw⟩)))
      (singleton_subset_iff.mpr (h.hit (ju ii) (sw hx) ix (fx _ iw)))
  have lim := card_le_card sub
  rw [card_insert_of_notMem bad,card_image_iff.mpr (h.distinct.mono ju)] at lim
  have cj : J.card + P.card = W.card := card_sdiff_add_card_eq_card sp
  omega

lemma Packed.few (h : Packed F) (ha : A ∈ F) (hp : P ∈ (ground F \ A).powersetCard 2)
    (high : (ground F).card ≤ (up F (A ∪ P)).card + A.card + 1)
    {D : Fam} (sub : D ⊆ F) (nop : ∀ R ∈ D, ¬P ⊆ R) (diff : ∀ R ∈ D, ¬ R ⊆ A) :
    (D.image (A ∪ ·)).card + (ground F).card ≤ 15 := by
  have sep : up F (A ∪ P) ⊆ (up F A).erase A := by
    intro R r
    obtain ⟨rF,pr⟩ := mem_filter.mp r
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨rF,subset_union_left.trans pr⟩⟩
    rintro rfl
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < P.card by rw [(mem_powersetCard.mp hp).2]; decide)
    exact (mem_sdiff.mp ((mem_powersetCard.mp hp).1 hu)).2 (pr (mem_union_right _ hu))
  have sb : D.image (A ∪ ·) ⊆ ((up F A).erase A) \ up F (A ∪ P) := by
    intro Y y
    obtain ⟨R,r,rfl⟩ := mem_image.mp y
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => diff R r (e ▸ subset_union_right),
      mem_filter.mpr ⟨h.closed _ ha _ (sub r),subset_union_left⟩⟩,?_⟩
    intro inc
    apply nop R r
    intro u hu
    exact (mem_union.mp ((mem_filter.mp inc).2 (mem_union_right _ hu))).resolve_left
      (mem_sdiff.mp ((mem_powersetCard.mp hp).1 hu)).2
  have b := card_le_card sb
  have e := card_sdiff_add_card_eq_card sep
  have v := card_erase_add_one (show A ∈ up F A from mem_filter.mpr ⟨ha,Subset.rfl⟩)
  have u := h.upper (within ha) (h.size _ ha)
  omega

lemma lifts (D : Fam) (A : Row) :
    D.card ≤ (2 ^ A.card) * (D.image (A ∪ ·)).card := by
  apply card_le_mul_card_image
  intro B _
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun R => A ∩ R)
  · exact fun _ _ => mem_powerset.mpr inter_subset_left
  intro R r S s eq
  have u : A ∪ R = A ∪ S := (mem_filter.mp r).2.trans (mem_filter.mp s).2.symm
  ext i
  by_cases hi : i ∈ A
  · simpa [hi] using Finset.ext_iff.mp eq i
  · simpa [hi] using Finset.ext_iff.mp u i

lemma Packed.small_ground_two (h : Packed F) (ha : A ∈ F) (sa : A.card = 2) :
    (ground F).card ≤ 9 := by
  obtain ⟨P,hp,hc⟩ := h.pivot ha (by omega)
  let D := (F \ up F P).erase A
  have ds : D ⊆ F := (erase_subset _ _).trans sdiff_subset
  have ne (R) (r : R ∈ D) : ¬ P ⊆ R :=
    fun m => (mem_sdiff.mp (mem_erase.mp r).2).2 (mem_filter.mpr ⟨ds r,m⟩)
  have df (R) (r : R ∈ D) : ¬ R ⊆ A :=
    fun l => (mem_erase.mp r).1 (eq_of_subset_of_card_le l (sa.le.trans (h.size _ (ds r))))
  have v := h.few ha hp hc ds ne df
  have u := lifts D A
  rw [sa] at u
  have z := h.safe P (mem_powersetCard.mp hp).2.ge
  have m : (F \ up F P).card ≤ D.card + 1 := by
    unfold D
    by_cases e : A ∈ F \ up F P
    · exact (card_erase_add_one e).symm.le
    · rw [erase_eq_of_notMem e]; omega
  have := le_card_sdiff (up F P) F
  have := h.many
  omega

lemma Packed.base_mem (h : Packed F) (ha : A ∈ F) (minA : ∀ R ∈ F, A.card ≤ R.card) :
    A ∈ core F := by
  refine mem_sdiff.mpr ⟨ha,fun m => ?_⟩
  rcases mem_insert.mp m with eq|v
  · have all : ∀ R ∈ F, R = A := fun R r =>
      eq_of_subset_of_card_le (eq.symm ▸ within r) (minA R r)
    have := card_le_one.mpr fun X x Y y => (all X x).trans (all Y y).symm
    have := h.many
    omega
  obtain ⟨i,hi,eq⟩ := mem_image.mp v
  obtain ⟨R,r,o⟩ := h.avoids hi
  have er : R = A :=
    eq_of_subset_of_card_le (eq ▸ miss_contains (subcore r) o) (minA _ (subcore r))
  exact (mem_sdiff.mp r).2 (er.symm ▸ m)

/-- A row meeting the outside in at most one point consumes at least
choose(a-1,2) of the pair slots inside a smallest row. -/
lemma Packed.nearby (h : Packed F) (ha : A ∈ F) (minA : ∀ R ∈ F, A.card ≤ R.card)
    (big : 3 ≤ A.card) : ((core F).filter fun R => (R \ A).card ≤ 1).card + 2 ≤ 3 * quota F := by
  let N := (core F).filter fun R => (R \ A).card ≤ 1
  have an : A ∈ N := mem_filter.mpr ⟨h.base_mem ha minA,by simp⟩
  have ns : N ⊆ core F := filter_subset _ _
  have ad : (N.erase A).card + 1 = N.card := card_erase_add_one an
  have lower : (N.erase A).card * (A.card - 1).choose 2 + A.card.choose 2 ≤
      A.card.choose 2 * quota F := by
    refine le_trans ?_ (h.pair_cost A)
    have less : ∑ R ∈ N, (R ∩ A).card.choose 2 ≤ ∑ R ∈ core F, (R ∩ A).card.choose 2 :=
      sum_le_sum_of_subset ns
    refine le_trans ?_ less
    rw [← add_sum_erase _ _ an,inter_self,Nat.add_comm]
    apply Nat.add_le_add_left
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro R r
    obtain ⟨re,rn⟩ := mem_filter.mp (mem_erase.mp r).2
    have := minA R (subcore re)
    have := card_sdiff_add_card_inter R A
    exact Nat.choose_le_choose 2 (by omega)
  have sa := (h.small_min minA).1
  change N.card + 2 ≤ _
  rcases (show A.card = 3 ∨ A.card = 4 by omega) with e|e <;>
    rw [e] at lower <;> norm_num [Nat.choose_two_right] at lower <;> omega

lemma Packed.ten (h : Packed F) (ha : A ∈ F) (minA : ∀ R ∈ F, A.card ≤ R.card) :
    (ground F).card ≤ 10 := by
  have lo := h.size _ ha
  by_cases sm : A.card = 2
  · exact (h.small_ground_two ha sm).trans (by decide)
  obtain ⟨P,hp,hc⟩ := h.pivot ha (h.small_min minA).1
  let D := (core F \ up (core F) P).filter fun R => 2 ≤ (R \ A).card
  have de : D ⊆ core F := (filter_subset _ _).trans sdiff_subset
  have ds : D ⊆ F := de.trans subcore
  have ne (R) (r : R ∈ D) : ¬ P ⊆ R :=
    fun m => (mem_sdiff.mp (mem_filter.mp r).1).2 (mem_filter.mpr ⟨de r,m⟩)
  have df (R) (r : R ∈ D) : ¬ R ⊆ A := by
    intro m
    have l := (mem_filter.mp r).2
    rw [sdiff_eq_empty_iff_subset.mpr m,card_empty] at l
    omega
  have few := h.few ha hp hc ds ne df
  have far : D.card ≤ quota F * (D.image (A ∪ ·)).card := by
    apply card_le_mul_card_image
    intro Y y
    obtain ⟨R,r,rfl⟩ := mem_image.mp y
    refine le_trans ?_ (h.capacity (mem_filter.mp r).2)
    apply card_le_card
    intro B b
    obtain ⟨v,e⟩ := mem_filter.mp b
    have eq := congrArg (fun T : Row => T \ A) e
    simp only [union_sdiff_left] at eq
    exact mem_filter.mpr ⟨de v,eq ▸ (sdiff_subset : B \ A ⊆ B)⟩
  have near := h.nearby ha minA (by omega)
  have cover : core F \ up (core F) P ⊆
      D ∪ ((core F).filter fun R => (R \ A).card ≤ 1) := by
    intro R r
    by_cases m : 2 ≤ (R \ A).card
    · exact mem_union_left _ (mem_filter.mpr ⟨r,m⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp r).1,by omega⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have combined := (Nat.add_le_add_right bound 2).trans
    ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left near _))
  have le := le_card_sdiff (up (core F) P) (core F)
  have cp := h.capacity (mem_powersetCard.mp hp).2.ge
  have many := h.leftover
  have w := h.wide
  unfold quota at far combined cp
  by_contra! bad
  generalize (ground F).card = n at bad few far combined cp many w
  interval_cases n <;> simp only [show 14-11 = 3 from rfl, show 14-12 = 2 from rfl,
    show 14-13 = 1 from rfl, Nat.sub_self] at far <;> omega

end Extremal

namespace Sieve14
open Finset Extremal
/-! We use the binary enumeration of finite sets twice. A label is
a point, a word encodes one row, and a table encodes a family of words.
We only ask the kernel to evaluate operations on natural numbers. -/

abbrev bits := equivBitIndices
abbrev code := equivBitIndices.symm

variable {x y z i j k : ℕ} {S T : Row}

@[simp] lemma dec_enc (S : Row) : bits (code S) = S := equivBitIndices.apply_symm_apply _
@[simp] lemma enc_dec (x : ℕ) : code (bits x) = x := equivBitIndices.symm_apply_apply _

lemma has : i ∈ bits x ↔ x.testBit i = true := by
  simp only [bits,equivBitIndices_apply,List.mem_toFinset,Nat.mem_bitIndices]

@[simp] lemma empty_bits : bits 0 = ∅ := by
  ext i; simp

@[simp] lemma oneBit (i : ℕ) : bits (2 ^ i) = {i} := by
  ext k; simp [eq_comm]

@[simp] lemma initial (i : ℕ) : bits (2 ^ i - 1) = range i := by
  ext k; simp

lemma andBits (x y : ℕ) : bits (x &&& y) = bits x ∩ bits y := by
  ext k; simp [Nat.testBit_and]

lemma orBits (x y : ℕ) : bits (x ||| y) = bits x ∪ bits y := by
  ext k; simp [Nat.testBit_or]

def remove (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)

lemma remBits (x y : ℕ) : bits (remove x y) = bits x \ bits y := by
  ext k
  change k ∈ bits (x ^^^ (x &&& y)) ↔ _
  simp only [has,Nat.testBit_xor,Nat.testBit_and,mem_sdiff]
  cases x.testBit k <;> cases y.testBit k <;> simp

lemma lexLess : x < y ↔ ∃ a ∈ bits y, a ∉ bits x ∧ ∀ b ∈ bits x, b ∉ bits y → b < a :=
  orderIsoColex.lt_iff_lt.symm.trans Colex.toColex_lt_toColex_iff_exists_forall_lt

lemma sub_le (h : bits x ⊆ bits y) : x ≤ y :=
  orderIsoColex.le_iff_le.mp (Colex.toColex_le_toColex_of_subset h)

lemma ss_lt (h : bits x ⊂ bits y) : x < y :=
  orderIsoColex.lt_iff_lt.mp (Colex.toColex_lt_toColex_of_ssubset h)

lemma bound : x < 2 ^ k ↔ bits x ⊆ range k := by
  constructor
  · intro h i hi
    apply mem_range.mpr
    by_contra! le
    have hh : 2^i ≤ x := sub_le (by rw [oneBit];exact singleton_subset_iff.mpr hi)
    exact h.not_ge ((Nat.pow_le_pow_right (by decide) le).trans hh)
  · intro h
    have e : x ≤ 2 ^ k - 1 := sub_le (by rw [initial]; exact h)
    have : 0 < 2^k := by positivity
    omega

lemma mem_bound (h : i ∈ bits x) : 2^i ≤ x :=
  sub_le (by rw [oneBit];exact singleton_subset_iff.mpr h)

lemma last_bit (h : x ≠ 0) : x.log2 ∈ bits x := has.mpr (Nat.testBit_log2 h)

lemma before_last (h : i ∈ bits x) : i ≤ x.log2 :=
  Nat.le_of_lt_succ (mem_range.mp (bound.mp Nat.lt_log2_self h))

/-- Clearing the least significant nonzero bit removes exactly one element. -/
lemma clear_one (hx : x ≠ 0) : (bits (x &&& (x - 1))).card + 1 = (bits x).card := by
  have lt : x - 1 < x := by omega
  obtain ⟨a,ha,na,before⟩ := lexLess.mp lt
  have eq : bits (x &&& (x - 1)) = (bits x).erase a := by
    rw [andBits]
    ext b
    refine ⟨fun v => mem_erase.mpr ⟨?_,(mem_inter.mp v).1⟩,?_⟩
    · intro he; subst b; exact na (mem_inter.mp v).2
    intro v
    obtain ⟨ne,hb⟩ := mem_erase.mp v
    refine mem_inter.mpr ⟨hb,?_⟩
    by_contra nb
    let W := insert b (bits (x-1))
    have low : x-1 < code W := ss_lt (by
      rw [dec_enc]
      exact ssubset_insert nb)
    have high : code W < x := by
      rw [lexLess,dec_enc]
      refine ⟨a,ha,fun h => na ((mem_insert.mp h).resolve_left ne.symm),?_⟩
      intro c hc n
      exact before _ ((mem_insert.mp hc).resolve_left (fun e => n (e.symm ▸ hb))) n
    omega
  rw [eq]
  exact card_erase_add_one ha

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, x => if x == 0 then 0 else Nat.succ (pop f (Nat.land x (Nat.sub x 1)))

lemma pop_correct (f x : ℕ) : pop f x = min f (bits x).card := by
  induction f generalizing x with
  | zero => simp [pop]
  | succ f ih =>
    by_cases e : x = 0
    · simp [e,pop]
    simp only [pop,beq_iff_eq,if_neg e,ih]
    change min f (bits (x &&& (x - 1))).card + 1 = _
    have := clear_one e
    omega

/-- A short count is sufficient for every upper bound in the tree. -/
lemma pop_lt (e : pop (k+1) x ≤ k) : (bits x).card ≤ k := by
  rw [pop_correct] at e; omega

end Sieve14

namespace Sieve14
open Finset Extremal
variable {x y z i j k n b a : ℕ}

lemma addBit (h : i ∉ bits x) : bits (2 ^ i + x) = insert i (bits x) := by
  have r : code (insert i (bits x)) = 2 ^ i + x := by
    rw [code,equivBitIndices_symm_apply,sum_insert h]
    exact congrArg (2 ^ i + ·) (enc_dec x)
  rw [← r,dec_enc]

lemma addHigh (h : x < 2 ^ i) : bits (2 ^ i + x) = insert i (bits x) :=
  addBit (fun hi => h.not_ge (mem_bound hi))

lemma shl : i ∈ bits (x <<< k) ↔ k ≤ i ∧ i-k ∈ bits x := by
  simp [Nat.testBit_shiftLeft]

lemma shr : i ∈ bits (x >>> k) ↔ k+i ∈ bits x := by
  simp [Nat.testBit_shiftRight]

def both (k lo hi : ℕ) := Nat.lor lo (Nat.shiftLeft hi (Nat.pow 2 k))

lemma both_mem {l r : ℕ} : x ∈ bits (both k l r) ↔
    x ∈ bits l ∨ 2 ^ k ≤ x ∧ x-2^k ∈ bits r := by
  change x ∈ bits (l ||| r <<< 2 ^ k) ↔ _
  rw [orBits,mem_union,shl]

lemma both_lower {l r : ℕ} (hx : x < 2^k) : x ∈ bits (both k l r) ↔ x ∈ bits l := by
  rw [both_mem]; simp only [not_le.mpr hx,false_and,or_false]

lemma both_upper {l r : ℕ} (hl : ∀ i ∈ bits l, i < 2^k) :
    2^k + x ∈ bits (both k l r) ↔ x ∈ bits r := by
  rw [both_mem]
  have no : 2^k + x ∉ bits l := fun m => (hl _ m).not_ge (by omega)
  simp only [no,false_or,Nat.le_add_right,Nat.add_sub_cancel_left,true_and]

def allWords (n : ℕ) := (2^((2 : ℕ)^n)) - 1

lemma full : x ∈ bits (allWords n) ↔ x < 2^n := by
  unfold allWords
  rw [initial,mem_range]

/-- Rows containing position i. -/
def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i =>
    if i == n then Nat.shiftLeft (allWords n) (Nat.pow 2 n)
    else let c := column n i; both n c c

lemma col_mem : x ∈ bits (column n i) ↔ x < 2^n ∧ i ∈ bits x := by
  induction n generalizing x with
  | zero =>
    simp only [column,empty_bits,notMem_empty,pow_zero,false_iff,not_and]
    intro e
    simp only [show x = 0 by omega,empty_bits,notMem_empty,not_false_eq_true]
  | succ n ih =>
    rw [column,pow_succ]
    by_cases e : i = n
    · subst i
      simp only [beq_self_eq_true,if_true]
      change x ∈ bits (allWords n <<< 2 ^ n) ↔ _
      rw [shl,full]
      by_cases small : x < 2^n
      · exact iff_of_false (fun a => small.not_ge a.1) (fun a => small.not_ge (mem_bound a.2))
      have high : 2^n ≤ x := by omega
      have t : x = 2^n + (x-2^n) := (Nat.add_sub_of_le high).symm
      refine ⟨fun a => ⟨by omega,?_⟩,fun _ => ⟨high,by omega⟩⟩
      exact t.symm ▸ (show n ∈ bits (2^n + (x-2^n)) by rw [addHigh a.2]; simp)
    simp only [beq_iff_eq,if_neg e]
    by_cases small : x < 2^n
    · rw [both_lower small,ih]
      exact and_congr_left' (by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [both_upper (fun _ m => (ih.mp m).1),ih]
    by_cases yy : y < 2^n
    · rw [addHigh yy,mem_insert, or_iff_right e]; exact and_congr_left' (by omega)
    · omega

/-- The table of words with at least a letters. -/
def enough : ℕ → ℕ → ℕ
  | n, 0 => allWords n
  | 0, _+1 => 0
  | n+1, a+1 => both n (enough n (a+1)) (enough n a)

lemma enough_mem : x ∈ bits (enough n a) ↔ x < 2^n ∧ a ≤ (bits x).card := by
  induction n generalizing x a with
  | zero =>
    cases a with
    | zero => rw [enough,full];omega
    | succ a =>
      refine iff_of_false (by simp only [enough,empty_bits,notMem_empty,not_false_eq_true]) ?_
      rintro ⟨l,v⟩
      have e : x = 0 := by rw [pow_zero] at l;omega
      simp [e] at v
  | succ n ih =>
    cases a with
    | zero => rw [enough,full];omega
    | succ a =>
      rw [enough,pow_succ]
      by_cases small : x < 2^n
      · rw [both_lower small,ih]; omega
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
      rw [both_upper (fun _ m => (ih.mp m).1),ih]
      by_cases yy : y < 2^n
      · rw [addHigh yy,card_insert_of_notMem (fun m => yy.not_ge (mem_bound m))]; omega
      · omega

/-- Assemble the copies of the outside table across the a inside positions. -/
def expand (b : ℕ) : ℕ → ℕ → ℕ
  | 0, w => w
  | a+1, w => let v := expand b a w; both (b+a) v v

def outside (b x : ℕ) := Nat.land x (Nat.sub (Nat.pow 2 b) 1)

lemma outside_bits (b x : ℕ) : bits (outside b x) = bits x ∩ range b := by
  change bits (x &&& (2^b-1)) = _
  rw [andBits,initial]

lemma outside_self (h : x < 2 ^ b) : outside b x = x := by
  apply bits.injective
  rw [outside_bits,inter_eq_left.mpr (bound.mp h)]

lemma outside_add (l : b ≤ n) (h : x < 2^n) : outside b (2^n+x) = outside b x := by
  apply bits.injective
  rw [outside_bits,outside_bits,addHigh h]
  ext i; simp only [mem_inter,mem_insert,mem_range]
  by_cases hi : i = n
  · subst i; simp [not_lt.mpr l]
  simp only [hi,false_or]

lemma expand_mem {w : ℕ} (small : ∀ v ∈ bits w, v < 2^b) :
    x ∈ bits (expand b a w) ↔ x < 2^(b+a) ∧ outside b x ∈ bits w := by
  induction a generalizing x with
  | zero =>
    rw [expand, Nat.add_zero]
    refine ⟨fun m => ⟨small x m,by rw [outside_self (small _ m)];exact m⟩,?_⟩
    rintro ⟨h,m⟩
    rwa [outside_self h] at m
  | succ a ih =>
    rw [expand,← Nat.add_assoc,pow_succ]
    by_cases sm : x < 2 ^ (b+a)
    · rw [both_lower sm,ih]; exact and_congr_left' (by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt sm)
    rw [both_upper (fun _ m => (ih.mp m).1),ih]
    by_cases yy : y < 2^(b+a)
    · rw [outside_add (by omega) yy]; exact and_congr_left' (by omega)
    · omega

end Sieve14

namespace Sieve14
open Finset Extremal
variable {x y z i j k n b a w u : ℕ} {R S : Row}

lemma stack (i : ℕ) (S : Row) (h : i ∉ S) : code (insert i S) = 2^i + code S := by
  apply bits.injective
  rw [dec_enc,addBit (by rwa [dec_enc]),dec_enc]

lemma low_empty : x &&& (2 ^ i) = 0 ↔ i ∉ bits x := by
  rw [← bits.injective.eq_iff,andBits,oneBit,empty_bits]
  constructor
  · exact fun e p => (notMem_empty i) (e ▸ (mem_inter.mpr ⟨p,mem_singleton_self i⟩ :
      i ∈ bits x ∩ {i}))
  · intro h
    exact eq_empty_iff_forall_notMem.mpr fun j e => by
      obtain ⟨m,p⟩ := mem_inter.mp e
      exact h ((mem_singleton.mp p) ▸ m)

/-- Allow deletion of i from a word only when the word containing i is allowed. -/
def allow (n i u : ℕ) : ℕ :=
  let t := Nat.land (column n i) u
  Nat.lor t (Nat.shiftRight t (Nat.pow 2 i))

lemma allow_mem (s : S ⊆ range n) (hi : i < n) (m : code (insert i S) ∈ bits u) :
    code S ∈ bits (allow n i u) := by
  let v := column n i &&& u
  have h : code (insert i S) ∈ bits v := by
    unfold v
    rw [andBits,mem_inter,col_mem,bound,dec_enc]
    exact ⟨⟨insert_subset (mem_range.mpr hi) s,mem_insert_self _ _⟩,m⟩
  change code S ∈ bits (v ||| v >>> 2^i)
  rw [orBits,mem_union,shr]
  by_cases h' : i ∈ S
  · left; rwa [insert_eq_of_mem h'] at h
  · right; rwa [stack _ _ h'] at h

/-- Take a preimage under adjoining a fixed row one position at a time. -/
def pre (n x u : ℕ) : ℕ → ℕ
  | 0 => u
  | k+1 =>
    let v := pre n x u k
    if (Nat.land x (Nat.pow 2 k)) == 0 then v else allow n k v

lemma pre_mem (hk : k ≤ n) (s : S ⊆ range n)
    (h : code ((bits x ∩ range k) ∪ S) ∈ bits u) :
    code S ∈ bits (pre n x u k) := by
  induction k generalizing S with
  | zero => simpa only [range_zero,inter_empty,empty_union,pre] using h
  | succ k ih =>
    rw [pre]
    have kn : k < n := hk
    change code S ∈ bits (if (x &&& (2^k)) == 0 then _ else _)
    simp only [beq_iff_eq,low_empty]
    split
    next absent =>
      apply ih kn.le s
      have e : bits x ∩ range (k + 1) = bits x ∩ range k := by
        ext i; simp only [mem_inter,mem_range]
        by_cases v : i ∈ bits x
        · have : i ≠ k := by rintro rfl;exact absent v
          simp only [v,true_and];omega
        simp only [v,false_and]
      rwa [e] at h
    next present =>
      apply allow_mem s kn
      apply ih kn.le (insert_subset (mem_range.mpr kn) s)
      have e : bits x ∩ range (k + 1) ∪ S = bits x ∩ range k ∪ insert k S := by
        ext i
        simp only [mem_union,mem_inter,mem_insert,mem_range]
        by_cases hi : i = k
        · subst i; simp only [not_not.mp present,true_and,Nat.lt_succ_self,true_or,or_true]
        · have : i < k+1 ↔ i < k := by omega
          rw [this,or_iff_right hi]
      rwa [e] at h

lemma pre_retains (rx : R ⊆ range n) (sy : S ⊆ range n)
    (m : code (R ∪ S) ∈ bits u) :
    code S ∈ bits (pre n (code R) u n) := by
  exact pre_mem le_rfl sy (by rw [dec_enc,inter_eq_left.mpr rx]; exact m)

end Sieve14

namespace Sieve14
open Finset Extremal

/-- Pair budgets are expressed on columns of the binary incidence table. -/
def mark (n i j : ℕ) := Nat.land (column n i) (column n j)

def Cap (n q : ℕ) (G : Row) : Prop :=
  ∀ i j, i ≠ j → (G ∩ bits (mark n i j)).card ≤ q

/-- A cut charges a pair and continues on the words missing that pair.
Its budget is reduced by all forced rows already using the same pair.
The low bit 0 means that a count of the remaining words suffices.
The result 0 denotes failure, otherwise the result is the unread suffix.
Only the soundness direction of this interpreter is used. -/
def cuts (n q l : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f+1, need, u, c =>
    if Nat.mod c 2 == 0 then
      if Nat.ble need (pop need u) then 0 else Nat.div c 2
    else
      let p := Nat.mod (Nat.div c 2) 128
      let i := Nat.div p 10
      let j := Nat.mod p 10
      if i == j then 0 else
      let z := mark n i j
      let used := pop (q+1) (Nat.land l z)
      if Nat.ble used q then
        cuts n q l f (Nat.sub need (Nat.sub q used)) (remove u z) (Nat.div c 256)
      else Nat.div c 256

variable {n q l u need c : ℕ} {G : Row}

lemma mark_mem {x i j : ℕ} :
    x ∈ bits (mark n i j) ↔ x < 2^n ∧ i ∈ bits x ∧ j ∈ bits x := by
  change x ∈ bits (column n i &&& column n j) ↔ _
  rw [andBits, mem_inter, col_mem, col_mem]
  tauto

lemma cuts_sound (h : Cap n q G) (lo : bits l ⊆ G) (f : ℕ)
    (hi : G \ bits l ⊆ bits u) (hcnt : need ≤ (G \ bits l).card) :
    cuts n q l f need u c = 0 := by
  -- At intermediate cuts u covers only the uncharged rows.
  suffices ∀ X ⊆ G \ bits l, X ⊆ bits u → need ≤ X.card → cuts n q l f need u c = 0 from
    this _ Subset.rfl hi hcnt
  clear hi hcnt
  induction f generalizing need u c with
  | zero => intros; rfl
  | succ f ih =>
    intro X xs xu nx
    rw [cuts]
    split
    · have et : need ≤ pop need u := by
        rw [pop_correct]
        exact le_min le_rfl (nx.trans (card_le_card xu))
      simp only [Nat.ble_eq.mpr et,if_true]
    dsimp only
    split
    · rfl
    next ne =>
      let i := c / 2 % 128 / 10
      let j := c / 2 % 128 % 10
      let M := mark n i j
      change ¬(i == j) = true at ne
      have lim : (bits l ∩ bits M).card + (X ∩ bits M).card ≤ q := by
        have d : Disjoint (bits l ∩ bits M) (X ∩ bits M) :=
          disjoint_left.mpr fun _ r s => (mem_sdiff.mp (xs (mem_inter.mp s).1)).2 (mem_inter.mp r).1
        rw [← card_union_of_disjoint d]
        refine (card_le_card ?_).trans (h i j (fun eq => ne (beq_iff_eq.mpr eq)))
        intro x m
        rcases mem_union.mp m with r|s
        · exact mem_inter.mpr ⟨lo (mem_inter.mp r).1, (mem_inter.mp r).2⟩
        · exact mem_inter.mpr ⟨(mem_sdiff.mp (xs (mem_inter.mp s).1)).1,(mem_inter.mp s).2⟩
      have e : pop (q+1) (l &&& M) = (bits l ∩ bits M).card := by
        rw [pop_correct,andBits,min_eq_right (by omega)]
      have used : pop (q+1) (l &&& M) ≤ q := by omega
      split
      case isFalse hno => exact False.elim (hno (Nat.ble_eq.mpr used))
      apply ih (X \ bits M) (sdiff_subset.trans xs)
      · rw [remBits]
        exact fun x m => mem_sdiff.mpr ⟨xu (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩
      · change need - (q - pop (q+1) (l &&& M)) ≤ _
        have := card_sdiff_add_card_inter X (bits M)
        omega

end Sieve14

namespace Sieve14
open Finset Extremal

def Fits (n : ℕ) (G : Row) : Prop := ∀ x ∈ G, x < 2^n
def Joins (G : Row) : Prop := ∀ x ∈ G, ∀ y ∈ G, code (bits x ∪ bits y) ∈ G

/-- Check a binary decision tree. Splitting on an unforced word x gives
two subproblems. On the inclusion side apply union closure with x. On
the exclusion side no other condition is needed. -/
def exactTree (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | f+1, need, l, u, c =>
    if Nat.mod c 2 == 0 then cuts n 13 l 24 need u (Nat.div c 2)
    else
      let x := Nat.mod (Nat.div c 2) 256
      let e := Nat.pow 2 x
      if Nat.land l e == 0 then
        let rest := remove u e
        let vs := Nat.land rest (pre n x (Nat.lor l u) n)
        let t := exactTree n f (Nat.sub need 1) (Nat.lor l e) vs (Nat.div c 512)
        if t == 0 then 0 else exactTree n f need l rest t
      else 0

variable {n q l u need c : ℕ} {G : Row}

lemma tree_sound (fit : Fits n G) (cl : Joins G) (h : Cap n 13 G) (f : ℕ)
    (lo : bits l ⊆ G) (hi : G \ bits l ⊆ bits u) (hcnt : need ≤ (G \ bits l).card) :
    exactTree n f need l u c = 0 := by
  induction f generalizing need l u c with
  | zero => rfl
  | succ f ih =>
    rw [exactTree]
    split
    · exact cuts_sound h lo 24 hi hcnt
    dsimp only
    split
    case isFalse => rfl
    next fresh =>
      let x := c / 2 % 256
      change (l &&& 2^x == 0) = true at fresh
      have absent : x ∉ bits l := low_empty.mp (beq_iff_eq.mp fresh)
      have shrunk (y : ℕ) (m : y ∈ G \ bits l) (ne : y ≠ x) :
          y ∈ bits (remove u (2 ^ x)) := by
        rw [remBits,oneBit,mem_sdiff,mem_singleton]
        exact ⟨hi m,ne⟩
      by_cases inc : x ∈ G
      · have eq : bits (l ||| 2 ^ x) = insert x (bits l) := by
          rw [orBits,oneBit,union_comm,singleton_union]
        have lo' : bits (l ||| 2 ^ x) ⊆ G := by rw [eq];exact insert_subset inc lo
        have cnt' : need-1 ≤ (G \ bits (l ||| 2 ^ x)).card := by
          have := card_sdiff_add_card_eq_card lo
          have := card_sdiff_add_card_eq_card lo'
          have e : (bits (l ||| 2 ^ x)).card = (bits l).card + 1 := by rw [eq,card_insert_of_notMem absent]
          omega
        have hi' : G \ bits (l ||| 2 ^ x) ⊆
            bits (remove u (2 ^ x) &&& pre n x (l ||| u) n) := by
          rw [eq,andBits]
          intro y a
          obtain ⟨g,e⟩ := mem_sdiff.mp a
          have r := mem_sdiff.mpr ⟨g, fun m => e (mem_insert_of_mem m)⟩
          refine mem_inter.mpr ⟨shrunk y r (fun k => e (mem_insert.mpr (Or.inl k))),?_⟩
          have j := cl x inc y g
          have m : code (bits x ∪ bits y) ∈ bits (l ||| u) := by
            rw [orBits]
            exact mem_union.mpr (or_iff_not_imp_left.mpr (fun p => hi (mem_sdiff.mpr ⟨j,p⟩)))
          simpa only [enc_dec] using
            pre_retains (bound.mp (fit _ inc)) (bound.mp (fit _ g)) m
        split
        · rfl
        next bad => exact False.elim (bad (beq_iff_eq.mpr (ih (c := c / 512) lo' hi' cnt')))
      · split
        · rfl
        apply ih lo _ hcnt
        exact fun y m => shrunk y m (fun e => inc (e ▸ (mem_sdiff.mp m).1))

end Sieve14

namespace Sieve14
open Finset Extremal

/-- Number of words per nonempty projection, using just one outside
pair when the projection has at least two points. -/
def load (a q : ℕ) : ℕ :=
  if a == 2 then 4 else if Nat.ble q (a+1) then a+1 else q

def holes (b l : ℕ) := Nat.land l (remove (enough b 1) (enough b 2))

/-- Upper bound for the total weight of a selection of already fixed projections. -/
def weigh (a b q l e : ℕ) : ℕ :=
  let s := pop 16 l
  if a == 2 then Nat.sub (Nat.add (Nat.mul 3 s) (pop 16 (Nat.land l e)))
    (pop 16 (holes b l))
  else Nat.mul (load a q) s

/-- A union of pair events. Each pair occupies six bits. -/
def marks (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, c =>
    let m := mark b (Nat.mod (Nat.div c 8) 8) (Nat.mod c 8)
    Nat.lor m (marks b k (Nat.div c 64))

def legal : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, c =>
    if Nat.mod (Nat.div c 8) 8 == Nat.mod c 8 then false else legal k (Nat.div c 64)

/-- The most any extension with r more uncovered projections could contribute. -/
def short (a b q l e d r : ℕ) : Bool :=
  if a == 2 && d == 1 && Nat.ble (Nat.add (pop 16 l) r) 5 then true
  else Nat.blt (Nat.add (weigh a b q l e) (Nat.add (Nat.mul d q) (Nat.mul (load a q) r))) (Nat.add q 19)

/-- Compare the two asymmetric sections of the table, aligning their
binary positions. Equality means that exchanging the coordinates fixes
the prefix. A strictly larger lower section would improve its order. -/
def sectionOf (b i j l : ℕ) := Nat.land l (remove (column b i) (column b j))
def shift (i j : ℕ) := Nat.sub (Nat.pow 2 i) (Nat.pow 2 j)
def rival (b i j l : ℕ) := Nat.shiftLeft (sectionOf b j i l) (shift i j)

def base (a b : ℕ) := Nat.sub (Nat.pow 2 (Nat.add b a)) (Nat.pow 2 b)
def fixedRows (a b l : ℕ) := Nat.shiftLeft (Nat.lor l 1) (base a b)
def choices (a b l : ℕ) :=
  Nat.land (expand b a (Nat.lor l 1))
    (Nat.land (enough (Nat.add b a) a) (Nat.sub (Nat.pow 2 (base a b)) 1))

/-- If r further projections are possible, only r times the uniform load
could still be contributed outside the known part. -/
def coreCut (a b q l e r c : ℕ) :=
  let demand := Nat.sub (Nat.add q 19) (Nat.add (pop 16 e) (Nat.mul (load a q) r))
  cuts (Nat.add b a) q (fixedRows a b e) 24 demand (choices a b l) c

def finish (a b q l e o c : ℕ) :=
  if o == 0 then
    if Nat.mod c 2 == 0 then coreCut a b q l e 0 (Nat.div c 2)
    else exactTree (Nat.add b a) 64 (Nat.sub 34 (pop 16 l)) (fixedRows a b l)
      (choices a b l) (Nat.div c 2)
  else c

structure Node where
  r : ℕ
  l : ℕ
  e : ℕ
  o : ℕ
  u : ℕ
  y : ℕ
  deriving DecidableEq

def root (a b : ℕ) : Node :=
  let v := 2^b-1
  ⟨13-a,2^v,0,v,2^v-2,2^v-2⟩

def Node.skip (s : Node) (v : ℕ) : Node :=
  { s with y := remove s.y (Nat.pow 2 v) }

def Node.restrict (s : Node) (m : ℕ) : Node :=
  { s with u := remove s.u m, y := remove s.y m }

def Node.swapCut (s : Node) (b i j : ℕ) : Node :=
  { s with y := remove s.y (remove (column b j) (column b i)) }

def Node.more (s : Node) (b v : ℕ) : Node :=
  let t := Nat.pow 2 v
  let l := Nat.lor s.l t
  let hi := Nat.land s.u (Nat.sub t 1)
  let u := Nat.land hi (pre b v (Nat.lor l hi) b)
  let e := if remove s.o v == 0 then Nat.lor s.e t else s.e
  ⟨s.r-1,l,e,Nat.land s.o v,u,u⟩

def same (s t : Node) : Bool :=
  s.r == t.r && s.l == t.l && s.e == t.e && s.o == t.o && s.u == t.u && s.y == t.y

/-- A program can invoke an already proved subproblem. -/
def port (ex : List Node) (s : Node) (c : ℕ) :=
  match ex[Nat.mod c 256]? with
  | none => 0
  | some t => if same s t then Nat.div c 256 else 0

/-- Failure is zero. The other values are unused certificate suffixes.
The instruction tags are a case split, a budget, a symmetry, a residual
cut, or a call to a previously certified subtree. -/
def check (a b q : ℕ) (ex : List Node) : ℕ → Node → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, s, c =>
    if Nat.mod c 2 == 0 then
      let v := Nat.mod (Nat.div c 2) 128
      let h := Nat.div c 256
      if v == 0 then
        if s.r == 0 || s.y == 0 then finish a b q s.l s.e s.o h else 0
      else
        let t := if Nat.ble 2 (pop 2 (remove s.o v)) then h
          else check a b q ex f (s.more b v) h
        if t == 0 then 0 else check a b q ex f (s.skip v) t
    else if Nat.mod c 4 == 1 then
      let d := Nat.succ (Nat.mod (Nat.div c 4) 4)
      let h := Nat.div c 16
      let m := marks b d h
      let left := remove s.l m
      let t := Nat.div h (Nat.pow 64 d)
      if legal d h then
        if short a b q left s.e d (pop s.r (remove s.u m)) then t
        else if short a b q left s.e d (Nat.sub s.r 1) then check a b q ex f (s.restrict m) t
        else 0
      else 0
    else if Nat.mod c 8 == 3 then
      let i := Nat.mod (Nat.div c 64) 8
      let j := Nat.mod (Nat.div c 8) 8
      let h := Nat.div c 512
      if Nat.ble (i+1) b && Nat.blt j i then
        let x := sectionOf b i j s.l
        let y := rival b i j s.l
        if Nat.blt x y then h
        else if x == y then check a b q ex f (s.swapCut b i j) h else 0
      else 0
    else if Nat.mod c 16 == 7 then
      let h := Nat.div c 32
      if Nat.mod c 32 == 7 then coreCut a b q s.l s.e (pop s.r s.u) h
      else if Nat.blt (pop s.r s.u) (pop 16 s.o) then h else 0
    else port ex s (Nat.div c 16)

end Sieve14

namespace Sieve14
open Finset Extremal

/-- With a row of minimum size a distinguished, the first b coordinates
are outside this row and the last a coordinates are inside it. -/
def inner (a b : ℕ) := range (b+a) \ range b

lemma inner_card (a b : ℕ) : (inner a b).card = a := by
  have e := card_sdiff_add_card_eq_card (range_mono (show b ≤ b+a by omega))
  rw [card_range,card_range] at e
  unfold inner
  omega

structure Layout (a b : ℕ) (F : Fam) : Prop extends Packed F where
  pts : ground F = range (b+a)
  bottom : inner a b ∈ F
  minimal : ∀ R ∈ F, a ≤ R.card

variable {F : Fam} {S R : Row} {a b i j x y v : ℕ}

lemma label_exists (h : S ⊆ R) (s : S.card = a) (r : R.card = b+a) :
    ∃ σ : Equiv.Perm ℕ, R.image σ = range (b+a) ∧ S.image σ = inner a b := by
  obtain ⟨τ,t⟩ := Equiv.Perm.exists_map_finset_eq S (inner a b) (s.trans (inner_card _ _).symm)
  have e := card_sdiff_add_card_eq_card h
  obtain ⟨ρ,p⟩ := Equiv.Perm.exists_map_finset_eq (R \ S) (range b) (by rw [card_range];omega)
  rw [map_eq_image] at t p
  let f := fun i => if i ∈ S then τ i else ρ i
  have fs : S.image f = inner a b :=
    (image_congr fun _ m => if_pos m).trans t
  have fp : (R \ S).image f = range b :=
    (image_congr fun _ m => if_neg (mem_sdiff.mp m).2).trans p
  have fr : R.image f = range (b+a) := by
    calc
      _ = ((R \ S) ∪ S).image f := by rw [union_comm,union_sdiff_of_subset h]
      _ = _ := by rw [image_union,fp,fs,inner,union_sdiff_of_subset (range_mono (by omega))]
  have fi : Set.InjOn f R := card_image_iff.mp (by rw [fr,card_range,r])
  obtain ⟨σ,g⟩ := Equiv.Perm.exists_extending_pair (fun i : R => (i : ℕ)) (fun i : R => f i)
    Subtype.val_injective (fun i j e => Subtype.ext (fi i.2 j.2 e))
  exact ⟨σ,(image_congr fun i hi => g ⟨i,hi⟩).trans fr,
    (image_congr fun i hi => g ⟨i,h hi⟩).trans fs⟩

lemma relabel (h : Packed F) (σ : Equiv.Perm ℕ) :
    Packed (F.image (image σ)) ∧ ground (F.image (image σ)) = (ground F).image σ := by
  let G := F.image (image σ)
  have inj := image_injective σ.injective
  have pts : ground G = (ground F).image σ := by
    ext k
    constructor
    · intro m
      obtain ⟨R,r,mk⟩ := mem_biUnion.mp m
      obtain ⟨A,ha,rfl⟩ := mem_image.mp r
      exact image_mono _ (within ha) mk
    · intro m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      obtain ⟨A,ha,ia⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ ha,mem_image_of_mem σ ia⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,pts⟩
  · intro R r T t
    obtain ⟨A,ha,rfl⟩ := mem_image.mp r
    obtain ⟨B,hb,rfl⟩ := mem_image.mp t
    rw [← image_union]
    exact mem_image_of_mem _ (h.closed _ ha _ hb)
  · intro R r
    obtain ⟨A,ha,rfl⟩ := mem_image.mp r
    rw [card_image_of_injective _ σ.injective]
    exact h.size _ ha
  · intro T ht
    have ht' : 2 ≤ (T.image σ.symm).card := by
      rw [card_image_of_injective _ σ.symm.injective]
      exact ht
    have sub : up G T ⊆ (up F (T.image σ.symm)).image (image σ) := by
      intro R r
      obtain ⟨rg,tr⟩ := mem_filter.mp r
      obtain ⟨A,ha,rfl⟩ := mem_image.mp rg
      refine mem_image_of_mem _ (mem_filter.mpr ⟨ha,?_⟩)
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (tr hk)
      simpa using hj
    exact (card_le_card sub).trans (card_image_le.trans (h.safe _ ht'))
  · intro i hi j hj eq
    change i ∈ ground G at hi
    change j ∈ ground G at hj
    rw [pts] at hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    apply congrArg σ
    apply h.sep hx hy
    ext A
    by_cases ha : A ∈ F
    · have ma : A.image σ ∈ F.image (image σ) := mem_image_of_mem _ ha
      simpa only [col,mem_filter,ma,ha,true_and,mem_image_of_mem,mem_image,σ.injective.eq_iff,
        exists_eq_right] using Finset.ext_iff.mp eq (A.image σ)
    · simp [col,ha]
  · rw [pts,card_image_of_injective _ σ.injective]
    exact h.wide
  · rw [card_image_of_injective _ inj]
    exact h.many

lemma make_layout (h : Packed F) (ha : S ∈ F) (ms : ∀ R ∈ F, S.card ≤ R.card)
    (s : S.card = a) (r : (ground F).card = b+a) : ∃ G, Layout a b G := by
  obtain ⟨σ,g,t⟩ := label_exists (within ha) s r
  obtain ⟨p,e⟩ := relabel h σ
  refine ⟨_,p,e.trans g,t ▸ mem_image_of_mem (image σ) ha,?_⟩
  intro R m
  obtain ⟨A,mA,rfl⟩ := mem_image.mp m
  rw [card_image_of_injective _ σ.injective,← s]
  exact ms _ mA

end Sieve14

namespace Sieve14
open Finset Extremal

variable {a b q i j x v w : ℕ} {R S : Row} {F : Fam}

lemma inner_mem : i ∈ inner a b ↔ b ≤ i ∧ i < b+a := by
  simp only [inner,mem_sdiff,mem_range,not_lt,and_comm]

lemma past (h : R ⊆ range (b+a)) :
    inner a b ∪ (R ∩ range b) = inner a b ∪ R := by
  ext i
  simp only [mem_union,inner_mem,mem_inter,mem_range]
  have hi : i ∈ R → i < b+a := fun r => mem_range.mp (h r)
  grind

lemma inner_disjoint {a b : ℕ} (h : v < 2^b) : Disjoint (inner a b) (bits v) := by
  exact disjoint_left.mpr fun _ m n => (mem_sdiff.mp m).2 (bound.mp h n)

lemma base_eq (a b : ℕ) : base a b = 2^(b+a)-2^b := rfl

lemma layer (a : ℕ) (hv : v < 2^b) : bits (base a b+v) = inner a b ∪ bits v := by
  induction a with
  | zero =>
    simp [base_eq,inner]
  | succ a ih =>
    have low : 2^b ≤ 2^(b+a) := Nat.pow_le_pow_right (by decide) (by omega)
    have sum : base (a+1) b + v = 2^(b+a)+(base a b+v) := by
      rw [base_eq,base_eq,← Nat.add_assoc b a,pow_succ];omega
    rw [sum,addHigh (by rw [base_eq];omega),ih]
    ext i
    simp only [mem_insert,mem_union,inner_mem]
    grind

lemma project_layer (a : ℕ) (hv : v < 2^b) : outside b (base a b+v) = v := by
  apply bits.injective
  rw [outside_bits,layer _ hv]
  ext i
  have hi : i ∈ bits v → i < b := fun m => mem_range.mp (bound.mp hv m)
  simp only [mem_inter,mem_union,mem_range,inner_mem]
  grind

lemma complete (hx : x < 2^(b+a)) (h : base a b ≤ x) : x = base a b + outside b x := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  have hv : v < 2^b := by rw [base_eq] at hx; omega
  rw [project_layer _ hv]

def strip (b : ℕ) (R : Row) := code (R ∩ range b)
def traces (b : ℕ) (F : Fam) := (F.image (strip b)).erase 0
def rows (F : Fam) := F.image code

lemma strip_bits (b : ℕ) (R : Row) : bits (strip b R) = R ∩ range b := dec_enc _
lemma strip_small (b : ℕ) (R : Row) : strip b R < 2^b :=
  bound.mpr (by rw [strip_bits];exact inter_subset_right)
lemma traces_fit (b : ℕ) (F : Fam) : Fits b (traces b F) := by
  intro v m
  obtain ⟨R,_,rfl⟩ := mem_image.mp (mem_erase.mp m).2
  exact strip_small _ _
lemma unstrip (b : ℕ) (R : Row) : outside b (code R) = strip b R := by
  apply bits.injective
  rw [outside_bits,dec_enc,strip_bits]
lemma mem_traces : v ∈ traces b F ↔ v ≠ 0 ∧ ∃ R ∈ F, strip b R = v :=
  mem_erase.trans (and_congr_right' mem_image)
lemma mem_rows : x ∈ rows F ↔ bits x ∈ F := by
  constructor
  · intro m
    obtain ⟨R,h,rfl⟩ := mem_image.mp m
    rwa [dec_enc]
  · exact fun m => mem_image.mpr ⟨_,m,enc_dec _⟩
lemma rows_card (F : Fam) : (rows F).card = F.card := card_image_of_injective _ code.injective
lemma row_proj (m : x ∈ rows F) : outside b x ∈ insert 0 (traces b F) := by
  obtain ⟨R,h,rfl⟩ := mem_image.mp m
  rw [unstrip,mem_insert,mem_traces]
  exact or_iff_not_imp_left.mpr fun ne => ⟨ne,R,h,rfl⟩

lemma Layout.sub (h : Layout a b F) (m : R ∈ F) : R ⊆ range (b+a) :=
  h.pts ▸ within m

lemma Layout.fits (h : Layout a b F) : Fits (b+a) (rows F) :=
  fun _ m => bound.mpr (h.sub (mem_rows.mp m))

lemma Layout.uprow (h : Layout a b F) (m : v ∈ insert 0 (traces b F)) :
    inner a b ∪ bits v ∈ up F (inner a b) := by
  refine mem_filter.mpr ⟨?_,subset_union_left⟩
  rcases mem_insert.mp m with rfl|p
  · simpa using h.bottom
  obtain ⟨R,hR,rfl⟩ := (mem_traces.mp p).2
  rw [strip_bits,past (h.sub hR)]
  exact h.closed _ h.bottom _ hR

lemma zero_out (b : ℕ) (F : Fam) : 0 ∉ traces b F := notMem_erase _ _

lemma Layout.limit (h : Layout a b F) : a + (traces b F).card ≤ 14 := by
  have small (v) (m : v ∈ insert 0 (traces b F)) : v < 2^b := by
    rcases mem_insert.mp m with rfl|p
    · exact pow_pos (by decide) _
    exact traces_fit _ _ _ p
  have le : (insert 0 (traces b F)).card ≤ (up F (inner a b)).card := by
    apply card_le_card_of_injOn (fun v => inner a b ∪ bits v)
    · exact fun _ m => h.uprow m
    intro v mv w mw eq
    dsimp only at eq
    rw [← layer _ (small _ mv),← layer _ (small _ mw)] at eq
    exact Nat.add_left_cancel (bits.injective eq)
  have u := h.toPacked.upper (within h.bottom) (h.size _ h.bottom)
  rw [card_insert_of_notMem (zero_out _ _)] at le
  rw [inner_card] at u
  omega

lemma Layout.joins (h : Layout a b F) : Joins (rows F) := by
  intro x m y n
  rw [mem_rows,dec_enc]
  exact h.closed _ (mem_rows.mp m) _ (mem_rows.mp n)

lemma Layout.trace_union (h : Layout a b F) : Joins (traces b F) := by
  intro v m w n
  have ne : code (bits v ∪ bits w) ≠ 0 := by
    intro e
    have := sub_le (x := v) (y := 0) (by rw [← e,dec_enc];exact subset_union_left)
    exact (mem_traces.mp m).1 (by omega)
  obtain ⟨R,r,rfl⟩ := (mem_traces.mp m).2
  obtain ⟨S,s,rfl⟩ := (mem_traces.mp n).2
  exact mem_traces.mpr ⟨ne,_,h.closed _ r _ s,by rw [strip_bits,strip_bits,strip,union_inter_distrib_right]⟩

end Sieve14

namespace Sieve14
open Finset Extremal

variable {a b q i j x v w : ℕ} {R S : Row} {F : Fam}

/-- The full word, and the b greatest words missing respective outside
points. These account for exactly the lifts of nonzero traces with full
inside part removed when forming the core. -/
def crest (b : ℕ) := 2^b - 1
def key (b : ℕ) (F : Fam) (i : ℕ) := strip b (miss F i)

lemma crest_bits (b : ℕ) : bits (crest b) = range b := initial _
lemma crest_max (hv : v < 2^b) : v ≤ crest b := by unfold crest;omega
lemma Layout.bpos (h : Layout a b F) : 0 < b := by
  have u := h.toPacked.min_points
  have m := h.toPacked.small_min (A := inner a b)
    (fun R r => by rw [inner_card];exact h.minimal R r)
  rw [h.pts,card_range] at u
  rw [inner_card] at m
  omega

lemma Layout.pt (h : Layout a b F) (hi : i < b) : i ∈ ground F := by
  rw [h.pts,mem_range];omega
lemma outside_inner (a : ℕ) (hi : i < b) : i ∉ inner a b :=
  fun m => (mem_sdiff.mp m).2 (mem_range.mpr hi)
lemma Layout.peak (h : Layout a b F) : crest b ∈ traces b F := by
  refine mem_traces.mpr ⟨?_,_,h.toPacked.top,?_⟩
  · intro e
    have := crest_bits b
    rw [e,empty_bits] at this
    exact h.bpos.ne (by simpa using congrArg Finset.card this)
  apply bits.injective
  rw [strip_bits,h.pts,crest_bits,inter_eq_right.mpr (range_mono (by omega))]

lemma Layout.above (h : Layout a b F) (m : R ∈ F) (s : inner a b ⊆ R) :
    inner a b ∪ bits (strip b R) = R := by
  rw [strip_bits,past (h.sub m),union_eq_right.mpr s]

lemma Layout.bare (h : Layout a b F) : inner a b ∈ core F :=
  h.toPacked.base_mem h.bottom (fun _ m => by rw [inner_card];exact h.minimal _ m)

lemma Layout.key_row (h : Layout a b F) (hi : i < b) : miss F i ∈ F :=
  h.toPacked.miss_mem h.bottom (outside_inner a hi)
lemma Layout.key_full (h : Layout a b F) (hi : i < b) :
    inner a b ∪ bits (key b F i) = miss F i :=
  h.above (h.key_row hi) (miss_contains h.bottom (outside_inner _ hi))
lemma Layout.key_mem (h : Layout a b F) (hi : i < b) : key b F i ∈ traces b F := by
  refine mem_traces.mpr ⟨?_,_,h.key_row hi,rfl⟩
  intro e
  have x := h.key_full hi
  rw [e,empty_bits,union_empty] at x
  exact (mem_sdiff.mp h.bare).2 (mem_insert_of_mem (mem_image.mpr ⟨i,h.pt hi,x.symm⟩))

lemma key_out (b i : ℕ) (F : Fam) : i ∉ bits (key b F i) := by
  rw [key,strip_bits]
  exact fun m => miss_out F i (mem_inter.mp m).1

lemma Layout.distinct_keys (h : Layout a b F) : Set.InjOn (key b F) (range b) := by
  intro i hi j hj e
  have ri := mem_range.mp hi
  have rj := mem_range.mp hj
  apply h.toPacked.distinct (h.pt ri) (h.pt rj)
  rw [← h.key_full ri,← h.key_full rj,e]

lemma key_maximum (m : v ∈ traces b F) (hi : i < b) (e : i ∉ bits v) :
    v ≤ key b F i := by
  obtain ⟨R,r,rfl⟩ := (mem_traces.mp m).2
  rw [strip_bits] at e
  apply sub_le
  rw [key,strip_bits,strip_bits]
  exact inter_subset_inter (miss_contains r (fun t => e (mem_inter.mpr ⟨t,mem_range.mpr hi⟩)))
    Subset.rfl

lemma Layout.full_F (h : Layout a b F) (m : v ∈ insert 0 (traces b F)) :
    base a b + v ∈ rows F := by
  have hv : v < 2^b := by
    rcases mem_insert.mp m with rfl|p
    · exact pow_pos (by decide) _
    exact traces_fit _ _ _ p
  rw [mem_rows,layer _ hv]
  exact (mem_filter.mp (h.uprow m)).1

lemma Layout.full_D (h : Layout a b F) (m : v ∈ traces b F) :
    base a b + v ∈ rows (core F) ↔
    v ≠ crest b ∧ ∀ i < b, v ≠ key b F i := by
  have small := traces_fit b F v m
  have A : inner a b ∪ bits v ∈ F := (mem_filter.mp (h.uprow (mem_insert_of_mem m))).1
  have inv : strip b (inner a b ∪ bits v) = v := by
    rw [← layer _ small,← unstrip,enc_dec,project_layer _ small]
  rw [mem_rows,layer _ small,core,mem_sdiff,and_iff_right A]
  constructor
  · intro r
    constructor
    · rintro rfl
      apply r
      exact mem_insert.mpr (Or.inl (by rw [crest_bits,h.pts,inner,union_comm,
        union_sdiff_of_subset (range_mono (by omega))]))
    · intro i hi e
      apply r
      rw [e,h.key_full hi]
      exact mem_insert_of_mem (mem_image_of_mem _ (h.pt hi))
  · rintro ⟨u,d⟩ r
    rcases mem_insert.mp r with eq|im
    · apply u
      rw [← inv,eq,h.pts]
      apply bits.injective
      rw [strip_bits,crest_bits,inter_eq_right.mpr (range_mono (by omega))]
    obtain ⟨i,hi,eq⟩ := mem_image.mp im
    have ib : i < b := by
      rw [h.pts,mem_range] at hi
      by_contra! ge
      exact miss_out F i (eq.symm ▸ mem_union_left _ (inner_mem.mpr ⟨ge,hi⟩))
    apply d i ib
    rw [← inv,← eq]
    rfl

lemma cap_rows (n : ℕ) (h : ∀ S : Row, 2 ≤ S.card → (up F S).card ≤ q) :
    Cap n q (rows F) := by
  intro i j ne
  have sub : rows F ∩ bits (mark n i j) ⊆ rows (up F {i,j}) := by
    intro x m
    obtain ⟨r,p⟩ := mem_inter.mp m
    obtain ⟨_,u,v⟩ := mark_mem.mp p
    exact mem_rows.mpr (mem_filter.mpr ⟨mem_rows.mp r,insert_subset u (singleton_subset_iff.mpr v)⟩)
  exact (card_le_card sub).trans (by rw [rows_card];exact h _ (card_pair ne).ge)

end Sieve14

namespace Sieve14
open Finset Extremal

/-- The maximum is taken over all labelings, so in particular none of the
transpositions below may improve it. -/
structure Model (a b q : ℕ) (F : Fam) : Prop extends Layout a b F where
  budget : quota F = q
  best : ∀ G, Layout a b G → code (traces b G) ≤ code (traces b F)

variable {a b q i j x y v w u l : ℕ} {R S : Row} {F : Fam}

lemma model_exists (e : ∃ G, Layout a b G) : ∃ F, Model a b (14-(b+a)) F := by
  let P : Set ℕ := {n | ∃ G, Layout a b G ∧ code (traces b G) = n}
  obtain ⟨D,d⟩ := e
  have s : BddAbove P := by
    refine ⟨2^(2^b),?_⟩
    rintro _ ⟨G,h,rfl⟩
    exact le_of_lt (bound.mpr (by rw [dec_enc];exact fun _ m => mem_range.mpr (traces_fit b G _ m)))
  obtain ⟨F,h,hc⟩ := Nat.sSup_mem (show P.Nonempty from ⟨_,D,d,rfl⟩) s
  refine ⟨F,h,by rw [quota,h.pts,card_range],?_⟩
  intro G g
  rw [hc]
  exact le_csSup s ⟨G,g,rfl⟩

lemma Model.size_a (h : Model a b q F) : 2 ≤ a ∧ a ≤ 4 := by
  have lo := h.size _ h.bottom
  have hi := h.toPacked.small_min (A := inner a b)
    (fun R r => by rw [inner_card];exact h.minimal R r)
  rw [inner_card] at lo hi
  exact ⟨lo,hi.1⟩

def transpose (i j v : ℕ) := code ((bits v).image (Equiv.swap i j))

lemma swap_mem : x ∈ R.image (Equiv.swap i j) ↔ Equiv.swap i j x ∈ R := by
  constructor
  · intro m
    obtain ⟨k,mk,rfl⟩ := mem_image.mp m
    rwa [Equiv.swap_apply_self]
  · exact fun h => mem_image.mpr ⟨_,h,Equiv.swap_apply_self _ _ _⟩

lemma tr_bits : x ∈ bits (transpose i j v) ↔ Equiv.swap i j x ∈ bits v := by
  rw [transpose,dec_enc,swap_mem]

lemma tr_self (i j v : ℕ) : transpose i j (transpose i j v) = v := by
  apply bits.injective
  ext x
  rw [tr_bits,tr_bits,Equiv.swap_apply_self]

lemma tr_comm (i j v : ℕ) : transpose i j v = transpose j i v := by
  rw [transpose,Equiv.swap_comm,← transpose]

lemma tr_fix (h : i ∈ bits v ↔ j ∈ bits v) : transpose i j v = v := by
  apply bits.injective
  ext x
  rw [tr_bits,Equiv.swap_apply_def]
  split
  · subst x; exact h.symm
  split
  · subst x;exact h
  · rfl

lemma tr_rise (ji : j < i) (pj : j ∈ bits v) (pi : i ∉ bits v) :
    transpose i j v = v + shift i j ∧ v < transpose i j v := by
  let D := (bits v).erase j
  have lo : v = 2^j + code D := by
    rw [← stack _ D (notMem_erase _ _),show insert j D = bits v from insert_erase pj,enc_dec]
  have hi : transpose i j v = 2^i + code D := by
    rw [← stack _ D (fun p => pi (mem_erase.mp p).2)]
    apply bits.injective
    ext x
    rw [tr_bits,dec_enc,mem_insert]
    simp only [D,mem_erase,Equiv.swap_apply_def]
    grind
  have p : 2^j < 2^i := Nat.pow_lt_pow_right (by decide) ji
  change transpose i j v = v + (2^i - 2^j) ∧ _
  omega

lemma swap_range {n : ℕ} (hi : i < n) (hj : j < n) :
    Equiv.swap i j x < n ↔ x < n := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

lemma Model.prefer (h : Model a b q F) (hi : i < b) (hj : j < b) :
    code ((traces b F).image (transpose i j)) ≤ code (traces b F) := by
  let σ := Equiv.swap i j
  let G := F.image (image σ)
  have ss : (inner a b).image σ = inner a b := by
    ext x
    rw [swap_mem,inner_mem,inner_mem,← not_lt,← not_lt,swap_range hi hj,
      swap_range (by omega : i < b+a) (by omega : j < b+a)]
  have g : Layout a b G := by
    obtain ⟨p,e⟩ := relabel h.toPacked σ
    refine ⟨p,?_,ss ▸ mem_image_of_mem (image σ) h.bottom,?_⟩
    · rw [e,h.pts]
      ext x
      rw [swap_mem,mem_range,mem_range,swap_range (by omega : i < b+a) (by omega : j < b+a)]
    · intro R m
      obtain ⟨A,r,rfl⟩ := mem_image.mp m
      rw [card_image_of_injective _ σ.injective]
      exact h.minimal _ r
  refine le_trans ?_ (h.best G g)
  apply sub_le
  rw [dec_enc,dec_enc]
  intro u hu
  obtain ⟨v,m,rfl⟩ := mem_image.mp hu
  obtain ⟨ne,R,r,rfl⟩ := mem_traces.mp m
  refine mem_traces.mpr ⟨?_,_,mem_image_of_mem (image σ) r,?_⟩
  · intro bad
    have z : transpose i j 0 = 0 := tr_fix (by simp)
    apply ne
    rw [← tr_self i j (strip b R),bad,z]
  apply bits.injective
  ext x
  rw [strip_bits,mem_inter,swap_mem,mem_range,tr_bits,strip_bits,mem_inter,mem_range,
    swap_range hi hj]

end Sieve14

namespace Sieve14
open Finset Extremal

/-- The chosen traces are a decreasing prefix. -/
structure Front (T : Row) (l : ℕ) : Prop where
  sub : bits l ⊆ T
  above : ∀ x ∈ T \ bits l, ∀ v ∈ bits l, x < v

/-- Largest remaining trace, if any. -/
def Next (T : Row) (l v : ℕ) :=
  v ∈ T \ bits l ∧ ∀ w ∈ T \ bits l, w ≤ v

variable {a b q i j x y v w u l : ℕ} {F : Fam} {T : Row}

lemma Front.above_mem (p : Front T l) (m : x ∈ T) (n : v ∈ bits l) (le : v ≤ x) :
    x ∈ bits l :=
  Classical.byContradiction fun f => (p.above _ (mem_sdiff.mpr ⟨m,f⟩) _ n).not_ge le

lemma section_mem : x ∈ bits (sectionOf b i j l) ↔
    x ∈ bits l ∧ x < 2^b ∧ i ∈ bits x ∧ j ∉ bits x := by
  change x ∈ bits (l &&& remove (column b i) (column b j)) ↔ _
  rw [andBits,mem_inter,remBits,mem_sdiff,col_mem,col_mem]
  tauto

lemma rival_mem : x ∈ bits (rival b i j l) ↔
    ∃ z ∈ bits (sectionOf b j i l), x = z + shift i j := by
  change x ∈ bits (sectionOf b j i l <<< shift i j) ↔ _
  rw [shl]
  constructor
  · rintro ⟨e,p⟩
    exact ⟨_,p,by omega⟩
  · rintro ⟨z,m,rfl⟩
    rw [Nat.add_sub_cancel]
    exact ⟨by omega,m⟩

lemma tr_image : x ∈ T.image (transpose i j) ↔ transpose i j x ∈ T := by
  constructor
  · intro m
    obtain ⟨k,mk,rfl⟩ := mem_image.mp m
    rwa [tr_self]
  · exact fun h => mem_image.mpr ⟨_,h,tr_self _ _ _⟩

/-- If a swap gains a word, at least as high a word must be lost.
The greatest loss has the higher coordinate. -/
lemma Model.deflect (h : Model a b q F) (ib : i < b) (ji : j < i)
    (m : v ∈ traces b F) (n : transpose i j v ∉ traces b F) :
    ∃ w ∈ traces b F, transpose i j w ∉ traces b F ∧ transpose i j v ≤ w ∧
      i ∈ bits w ∧ j ∉ bits w := by
  let T := traces b F
  let B := T.image (transpose i j)
  have disagree : v ∈ T \ B := mem_sdiff.mpr ⟨m,fun e => n (tr_image.mp e)⟩
  obtain ⟨w,wd,high⟩ := (T \ B).exists_max_image id ⟨v,disagree⟩
  have other (z) (zm : z ∈ T) (zn : transpose i j z ∉ T) : transpose i j z ≤ w := by
    by_contra! lt
    apply (h.prefer ib (ji.trans ib)).not_gt
    rw [lexLess,dec_enc,dec_enc]
    exact ⟨_,mem_image_of_mem _ zm,zn,fun r mr nr =>
      lt_of_le_of_lt (high _ (mem_sdiff.mpr ⟨mr,nr⟩)) lt⟩
  obtain ⟨wm,wn⟩ := mem_sdiff.mp wd
  have wn' : transpose i j w ∉ T := fun e => wn (tr_image.mpr e)
  refine ⟨w,wm,wn',other v m n,?_⟩
  have diff : ¬(i ∈ bits w ↔ j ∈ bits w) := fun e => wn' ((tr_fix e).symm ▸ wm)
  have grow : ¬(j ∈ bits w ∧ i ∉ bits w) :=
    fun e => (other w wm wn').not_gt (tr_rise ji e.1 e.2).2
  tauto

lemma Model.reflection (h : Model a b q F) (ib : i < b) (ji : j < i)
    (p : Front (traces b F) l) (m : v ∈ traces b F) (n : transpose i j v ∉ traces b F)
    (e : ∀ w ∈ traces b F, transpose i j v ≤ w → w ∈ bits l) :
    ∃ w ∈ bits (sectionOf b i j l), w ∉ bits (rival b i j l) ∧ transpose i j v ≤ w := by
  obtain ⟨w,wT,out,le,a₁,a₂⟩ := h.deflect ib ji m n
  refine ⟨w,section_mem.mpr ⟨e _ wT le,traces_fit _ _ _ wT,a₁,a₂⟩,?_,le⟩
  intro r
  obtain ⟨z,hz,rfl⟩ := rival_mem.mp r
  obtain ⟨m',_,jz,iz⟩ := section_mem.mp hz
  apply out
  rw [← (tr_rise ji jz iz).1,tr_self]
  exact p.sub m'

lemma Model.comparison (h : Model a b q F) (ib : i < b) (ji : j < i)
    (p : Front (traces b F) l) :
    rival b i j l ≤ sectionOf b i j l := by
  by_contra! bad
  obtain ⟨u,hu,nu,high⟩ := lexLess.mp bad
  obtain ⟨v,vm,rfl⟩ := rival_mem.mp hu
  obtain ⟨vl,_,jv,iv⟩ := section_mem.mp vm
  obtain ⟨eq,gt⟩ := tr_rise ji jv iv
  have lead : ∀ w ∈ traces b F, transpose i j v ≤ w → w ∈ bits l :=
    fun _ m le => p.above_mem m vl (gt.le.trans le)
  have n : transpose i j v ∉ traces b F := by
    intro m
    apply nu
    rw [← eq]
    exact section_mem.mpr ⟨lead _ m le_rfl,traces_fit _ _ _ m,
      by rw [tr_bits,Equiv.swap_apply_left];exact jv,by rw [tr_bits,Equiv.swap_apply_right];exact iv⟩
  obtain ⟨w,wd,ne,le⟩ := h.reflection ib ji p (p.sub vl) n lead
  rw [eq] at le
  exact (high w wd ne).not_ge le

lemma Model.prune (h : Model a b q F) (ib : i < b) (ji : j < i)
    (p : Front (traces b F) l) (n : Next (traces b F) l v)
    (eq : sectionOf b i j l = rival b i j l) :
    v ∉ bits (remove (column b j) (column b i)) := by
  rw [remBits,mem_sdiff,col_mem,col_mem]
  rintro ⟨⟨sm,jv⟩,e⟩
  have iv : i ∉ bits v := fun t => e ⟨sm,t⟩
  obtain ⟨r,gt⟩ := tr_rise ji jv iv
  have lead (w) (m : w ∈ traces b F) (le : transpose i j v ≤ w) : w ∈ bits l :=
    Classical.byContradiction fun nn => (gt.trans_le le).not_ge (n.2 _ (mem_sdiff.mpr ⟨m,nn⟩))
  by_cases m : transpose i j v ∈ traces b F
  · have mm : transpose i j v ∈ bits (sectionOf b i j l) :=
      section_mem.mpr ⟨lead _ m le_rfl,traces_fit _ _ _ m,
        by rw [tr_bits,Equiv.swap_apply_left];exact jv,by rw [tr_bits,Equiv.swap_apply_right];exact iv⟩
    rw [eq,r] at mm
    obtain ⟨z,hz,ez⟩ := rival_mem.mp mm
    have vz := Nat.add_right_cancel ez
    exact (mem_sdiff.mp n.1).2 (vz.symm ▸ (section_mem.mp hz).1)
  obtain ⟨w,wd,ne,_⟩ := h.reflection ib ji p (mem_sdiff.mp n.1).1 m lead
  exact ne (eq ▸ wd)

end Sieve14

namespace Sieve14
open Finset Extremal

/-- In a node, l is the chosen prefix, e its full lifts in the core, and
o records the outside points whose greatest avoiding trace has not yet
occurred. The upper table u bounds every possible remaining trace.
Its refinement y need only contain the largest remaining trace. -/
structure Ready (a b : ℕ) (F : Fam) (s : Node) : Prop where
  front : Front (traces b F) s.l
  peak : crest b ∈ bits s.l
  slots : a + (bits s.l).card + s.r = 14
  extra : ∀ v, v ∈ bits s.e ↔ v ∈ bits s.l ∧ base a b + v ∈ rows (core F)
  unseen : ∀ i, i ∈ bits s.o ↔ i < b ∧ key b F i ∉ bits s.l
  upper : traces b F \ bits s.l ⊆ bits s.u
  head : ∀ v, Next (traces b F) s.l v → v ∈ bits s.y

variable {a b q i j v w x u l m : ℕ} {F : Fam} {s : Node}

lemma Model.start (h : Model a b q F) : Ready a b F (root a b) := by
  let k := crest b
  have hp : k ∈ traces b F := h.toLayout.peak
  have kn := (mem_traces.mp hp).1
  have il : bits (root a b).l = {k} := oneBit k
  have so : bits (root a b).o = range b := crest_bits _
  have lo : bits (root a b).l ⊆ traces b F := by rw [il];exact singleton_subset_iff.mpr hp
  have small (x) (hx : x ∈ traces b F \ bits (root a b).l) : x < k ∧ x ≠ 0 := by
    rw [il,mem_sdiff,mem_singleton] at hx
    exact ⟨lt_of_le_of_ne (crest_max (traces_fit _ _ _ hx.1)) hx.2,(mem_traces.mp hx.1).1⟩
  have high : traces b F \ bits (root a b).l ⊆ bits (2^k-2) := by
    intro x hx
    obtain ⟨lt,ne⟩ := small x hx
    have t : k = k-1+1 := by omega
    have r : 2^k-2 = (2^(k-1)-1) <<< 1 := by
      rw [show 2^k = 2^(k-1)*2 by rw [← pow_succ,← t],Nat.shiftLeft_eq]
      have : 0 < (2 : ℕ)^(k-1) := pow_pos (by decide) _
      omega
    rw [r,shl,initial,mem_range]
    omega
  refine ⟨⟨lo,?_⟩,?_,?_,?_,?_,high,fun _ w => high w.1⟩
  · intro x hx v hv
    rw [il,mem_singleton] at hv
    exact hv.symm ▸ (small x hx).1
  · rw [il];exact mem_singleton_self _
  · rw [il,card_singleton]
    change a+1+(13-a) = 14
    have := h.size_a;omega
  · intro v
    have ie : (root a b).e = 0 := rfl
    rw [ie,empty_bits,il,mem_singleton]
    simp only [notMem_empty,false_iff,not_and]
    rintro rfl z
    exact ((h.toLayout.full_D hp).mp z).1 rfl
  · intro i
    rw [so,mem_range,il,mem_singleton]
    refine ⟨fun hi => ⟨hi,?_⟩,And.left⟩
    intro eq
    apply key_out b i F
    rw [eq,crest_bits]
    exact mem_range.mpr hi

lemma Ready.room (p : Ready a b F s) (h : Model a b q F) :
    (traces b F \ bits s.l).card ≤ s.r := by
  have := h.toLayout.limit
  have := card_sdiff_add_card_eq_card p.front.sub
  have := p.slots
  omega

lemma Ready.potential (p : Ready a b F s) (h : Model a b q F) :
    (traces b F \ bits s.l).card ≤ pop s.r s.u := by
  rw [pop_correct]
  exact le_min (p.room h) (card_le_card p.upper)

lemma Ready.holes_count (p : Ready a b F s) (h : Model a b q F) :
    pop 16 s.o ≤ pop s.r s.u := by
  rw [pop_correct 16]
  refine (min_le_right _ _).trans (le_trans ?_ (p.potential h))
  apply card_le_card_of_injOn (key b F)
  · intro i m
    obtain ⟨e,n⟩ := (p.unseen i).mp m
    exact mem_sdiff.mpr ⟨h.toLayout.key_mem e,n⟩
  · exact h.toLayout.distinct_keys.mono fun i m => mem_range.mpr ((p.unseen i).mp m).1

lemma Ready.complete (p : Ready a b F s) (h : Model a b q F) (st : s.r = 0 ∨ s.y = 0) :
    traces b F = bits s.l ∧ s.o = 0 := by
  have e : traces b F = bits s.l := by
    refine Subset.antisymm ?_ p.front.sub
    by_contra bad
    obtain ⟨v,m,n⟩ := not_subset.mp bad
    have ne : (traces b F \ bits s.l).Nonempty := ⟨v,mem_sdiff.mpr ⟨m,n⟩⟩
    rcases st with r|y
    · have := card_pos.mpr ne
      have := p.room h
      omega
    obtain ⟨w,mw,top⟩ := exists_max_image _ id ne
    have := p.head w ⟨mw,top⟩
    rw [y,empty_bits] at this
    exact notMem_empty _ this
  refine ⟨e,?_⟩
  apply bits.injective
  rw [empty_bits]
  apply eq_empty_iff_forall_notMem.mpr
  intro i m
  obtain ⟨ib,n⟩ := (p.unseen i).mp m
  rw [← e] at n
  exact n (h.toLayout.key_mem ib)

lemma Ready.skip (p : Ready a b F s) (hn : ¬Next (traces b F) s.l v) :
    Ready a b F (s.skip v) := by
  refine {p with head := ?_}
  intro x nx
  change x ∈ bits (remove s.y (2^v))
  rw [remBits,oneBit,mem_sdiff,mem_singleton]
  exact ⟨p.head _ nx,fun e => hn (e ▸ nx)⟩

lemma Ready.swap (p : Ready a b F s) (h : Model a b q F) (ib : i < b) (ji : j < i)
    (eq : sectionOf b i j s.l = rival b i j s.l) :
    Ready a b F (s.swapCut b i j) := by
  refine {p with head := ?_}
  intro x nx
  change x ∈ bits (remove s.y (remove (column b j) (column b i)))
  rw [remBits,mem_sdiff]
  exact ⟨p.head _ nx,h.prune ib ji p.front nx eq⟩

lemma Ready.restrict (p : Ready a b F s) (free : ∀ v ∈ traces b F \ bits s.l, v ∉ bits m) :
    Ready a b F (s.restrict m) := by
  refine {p with upper := ?_, head := ?_}
  · change traces b F \ bits s.l ⊆ bits (remove s.u m)
    rw [remBits]
    exact fun v r => mem_sdiff.mpr ⟨p.upper r,free v r⟩
  · intro x nx
    change x ∈ bits (remove s.y m)
    rw [remBits]
    exact mem_sdiff.mpr ⟨p.head _ nx,free x nx.1⟩

end Sieve14

namespace Sieve14
open Finset Extremal

variable {a b q i j v w x u l : ℕ} {F : Fam} {s : Node}

lemma Ready.first_missing (p : Ready a b F s) (h : Model a b q F)
    (n : Next (traces b F) s.l v) :
    i ∈ bits (remove s.o v) ↔ i < b ∧ key b F i = v := by
  rw [remBits,mem_sdiff,p.unseen]
  obtain ⟨vm,vn⟩ := mem_sdiff.mp n.1
  constructor
  · rintro ⟨⟨ib,no⟩,e⟩
    exact ⟨ib,le_antisymm (n.2 _ (mem_sdiff.mpr ⟨h.toLayout.key_mem ib,no⟩))
      (key_maximum vm ib e)⟩
  · rintro ⟨ib,eq⟩
    rw [← eq] at vn ⊢
    exact ⟨⟨ib,vn⟩,key_out _ _ _⟩

lemma Ready.only_one (p : Ready a b F s) (h : Model a b q F)
    (n : Next (traces b F) s.l v) : pop 2 (remove s.o v) < 2 := by
  have cnt : (bits (remove s.o v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i m j r
    obtain ⟨ib,ii⟩ := (p.first_missing h n).mp m
    obtain ⟨jb,jj⟩ := (p.first_missing h n).mp r
    exact h.toLayout.distinct_keys (mem_range.mpr ib) (mem_range.mpr jb) (ii.trans jj.symm)
  rw [pop_correct];omega

lemma Ready.full_iff (p : Ready a b F s) (h : Model a b q F)
    (n : Next (traces b F) s.l v) :
    base a b + v ∈ rows (core F) ↔ remove s.o v = 0 := by
  obtain ⟨vm,vn⟩ := mem_sdiff.mp n.1
  rw [h.toLayout.full_D vm,← bits.injective.eq_iff,empty_bits,eq_empty_iff_forall_notMem]
  constructor
  · exact fun t i r => t.2 i ((p.first_missing h n).mp r).1 ((p.first_missing h n).mp r).2.symm
  · exact fun f => ⟨fun e => vn (e.symm ▸ p.peak),
      fun i ib e => f _ ((p.first_missing h n).mpr ⟨ib,e.symm⟩)⟩

lemma Ready.more (p : Ready a b F s) (h : Model a b q F)
    (n : Next (traces b F) s.l v) : Ready a b F (s.more b v) := by
  let t := s.more b v
  obtain ⟨vm,vn⟩ := mem_sdiff.mp n.1
  have tl : bits t.l = insert v (bits s.l) := by
    change bits (s.l ||| 2^v) = _
    rw [orBits,oneBit,union_comm,singleton_union]
  have lo : bits t.l ⊆ traces b F := by rw [tl];exact insert_subset vm p.front.sub
  have rest (w) (m : w ∈ traces b F \ bits t.l) : w ∈ traces b F \ bits s.l ∧ w < v := by
    rw [tl] at m
    obtain ⟨wm,wn⟩ := mem_sdiff.mp m
    have d := mem_sdiff.mpr ⟨wm,fun a => wn (mem_insert_of_mem a)⟩
    exact ⟨d,lt_of_le_of_ne (n.2 w d) (fun e => wn (mem_insert.mpr (Or.inl e)))⟩
  let hi := s.u &&& (2^v-1)
  have cover : traces b F \ bits t.l ⊆ bits hi := by
    intro w m
    unfold hi
    rw [andBits,initial,mem_inter,mem_range]
    exact ⟨p.upper (rest _ m).1,(rest _ m).2⟩
  have next : traces b F \ bits t.l ⊆ bits t.u := by
    change traces b F \ bits t.l ⊆ bits (hi &&& pre b v (t.l ||| hi) b)
    rw [andBits]
    intro w m
    have wm := (mem_sdiff.mp m).1
    have j := h.toLayout.trace_union _ vm _ wm
    have m' : code (bits v ∪ bits w) ∈ bits (t.l ||| hi) := by
      rw [orBits]
      exact mem_union.mpr (or_iff_not_imp_left.mpr (fun e => cover (mem_sdiff.mpr ⟨j,e⟩)))
    refine mem_inter.mpr ⟨cover m,?_⟩
    simpa only [enc_dec] using pre_retains (bound.mp (traces_fit _ _ _ vm))
      (bound.mp (traces_fit _ _ _ wm)) m'
  change Ready a b F t
  refine ⟨⟨lo,?_⟩,?_,?_,?_,?_,next,fun _ nx => next nx.1⟩
  · intro w m u r
    rw [tl] at r
    rcases mem_insert.mp r with rfl|a'
    · exact (rest w m).2
    exact p.front.above _ (rest w m).1 _ a'
  · rw [tl];exact mem_insert_of_mem p.peak
  · have ge : 1 ≤ s.r := le_trans (card_pos.mpr ⟨_,n.1⟩) (p.room h)
    have := p.slots
    rw [tl,card_insert_of_notMem vn]
    change a+_+(s.r-1) = 14
    omega
  · intro w
    rw [tl,mem_insert]
    change w ∈ bits (if (remove s.o v == 0) = true then s.e ||| 2^v else s.e) ↔ _
    have ex := p.full_iff h n
    simp only [beq_iff_eq]
    by_cases e : remove s.o v = 0
    · rw [if_pos e,orBits,mem_union,oneBit,mem_singleton,p.extra]
      have := ex.mpr e
      grind
    · rw [if_neg e,p.extra]
      grind
  · intro i
    rw [tl,mem_insert]
    change i ∈ bits (s.o &&& v) ↔ _
    rw [andBits,mem_inter]
    have z := p.first_missing (i := i) h n
    rw [remBits,mem_sdiff] at z
    have := p.unseen i
    tauto

end Sieve14

namespace Sieve14
open Finset Extremal

variable {a b q i j v w x y : ℕ} {F : Fam} {G L : Row} {s : Node}

/-- In each fiber, the missing inside points determine the row. -/
def fiber (b : ℕ) (G : Row) (v : ℕ) := G.filter fun x => outside b x = v
def gap (a b x : ℕ) := inner a b \ bits x
def piece (b : ℕ) (G L : Row) := G.filter fun x => outside b x ∈ L

lemma fiber_mem : x ∈ fiber b G v ↔ x ∈ G ∧ outside b x = v := mem_filter
lemma piece_mem : x ∈ piece b G L ↔ x ∈ G ∧ outside b x ∈ L := mem_filter

lemma piece_count (b : ℕ) (G L : Row) :
    (piece b G L).card = ∑ v ∈ L, (fiber b G v).card := by
  have m : Set.MapsTo (outside b) (piece b G L) L := fun _ a => (piece_mem.mp a).2
  rw [card_eq_sum_card_fiberwise m]
  refine sum_congr rfl fun v hv => congrArg Finset.card ?_
  ext x
  rw [mem_filter,piece_mem,fiber_mem];grind

lemma rows_sub {H : Fam} (h : F ⊆ H) : rows F ⊆ rows H := image_mono _ h

lemma Model.capD (h : Model a b q F) : Cap (b+a) q (rows (core F)) := by
  rw [← h.budget]
  exact cap_rows _ fun _ r => h.toPacked.capacity r

lemma Model.capF (h : Model a b q F) : Cap (b+a) 13 (rows F) := cap_rows _ h.safe

lemma recover (hx : x < 2^(b+a)) :
    bits x = (inner a b \ gap a b x) ∪ bits (outside b x) := by
  rw [outside_bits]
  ext i
  have lo (m : i ∈ bits x) := mem_range.mp (bound.mp hx m)
  simp only [gap,mem_union,mem_sdiff,mem_inter,inner_mem,mem_range]
  grind

lemma gap_inj (fit : Fits (b+a) G) : Set.InjOn (gap a b) (fiber b G v) := by
  intro x hx y hy e
  obtain ⟨xm,xv⟩ := fiber_mem.mp hx
  obtain ⟨ym,yv⟩ := fiber_mem.mp hy
  apply bits.injective
  rw [recover (fit _ xm),recover (fit _ ym),xv,yv,e]

lemma gap_small (h : Model a b q F) (m : x ∈ fiber b (rows F) v) :
    (gap a b x).card ≤ (bits v).card := by
  obtain ⟨r,e⟩ := fiber_mem.mp m
  have mz := h.minimal _ (mem_rows.mp r)
  have t : (bits x).card ≤ (inner a b \ gap a b x).card + (bits v).card := by
    conv_lhs => rw [recover (h.toLayout.fits _ r),e]
    exact card_union_le _ _
  have u : (inner a b \ gap a b x).card + (gap a b x).card = a :=
    (card_sdiff_add_card_eq_card sdiff_subset).trans (inner_card _ _)
  omega

lemma gap_zero (h : Model a b q F) (m : x ∈ fiber b (rows F) v) (z : gap a b x = ∅) :
    x = base a b + v := by
  obtain ⟨r,e⟩ := fiber_mem.mp m
  have hv : v < 2^b := by rw [← e,bound,outside_bits];exact inter_subset_right
  apply bits.injective
  rw [recover (h.toLayout.fits _ r),e,z,sdiff_empty,layer _ hv]

lemma proj_zero (h : Model a b q F) (r : x ∈ rows F) (e : outside b x = 0) : x = base a b := by
  have u := fiber_mem.mpr ⟨r,e⟩
  have z := gap_small h u
  rw [empty_bits,card_empty,Nat.le_zero,card_eq_zero] at z
  exact gap_zero h u z

lemma max_fiber (h : Model a b q F) (v : ℕ) : (fiber b (rows F) v).card ≤ 2^a := by
  rw [← inner_card a b,← card_powerset]
  exact card_le_card_of_injOn (gap a b) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (gap_inj h.toLayout.fits)

lemma singleton_fiber (h : Model a b q F) (size : (bits v).card ≤ 1) :
    (fiber b (rows F) v).card ≤ a+1 := by
  let W := (inner a b).image (fun i => ({i} : Row))
  have boundW : W.card ≤ a := card_image_le.trans (inner_card _ _).le
  refine le_trans ?_ ((card_insert_le ∅ W).trans (Nat.add_le_add_right boundW _))
  apply card_le_card_of_injOn (gap a b) _ (gap_inj h.toLayout.fits)
  intro x hx
  have one := (gap_small h hx).trans size
  by_cases z : (gap a b x).card = 0
  · rw [card_eq_zero.mp z];exact mem_insert_self _ _
  obtain ⟨i,e⟩ := card_eq_one.mp (show (gap a b x).card = 1 by omega)
  have mi : i ∈ gap a b x := by simp [e]
  exact mem_insert_of_mem (mem_image.mpr ⟨i,(mem_sdiff.mp mi).1,e.symm⟩)

lemma fiber_sub {H : Row} (s : G ⊆ H) : fiber b G v ⊆ fiber b H v :=
  filter_subset_filter _ s

lemma Model.uniform (h : Model a b q F) (v : ℕ) :
    (fiber b (rows (core F)) v).card ≤ load a q := by
  have sub := rows_sub (subcore (F := F))
  have le := card_le_card (fiber_sub (b := b) (v := v) sub)
  by_cases two : a = 2
  · have mx := max_fiber h v
    rw [two] at mx
    rw [load,two];exact le.trans mx
  have w : load a q = max (a+1) q := by
    simp only [load,beq_iff_eq,two,if_false,Nat.ble_eq]
    split <;> omega
  rw [w]
  by_cases size : (bits v).card ≤ 1
  · exact le.trans ((singleton_fiber h size).trans (le_max_left _ _))
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (not_le.mp size)
  refine le_trans (card_le_card ?_) ((h.capD i j ne).trans (le_max_right _ _))
  intro x hx
  obtain ⟨r,rfl⟩ := fiber_mem.mp hx
  rw [outside_bits] at hi hj
  exact mem_inter.mpr ⟨r,mark_mem.mpr ⟨h.toLayout.fits _ (sub r),(mem_inter.mp hi).1,
    (mem_inter.mp hj).1⟩⟩

lemma Model.mass (h : Model a b q F) (L : Row) :
    (piece b (rows (core F)) L).card ≤ load a q * L.card := by
  rw [piece_count,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun v _ => h.uniform v

end Sieve14

namespace Sieve14
open Finset Extremal
variable {a b q i j v w x y l e : ℕ} {F : Fam} {G L : Row} {s : Node}

lemma hole_iff : v ∈ bits (holes b l) ↔ v ∈ bits l ∧ v < 2^b ∧ (bits v).card = 1 := by
  change v ∈ bits (l &&& remove (enough b 1) (enough b 2)) ↔ _
  rw [andBits,mem_inter,remBits,mem_sdiff,enough_mem,enough_mem]
  grind

/-- At a = 2 there are four possible gaps. The empty gap is available
only for extra traces. The full gap is impossible over a singleton. -/
lemma Ready.fine (p : Ready a b F s) (h : Model a b q F) (two : a = 2)
    (sub : bits l ⊆ bits s.l) (m : v ∈ bits l) :
    (fiber b (rows (core F)) v).card + (if v ∈ bits (holes b l) then 1 else 0) ≤
      3 + (if v ∈ bits s.e then 1 else 0) := by
  let H := fiber b (rows (core F)) v
  let W := H.image (gap a b)
  let I := inner a b
  have ci : I.card = 2 := (inner_card _ _).trans two
  have ff : Fits (b+a) (rows (core F)) :=
    fun x r => h.toLayout.fits _ (rows_sub subcore r)
  have cw : W.card = H.card := card_image_iff.mpr (gap_inj ff)
  have zero : W.card + 1 ≤ (insert (∅ : Row) W).card + (if v ∈ bits s.e then 1 else 0) := by
    by_cases z : (∅ : Row) ∈ W
    · obtain ⟨x,hx,g⟩ := mem_image.mp z
      have xx := gap_zero h (fiber_sub (rows_sub subcore) hx) g
      have ev := (p.extra v).mpr ⟨sub m,xx ▸ (fiber_mem.mp hx).1⟩
      rw [insert_eq_of_mem z,if_pos ev]
    · rw [card_insert_of_notMem z]
      omega
  have full : (insert (∅ : Row) W).card + (if v ∈ bits (holes b l) then 1 else 0) ≤
      (insert I (insert (∅ : Row) W)).card := by
    split
    next hole =>
      have ne : I ∉ insert (∅ : Row) W := by
        intro n
        rcases mem_insert.mp n with z|z
        · rw [z,card_empty] at ci;omega
        obtain ⟨x,hx,g⟩ := mem_image.mp z
        have sm := gap_small h (fiber_sub (rows_sub subcore) hx)
        rw [g,ci,(hole_iff.mp hole).2.2] at sm
        omega
      rw [card_insert_of_notMem ne]
    rw [Nat.add_zero]
    exact card_le_card (subset_insert _ _)
  have cp : (insert I (insert (∅ : Row) W)).card ≤ 4 := by
    have boundI : insert I (insert (∅ : Row) W) ⊆ I.powerset := by
      refine insert_subset (mem_powerset.mpr Subset.rfl) (insert_subset (mem_powerset.mpr (empty_subset _)) ?_)
      intro D d
      obtain ⟨x,_,rfl⟩ := mem_image.mp d
      exact mem_powerset.mpr sdiff_subset
    have z := card_le_card boundI
    rw [card_powerset,ci] at z
    exact z
  change H.card + _ ≤ _
  omega

lemma Ready.weight (p : Ready a b F s) (h : Model a b q F)
    (sub : bits l ⊆ bits s.l) :
    (piece b (rows (core F)) (bits l)).card ≤ weigh a b q l s.e := by
  have small : (bits l).card ≤ 16 := by
    have := p.slots
    have := card_le_card sub
    omega
  have z : pop 16 l = (bits l).card := by rw [pop_correct,min_eq_right small]
  rw [weigh]
  simp only [beq_iff_eq,z]
  split
  next two =>
    have le := sum_le_sum (s := bits l) fun v m => p.fine h two sub m
    rw [sum_add_distrib,sum_add_distrib,← piece_count,sum_ite_mem,sum_ite_mem,inter_eq_right.mpr
      (show bits (holes b l) ⊆ bits l from fun _ r => (hole_iff.mp r).1),
      sum_const,sum_const,sum_const] at le
    simp only [smul_eq_mul,mul_one] at le
    have small' := (card_le_card (inter_subset_left (s₁ := bits l) (s₂ := bits s.e))).trans small
    change _ ≤ 3 * (bits l).card + pop 16 (l &&& s.e) - pop 16 (holes b l)
    rw [pop_correct,andBits,min_eq_right small',pop_correct]
    omega
  exact h.mass _

end Sieve14

namespace Sieve14
open Finset Extremal

variable {a b q i j v w x y n c d r l m : ℕ} {F : Fam} {G L : Row} {s : Node}

lemma piece_union (b : ℕ) (G L R : Row) :
    (piece b G (L ∪ R)).card ≤ (piece b G L).card + (piece b G R).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x p
  simp only [piece_mem,mem_union] at *
  tauto

lemma piece_charge (fit : Fits n G) (cap : Cap n q G) (leg : legal d c = true) :
    (piece b G (bits (marks b d c))).card ≤ d*q := by
  induction d generalizing c with
  | zero => simp [marks,piece]
  | succ d ih =>
    let i := c/8%8
    let j := c%8
    rw [legal] at leg
    split at leg
    · contradiction
    next ne =>
      have h : i ≠ j := fun e => ne (beq_iff_eq.mpr e)
      have cost : (piece b G (bits (mark b i j))).card ≤ q := by
        refine le_trans (card_le_card ?_) (cap i j h)
        intro x r
        obtain ⟨m,p⟩ := piece_mem.mp r
        obtain ⟨_,u,v⟩ := mark_mem.mp p
        rw [outside_bits] at u v
        exact mem_inter.mpr ⟨m,mark_mem.mpr ⟨fit x m,(mem_inter.mp u).1,(mem_inter.mp v).1⟩⟩
      change (piece b G (bits (mark b i j ||| marks b d (c/64)))).card ≤ _
      rw [orBits,Nat.succ_mul,add_comm (d*q)]
      exact (piece_union _ _ _ _).trans (Nat.add_le_add cost (ih leg))

lemma Ready.partition (_p : Ready a b F s) (h : Model a b q F) (sub : G ⊆ rows F)
    (M : Row) :
    G.card ≤ 1 + (piece b G M).card + (piece b G (bits s.l \ M)).card +
      (piece b G ((traces b F \ bits s.l) \ M)).card := by
  let D := {base a b} ∪ piece b G M
  have dl : D.card ≤ 1 + (piece b G M).card := by
    refine (card_union_le _ _).trans ?_
    rw [card_singleton]
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add dl le_rfl)) le_rfl))
  intro x r
  by_cases jm : outside b x ∈ M
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (piece_mem.mpr ⟨r,jm⟩)))
  rcases mem_insert.mp (row_proj (b := b) (sub r)) with z|t
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_singleton.mpr (proj_zero h (sub r) z))))
  by_cases inL : outside b x ∈ bits s.l
  · exact mem_union_left _ (mem_union_right _ (piece_mem.mpr ⟨r,mem_sdiff.mpr ⟨inL,jm⟩⟩))
  exact mem_union_right _ (piece_mem.mpr ⟨r,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨t,inL⟩,jm⟩⟩)

lemma Ready.no_short (p : Ready a b F s) (h : Model a b q F) (leg : legal d c = true)
    (mc : ((traces b F \ bits s.l) \ bits (marks b d c)).card ≤ r) :
    short a b q (remove s.l (marks b d c)) s.e d r ≠ true := by
  let M := bits (marks b d c)
  let J := (traces b F \ bits s.l) \ M
  let L := remove s.l (marks b d c)
  have le : bits L = bits s.l \ M := remBits _ _
  have lsub : bits L ⊆ bits s.l := by rw [le];exact sdiff_subset
  have cL : pop 16 L = (bits L).card := by
    rw [pop_correct,min_eq_right]
    have := card_le_card lsub
    have := p.slots
    omega
  have cost := piece_charge (b := b) (fun x g => h.toLayout.fits x (rows_sub subcore g)) h.capD leg
  have count := p.partition h (rows_sub subcore) M
  rw [← le] at count
  have known := p.weight h lsub
  have rest := (h.mass J).trans (Nat.mul_le_mul_left _ mc)
  have floor : q+20 ≤ (rows (core F)).card := by
    rw [rows_card,← h.budget,quota]
    have := h.toPacked.leftover
    have := h.wide
    omega
  have econ : q+19 ≤ weigh a b q L s.e + (d*q + load a q*r) := by
    change (rows (core F)).card ≤ 1 + (piece b (rows (core F)) M).card +
      (piece b (rows (core F)) (bits L)).card + (piece b (rows (core F)) J).card at count
    change (piece b (rows (core F)) M).card ≤ d*q at cost
    omega
  rw [short]
  split
  next cheap =>
    simp only [Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at cheap
    obtain ⟨⟨a2,d1⟩,lt⟩ := cheap
    change pop 16 L + r ≤ 5 at lt
    rw [cL] at lt
    have small (W : Row) : (piece b (rows F) W).card ≤ 4 * W.card := by
      rw [piece_count,mul_comm,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun v _ => (max_fiber h v).trans (by rw [a2];decide)
    have boundF := p.partition h (Subset.rfl (s := rows F)) M
    rw [← le] at boundF
    change (rows F).card ≤ 1 + (piece b (rows F) M).card + (piece b (rows F) (bits L)).card +
      (piece b (rows F) J).card at boundF
    have chF : (piece b (rows F) M).card ≤ d * 13 := piece_charge h.toLayout.fits h.capF leg
    have smallL := small (bits L)
    have smallJ := (small J).trans (Nat.mul_le_mul_left _ mc)
    rw [rows_card] at boundF
    have := h.many
    omega
  · exact fun t => (not_lt_of_ge econ) (Nat.blt_eq.mp t)

end Sieve14

namespace Sieve14
open Finset Extremal
variable {a b q i j v w x y n c d r l e : ℕ} {F : Fam} {G H L : Row} {s : Node}

lemma add_zero_word (l : ℕ) : bits (l ||| 1) = insert 0 (bits l) := by
  rw [orBits,show bits 1 = {0} from oneBit 0,union_comm,singleton_union]

lemma fixed_mem : x ∈ bits (fixedRows a b e) ↔
    ∃ v ∈ insert 0 (bits e), x = base a b + v := by
  change x ∈ bits ((e ||| 1) <<< base a b) ↔ _
  rw [shl,add_zero_word]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨_,v,by omega⟩
  · rintro ⟨v,m,rfl⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨by omega,m⟩

lemma fixed_cost (a b e : ℕ) (sm : (bits e).card ≤ 16) :
    (bits (fixedRows a b e)).card ≤ pop 16 e + 1 := by
  have sub : bits (fixedRows a b e) ⊆ (insert 0 (bits e)).image (base a b + ·) := by
    intro x m
    obtain ⟨v,h,rfl⟩ := fixed_mem.mp m
    exact mem_image_of_mem _ h
  rw [pop_correct,min_eq_right sm]
  exact (card_le_card sub).trans (card_image_le.trans (card_insert_le _ _))

lemma Ready.small (p : Ready a b F s) : (bits s.l).card ≤ 16 := by have := p.slots;omega

lemma Ready.candidate (p : Ready a b F s) (h : Model a b q F) (m : x ∈ rows F)
    (tr : outside b x ∈ insert 0 (bits s.l)) (sm : x < base a b) :
    x ∈ bits (choices a b s.l) := by
  have vs (v) (mv : v ∈ bits (s.l ||| 1)) : v < 2^b := by
    rw [add_zero_word] at mv
    rcases mem_insert.mp mv with rfl|r
    · exact pow_pos (by decide) _
    exact traces_fit _ _ _ (p.front.sub r)
  change x ∈ bits (expand b a (s.l ||| 1) &&& (enough (b+a) a &&& (2^(base a b)-1)))
  rw [andBits,andBits,mem_inter,mem_inter,initial,mem_range,enough_mem,expand_mem vs,add_zero_word]
  have fit := h.toLayout.fits x m
  exact ⟨⟨fit,tr⟩,⟨fit,h.minimal _ (mem_rows.mp m)⟩,sm⟩

lemma Ready.endtree (p : Ready a b F s) (h : Model a b q F) (all : traces b F = bits s.l) :
    exactTree (b+a) 64 (34-pop 16 s.l) (fixedRows a b s.l) (choices a b s.l) c = 0 := by
  have force : bits (fixedRows a b s.l) ⊆ rows F := by
    intro x m
    obtain ⟨v,mv,rfl⟩ := fixed_mem.mp m
    rw [← all] at mv
    exact h.toLayout.full_F mv
  apply tree_sound h.toLayout.fits h.toLayout.joins h.capF _ force
  · intro x m
    obtain ⟨r,e'⟩ := mem_sdiff.mp m
    have tr := row_proj (b := b) r
    rw [all] at tr
    apply p.candidate h r tr
    exact lt_of_not_ge fun ge => e' (fixed_mem.mpr ⟨_,tr,Sieve14.complete (h.toLayout.fits _ r) ge⟩)
  have u := card_sdiff_add_card_eq_card force
  rw [rows_card] at u
  have := h.many
  have := fixed_cost a b s.l p.small
  omega

lemma Cap.mono (cap : Cap n q G) (sub : H ⊆ G) : Cap n q H :=
  fun i j ne => (card_le_card (inter_subset_inter sub Subset.rfl)).trans (cap i j ne)

lemma Ready.cut (p : Ready a b F s) (h : Model a b q F)
    (room : (traces b F \ bits s.l).card ≤ r) :
    coreCut a b q s.l s.e r c = 0 := by
  let D := rows (core F)
  let V := insert 0 (bits s.l)
  let K := piece b D V
  have sub : K ⊆ D := filter_subset _ _
  have bare : base a b + 0 ∈ D := by
    rw [mem_rows,layer _ (by simp),empty_bits,union_empty]
    exact h.toLayout.bare
  have small : bits s.e ⊆ bits s.l := fun v m => ((p.extra v).mp m).1
  have force : bits (fixedRows a b s.e) ⊆ K := by
    intro x m
    obtain ⟨v,mv,rfl⟩ := fixed_mem.mp m
    rw [piece_mem]
    rcases mem_insert.mp mv with rfl|r'
    · exact ⟨bare,by rw [project_layer _ (by simp)];exact mem_insert_self _ _⟩
    have el := (p.extra v).mp r'
    rw [project_layer _ (traces_fit _ _ _ (p.front.sub el.1))]
    exact ⟨el.2,mem_insert_of_mem el.1⟩
  apply cuts_sound (h.capD.mono sub) force
  · intro x m
    obtain ⟨r',e'⟩ := mem_sdiff.mp m
    obtain ⟨d',tr⟩ := piece_mem.mp r'
    have rF := rows_sub subcore d'
    apply p.candidate h rF tr
    by_contra! ge
    have eq := Sieve14.complete (h.toLayout.fits _ rF) ge
    apply e'
    refine fixed_mem.mpr ⟨_,?_,eq⟩
    rcases mem_insert.mp tr with z|v'
    · exact mem_insert.mpr (Or.inl z)
    exact mem_insert_of_mem ((p.extra _).mpr ⟨v',by rw [← eq];exact d'⟩)
  · let J := traces b F \ bits s.l
    have covers : D ⊆ K ∪ piece b D J := by
      intro x m
      have tr := row_proj (b := b) (rows_sub subcore m)
      by_cases hv : outside b x ∈ V
      · exact mem_union_left _ (piece_mem.mpr ⟨m,hv⟩)
      exact mem_union_right _ (piece_mem.mpr ⟨m,mem_sdiff.mpr
        ⟨(mem_insert.mp tr).resolve_left (fun z => hv (mem_insert.mpr (Or.inl z))),
          fun n' => hv (mem_insert_of_mem n')⟩⟩)
    have rest : (piece b D J).card ≤ load a q * r := (h.mass J).trans (Nat.mul_le_mul_left _ room)
    have count : q+20 ≤ D.card := by
      rw [rows_card,← h.budget,quota]
      have := h.toPacked.leftover
      have := h.wide
      omega
    have := (card_le_card covers).trans (card_union_le _ _)
    have := card_sdiff_add_card_eq_card force
    have := fixed_cost a b s.e ((card_le_card small).trans p.small)
    change q+19-(pop 16 s.e + load a q * r) ≤ _
    omega

lemma Ready.finish_ok (p : Ready a b F s) (h : Model a b q F) (st : s.r = 0 ∨ s.y = 0) :
    finish a b q s.l s.e s.o c = 0 := by
  obtain ⟨all,eq⟩ := p.complete h st
  rw [finish,eq,if_pos (by decide)]
  split
  · exact p.cut h (by simp [all])
  · exact p.endtree h all

end Sieve14

namespace Sieve14
open Finset Extremal

variable {a b q c d f m : ℕ} {F : Fam} {s t : Node} {ex : List Node}

lemma Ready.charge (p : Ready a b F s) (h : Model a b q F) (leg : legal d c = true) :
    short a b q (remove s.l (marks b d c)) s.e d
      (pop s.r (remove s.u (marks b d c))) ≠ true := by
  apply p.no_short h leg
  rw [pop_correct,remBits]
  exact le_min ((card_le_card sdiff_subset).trans (p.room h))
    (card_le_card (sdiff_subset_sdiff p.upper Subset.rfl))

lemma Ready.narrow (p : Ready a b F s) (h : Model a b q F) (leg : legal d c = true)
    (tight : short a b q (remove s.l (marks b d c)) s.e d (s.r-1) = true) :
    Ready a b F (s.restrict (marks b d c)) := by
  apply p.restrict
  intro v m e
  have sub : ((traces b F \ bits s.l) \ bits (marks b d c)) ⊆
      (traces b F \ bits s.l).erase v := by
    intro x r
    obtain ⟨m',n⟩ := mem_sdiff.mp r
    exact mem_erase.mpr ⟨fun z => n (z.symm ▸ e),m'⟩
  apply p.no_short h leg _ tight
  have := card_le_card sub
  have := card_erase_add_one m
  have := p.room h
  omega

def Done (a b q : ℕ) (s : Node) : Prop :=
  ∀ F, Model a b q F → Ready a b F s → False

def AllDone (a b q : ℕ) (ex : List Node) : Prop :=
  ∀ s ∈ ex, Done a b q s

lemma plain : AllDone a b q [] := by simp [AllDone]
lemma push (x : Done a b q s) (r : AllDone a b q ex) : AllDone a b q (s :: ex) := by
  intro t e
  rcases List.mem_cons.mp e with rfl|p
  · exact x
  exact r _ p

lemma same_eq (e : same s t = true) : s = t := by
  cases s;cases t
  simp only [same,Bool.and_eq_true,beq_iff_eq] at e
  grind

lemma port_sound (z : AllDone a b q ex) (h : Model a b q F) (p : Ready a b F s) :
    port ex s c = 0 := by
  rw [port]
  split
  · rfl
  next t e =>
    split
    next m =>
      have eq := same_eq m
      exact False.elim (z t (List.mem_of_getElem? e) F h (eq ▸ p))
    · rfl

/-- The interpreter can never succeed at a node admitting an actual family. -/
lemma check_sound (z : AllDone a b q ex) (h : Model a b q F) (p : Ready a b F s) :
    check a b q ex f s c = 0 := by
  induction f generalizing s c with
  | zero => rfl
  | succ f ih =>
    rw [check]
    split
    · dsimp only
      split
      · split
        next finish_now =>
          simp only [Bool.or_eq_true,beq_iff_eq] at finish_now
          exact p.finish_ok h finish_now
        · rfl
      · let v := Nat.mod (Nat.div c 2) 128
        by_cases n : Next (traces b F) s.l v
        · have lo := p.only_one h n
          have d : Nat.ble 2 (pop 2 (remove s.o v)) ≠ true := fun e =>
            lo.not_ge (Nat.ble_eq.mp e)
          rw [if_neg d,ih (p.more h n),if_pos (by decide)]
        · split <;> split <;> first | rfl | exact ih (p.skip n)
    · split
      · dsimp only
        split
        next leg =>
          rw [if_neg (p.charge h leg)]
          split
          next tight => exact ih (p.narrow h leg tight)
          · rfl
        · rfl
      · split
        · dsimp only
          split
          next coords =>
            simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at coords
            have le := h.comparison coords.1 coords.2 p.front
            split
            next bad => exact False.elim ((Nat.blt_eq.mp bad).not_ge le)
            split
            next stable => exact ih (p.swap h coords.1 coords.2 (beq_iff_eq.mp stable))
            · rfl
          · rfl
        · split
          · dsimp only
            split
            · exact p.cut h (p.potential h)
            split
            next bad => exact False.elim ((Nat.blt_eq.mp bad).not_ge (p.holes_count h))
            · rfl
          · exact port_sound z h p

lemma certify (z : AllDone a b q ex) (w : ℕ)
    (run : check a b q ex 256 s w = 1) : Done a b q s := by
  intro F h p
  have := check_sound (f := 256) (c := w) z h p
  exact Nat.zero_ne_one (this.symm.trans run)

end Sieve14

/-! Certificates grouped by ground size n and minimum row size a. -/

-- n = 6, a = 2
namespace Sieve14
def sp62_1 : Node := ⟨0,0xffe4,0x1764,0,0x0,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_1 : Done 2 4 8 sp62_1 := certify (s := sp62_1) plain 0x40ae0641c8590360ec2d81d07a1740f80171b8570320e42c81b00b95c05c6e15c0c8390b206c7616c0e805ca602e370ae064a61c859036570172b80b8dc2b8192aab82b8191c8590363b0b60747a53174a60f8fc06e01706e570320e42c81b07601706e6b01706e570320e4d62c81b0765b03a0f402e0dcce02e0dcae0641c99c0e4b206c1d9ac05c1b9ac05c1b95c0c83934b581b9a5ac0dcae0641c9640d83b2d81d3387a5d3383e01702a8171b81540b80d42a8171b95c0c8390b206c0aa05cae0aa05c6e0350aa05c02a0d4ae2a95c171b95c0c95c390b206c7605502e0350aa05c6e0350aa05c02a0d4d62a9ac171b95c0c83935ab8b206c520aa05cae520aa05c6e29035148aa05c5202a290d4ae522a8f43d1542e372b8191e94872295716452d6ae0d8ecb60740aa05ca60aa05c6e0350aa05c02a57530d4a62a94c171b95c0c94c064721640d95c1540b95c1540b8dc02a0d4ae2a8172b80a94d5c352b8aa5705c6e5703255570172aab80b8dcaaae2b8aa05caaae2b8aa5705c6e57032390b25306c760350aa05c02a57530d42a8171b80541a9ac5502e00cca6054aea602a3535a98aa6b5305c6e570326b530191c9ad5c5929836572905502e295705502e371480a8a4352b948aa05cae5202a29570151a8a55c5535ab82e372b81914ab82a81714ab8522a8171b95ca4054ae521a8a55c5502e2957015570d452ae2a9555c171b95c0c8e452ae2c8a5ad5c1b1d96ca60e8f40aa05c06a1540b8dc06a6b671540b80541a9ad9c670d4aa6705c6e570320e4ce0320e4b206c06a1540b80541a95c5502e3700a83535b381a9540b814c0a95c3535b380a99d5c352a99d5c171b95c0c99d5c3933ab80c8392c95c1b1d80d42a81700a83501a9540b8dcd606a676b1540b9ac054d61a99dac6b0d4aa6b05c6e570320e4d2d602e6b691a43535b48aa05c6e696b01734b58d61ab58aa6b05c6e570320e4b26706c5206a291540b8a4054521a95ca45502e37359481a8a5ac0d4aa05cd65202a57290d452d602a296b0d4aa576b05c6e57032296b0e4d65206a6b291540b9aca4054ae521a9ad5ca45502e3714b581ab58aa05c52d602a296b0d5ac552bb582e372b81914b58725914abb58363b2d99c1d1582a8172b958562a8171b8ac0d4d6561586a5502e2b0152b9580a8d4d65602a6b572b0151a954a6339f8aa171b95c0c8fcac064726b2b571640d95cac2b1540b8ad5c571540b8dc5602a2b0d4d65602a6b2b0d4aa05cae5602a2b570151a9ad5cac054d656ae2982a352a99d5c171b95c0c8ad5c571540b8ad5c571540b8dcae5602a572b0d4d6ae5602a6b572b0d4aa05c56ae02aae1a9acad5c0555c352a9555c171b95c0c8e4d656ae2c95c1b1d8ac0d4562a8171580a95cac0546a572b1540b8dcd6561586a2b6b1ac352a817359580a9ad5cac0546a2b6b0152b95b58a60a8d4aa536b05c6e57032572b6b0e4d6561586a6b2b1540b9acac054d6ae5602a3535ab958aa05c6e2b6b1ac356b1540b8adac054ae56d602a356b154a6d60b8dcae064ae56d61c964d60d8a4054521a95ca45502e572901514ab80a8d452ae2a8171b9aca4054d6521a8a5ac05452d61a9540b9ad5ca4054d652ae02a352b94b580a8a5ad5c570546a5535ab82e372b8192b9480a95ca43514ab8aa05c52ae02aae1a8a55c5502e3735ab9480a9ad5ca4352b94b580a95ca5ac352a8173594ab80aab86a296b57015570d4aa6b5705c6e572b83239359480a9aca43535ab948aa05cd6ae5202a6b29570151a9aca55c5502e3714b580a8a5ac356b1540b95ca5ac05452d6ae02a356b154aed60b8dcae6b064d6ae5202a6b57290d4d652ae2a8173594ab80aab86a6b2957154a60b8dcae52d602a57296b0d5ac552a82e296b57015570d5ac5535ab82e372b9ad5c191c96452d6ae0d8ecb62b6b570747a5d02a81701a85502e3701a85502e01506a0352a814c0a80546a01500a6151a9542e372b8190721640d8a41540b95ca41540b8dc5206a291540b8a4054521a95ca4551e9480a8f4a4351e9487a521a9542e372b8191e94872164ae521480b95ca43d290a4550b8dcae0641c86c762905502e290350aa05c6e29035148aa05c5202a290d4d6522a8f4a40547a521a8f4a43d290d4aa171b95c0c8391e9481c964521480b8dcd652359487a52148aa171b95c0c8590d8a41540b95ca4154520b8dc5206a29154520b8f4a4290d47a522a8f4a43d290d47a522a85c6e570323d290e47a522c8a41540b8f4a429154520b8dc7a52148aa2905c7a521e948aa3d290f4a4550b8dcae0647a521c8f4a4590d8ecb629074560aa05cae560aa05c6e2b03501a9540b8ac054ae5602a3500a95d4c352a8ac14c0a95cac2b14c0a8d40a6054aea67e1a9542e372b8191f9580c8e42c8ac1b2b9482a81714ab82a8a4171b8a4054521a95ca4551482e572901514ab80a8d452ae2a95ca42b14c0a8a55c5714c520a8d47a521482a3f29570d4aa171b95c0c8a55c1540b8a55c29154ae0b8dcae5202a57290d452ae2a8a41542e2957015570d452ae2a8a55c5714c0aab86a29570f4a415570d4aa171b95c0c8e42c8a55c572901714ab852ae2b8aa171b95c0c8a55c295701714ab852ae2b8aa171b95c520c8e4363b1481a85502e290152b9480a8d42a8a4171b8a4054521a9aca4551482e290a40cca6054ae52148098ac33298151a9ad5ca455148198a404c561994c0a8a404c56198a4144098f4ac33298a4151a8f4a429054ae52359e948a67e0a8d4aa171b95c0c95cac6b2b15cac572b0fc550b8dcae064726b29571645202e2905502e3735948520b8a4290151a8a4551e9487a5202a351e948aa171b95c0c8a4590d95ca41540b95ca429154520b8dc5202a290d4ae522a8a4171e9480a95ca40546a57291547a5202a573d290a4151a8fcf4a4550b8dcae064ae52148aa05c52ae148aa5705c6e57290152b9486a5729154d6520b95ca40555c3514ab8aa573d29015570d47a52ae2a85c6e57148323914ab8b257290a45502e57290a4551482e371e948521a8f4a4551482e573d290f4a4552b9e9487a522a85c6e571483257290a45502e57290a4552b9482e371e9480a95ca4352b948aa3d2905c7aae522b948aa573d2915cf4a4550b8dcae3d29064723d29164363b2d8fcac0641c81b14ab80c8a55c2b06472295706c7657290a405cae521f9e9482e372b819158723d2906c7a521e9483229570a55c191c904f4a41b1d96c3a3d1582a8171581a8ac5502e371581a9acac0d4aa05c5602a0151a9acac054d6ce1a954560a60540a60546a2b033158a6054d6ce7e1a9542e372b8190723f2b019072591583629035148aa05c5202a290d4ae522a8a4171b8a40541a9aca40541a954520b8a414c0a95ca4351485202633158a6054d6ae521a95452148098cc56298151e948520a8d45202629051026331e958a629054ae521e8a67e0a8d4aa171b95c0c8f4a406472572b1acac572b15cac6b3f2b1542e372b819072591480b95ca42905c6e290a40d4aa05cae521480a8a4352a8f4a4290d47a5202a3d290d4aa171b95c0c8a4390d8ec5206a291540b8a4054521a8a40d4aa2905c6e6b2903514b581a954520b9aca4054d6521a8a5ac05452d61a954520666b3d2914c0a8f4a4290546a6b290ac336b14c520a8fca5ac352a85c6e570320e4d65206a6b291540b9aca4054d6521a9aca4290d4aa290350b8dc52d606ad62a9ac1714b580a8a5ac356b154d65215866d62981514b587a520a8d5ac550b8dcae0641c964d652359480b8dc52d614b587a521486a3f296b1542e372b81914b5852d602e3714b5852d614b58d61ab58aa171b95c520c9643629035148aa05c5202a290d4ae522a8a4171b9aca40d4d6521486a551482e3d290151e9486a6b29015359486a551e9480a8f4a435359e948520a8fcf4a4352a85c6e570323d290e4d65206a6b291540b9aca4054ae521a9ad5ca4552b9482e3735948521ab58aa6b05cd65202a6b290d5ac55359e9480a9acf4a4356b1542e372b8a41914b5872591481a8a45502e3d290a4352b948aa2905c6e3d290a43535948521a954520b8f4a43d290d4d67a521e9486a551e9487a521a9acfcf4a4550b8dcae290647a521c9aca4290d4d6522a8171e9480a8f4a43535ab948aa3d2905c6e6b290a4356b154d6520b9acf4a43d290d5ac55359e9487a521ab58aa171b95c7a520c8f4a4392c86c765b1f9580c859036290a405c6e6b291aca43f3d2905c6e570322b1647a520d8ec52d6032296b0ac192c8a5ac1b1e9487a520c8a5ac296b064b2413d2906c765b0e8ac2b1540b95cac2b154560b8dc561586a6b2b0ac352a8ac171580a95cac0546a6b2b01535ab9f9586a5515856298152b95856299f82a3515856198ac533f054fc352a85c6e570323f2b0e47e561f958725915836572b0ac5502e572b15cac551582e371580a8ac35359580a9acac352a8ac172b9580a95cac290546a6b572b0a415359fab9586a552b95856298152b958ae56299f82a351580995cac2b04c663d2b14cfc153f0d4aa171b95c0c95cac572b1540b8ad5c2b57154ae0b8dcae5602a572b0d4d6ae5602a6b572b0d4aa6b2b05cae5602aae1a9ad5cac57290555c352a95cac572b14c520aab86a572b013570ccae56299f82a7e1a9542e372b95c191c9acad5c592b958ae5602e573f2b0dcae57290a405cae521f9e9482e372b86456ae2b958520b8fcad5c372b8a55c295701714ab852ae2b948aa339489e13570ccfc352a85c6e570c8e4363b158521a8ac5502e2b0152b9580a8d4ae562a8ac171b9acac2b0d4d656359586a551582e6b2b01535ab958520a8d4d6561482a573f6b2b0d4aa2b0ac33359e958a6054560262b0ccd656158263d2b0cca67e0a8d4d65615866d6299f82a7e1a9542e372b8191f9587e560c8e4d6561586a6b2b1540b9acac054d6ae5602a3535ab958aa572b05c6e6b2b1acac356b154d60b9acac054aed6562b9482a356b154d65615866d6298a415359580995cac336b14cfc151ab58aa171b95cd60c95cadac392c9acac6b2b0171b9acfcac571485202e3735948d6521f9e9482e372b864d65635958520b8dc7e56d62b8a5ac296b0171b8a5ac296b0a5ac6b2914c6914ca42f2784dac531ab58aa171b95c32590d8a4054521a95ca45502e57290152b9480a8d4ae522a95ca4171b9aca4054d6521a9aca4054d6521a954d6520b95ca46b3d2914c0a9ad5ca4290546a576b290a4151fb5ab9486a551480995cf4a433359e948a629054ae5214826ae199ad5cf4a4533f0546a6b290a41335ab9e94866d6299f82a7e1a9542e372b95ca46b2915ca43f3d2905c6e570c95ca4054ae521a95ca45502e5729015570d452ae2a8a55c171b9ad5ca4054d6ae521a95daca429054aed6521a954d6520b9ad5ca40555c3535ab948d6520aab86a552b9485209ab8666b573d2914c520aab86a6b57290ac13570cdac533f054fc352a85c6e573594ab83239359480a9aca43535ab948aa05cd6ae5202a6b57290a4151a9ad5ca4552b9482e37359480a9aca4356b15452d60b95daca4054d6ae522b9482a356b154d652148266b573d290cdac531482a6b57290ac13570cdac533f0546ad62a85c6e572b94b58326b572901535ab9486a6b57291540b9ad5ca40555c353594ab8aa295705c6e576b290152bb59486ad62a8a5ac1735ab948520aab86ad62a9ad5ca42b04d5c336b14c7a520aab86ad62a85c6e574106472591480a8a4352b948aa05c7a5202a57290a4151a95ca4552b9482e371e9480a9aca43535948520a9aca4352a9aca4171e9480a95cf4a4290546a6b3d290a41535ab9f9e9486a551e948520a95cfcf4a435359f9e948aa171b95c7a520c95ca4054ae521a95ca45502e5729015570d4ae522a95ca4171b95ca46b3d2914c0a9ad5ca4352bb5948520a95daca4352a9aca4172b9e948520aab86a6b573d291aca415570d4aa573d290a415570d4d6ae7e7a522a85c6e5741064726b29015359486a6b57291540b95ca43d2914c0a9ad5ca4290546a6b5729154ae520b8dcd65202a6b290d5ac55359482e6b3d290a41535ab9e948ae520a8d5ac55359e948520a9ad5cfcf4a4356b1542e372ba0832821c964363b2d8ac2b1540b95cac2b154560b8dc561586a6b3f2b154560b8ac054ae7e561a9acfcac5515856298ac153f0d4fc550b8dcae0647e561c8fcac5915836572b0ac5502e572b15cac551582e371580a8ac3535958520a8fcac352a8ac172b9580a8fd5cac3535ab9f958aa572b0ac531582a7e1a9f8aa171b95c560c95cac572b1540b95cac572b154ae560b8dcae5602a572b0d4d6ae561582a573f2b0d4aa3f2b05cae561482aae1a9acfd5cac552b958ae56298ac153f0d4fc550b8dcae3f2b06472413f2b1647e561f9583257413f2b0e4363b158561a8ac5502e2b0152b958520a8d47e562a8ac171b9acac2b0d47ed6562a8ac17359580a9ad5cfcac35359f958aa2b0ac33359e958a62b054fc353f1542e372b8ac191f958726b2b0ac3535958aa05cd65602a6b572b0ac151a9acfcac551f9582e3735958d6561ab58aa6b2b05cd6561482a573f6b2b0d5ac55359585619b58a62b054fc353f1542e372b8fcac19209f95872591f9587e560c9ad04fcac590d8ac054561a95cac5502e572b0152b958520a8d4ae562a95cac171b9acac054d6561a9acac29054d6561a954d6560b95cac6b3d2b14c520a9acfd5cac352bb59f958aa2b0a4132b9e958666b3d2b14c560a9f86a7e2a85c6e571f95832572b0152b9586a572b1540b95cac0555c352b958aa572b05c6e6b572b01535ab9586a576b2b0ac151fb59586a55359582e6b572b0a415570d47ed6ae562a95cac2b04d5c3335ab9e958a67e0a9f86a7e2a85c6e5741064726b2b015359586a6b572b1540b9ad5cac054d6ae561582a3535ab958aa572b05c6e6b2b015359586ad62a9acac172bb5958520a8fdad5cac356b154d656158266b573d2b0cdac533f054fc353f1542e372ba0832821c96452148a6054521482a35148520a8a4290a404d01e2b290bc5652278c4a2151a9540b95ca43d2914c0a95ca4572914c520a8d4ae521482a3f57290d4aa572905c6e290a433359e948a6054d6521482a3535948d65219b58a6290547ed6521a954d6520b8a42904cae7a52199acf4a4531482a57290a413570ccd6ae7a52299f82a353594852099ad5cf4a4336b14cfc153f0d4aa290a451148267a199e8a67e0a9f86a7e2a85c6e5741065043941164363b2d8747a5d0f8fcbf00 (by decide +kernel)
def sp62_2 : Node := ⟨0,0xffe8,0x1768,0,0x6,0x6⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_2 : Done 2 4 8 sp62_2 := certify (s := sp62_2) plain 0x406e15c0c8390b206c1d85b03a0f42e81f00b81540b8dc2b8190721640d81540b9441540b8dc2b8190a80c8e42c81b1d85b03a05502e5305502e370ae0642a032390b206cae0aa05cae0aa05c6e15c0c9555c05caaae02e370ae064721640d8ec2d81d1e85d2b83e3f00b83702a81706e570320e42c81b07605502e0dcca0aa05c1b95c0c8390a80c8392c81b0765b03a0f40aa05c1b80d4d6ce2a81706e570320e42a0320e4b206c1d80d42a81706e6503533b58aa05c1b95c0c83934b580b83734b580b8372b819072590360ecb60741e974d60f81540b80d42a8171b80d42a8170a81a854550a82e372b8190721640d80d42a8172881a85502e3700a83501a9540b8540542a1a95c54552b8a82e372b8190a80c8e42c81b1d80d42a81700a8350aa05c6e65035328aa05c2a02a150d4d62a2a9ac54171b95c0c8390a80c8392c81b1481a85502e290151486a1540b8dc5202a0d4d6522a8170a82a0a8098cca6054ae2a1a9ad5c54551e8a87a2a2a85c6e570322915c5437358a8ae064722915c5437358a8ae0642a032392c8a5ad5c1b1d96c0e80d42a81700a95d4c350aa05c6e01506a0352a8170a80a95c540546a5715154ae2a0b8dcae0642a032390b206c02a0d42a8172880a94d5c350aa05c6e05302a0d402a0d4aa05cae2a02a15570151a8555c550aab82e372b8192aab82a8172aab82a8171b95d540541a9555c5502e1557015570d42aae2a8555c171b95c0c8e42a2c9441b1d80541a85502e05302a57530151a85502e373280a8353281a9540b85415033298152b8a82a026150cca60546a6b5715154d6ae2a0b8dcae06402e57150dcd62a2b8191c805cae2a1b9ac5457032150e4b25306c5202a0d42a8172b9480a8a55c0546a1540b8dc521481994c0a83535ab948aa05cae2a0a80995c5404c665302a155715c5404d5c33298151a9ac555c55358aab82e372b8192b9480a8350aa05c52ae02aae1a85502e372b94852026290cca6054521a9aca55c5502e155715c5404d5c3329815570d4d62aae2a9ac555c171b95c0c8e452ae35ab8a8ae06452ae358aab8ae51064725914b5ab8363b2d95c1d1e80d42a81700a8350aa05c6e01506a6b670352a8170a80a85435358a80a9ac54352a9ac54171b95c0c8390a80c8392c81b00a8350aa05ca202a510d42a8171b814c0a83535b380a8352a8170a8298152b8a86a1505404c661514c0a9ad5c54352a9ad5c54171b95c0c805cae2a1b9ac54570323900b95c5437358a8ae0642a1c964a20d8ec02a0d42a81702981500a8d42a8171b9940541a99dac0d4aa05cd62a02a6b150d42ad602a156b0d4aa156b05c6e570320e4d6d206a1540b9ada4054d6d21a9a45502e3734b581ab58aa05c2ad602a156b0d5ac550ab582e372b8190a87259328362901506a1540b8a414c0a95ca435148aa05c6e6b2901506a296b01506a5502e1505404c666b151ac5404c665302a6b57150d4d62a358a8098cdac5302a57156b0d4aa57156b05c6e570326b291ad5c5437358a8ae064726b2901506a291540b8a429013198a45302a6b57290d4ae522a8171b8a5ac0541ab58aa05cd62a358a8098cdac5302a57156b0d5ac552b8ab582e372b81914b58ae2ad61b855ac5728832392c8a55dac1b1d96cd60e8ac0d42a8171580a95cac0546a1540b8dc5602a0d4d65602a0d4aa05c2a0a6054ae2a0a8a60546a150330a8a60542a026150ccae2a298151a954ae2a359f8a8aa171b95c0c8ac57150dcd62a2b8191c8ac57150dcd62a2b8190a80c8e4b206c5602a0d42a8172b9580a8ad5c0546a2b1540b8dc560a60541a8ac0cc56298151586a5502e57150545302a155715c5302a350a80995c5404c66571514c0a95c5404d5c330aab8a6510546a55358aab82e372b8192b9580a835158aa05c56ae02aae1a95c5502e372b95856298151586a2b01315866572b14c0a95cac352a8170aab8ae29815570d4ae2a026ae198555c5302aae1a954d62aae0b8dcae064722b571ad5c54570322b571ac555c5728832392c95c1b1d8ac0541a85502e2b05302a572b0ac5302a35158aa05c6e6b2b01506a2b6b0151586a5502e15033358a82a1994c0a85404c2a199ac5404cae2a1994c0a8d4d62a0a866d629815358a80995c54336b14ca60a8d4aa57156b05c6e570326b2b1ad5c5437358a8ae064726b2b01506a2b1540b8ac0cc5629815158098ac332b958a60546a572b1540b8dc56d602a2b0d5ac5502e6b15054336b14c0a9ac5404cae2a19b58a60546ad62a95c55ac171b95c0c8adac57156b0dc2ad62b94c191c964d60d8a414c0a835148aa05cae52148a605452ae2b8a60546a571540b8dc520666b290a433298151486a6b290a4336b14c0a9ac352a8170a80995c5404c666b1501335ab8a8098cca6054ae2a026ae199ad5c5404d5c33298151a9ac5404cd6ae2a026336b14c0a9ad5c5404d5c336b14cae0a8d4aa156b5705c6e5703257290a45302a290d4ae2a81714ab8ae29815570d4ae2a944171b8a404c52199aca404cae521994c0a95ca435359480995ca4336b14c0a8a5ac352a954172b8a809ab8666b5715013570cca60555c3535ab8a809ab866d62994415570d4aa156b5705c6e572b83239148198a45302a290d4ae522a8171480995ca404c66572914c0a95ca404d5c3314ab8a60546a2957154a20b8dcd65214866d6298153586ad62a99417358a8099ad5c5404c66d62981535ab8a809ab866d629944151ab58aa15576b05c6e57358322901314866572914c0a95ca43514ab8aa05cae52026ae198a55c5302aae1a8a55c552b82e37359480995ca4336b14c0a8a5ac356b154d60b9ad5c5404d5c336b14c0aab86ad62a855ad5c171b95cd6ae0c8e4b2296b5706c765b15b5ab83a3d2e80d42a8170a81a85502e370a81a8545502e15054350a8aa15054350a8aa171b95c0c8390b21506c5206a1540b8540542a1a8550a82e370a80a8350a81a9542a0b8540542a1a95c54551e8a82a1a8f454550b8dcae0642a032390a8b2290172b8a86e1505502e57150dcae0642a1c86c76290350aa05c2a02a150d42a854171b8540541a9ac54550a82e150150a86a6b151547a2a0a86a3d151542e372b81907215019072591480b8541540b8dcd62a2b8190a8b21b1481a85502e290151486a154520b8dc5202a0d4d6522a8a4171e8a80a8f454351e8a87a2a1a9547a2a1e8a86a3d151542e372b819148ae2a1b9ac545703239148ae2a1b9ac545703215054191c9645206a1540b8f4a4290d42a8a4171b8f4a40d47a522a8a4171e9487a521a8f4a4551e8a87a2a1a8f454550b8dcae150647a521e9487a2a1b95c2a0c8e47a521e9487a2a1b95c2a0c8a43d1515c7a521e9487a2a1b95c32392c86c765b0a82a0a82a1487a2a2b864363b2d8745606a1540b854054ae2a02a350aa1505c6e1501506a150352a854170a80a95c540546a57151542a02a5715054151a8fc54550b8dcae0642a032390a8b21506c5202a0d42a8172b8a80a8555c0546a154ae0b8dc2a0a60541a8540541a9542a0aa172b8a80a95c540546a57151547a2a0a82a5715054151a95c54550b8dcae064ae5202a0d42a8170aab80aab86a154ae0b8dcae2a0a8a6054521a95c540541a9542a02a151542e5715015570d42aae2a95c54150555c352b8a8aa171b95c0c8e42a2c95ca405cae2a1b95c54151540b95c54372b8541914ab80b8555c370aab8ae2a854172b8a86e570a832390d8ec5202a0d42a8170a8298152b8a852298151a8552b8a82e370a82a0665302a0d4d62a06a55358a82e15054150cca6054ae2a0a80985433298151a9ad5c54551e8a82a0a95c5415054130a866530a82a351f9e8a8aa171b95c0c8ac05cae2a1b9ac5457032391480b95c5437358a8ae0642a1c964520aa05c2a0a80a8d42a8171b8540d42a2a9ac54170a82a02a350a8aa3f3d1505c6e570a83215164362901506a1540b95ca4054ae5202a350aa572905c6e290a4290cca6054521a9ad5ca455359482e571505404cae7a2a1994c0a95c54571505413570cca6150546a6b57151547a2a0a82a573d150f454151a8fcf454550b8dcae15064ae5202a290d42a8172b9480aab86a2915452ae0b8dcae52148098a433298151486a6b57291545202a291542e571515c541504d5c3329815570d4d62aae2a95cf454150555c351eab8a8aa171b95c2a0c8e4ae522b8a86e6b571515c2a0c8a55c6b571515cae2a0c8e4b2290151486a1540b8f4a4054ae5202a35148aa572905c6e3d290151486a3d290a4352a8f4a4171e9480a95cf4a4290546a573d291547a2a0a82a573d150f454151a8fcf454550b8dcae290f454570c95ca4054521a8a45502e5729015570d4522a95ca4171b95ca4290a413148665302a290d4d6ae522a8f4a4291542e573d2905415570d47aae522a95cf4543d150555c352b9e8a8aa171b95cae521e948ae2a1b95c32391e9487a522b9e8a86e571e9487a521e9487a2a0b8dcae192b948ae7a521eab8a86e574106472590d8ecb62b0172b8a86e1503502e57150dcae0642a1c8541b2b9480b95c54370a80a83502e57150dcae1506452ae02e15570dcae2a02a0d42a0b95c54372b854191c95c54290172b8a86e1503502e57150dcae192b8a852ae02e15570dcae2a02a0d42a0b95c54372b864721b1d8a40d40b854054ae2a02a352b8a82e370a80a83502e150152b8a8ae2a0a8d47e7a2a0b8dcae150642a1c854290170a82a02a350a82e370a81a854170a82a0a82a351e8a82e372b8643657290172b948ae520b8dc5202a0d42a0b8f45415054ae2a2b9482a351f9e8a82e372b8a405cae2a1b8540d40b95c54372b864ae5202e29570a55c171b95ca4054521a8a4172b8a8520aab86a3d571505c6e5714ab80b8555c372b8a80a8a4350a82e57150dcae191c95ca405cae7a521b8f4a4290d4520b95cf4a43f3d1505c6e571481a8171e9487a521482a351e9482e371e948521a8a4171e9487a521e9482a351f9e8a82e372b864ae5202e3d57290dc7a5202a290d4520b8f55ca4573d1505c6e5741064721b1d96c3a3d1581a85502e150150a86a1542a0b8dc2a02a0d4d62a02a0d4aa1505c2a02a150d4d62a02a6b150d4aa150150a86a6b15054151f8a86a550b8dcae0641c8540641c9642a0d8a40541a85502e1505302a57150d4522a95c54171b85414c0a8350a8198545302a0d4aa6b1505c2a0a8a6054ae2a1a85415013198545302a6b57150d4aa3d15054151e8a86a150541504c661514c2a0a8fcf454352a85c6e57032290172b8a86e6b1515c0c8e45602e57150dcd62a2b8190a872591482a8172b8a82a95c54171b8540d42a02a0d4aa05cae2a0a80a854352a8fcf454171b95c2a0c854390d8ec5202a0d42a8170a8298150a80a8d4522a8540d42e37358a80a8350ab580a8352a9ac17358a80a9ac5435358a80a9ac54352a8f454150547a2a1a9ac5415054d62a1a9542e372b8190a8726b2901506a291540b8540cc5229815358a80a8d4d6522a8540542a1a85c6e156b01506ad62a9ac17358a80a9ac54356b154d62a0a82a6b150d5ac550b8dcae0642a1c964d65202e150350aa05c6e6b1515c2a0c8a5ac05cd62a0a86a1542a0b8dcd62a2b854192c86c5202a0d4522a81714852298152b9486a29154ae520b8dcd65202a0d4d65202a0d4aa6b2905c2a0a8098ccd67a2a298151e8a82a0a8d4d62a358a82a098cdac530a82a576b150d4aa3d15054151e8a86a6b3d150f454151f9e8a86a550b8dcae15064d65235ab8a86e6b1515c2a0c8e4d65202a0d4522a8171485202633148a6054d6ae521a95ca4551480a8a4350b8dcd65202a0d5ac5514b582e6b151ac541504c66d6298152bb58a86ad62a9acf45415054d67a2a1ab58aa171b95c2a0c9aca4576b150dcd62a2b9ac54191c9645202a0d4522a8171e9480a8f4a435148aa3d2905c6e3d2901506a6b290151486a55359482e3d290151e9486a6b3d290a415359e9486a551e8a82a0a8f45435359e8a87a2a0a8fcf454352a85c6e571487a2a2b8647a521e948d67a2a1b95c7a521e9487a521e8a82e372b864726b2901506a291540b8a4290a413198a45302a3d290151a95ca4551e948521a85c6e6b290151486ad62a9aca417359e9482a0a9acf4a4356b154d67a2a1e8a82a6b3d150d5ac550b8dcae3d291ac54570c9acf4a46b290f5ac54372ba0832392c86c765b1580b8541540b8dcd62a2b8190a8b21506c520aa05c2a02a1540b8dc2a02a6b150152a9ac54170a80a9ac546b15054aa3f3d1505c6e570a832151642a1480b8541542a0b8dc2a0a80a9542a0b85415054152a8f454171b95c321b1d9aca405c2a02a1540b8dcd62a2b8541914b580b9ac540542a854171b9ac54570a83259358a85202e1505502e37358a8ae19358a852d602e6b150150aa1505c6e6b1515c32590d9aca405c5202a1542a0b8dcd652359482e3d1505415358a8d6520a9547e7a2a0b8dcae290170a82a8171b9ac54570c9aca405cd65202a29154520b8dc52d614b582e6b150a4156b1547ad62a0b8dcae296b017358a80a8a4550a82e37358a8ae192c9aca405c7a52148aa2905c6e6b3d291acf4a43f3d1505c6e571482a8171e948522a8a4171b8f4a43d290a4152a8f4a4171e9487a521e9482a551f9e8a82e372b864d65202e3d29015148aa2905c6e3d6b290f5aca46b3d1505c6e5741064b21b1d96c3a2b0350aa05c5602a572b0151a8ac551582e371580a835359580a8ac352a8ac170a82a298152b8a82a29854151a854150cc2a29854150a809854332b8a8a67e0a8d4aa15054530a82a5715054533f0546a15054330a8a67e0a9f86a550b8dcae064562b8a86e6b1515c0c8e4562b8a86e6b1515c0c8541506472590a8362b01506a291540b95cac054ae5602a35158aa572b05c6e2b0545302a290d456148662b14c0a8ac352a9acac172b8a82a298152b8a8ae2a2995c151a85404cae2a026332b8a8a66b15054ae2a026ae1995c54533f0546a552b8a82a29854152b8a8ae2a299f82a350a80995c541504c663d1514cfc153f0d4aa171b95c2a0c95cac054521a8ac5502e572b015570d4ae2a8ad5c171b95cac2b14c0a8ac35158098ac332b958a6054ae561a954560a82a6b2b05404c2a29854aa172b8a8ae2a2985415570d4ae2a026ae1995c545335ab8a82aae1a954ae2a2b8a8a63d150555c352b8a82a09ab866571514cfc153f0d4aa171b95c2a0c8e4ae562b8a86e6b571515c2a0c8ad5c6b571515cae2a0c8e4b2572b0172b958ae560b8dcae561580a8352a854172b8a8ae2a02a3f57150d4aa3d3f1505c6e571480b95c54370a82a06a5502e57150dcae192b9580b8ad5c2b5705c6e572b15cac054521a954560b8555c571505415570d4aa3f571505c6e5714ab80b8555c370aab82a026290cc1a9542a0b95c54372b864721b1d8ac0541a8a45502e2b0a45302a572b0ac5302a35158aa572b05c6e6b2b0151486a6b2b0151586a55359582e1505433358a82a1994c0a85404c2a199ac5404cae2a1994cae2a0a8d4d62a0a866d6299ac15358a80995c54336b14cfc151a9542a0a8666b3d1514c2a0a85404c2a199ac541504c7a2a1994cfc151a9ac54150cdac533f054fc352a85c6e570a8326b2b1ad5c5437358a8ae15064726b2b0151486a2b1540b8ac150cc5629815158098ac332b958a60546a572b154560a82a572b05404c2a198546a171b9acac054561ab58aa2b6b05cd62a0a866d62985415358a80995c54336b14cd6ae2a0a8d5ac55358a82a19b58a63d15054d62a0a82657150cdac533f0546ad62a85c6e570a8326b2b15dac5437358a8ae6b150647259359580b8ac2b0151a8550a82e3735958d6560b9ac546b150151a8fdac54551e9f8a82e372b8a405c2a0aa05c6e6b1515c326b2b01735958d65602a35148aa2b05c6e2b6b0adac17358a8d62a0a82a356b1547ed62a0b8dcae296b017358a82a0262914c6a1542a0b8dcd62a2b864b21b14852298151486a291540b95ca42914c0a95ca4572914c0a8d4ae522a95ca4171b8a4290ccd652148665302a290d4d65214866d629815359486a55359482e150132b8a82a098ccd62a0a8266b573d150cca615054ae2a026ae199ad5c542b04d5c332995ca4151a9ac5404cd6ae2a15826336b14cd6520a9ad5c541504d5c336b14cfc151a9542a0a826573d150ccd67a2a298f454152b8a82a09ab8666b573d1514cfc151a9ac541504cd6ae7a2a19b58a67e0a9f86a550b8dcae290172b8a86e6b1515c3257290a45302a290d4ae522a8172b948ae5229815570d452ae2a8a55c171b8a404c52199aca404cae521994c0a95ca435359480995ca4336b14c520a9aca4352a9aca429054d652359482a550b95c5404d5c3335ab8a85609ab866531482aae1a9ad5c541504d5c336b14cd6520aab86a552b8a82a09ab8666b573d1514c7a2a0aab86a6b571505413570cdac533f054fc352a85c6e5714ab80b8555c3735ab8a8ae191c8a4290cc52298151486a57291540b8a404cae52026332b948a6054ae52026ae1995ca4531482a352b948aa57290a4152b948ae520a8d42e37359485219b58a6054d6521ab58aa296b05cd62a0266b57150ac1319b58a629054d6ae2a0a826ae19b58a657290546ad62a9ac541504cd6ae7a2a19b58a63d15054d6ae2a0a826ae19b58a67e0a8d5ac550b8dcae296b0172bb58a86e6b1515c322901314866572914c0a95ca4352b948aa2905cae52026ae1995ca45302aae1a8a55c552b948ae520aab86a171b9aca404cae5219b58a6054d6521ab58aa6b291aca4156b1542e6b571505413570cdac532b9482aae1ab58aa6b571505413570cdac530a82a09ab866d6298555c356b1542e372ba0832392c8a42914c0a8a435148aa05cae52148a6054ae522b948a6290546a5729154ae520b8dc52148666b3d2914c0a8a435359485219b58a629054d6521a954d6520b8a41504cae7a52199acf4a4531482a57290a413570ccd6ae7a522995ca4151a9aca42904cd6ae7a5219b58a66b29054d6ae5214826ae19b58a67e0a8d4aa1505404d01e29150bc522a278c4a21504cf4333d14c7a2a0a95c5404d01e29150bc522a27ab862513d04cf4333d14cfc151a85404d01e29150bc522a278c5ac513d04cf4333d14cfc153f0d4aa171b95c520aa05c7a52148aa2905c6e3d290f4a4290d4aa2905c7a521e9485214826ae19b58a6352a8fcf454171b95c3257290a45302a290d4ae522a8a4172b948ae5229815570d4ae522a95ca4171b8a404c52199aca42904c7a521994c0a95ca43535948520995ca4336b14c520a9aca4352a8f4a429054d652359482a550b95ca42904d5c3335ab9e948a6290555c3535ab9485209ab866d6299aca415570d4aa57150134078a4542f148a89eae18944f4133d0ccf4531e8a82aae1a8134078a4542f148a89eae18b58a27a099e8667a299f82a7e1a9542e372ba08323914852198a45302a290d4ae522a8a4171480995ca42904c663d2914c0a95ca42904d5c332b948a6290546a57291547a521482a572915ca4151a85c6e6b290a4336b14c0a9aca4356b154d6520b9aca42904cd6ae7a5219b58a629054d6ae5214826ae19b58a657290546ad62a85404d01e29150bc522a278c5ac513d04cf4333d14c7a2a0a8134078a4542f148a89eae18b58a27a099e8667a299f82a356b1542e372ba0832821c964363b2d8ac0d4562a8171580a95cac0546a2b154560b8dc5602a2b0d4d65602a2b0d4aa2b05c560a8a615054ae56158a62b0546a2b05433158a62b054fc352a854150cc2a299f82a7e1a9f8aa171b95c2a0c8fcac3f2b0fc54372b854191c8fcac3f2b0fc54372b854191587e2a2b8fcac3f2b0fc54372b86472590a8561f8a8ae190d8ac054521a8ac5502e572b0152b958520a8d4562a95cac171b8ac2b14c0a8ac3515856198ac531482a2b0d4aa3f2b05cae56158a62b054ae562b958a67e0a8d456026572b054131995cac533f054fc352a85404cae2a0a826331e8a8a67e0a9f86a7e2a85c6e571587e2a2b864ae5602a2b0d4562a8172b9580aab86a572b154ae560b8dcae56158a6054561a8ac04c561995cac531582a3f2b0d4aa2b0ac15359f958aa172b958ae56298ac15570d4ae56026ae1995cac533f054fc352a95c541504d5c332b8a8a67e0a9f86a7e2a85c6e572b9587e562b8a86e570c8e47e561f958ae7e2a1b95c7e561f9587e561f8a82e372b864ae562b9f9587eae2a1b95d04191c964ae5602e573f2b0dcae561580a8a4352a8ac172b9f9587a7e2a0b8dcae2b0a45502e572b0ac551f9582e371581a8ac054521a954560b8ac2b054ae7e561a8ac2b0ac13198ac153f0d4aa3d3f1505c6e570c95cac05c7eae561b95cac572b0151586a551582e3f572b15cfc54171b95d04191c86c762b0151486a2b1540b8ac2b14c0a95cac2b14c520a8d4562a8fcac171b9acac054561a9acac29054561a954d6560b8ac150ccd65615866531582a2b013158666b2b054132b95866533f0546a6b2b0ac336b14cfc153f0d4aa150130a8666b15054131e8a866533f054fc353f1542e372b8ac3f1515c323f2b0fcac6b3f150dcae3f2b0fcac3f2b0fc54171b95c3239359580a8ac35158aa05c56158662b14c0a8ac04c561995cac531582a351f958aa2b0ac152b9f9586a171b9acac054561ab58aa6b2b05cd65615866d6298ac15359580995cac336b14cfc151ab58aa6b1505413358a866d6299f82a7e1a9f8aa171b95c7e56358a8ae19359f958d6561fb58a86e57410647259359580b8ac2b0151a8a4551582e37359f958d67e561e9f8a82e372b8ac1540b8ac2b0151a8a4551582e37158521a9acfcac551f9582e2b0ac151585615826531582a35359f958aa3d3f1505c6e570c9acac05cd656359580a8d4562a8ac171b8fdacac3f6b2b1acfc54171b95d04192c86c56148a6054521a8ac5502e572b0ac5302a572b15cac531482a352b958aa572b05c6e2b0a43335958561994c0a8ac35359585619b58a629054d6561a954d6560b8ac04cae5615826333595856099ad5cf4ac33298ac152b9582a09ab8666b572b0ac13570cca67e0a8d4d6560a8266b572b0ac1319b58a67e0a9f86a550a82a02680f158a85e2b1513c62510a82657150134078ac542f158a89eae18944f4131985404d01e2b150bc562a278c5ac513d04cf433299f82a7e1a9f8aa171b95c56148aa05cae56158aa2b05c6e2b0a435359f958aa2b05c561582a573f2b0d4d67e562a8f4fc54171b95c32572b0ac5302a2b0d4ae562a8a4172b958ae56298a415570d4ae562a95cac171b8ac04c56199acac2904cae561994c520a95cac35359580995cac336b14c560a9acac352a9acac2b0ac2b04ca6151fb5958aa172b9582a09ab8666b572b0ac13570cca6572b0555c3535ab9585609ab866d6299f82a7e1a954ae2a02680f158a85e2b1513d5c312885413570cc09a03c562a178ac544f570c5ac513d04cf433299f82a7e1a9f8aa171b95d04191c8ac290cc56298151586a572b154520b8ac04cae5614826332b958a629054ae56026ae1995cac531582a352b958aa572b0ac2b0ac13198547eae561a85c6e6b2b0ac336b14c520a9acac356b154d6560b9acac1504cd6ae5615826336b14cd6560a9ad5cac2b04d5c336b14cfc151ab58aa150134078ac542f158a89e316b1442a098134078ac542f158a89eae18b58a27a098cdac533f054fc353f1542e372ba0832821c96452148662914c0a8a4352b948aa2905c5202657290a413198f4a4531482a57290a413570ccae52298a4151a95ca4551e9487a520a8fd5ca4350b8dc52026290ccd652148263d290cca629054d6521a9aca42904cd65219b58a629054d6521a9547a521e9482a3f6b291542e290a404d01e2b290bc5652278c4a22904cae5202680f159485e2b2913d5c31289e8263314809a03c5652178aca44f18b58a27a099e866531e9482a57290134078aca42f159489eae189445209ab86604d01e2b290bc565227ab862d6289e8267a1994cfc151a8a404d01e2b290bc5652278c5ac511482604d01e2b290bc565227ab862d6289e826336b14cfc153f0d4aa150134078a4542f148a89e3102680f148a85e291513c05a134078aca4542f15948a89e31289e8267a199e8a67e0a9f86a7e2a85c6e5741065043941164363b2d8747a5d0f8fcbf00 (by decide +kernel)
def sp62_3 : Node := ⟨0,0xfff0,0x1770,0,0xe,0xe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_3 : Done 2 4 8 sp62_3 := certify (s := sp62_3) plain 0x102b8190721640d83b0b60741e85d03e005c6e15c0c8390b206caeaa0ae064aa1c8590363b0b6074aeaa0ae064aa1c85903657550192baa8721640d8ecaa2d81d1e9545d2a83e3f01b805c1b95c0c8390b206c1d9a40dcd6d206e570320e4d6d22c81b0765b03a0f4d206e6b690372b8190726b691640d83b35b480c83935b481c9640d9a43b2d81d3487a5d3483e01702a8171b81540b80d42a8171b95c0c8390b206caa02e57550171b9541540b95d54154aa0b8dcae064aeaa1c8590363b3480b9a41540b8dcd6d202e690350aa6905c6e570320e4d6d2aa2c81b1482a8172b9482a8171b8a40d42a8171480a835148aa553d05c6e570323d290191c9a4f554591eb4aa8363b2d81d2a80b95d5405c6e5505502e57550552a82e372b8192baa8721640d95d5457550172baa8aa0b8dcae064aeaa032390b206c76695501734abaa80b8dcd6d2aa02e6b69575515d54171b95c0c9a55d543934abaa8b206cd6d2aeaa0326b6957550e4aeaa2c9a55d541b1d96caa0e8f4d202e6905502e3735b480b9a40d4d6d206a553482e372b8190726b69551640d9a55405cd2aeaa02e3735b4aa80b9ada55d54575505c6e570326957550e4d2aeaa2c81b1d9ada46b690171b9ada46b691a4171b95c0c83935b480c8392c81b2baab5b480c9ada4392baab5b48b26b556906c765b3483a2b05502e572b0ac5502e371581a9acac2b0d4aa05c5602a572b0151a9acac054d6ae5602a352a954fc171b95c0c8fcac06472693f551640d9ada55d54064d6d2aeaa1c95d54592a8363b2baab5b480c9ada4392baab5b48b26906cd6aed2aa2bb4aa8363b2d8fda5541d1e9740aa05c06a1540b8dc06a1540b80541a85502981506a0352a85c6e570320e42c81b1482a8172b9482a8a4171b8a40d42a8a4171480a835148aa3d290151486a3d291542e372b8191e9480c8e42c8f4a40641c86c762905502e290350aa2905c6e290350aa2905c5202a0d4522a8f4a4054521a8f4a4550b8dcae0641c8f4a40641c9647a52032164362905502e57290551482e371481a8a4551482e3d290a435148aa3d290a4351e948aa171b95c0c8f4a4391e9487a521c964520aa05c7a520aa2905c6e3d290a4551482e3d290a4551e9487a522a85c6e570323d290e47a522c86c765b1483a2b05502e572b0551582e371581a8551582e2b0152b9580a8d4aa2a8ac14c0a95cac14c0a8d4aa7e2a85c6e570323f2b0191c85903657550172baa8aa0b8dcaeaa148aa5505caeaa2a8aa3d550152baa8520a8d4aeaa2a85c6e57032575515d545505caeaa2baa8aeaa2a85c6e57032392a8b2575506c76290350aa05c5202a57290151a8552b9482e371480a8a435148aa6b2905c521481994c0a95ca4290130665302a352b948aa290331480983329815148098331482881315866531482a351f9e948aa171b95c0c95cac6b2b15cac572b0550b8dcae0647257291aca457290f4a457291acf4a4531a85c6e57032550e4b2290a405c6e6b291aca43f3d2905c6e570322916436572905502e57290552b9482e371480a8a435148aa6b2905c7a5202a57290151a95ca4551e9480a95cf4a4290546a3d291542e372b81935b4abaa8520c8e4d27aaa2c95ca41540b95ca429154ae520b8dc7a521486a291547a520b95cf4a43d29154ae7a521e948aa171b95c520c9555ca42905caa7aae521b9ad555ca4553d2905caaae7a521b95c7a520c8e4827a522c86c765b1f9580c839036575515d541b1d95ca4290172b9487e7a520b8dcae064561c8a41b1e948520c95d5439209e948363b2d8747a2b05502e2b035158aa2b05c6e2b035359581a954560b8ac0541a9acac054d21a954560a6054d21a8ac0cc29815349f86a550b8dcae0641c8fcac0641c9640d8a40d4522a8171480a8352b948aa572905c6e2901506a6b2901506a55359482e2905302a290d452148098cc298152b9486a5514852026330a60547a521a8a404c520a204c662b14c520a8fcf4a4352a85c6e5703257291aca457290f4a457290532a85c6e57032392b958d6562b958ae56359f958aa171b95c0c954392c95ca4290172b9487e7a520b8dcae064521c86c766b690173481a9a4553482e3735b48d20b9ada4290d4d6d23486a551eb480a9a43535b48520a9ada4352a85c6e570320e4d6d235b48d20b8dcd6d235b48d6d23486ad62a85c6e57032690e4b26b6906c5206a291540b8a4054521a95ca4552b9482e37359481a9aca40d4aa6b2905c7a5202a290d4d65202a6b290d4aa3d290151e9486a6b3d290a4151e9486a550b8dcae0647a5214832392baab5b48520c9ada4392c8a40d4522a8171e948521a95ca4551e9482e371e9481a9aca4290d4aa6b2905c7a521486a6b3d290f4a4352a8f4a43d290d4d67e7a522a85c6e57148323d290e4d2d6521482e69576b291a4f4a4171b9a5acf4a4571e94832413d290e4b21b1d96c7e560321640d8a4290171b9aca46b290fcf4a4171b95c0c8ac59148363b35b48d6d20d8f4a429064d6d22c904f4a41b1d96c3a2b0ac5502e572b0ac551582e37158561a9acac2b0d4aa2b05c5602a572b0ac151a9acac2b054d6ae7e561a954560a62b054ae56158a67e0a8d4560662b14cfc153f0d4aa171b95c0c8fcac391f9587e561c9640d95cac2b1540b95cac572b154ae560b8dc5602a2b0d4d65602a6b2b0d4aa6b2b05cae5602a572b154151a9ad5cac55054d67eae561a954ae56158a655054ae56158a67e0a8d456026572b013198ac533f054fc352a85c6e570326b6957550ac191c9a4fd54591f958520c95d54390d8ec561486a2b1540b8ac054ae5602a352b958aa572b05c6e6b2b0ac3535958d6561a954d6560b9acac054d6ae563482a3535958d20a95cfdacac352a8ac0ccd67a56299a415158098ac3335958098ac33299f82a35359585619b58a67e0a9f86a550b8dcae0647e5615832392baab5b48560c9ada4392c8fcac29064d6d22c86c5202a290d4ae522a8172b9480a95ca4290546a5729154ae520b8dcd65202a6b290d4d6521482a6b290d4aa6b2905cae52359e948a629054d6ae522b9482a352bb5948d6520a8fdad5ca4352a8a404cae7a52199acf4a4531e9482a57290a413570ccd6ae7a52299f82a353594852099ad5cf4a4336b14cfc153f0d4aa171b95c520c9ada55d54392bb5b4aa8b2290151486a5729154520b8f4a4054ae521482a352b948aa572905c6e3d29015359486a6b290a415359486a55359482e3d290a4152b9e948ae520a8d4d67a52359482a6b573f3d290d4aa3d290f4a4152b9f9e9486a6b3f3d291542e372b8f4a41935aaab948520b9ad555ca4572905c6e556b5729155aca41735aaab9e9486e57410647269576b290a41734b5ab948d2ae520b8dcd2aed652359482e69576b3d290dcae820ca0872590d8ecb62b0ac5502e572b0ac551582e37158561a9acfcac551582e2b0ac152b9f9586a6b3f2b15456158a62b054fc353f1542e372b8191f958723f2b164560d95cac2b1540b95cac572b154ae560b8dc5602a2b0d4d6561582a3f2b0d4aa3f2b05cae561582a3f572b0d4d6ae7e562a95cac2b14cfc153f0d4fc550b8dcae2b064aaae561482e553f572b0dcd6aaae562a9f9582e55573f2b0dcae3f2b06472413f2b164827e560d8ec561586a2b1540b8ac054ae561582a351f958aa3f2b05c6e6b2b0ac351fb5958aa6b2b05cd6561582a6b573f2b0d4d67e562a8ac2b0ccd67a56299f82a7e1a9f8aa171b95c560c8fcac3934b5958520b9a55dacac693f2b05c6e696b3f2b15c7e560c904fcac392c904fcac1b1580a8ac352b958aa2905cae561482a572b0ac151a95cac552b9582e3735958520a9acac3535958560a9acac352a9acac172b958d67a56298ac15359fab9586a576b3f2b1545614826573d2b0ccd67a56299f82a7e1a9f8aa171b95c7e560c9ad555cac2905cd6aaae562b9582e372ab5ab958aad6560b9ad555cfcac372ba08323934abb5958520b9a5ad5cac69572b05c6e69576b2b1acac1734abb59f9586e574106504392c8a4290a4290a451098cca6054521482a35148520a8a4290a4510a8d4aa2905cae52148520995cf4a433298a4152b948ae52148522884d5c332995ca4151a95ca4290a42914466151fab9486a551e9487a520a8fd5ca4350b8dc5214852098ccd67a52298a4153594852148521894c2a3535948d652148521884c66d6299aca4151fb59486a551e9487a520a8fdaca4550b8a42904cae7a52199acf4a4531e9482a57290a413570ccd6ae7a52299f82a353594852099ad5cf4a4336b14cfc153f0d4aa290a451148267a199e8a67e0a9f86a7e2a85c6e5741065043941164363b2d8747a5d0f8fcbf00 (by decide +kernel)
def sp62_4 : Node := ⟨0,0xffd4,0x1754,0,0x0,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_4 : Done 2 4 8 sp62_4 := certify (s := sp62_4) plain 0x40320e42c81b07616c0e83d2b8ba07c0ae0641c859036570570320e42c81b1d85b03a53057032530191c8590365705703255570191c8590363b0b60747a571740f8fc01b95c0c8390b206c1d80dcd606e570320e42c81b0765b03a6b0f406e670372b81907267019072590360ecd606e6b0372b819072696b019072590360ecb6074d61e9740f80171b805c0aa05c6e570320e42c81b00b95c05c6e05502e570552b82e372b8190721640d8ec02e05502e373580b80d42a9ac171b95c0c8392b8b206c0aa05cae0aa05c6e0350aa05c02a0d42a8f41542e372b8191e87257164d6ae0d8ecb607402e530171b81540b94c154a60b8dcae064a600b94c05c6e57032390b206cae02e570171b95c1540b95c154ae0b8dcae064aaae2aab80b9555c5705c6e57032390b206c7605502e5305502e3701a85502e0152ba986a154d6a60b8dcae06402e530171b9ac05cd6a62982e372b8191c95c590365705502e5705502e3700a8350aa05cae02a53570d4a62a9ad5c171b95c0c9555c05caaae02e3735aaab80b9ad555c555705c6e57032392b8b26b5706c765b03a3d00b81540b8dcce02e03535b38aa6705c6e570320e400b8dcce3380b8dcae0641c9640d81540b95c1540b8dc06a6b671540b80541a9ad9d5c5533ab82e372b8192b8720172b80b8dcce02e675715c171b95c0c8392c81b1d9ac05c06a1540b8dcd602e6b03533b58aa6b05c6e570320e4d2d634b580b8dcd2d634b58d60b8dcae0641c9640d80d42a81700a8352b8aa05c6e6b03533b58aa05cd602a0d4ceaed62a95dac171b95c0c9ac3934b580b9a55dac05c6e696b01734abb58aed60b8dcae064d61c964aed60d8ecb60745602e572b0171b9acac05cd6ae56298ce7e2a85c6e57032572b1acac572b0fc171b95c0c8e4ae5635958ae561f82e372b8192b958d6562b9587e0b8dcae0647259036572b01715ab80b8dcd6ae5602e6b2b5719d5c171b95c0c8ad5c05c56ae02e373595ab80b9acad5c555705c6e57032393595ab80c9acad5c570647259298363b359580b9ad5cac05c6e2b6b0172b95b58a6d60b8dcae064ae56d60323915b580b95cadac05c6e2b6b0172b95b58a6d60b8dcae064ae56d635832392c94c1b35ab9580b9acad5c05c6e572b6b01715b5ab8d6ae0b8dcae064d656ae02e6b2b570171b8adad5c05c56d6ae35ab82e372b94c191c95cadac05c56d6ae02e372b95b580b8ad5dac576b05c6e57298322b6b5701715b5ab8a60b8dc56aed62a82e2b6b571ad5c171b95cd6ae0c8e4b26b5706c765b15b5ab83a3d2e805c0aa05c6e05502e0350aa01506a1542e372b8190721640d81540b95c1540b8dc06a1540b80541a8551e80a8351e8aa171b95c0c8f4390b257005cae1e82a85c6e570320e4363b02a81701a85502e3701a85502e01506a1547a02a0d47a2a85c6e570320e47a07259002e37358d61e82a85c6e57032164360350aa05c02a0d42a8171b80541a85502e3d01506a3d1547a02a3d0d47a2a85c6e570323d0e47a0725900a8350aa05c7a02a0d42a8f4171b8f40541a8f4551e82e3d0151e86a3d1547a02a3d0d47a2a85c6e570323d0e47a1e872590d8ecb60745602e572b0171b8ac1540b95cac1545602a572b0151a8fc550b8dcae064ae561580b95cac572b0550b8dcae064721640d95cac05c56ae02e372b9582a81715ab8a62a8f4ac05456ae02a352b8aa171b95c0c8ad5c05c56ae1582e3715ab8aa2a8ac1715ab8ae2a8ad5c0555c352b8aa171b95c0c8e4a62c8ad5c06456ae032390d8ec560aa05cae560aa05c6e2b0350aa05c5602a572b0151a94c551e9580a95cac2b0131e958665302a351f9e8aa171b95c0c8ac05cae5602e37359580b9ad5cac2b0152b9580a8d47e2a85c6e570323935ab8b22b0ac05c6e6b2b1acac3f3d2b05c6e5703216436572b05502e2b570551582e371580a8ac352b8aa2b05c7a5602a2b570151a95c55159e80a95cacf40546a3f3d1542e372b81915ab82a81715ab82a95c171b95cac054ae561a95c55359582e2b57015570d4ae2a95cacf40555c351eab8aa171b95c0c8e4d6ae2c8ac054561a85502e3d2b01515ab80a8d42a95c171b8f4ac0545602a351e81a9547a560b8acf4054ae567a02a35299e8aa2b3d0152b959e87a0a8d47e7a2a85c6e57032572b0152b9586a1540b8ad5c0555c35298aa5705c6e572b0ac04c7a561994c0a95cac0546a55571547a560aa172b959e80aab86a3d57154ae567a02aae1a95cf4550b8dcae3d064723d0f4192aa09e872590d8ecb62b570ad5c06cae567a1d96c3a3d1580b8ac1540b8dcd65602e2b035359581a9545602a0d4d65602a3f0d4aa171b95c0c8391585602e3735958d6561581a9acfcac550b8dcae0641c9640d8ac1540b95cac2b1540b8dc5606a6b2b0352a8171580a835359580a95c352a8f4ac0547a1a8ac2b013198f4ac5302a3f3d0d4aa171b95c0c8f4064722b0172b9580b8dcd65602e6b572b0ac0541a9acac0547e1a9542e372b8192b872592b9585602e572b0fcf4ac171b95c0c8390d8ecd65602e2b035158aa05c6e2b6b017359581a8adac670d4aa3d2b0151e86a2b6b0153586a550b8dcae0641c8adac05cd65606a6b2b154560b8dc56d61582e2b6b1a4356b15456d602a6b0d5ac550b8dcae064ce1c96456d60322b6b0192c86c5606a2b1540b8ac0541a95cac551582e37359581a8adac0d4aa2b05c7a5602a3d0d456d602a6b0d4aa2b3d0151e86a6b2b3d0151f9e86a550b8dcae0647a03239359581a9acac5502e6b2b0152b86a6b572b154ae560b8dc56d606ad62a9ac1715b580a9ac356b154d6567a02a693d0d5ac550b8dcae064aed61c9645602a0d45606a5502e3d2b0151e86a2b01506a551e9582e371e9580a83515b580a8352a9ac17159e80a8f43535959e80a99cf4352a8acf40547a1a9acacf43d0547e7a1a9542e372b8191e87a0c8e4d65602a0d4d65606a5502e2b0ac04c663d2b14c0a9a4f435359580a95c352a8f4ac0d42e3715b580a8356b154d60b9acacf4054d27a1ab58aa6b2b3d015349e86ad62a85c6e571e83269413d0e4b21b1d96c56d615b580d8ecd6567a2d8745602e572b0171b9acac05cae56359f958aa2b0152b9f9586a6b3f2b1542e372b8191f9580c8e47e560323f2b15cac6b2b15cac572b1acfcac550b8dcae191c964560d95cac05cae561582e3735ab958560b9ad5cac3d2b0151fab9586a572b0f4ac533f054fc352a85c6e57032572b01715ab8560b8dcd6ae561582e6b2b5715cac0555c35359f95ab8aa171b95cae0c8e4ae562b9580b95cfcac372b8fcac193595ab8d656ae0c8e4b23f2b0ac1915ab856ae0c8e4363b359580b9ad5cac2b05c6e6b2b0ac172bb59587a5602a572b1acf4ac533f0546a6b3f2b1542e372b81935958ae5602e37359f958ae3f2b064726b2b0172bb5958560b8dc56d61582e572b6b1acac054ae7ed6561ab58aa171b95cd60c95cadac572b6b06472591f958560c8adac2b6b064b21b35ab9580b9ad5cac2b05c6e576b2b0ac1735ab9587a5602a573f3d2b0d4d67e7a562a85c6e57158326b572b0173595ab8ae0b8dcd6ae56359582e6b2b5715cf4ac2b0555c351fb595ab8aa171b95c56ae0c8e4aed65602e6b572b15cac171b95cadac6b05cae56d6359e958560a9ad5cfcf4ac356b1542e372b8adac1935ab9580b9acad5c2b5705c6e572b6b0adac1715b5ab8d6ae7a561e82aae1ab58aa171b95d04191c9645602a2b0d4ae562a8171e9580a95cac0546a572b154ae560b8dc7a5602a6b2b0d4d65602a6b2b0d4aa6b2b05c7a5602a573d2b15c151a9acf4ac6b054d6ae7e7a561a954567a1582a573f2b3d0d4d67e567a2a85c6e571e832572b0152b9586a572b1540b95cac0555c3515ab8aa2b5705c6e572b1acf4ac5302a6b572b0d4aed6561582a576b2b0d4aa6b2b05cae7a5602aae1a9ad5cf4ac2b6b0555c352a95cacf43d0555c3535ab9f959e8aa171b95d04191c9acac054d6561a9ad5cac5502e572b0f4ac5302a6b572b0ac151a9ad5cac552b9582e37359580a9acac356b15456d60b9acf4ac054d6ae7a5615ab82a356b154d6567a1e82a6b573f2b3d0d5ac550b8dcae820ca0872590d8ecb63f2b0191f958723f2b0fcac392c8ac1b2b9580b95cfcac372b958d67e562a8ac172b9f9586e5715832572b0171fab9586e6b572b0ac172b9f9586e571f95832391f9587e560c95d04fcac392c904fcac1b1d9acac05cae56158aa2b05c6e6b3f2b15c560c8fcac3f2b064726b2b0172bb5958560b8dcd67e562b8fcac1935a09f9587259209f958366b572b01735ab958560b8dcaed6561582e6b572b1acfcac551e9f9582e372b8fcac1935ab9580b9ad5cac572b05c6e6b572b1acac1735ab9f9586e574106472576b2b01735ab958ae560b8dcaed656359582e576b3f2b0dcae820ca0872591580a8ac352b958aa05c7a5602a572b0ac151a95cac552b9582e371e9580a9acac3535958560a9acac352a9acac171e958560a95cfcf4ac35359f9e958aa3f3d2b05c6e5741065043941164363b2d8747a5d0f8fcbf00 (by decide +kernel)
def sp62_5 : Node := ⟨1,0xfee8,0x1668,0,0x6,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_5 : Done 2 4 8 sp62_5 := certify (s := sp62_5) plain 0x40721640d83b0b60741e85d03e150390b206c2a0320e42c81b1d85b03a150190721640d94415c0c954510171b857032390b206c7616c0e8f42e81f1f8540e42c81b076150190721640d83b2d81d07a150190721640d83b01b9940dcae0641c9a40dcca02e0dcae0641c9640d83b2d81d07a5d03e150390b206c2a0320e42c81b1d8540641c85459036290a405c6e290170a82a8171b95c0c854390a8b23d2906c765b03a150190721640d805ca202e3702a8170a82a8171b95c0c95405ca20aa05c6e5505502e5715054550a82e372b8191c8590363b00b94c05c6e650170a82a8171b95c0c854390a8b206c5202e2905502e371482a8170a82a02a350a8aa1505c6e570322905502e572905502e371481a8a45502e150152b8a80a8d4ae2a2a8f454171b95c0c8e42a0a80c8e4b23d290a4590d8ecb60747a15019072151640d805ca202e373380b854150352a8171b95c0c854390a8b206c7601702a8171b99405c2a0a81a9540b8dcae0641c9a405cd20aa05c6e651940d4aa05c2a06a6b15054352a854171b95c0c8392c81b1480b8a41540b8dc521481a9540b8540d42a02a150d4aa1505c6e57032150e4520aa05c5206a1540b8dc5206a6b290352a8170a80a85435358a80a9ac54352a8f454171b95c0c85406472591e9487a5214872590d8ecb6074561580b8dc5602e15054150151a9540b8dcae0642a1c854590362b0171582a8171b8ac2b0352a8170a82a02a350a80a85414c0a8d4aa1505c6e570322b05502e572b05502e371581a8ac0541a9540b854054ae2a02a350a8298152b8a82a298151a9547e2a0b8dcae064721505406472590363b1580b8ac1540b8dc561581a9540b854150151a8540542a0a81994c0a8d4aa1505c6e57032150e4560aa05c561580a8d42a8171b8ac0d4d65606a5502e150150a82a0665302a35358a80a8540cdac5302a352a8fc54171b95c0c85406472590362905502e290a40546a1540b8dc5206a2901506a5502e150150a82a0a8098cca60546a15054150131994c0a854150131985404ca2328a2148a81e2f278131994c0a8d4aa3d1505c6e57032290350aa05c5202a57290151a85502e371480a835148520665302a0d4aa05c2a0a82a02633298152b8a82a026ae1994c0a8d42a0a8098cc2a0265119455150bc9e04c665302a15013570cca6328aa2a1793c09ab8665302a352a8fcf454171b95c0c8e45206a1540b8a4054520a60546a1540b8dc5202a0d4d65202a0d4aa05c2a0a82a02633298150a82a026330a809944691513c098cca60546a1505404c66d6298150a809944691513c098cdac5302a352a8fcf454171b95c0c8a40541a85502e2905302a57290a45302a35148aa05c6e290a40cca60541a8a40cdac5302a290d4aa05c2a0a8098cc2a026511a4544f02633298150a809ab866531a4544f026ae1994c0a8d42a026511a4544f026336b14c0a94c691513c09ab866d629944151a9547a2a1e8a8ae2a0a8a6348a89e13570cca6151a8f45415054511a4544f098cdac530a95c54d6299f82a352a85c6e5728832392c8f4a43d2915ca4290a40d4aa3d290f4a457290a45319ca44f09ab866531a9546e570c8e47a52148520aa37359487a521e94852148a2339489e1319b58a6352a8dcae192b948d6521e9487a522b949ac531a9546e574106472590d8ecb63f2b0fcac2b164763f2b0fcac2b0e4b23f2b0fcac572b0ac2b0352a95cac2b0ac2b144652b13c66530a95cfcac352a8dcae191c8fcac2b0ac1546e6b2b0ac2b0ac2b144652b13c66530a8d4d67e562a8dcae192b958d6562b958d67e562a8dcae820c8e4b23b2d8747a5d0a81c859036150190a8721642a0721b1d8540641c854590a82c86c521480b8dc5202e3d150dcae0642a1c854591e9487a521e8a86e57032150e42a0a872590d8ecb6150742a032150e42c8541b1480b8541540b8dc2a0aa05c2a0a8aa3d1505c6e570322905502e57150550a82e370a81a854550a82e5715054551f9e8a82e372b8191c8590a80c8a405cae2a1b8541540b95c54372b854191c86c76290170a82a8171b8541540b854151547a2a0b8dcae0642a1c854590a80c854590d8a405c520aa1505c6e29054550a82e3d15054551e8a82e372b8191482a8172b9482a8a4171b8a40d4522a8a4171e8a87a2a02a351e8a8aa3f3d1505c6e570a832390a82a0a832392c8f4a43d290f4a43d1505c6e570a8322905502e3d290551482e371e948522a8a4171e9487a522a8fcf454171b95c521e8a8ae191c854290f454570c8a43d1515d04191c964363b2d8540e40d8540645202e57150dc2a06a05cae2a1b95c2a0c8e42a0a85202e57150dc2a06a05cae2a1b95c32390d8ec2a032150e42a0d8a429054171b8a405c7a2a1b95c2a0c8a405cae521482e371481a854171e8a87a2a1482a351e8a82e372b8a405cae2a1b8540d40b95c54372b864723d290f4a43d150dcae3d290f4a43d290f454171b95c323d290f4a43d290f454171b95d04191c86c765b0e8f42a0320e42a2c8541b1480b8541540b8dc2a0a81a9540b85415054352a8f454171b95c0c854390a8b2150190a8721b1d8a405c2a0aa05c6e150540d4aa05c2a0a82a1a9547a2a0b8dcae0641c8a41540b8540d42a854171b8540d4d62a06a550a82e1505435358a82a1a9547e7a2a0b8dcae0641c9642a032290170a82a8171b9ac54570a832590d8a405c520aa1505c6e290a40d4aa1505c7a2a1e8a82a1a9547a2a0b8dcae0642a1c8a41540b8a4150d42a8a4171b8a40d4d65206a551482e3d15054351e8a80a8f454352a8fcf454171b95c2a0c8541506472591e9487a521e9487a2a0b8dcae150642a1487a2a2b864722905502e3d290a4551482e371e9487a5206a551482e3d290f4a43d290d4aa3f3d1505c6e571487a2a2b864521e8a8ae820c8e4b21b1d96c2a0b206c2a032151642a0d8ec2a032290170a82a8171b9ac54570a832590a82a1480b8541540b8dcd62a2b864b21b1485202e371482a0b8f454372b854191480b8a41542a0b8dcd6521482e3d150f45429054aa3d1505c6e571480b8541540b8dcd62a2b864b23d290f4a43d150dcae3d290f4a43d290f454171b95c323d290f4a43d290f454171b95d04192c86c765b0e8ac2b0171b8ac05c7e2a1b95c0c854390a8b21506c5602e2b0550a82e371585606a550a82e150540546a150150a82a29854151a9547e2a0b8dcae064560aa05cae560aa2b05c6e2b0351580a8352a8ac170a80a95c54150546a15054530a82a5715054533f0546a551e9f8a82e372b854191c85415054191c964561582a0b8dc5602e3f150dcae150645602e572b0ac171b8ac2b0352a854172b8a82a02a573f150d4aa3f1505c6e571480b95c54370a82a06a5502e57150dcae191c86c762b0171582a854171b8ac2b0352a854170a82a02a350a80a854150543329854151a9547e2a0b8dcae0642a1c8ac1540b8ac2b0151a8551582e371581a9acac0d4aa2b05c2a02a15054150cca6150546a6b15054150a82a19b58a67e0a8d4aa3d3f1505c6e570a83215054191c964561580b8dc560a82e3f150dcae150645602e2b0550a82e3735958560b854150151a9acfc54551f8a82e372b8a405c2a0aa05c6e6b1515c32590d8a41540b8a4290151a8551482e371481a8a40541a954520b8f4543d15054151a8f454150542a0a82a098cc2a0a82600f288078bcca01e29150bc9e2b04c66531482a352a8fcf454171b95c2a0c8a40d42a8171480a95ca40546a29154ae520b8dc5202a0d452148521994c0a8a4352a8a4290a4152a85c7a2a0a82a57150541504d5c33298a4151a8541505413198541504c01e55150bcca01e29150bc9e2b04c66531482a1505413570cc01e55150bcca01e29150bc9e2b04d5c33299f82a352a8fcf454171b95c5202e57150dc2a0a81a9540b95c54372b86472290350aa05c5202a290a45302a35148aa290a4290546a171b8a40541a9aca4054521a954d6520b8f454150542a0a82a098cc2a0a82600f288078bcd22a278ac131994c520a8d42a0a82a098cdac531482a150541300794403c5e691513c56098cdac533f0546a551f9e8a82e372b8a405c2a0aa05c6e6b1515c322901506a291540b8a42914c0a95ca42914c0a8d4522a8a429054ae522b9482a350b8dc52148521994c0a8a4351485219b58a6054521a954521482a6b291aca4152a85c2a0a82a098cc2a0a82600f2a8a85e691513c56098cca6290542a0a826ae19803caa2a179a4544f15826ae1994cae520a8d42a0a82600f2a8a85e691513c56098cdac53359482a00f2a8a85e691513c5609ab866d6299f82a352a8f4543d150542a0a826ae19813407954542f348a89e7a099e866533f0546a150541302680f2a8a85e691513cf41319b58a67e0a9f86a550b8dcae820c8e4b22905502e3d290a4551482e371e9487a521486a551482e3f3d290fcf454171b95c7a521e9487a521e8a82e372b8645206a291540b8f4a43d290151a8a4551e9482e371e948521a8f4a4054521a9547a520b8f4a43d290a4151a8f4a4290545214826ae1981340794ca42f339489e7a099e866533f0546a551f9e8a82e372ba0832391481a8a45502e3d290f4a40546a291547a520b8dc7a521486a3d290151486a551e9482e3d290f4a4290546a3d290a415148520981340794ca42f339489e7a098cdac533f0546a551f9e8a82e372ba0832821c964363b2d8fcac3f2b0fc54372b8190a87215054392c8541b1f9587e561f9587e2a0b8dcae15064560aa05cae56148aa2b05c6e2b0351580a8a4352a8ac17158560a95cfcac351582a298ac153f0d4aa3d3f1505c6e571587e2a2b86472150ac3f1515c322b0fc54574106472591f9587e561f8a86e571f9587e561f9587e2a0b8dcae191f9587e561f9587e2a0b8dcae820c8e4363b1f9587e561f9587e2a0b8dcae150642a1587e2a2b864722b05502e2b0ac0546a29154560b8dc5606a6b3f2b154560b8ac2b054561582a1994c560a8d4d67e562a8f4fc54171b95c561f8a8ae191587e2a2ba0832392c8fcac3f2b0fc54372b8fcac3f2b0fcac3f1505c6e570c8fcac3f2b0fcac3f1505c6e5741064b21b1582a8171585602a35148aa2b05c6e2b0351580a8a4352a8ac171e9f9587a7e2a0b8dcae3f2b0fcac3f2b0fc54171b95c322b035148aa05c5602a572b0a4151a8a4551f9582e371580a8a4351585614866531482a290d4aa3f2b05c7a561582a572b0ac2b04d5c33299f82a351585615826331585609813407944ac2f329589e2b04c66533f054fc352a8f4fc54171b95d04191c8ac0d4522a8171580a8ac2914c520a8d4522a8fcac171b8ac054521a9acac29054521a9547e560b8f4ac2b0545615856098cc561582604d01e512b0bcca56278ac131994cfc151a8ac2b0ac1319b58a67e0a9f86a551e9f8a82e372ba0832821c9645206a291540b8f4a43d290a4151a8a4551e9482e371e948521a8f4a429054521a9547a520b8fcf4a43f3d1505c6e5741065043941164363b2d8747a5d0f8fcbf00 (by decide +kernel)
def sp62_6 : Node := ⟨1,0xfee4,0x1664,0,0x0,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_6 : Done 2 4 8 sp62_6 := certify (s := sp62_6) plain 0x20590360ec2d81d07a1740f80e42c81b00c8390b206c7616c0e94c0e42c81b2980c94c15c0c8e42c81b1d85b03a3d0ba07c7e0390b206c1d80641c8590360ecb60741e99c0e42c81b076670190726919c0dcae0641c9640d83b2d81d07a5d03e0190721640d8005c6e570320e42c81b1d8005c6e570320e42c81b1e9480c8390b23d2906c765b03a530190721640d94c0172980b8dcae064aa2980b8dcaa02e5305502e372b8191c8590363b29802e530171b95c0c8390b206c521480b8dc5202e2905502e372b8191480b95ca405c6e2905502e57290a4551e82e372b8191c8a4591e9482c86c765b03a3d3380c8390b206c00b8dcce3380b8dcae0641c99c590363b002e37338ce02e372b819072691a405c6e67017348d6ce2a8171b95c0c8392c81b1485202e371480b8a4290352a8171b95c0c8391480b8a41540b8dcd65202e2903535948521a9547a0b8dcae064521c9647a521e9481c964363b2d81d1f9580c839158b206c561580b8dc5602e2b0ac2b0151a9540b8dcae0645602e572b0171b8ac2b0352a8172b9585602a572b0151a9547e0b8dcae064723f2b1640d8ec561580b8dc5602e2b0ac2b0151a9540b8dcae064561c8ac05c560aa05c6e6b2b0171585602a3535958d65602a352a8fc171b95c0c8fcac392c81b1480b8a41540b8dc521481a9540b8a4290151a8a4054521485202633298151a9547a0b8dcae064520aa05cae52148aa05c6e290351480a8a4352a8171480a95ca40546a290a4290131994c0a95ca429013570cca60546a551f9e82e372b8191c8a41540b8a4290151a8a45502e371481a9aca4290d4aa05c5202a290a4290131994c0a8d4d65202a290a404c66d6298151a9547e7a0b8dcae0645206a291540b8a4054ae5202a352b948aa05c6e290151486a6b29015359486a5502e290a4290131994c0a95ca429013570cca60546a290a404c66d62981514809ab866d62994c151a954aa7e7a0b8dcae5306472591e9487a522b948521481a9547a521e948ae52148a6339489e13570cca6352a8dcae191c8f4a4290a41546e6b290f4a43d290a42914c672913c26336b14c6a551b95c3257291aca43d290f4a45729358a6352a8dcae820c8e4b21b1d96c7e561f958562c8ec7e561f958561c9647e561f958ae56158561586a552b958561582a573f2b0d4aa372b864723f2b0ac2b0ac551b9acac2b0ac2b0546a6b3f2b1546e570c95cac6b2b15cac6b3f2b1546e574106472591d96c3a3d2e800550b8dcae0641c8590363d290190721647a520721b1d8f4a40641c8591e9482c86c7a52072291647a52148b21b1d96c0e8fcac0641c859036290a405c6e290171482a8fcf4a4171b95c0c8a405cae5202e371482a8172b948522a8f4a43d290151a8f4a4550b8dcae064721647a5203257290a405cae521f9e9482e372b8191c86c76290a405c6e290171482a8fcf4a4171b95c0c8ac39148b23d290190b21b1e9480c8a405cae521482e37148522a8a4171e948522a8fcf4a4171b95c0c8e4522c8f4a43d290a4191c8a4590d8ecb63f2b01b1e9487a52032391e948363b1e9481c8a41b1e948765b0e8f47e560320e4562c81b1485202e371480b8a4290352a8fcf4a4171b95c0c8391f958b23d290190721b1d8a4290171b8a405c521481a9547e7a520b8dcae0641c8a405c520aa05c6e6b290171481a9aca4290d4aa3d290a4351e9480a8f4a4352a85c6e570320e4b23d290191485202e3735948d6521f9e9482e372b8192c86c7a52032290e45202e290a4551482e3735948520b8f4a43d290a4352a8fcf4a4171b95c0c8a4392c8f4a4290e47a5214832290e4b21b1d96c7e560363d29059148363b1e9487a52032591e948363d290ecb61d1f958561c8ac59158363f2b0191580b95cac2905c6e2b0ac290d4aa2905cae561580a95cfcac352a8f4fcac171b95c0c8e47e562c8fcac3f2b15ca4290172b9487e7a520b8dcae191c86c763f2b019158722b017158522a8a4171b9acac2905c561580a8d4d67e562a8f4fcac171b95c0c8fcac392c8fcac3f2b0a4290171b9aca46b290fcf4a4171b95c32590d8a405c52148aa2905c6e290a4290d4aa2905c7e7a521b95c7a520c8a4291540b95ca429154520b8dc521486a290151486a551482e3d290f4a4290546a3d290a4152b9485215826ae1994cfc151a9547e7a520b8dcae57290a405cae521f9e9482e372b86472290a45502e290a40546a29154520b8dc521486a6b290a4352a8a4171e9487a521482a351e948520a8a4290ac1319b58a67e0a8d4aa3f3d2905c6e571485202e3735948d6521f9e9482e372b864521486a291540b8a4054ae5202a352b948aa572905c6e290151486a6b29015359486a55359482e3d290152b9485215826ae1994c520a8d45214856098cdac531482a290ac13570cdac533f0546a551e948520a8a42b04d5c3300794ca42f348078aca42f279e8267a1994cfc151a8a42b04c01e5500f1799ca44f3d04c66d6299f82a7e1a9542e372ba0832392c8f4a43d2906452148aa05c7a52148aa2905c6e3d290f4a4290d4aa2905c7e7a521b95d04191c8a4291540b8f4a429154520b8dc7a521e948521a954520b8fcf4a4372ba0832821c964363b2d8fcac2b164560d8fcac3f2b0ac191c8fcac591f958363b1f958561c8fcac2b0647e561c9647e560d8fcac3f2b06456148aa05cae56158aa2b05c6e2b0a435158520a8ac352a8ac171e9f9586e5741064722b0a45502e2b0ac290546a2b154560b8dc561486a6b3f2b154560b8f4fcac372ba0832821c96452148aa05c7e7a521b8fcf4a45741065043941164363b2d8747a5d0f8fcbf00 (by decide +kernel)
def sp62_7 : Node := ⟨4,0xfe80,0x1600,0,0x7e,0x7e⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_7 : Done 2 4 8 sp62_7 := certify (s := sp62_7) (push p62_5 (push p62_6 plain)) 0x42a001e801060c102b0000741e85d03e3d01d2b82d81d1e85d03e3f1e80e83d01d9ac0ecb60741e9740f8f40740365701b1d81640d8f41640d8ecb60747a01b02c81b1d9ac06c7a1e81c9640d8ecb60747e561f9580d8ec7e560363d2b0f4ac3d2b0191c9640d8ecb62b0747a5d1e9583e3f2fc000803a0f42e81f1e80e95416c0e8f42e81f1f8f40741e80ecd27a2d81d07a5d03e3d01d00d954f43b02c81b2a9e8765b03a3d00d81640d8ecd27a2d81d1f9587e560363b1f9580d8f4ac3d2b0f4ac06472590363b2d8ac1d1e9747a560f8fcbf0000d83b0b60741e85d03e0590360390b206c7616c0e94c1640d94c530191c8590363b0b60747a1740f8fc0b206c1d80e42c81b0765b03a0f4ce0b206c1d99c0e4ce0320e4b206c1d96c0e83d2e81f01c8590360190721640d8ec0320e42c81b1e80c8390b23d06c765b03a530390b206ca603253154530171b95c0c8e42c81b1d94c064a61c85903653005ca67a1b95c0c954530171b95405ca60aa3d05c6e57032390b2553d06c765b03a3d3381c99c5903667019072670392c81b1d99c0641c9a46719c05c6e570320e4b206c00b8dcce7a2b819072691a405c6e67017348d6ce2a8f4171b95c0c8392c9a4f41b1d96c0e8fcac2b0e47e562c81b1f9580c95cac2b0172b9587e0b8dcae064723f2b0fcac06472590363b1f9580c8fcac391585602e3735958d6561f82e372b8191f9580c8e4b206c561580b8dc5602e2b0ac2b0151a9547a0b8dcae0645602e572b0171b8ac2b0352a8172b9585602a572b0151a9547e7a0b8dcae064722b0171582a8171b9acac05c561580a8d4d656359580a8d4aa3f3d05c6e570322b05502e572b0ac5502e371581a9acac2b0d4aa05c5602a572b0151a9acac054d6ae562982a352a954fcf4171b95ca60c8e4b2553d1a504f4590d8ecb63f2b0fcac3f2b164763f2b0fcac3f2b0e4b23f2b0fcac3f2b064723f2b0fcac192b958d6562b958d67e562a8dcae820c8e4b23b2d8747a5d00c8390b206c7a0320e42c8f40e4363b1e80c8390b23d0590d8f40641c8591e80c8391e8b21b1d96c0e8fcac2b0e42c81b1e9580c95cac2b0172b9587e7a560b8dcae064721647a561e9580c8e4363b1e9580c8fcac390b23d2b0590d8acf40645602e572b0171b8ac1540b8f4ac1547e567a0b8dcae064723d164567a0322b05502e3d2b0551582e371e9582a8ac17159e87a2a8fcacf4171b95c0c8e47a2c86c765b1e83a3d1f9581c8fcac590363d2b0190723f2b0392c8f4ac0e4363b1e9580c8391585602e3735958d6561f9e9582e372b819072591e9587a56032590d8acf40641c8ac05c560aa05c6e6b2b0171e9587a5606a551f959e82e372b8191e87259159e80c8f4391582a8171e958562a8ac171b8f4ac3d2b0352a8ac17159e8567a1e86a551f959e82e372b8191e872590d8ecb63d0747e561f958b206c7e561f9580c8e47e562c8fcac1b1d8fcac3f2b0e47e560323f2b0e4b23f2b06c7a560322b0172b958560b8dc56158561a954560b8fcf4ac372b8f4ac191c8ac05c56158aa2b05c6e6b2b0ac171f9e9586e571e958322b0ac5502e572b0ac551582e37158561a9acac2b0d4aa2b05c7a561e958560a8d47a561582a572b358a67e0a8d4aa3f3d2b05c6e57410647259159e87a0c8ac2b1540b8f4ac2b154560b8dc7a561e958561a954560b8fcacf4372ba083239158562a8171e958562a8ac171b8f4ac3d2b0ac352a8ac171f959e86e574106504392c86c765b209f958827e56209f958827a560d8ecb61d1e9743e3f2fc0011160c1005b03a0f42e81f00363b0b60740365501b1d85b03a3d0ba07c7e03b00d83b2d81d07a01b0766901b0765b03a0f4ba07c0360590363b02c81b1e948765b03a059036550590363b01c8590363d290590363b2d81d1e81640d80e42c81b1d80e4d6d22c81b1e9487a52072590363b2d81d1f9580d8fcac1640d8ec7e561f9581c9640d8f4a43d290191c8f4a4064ae5235948ae5202e372b8191c964520d8ecb62b0747a5d02c81b1e948763d2916c0e8fcac06c7a520b22906c763d29059148363d290ecb6290747a3f2b01b1e9482c8a41b1d8f4a43d290392c8a41b1e948765b1483a3f2b0fcac2b06c763f2b0ac1b209e948765b1f958827e522d8747a5d0f8fcbf0001f0400f4590c19a6430a458622d0643 (by decide +kernel)
def sp62_8 : Node := ⟨4,0xfd80,0x1500,0,0x7c,0x30⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_8 : Done 2 4 8 sp62_8 := certify (s := sp62_8) plain 0x20010d2840a4003f29000200741e85d03e1501d0a82d81d1e85d03e3f0a80e83d0a82a0765b03a0f4ba07c2a03a150541501b1d96c0e8f42a0a82a0363b2d81d0a82a0363b0a80d8541505406472590363b2d81d1e974822a0f8fcbf0045830fca40001b07616c0e83d0ba07c2a036150590363b0b60742a0b206c2a0a80c8e42c81b1d85b03a3d0ba07c7e1501b076150590360ecb60741e8541640d83b0a81c8540641c9640d83b2d81d07a5d03e1501b0a82c81b1d854151640d854150e42a2c8a41b1d96c0e8541640d854150191c8590363b0a82a1c8545903615019148ae2a1b8a405cae2a1b95c0c8e42a0a80c8e4b2572906c765b03a3d0a82a2c81b0a82a1c854590363b0a81c8540641c9640d8540642a1c8a4290171b9ac5457032150191c964d6520d8ecb60742a0a872151640d854064aa2b8a86e550172b8a86e57032390a82a032392c81b1d8540642a1c9a4690171b9ac5457032150191c9640d8a4290171b8a405c2a0a82a02a352a854171b95c0c8a405cae5202e371485206a5502e5715054054ae2a02a352a8fc54171b95c0c8e45202e2905502e37359480b854150151a9ac546b150151a9547e2a0b8dcae064520aa05cae52148aa05c6e2903535948521a9540b854054ae2a02a35358a80a9ad5c54550546a552b8a8d67e2a2a85c6e572a832392c95ca46b4129164363b2d954fc693f154fc69413f164765b0e8f4ba1501b0a82c8541b1d854151642a0d854150e42a2c8540642a1c854150e4b21b1d96c0e8541640d854150191c854590a8363b0a82a1c854590a83615019148ae2a1b8a405cae2a1b95c0c8e42a0a82a0c8e4b2290a4290fc54171b95c0c95ca429054172b948ae2a1f8a8aa171b95c2a0c8e42a0a832290a457150dcae820c8e4b21b1d96c822a0e8f42a0a8b206c2a0a872151642a0d8ec2a072150190a872590a836150190a872290a405c6e6b1515c0c854150647259148521487e2a0b8dcae0642a0a83239148520a82e3735948d6520a82a1a9acfc54550b8dcae1506452358a8ae820c8e4b21b1d96c822a0e854150e42a2c81b0a80c8a405cae2a1b854150352a8171f8a86e57032390a82a0a832392c8541b1d8540642a1c8a405c2a0aa05c6e6b1515c0c8541506472590a836290a405c6e290171f8a86e57032290172b9482a0b8dc52148521a9542a0b95c5415054152b9f8a86a551f8a82e372b854191c8a405c52148aa1505c6e6b29054170a82a0a82a35359f8a8aa3f1505c6e570a832290a45502e57290a4551482e37148521a9aca4290d4aa2905c2a02a57150a4151a9ac5429054d6ae7e2a1a9542a0a82a573f150d4d67e2a2a85c6e574106472591f9487e521f9487e2a0b8dcae150645202e57290a4171b8a4290a4352a8a4172b948521482a573f290d4aa15054152b9f8a86a15054513f054fc352a85c6e57410647229017148522a8a4171b9aca42905c52148520a8d4d67e522a854150542a0a82a18944fc151a9acfc54550b8dcae820ca0872590d8ecb6150190a87215054392c81b1480b8fc54371f8a8ae064520aa05cae2a148aa1505c6e150350a80a8a4352a854171f8a86e570a832390a82a0c95405c7e2a1b8fc5457410647259208a8363b1480b8fc54371f8a8ae0642a0a832391482a8170a82a02a35148aa1505c6e15035359f8a8aa1505c7e2a1b95c2a0c9a405c7e2a1b8fc5457410647259208a8363f290fca41505c6e3f29054171f8a86e570a832290a45502e57290a4551482e37148521a8a4054521a954520b854054ae7e2a1a85415144520a9f86a551f8a82e372ba083239148522a8171485202a35148aa2905c6e290a435359f948aa2905c2a02a15054150c4a2290546a6b3f151547e2a0b8dcae820ca0872591f9487e521f9487e2a0b8dcae15065043941164363b2d8747a5d0f8fcbf0006080a (by decide +kernel)
def sp62_9 : Node := ⟨5,0xfe00,0x1600,8,0x1fe,0x1fe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_9 : Done 2 4 8 sp62_9 := certify (s := sp62_9) (push p62_3 (push p62_2 (push p62_1 (push p62_4 (push p62_7 plain))))) 0x80000102b000f40003d0ba07c7a1e80e8f42e81f1f8f40f47a03a0f4ba07c7a1e80e8f47a03a3f0fc06c763f01b1e87a1e80c8e4b206c765b1f83a3d2e8f43d01d1e8f40747e1f80d8ec7e036413d0ecb6413f104fc413d0ecb61d1e9743e3f2fc001021161809e1c003d00040f4006b57001ad5c0741e85d03e6b5701d35ab80e8f42e81f1f95dac0741e95dac0741e9740f9ad5c576b1ad5c3d06c765b03a6b5701d1e95dac074d6ae35ab83a3d2e9ad5c06cd6ae0363b2bb580d8f40e42c8f40e42c86c765b03a6b5701b35ab87a0d8ecd6ae1e8366b570f4064ae7a032391e8b21b1d96c7a0e8f4aed60366b570f41b1d95dac3d06caed61e80c839359e80c8f4392c86c765b1e83a3f0fc391f8b206cd6ae1f8363b2bb587e0d9ad5c570172b9e86e6b3d15c0c9ad5c6b573d15c7a0c8e4aed635ab9e86e6b3d15c7a0ca0872590d8ecb63f0fc391f8b206c7e032573f0fc191c904fc591f8363b1f80c8fc39359f87e0c904fc392c8fc1b2b80b95cfc37359f8ae064d6ae35ab9f8ae3f06472576b1ad5cfc37359f8ae3f06504392c9ad5c05cd6ae02e372bb580b8fcf4372b8f419410e504590d8ecb61d1e9743e3f2fc00102116183d001ad5c0083060835ab8000360ec2d81d07a1740f95c06cae0363b0b6074ae0365701b1d85b03a3d0ba07c7e6b01b0766b01b0765b03a0f4d60360ecd60360ecb60741e9740f9ad5c06cd6ae0363b2bb580d9ad5c3d06c765b03a6b5701b35ab80d8ecd6ae0366b5715c1b1d96c0e8f4aed60366b5701b1d95dac06caed62b8363b2d81d15b5ab87a5d00c8390b206c7a0320e42c8f41b1d8f40641c8591e8363d0190723d1647a0323d0e47a2c86c765b03a6b2b5701b3595ab8ae0d8ec56d6ae358362b6b570acf4064ae567a1e832391e8b21b1d96c567a0e8f4ae56d60362b6b5715c1b1d95cadac6b06c56aed6159e80c8f43935959e87a0c8f4392c86c765b159e83a6b2b5715cadac2b6b570acf43d064ae82567a1c9ad04acf4590d8ecb6413f2b104fcac413f2b104f4ac1b1d96c3a3d2e87c7e5f8001006c1d85b03a0f42e81f2b80d95c06c7616c0e95c06cae0363b0b60747a1740f8fcd60360ecd60360ecb60741e9ac06c1d9ac06c1d96c0e83d2e81f35ab80d9ad5c06c76576b01b35ab87a0d8ecb6074d6ae0366b5701b1d9ad5c06cd6ae2b8363b2d81d1e95dac06cd6ae0363b2bb580d95dac5706c765b03a2b6b570f4ba0190721640d8f40641c8591e8363b1e80c8390b23d06c7a0320e47a2c8f40647a1c8f4590d8ecb6074d656ae0366b2b5715c1b1d8adad5c6b06c56d6ae159e80c95cacf4064723d164363b2d8f41d1e95cadac06c56d6ae2b8363b2b95b58d60d8ad5dac2b3d0191e8726b2b3d0191e872590d8ecb63d074d656ae2b95b5856d6ae159e80c95d04acf43935a0959e8b21b1d96c827e56209f958827e56209e958363b2d8747a5d0f8fcbf0003f0445830401640d83b0b60741e85d03e57059036570590363b0b6074ae0b206cae0b206c7616c0e8f42e81f1f80e42c81b0766b0390b206c1d96c0e83d3581c8590360ecd6072696b1640d83b2d81d07a5d03e0190721640d95c0641c8590363b3580c8390b206cd6ae521d96c0e95c0641c859036570192aab8721640d8ecd6ae0320e4ae2c81b3594ab8765b03a3d3580c8390b206cd6ae0320e4ae2c81b1d9ac0641c9a55dac5903657296b0ecb607456d6ae0362b6b5701b1d8ad5dac06c52d6ae1d96cd6ae0e8f4ba001542e372b8190721640d8f4a40641c8592b8363b1e9480c839148b26b06c7a5214872291647a52148b21b1d96c0e8fcac0641c859036295701914ab80c8e42c95c1b1d95ca46b2915ca43f3d2905c6e570322b0e4ae2c8a5ac1b35ab948765b2b9483a3d1f9580c839158b206cae5235948ae521f9e9482e372b819148725716452ae0d8ec52d60320e452d60320e4b26b06caed6521d96cd6520e8fcac2b0e4562c81b3595ab856ae0d8ecae56d615b58366b57290ecb63f2b0ac59036573f2b0fcac591f958363b1f958561c9ad04fcac591f958363f2b0ac192ba09f958726b413f2b164ae5202e3f3d290dc7e7a522ba0832821ca08b21b1d96c3a3d2e87c7e5f800178200f830078410c2916188b4190c391683218822d0643 (by decide +kernel)
def sp62_10 : Node := root 2 4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p62_10 : Done 2 4 8 sp62_10 := certify (s := sp62_10) (push p62_9 (push p62_8 plain)) 0x400406000084048001019a11044451162cd3180004066844000000400021a10a68431a61c88880a0000010d086000d365a2d06430e444411683218b0002033422000000200010d08534218d30e0000010000868429a10c6987080a0000008d08300010d08600000023420cd32187000000c000434218000000cd08434c30861c43100000008000868429a10c0000002684202a0014800085200040a801868b06148007e52000200e83d0ba07c2a03a1505b03a3d0ba07c7e1501d07a150540ecb60741e9740f8540742a0a82a0363b2d81d1e8541505406c765b03a1505406c761501b0a82a0a80c8e4b206c765b03a3d2e904541f1f97e00c306080a0a80056000269a2c31161c00000434214000fc0005d03e5705d03e3f01e9ac0f4ba07c03a5701d1e9ac074827e1e974002c86c765b03a413f0f4827e2e87c7e5f80020422c3007c560001e85d03e01d2a80e8f42e81f1f80741e9a40741e9740f8006c765b03a55006caa0363b2d81d1e801b1d9a46901b1d96c0e904fcac3d2e801b1d806c0b20390b21b1d96c0e904fcac3d209f958ba1f1f97e0003b0b60741e85d03e01b02c81b1d85b03a5301b2982c81b1d85b03a3d0ba07c7e01b0760590360ecb60741e99c06c1d99c670392c81b0765b03a0f4ba07c0b206c0721640d8ec0721640d80641c8590363b2d81d2982c81b298a6032390b206c765314c064721640d94c064a62a8a602e372b8191c859298363b2d81d1e99c670392c81b3381c99c0641c9640d8ecce0726701907259036670190726919c670171b95c0c8392c99c1b1d96c0e8fcac3f2b0fcac06472590363f2b0fcac064723f2b0192b9585602e572b0fc171b95c0c8e4b206c763f2b0fcac064723f2b0191585602e3735958d6561f82e372b8191c9640d8fcac064ae561580b95cac3f05c6e57032391585602e3735958d6561f82e372b8191580b95cac05c6e6b2b01735ab958aa7e0b8dcae53064725929a08363b2d8fcac3f2b0fcac3f2b15cac2b0ac2b0ac2b15467154672b1345e4f189442a352a95cac2b0152b9f9586a551b95c32392c8ec7e561f9587e56158561585615856298d2298d256268bc9e31288546a551b9acac2b0ac0546a6b3f2b1546e570c8e4b23f2b0fcac2b064723f2b0ac192b958d6562b958d67e562a8dcae820c8e4b23b2d8747a5d01c8590360190721640721b1d80641c85902c86c002a85c6e570320e42c80171b805c0aa0350aa171b95c0c8390b21b1d96c0e8fcac1640d8fcac3f2b0191c8591f958363b1f9587e56032390b23f2b06c7e56032572b0ac05cae562b9582a85c6e57032390b22b0ac05c6e2b0171582a8ac2b0151a8550b8dcae0645602e572b0171b8ac1540b95cac1545602a572b0151a8fc550b8dcae0647241164363b2d8ac1d1e8fcac3f2b0392c81b1f9581c8fcac0641c9647e560d8ec7e560723f2b019072591f958363f2b0190722b0ac05c6e6b2b1acac2b035359f958aa171b95c0c8392c8ac2b0171b8ac05c561581a9545606a2b01506a550b8dcae0641c8ac05c561581a9540b8dcd65602e2b035359581a9545602a0d4d65602a3f0d4aa171b95c0c904392c86c765b1583a3f2b01b1f9587e561f958ae561580b95cac572b0ac2b0ac31289f86a550b8dcae191c9647e560d8ec7e561f9587e561585602e3735958d65615856158a235359f958aa171b95c32392c8fcac1b1f9587e5615832391f958560c8ac05cae561582e3735958560b95cac6b3f2b1545602a573f2b0d4d67e562a85c6e574106472591f9580c8ac05cae561582e371585615856158a2151a954560b95cac2b0152b9f9586a551580a95cfcac3515856288ac153f0d4aa171b95d04191c8ac05c56158561585615862510a8d4aa2b05c6e6b2b0ac171585602a35359f958aa2b01515856288ac151a9acfcac550b8dcae820ca0872590d8ecb6413f2b0747a5d0f8fcbf000445830434c2916188b0e45880078922c50862cd3218c34c8634d365a2c71a6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 6, a = 3
namespace Sieve14
def sp63_1 : Node := root 3 3
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p63_1 : Done 3 3 8 sp63_1 := certify (s := sp63_1) plain 0x40020000800000445830400000080022c860c000002054003f04f1f82797ca609e3f02f2a9f87e691513cbe6f801b5ad5c0bcdad6ae05e3f09e6d576b02f35ab87a1e8269743680f0f82f1f84f2f9ad5db40bcd6daae35a88a209a174da03c0f8bc7e13caedad605e6d6b571b4f46d3d04d2e9b4f46d3d1b4f44d2e9b40787cd6a235a88269ad446b51134ba6d01e6d3d04d369e8da7a1e85a3d09a5d369e8269b4f46d3d1b4f4413f14cf412cb6553f1b4f46d3d12cb66b0e8b47a6d3d134ba6d369e81e1f178fcaeca2bb28aeca3281683d26974da03c0f82f32ab8caae32ab8aeca05a65571955c2d1e934ba6d01e6d3d04d369e8da7a05a3d1e89a5d369e87a269b4f46d3d1b4f42d1e9b4f40b4da7a209f8d2ce7a2d9b4fc67693d16cd61d369e85a3d26974da6d3d03c3e6b5104d35a88a226974d6a235a88d6a203a2d1e9444d35a88d6a235a88d6a20e8b47a6b511442d35a88d6a20e9ad4c6769511acd6a20e8b47a4d2e9b4d6a2079b4f46d3d0f42d1e84d369e8169b4f43f0f412cb6413f1b4f4413f1b504f43b2596cd61d1e87a1f87a1f8827a1d92cb66b0e8b47a3d0f43d0fc3d0fc413d0ec965b358747a4d2e9b4f46d3d1b4f46d3d0745a3d369e89a6d3d0f42d369e8827e369e82a2596cda7e369e8da7e20b69e8764b2d9ac3a555314cf41512cb66b510544b369e8d6a629aa9e8764b2d9acda827e209f8a6827a1d8f44b2d9b554fc6d3f14d54f43b20b69f882da7a28aa9f8a41b158ec965b358745a3d369e8da7a0e9b4f42d33ab8d2ce7a2d9a59d4467693d16cd66d413f104fc67413d0ec7a2596c82da7e369f882da7a1d995a4fc67693d145a4fc520d8ac764b2d9ac3a6b55531ad4c55533d0ec7a2596caaa633aaa88765112cd6a629aa9e8766569531a54d54f43b2596cd6560e8b47a4d2e9b4522a148a8522a168f4268a4540b4522a208a8822a0a8966b291516cd61d148a85a3d148a89a5d148a82a168a4542915074aa2a2a8a82a2596cda522a358a4541d168f4522a268a4542915074522a1695c546b291516cda522a359045412c822a0a8965b36a08a82a259b5aca4545b35874aa2a0966b1510454150ac761512cb655150544b36b5948a8b66b2b0745a3d0a8259aca4545b36948a8d62915074522a1695c5412cd62a208a82a158ec2a2596cda2a2b8a8aa2a0a8362b1d8544b348a82a159a55ca4543b34948a8965b359583a56168f49a5d3683c3e2f1f93cbe6f80010210c188610430a458622d0643 (by decide +kernel)
end Sieve14

-- n = 7, a = 2
namespace Sieve14
def sp72_1 : Node := ⟨5,0xfc800000,0x14000000,16,0x7ffffe,0x7ffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_1 : Done 2 5 7 sp72_1 := certify (s := sp72_1) plain 0x200000100011188546218150005400051884054002900010a40008150015c00048b064235080a0a80056000246350814800ae00022b80010ae000aab80009160c8c6a10148b0c45870002118894623015000a400042900044621518880a4003d00010f40010290015c0004846a1014846a2024290010400044100040a400410001211a8405211a880f4004100011040010410014d0400045341000405350a88090c0d054002b00044621918880ac003f00020fc00102b0010400088c6a10188c6a20cb4a308b1c0a8002a00020a80022310a8c4302a000a800082a000845911aa11aa31a8746d163ccb4a40003f00010ac001918870fc0031188d32d4123815000fc00042b00062304721d1b188d8d46c71163c005100014621c41000c350a8d33128e350aa11ab3128f22c811644001500030fc001118870fc00211889462281500054000d18880f400550003111a880933128b46230290010400104100080f40055000415400202441001040010d42a20410014d040010556b0008090c0d0ac003f00040fc00203f001040010cc4a2030cc4a381500054000c3f00041114721d18880f400550007231a88090fc004100031040010410015da40010446a1d1b188d8d33128f0014c0011188746230d42a34cc4a408b26280014800085200048c4185200088c42a310c0a80052000214800102a002a8000908d4101a310814800aa00022a80010aa000aaa800082aaa0004064635080c42350e148004231128c4502a001f800087e00040a800aa0002223504068c4407a002a80008aa00042a8002aaa00020aaa80010199894404998945a311814800520002148002052001014800aa00022a8002108d440485200208000882000842351020800a282000228a080020aad60010121842351a148007e00041f8002056002a8001118d4203231101f8008200042080020820028a080010aed200080c6625101866251c0a80052000214800102a002a8000908d4101852000814800aa00044635080c148004052002a80008aa000c4235101214800820006208002108d44061989508d479065a920002880008a2000882350a8c43208d4387e00148235168c46208d46a08d47208d47a08d4808800a200041480029086390e288004231128625148625168c46218946a18947218947a1894809000a2000882350c288004208d44a08d46208d46a08d47208d47a08d481868b8061126884a800560002158004231128c4605200208000a31101e800a600022980020a60014a980009a614c44a2024d36a151a1580056001069a2da855989518d4702a00158000856001015800a600024635101269a2da855989518d479165a9200028800088200186a086469165a91c6a0865989518d479a855989518d481968b2269b2d1708c42588b (by decide +kernel)
def sp72_2 : Node := ⟨4,0xf80e0000,0x10060000,16,0x1f80e,0x1f80e⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_2 : Done 2 5 7 sp72_2 := certify (s := sp72_2) plain 0x10020800102a0028800a20fa2f41f9445103d3e8bd07e7f2883e9440f43eaf41f9445103d3e9440f4a62981d9eca607657511ed76530f4fabd288a22887a7d288a21e94c57511ecaea25d95d4d443d3eaf47e7f5fc000810860c15001440008150010454001503b0f62ec1e87d17a0fc2a076150b90767b1760f42a1720ecda2a1720ecf62ec1e9f45e8543f3f8540ec3d854152e41d87b5d83d0fa15054b90761ec2a0f281150795c83b0f6bb07a1f57a150fc2a07615054b90767b0a82a5c83b0a82a3c854b9288767b5d83d0a82a5c83b368a82a5c8543b3d854151e42a5c8543b0a81c9b4540e4f2152e4aea21d9ed76150f4fa15054b907615054790a972150ecf61505479408a82a3cae42a1d8540e42a3ca04540e42a3cae4aea21d9ed76150f42a0a8f2152e41d8540e4da2a072790a972150ecf6150390a8f281150390a8f2b90a87665027288ce5129c1b9b45477408a96e150e4f2ca04e6d19ccea253837368a8ee816d152dcca1c9e4f2ca04e675119ccea25383740b68a8ee81152dcca1c9e594294139e5b4673db3a894e0dd5c77572dd5c393cae4aea21d9ed7657530f4fabd0a82a1d854152e42a1d9ec2a0a972150ec2a0a8f2152e4a22a0a8f2152e4767b5d8543d0a82a5c8543b368a82a5c8543b3d854151e42a5c8543b0a82a1c9b454150e4f2152e4a22a0a87251150a504e5119ca253837571dd5cb70a872792b8a9723b3daecae2a1e9f42a0a972150ec2a0a8f2152e42a1d9ec2a0a8f28115054795c8543b0a82a1c85479408a82a1c854795c94454150e42a3c9445429413944672894e0dd5c77572dc2a1cab8f2b91d9ed7657150f42a0a8f2152e42a1d854150e4da2a0a872790a97257150ecf615054390a8f28115054390a8f2b92b8a876150a504e5119ca253837288a8ee51152dc2a1c9b4542941394d446729a894e0dd5c77572dd5c393c8541945282729a88ce535129c1bab8eeae5bab872ae3cae4a22a14a09ca233944a706eae3bab96eae1cab8f2ae5c8ecf6bb298a82a3c854b90a876531505439368a852827298ce5329c1bab8eeae5b854393c95c54b92b8a8767b298a82a1c854790a8328a504e5319ca653837571dd5cb70a872ae3cae4ae2a1d85419452827298ce5329c1bab8eeae5bab872ae3cab972ae1d9ed763d3eaf47e7f5fc000810860c43168d8c46c72363c0051000214400816d00205b40ec3d8bb07a1f45e83f40b681da05b40ecf62ec1ea05b42ec1e9f45e83f3f9b6040ec3d9b6040ec3daec1e87d36c083d9b6041ed760f43eaf41f9441e45c83b36a885c83b3d9441e4a25c83b40b6a88f6bb07a6d530b9076816d03b3d9440e4a63c944b9076816d511ed76510f4fa53079299720eca2072511e4a65c83b3d9b6040ecdb02a23daeca21ea05b54c0ed02daa6288767b36c0a98a21da05b5447b5da05b43d3eaf4a20f22e41d9b544152e4a21d9eca20f2512e4a21da05b5447b5d8543d36a982a5c83b36a882a5c9443b3d9440e4a63c944b928876816d511ed76510f4fa53079299720eca2072511e4a65c9443b3da0544151e502a20a8f2b9288766d81511ed76510f502daa60a876816d5314c3b3d9b6054c530ed02daaea23daecdaa629972150ecdaaea63da055d4c6d57532b8767b5d8f4fabd1f9fd7f000204218314400816d0002055b40015816d000210c18862d1b188d8e46c78864043 (by decide +kernel)
def sp72_3 : Node := ⟨7,0xf8000000,0x10000000,24,0x7fffffe,0x1d00dc⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_3 : Done 2 5 7 sp72_3 := certify (s := sp72_3) (push p72_2 plain) 0x80020304060733129030d2920000009188300021188a00000024620d1b218b46c6236391b1e6a1520000000800048c41a31120a8002a00020a800102a000a8000888d410182a001e800087a00040a800822a0002208a8002a0761ec5d83d0fa2f41f8540ec2a1720ecf62ec1e8542e41d854150393c8b90767b1760f4fa2f42a1f9fc2a0761ec2a0a9720ec3daec1e87d0a82a5c83b0f6150790a81c8795c83b0f6bb07a1f57a150fc2a07615054b90767b0a82a5c83b0a82a3c854b91e8767b5d83d0a82a5c83b0a82a072790a972150ecf615054790a972150ec2a0723d06714e0dc7a328a8ce1529c1b9dc7a0ce791529c1b8f454775b8393c854b92b9e8767b5d8543d3e854152e41d854151e42a5c8543b3d854151e42a072151e572150ec2a072151e47a0ce29c1b8f4651519c2a538373b8f419cf22a538371e8a8eeb7072151e572573d0ecf6bb0a87a15054790a9720ec2a0723d0270ce29c1b8f409ca62a33854a706e771e813867298a94e0dca62a3badc1c9e42a5c8543b3d8540e42a3c8f409c338a706e3d027298a8ce1529c1b9dc7a04e19ca62a53837298a8eeb7072151e572150ec7a0ce29c1b8f4531519c2a538373b8f419ca62a538371e8a8eeb70a8723d0270ce1529c1b94cf465531519c2a538373b94cf41519cf2a62a53837571dd6e650e4f23d0270ce1529c1b94cf465531519c2a538373b94cf41519cf2a62a53837571dd6e650e47a14a09ca63394ca706eae3bab96eae1c9e572573d0ecf6bb2ba987a7d5e854150ec2a0a972150ecf615054b90a87615054790a9723d15054790a9723b3daec2a1e854152e42a1d85415054393c854b90a8767b0a82a3c854b90a87615054391e833854a706e3d151dc7a2a5b854393c854b91e8a82a1c94cf41529c1bab8eeae5b854393c95c54b91d9ed7657150f4fa15054b90a87615054790a972150ecf615054790a82a1c854795c8543b0a82a1c854791e833854a706e3d151dc7a2a5b854390a8f2b91e8a82a1c85479299e82a53837571dd5cb70a872ae3cae4767b5d95c543d0a82a3c854b90a87615054391e8138670a94e0dca62a3b94c54b70a872790a97257150ecf615054390a8f23d0270ce1529c1b94c5477298a96e150e42a3cae4ae2a1d8f419c2a538371e8a8ee3d152dc2a1c94cf41519c2a53837571dd5cb7570e4f2533d054670a94e0dd5c77572dd5c39571e572533d054a706eae3bab96eae1cab8f2ae5c8ecf6bb298a82a3c854b90a876531505439299e813854670a94e0dd5c77572dc2a1c9e4ae2a5c95c543b3d94c54150e42a3c94cf409c2a33854a706eae3bab96e150e55c795c95c543b299e82a33854a706eae3bab96eae1cab8f2ae5cab8767b5d8f4fabd1f9fd7f0002040612168d8c46c6a36391b1e21a52000f222421930000010000846229188b462311b1c8d8f342404328 (by decide +kernel)
def sp72_4 : Node := ⟨6,0xf8800000,0x10000000,16,0x7ffffe,0x7ffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_4 : Done 2 5 7 sp72_4 := certify (s := sp72_4) plain 0x8000009188300021188a00000024620d188805400150001054000815000540004446a080c446a2015000f40008150010454001503b0f62ec1e87d17a0fc2a076150b90767b1760f42a1720ecd62a1720ecf62ec1e9f45e8543f3f8540ec3d854152e41d87b5d83d0fa15054b90761ec2a0f27f150795c83b0f6bb07a1f57a150fc2a07615054b90767b0a82a5c83b0a82a3c854b91e8767b5d83d0a82a5c83b358a82a5c8543b3d854151e42a5c8543b0a81c9ac540e4f2152e4aa7a1d9ed76150f4fa15054b907615054790a972150ecf615054793f8a82a3cae42a1d8540e42a3c9fc540e42a3cae4aa7a1d9ed76150f42a0a8f2152e41d8540e4d62a072790a972150ecf6150390a8f27f150390a8f2b90a8763d0f40bcde3d02f328f22a4b8542f37abc1b9ac54773f8a96e150e47a05e673d02f379ecf40bd546f57837358a8ee7f6b152dcca1c9e47a05e673d02f379ecf40bd546f578373fb58a8ee7f152dcca1c9ac7b3d25c17aa8deaa57837571dd5cb7550e4f2b92a9e8767b5d954fc3d3eaf42a0a87615054b90a8767b0a82a5c8543b0a82a3c854b91e8a82a3c854b91d9ed76150f42a0a972150ecd62a0a972150ecf615054790a972150ec2a0a8726b15054393c854b91e8a82a1c954f4aa57837571dd5cb70a872792a8a9723b3daecaa2a1e9f42a0a972150ec2a0a8f2152e42a1d9ec2a0a8f27f15054795c8543b0a82a1c854793f8a82a1c854795c8f454150e42a3c954f4aa57837571dd5cb70a872aa3cae4767b5d954543d0a82a3c854b90a8761505439358a82a1c9e42a5c954543b3d854150e42a3c9fc54150e42a3cae4aa2a1d8f43d0542f378f4150bd546f578371e8a8ee3d152dc2a1c954f4aa37aa95e0dd5c77572dd54393c954f4aa37aa95e0dd5c77572dd5439551e572553d2a95e0dd5c77572dd5439551e554b91d9ed763f15054790a972150ec7e2a0a872553f2a95e0dd5c77572dc2a1c9e4aa2a5c954543b3d8fc54150e42a3c954fcaa57837571dd5cb70a872aa3cae4aa2a1d954fcaa57837571dd5cb7550e55479552e5543b3daec7a7d5e8fcfebf80010210c187a002ab5800102ad6000abfb580010860c431021890a10c5a311800000048c4402a001580010560008158005600046986231a880a054002b0002231a880ac003f00020fc00102b001040008d30c1f800820004208002082003db3a080010fed65600080c1014698c34c70000001231068dc4da6431e6a152000000102a00128c4582a00186a151a8c4702a000a8001231128d8b44c622635131c698f10d29034c900000048c41800108c4502a000a8001088d41a31100a8002a00020a800102a000a8000888d4101888d4402a00208a800102a00208a80010860c156b00055fdac00084322351021890a10c5a31180a8002a00048c4402a001f800107e00081580082ce000469860fc00513f0002144ac00417b67000206080a05400410002350a880fc0041000210400104100055040008d30c6a151014698c34c702a000a8001088d41a31100a8002a00040a80029a61c446a20281500054000815000405400150002111a840646c86408b44c622638d3218f10cb52400015000105400090c6a0d188905400150001054000815000540004446a080c150014c000453000205400411500011045400080c242c15000c054004100010f40053000114c0029530001050934da8546a18d4702a000a800082a00040a8002a0002223504060a800a60002698709054001500010540008150010454000414c42a408b34da8547886948000a200040a800a2002883e8bd07e511440f4fa2f42a1f9fca20fa5103d0fabd0a87e51144150f4fa510543d298daa23da0544bb2987a7d5e94d443f3fafe00040843060a800a2000440b68a9c18862c41000c3504323815001440008816d15383205b454e408b34c86d42a3c51816d3b50a9034c8644d3246990c99a643 (by decide +kernel)
def sp72_5 : Node := ⟨7,0xf8000000,0x10000000,24,0x7fffffe,0x1dd00dc⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_5 : Done 2 5 7 sp72_5 := certify (s := sp72_5) (push p72_4 (push p72_3 plain)) 0x407c00000400022310c0004231128c450000001000108c4482a001e8001231101e8007a00046625101214168c461a11a000000400022310c8d8e46c79a8548000000400022310c158004a31168c461a8546856001580010560008158005600044635080c8d8c0e46c78008200048c43231162080062311a6a151c8d8f10120000008000446218000846225188a054003d00020f4002110890f4003f0002442203d001540008cc4a2024282d188c0a4003d00040f4002110890f400410004442203d001040010c44a202430342b000ac00082b00044421918880ac003f00020fc00102b001540008cc4a1018cc4a20282b0010400084100040ac004100021f5a4e10191b181c8d8f00104001118860f4002d188c442342b0010400108c6a18410010400104100105a400101830391b1e20002080010820008884307a00128845a31181e8008200088844882002080020820029a0800204860685600208001082000815800aa00042a800f6ceaa0004080c208008200042080020820029a080010fad200080c181c8d8f0014c000853000414c00550002154006d0b90761ec5d83d2a8fa552f41f9b42e41d9b5547b1760f4daaa3e954bd07e7f2983c8b90761ed02aa5d83d2a8fa81552f41f94c1e45c83b36aa8f681552ec1e94d547d29aa97a53550fcfebf800204064422d108c350a8d10400550002154001055001ed9d540008816d2b000406350a8e46c788090a0b003cb80018203039a120000a8001800108c45a36311b1c8d8f10d29010c980000080004231168c46236391b1e0020800208200108c45a31188d8e46c78864043280000022310c0004231168c462311a158005600088c43236391b1e0015800308200108c45a31188c46918d472363c4000410004462184100084622d188c0f400410004104002041001040010410015d550400102030342b00104001118864622041001040010410015da40010191b181c8d8f00154001118861540021188b104005500041540057550004080c104005500041540020816d4138c0d104005500041540020816d4138c231a8e46c7880a0b0002a000600022310c0a8002a00068c4202a000a8001a310814800ae00064635080a0c218700021188b4623015000ac00111886462202b0010400111886231a880c0e0540015000305400111886211aa31a8746c863c434a400015000305400111886054001500040540057000415c0015570004050610c88d4382a00108c45a31180a8008200088c432311020800820008208002a8200080c6a1510181c0a8002a00088c4302a00108d8c44c7086446a3c434a404326000a800188200108c45a3118158008200102080082002baaa08002041a630d31c0a8002a00068c4402a002a80020aa0010223516208008200068db4c622638d3218f001540021188b10400550015d54001020d31820800aa001040b6a09c61a63841001540020816d4138c34d889518d479a64320000a80018a200102228e45882002a80102da1720ec3d904bb07a411f4825e83f40b685c83b40b685c83b3d904bb07a816d0b907657551ec825d83d3e904bd2087e7f2881c87936c083cae41d9047b2881c8792baa9720ec823daec1e9047d2981c8792baa9720ec823d95d54bb07a411f57a410fca20726d1540dcaea23badc1c9e4aeaa5c83b2baa8f657552ec1e95d547d2baa97a57550fcfebf80040834c6082002a8004102da82718698e05400550008205b504e31131c6990c88d478ab02da72235206990c99a64328699610cba364330 (by decide +kernel)
def sp72_6 : Node := ⟨6,0xf5000000,0x11000000,24,0xf5f5f4,0xf5f5f4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_6 : Done 2 5 7 sp72_6 := certify (s := sp72_6) plain 0x8002040506073424000000200021188a46c6236351b1c898f001040008410008462291b188d8d46c72263c404800000400021188a462311b1a8d8e44c7800820008208004231148c46236351b1c898f10140000011188500021188a4623029000a40011188546c6a3639131e0014800288200108c452311842351a8d8e44c7880008200088c4288200108c4523118148008200088c42a31102080082000820800aed200080a8d8c0d46c72263c00550004462145500084622841001540010550015d540010203041001540010550008205b504e30846a351b1c898f1014150000008000446218000846229188c462342b000ac00082b0004462191b1c898f000ac001841000846229188c462342b0010400211b148d8c231a8e44c7880008200042080022310c208004231148c46082002080020820010208008200086a1510181a15800820004208002056002b8001118d4203231101f800ae00042b80020ae0015ab8001056ae00080c8d8a46c6072263c005300024621853000814c0057000215c006d0b90761ec5d83d3685c8bb07a7d2983ca055cb90f60f4a62981c9e502ae5c94d5c3d3eaf41f9b42e41d9b55c7b1760f4daae3e94c1e502ae5c9b55c7b07a53571f57a0fcfe530791720ec3da055cbb07a5314c0e4f22e502ae5d83d3ea055cbd07e530791720ecdaae3da055cbb07a53571f4a6ae5e94d5c3f3fafe00082029188c350a8d1040057000215c002057001ed9d5c0008816d3f00080a350aa31a8e44c78809000820004208004231148c46082002080040820020800aeaa82000810698c34c685600208001231101f800aa00042a80020aa001faa80011a618cc4a2028410010400091b698c34c72263c0055000846228410015400575500040834c6082002a8004102da82718698d10400550008205b504e30d3662546351c898f34c8000a600042980040a6002a80010aa0040b685c83b0f62ec1ea05b42e45d83d3e94c0e43c9b6041e5721ec1e94c0e4da2a81a95d4c755a8393c95d54b92baa87a7d5e83f40b685c83b40b685c83b3d8bb07a816d0b907657551ec5d83d3e94c0e43c95d54b92baa8f60f4aeaa3eaf4a61f9fca60721e45c83b0f66d810791720ec3daec1e94c0e4da16a0e4f22e4aeaa5d83d3e94c0e43c95d54b90761ecaeaa5d83d2baa8fabd2987e530390f22e41d95d547b2baa9760f4aeaa3e95d54bd2baa87e7f5fc0010405082002a80102da1720ec3d904bb07a816d0b91760f4fa530390f26d810795c87b07a53039368aa06a57531d56a0e4f257552e4aeaa1e9f57a0fd02da1720ed02da1720ecf6412ec1ea05b42e41d95d547b209760f4fa530390f257552e4aeaa3d83d2baa8fabd2087e7f2981c8791720ec823d9b6041e45c83b208f6bb07a530393685a8393c8b92baa9760f4fa530390f257552e41d9047b2baa9760f4aeaa3eaf4821f94c0e43c8b907657551ecaeaa5d83d2baa8fa57552f4aeaa1f9fd7f000810698c10400550008205b504e30d31a20800aa00044635102a8007eaa00041faa80020560ea2d41c8791720ec3d8bb07a6d2b0b50722b6d0b5072791722ec1e9f4560ea812b0755a8390f2812b0751fc096a0e43cae43d83d369590256369587e1a9d56a0e4da56369581a9b55cac755a8393ca04ac6d2b0353aa055cacb50726d2b03536ab958ea81572b2d4aa1c9e5723f550f4fabd07e6d2b0b50721e45c83b15b685a8390f22e41d9ec5d83d369581c95cadb4791720ecda7eaa3d8bb1587a7d3695902560eab50721e502560ea81572b2d41c8795c9b4ac6d2b0350eab50721e4da5606a1d502ae565a8390f2b93d8ac3d1faa8fabd2a87e7f1583a8b50721e45c83b0f6812b07516a0e43c8b90761ed760f4da5616a0e4da5616a0e4f22e50256369581a9d45a839369581a9b55cac7516a0e4f22e5762b0f4fa812b0390f2813f552e41d87b409faa9762b0f47eaa3eaf4aa1f9b4ac2d41c8791720ecda5616a0e43c8b92a8767b409583a8b50721e45c9543b369581a87516a0e43c8b92a8767b5d83d1faa8fa3f552f47eaa1f9fd7f000c1faa800405102da82718698e44c78ab02da720699234ca0b1a65d1b (by decide +kernel)
def sp72_7 : Node := ⟨0,0xe8805554,0x1554,0,0x0,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_7 : Done 2 5 7 sp72_7 := certify (s := sp72_7) plain 0x4560ee2dc1d87b1760f4f607a7d3381e87d5e83f1585606e7716e0ec5606e6b2b0373b8b70767b1760f4d65616e0ecd65616e0ecf62ec1e9f4d6565e83f3f8ac1dc5606e1dd6e0ec3d8ac0dc3b9fcac0dc3badc1d87b5d83d3f958fa2b0773f9583badc1d87b3f9583b9fcac1dd6e0ec3daec1e9fcac7d5e83f1585606e771581b8fc3f02f378fc0bcce3d9593a2b0bcdeaf1f86e775b83b1581b9acac0dcee3f02f348179bcf605e691ecac9d1585e6f578371f8179a4fc0bcde6b1ecfc9d05e7b671edacac9d1585e6f578fc373badc1d9ec5606e3f02f338179bcfa05e671f4ac9d1585e6f578373b9fcac0dc7e05e671f4fc9d05e6f3e9f8179ed9c7f2b27456179bd5e3f0dceeb7076411040bcde4102f348fa564e8ac2f37abc1b9040bcce8205e6f358f6824e82f3eb38fad6564e8ac2f37abc1b9dc8205e691ed049d05e6f3da08179eda47f2b27456179bd5e0dcd63e9f93a0bcfece3eb49f93a0bcde7b6b1f4fc9d05e7b6701d3da0b38ba6b7f2b274d656179bd5e693f0dceeb733a08767b5d83d359585606e6b2b0fc373badc1d9acac6b2b037359587e1b9dd6e0ecf62b037359581b9dcfe5606e7f6b2b0fc373badc1d9acac0dcd65606e773fb59581b9fdacac693f0dceeb733a08767b5d83d3e8ac2b0373b9fcac7f2b0fc373badc1d8ac0dcd65606e773f9581b9fdacac3f0dceeb70767b3f958fe5606e773f958fe561f86e775b83b3f9581b9fdacac0dcee7f2b03735bf958fa7e1b9dd6e7b410ecf6bb07a3f2b03b35958d65606e6b3f2b1dd6e2b0ecf67f2b1acac0dcee7f3f2b2dc561d9fdacac6b7f2b1fdacac693f0dceeb733a08767b5d904fcac3d3eaf456158561b9dc561586e3f0fc2b0bcde3f0ac2f3380e8fcac5d1f9593a2b09903a3f2b1747e564e8bcdeaf1f87e1585e6f1f856178fc2640e8acfc5d159f93a3f2b09903a3f2b1747e564e8bcdeaf1b9dd6e2b0ec5606e6b2b0ac373b8fc0bcd23f9593a2b0bcde7b1acac5d3d9593a2b0bcd203a692b174f6564e8ac2640e9a4ac5d3d9593a2f37abc561b8fc0bcd27e1585e6f3580e9a4fc5d3d9f93a2b0bcf6ce03a6b2b174cef603a3f2b1753a6b2b09903a6b2b1747e561f9582ca640e8fcac5d4e8bcdeaf1f8179a4fc3f0bcde3f09903a693f174f67e4e8fc2f349f84c81d349f8ba2b3f0acfc16532074567e2ea75442f37abc6e775b8fcac3b3d8ac0dc7e05e671fcac9d1585e6f3e8d6562e9f4ac9d1585e6701d33958ba7d2b27456132074ce562e9f4ac9d179bd5e2b0dcee7f2b0ac371f81799c074ce7e2e9f4fc9d1585e6f3e9f856179ed9c074f6ce03a5d3f9593a2b0591320747e56132074ba7f2b2745e6f578fc0bc7e132074ce7e2e9f4fc9d1f85e6f3e9f87e178fc1644c81d159f84c81d2e9f4fc9d510bcdeaf1b9dd6e3f2b0ec8220856179bc821585e6901d20958ba412b2745613207482562e904ac9d179bd5e0dc8205e67410ac2f379ac074ce822e9ed049d1585e7d6701d35958ba677d01d20958ba9d359584c81d35958ba6b2b1f504ac9903a412b1753a2f37abc561b9dc8205e6901d33a08ba7b4127456179bcf6821585e7b6901d3db480e974fe564e8ac1644c81d349584c81d2e9fcac9d179bd5e2b0dcd603a413f174827e4e82f3fb380e9a4fc5d33bf80e904fc5d4e8fc2f379edac074f6d603a5d3e9f93a3f0bcf6ce132074fed6562e9adfcac9d510bcdeaf1f84c81d209f8ba413f274179a4fc2640e9a4fc5d349f8fa827e4c81d209f8ba9d1f85e6f1f82c89903a693f09903a5d3e9f93a3f0bd446f578dceeb7208821585e6f20856179a42640e8ad045d15a093a2b05913207482562e904ac9d179bd5e2b0dc8205e67411042f379ac2640e99d045d3da093a410bcce0b22640e99d045d1580c8593ea093207456822ea75442f37abc82561b9dc8205e6909903a6741174f6824e9042f379ed04410bcf6d2132074f6d2132074ba7b41275442f37abc82561b9ac2640e8fd045d1fa093a0bcce0b22640e99d045d1f80c8593fa09320747e822ea7482179bcf6d6132074f6d6132074ba7b412748217a88deaf1f82c89903a413f174827e4e8fc2f511bd44af1b9dd6e3b3daec1e8fcac2b0ecd65635958561b9acfcac775b8fcac3b3d8ac0dcd6561586e773f958561b8fc0bcce7e1585e6f3e9f856179ed9c0747e562e8fcac9d1f9584c81d1f958ba3f2b2745e6f578fc0bcce7e1f85e6f3e9f87e178acfc2640e8acfc5d159f93aa2179bd5e373badc7e561d904ac2b0dcd6561586e772081799d042b0bcde7b410ac2f3db480e904ac5d209593a692b09903a412b17482564e8bcdeaf1586e7f6b2b104fc2b0bca2d27e379a4fc2640e904fc5d209f93a3f0bd446f578dceeb720958561b9ad04ac412b0dcee4102f33a0882179bcf6822085e7b6909903a2b4117456824ea885e6f57904ac371fa0856179459d046f3db584c81d1fa08ba3f412748217a88deaf570dceeb71d9ed762b0f4fa3f2b0ac3b1581b9acac2b0dcee7f2b0ac371f8179a4fc2b0bcde7b3f0ac2f33bd80e8fcac5d1f9593a3f2b09903a3f2b1747e564e8bcdeaf1f8179a4fc3f0bcde7b3f0fc2f159f84c81d159f8ba2b3f275442f37abc6e775b8fcac3b3d9fcac7f2b0ac373b9fcfcacb71f95876412b0ac372081799d042b0bcde7b410ac2f33be80e904ac5d209593a6b2b09903a412b17482564e8bcdeaf1586e773f958561b9adfcac413f0ac2f349f84c81d209f8ba413f2747e179bca2fa7e511bd5e373badc82561586e4102f33a0882179bcf6822085e2b0190b22640e8ad045d15a093aa2179bd5e412b0dcee7f412b104ac371fa0856178fc0642c89903a3f411747e824e9042f37945ed04a237abd5c373badc767b5d8ac3d209f958fabd1f9fd7f00 (by decide +kernel)
def sp72_8 : Node := ⟨0,0xe5454540,0x1050540,0,0x4,0x4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_8 : Done 2 5 7 sp72_8 := certify (s := sp72_8) plain 0x8ac0d43a8b50761ec5d83d1581a8ac2c41a9d45a8bb07a7d1581a875158560e2b106a1d56a1ec1e8ac0d4561620d4ea2b0ac1c5620d456158189c4560623f1b4ac6d409595a0c4e2b1299f86a755a8ac0d456159622b0d4ea2b0ac2b1c5622b0d45615856189c456158623f14cac6d299595a2b0c4e2b12ba99f9586a755a8f4fabd07e2b0350ea2d41d8ac2c41a87516a0ecf62ec1e8ac0d4d65606a7516a0ecd65606a6d6b2b1d47e5a83b3d8bb07a7d1581a875158560e2b106a1d56a2b0b106a1d4560e22b0310e2b106a3f1d56a7b07a2b035359581a9d4561585638ac41a9acac2b03136b5958e2b1299f86a755a9acac0d4dad6563a9acac2b031158e2b106a6d6b572b1d56a7b1581a9b4fcac7515856158e2b11586a533f2b1d56a6b2b03535ab958ea6b2b0ac0c45638ac4561a8fd5cac755a9ec7a7d5e8ac3f3f8ac0d43a8b50761ec561620d43a8b50761ed760f45606a2b0b106a7516a2b0b106a2b0ac0c4e22c41a9d47e5aaec1e9f45606a1d4fe5606a1d56a0ec3d9fcac0d43aa05fcac3f1d56a0ec3daec1e8ac0d456159620d4ea7f2b035158560627140bf95962533f0d4eab53f9581a8ac2b031388acb106a7540bfab9596abb1581a8ac2b2c4561a9d5027e565a9fcac0d456158189c456588ac353a9fd5cacb55d8f4fabd1587e2b0350ea2d41d8ac2c41a8751f96a0ecf62b0b106a1d47e5a83b158388b106a571d4ae5a99d5c3b3daec1e8ac0d4d65606a751f96a0ecd65606a6d6b2b1d47e5a83b3d8ac2c41a9acac2c41a9d47e5a83b359585883536b5ab958ea572d4ceae1d9ed762b0f4fa2b0350ea7f2b0351f8eab50762b0acb106a3f1d4560e2817f2b2c41a8fc755a83b3d9fcac0d47e3aa05fd5cacb50762b071159620d4ae3aa05fd5cacb53dab8767b5d8ac3d1581a9b4fcac75409f9596a0ecd65606a6b572b1d4d6563fab959620d47eae563aad4561d9ecfe5606a6b2b0acb106a753fab9596a2b0ecd656159620d4d6ae563a9fd5cacb515ab8767b5d95cac3d3eaf45606a1d47e5a8ac3b158588351f8ea3f2d4ae561d9ec561620d47e3a8fcb52b958762b0711620d4ae3a95cb5158188711620d4ae3a95cb51d9ed760f45606a6d3f2b1d47e5a8ac3b359581a9ad5cac751f96a572b0ecf62b0b106a6b2b0b106a751f96a572b0ecd6561620d4d6ae563a95cb5158188ac711620d4d6ae563a95cb51d9ed762b0f4fa2b0351f8ea813f2b2d4561d8ac2b2c41a8fc75158389fd5cacb106a3f1d56a572b0ecf67f2b0351f8ea7f572b2d4ae561d8ac1c456588352b8ea7f572b2d4560621c456588352b8ea7f572b2d4767b5d8ac3d2b958fabd1f9fd7f00 (by decide +kernel)
def sp72_9 : Node := ⟨8,0xe8000000,0x0,24,0x7fffffe,0x7fffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_9 : Done 2 5 7 sp72_9 := certify (s := sp72_9) (push p72_7 plain) 0x8004060746240c32a5000000446218000846225188c342340000011188646d16391b1e463520000001000088c43000128c45221168c468000001000088843056001580010560008158005600046625080c141c8d8f22c290000001110860ac0025108d0ac002b00040ac002b001f5a54c0008108b0c458e46c7800a6000815800a6002985d83d0fa532f41f94c2ec1e94c2ec1e9f4a65e83f3f94c5307b5d83d298fa5314c1ed760f4a63eaf41f94c5314c0ecf6bb07a55531f4aaa65e9554c3f3fafe0008108b0c8846856002980020560040b695800560ee2dc1d87b1760f4561760f4fa2b07b07a2b1f57a0fc561581b9dc5b83b1581b9b4ac0dcee2dc1d9ec5d83d369585b83b369585b83b3d8bb07a7d369597a0fcfe2b0771581b8775b83b0f62b0370ee812b0370eeb70761ed760f502563e8ac1dd02560eeb70761ed02560ee812b0775b83b0f6bb07a812b1f57a0fc561581b9dc5606e6702d298da532b4a61b9dd6e0ec5606e6d2b0373b9a40b4d2369a4ad06e7b6702d368da69532b4a61b9dd6e0ecf62b0373381699c6d3395a0dcee812b0373db38169f54c6d3ea995a530dceeb70766902d2a8da552b41b9f59c0b4da3699d54ad06e773db48169ed546d3daa95a0dcf6ce1520b4f6da369f5a54cad34a986e775b99d543b3daec1e9b4ac2b03736958a61b9dd6e0ecda56369581b9b4ac530dceeb70767b1581b9b4ac0dcee812b03740b6958a61b9dd6e0ecda5606e6d2b0373ba05b4ac0dd02da5634a986e775b99d543b3daec1e9f4561581b9dd025640958a61b9dd6e0ec5606e6d2b0373ba04ac0dd02da562986e775b83b3da04ac812b0373ba04ac812b14c373badc1da04ac0dd02da5606e77409581b9b604ac7d530dceeb73daa8767b5d83d299581d9b4ac6d2b03736a9958eeb7158767b40958da5606e7740a99596e2b0ed02da5636c095902da5634a986e775b99d543b3daecaaa6561e9f57a2b0ac2b0dcee2b0ac371585482d298da532b4a6561520b4a63694cad1b9dd6e2b0ec5606e6d2b0ac373b8ac2a4169b4ac6d409595a2b0dcda561520b4d2a6369a54cad29958348a905a69531b4d2a6568dceeb729958767b1581b8ac2a4169b4ac6d409595a2b0dcee812b0ac37158348a905a7d531b4faa65694cac1a45482d3ea98da7d532b46e775b94cac3b1585482d2a8da552b41b9b4ac2a41699d546d33aa95a2b0dcee2b0691520b4f6aa369ed54ad1586e2b0290d22a4169edb40b4da678102d2aa98daad29958148691520b4d2a61520b4da69531f5554ca905a55531b55a373badc560d22a4169546d2a95a2b0dc560521a45482d33aa8da67552b4aa561b9dc560521a45482d3daa8da7b552b4aa561b8ac294148691520b4f6da1520b4da530290d281552a41694d546d568ac194528290d22a41694c0a4d2aaa6348a905a6d298148693eaaa99520b4aaa636ab46e775b8ecf6bb07a532b0ac3b36958da561586e6d532b1dd6e532b0ecf62b03736958561b9dd02561586e532b0a905a532b1b456a65694cac2a41694cac6d15a995a373badca6561d954ac2b0dcda561586e77369585482d2a958da2b552b4561ba05b4ac6d532b0a905a55532b1b4aaa6568dceeb72a958561b9b554ac552b0dcee2b0290d22a416954ac6d15aa95a552b0dca6560521a45482d29aa958da53552b55c373badc767b5d8ac3d3e94cac2b0ec5606e6d2b0ac373ba04ac2b0dca6561520b456a63694cacad299585482d15a98da532b2b46e775b94cac3b3da04ac812b0ac373ba054cacb72995876552b0ac37369585482d15aa8da552b2b4561b9dd02561586e6d812b14cac1a47e5482d2aa98da55532b2b46e775b954ac2b0dc560521a45482d15aa8da552b2b4aa561b9dd02aa562a9586e532b0290d2412a41694d546d29aa9595aae1b9dd6e3b3daec561e9554cac7d5e8fcfebf80020422c3116391b1e459022c90a1165800000846230004622000000088c6a2015000ac00102b0034d16182b000fc00102b001fdacac0001e08108b0c458822c51a630d365a2c70008dc4e16d365b0d1683218f231a9034d96c345a0c865c00181cd0900000018000846235188e46c7916148116580000064621c0008462380005400188c6a1d1b4190c78869481965883219746d0643308da2d0643 (by decide +kernel)
def sp72_10 : Node := ⟨9,0xe0000000,0x0,28,0x1ffffffe,0xd0d000c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_10 : Done 2 5 7 sp72_10 := certify (s := sp72_10) (push p72_9 (push p72_8 plain)) 0x800203101213208a980002040506074624000000200021188a46c6236351b1c898f350a90123425000000446214000846229188c342351b1c898f211a900000011188500029188d46c72263c832a40505400000200021188a46231188d000000246e26d31c898f231a900000008000846229188c42234000000918880ac002b00020ac00102b000ac0008d30c8d8a44c61a639131e000001231140006800158001056001f8001056003db3800103051a639131e699034c91a658d32e00040a0c0e684800000040004231148d8d46c72263c00000200021188a46c6a3639131e2024000002800108c452311a8d8e44c79065480a80000048c43000108c452311a00000048c4323639131e000003000108c452311a46351c898f100000009188600021188a462342b000ac00091886462202b000fc00082b0015d9c0008191b141c898f0014c0009188614c00203f0014c0008530014c2ec1e94c7d2997a0fca61760f4a61760f4fa532f41f9fca62983daec1e94c7d298a60f6bb07a531f57a0fca6298a60767b5d83d2ba98fa57532f4aea61f9fd7f000410148c4685600298001118d43118d4407e0040b69f80010ae56002bbdb3800103102da7e0001a87516a0ec3d8bb07a670353381a9d45a8bb07a7d3d81a8753d81a8755a87b07a7b670353db381a9d4cef606a533f1d56a533f0b106a533f1d4a67e5a8f4fabd07e670350ea2d41d99c2c41a8753396a0ecf62ec1e99c0d4ce06a751f96a0ecce1620d4d6ce06a753396a0ecf62ec1e9f4f6ce06a1d4cef606a3f1d56a7b670b106a6b1d4cef633bd838ac41a9ec755a9ec1e9ed9c0d4a67e3a94cfcb53db3858835369f8ea533f14cfc1c5620d4a67e3aad4f6533f14cfc2c41a94cfc75299f96a7b1e9f57a0fcfe7b0350ea2d41d87b3d8588350ea672d41d87b5d83d3db381a9ed9c0d4ea3f2d4f6ce1620d4f6ce1620d4ea672d5760f4fa7b0350ea813f2d41d87b3d8588353d8ea813f2d41d87b5d83d33bd81a94cfc75299f96a677b0b106a533f0b106a75409f96abb299f8a67e1620d4a67e3a94cfcb55d8f4fabd07e7b670350ea3f2d41d9ed9c2c41a9ac753396a0ecf67b670b106a7b1d4ce5a83b3db38388b106a7b571d4ceae5a99d5c3b3daec1e9ed9c0d4a67e3a8fcb50767b670b106a6d3f1d4ce5a83b3d9ed9c2c41a9ed9c2c41a9d4ce5a83b3db38388b106a816d3f1d4ceae5a99d5c3b3daec1e9f4cef606a3f1d4a67e5a83b33bd8588353d8ea677b19dec1c5620d4f63aad41d9eccef61620d4f63aa04fcb5076677b0711620d4f6ae3a9b604fcb53dab8767b5d83d299f81d94cfc2c41a94cfc75299f96a3f0ecf6533f0b106a533f1d4a67e5a8fc3b299f8388acb106a57533f1d4aea67e5a99d5c3b3daecaea67e1e9f57a533f0b106a3f1d47e5a8fc3b299f8388b106a6d3f1d4da7e5a94cfc3b3d94cfc1c458835409f8ea813f2d4a67e1d94cfc0c4388b106a7b571d4ceae5a8fc1b4568310e22c41a9ed5c7533ab96a3b3daec1e94cfc3f0eca67e1620d4a67e3a9b4fcb5299f8767b299f858835299f8ea533f2d4a67e1d94cfc1c4588352ba99f8ea67572d4a67e0622b1c4588352ba99f8ea67572d4767b5d8fc3d3e94cfc3f0eca67e1620d4a67e3a94cfcb5299f8767b299f858835409f8ea533f2d4a67e1d94cfc1c456588353dab8ea57533f2d4a67e0621c4ae588353dab8ea57533f2d4767b5d8fc3d2ba99f8fabd1f9fd7f000401f0c10141c898f10121634cba36611b3400f36 (by decide +kernel)
def sp72_11 : Node := ⟨0,0xd5545410,0x1141410,0,0x0,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_11 : Done 2 5 7 sp72_11 := certify (s := sp72_11) plain 0x81c4588350ea2d41c8791720f4d20e22c41a9a40c4388b106a7516a0e4d20e22c41a9a40c4d215a0c4e22c41a9d45a8393c8b907a7d3e8388b106a1d4fa0621c4588350eab50721e4fa0e22c41a8753e8188713f902fa568310e2b106a1d56a0e43cae41e9f5a41c458835299f8188711620d4ea533f0310e22c41a94cfc1c47e5894cfc353aad41c9f5a41c4588353eb48189ac6d691b4dad63ea9b48daad062711620d4ea7d69031208e23f2c41a94cfc0c4da7e369f8169a54cfc6d56831388fcb1299f86a755a8393c9a5f41c4825883534be8188713e9620d4ea697d0310e2697f205f469537d1b55a0c438ac41a94cfc0c47e38a04fc813f02d369f54cfcad0623f1c562533f0d4eab5072554110471209620d4aa820626d411b5040b4daaa8236ab4189c4aa82589a4353a955040c48238a0504814102d36a055504ad06255411c562690d47e05a69533f1b4faa67e56831369f8169b4fc0b4da7d6d3f02d3eb69f8aaa6169b55a690c4e2813f02d40b49f8169b5027e05a69813f1554c2d36ab4d218a05b4fc0b502da7e05a6d36c09f816a05b4fc55530b4daad570c4e2b12ba99f86a755a95d5504393cae4a67e0621c458835299f8388b1299f86a75299f8388fcb1299f86a533f0fcb1299f86a755a8fc392aa0882388b12086a533f031369f8da7e1f85a55533f1b55a0c4e22c4a67e299f8189c46a75299f818904711f962533f0b11a94cfc533f031388fcb12ba99f86a755a954fc393c955041c4825890435299f8188fc712aa0962533f0711a9d4a67e0621c5027e409f87e169b4faa67e568310e2b1299f8a67e062b11a94cfc3f1c4a67e0623f1c56257533f0d4eab52a9f8725541104b12086a554115504410c4e255412c4aa821a9d4aa82208e25541104312aa08e2b12aa086a533f14cfc31369f8169554cfc6d2aa99f95aae189c5027e05a55533f1b4aaa67e56ab862ae38ac4aea67e1a9d56a5755411055d54fcb51c9e5723d3eaf41f9a41c4588350ea2d41c8791720f4d20e22c41a9a40c4388b106a7516a0e4d20e22c41a9a40c4dad6d2388b106a7516a0e4f22e47e1e9f4fad20e22c41a875299f8188711620d43aad41c87934be838904b106a1d4d2fa0621c4d2fe40be836ab418871588350eab50721e5723f0f4fad20e22c41a94cfc1c4588353a94cfc1c47e58835299f87e5894cfc353aad41c9f5a4411c458835299fb48a67ed2062711623f0d4ea533f69104711f9623f0d4d2aea67e3aad47e1c9e4aa820e2412c41a94cfc0c47e3895504b11f86a75299f818871409f8d2a67e369f54cfcad0621c5623f0d4a67e1f8e2533f0311f8e2b1299f86a755a8fc392aa08825883535aaa08aa82589a4353a95504411c4aa8206255411c562690d4d2aea67e3aad4aa821c9e572533f0711622b0d4a67e162533f0d4ea533f0fcb1299f86a533f1d56a3f0e4aa82162410d4d2aea67e3a9a55d4cfcb52a9f872792aa08825890435299f87e3895504b1299f86a75299f83894cfc0c438ac4a67e1a95d4cfc755a954fc392ba0aa9f8f2b91e9f57a3f0fcfe7d0711620d43a8b50721e45c83d3eb48388b106a533f0310e22c41a9d45a8393eb48388b106a7d69031358dad2368ad062711620d4ea2d41c9e45c8fc3d3e9f41c4588350ea7d0310e22c41a8755a8390f27d071209620d43a9f40c438a05fdf41c5620d43aad41c8795c8fc3d34be8388b106a533f0711620d4ea533f0711f9620d4a67e1f962533f0d4eab50725541104711620d4a67e0626d3f1f54cfcad062711623f0d4ea533f031208e23f2c47e1a94cfc533f031388fcb1299f86a755a8fc393c9a5f41c48258835299fbe87e389f4b11f86a75299fbe83894cfdf40c438ac47e1a9f55d4cfc755a8fc392aa0882588352aa08aa82062712aa0962690d4ea5541104713fabaaa0962690d4faaea67e3aad4aa821c9e572533f0711622b0d4a67e162533f0d4ea533f0fcb1299f86a533f1d56a3f0e4aa82162410d4a67e299f8189c45894cfc353a94cfc411c47e5894cfc352ba99f8eab52a9f872792aa088258904353eaba99f8ea7d57533f2d4aa7e1c95d0554fc795c8f4fabd1f87e7d690711620d43a8b50721e45c83d3eb48388b106a533f0711620d4ea2d41c9f5a4411c458835299fb48a67ed2062711620d4ea2d41c9e4825c8fc3d3e9a5f41c4588350ea533f0711f9620d43aad41c87934be838904b106a1d4a67efa0e2533f7d0310e2b106a1d56a0e4823cae47e1e94cfc1c458835299f8588fc353a94cfc3f2c47e1a94cfc755a8392aa085883534aba99f8ea6957533f2d47e1c9e4aa82209620d4faaea67e3a9f55d4cfcb51f8725741553f1e572533f0b11586a533f1d4a67e5a8fc3920aa9f8f241553f2e47a7d5e94cfc0c4388b106a1d45a8390f2412e41e94cfc1c458835299f8588353a8b507255410b106a6957533f1d47e5a8393c904b91f87a7d299f8388b106a1d4a67e1f9620d43aad41c904792aa0882588350ea7d57533f2d41c904795c8fc3d299f858835299f8ea533f2d41c90554fc7920aa9f972553f0f4fabd1f9fd7f00 (by decide +kernel)
def sp72_12 : Node := ⟨0,0xd5545440,0x1141440,0,0x14,0x14⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_12 : Done 2 5 7 sp72_12 := certify (s := sp72_12) plain 0x22b0711620d43a8b50721e45c83d158388b106a2b0310e22c41a9d45a839158188711620d4ce15a0c4dad656062711620d4ea2d41c9e45c99c3d3e8ac1c4588350ea2b0310e22b2c41a8755a8390f22b0310e22b2c41a8753d836a04acad0621c502fe560621c5620d43aad41c8795c9ec3d158388b106a2b031158e22c41a9d4560621c456588351f87e05a6d1f81694cac6d56831158e22b2c4a67e1a9d56a0e4560622b1c4588351f8169b4ac6d1585482d36958daad0626d6b2b031388b106a751f8169a40b4da7b02d15856548ac2d36ab4188ac71159620d47e05a693f02d368fc2b2a41694cac2b2a456169b55a0c4da7e05a6b6d2b1b4da7e1f9520b4d6da5636ab4189c4d6565894cfc353aad4ce1c9e4560621c456588351f81699c0b4da7d02d15856158d2a91585a6d56831158e22b2c41a9d47e05a2b0a905a6d409595a0c438a05fcac0c438ac41a8fc0b47e1520b4da7d3f02d29958a656158d2a91585a6d56831158e2813f02d1f856348a905a6d3fc09595a0c4fe5638ac4a67e1a9d56a670e482208169b48205a552b1b55a0c456388acb106a4102d33a08169b48220834aa4169b4ac2b02936aa958d2a91585a6d5683136a08169adb4ac6d36a08820521a5520b4d6da5636ab4189c4d6565899c353a9040b4821520b4da7b4102d158560526940aa959522b0b4daad0622b1c5028205a411040a4d22a4169b4ff0256568313f958e2b13486a3f0a905a693f0a905a6d1f834a05f4fca905a532b14cac0a4d2532b0293695a04a5052695494cac2d36ab4189b4fc2a4169b4fc3f2a4169b47e0521a502fada7e5482d40b5b6958daad33862711f8348a905a3f02936b49f8d23f2a4169b5027e0d3025482d3fb6c0958daad338623f0290d23f2a416a05fdadb4ac6d3fb6b5c09595aae189c56257533f0d4eab52baaa0872795c8ac1c4588ac35158188ac711622b0ac711a9d4560621c456588ac2b2c46a3f14cac6d299595a0c456388acb1299f95856188ac711f95962353aad4561c8ac0c456388b11586a3f02d36958da2b0aca91585a532b1b55a0c4dad656062711622b0ac3136b5958e2353a8fc0b4561522b0b4da2b0aca91585a532b1b55a0c456388acb115856188acb11a94cfc533f0ac2d3694cfc2b0b4a65636ab456189b4fc0b4d6da563694cfc3f2a47e169554cac6d568ac313895cacb1299f87ea656568ac31299f8a67e1fa9958daad570c4e2572b2c46a755a8ac2b1c4561a8ac2b0c4dad6563895cac353a8ac2b0c456388ac351f8a6563694cacad158626d6b572b1c4a67eae561a9d56a393c8ac0c4388acb11586a3f02d158548ac2d368ac2b069548ac2d29958daad0622b1c456588ac2b0c456388d4ea3f02d158548ac2d36a04acad0621c502fe560621c5622b0ac3140bf9596235299f8a67e1585a6d299f8561694cac6d568ac31158e2813f02d299f87e548fc2d369fe04acad15862572b1c562533f0fd4cacad158623f2b1c4a67e409fa99595aae18ab8e2b11a9d56a2b0acb11586a2b0ac31159622b0d4ea2b0ac3140bf95962572b0d47e29958da532b2b45618a05fd5cacb1299fab9586a755a8e4822a958da552b2b4188ac71159622b0d4aa822aa0856169b4aa821585a552b1b55a2b0c4da8205a6b6d2b1b4da82208148fc69549042d29aa958daad15862712b9596241154ac6d2a9595a2b0c4dad6ae56388d4ea5541155042b0b4da55410ac2d2a958daad158622b1c5028205a411040a4d23f2a482169b4ff0256568ac312b958e2b1208aa5636954acad15862817f572b2c46a3f0a905a55533f0fc2d369554cfc3f0b4aaa65636ab456189b4fc3f2a4169b4fc3f2a4da7e169b4a67e1f8d27d55533f2a4a67e169554cac6d56ab862711f8348fca905a69533f0fca9299f85a6d299f87e34c0952813f0b4aaa65636ab55c31571c562533f154fd4cacad570c55c71572c46a755a95504ac2b0c45638904acb11586a554110554acad1586255411550441552b1b55aae189c4ae5658955055cac353a9550441552b2b45618904ac712aa090282aa5656ab862ae38ac4aa82ae561a955045341552b2b55c31571c55cb1570d4eab51c9e5723d3eaf41f8ac1c4588350ea2d41c8791720f4560e22c41a8ac0c456388b106a7516a0e4560622b1c45883536b5958588353a8b507279172670f4fa2b0711620d43a8ac0c4388acb106a1d56a0e43c8ac0c4388acb106a1d47e05a1b50256568310e2817f2b0310e2b106a1d56a0e43cae4f61e8ac1c458835158188ac711620d4ea2b0310e22b2c41a8fc532b1b4a65656831158e22b2c4a67e1a9d56a0e4560622b1c45883536b5958588ac353a8fc0b4d256368ac2b2a41694cac6d56831158e22b2c4561a9b5acac0c4dad656389acacb1299f86a755a99c393c8ac0c4388acb106a3f02d33958da2b0ac1a5520b4a65636ab4188ac71159622b0d4ea3f02d1585482d36a04acad0621c502fe560621c5622b0d4a67e299f8169b4a67e05a532b1b55a0c45638a04fc0b4d2a67e05a6d3fc09595a0c4ae5638ac4a67e1a9d56a670e4822a958da552b2b4188ac71159620d4dad6560626d6b2b1c4d6565899c353a95504554102d36955040b4aa5636ab4188ac7140a081699d55040b4da7f812b2b41895cac71589a43534a99f8d6da56369ad554cacad15862576d6b2b1c502fedad6ae565894cfc353aad4aa821c9e5722b0711622b0d4560622b1c4589acac353a8ac0c4388acb115856588d4a67e56158e22b2c4aea67e561a9d56a2b0e4560622b1c4588ac3536b595856589acac353a8fc0b4a6563694cacad0622b1c456588ac2b0c456588d4a67e56158626d6b2b1c4ae565894cfd5cac353aad4d6561586a6b572b1d456158622b1c4561a8fd5cac755a8e4f22b0310e22b2c4561a8fc0b4a6563694cacad0622b1c456588ac2b0c456388d4ea3f02d29958da532b2b41887140bf958188ac71588ac2b0c4feae56588d4a67e56158622b1c4a67e1fa9958da3f532b2b45618ab8e2b1299fab9586a755a8ac2b2c4561a8ac2b0c456588ac353a8ac2b0c4feae565895cac351fab958eab51c95504ac2b1c456588ac352aa095856189b5acac712b9596241572b0d4ea55412b0ac31158e2554110554ac6d20aa9595a2b0c55c71589055cac3529a09fab958eab52aa0ab95872795c8f4fabd3387e7f158388b106a1d45a8390f22e41e8ac1c458835158188ac711620d4ea2d41c8ac0c456388b106a3f02d36958da2b4189b5acac0c4e22c41a9d45a8393c8b93387a7d158388b106a1d4560621c456588350eab50721e4560621c456588350ea817f2b07140bf959620d43aad41c8795c9ec3d158388b106a2b031158e22c41a9d4560621c456588351f8a6563694cacad0622b1c4565894cfc353aad41c8ac0c456388b106a3f02d36958da2b0aca905a532b1b55a0c4dad656062711622b0d4ea3f02d1585482d369ecacad0622b1c456588ac35299f8a67e05a6d299f81694cac6d56831369f8169adb4ac6d3ea99f8169554cac6d568313895cacb1299f86a755a99c393c8ac0c4388acb106a3f02d1585482d369f4acad0622b1c456588ac353aa05fcac1c502fe56588ac3540bf958188ac712bc0bf95962533f0d4eab53387241154ac6d2a9595a0c456388acb106a5541155040b4da554102d2a958daad0626d4102d35b6958da7b554102d29aa958daad062712b95962670d4ea817f2b031158e257817f2b2c4d21a9f54cfc7f55532b1b4ff0256568ac3140bfb6b5ab958e2817f572b2c4a67e1a9d56a55410e4f2b9158388b11586a2b031158e22c456158e2353a8ac0c4388acb13f9586a533f2b0ac711596257533f2b0d4eab5158722b031158e22c4561a8fc0b4a6563694cacad0626d6b2b031388acb115856189ad5cac711a9d47e05a532b1b4a65656831158e22b2c456158622b2c46a533f2b0ac31299f87ea656368fd4cacad15862712b95962533f572b0d4eab515856388ac3515856189ad5cac712b9586a7515856188ac711586a3f572b1d56a393c8ac0c4388acb11586a3f02d29958da532b2b4188ac71159622b0ac31158e2353aa05fcac1c502fe56589fcac35299f95856188ac7140bfab95962533f572b0d4eab53f958561a8ac2b0c456588ac353a9fd5cacb51c95504ac2b1c456588ac352aa095856189550441552b1b482aa56568ac313895cacb120ab9586a752aa095856188ac7140bfab9596241572b0d4a6827eae563aad4aa82ae561c9e5723d3eaf4f61f8ac1c4588350ea2d41c8791720f4560e22c41a8ac0c456388b106a7516a0e4560622b1c45883536b5958588353a8b507279172670f4fa2b0711620d43a8ac0c4388acb106a1d56a0e43c8ac0c4388acb106a1d502fe560e2817f2b2c41a8755a8390f2b93d87a2b0711620d4560622b1c4588ac353a8ac0c4388acb11586a533f2b0ac7115962533f0d4eab50722b031158e22c41a9b5acac2b2c4561a9d47e05a532b1b4a65656831158e22b2c4561a94cfcac0c4dad6563895cacb1299f86a755a99c393c8ac0c4388acb106a3f02d29958da532b2b4188ac71159622b0d4ea817f2b07140bf959622b0d4a67e560622b1c502feae565894cfc353aad4ce1c95504ac2b1c456588352aa0958189b5acac712b95962670d4ea55412b031158e2817f572b2c4d21a94d04fd5cac755a95504393cae4560e22c4561a95d4cfcac752ba99f9596a2b0e4aa82ae563c955055cacb91e9f57a2b0711620d43a8b50721e45c83d158388b106a2b031158e22c41a9d45a839158188ac711620d4dad6561620d4ea3f2d41c9e4825c95cac3d3e8ac1c4588350ea2b0310e22b2c41a8755a8390f22b0310e22b2c41a87540bf95838a05fcacb106a3f1d56a0e4823cae4ae561e8ac1c4588352ba99f958ea57533f2b2d41c955055cac792aa0ab959723f572b0f4fabd1f9fd7f00 (by decide +kernel)
def sp72_13 : Node := ⟨3,0xd5544000,0x1140000,0,0x1554,0x1554⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_13 : Done 2 5 7 sp72_13 := certify (s := sp72_13) (push p72_12 (push p72_11 plain)) 0x8ac008c6a20410014d04000853410002c41a87516a0e43c8b907a690b106a690711620d4ea2d41c9a42c41a9a469031388b106a7516a0e4f22e41e9f4fa1620d43a9f41c4588350eab50721e4fa3e9620d43a9f41c4fa0621c5620d43aad41c8795c83d3eb4858835298188711620d4ea530310e22c41a94c0c4388b12986a755a8393eb48588353eb48fad2062711620d4ea7d691a4711620d482a60626b530313894cb135a986a755a8393c9a5f47d2c41a9a5f41c4d2fa588353a9a5f41c4d2fa0621c5620d482a60621c4fea6062531c5627f530d4eab5072554115504b106a5541155040c4e255412c41a9d4aa822aa08e255410312aa08e2b106a534103136a08da8205a5553411b55a0c4e281411b5040b4da8153412b418a05b5046d8141205b50455530b4daad570c4e2b12ba986a755a95d5504393cae4a6820e22c41a9054c1c4589054c353a9054c1c4589054c3520a983894cb120a98a63894cb11a9d56a0e4aa821620d4a68229a08189c45894d04353a94d0455411c4a65894d043520a9882a606271299625741530d4eab529872792aa08aa825883529a083895504b129a086a7529a083894d040c438ac4a6821a9054c531c482a6062531c5625741530d4eab52987257554115d550455410d4ea57554115504352ba0a98eab52baaa9a0872795c8f4fabd07e690b106a1d45a8390f22e41e9a42c41a9a41c4588353a8b5072690b106a6b690b106a7516a0e4f2412e41e9f4fad21620d43a94c0c4388b106a1d56a0e43c9a5f47d2c41a87534be8389a5f40c438ac41a8755a839208f2b907a7d690b106a6b530b106a7520a98388b106a7f6b531d56a0e4fad21620d4d6a6d21620d4ea53691a471299620d4fed6a63aad41c9e4aa822aa09620d4a6820e255412c41a9d4a6820e253410310e2b106a415314c7120a981894c715895d4c353aad41c95d5504575541104353a95d5504410d4ae82a63aad4aa821c9e57253410b106a41530b120a986a7520a9856589054c352ba0a98eab507255410ac352ba0a98ea5741532d4a61c9e4aa821586a5741531d4ae82a65a94c392aa9a08f2b91e9f57a410fcfe7d0b106a1d45a8390f22e41e9f5a42c41a94c0c4388b106a7516a0e4fad21620d4fad23eb48189c4588353a8b507279209720f4fa7d0b106a1d4fa0e22c41a8755a8390f27d1f4b106a1d4fa0e2817f7d2c41a8755a839208f2b907a697d0b106a41530711620d4ea41530711620d4d6fea63aad41c955042c41a94d045341031388b106a7529a08aa823894cb106a41531054c0c4e2532c4aea61a9d56a0e4f2697d1f4b106a6b537d1a5f4b106a7529be8389fd4df41c5620d4d6fea63aad41c95d5504575541104353a95d5504410d4ae82a63aad4aa821c9e57253410b106a41530b120a986a7520a9856589054c352ba0a98eab507255410ac352ba0a98ea5741532d4a61c9e4aa821586a5741531d4ae82a65a94c392aa9a08f2b91e9f57a410fcfad21620d43a8b50721e4825c83d3eb485883535a98588353a8b50727d690b106a6b53690b106a7516a0e4f2412e4821e9f4d2fa1620d43a9054c1c4588350eab5072411e4d2fa3e9620d43a94df41c4fea6fa0e2b106a1d56a0e4823cae4821e94d042c41a9054c2c41a9d482a6159620d4ae82a63aad41c955040d4ae82a63a95d054cb520872792aa081a95d054c752ba0a996a410e4aaa6823cae4a6821e9f57a53410711620d43a8b5072411e4825c83d29a085883520a98588353a8b507255410352ba0a98ea2d41c9e4825c9043d3e94d042c41a87520a9856588350eab5072411e4aa8206a1d4ae82a65a839208f2b92087a53411f57a3f3fafe0010d30c1003a8b50721e45c83d01a9b4fc7516a0e4d606a536b1d45a8393c8b907a7d01a875409f96a0e43c9fc0d43aa04fcb50721e5720f41620d4a67e3a94cfcb50725541035369f8ea533f0b106a533f1d56a0e4f25541035299f8588353aa04fcb50725541155040d4ea55410352ba99f8eab520872795c954fc3d3eaf41f80d43a8b50721e45c83d369f81c9b4fc0e4f22e41e9f41620d43a94cfcb50721e4aa8206a1d5027e5a8390f2b907a553f1f57a0fcfe0350ea2d41c8791720f41620d4a67e3a8b50725541035369f8ea2d41c9e45c83d3ea04fc0e43ca04fc0e43cae41e954fc7d5e83f0588350ea2d41c8791720f4aa7e3e954fcbd2a9f87e7f5fc0007c2003c32368b14698c34d968b (by decide +kernel)
def sp72_14 : Node := ⟨3,0xd5514000,0x1110000,0,0x1550,0x500⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_14 : Done 2 5 7 sp72_14 := certify (s := sp72_14) plain 0x8ac008c6a203f00154fc0010572b0034c30aa7e001581a87516a0e43c8b907a2b035158588353a8b50722b0b106a6b2b0b106a7516a0e4f22e41e9f45606a1d456159620d43aad41c87915856588350ea2b07140bf959620d43aad41c8795c83d1581a8ac2c41a9d456159620d456158e22b2c47e1a9d56a0e4561620d4d656159620d4ea2b0ac71159620d4560626d6b2b1c4d656589b4fc353aad41c9e456159620d456158e22b2c41a9d4560e2817f2b2c41a8ac0c45638a05fcac7f2b1c562813f0d4eab50722b0ac71159620d4560626d6b2b1c4d656588353a8ac0c45638a05fcac7f2b1c5620d47e36958da812b2b4189b5acac0c4e2817f2b0313fb6b5ab958e2b12b9f86a755a95d54393cae45606a2b0acb11586a7515856588ac3515856388acb11f95856388fcacb11a9d56a0e456159620d4d656159622b0d4ea2b0ac71159622b0d4560626d6b2b1c4ae56588fcac0c4daae7e563895cacb11a9d56a572b0e4f22b0acb106a2b0ac71159622b0d4ea2b0ac7140bf959622b0d4560622b1c502feae56588fcac0c47e5638a04fd5cacb11a9d56a572b0e456158e22b2c41a8ac0c4dad6563895cacb11586a75158188ac7140bfab959622b0d47e2a958da552b2b4189b5ad5cac7140bfab95962553f154fcacad15862ae38ab962353aad4aa56158e2552b2c41a954ac0c4d6aeaa563895cacb12b9586a752a95818954ac713faaab95962572b0d4aa7e2a958da552b2b45618ab8e2ae58ab86a755a8e4f2b91e9f57a0fc5606a1d45a8390f22e41e8ac0d4d65606a7516a0e4d65606a6d6b2b1d45a8393c8b907a7d1581a87515856588350eab50721e456159620d43a8ac1c502fe56588350eab50721e5720f45606a6b2b0353a8ac2b2c41a9acac2b2c47e1a9d56a0e4d65606a6d6b2b1d4d656159620d4dad6ae563aad41c9e456159620d4d656159620d4ea2b0ac7140bf959620d4560622b1c502feae565895cfc353aad41c9acac2b2c41a9b5ad5cac75158188ac7140bfab959620d4dad6ae563aad4aeaa1c9e5722b035369f958ea2b0acb11586a573f2b1d56a2b0e4d65606a6b572b1d4d656159622b0d47eae563aad4ae561c9e456159620d4d656159622b0d4ea2b0ac713fab959622b0d47eae563aad4ae561c9555cac795c8f4fabd1587e7f1581a87516a0e43c8b907a2b035158588353a8b50722b0b106a6b2b0b106a7516a0e4f22e41e9f45606a1d4fe5606a1d56a0e43c9fcac0d43aa05fcac1d56a0e43cae41e8ac0d456159620d4ea7f2b03515856388acb11f86a755a83915856588353595856588353a8ac2b1c45658835158189b5acac712b95962573f0d4eab5072793f9581a8ac2b1c456588353aa05fd5cacb50722b0ac71159620d4560626d6b2b1c4ae56588353aa05fd5cacb52baa872795c8ac0d456159622b0d4ea813f2b2d4561c8ac2b2c41a9acac2b2c4561a9d456158e22b2c4561a8fd5cac755a95cac393c9fcac0d456158e22b2c4561a9d4feae565a95cac392aab958f2b91e9f57a2b0fc5606a1d45a8390f22e41e8ac0d4d65606a7516a0e4d65606a6d6b2b1d45a8393c8b91587a7d1581a8753f9581a8755a8390f27f2b0350ea817f572b2d41c8795c8ac3d1581a9b4fcac75409f9596a0e4d65606a6b572b1d4d656159620d47eae563aad4561c9e4fe5606a6b2b0acb106a753fab9596a2b0e4aaae563cae4ae561e9f57a2b0350ea2d41c8791720f45606a6d3f2b1d45a839359581a9ad5cac751f96a0e4f2552e4561e9f45606a1d5027e565a8390f27f2b0350ea7f572b2d41c954795c8ac3d2b958fabd1f9fd7f000c1014 (by decide +kernel)
def sp72_15 : Node := ⟨5,0xd5500000,0x1100000,16,0x5d554,0x1d504⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_15 : Done 2 5 7 sp72_15 := certify (s := sp72_15) (push p72_14 plain) 0x40000040004231148c460560015800123110158007e00041f80020560085b4c307e002a9f80010ae56008586080a0ac0041000246da630d31c858f0014c0021188a1040055001b42e41e9b42e41e9f5020f2810795c83d3681c95d54792baa97257550f4fabd07e6d0b907a6d0b907a7d3681c8792baa9720f4aeaa3eaf41f9fd020f22e41e9b40e4aeaa3c8b907a7d4083c95d54b907a57551f57a0fcda0721e45c83d2baa8fa57552f4aeaa1f9fd7f000810698c00790400816d410000d43a8b50721e45c83d3481a9a42c41a9d45a8393481a9a42c41a9d45a8393c9a4b907a7d3e81a8753e8588350eab50721e4fa06a1d4fa3e838ac41a8755a8393e8f2b907a7d690353eb48588353a9f5a42c41a9f5a41c4589a4353aad41c9f5a40d4fad21620d4ea7d690b106a7d691f5a40c4e22c4d21a9d56a0e4f2697d03534be8d2fa0e2b106a7534be8d2fa0e2b106a697d07134be818871589f4353aad41c955040d4aa822aa08aa823486271588353a95504554115504690c4e2b106a5541155040c4e2554103136a0902aa8256ab86271589a55c353aad4aeaa821c9e57255410b106a554107116255410d4ea554107116255410d4aa820621c4589044102d369040b482152410691522d36ab4188712b962353aad41c955040d4aa8216255410d4ea55410b12aa086a5541155040c4e2572c4aa820626d411b504410b4daaa8236ab4189c4ae588d4eab520872792aa081a9550455410715895504353a9550455410715895504352aa0838955040c4ae38ac4aa82062571c5028240a0882169b502aa8256831571c562353aad4821c95d5504795c8f4fabd07e690350ea2d41c879349720f4d206a690b106a7516a0e4d206a6b690353a8b507279349720f4fa7d690350ea7d690b106a1d56a0e4fa3c9a5f40d43a9a5f4697d071588350eab50727d1e5720f4fad206a7d690b106a753eb48588353eb48388b13486a755a8393eb481a9f5ada40d4ea7d690b106a7d6b6915cb13486a755a8393c955040d4aa822aa0838ac41a9d4aa822aa0838ac41a955041c4aa82062571c56269570d4eab50725755411e57255410352aa085895504353a955042c4aa821a955041c45658955040c4563895cb11a9d56a0e4aeaa823c95d5504b91e9f57a0fcfe7d0350ea2d41c879349720f4fad206a7d690b106a7516a0e4fad206a7d690b106a7516a0e4f2692e41e9f4fa06a1d4fa1620d43aad41c9f4793e81a8753fbe81a8755a8393e8f2b907a697d03534be8588353a9a5f42c41a9a5f41c4589f4353aad41c955040d4aa821620d4ea55410b106a5541155040c4e2572c4d2ae1a9d56a0e4f2697d03534be8d2fa0e2b106a753fb4be81a9a5f41c4fed2aefa589f4353aad41c95d5504795c955040d4aa8216255410d4ea55410b12aa086a5541071159625541031158e2572c46a755a8392baaa08f25755412e47a7d5e83f3eb481a87516a0e4fa3c9a4b907a7d690353eb48588353a8b50727d690353eb5b481a9d45a8393c9a4b907a7d34be81a87534be8588350eab50727d1e4d2fa06a1d4fed2fa06a1d56a0e4fa3cae41e955040d4aa821620d4ea55410b106a55410711596269570d4eab50725755411e4aeaa825c95d55043d3eaf4aa821620d43a8b507281411e4da825c83d2aa081a955042c41a9d45a8392baaa08f26d412e4821e9f4aa8206a1d4aa821620d43aad41ca0504792baaa0972410f4aeaa823eaf47e7f5fc0021a618211b14698c34c72163cd320 (by decide +kernel)
def sp72_16 : Node := ⟨9,0xe0000000,0x0,28,0x1ffffffe,0x1ffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_16 : Done 2 5 7 sp72_16 := certify (s := sp72_16) (push p72_1 (push p72_5 (push p72_6 (push p72_10 plain)))) 0x81f80020310121300040607350a9034250d32c699746c866000081014181ccc4a4000000200021188a46c6236351b1c898f350a90120000010000846229188c46c6a3639131e68480a00000088c42800108c45231186846a3639131e684800000088c42800108c4523118148005200088c42a3110148008200088842a3630351b1c898f00104001118850fc0029188c0a400410004211a85104004100041040041690004050c0d46c72263c40505400000200021188a46231188d000000246e26d31c898f350a900000008000846229188c350a8d0ac002b0002462202b000fc00083f00040ac004167000234c3236291318698e44c78008200048c4508200188c468560020800107e002a9f80010ae560020bdb3800103051a6d42a39131e699034c91a658d32e02f308d9a00f80010405060733129032d2910000010000846225188a4622d188c46c6a36391b1e65a52028000000800088c42800108c44a31140a8007a00021e8004231121e8007e00021f800407a001f8000998944048505a3118148005200021480022310a8d8d46c72363ccb4a40003f00010fc001118850fc0029188b46230290010400044100040a400570001211a840546c606a36391b1e00288000a310a1f800519894588200186a0542351a8d8e46c788088007e00021f80022310a1f8004231128c4507a001f800087e00101e800aa0002662510126625168c4605200208000882000814800aa00024235080a8c4407a002a80008aa00082a8007aaa00021eaa8002029889440488200208000882000820800ae5200022bb4800202a3630351b1c8d8f00154001118854623041001540010816d4138c211a8d3312900014400045100041440055000115400816d0b9076551ecaa5d83d0fa2f41fa05b42e41da05b42e41d9ecaa5d83d40b685c83b2baa8f6552ec1e9f45e9443f3f9440e43c8b9076551eca20721e4aa5c83b2a8f6bb07a1f4db020f22e41d9547b2baa9760f43eaf4a21f9440e43c8b907657551ecaeaa5d83d2baa8fa57552f4aeaa1f9fd7f0002080a1f8005198229168c46082002a80008aa00082a800ae5200022b94800202902da827181a8d8e46c78ab02da766252022282a0000022310c0004231128c46052001e800207a00108c4487a00208002231101e8008200086a151012181a158005600088c432368b1c8d8f32d290000fc00083f0004462183f000846225188a0f4003f00020fc00203d0015400085500080933128b462303d0010400104100080f40055000415400202441001040010d42a20410014d040010556b0008090c0d0ac003f00020fc00102b0015400088c6a101918880fc004100021040010410014d040008576900040646c61989472363c0053000446219188c350a8d3312900014c00110c4a18530008462250c4a310c4a350c4a391b1e86252045921422cb003cba368b8c4d23643368dc4da643388dc4da643 (by decide +kernel)
def sp72_17 : Node := root 2 5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p72_17 : Done 2 5 7 sp72_17 := certify (s := sp72_17) (push p72_16 (push p72_13 (push p72_15 plain))) 0x40080c0e000088088c0c80010188090980020303a3120684a1a658cb2e8d98000406074624000000400021188a462311b1c858f331290140000021188c0011b89b4d968b1c858f231a9034d968b2c6597000406073424000000400021188a462311b1c858f0000010000846229188c46c72163c4050000004462180008462300000011188646d16390b1e000003000108c46000158003231108d8c22c72163c8b2002f002980040820029800a60f22e41e94c530393c8b907a7d2983c94c0e43cae41e94c530393c94c0e4aa2a81a9d4aa06a57531d56a550e4f2b9298a6072792981c95457531d4aea65a95d554c393cae47a7d5e83f2983c8b907a5314c0e4f22e41e9f4a60f2530390f2b907a5314c0e4f2530392a8aea63a95d4cb52a872795c9554c3d3eaf41f9fca60f22e41e94c530393c8b907a7d2983c94c0e43cae41e94c530393c94c0e4aa2ba98ea57532d4aa1c9e57255530f4fabd07e530791720f4a62981c9e45c83d3e94c1e4a60721e5720f4aaa63eaf4a60f22e41e9554c7d2aa997a3f3fafe001020d31801f1c858f0014c00205300205b400816d03d40b681e9f4db0207a816d205b40d502da2986a7536c08a61aa05b54c755a83940b6902da2986a816d531d56a530e4f26d81205b4530d4ea6d811b6054c755a94c3940b68db0240b6aba98eab536aa8aa5883536abaa8ea8157551b55d54ae1a9d56a393cae47a7d5e83f40b681ea05b40f4fa816d03d40b6902da06a6d531d502daa65a83940b6902daa65a94c393ca05b5540d502daa63a9b6054cb529872816d1b55d54550d4daaea63aad482aeaaa61c9e5723d3eaf41f9fcdb0207a816d03d3e9b6040f4db0236c081aa05b54c7540a996a0e502daaa06a816d531d4db02a65a94c393c9b6046d81531d502a65a94c3940abaa8daaeaa2a86a752bc0a996a415755530e4f2b91e9f57a0fd02da07a816d03d3e9b6040f502daa6072816d530393c9b6054c0e502daa640b6872795ca05b54c0e502daa6298727936c0a98a61c95d554c795c8f4fabd40b681a87516a0e5023c9b4b907a816d03536a98ea2d41ca05b4532d41c9e4da5c94c3d3e9b6040d43aa054cb5072811e4db020ea81532d41ca04795c94c3d40b6a981ca05b54c530e4f26d815314c392baaa98f2b92baaa987a7d5e8fcfebf80040834c60a60040b6801961820416d0010605b4000841816d0008205b40d43a8b50721e45c83d40b681aa04fdb47516a0e502da06a813f6d1d45a8393c8b907a7d36c081a875369fc096a0e43c9b6040d43a9b4fe04b50721e5720f502da7e07241816d1e48302da5ca05b4fc3f0e502da7e369f8727936c09f9027e1ca0505b46d813f2d4aeaa8220abaa9f96a393cae47a7d5e83f40b681a87516a0e43c8b907a813f6d039409fb681c9e45c8fc3d3ea05b4fc0e43c90605b4b91f87a3f816d205b4fc3f0e4daaa7e3ca05b554fcb91e9f57a3f0fcfe6d810350ea2d41c8791720f502da7e07241816d1e45c8fc3d3e9b4fe040e43c9b50604b91f87a3f6d811b604fc3f0e502daaa7e3ca0554fcb91e9f57a3f0fd02da7e0721e45c83d1fc0b687e1e9f47edb021f87a816d553f1f57a816d3f0390f2412e41ea05b4fc0e4daaa7e3c904b91f87a7d36c09f81c9047940aa9f9723f0f4daaa7e3eaf47e7f5fc0051a630d365a2c72163cd365a2c81a6cb459234ca11658cb2e8da2cc2368b34459b46e26d33800f3a8dc4e16d365a2cf2371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 7, a = 3
namespace Sieve14
def sp73_1 : Node := ⟨1,0xfee0,0x1660,0,0x1e,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_1 : Done 3 4 7 sp73_1 := certify (s := sp73_1) plain 0x1369484a8b51aa05c1b8572b8ee25cca5b944d70721643c899172513640d83b0b66d3d7d1ec4da04f5a4bb419eaa9b60741e85d369fbe8fa275027ed25ea0cfd54dd03e290fc522fa0e05b4a405c1b85741c0b69480b8370ae7712e652dca26b8390b281151e44c954b9289b206c1d85b41c0b69481b8576d1dc4b994b7289ae0e42cb68f2264aa5c944d9036650eca22d9ec4d8f5a4bb1eaa9b6074521e8a45d41c0b69581b8576d1dc4b99cb7299ae0e42cb68f2264aa5c944d90360ec2db68f626c7ad25d8f554db03a650f4a22e9f44e8fda4bd1faa9ba07cd6aed21483e3f2bb5aa8520f9ad543f2f9fc524fa0db604a405c1b8572b8ee25d06db025202e0dc2b95c7712eb7289ae0e42c879132836d152e4a26c81b07616c7afa3d89b41b6c09481b8572b8ee25e04b7289ae0e42c879133025c944d9036790ec2d8f5f47b28936bb1eaa9b6074521e85d1fbe8fa5127506db025606e15cae3b897812dca66b8390b21e44cc0972513640d83b0b63d7d1ec4dc09763d5536c0e9e43d0ba3f7d1f4aa4eaf47eaa6e81f3fabbe8520f8fc522f9b4a4292d46a81706e15d06daae5202e6d0dc2b9dc4ba0e055ca405d021b85741c0b6ab948d27ea21b8f4573b8f4975b944d7072165022a3c899368a972513640da059c3b0b6836d57290576d1dc4ba05b5ad5ca4da3b8f4975b944d7072165b4791325755652e4a26c81b2a9eb48765116cf626d0702ae520ae816d57290f4573b897812dca26b8390b255791e44cc0972513640d954f5f43b0b6816d3d294096e5135c521c8596d1e44cc0972513640d9a4f5543b288b67b28936bb1eaa9b6074f2ca1e8a45d41b6ab9582bb68ee25d02dad6ae566d1dc7a4badca66b8390b2da3c8992baab3972513640da059c3b0b6da3d8a49b41aaab9482bb68ee25e04b71fa89ae670e42cb68f226604b9289b206cceaefa1d8a45b6d1eca24daec7aaa6d81d3cabb487a51174fa512750702ae560ae816d572b0f4573b897812dca66b8390b2557b1e44cc0972513640d9b5ec3b0b6835557290576d1dc4bc096e3f5135cca1c8596d1e44cc0972513640d9ed5da43b288b67b14937025d8f554db03a65577d0f4a22ea05b4fcad025b94cd715872165b479133025c944d903681670ec562db68f65126e04bb2baa9b6074aefad6aa1e9545d3e9549d5e8fd54dd1483e8357290171486e15d06daae521e8ae7712e838157290571f95a88ee3d25d6e5135c1c859408a8f2264da2a5c944d9036835301b1d85b35aaab9484b954f55ca4da3b8f4975b944d70a872165b4791326d152e4a26c81b349eaa8765116cf62926d06aaae5212f025b944d70a872165022a3c899812e4a26c81b3e9eaa8762916caad6ae523d9449b5d8f554db03a3d290f4522e9ad555cac25caa7eae566d1dc7a4badca66b854390b2da3c899368a972513640d9560d4c3b148b6da3d8a49b2bb49eaa84cc0972513640d9f4f5543b148b6da3d9449b5d8f554db03a2b6b57290f4a22e9f4a24ea0d555cac25e04b7299ae150e42ca045479133025c944d90365583530ec522d95da4f55426604b9289b206cd27aaa1d9445b3d8a49b812ec7aaa6d81d15bfab9487a51174aed27eaa0365583530ec562db68f65126e04bb2baa9b651074aed27eaa28936aa5d95d54db2883a3d2a8ba7d2a93abd1faa9ba5507c7e693d5517cfe577f550a41f3faa87e7d3d551fd3ebf40b6c19480b8370ae6b1dc4b994b740b6c19480b8370ae6b1dc4b994b76b8390b21e44c994b941abaa9b206c1d85b1ebe8f626c7ad25da05b60ca40dc2b9ac7712e652de0cd70721643c89932973066c81b0767916c7afa3d9949b1eb4976db03a0f4522e8fdf47d3293a3f692f502db065606e15cd63b8973396f066b8390b21e44c994b9833640d83b0b63d7d1ec4d8f5a4bb8336c0e83d3c8ba3f7d1f4d24e8fda4bd6e81f1487e7f6b7d0a41f2fa05b4a4293540b8370ae816d6b2901706e675115cee25cca5ba0e05aca405c1ba0c5741c0b6b59481b8fe0d44573b8f4973296ed7072165062a3c8993297257553640d83b41a98b66d8357290a4576d1dc4b994b741b6abb5949b4771e92e652ddae0e42cb68f2264ca5c95d54d9036650ecd27aaa2d9ec4d8f5a4bb41c0b59481b8a45740b6b59481b9f544573b8973296f066b8390b269791e44c994b9833640d83b349ebe8b6836d3d29419ae0e4522cb68f2264ca5cc19b206cca1d95daca45b3d9949b1eb4976db03a290f4f2a22e9b60d5cac2915db47712e672dd06daaed6566d1dc7a4b99cb76b8390b2da3c8993297257553640d83b41a98b6da3d8a49b1eb497681696b29037148aeda3b8971fb296f066b839298b2da3c89932973066c81b14876536b7d16db47b329363d692edb6074ca1e9e5ad545d3e9949d1fb497a83816b2b037148ae816d6b2b03733a88ae7712e672de0cd7072164d2f63c89932973066c81b0766d7b16d02d2d65206e2915db47712e3f652de0cd707251165b479132652e60cd9036650ecf6d6aa2d9ec524d8f5a4bb8336c0e9943d35a8be8ba836d3f2b419ae0e4562cb68f2264ca5cc19b206c561da0d4c5b6d1ecca4d9ada4bb8336c0e9943d1fbeb5aa8ba7d3493a3f692f5ba2907caa7ad21fa05aca405c1b8a45740b6b59481b99d5ca4573b8973296e83816b2903733948ae3f2b651dc7a4b994b76b8390b283151e44c994b92baa8a9b206c1da059c06cb669576b290973296e693d6b29368ee3d25cca5bb5c1c854596d1e44c994b91eaa9b206cca1d95daca45b3d8a49b1eb497681696b290973296f066b8390a8b283151e44c994b9833640d8a43b3e9eb48b669576b291ecca4d8f5a4bb6d81d1487a3d29174d2aed65612e672dcd27ed6566d1dc7a4b99cb76b8390a8b2da3c899329723f553640d8a43b34c0b38b6da3d8a49b1eb49766b553d6909932973066c81b148767d3d6916db47b329363d692edb6074ca1e8ad5daca4650f4ba7d3293a3f692f502d2d65612e672de0cd707215165062a3c89932973066c81b1487669816716cd6aa7ad2132652e60cd9036650ecaa7ad22d9ec524d8f5a4bb8336c0e9943d15bfb5948ba6b553f6901b1587669816716db47b329366b692ee0cdb3283a650f4d6aa7ed22e9f4d24e8fda4bd6e9a41f1eb487e5f3f9adfda42907cfed22f9f4f5a47f4f9b604a4293540b8370ae791dc524ba05b5fca405c1b8573c8ee695125d6e836d7f2901706e15cf23b955949741c0b6bf9481b8573c8ee557b3d25d6ed70721643c89935b48a97257553640d83b0b63d7d1ed06a64da060d5ca415cf23b8a497812dd0702aefe520ae791dcaaca4bc096ed7072164aa3c899812e4aeaa6c81b3c87616c7afa3d9f4f5549b5da0db5fca40dc2b9e4771492e816d7f290370ae791dcd2a24bade0cd7072164d23c89941abbeb2973066c81b0767916c7afa3d9f4f5a49b41c09e94a0cd7072164f23c8a499812e60cd9036790ecf22d8f5f47b2bbf94936bb6d81d1487a291747efa3e995449d40c1ab9582b9ec771492f025ba0e055dfcac15cf63b9559497812ddae0e42c95479133025c95d54d90360ec2d8f5f47b41a9937025d9f5b5fca40dc2b9f4771492f025bc19ae0e42c9e47929933025cc19b206c521d9e45b1ebe8f6537f6926e04bb6d81d3c87a791747efa3e95d95549d5ea0db5fcac0dc2b9ec771492e816d7f2b0370ae7b1dcd2a24bade0cd7072164d23c89941abbeb3973066c81b07616c7afa3da059c9b3eb6bf9481b8573e8ee2925e04b78335c1c8593c8f25126604b9833640d9e43b148b63d7d1eccefeaa4daee0cdb03a790f4f22e8fdf47d35a8b493a83813f2b419ae0e42c9e47915933025cc19b206c561d8ac5b3fbe8f6835326e04bb8336c0e9e43d3c8ba3f7d1f502faf6d6aa4eaf5ba2907caa7afa1f9a4f5f45f41ab9480b8a437148ae6d8357291f544573b8a49740c1ab948522ba0d4cf4a47734a892eb741c0b5948521ba0d545740b39e948ee556525cdaf67a5241a99e92eb76b8390b281151e44c9a454b92baa9b206cf6ce1d9ed4c5b3db69e9481c8596d1e44c8fd5594b92baa9b206c7ad21d8f5545b3d99d4c9b33c09e9481c8592abc8f21526604b92baa9b206c7afa1d9ed4c5b3faab5ab948f63d5526d7653833d290390b269791e42a4c9fd5594b9833640d9ed9c3b1ebe8b67f69576b291ec7ad24da05a55dfca4bb6d81d3cb287a7951174f2da7e56072165b4791323d55672e4aeaa6c81b3db38767b5316db47b33a9936816757290a497812dd02ce7a526b99c390a8b2da3c85499812e4aeaa6c81b2a9ebe8767b5316db47b2baa936bb41a99e9482a1c94c596d1e42a4c9ada4b9833640d9ed9c3b299ebe8b6da3d9ada49b3eb5ab94976db03a6b79690f4aef2aa2e9f4caa24e99604fcac0e42c955ec790a933025c95d54d9036677b0ecf6a62d8adad5ca42925e04b736bd9e949ae650e42a2cb68f21526604b92baa9b206caa7ad21d95d545b3d99d4c9b812ed06a67a520a872151647e56f23c94c99812e60cd9036677b0ecfefa2d9f5ad5ca47b299eb4937025db6c0e9fd95f43d3ca88ba7d57693f5501b3db38767b5316db47b33a9937025d9fcadad5ca4db2883a55537f690f4f27eaa2e9f4aecaaa4eaf4a3067e56072164d2f63c854993faab3973066c81b3db3876537b16c56aed6521492e6d7b3d292de0cd70a87251165b4790a9326b692e60cd90366b690ecd27aaa2d9eca6ce4da059cf4a4150e42a2c8fcade47928933025cc19b206cfefa1d94dec5b3eb5ab948f6673d5526d77066d81d3cb287a7f517d174fad6aa7ed20367b670ecf6a62db68f6536726cfe56d6ae525dc19b651074f27ed21e95d9dfd545d3e9ad45a49d3fb4aa9fbe80d99dec3b29bd8b67f2b6b57291eccea64dc0977066d9441d329fbe87a513f7d174fad27eaa33a9937025dc19b65507456fed21e8adfd545d3e95dedad549d5eb7506aa0fa0d4cf4a42b3f3d291560d5c54b76b8390b281151e44c9a454b92baa9b206cab062a1d9ed4c5b41a99e9482a2cb68f2264d22a5c95d54d90a8366b57290ec7aaa2d9eccea64da0d4cf4a4165022a3c85499812e4aeaa6c8541b3fab948767b5316caad6ae523d8f5549b5da0d4cf4a483151e42a4c9a454b9833642a0d9560c543b1ebe8b66b553d291ec7ad24d9fd54f4a4bb6d8541d1e9487a795117506a27e560a8b2da3c899348a97257553640d8fcac3b3da98b6da3d99d4c9b15b5ab949762b6b572936c520e9a55cfca43d1f9eaa8ba7d32a893a83513f2b059408a8f21526604b92baa9b206c7e561d9ed4c5b15b5ab948f6675326e04bb15bfab949b629074faae7e521e9e5445d41abaa9f948fa3f3d552757a83513f2b20c54790a93269152e60cd90363f2b0ecf6a62d8adad5ca47b33a99362b7f57292ee0cdb1483a3d290f47ea2fa2e8f5a4fd547b5316db47b33a99362b6b57292ee0cdb2883a69573f290f4fa7eaa2e9f47ea2d24e8f5f4fd547b5316c56d6ae523d99d4c9b812ee0cdb2883a7d573f290f4a27efa2e8adad54fca47d349faa93abd6ea0d541f1fa059cf4a4673d291a605ac54b76b8390b281151e44c9a454b92a8a9b206cf6ce1d9a604545b40b39e9482a2cb68f22647eaaca5c8f554d90a8363d690ecd6ae522d9eca6ce4da059cf4a481151e42a4cc09723d553642a0d8f5f43b34c08a8b66b553d291ec7aaa4daed02ce7a520a8b283151e42a4c855a594b9833642a0d9ed9c3b3fb5948b669576b291ec7ad24d9fda4f4a4bb6d8541d3cb287a3d2917502ca7e560a8b2da3c8991eaab39723f553640d9ed9c3b1f958b6da3d94d9c9b15b5ab949762b576b2936c520e8fcf5a43d2ab59f948ba7d28b293a81653f2b20454790a933025c8fd54d90367b670ec7e562d8adad5ca47b33a9937025d8adfdaca4db1483a3f657d0f47a522e8f5a4fd543f2b16db47b33a9937025d8ad5daca4db3283a7d3f690f4d6aa7e522e9f47ecaaa4eaf502ca7e560a8b283151e42a4c855a59cb9833640d9ed9c3b1f958b62b576b291eca6ce4d8adfdaca4bb8336c520e9e5943d3eb59f948ba2b576b291941d1fb487a6b693f29174fa3f3d6927502ca827e563db38763f2b16c56aed6523d94d9c9b812ee0cdb3283a653f7d0f4fad67e522e8ad5da4fca47d2a9fb493abd6ea05a41f159e9487e7a522a9f9e8a96ed70a87215165022a3c899348a97255153642a0d9560c543b34c08a8b66b553d291eccea64d9a4fd54f4a4bb2a9fb49e949b6290747a521e8f4a45d35aa9f9582a0d8fcac3b1f958b6da3d99d4c9b15b5ab949762b576b2936c7a520e95cfca43d2a9f948ba7d1e9493a693d553f2b0541b1f958763f2b16c56d6ae523d99d4c9b812ec7e56827a526d8f4a41d2b9f9487a3d29174d6aa7e523e8fcf5549d5e954f5a4fcac1506c7e561d8fcac5b15abb5948f6536726c7e56827a525dc19b63d290747a521e9acfca45d2bb49f948fa3f3d6927482567e525eb747e52d6aa0f8fcbe7f36bf9480b8370ae791dc524ba05b5fca40dc2b9e4773dab9492eb741b6bf9481b8573c8ee7b6b2925c567ef25bb5c1c8593c8f2264d6d22a5c95d5454d90360ec2d8f5f47b36bd80d8a47b4d9f55dfca415cf23b8a497812dcf67a52812ddae0e42c9e4790a933025c8f554d9036790ec522d8f5f47b2bbf94936bb3eb6bf9482b9e4771492e7b3d292de0cd7072164f23c8549935b48a973066c81b148767916c7afa3d9adfca49b3eabbf94976db03a290f4522e8fdf47d369e9493a7d577f2b0573d8ee2925e04b73c9f95a04b76b8390b2791e42a4cc09723f553640d8a43b148b63d7d1ecfadaf64dc09763d7d7f291f4771492f025bc19ae0e42c9e479368a933025cc19b206c521d9e45b1ebe8f66b7f2926e04bb6d81d3c87a791747efa3e8ad5dfca4790f4fa3ea757a7d6d7f2b0573d8ee2925cf27e565bc19ae0e42c9e4790a9326b69152e60cd9036290ec522d8f5f47b3eb6bd9363d7d7f291f4771492f025bc19ae0e42c9e479368a933025cc19b206cf21d8a45b1ebe8f6577f2926d77066d81d3c87a791747efa3e8adadfca479174fa3ea74feaa7efa0362b0ec562d9fdf47b3eb6bd937025dc19b679074f21e9e45d1fbe8fa7f553f7d2757add3e83e3d7d0fc7afa2f9b5ecf4a47b3d291f5b5fc54b76b8390b27d151e42a4c9a454b92a8a9b206ccef61d94dec5b3db69e9482a4c9a454b91eaa9b21506c7ad21d8f5545b3d9f5b4549b36bd9e9482c855e4790a933025c8f554d90a8363d7d0eca6f62d9fd54f4a47b3fab94936bb36bd9e9482a2c855e4790a93269152e60cd90a836677b0ec7afa2d9fda4f4a47b3fb5949367d577f292edb615074caf21e945e45d3cb69f9582a4c9a454b91faa9b206cf6ce1d9ed4c5b6d1ec7e564d8adfd5ca4bb15bfb5949b6290747ef2d21e8fde5545d3e8f4a49d36bc9f9582c855ec790a933025c8fd54d9036677b0eca6f62d8adfd5ca47b1f95937025d8ad5dfca4db1483a3f3d7d0f4a2f22e8f5f4fd547b5316db47b1f95937025d8ad5dfca4db3c83a693f7d0f4f27eaa2e9f4aafe7e524eaf4daf27e560a8b2157b1e42a4c9a454b9833640d99dec3b29bd8b62b7f6b291ec7e564d8ad5dfca4bb8336c520e995e43d1f9ebe8ba796d413f2b1ed9c3b29bd8b6da3d8fcac9b15abbf94977066d9e41d3c9fb487a6b2b7f55174fa697f3f2927456aefe523c83a3f7d0f47efa2e8ad5df4fca47d3fbe9f9493abd6e9b5f41f159e9487e7a5241abaabf8a96ed70a872164fa2a3c85499348a97255153642a0d9560c543b3da98b6693f553d291ecfada2a4d9fd54f4a4bb2a9fbe9e949b6290747a521e8f4a45d349eaa9f9582a0d8fcac3b3da98b6da3d8fcac9b15bfab949763f2b413d2936c7a520e95cfca43d1f9eaa8ba7d1e9493a7f553f2b0541b1f958767b5316c56feae523d8fcac9b812ec56aefe526d8f4a41d2b9f9487a3d29174feaa7e523e954fca49d5e954f5f4fcac1506c7e561d94dec5b1f95a09e948f63f2b26c56aefe525dc19b63d290747a521e8fcf5f45d20959f948fa7f3f29274aefa7e525eb747e52feaa0f8fc567a521f9e94902d6d2fe2a5bb5c1c854593e8a8f215264d22a5c95454d90a8367b670ecd3022a2d954fda4f4a47b3eb68a936553f7d3d292ecfed27a526d8a41d1e9487a3d29174aa7ad27e560a8367b670ec7e562db68f63f2b26c7e56827a525d8adfdaca4db1e9483a3f3d690f4d67e522e9f47a524e954f5f4fcac1506ccef61d8fcac5b1f95a09e948f63f2b26e04bb15b5bf949b63d290747e7afa1e8f4a45d20959f948fa7f3f292757a7f693f2b0541b3db38763f2b16c56fed6523d8fcac9b15b5bf94977066d8f4a41d1e9487a6b3f29174fed27e523e9a4fca49d35be9f9497add1f94bfb483e413d2b3f290fcbe7f4fafdbf00 (by decide +kernel)
def sp73_2 : Node := ⟨0,0xfee8,0x1668,0,0x6,0x6⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_2 : Done 3 4 7 sp73_2 := certify (s := sp73_2) plain 0x141a882a87512a2d46a81706e15cdaf23b89740b296e835135c1c8593c8f2264ca5c944d90360ec2da0e05b5e47b136836d81652ed02db06a26d81d07a1750702daf23e89d41b6c0b29063e8ac9d5ea05b60d44811f4564e9b4bd6e81f4187e8117cdb06a2148ea2545a8d502e0dc2bb68ee25ca6ca5b99d44d7072165b479132652e4a26c81b328765116db47b1366d8355652ecdb02d2a26d81d3287a51175b47d13a6d8353650ac9d5e9b6059d442b274da5eb740f9b60d4d94074a2ca1e85d6d1f4da6e9441f1f9b6059d440741e995445d6d1f4da5e9941f0ab680e9443d288bada3e90455b41f1f97cfe6d27d02db06a212a652d46a81706e15ca6f23b897812dcf6a26b8390b2791e44cc0972513640d9e43b0b66d8355791eca24dc0976816d7d5136c0e9e43d0ba6d8353791f4a24ec097a8381512047d33a893b025eb740fa060d4de4074a2f21e89d812f5026e9441f1fa045f41c0b68a81c8596d1e44cc0972513640d9ed9c3b288b6da3d9449b812ed06a682a26d81d3cb287a51175b47d2893b025ea0d5cad44dd2883e83816d15054390b2da3c899812e4a26c81b29c18a8765116db47b28937025d94d0544db03a83572915409765136ca20e8f4a22eb68fa5127604bd2b95a89ba535107c7e6d8167511443d40a88bada3ec097a816d07cdacaa6a20a83a510f502a22eb68fb025e9b4554d441506c2a1da054c5b6d1ee04bb2883a510f502a22eb68fb025e87c7e5f3fa05b5ed440741e9e47d36a893b025e9e41f0ac080e9443d2893b025e90456041f1fa05edb544510f5b47d36a893b025ea05b41f36bca9a882a0e9443d6d1f4daa24ec097a6d1553510541b0a876da3d9b54c9b812eca20e9443d6d1f4daa24ec097a1f1f9fd3ebf41b6c0b284a8b5833540b8370ae67791dc4b9ed94b78335c1c8593c8f2264ca5cc19b206c1d9e45b36c0b4bc8f66526d02dafaca5dc19b60741e9e45d36c0b3bc8fa652750702ca418fa53652757b066e81f4187e8381677901d32bc8ba274ca5ec19ba6507cbe81836d150390b2da3c89932973066c81b328767b5316db47b32936816741652ee0cdb03a650f4f2a22eb68fa6527506ae56ca5ec19ba6507cdb06a6ca288bada3ec19ba836d07c7e81836d150390a8b2da3c89932973066c81b3287667811516db47b329366741652ee0cdb03a650f502d6522a8336cca0e975b47d3293a6b2b652f60cdd33b283e83572b650fcbe7f41b6bdb280e85d3c8fa6d652760cdd3c83e158301d328ba652760cdd208ac183e5f41bdb6b28ca2eb68fa6d652760cdd41b683e6d7967650541d328bada3e9b5949d83374da2aceca0a8361516db47b36b3937066d9941d328bada3e9b5949d833743e5f3fa7cdb07022a072164f23c85499812e60cd9036790ecf22d9edb505e47b33a9937025dc19b6074f21e9e45d41ab95bc8fa655127604bd83374f20fa060d4de45127604bd8337507020f8fd0702cef23293b025ec19ba838107cbe83816d15054596d1e42a4cc0973066c81b3db38767b5316db47b33a9937025dc19b6074f2ca1e9e5445d6d1f4caa24ec097b066ea05b41f41c0b68a82a1c854596d1e42a4cc0973066c8541b29c18a8767b5316db47b33a9937025dc19b615074af06522a1e9e5445d6d1f4caa24ec097b066e94e0d441f1fa0e05b45415165b4790a933025cc19b21506cf6ce1d99e04545b6d1eca6ce4dc0977066d8541d3cb287a6b812915175b47d28b293b025ec19ba67816507d0702da2a0a87215165b4790a933025cc19b21506ca7062a1d99e04545b6d1eccea64dc0977066d9441d2bc1948a87a6b812915175b47d32a893b025ec19ba838141675107c7e5f3f9b60e04540e42c9e4790a933025cc19b206cf21d9e45b3da0bc8f67b6d1526e04bb8336c0e9e43d3c8ba7f2b791f4feda522a8336cf20e9e47d4ec097b066e9ede41f41ab95bc87e816b2b7917d0702da2a0a8b2da3c85499812e60cd90a836677b0eca6f62db68f67b6d1526e04bb8336c2a0e995e43d28bc8bada3e9fdb4a4549d812f60cdd3db6bc83e83816d15054390a8b2da3c85499812e60cd90a8365383150ecf6a62db68f67b6d1526e04bb8336ca20e95e0ca4543d3ca88bada3e9fdb4a4549d812f60cdd41b6a0bda883e3f41c0b68a82a2cb68f21526604b9833642a0d9ed9c3b33c08a8b6da3d9edb4549b812ee0cdb3283a79650f4d702522a2eb68fa7f6d291527604bd8337502da82f6ca0fa0e05b454150e42a2cb68f21526604b9833642a0d94e0c543b33c08a8b6da3d9edb4549b812ee0cdb148a83a8329150f502522a2eb68fa6d291527604bd833747e7a5652822a0f8fcbe7f4fafdbf00 (by decide +kernel)
def sp73_3 : Node := ⟨1,0xfed0,0x1650,0,0xc,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_3 : Done 3 4 7 sp73_3 := certify (s := sp73_3) plain 0x140b69581b8571e8ee25c7a5b8f4d70721643c899172513640d83b0b6557f1ec4d955acbb2aab9b60741e85d3695bf8fa2750256d65ea0cad5cdd03e0fc2fa0d5cac15cdad6ae563b8971e96e3d35c1c859408a8f2264aa5c944d90360ec2d9b5ad5cacda3b8971e96e3d35c1c8596d1e44c954b9289b206cae1d9445b3d89b2ab5976555736c0e83d0ba6d3f2b0fcb71f9ae0e42cb68f2264aa5c94cd90360ec2db68f626caad65d9555cdb03a670f4a62e9f44e8adacbd15ab9ba07c56d61f8ad5c5f3f8ac9f41ab9582b8f47712e8183530975b8f4d70721643c89941b68a972513640d83b0b6557f1ec4da0e055cac25e04b71e9ae0e42c879133025c944d9036570ec2d955fc7b28936bb2aab9b60741e85d15bf8fa275027e56812dc7e6b8390b21e44cc0972533640d83b0b6557f1ec4dc0976555736c0e9ec3d0ba2b7f1f4a64eaf456ae6e81f15bf87e2b17d02da7a5640c19ea996e3d35c1c859408a8f2264da2a5c944d9036670ec2d9b5acad5c264aad65c944d9036556b0eca22d9ec4d9b604acf4165022a3c899812e4a26c81b2abf87616d02dad656ae0363d69570eca22d9eca24daecaaae6d81d1e87a174dad656ae036670ec2db68f626d02dad656ae29936bb2aab9b607456d61e94c5d3e8ac9d40bf95ab80d9ec3b0b6816d6b2b571ec4dc0976555736c0e8adfc3d158ba7f6d6b2b571f4a64eaf456ae6e8ac1f369e959067aa65b8f4d7072165022a3c899368a972513640da0d4c3b0b66d6b2b5701b3595ab8765116cf626d02fe56ae0367f2b570ec2d95da554f47b28936bb2aab9b6074567a1e8ac5d36b595ab8564d95da554f4bb2aab9b6074ae567a1e94c5d3e8ac9d40bf95ab82d955acad5c7b15937025d9555cdb03a572b3d0f4562e955acad5c7d2993abd15ab9ba5307c7e2b5717cfe2b5727d7e57832b0571e8ee25c7a5ba0e059c25c7a5bb5c1c8590f2264aa5c9f5a55cd90360ec2d9a5fc7b136696b2ed0702d65612e3d2de0cd70721643c89932973066c81b0766b16cd2fe3d9949b34b5976db03a0f42e8adfc7d13a2b6b2f5067e568335c1c8590f2264ca5cc19b206c1d85b34bf8f626cd2d65dc19b60741e9ec5d15bf8fa6727456d65eb740f8ac3f15bf8be836d3d2b20e04f59cd7072165062a3c8992a97269573640d83b298b66d572b6b0992a97269573640d9943b2aab8b67b136696b2ecdb06567a0b283151e44c994b9833640d83b29bf8b6836d572b6b01b3287655693d16cf66526cd2d65db6c0e83d1e8ba6d572b6b01b0765316db47b136696b2ed06daae56d633936696b2edb6074ce1e8ad5c5d3e8ac9d15b597a837f2b6b01b0767b16d06daae56d63d89b34b5977066d81d1587a2b7f174fedaae56d63e99c9d15b597add1583e2b6b0fcda7a56409eb39ae0e42ca0c5479132652e4d2ae2a6c81b076816716cdaae56d6036650ecaad27a2d9ec4d9a5acbb41bf95b580d83b3f95b58b66b55693d1ecca4d9a5acbb6d81d1587a2b3d174daae56d615936696b2ecd6aad27a6d81d3387a6b2b3d174fa2b27456d65ea0dfcadac0ed02ce2d9a55cadac7b15936696b2ee0cdb03a2b0f4d6567a2e9a55cadac7d3393a2b6b2f5ba6707c56d61f97cfe2b6b27d07027a5641b69ebd9ae0e42c8791327d6b152e4faae6c81b07616cfafe3da0d4c9b41c0959e82c95479133025c9f55cd9036790ec2d9f5fc7b2aab936bb40c1959e82c954791327d6b2e60cd90360ecf22d9f5fc7b29b59368381572b7f01b3c8767916cfafe3d955f4f49b5db6c0e83d0ba2b7f1f4da7a4ea055cadfc06c1d85b3ebf8f6835326e04bb41c0ab95bf8f62d9f5fc7b29b5937025db6c0e9ec3d158ba2b7f1f456ae4eaf506d656fe0360ec2d9f5fc7b40b39368381572b7f05b3ebf8f6675726d77066d81d1587a7b17456fe3e8adac9d40b5ab95bf97add1583e2b7f0fc56fe2fa0e05b4540e42ca0454791326b152e42aae6c81b338765316cdad656ae036696b0ecaaae2d9eccea64da05fcad5c06ccefe1d9ed4c5b2bb4aa9e8f6555726d76837f2b6b01b3db3876537f16cd6aad27a3d94dac9b35aabe9e976db03a3d0f47a2e9b5acad5c5316db47b33a99366d6b2b571ed4c5b6d1ecaaae4daecdaae56d63db3876537f16db47b29b59367f69553d2edb607456d61e8ad5c5d3e9b4f49d40bf95ab8a62d9b5acad5c555716cf6675326e04bb35ab95bf8cef61d94dfc5b3fb4aa9e8f6536b26e04bb6d81d15bf87a813d174db06ae567a3e8ad5c9d5ea0dfcadac670ecf62d9b55cadac696b0ecf6ae2d9eca6ce4d9ad5cadfc677f0eca6f62d9fda554f47b33ab936bb8336c0ea0cf43d15bf8ba6d816b2b3d1f456d64ea05b5fcf4acbd6ea0d541f2ac1ab8a82ca0454791326b152e42aae6c81b2bc18a8765316c7ed2aa7a3d99d4c9b1fbeaa9e97683572b3d36c0e8acf43d1e8ba83572b3d1f4567a4ea0d5cacf4bd41ab9e959ba835707c7e69816b150390b281151e44c9ac54b92b8a9b206cce1d9ae04545b1faab49e8f6536726d0306ae567a5d8fdf5a4f4db03a3d0f4567a2ea05acacf47d159e93a8183572b3d2f502d67a566ea05ac1f41ab9e9587e5f3fa04f4ac6d3d7b35c1c8592a8f2264fad62a5c9f55c54d90360ec2d9f5fc7b36bd93681572b7f01b3c87616cfafe3d955f4f49b5da0dacadfc06c1d9e45b3ebf8f6697d3d26cfeaafa7a5db6c0e8ac3d158ba2b7f1f4567a4ea055cadfc16cfafe3d9b5ec9b812ecfeaafa7a6d81d3d87a2b17456fe3e9fcacf49d5ea0dacadfc0ec2d9f5fc7b36bd9367f557d3d2ee0cdb03a2b0f4f62e8adfc7d3f959e93a6b572b7f2f5ba7b07c56fe1f8adfc5f3ebfb68a81c8593f8a8f215264d62a5c95c54d90367b0ecf62d9b60d5cacf47b3fb68a9363f557d3d2ec7ed2fa7a6d81d1e87a3d174db06ae567a3e8acf49d36bf959e97a6d7f3d2b374dafe0fa0d5cf4ac3f40b59e958be7f4fafdbf00 (by decide +kernel)
def sp73_4 : Node := ⟨2,0xfec0,0x1640,0,0x3e,0x12⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_4 : Done 3 4 7 sp73_4 := certify (s := sp73_4) (push p73_3 plain) 0x9acad5c00816d2b0370ae571dc4b99cb7299ae0e42c8791322e46c81b07616cdafe3d89b40b5976835736c0e83d0ba2b7f1f44e8adacbd15ab9ba07c1f85f41ab9582b9b5ad5cac7712e672dca66b8390b281151e44c8b9289b206c1d85b36b5ab959b47712e6d2dcda7a6b8390b2da3c8992b972513640d95c3b288b67b1366d6b2ecdaae6d81d07a174da7e563396e5335c1c8596d1e44c95cb9289b206c1d85b6d1ec4d9b5acbb36ab9b6074ca1e9445d3e89d15b597a2b573740f8adac3f15ab8be7f1593e83572b0572b8ee25d0306a612eb7299ae0e42c8791326d152e4a26c81b07616cdafe3d89b41c0ab9584bc096e813d35c1c8590f226604b9289b206cae1d85b40bf8f65126d76815736c0e83d0ba2b7f1f47a4ea04fcad025b94cd70721643c899812e4a26c81b07616d02fe3d89b812ed02ae6d81d3c87a17456fe3e94c9d5e8ad5cdd03e2b7f0fc562fa05b4f4ac81833d532dca66b8390b281151e44c9b454b9289b206cce1d85b36b595ab84c855acb9289b206cf6d61d9445b3d89b36c0959e82ca045479133025c944d9036677f0ec2da05b5acad5c06d02db06ae1d9445b3d9449b5d9b55cdb03a833d0f47a2e9b5acad5c06cce1d85b6d1ec4da05b5acad5c5126d766d5736c0e95cadac3d288ba7d1e93a817f2b5701b3d87616d02dad656ae3d89b812ed02ae6d81d2b95bf87a3d174fedad656ae3e94c9d5e8ad5cdd1583e6d3d2b20cf54cb7299ae0e42ca0454791326d152e4a26c81b41a987616cdad656ae0366b2b570eca22d9ec4da05fcad5c06cfe56ae1d85b40b6ab959e8f65126d76535736c0e8acf43d1e8ba6d6b2b570ac9b40b6ab959e976535736c0e95cacf43d288ba7d1e93a817f2b5705b36b595ab8f62b26e04bb29ab9b6074ae567a1e8f45d36b595ab8fa532757a2b57374a60f8fc56ae2f9fc56ae4fafcaf06560ae6b1dc4b99cb741c0b384b99cb76b8390b21e44c8b9368a85cb640d83b0b66d7f1ec4da05acbb41c0b59584ba0cf4b78335c1c8590f2264ca5cc19b206c1d9ac5b41bf8f66526d06d65db6c0e83d0ba2b7f1f47a4e8adacbd419f95a0cd70721643c89932973066c81b07616d06fe3d89b41b5977066d81d07a7917456fe3e99c9d15b597add03e2b0fc56fe2fa0db4f4ac83813d6735c1c859418a8f2264ae5c8555cd90360eca62d9b55cadac264ae5c8555cd9036650ecf6ae2d9ec4d9b5acbb36c1959e82ca0c5479132652e60cd90360eca6fe2da0db55cadac06cca1d9b605a4f45b3d9949b41b5976db03a3d0f5027a2e9b55cadac06c1d94c5b6d1ec4d9b5acbb41b6ab95b58ca4d9a5acbb6d81d3287a6b2b57174fa3d27456d65ea0dfcadac06c1d9ec5b41b6ab95b58f626d06d65dc19b60747a1e9acadfc5d3fb6ab95b58fa6727456d65eb74560f8adac3f369e959027ace6b8390b283151e44c994b92b8a9b206c1da059c5b36ab95b580d9943b35959e8b67b136676b2ed06fe56d60360ecfe56d62da05b5acacf47b32936696b2edb60747a1e8acf45d36ab95b58564d99dacbb40b6b5959e9b6074ca1e9acacf45d3e8f49d15b597a837f2b6b03b40b38b66d572b6b1ec564d99dacbb8336c0e8f43d35959e8ba6d572b6b1f4ce4e8adacbd6e99c1f15b587e5f3f8adac9f41c09e95906da7af66b8390b21e44c9ac54b90aab9b206c1d85b36bf8f6835326d0702567a0b21e44cc097215573640d9e43b0b6817f1ecceae4daed0306567a0b21e44c855acb9833640d83b3c8b6837f1eca6d64da0e055cadfc06cf21d9e45b3ebf8f6816d7d3d26d76db03a3d0f47a2e8adfc7d369e93a81572b7f01b07616d02fe3da0d4c9b812ed0702ae56fe3c8b67d7f1eca6d64dc0976db03a790f47a2e8adfc7d3f95ab93abd41b595bf80d83b0b6837f1ed02ce4da0e055cadfc16cfafe3d99d5c9b5dc19b60747a1e9e45d15bf8fa7f2b6b27502d6ae56fe5eb74560f8adfc3f15bf8be83816d150390b281151e44c9ac54b90aab9b206cce1d94c5b36b595ab80d9edac3b3dab8b67b33a9936817f2b5701b33bf8767b5316cdb06ae567a3d99d5c9b5da0dfcadac06cf6ce1d94dfc5b36c0b5959e8f6536b26d02dafe567a5db6c0ea0cf43d409e8ba6d6b2b5714c5b6d1eccea64d9b60d5cacf4bb36c0b5959e9b607456d61e8ad5c5d3e9b4f49d40bf95ab8a62d9b60d5cacf47b33a9937025da05b5fcacf4db03a2b7f0f5027a2e9b60d5cacf47d15ab93abd41bf95b58ce1d9ec5b36c0b5959e8f6536726d02dafe567a5dc19b6075067a1e8adfc5d36c0b5959e8fa2b6b27502dafe7a565eb7506ae0fa05b60d5c54165022a3c899358a97215573640d95e0c543b298b683572b3d1eccea64da0d5cacf4bb41ab959e9b615074567a1e8acf45d41ab959e8fa2b3d27506ae567a5ea0d5cf4acdd41ab83e3f41b6c0b58a81c859408a8f2264d62a5c95c54d9036670ecd7022a2da05acacf47b29b39368183572b3d2ed02d6567a6d8541d159e87a2b3d17502d6567a3e8acf49d40c1ab959e97a816b3d2b37502d60fa0d5cf4ac3f2f9fd027a56369ebd9ae0e42c8791326b152e4ae2a6c81b07616cdafe3d9b5ec9b40ab95bf80d9e43b0b67d7f1ecfe567a4daed06d656fe0360ecf22d9f5fc7b3f959e936816d7f2b3d2edb60747a1e8f45d15bf8fa2b3d27502ae56fe0b67b7f1ecdaf64dc0976816d7f2b3d36c0e9e43d1e8ba2b7f1f4fe567a4eaf506d656fe07616cf6fe3d9b5ec9b40b6bf959e977066d81d1e87a7917456fe3e9fcacf49d35ab95bf97add3d83e2b7f0fc56fe2fa0e05fdb4540e42c9fc54790a9326b152e4ae2a6c81b3d8767b16cdb06ae567a3d9fdb4549b36bf959e9766d7f2b3d36c2a0e8acf43d159e8ba6d83572b3d1f4567a4e9b5fcacf4bd36bf9e959ba6d7f07d06ae7a561fa05acf4ac5f3fa7d7edf80010078f4ae0e05b400088b0608 (by decide +kernel)
def sp73_5 : Node := ⟨3,0xfe80,0x1600,0,0x7e,0x10⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_5 : Done 3 4 7 sp73_5 := certify (s := sp73_5) plain 0x2156b570015c25c5b8d70721643c8991723640d83b0b63d1ec4d8f4bb1e9b60741e85d3f8fa274d65e95cdd03e0fc2f95c541642a3c8991723640d83b0b66d6b5701b07616cf626c7a5d8f4db03a0f42e9b5ad5c06c1d85b36b5ab8f626cd65d95cdb03a3f0f47e2e9f44e9acbd2b9ba07cd61f95c5f3f89f2b8a82c879132152e46c81b07616c7a3d89b40bfab80d83b0b63d1ec7a4daec7a6d81d07a174fe3e89d40bfab80d83b0b6571ec4da05fd5c3d26d765736c0e8fc3d0ba7f1f47e4eaf4ae6e81f3f87e17c2aae132152e46c81b07616c2ad6ae036570ec7a2d9ec4d855fd5c06cae1d85b41abaa9e8f63d26d763d36c0e8f43d0ba156b5701b0a87616caad6ae3d89b2ab5ab87a4daecae6d81d3587a3f174fa2742afeae036150ec2d955ad5c7b136297f570f49b5d95cdb03a7f0f42e9fd55ad5c5736c0e9ad5c3d1f8ba7d1f93abd2b9ba07cd62aae036150ec2da0d5d54f47b1368357553d2ec7a6d81d1e87a1742ad6ae13657553d2ecae6d81d1faa9e87a3f174fa274fe2aae0b6556b571ec4d95d54f4bb2b9b60747eaa7a1e85d3f95b5ab8fa3f2757a57374a20f8fcae2f9fcae4fafd06ae2a0b21e44c8b92b9b206c1d85b1e8f626c7a5da0dfdac06c1d85b1e8f63d26c7a5db6c0e83d0ba7f1f44e9acbd41bfb580d83b0b66b1ec4d9acbb41bfb587a4d9acbb6d81d07a3f174fe3e8fc9d3597add03e0fcfe2f855ac2645c95cd90360ec2d8555dac06c1d95c5b3d89b1e976157f6b01b0766b16c52aed61e876693d16cf63d26c7a5db6c0e83d1e8ba15576b01b0761516cd2aed63d89b3597669576b0f49b35976db03a3f0f4ae2e9f44e9acbd0abfb580d83b0a8b669576b1ec4d9acbb14bfb587a4d9acbb6d81d07a7f174fed2aed6359767d6b693d36c0e8fc3d35ab8ba7d1f93a6b2f5ba07cd61f95c55ac06c1d8545b2b8ab587a1d9a4f45b3d89b1e976816b693d36c0e83d1e8ba15576b09b359766b693d36c0e8fc3d35959e8ba7d13a6b2f4fe2ad60761516cd2aed63d89b359766b693d36c0e83d1fb49e8ba7f2b576b1f47e4e9acbd6e9941f3587e5f3f9ac9f41ab8a84c854b92b9b206c1d85b1e8f61526c2aaefe0360ec2d8f47b2b936bb0ab5bf80d83b0b63d1ecd64d8a55dfc3d0ec7a2d8f47b3e9e936bb6d81d07a174fe3e8f49d0aabbf80d83b0b67f1ec2a4d9f5fd5c16cfe3d95c9b5d9f55dfc3d16cfe3d9ac9b2bbe9e976db03a3f0f42e9fc7d2b93abd0ab5bf80d83b0b67f1ec2a4d9f55dfc16cfe3d95c9b5d8a5adfc3d16cfe3d9ac9b35be9e976db03a0f47e2e9fc7d3593a8169577f1fc7b1e9367f577d3d2ecfed6fa7a6d81d1f87a3f174fe3e9ad5c9d5eb740f9fc3f3f8be6b155701b0a8761516c2ad6ae0366b0ecae2d9ec2a4d855fd5c06cfe1d8545b35aa9e8f65726d76157f6b01b0a8767f16caed27a3d9ac9b2bbe9e976db03a3d0f47a2e855ad5c1516cd6aa7a3d8549b0ab5ab82a2d9ad54f47b2b936bb0aabb582a1d9fc5b2bb49e8f66b26cd6aa7a5db6c0e9ac3d2b8ba7d1e93a157f570545b0ab5ab8ae2d9ec2a4d9fd54f4bb0aabbf82a1d9fc5b35aa9e8f66b26caefa7a5db6c0e9fc3d1e8ba156b570f49b3faa9e9767d6b553d36c0e9fdac3d2b8ba7d2b93abd0abfb582a1d8545b0aabb58d61d95c5b3d8549b0aabbf8fe1d8545b35aa9e8f65726d767f693d36c0e8f43d3f8ba15576b0f49b3eb5aa9e9767f693d36c0e9ac3d3fab8ba7d3593a157f570545b3eb5aa9e8f63d26caefa7a5d9adf4f4db03a7f0f4fe2e9a4fd54f47f57174fa6b572757add2b83e6b155701b0a8761516cd6aa7a3d8549b3faa9e97683553d36c0e8f43d1e8ba693f553d1f47a4e9f4fd54f4572757a833f553d145fc5d35ab959e8fa516b274feae567a5eb7506ae0f8fcae2ad6036150ec2a2d95da4f47b0a9363f553d0992a9e97215573640d9fc3b0a8b66b553d1ecae4daecfed27a6d81d1e87a3d174aa7ed27a3e8f49d1eaa9f84c954fcb90aab9b206c2a1d8545b35aa9e8f61526cfeaa7a5d9fda4f4db0a83a657f0f47a2e9ad5cacf47d32ab93abd3e9fb49e8d64e9fdacacf4bd6ea05ac1f349faa9e87a2e9ad5cacf47d1e93a6b572b3d2f4aed6567a6e9ad5c1f1f97cfe57157f01b07616c7a3d8549b2b8abf87a1d85b1e8f67d3d26d766b157f03b1e8b63d1ecfa7a4d9fdf4f4bb6d81d07a174fe3e8f49d0aabbf82d9fc7b1f936577d3d2ecfefa7a6d81d1f87a174fe3e9fcacf49d5e9ac55fc0ec2d9fc7b1f9367f7d3d2ecd6fa7a6d81d07a3f174fe3e9fcacf49d3595abbf97add3c83e7f0fcfe2f95c55fc06c2a1d8545b1faa9e84c9ac54b90aab9b206cd61d95c5b3d8549b2bbe9e9766b7d3d36c0e8f43d1e8ba3d553f099358a97215573640d8543b0a8b66b553d1ec7e4d9fd54f4bb3fb49e9b615074f2d61e9e55c5d3e8f49d3e9faa9e87a2e9fd5cacf47d2b959e93abd349fbe9e8fe2e9fdacacf47d35959e93a577f2b3d2f5ba6d7f07cfa7eaa7a1e8ba6b572b3d1f47a4e9fd5cacf4bd2bbf959e9ba7f5707c7e7d3f693d0f43d1e8ba576b2b3d1f47a4e95dfcacf4bd3fb5959e9ba7f6b07c827e567a1f97cfe9f5fb7e00830608 (by decide +kernel)
def sp73_6 : Node := ⟨2,0xfe50,0x1610,0,0x4,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_6 : Done 3 4 7 sp73_6 := certify (s := sp73_6) plain 0x141ab84c8b91b206c1d85b1e8f626c7a5d8f4db03a0f42e955fc7d13a556b2f4d2ae6e81f07e17cd6ae1322e46c81b07616cdad6ae0b67b1363d2ec7a6d81d07a174dad6ae1366b2ecae6d81d2b87a53174fa274aad65e9a55cdd03e6b0fcae2f9fc4fa0d5c2647a5c8d90360ec2d8f47b136817f5705b1e8f63d26d763d36c0e83d0ba557f1f44ea05fd5c16cae3d89b40bfab87a4daecae6d81d2b87a174aafe3e94c9d5e9f55cdd03e7f0fc2f9ad5c2647a5c8d90360ec2d955ad5c3d16cf626caafeae0b657553d1ec7a4daec7a6d81d1e87a174aad6ae1368357553d2ecae6d81d3587a53174fa274aafeae0b6556b571ec4d9fd54f4bb2b9b6074fe1e85d3faab5ab8fa532757a69573740f955ad5c06c7a1d85b2baa9e8f626caeaa7a5d8f4db03a3d0f42e955ad5c26caeaa7a5d95cdb03a553d0f4a62e9f44e955ad5c26caeaa7a5d95cdb03a553d0f42e955ad5c7d2993abd15ab9ba3d07c7e5717cfe5727d7e816b0991723d3640d83b0b63d1ec4d8f4bb41bfb581d85b1e8f63d26c7a5db6c0e83d0ba697f1f44e9f5acbd41bfb581d85b358f626cd65da0dfdac3d26cd65db6c0e83d358ba697f1f4ce4e9f5acbd6e81f07e7f17caed61322e47a6c81b07616cd2aed60765716cf626c7a5d9a5fdac0ecd62d95da4f47b1e9363d2edb60741e8f45d34abb584d9acbb34abb587a4d9acbb6d81d2b87a57174fa274aad65e9a5fdac0ec7a2d9a55dac7b1366b2ecfed27a6d81d07a7f174fed2aed63e99c9d3eb597add03e6b0fcd2aed60360ec7a2d95da4f47b1363d2ecd6d27a6d81d07a3d174d2aed61366b2ecd6d27a6d81d3387a553d174fa27456d65e9a55dac26cd65d9ada4f4db03a0f4d27a2e9a55dac7d3393a2b6b2f5ba3d07cd61f97cfe6b27d07027a0f22647a5c8f4d90360ec2d8f47b1e9367d577f03b0b63d1ecae4daecfad6fe07616c7a3d9ac9b2bbe9e976db03a0f42e955fc7d1e93a7d7f5705b3f8f63d26caefa7a5d9f55dfc3d16cfe3d9ac9b2bbe9e976db03a570f42e955fc7d2b93abd3eb5bf81d85b3f8f63d26cfaaefe0b67f1ecae4daecd6fa7a6d81d07a6b174d2fe3e9ac9d40b4abbf97add03e7f0fcfe2f9f5ad5c06c7a1d8f45b35aa9e8f63d26cfeaa7a5d9fda4f4db03a3d0f47a2e955ad5c3d16cd6aa7a3d8f49b35aa9e97657693d36c0e9ac3d2b8ba7d1e93a557f570f45b35aa9e8f63d26cfeaa7a5d95df4f4db03a7f0f47a2e9a4fd54f47d2b93abd2abfb587a1d8f45b2bb49e8f63d26caefa7a5d9fda4f4db03a3d0f4fe2e954fda4f47d3593a557d3f3d2f5ba5707d06aa7e7a1fa05a4fcf45f3f9f55dfc06c1d85b1e8f63d26caefa7a5d9adf4f4db03a0f42e8adfc7d1e93a7d577f05b3f8f63f26caefa7a5d9fdf4f4db03a7b0f42e8adfc7d2a9e93abd3eabbf82d9fc7b1f9367f7d3d2ecd6fa7a6d81d07a7b17456fe3e9a4f49d3595abbf97add1e83e7f0fcfe2f9b5f4fcf47f4fafdbf00 (by decide +kernel)
def sp73_7 : Node := ⟨3,0xfe80,0x1600,0,0x7e,0x7e⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_7 : Done 3 4 7 sp73_7 := certify (s := sp73_7) (push p73_2 (push p73_1 (push p73_4 (push p73_5 plain)))) 0x81f81780fa05b60d4c05c1b85736bd8ee25d02ce5ba0d4cd7072164f23c89932972513640d83b0b683816d7b1ec4da0db6059c831ec4daed02db067aaa6d81d07a1750702da7efa3e89d41b6c09fb497a816d833f553740fa0c3f408be816d83530576d1dc4ba059cb741a99ae0e42cb68f2264ca5c944d9036650eca22db68f626cdb06aace14936bb41b69eaa9b6074ca1e9445d6d1f44e9b604fda4bd36c19faa9ba07cdb06aed22883e3f36c0b5aa8ca0f8fca5b43f2f9fcda4f9b6060d4c15cdaf63b897812dd06a66b8390b2791e44cc0972513640d9e43b0b66d83557b1eca24dc097683813d5536c0e9e43d0ba816d3f7d1f4a24ec097a81833f553740fa060d5df45107c7e8117d02db06a612f025b8f54cd7072165b479133025c944d903681670eca22db68f65126e04bb369eaa9b607502ca1e9445d6d1f4a24ec097a833f55374a20f9b4a60d4c15db47712f025b8f54cd70a872165b479133025c944d903683530eca22db68f65126e04bb299eaa9b6075067a521e9445d6d1f4a24ec097a833f55374aa0f8fd02ce7aaa2f9fd02dafeaa3c83e3f29810fcf6da7aaa3fa7d7e6d8381670370ae6d7b1dc4ba059cb78335c1c8593c8f2264ca5cc19b206c1d9e45b36c0b4bd8f66526d0702ce418f6556726d77066d81d07a7917506da7efa3e9949d41c09fb497b066e81f4187e83816b7d1941f2fa0db6059c25c7ace5bc19ae0e42cb68f2264ca5cc19b206cca1da0d4c5b6d1ecca4da0d5ca59cbb8336c0e9943d41a88bada3e9949d409fb497b066e9941f41a99eb487e6d298167037148aeda3b8971eb396f066b8390a8b2da3c89932973066c81b32876816716db47b329366b29672ee0cdb03a650f5027a522eb68fa65275027ed25ec19ba6907d06a67ad21f97cfe836d7f691e41f1f94c18be7b6d3d691fd3e6d8183530571ebd8ee2925e04b78335c1c8593c8f226604b9833640d9e43b3c8b68357297b1ed06a64dc0977066d81d3c87a79174da7efa3e9b60d449d812f60cdd3c83e83533d7d0fd02ce7afa2f9b4a60d4c2915db4771492f025bc19ae0e42cb68f226604b9833640d9ed9c3b3da98b6da3d99d4c9b812ee0cdb03a79650f4f2a22eb68fa6d655127604bd8337502da0f8f4a60d4c165b479133025cc19b21506d06a61d9ed4c5b6d1eccea64dc0977066d8a41d419e9487a7951175b47d36b2a893b025ec19ba57835507c7e3d298167054596d1e44cc0973066c8541b3db3876816716db47b29b3937025dc19b629074f2ca1ea04f4a45d6d1f4daa2ca4ec097b066e9ae05a41f41c0b69f9487e5f3fa04a5b5ec0dc2b8f5ec77369492f025bc19ae0e42c9e4790a933025cc19b206cf21d9e45b3f94bd8f66d7b26e04bb8336c0e9e43d3c8ba6d3f7d1f4da7a524ec097b066e9f41f41a99ebe87e81673d7d17c7a52daf60b2da3c85499812e60cd90a836677b0eca6f62db68f66d7b26e04bb8336c520e995e43d28bc8bada3e9b4f4a49d812f60cdd3fb6be83e83816d3f290fd0702da7e522f9fd3ebf6fc001003c19a6430a458622d0643 (by decide +kernel)
def sp73_8 : Node := ⟨4,0xfe00,0x1600,8,0x1fe,0xd0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_8 : Done 3 4 7 sp73_8 := certify (s := sp73_8) (push p73_7 (push p73_6 plain)) 0x400d6ae000815b5ab80007d02db06ae1322e46c81b07616cdafe3d89b40b5976835736c0e83d0ba816d7f1f44e9b605acbd36c1ab9ba07c1f85f41c0b69e80e83d0ba83816d3d01d3387a53174fa274db02d65e9b60d5cdd03e576b0fcd6ae2f9fc4fa0db604f40741e85d40b6bf8fa27506db027a03a7b0f42e9a54dfc7d2993abd40c1ab9ba07caefe1f85f41c0b69e87a1e85d41c0b69e8aed61e94c5d3e89d41b6c09e8aefe1e85d3fc0b6b5ab8fa532757a6d83573747a0fa05b60d5c16cdb06aa7a3d89b40c1aa9e9766d5736c0e8f43d0ba816d6b5709b29c1aa9e9766d5736c0e9b4f43d298ba7d13a6d81835709b812ed02ae6d81d409e87a17502db0682a67a41aa9fa9b5ab87a53174fa532757a2b8357374a60f8fcd6ae2f9fcfeae4fafd02db067a03a0f42ea0db5fc7d13a83816b2f502db067a03a0f4f62e9559dfc7d3393a557b6b2f5ba07c1f9adfc5f40c1b69e81e8f45d40c1b69e8ce1e9ad5c5d3e89d36c0b597a816d833d03d35bf8ba7f836d576b1f4ce4e955edacbd6e8f41f2bb587e836d816b03b409f8b66d81693d1ec4d9b5acbb41c0b49e9b60741e8f45d41b6abb584d9b5acbb33c0b49e9b6074ce1ea05b4f45d3e89d15c0b597a6d83816b09b41b5977066d81d07a833d17506db0282ce7a40b49fb3abb58ba7d3393a812b6b2f5ba6707caed61f97cfe7f6b27cdb07027a07a17502dafe3e8f49d36c1c09e8f61e85d34a9bf8fa7f572757a6d81833d03d3d8ba55677f1f4fed64ea0e055dfc817f1ed06a64dc0977066d81d3d87a7b174da56fe3e9ae060d5c9d5eb747a0f95dfc3f35bf8be83816d3d0f43d1e8ba83816d3d15dac3d35ab8ba7d1e93a836d813d15dfc3d1e8ba816d8341533d1f4feae4eaf502db067a1e87a6b7f17506db0282ce7a3e9fdac9d41c0b6be9f9e97add41ab83e816d835701b419f8765316cdb06aa7a3d94c9b40c1aa9e9764153833d36c0e8f43d1e8ba6d8341533d1f47a4ea060d54fcf4bd36aac19f80da0cfc3b298b66d83553d1ecd6a64da060d54f4bb8336c0e8f43d2bbf8ba83553f3d1f4aed64ea0d54fcf4bd6ea0d5c1f1fa0db605ac06cce1da04fc5b36c0b49e8f66726c82cf027a5da0e05a4f4db03a3d0f47a2e9b605059cf47d1e93a6d69813f01b33876813f16cdb06aa7a3d9ad4c9b812ed0702d27a6d81d2bbf87a3d174db06aa7e7a3e9ad5c9d5ea0e05a4fcf4dd40b583e6d83533d1acb92b9b23d06d067e1da04fc5b36c1aa9e8f66b5326d0306aa7a5da0e05a4f4db03a3d0f47a2ea0d54fcf47d1e93a83553f3d2f502d27e7a6e9b4adad5c1f1f97cfe83816d7f03b0b66d7f1ecda7e4da05b5f4f4bb41b6be9e9b60741e85d15b6bf8fa3d2750702aefe0b6817f1ecda7e4dc09767b6d7d3d36c0e9ec3d0ba6d2b7f1f4faa67a4eaf50306dafe0b6837f1ecda7e4d9edb5f4f4bb8336c0e83d3d8ba6d2b7f1f4face7a4e9ae0e04ad5dfcbd6e9ec1f2bbf87e6b7f17d0702dafe036670eca62d905edb4f47b369f936816d7d3d2ed06dafa7a6d81d1e87a3d17502fada7e036670eca62db68f66d3f26cdb06aa7a5d9b605a4f4db03a576b0f4d6ae2e9f47a4ea05b5f4fcf4bd41b6be9f9e9ba6d7f07cdb06a67a36b5972573647a0da0cfc3b298b66d83553d1ecda7e4da060d54f4bb41b6be9e9b60747a1e8f45d41aa9f9e8fa3d27506aa7e7a5e9b5f4fcf4dd3695bfab83e3f36c0b39e8daae6c8f41b33876813f16cdb02d27a3d9b4fc9b40b6be9e9768381693d36c0e8f43d1e8ba81693f3d1f47a4e9b5f4fcf4bd40b49f9e9ba6d2b7f6b07d06aa7e7a1f97cfe9f5fb7e0008108b0c00f0e (by decide +kernel)
def sp73_9 : Node := ⟨2,0xfda0,0x1520,0,0x1c,0x1c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_9 : Done 3 4 7 sp73_9 := certify (s := sp73_9) plain 0x11f94c1ab8007e530702da000441c0b68a84c8b9289b206c1d85b41abbc8f626d06aeca5da0d5d44db03a0f42e95de47d13a81656b2f506a2ae6e81f07e17d0702da2a0a972513640d83b0b683816d1515cb9289b206cca1d9445b3d89b2bb2976575136c0e83d0ba83816d1515cb9289b206c1d85b6d1ec4d8a5acbb14ab9b6074ca1e9445d3e89d32b597a51573740fa0d5d94174aa2ad63e8fcdd0a83e3f0aab8a22e9a4555c7d1f97a1507c2ada1f97cfe1527cdb022a0f22642a5c944d90360ec2d95de47b13683815715099812e4a26c81b3c87616caef23d9449b5d95d44db03a0f42e95de47d0a93a83815715099812e4a26c81b07616c82f63d89b812ec52ae6d81d3c87a174aefe3e9449d5e9455cdd03e83577909d2a8abf97a3f3742a0f8fc2a2fa0d5c542642a5c944d9036150ec2d9b60d5c5406cd62a1d9445b3d89b40c1ab8a80d9fc543b0b66d83571501b3594ab8a8765116cf65126d76575136c0e9e5943d0a8ba6d83571501b0a87616db47b136816d83571505b6d1eca24daec52ae6d81d3cb587a51174fa152750306ae2a036150ec2da05b60d5c545116cf626e04bb14ab9b6074cafe1e8545d40b6c1ab8a82db68f61526e04bb14ab9b607502fecaae1e9445d3e9449d5e9455cdd0a83e83571501b0a87616cd652ae2a3d89b3f94ab8a976575136c0e8a4543d0a8ba6d83571505b6d1ec2a4d9aca55c54bb14ab9b607506da822a1e9445d3e8549d40c1ab8a82d9aca55c547b0a937025d8a55cdb03a838141150f42a2e9560d5c541516db47b0a937025d8a55cdb2883a555741150f4a22e9f4a24eaf4a2ae6e9441f1f8555c5f3f8555c6d51274fa2aae5e8541f0ac087e15571fd3ebf36c18a83c8990a97257153640d83b0b66b791ec4d9ad94bb41c0b58a84c994b9833640d83b3c8b66b791ecca4d9ad94bb6d81d07a174d6f23e8549d32b597a83816b1509932973066c81b07616c82f63d89b14b5977066d81d07a79174d6fe3e9949d32b597add03e150fd02d6f213a3f2f4d22afe6e8541f2fa05ac542642a5c95c54d90360ec2a2d9b605ac5406cca1d95c545b3d89b35b297683816b1501b0767f1516cdb02d62a036650ecaed6522d9ecca4d9ad94bb6d81d0a87a7951174db02d62a0360ec2a2db68f626c52d65da0db605ac540ed02d62a2db68f66526c52d65db6c0e9943d3cab8ba7d0a93a656b2f50702d62a0360ec2a2da0db605ac54650ecd2ae2a2d9ec4d8a5acbb8336c0e8543d28bf8ba836d816b1503b0a8b6da3d8549b14b5977066d81d3287a837f516b0fc3d2e9f4ca4e995acbd6e8541f0ab587e816b1501b0761516cae52d62a3d89b35b29767f296b1536c0e8543d148a8ba6d816b1503b0a8b6da3d8549b14b597657296b1536c0e9943d40b6a08a8ba7d0a93a656b2f50702d62a0761516cae52d62a3d8549b14b5977066d81d0a87a81834115174d302d62a0a8766b1516db47b0a936296b2ee0cdb3283a650f4d2d6822a2e9f4ca4e995acbd6e9941f0ab587e5f3f855ac6d65274fa2ad66e8541f0ac18be156b1fd3e8357150990a97257153640d83b0b67f791ec2a4da05b5fc5406cf21d85b3fbc8f683575126d76836d7f1501b0767916cfef23da05ad949b40b6bf8a80d9e43b3c8b67f791ecaefe524daedb60742a1e8545d2bbc8fa655127502dafe2a0360ec2d905ec7b0a937025da0e05b5fc540ecf22d8a5fc7b29bfb2937025db6c0e9e43d0a8ba797f1f4caae4eaf506dafe2a0360ec2d905ec7b0a93683816d7f151e43b0b6297f1eccefea24daee0cdb03a150f4f22e9e5fc7d28b593a83816d7f1503b0b6417b1ecda2a4dc0977066d81d3c87a79174f2fe3ea0dad45fc3f0f47e2e9fc7d4eaf5ba1507c2afe1f855fc5f41ab8a80d8543b0a8b66b2957151ec2a4d9fca55c54bb3fb5948a9b6074f2ca1e9e5445d41c0b6a08a8fa655127506db02822a5ea05b60d0454dd41ab83e835729150541d148a87a7951174db06ae822a3e995449d40c1aba08a97a298357150549b41aba08a977066d8541d148a87a7f5117506da7e822a3e945ac9d41c09fa08a97add41ab83e3f40b5948a82a0e9e5943d148a8ba6d816b41151f4a2ca4e9aca55c541526e04bb40b5a08a9b615074feca1e8a4545d40b69fa08a8fa65572757a83816b411537502d60f95ca45415074522a1e8a4545d149fa08a8fa2915274527e822a5e8a4fd0454dd14a08a83e3f2f9fcdafe2a0360ec2d9fde47b0a93657297f152ecd652fe2a6d81d0a87a15174aef23e8a4549d40b6bf8a81d85b20bd8f66d1526e04bb2b94bf8a9b6074f21e8545d3cbf8fa6d8141152757a836d7f1503b0b6417b1ecda2a4d95ca5fc54bb8336c0e8543d3c8ba797f1f4db06822a4e9f5b5fc54150ec2a2d905ec7b3f8a937025dc19b679074f21e9e45d3cbf8fa7d7f41152757add3c83e157f0fc2afe2f9b5fca45415074caf21e945e45d3594ab8a8da2a4d9fca55d0454bb3f94b5a08a9b615074f2d61e9e55c5d3e8a4549d40b6bfa08a97a836d7f4115374dafe0f95ca45415074522a1e8a4545d149fa08a8fa2915274527e822a5e8a4fd0454dd14a08a83e3f35948a82a0e8a4543d148a8ba293f41151f4522a4e8a4fd0454bd149fa08a9ba29411507c7e52822a1f97cfe9f5fb7e008b061f94c1c0b6800822b0702da000608 (by decide +kernel)
def sp73_10 : Node := ⟨2,0xfdc0,0x1540,0,0x3c,0x3c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_10 : Done 3 4 7 sp73_10 := certify (s := sp73_10) plain 0x26b2b570020d4c0e42c8791322e4a66c81b07616cf63d89b349765536c0e83d0ba6d3f7d1f44ea04fda4bd419faa9ba07c1f85f36c1a982c9b45479132552e4a66c81b07616cdb06a60b2da3c8992a972533640d9543b298b67b136692ecaa6d81d07a174db06a66d1e44c954b9299b206c1d85b6d1ec4d9a4bb2a9b6074ce1e94c5d3e89d409fb497a833f553740f8fda43f1faa8be7f13e8183530590f226502da2a5c94cd90360ec2d9ec7b1368183530590f226604b9299b206caa1d85b3e8f65326d765536c0e83d0ba6d3f7d1f44e9b6060d4c26604b9299b206c1d85b3d8f626e04bb2a9b6074f61e85d1fbe8fa532757a833f553740f8fdf43f0be816d8353099368a972533640d99c3b0b66d693f5501b2bb48765316cf626d02fa7eaa036577d0ec2d9f55dad547b29936bb2a9b6074d21e85d36b49faa84da05b5a4fd54bb2a9b60747ed21e94c5d3e89d40be9faa82d9b5a4fd547b137025d954db03a3f7d0f42e9b5a4fd547d2993abd1faa9ba2b07d02db06a61326d152e4a66c81b41a987616cdad27eaa3d89b40be9faa82d95da4fd547b29936bb2a9b6074822a1e85d36b49faa8fa27502fa7eaa5e8fd54dd2983e3f1faa8be7f1faa93ebf41c0b382c879132552e502da2a6c81b07616cf63d89b349768381670590f2264ce5cc19b206c1d9a45b3e8f66726cd25db6c0e83d0ba6d3f7d1f44ea04fda4bd36c1c0b384c99cb9833640d83b0b67b1ec4d9a4bb8336c0e83d3d8ba3f7d1f4ce4e8fda4bd6e81f07e3f7d17d06db02ce132552e502da2a6c81b0765316cdaaa7ed2036550ecaeaa2d9ec4d9a4bb41be9fb480d83b29be8b67d6b57691ecce4d9a4bb6d81d07a55174daaa7ed2136692ecfad6aed26d81d3387a3f55174fa2747ed25ea0db6059d066c81b0765316cdaaa7ed23d89b34977066d81d07a3f7d174daaa7ed23e99c9d1fb497add1583e3f690fd06db02ce132672e502da2a6c81b076816716cdaaa7ed23d89b34976837d3f6903b41c0b3a0cd90365b35aa9fb48f66726cd25db6c0e83d208a8ba6d553f691f44e8fda4bd41bfb5959ba6707c7ed21f97cfe3f6927d0702daf6132836d152e4db022a6c81b07616cf63d94c9b40aa9fbe80d9543b0b67d1ecaeaa4daed06d27efa0360ecd22d9f47b29b49367f69577d2edb60741e85d1fbe8fa5527502fa7eaa0b67b1eca64dc09767f69577d36c0e9ec3d0ba3f7d1f47eaa4eaf50702daf6833640d83b0b67b1ecce4da0e0554fdf47d1ecceaa4daee0cdb03a0f4f62e8fdf47d1fb493a81577f2b2f5ba2b07c7efa1f8fdf45f41c0b68a8da2a5ca0d5454d9036670eca62d9b5a4fd54575516cf65326d02fa7eaa298b67d576b551ecaeaa4daed06fa7ed233876537d16cfad6aed23d94da49b2bb4bfaa976db03a690f4aa2e9b5a4fd547d2a93a817f572b2f506fed6566ea0d541f419faa8a62d9a4fd547b29936817d3f552ed06fad27eaa6d81d208a87a55174d27eaa3e9549d3fab9597a7d6b572b37506aa0f8fcd702d22a036670eccf022a2d954fda47b33936817d693f552ed06fa7ed235aabfb4976db03a690f4822a2e954fda47d3493a7d6b572b2f4fed6566ea05a41f349faa8cea64d9f5a4fd54bb3eb49faa9b6074822a1e904545d35ab958fa6d274d6ae565e95dacacdd35ab9583e3f2f9fd0702daf6132836d152e4db022a6c81b07616cf63d9b5ec9b40aa9fbe82d9f47b3e9faa936bb41b49fbe81d9ec5b3e8f67d3f6926cd2feaefa5db6c0e83d0ba3f7d1f4822a4ea055dfcacbd41b5bf959ba7b07c7efa1f8fdf45f3fb6be8a80d99c3b298b66d693f551ecf6da2a4da05f4fd547d3f5526d76837d3f691f4fda49b3fb4abbe976db03a7d0f4fa2e9b5ad5cac7d208a93a577f2b2f4d6fe566e9b5f41f41b6bfaa8a82a0d94e0c543b298b6693f551ecf6da2a4d9f4fd54bb34be9faa9b6074822a1ea045d35ab958fa4115274feae565e95dfcacdd3fab9583e3f40b6bfb48a82a0d99c3b33c08a8b6553f691ecf6da2a4d9a5f4fd54bb3e9fb487eaafed25db6c0ea0c3d208a8ba576b2b1f4822a4e95dfcacbd3fb5959ba7f6b2b07cfad6ae561f97cfe9f5fb7e003d2b83816d000222c1821a6148b (by decide +kernel)
def sp73_11 : Node := ⟨2,0xfca8,0x1428,0,0x6,0x0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_11 : Done 3 4 7 sp73_11 := certify (s := sp73_11) plain 0x10a84c8b91b206c1d85b148f626c525d8a4db03a0f42e9e47d13a3f652f47ea26e81f07e17cda2a1723640d83b0b66d150b91b206c1d8545b3d89b149762936c0e83d0ba6d150b91b206c1d85b368a85c8d9036150ec522d9ec4d994bb289b6074ca1e9445d3e89d1fb297a3f513740f95d94174aa7eca3e8fcdd03e3f35a881e8545d349fa88fa3f2f40f904543f2f9fc4f8542642a5c8d90360ec2d8a47b13681150990a9723640d83b0b6291ec524daec526d81d07a174f23e89d408a84c854b91b206c1d85b3c8f626d022a133025c8d9036150ec2d9e47b14936bb289b6074f21e85d3c8fa512757a3f513740f95de4274aa7ef25e8fcdd03e3f0be6d15054b91b206c2a1d85b368a82a5c8d90366d150ec2a2d9ec4d954542642a5c8d903681150ec2d95454264aa2a5c854d903655150d90363b148b67b14936bb149b6074ca1e85d368a82a5c8d9036150ec2d9b55454153640d9b4543b148b67b13655150992a8a972153640d954543b0b6575515054d9036574155150ec522d9ec524daeca26d81d2bbcb287a51174fa274aa2a132152e46c81b0a87616caa2a13257152e42a6c81b2a8a8762916cf626d02aa2a0a9b206d022a1d85b2baa8a82a6c81b2ba0aa8a8762916cf62926d765136c0ea05943d0ba3f5515054d9036150ec2d8fd5454153640d954543b148b67b1363f5515054d903655150ec2d95d5504547b14936bb20a89b6074ae2a1b216cd2ae2a3d89b2a9fa08a9764136c0e8f4a22e9f4a24eaf47ea26e81f2a8a86c81b0a87616cae522a3d89b2b948a9762936c0e8a4543d0ba3f551501b0a87616c7eaa2a03657150ec522d9ec4d8fd545406cae2a1d85b2b94a08a8f62926d765136c0e95504543d288ba7d0a93a3f551501b0a87616c7eaa2a03657150ec522d9ec4d8fd545406cae2a1d85b2b94a08a8f62926d765136c0e95504543d0a8ba553f41151f4a24eaf47ea26e9441f1f8fd445f3f9fd440f43e9449d3e9fa897a07c822a1f8fd447f4fafc2a1322e42a6c81b07616c523d89b14976831509917269153640d83b0b6291ec524d8a4bb6d81d07a174f23e89d1fb297a83150991726b153640d83b0b6791ec4d994bb418a84c8b9833640d83b0a8b6791ec524d994bb6d81d07a79174f23e9949d1fb297add03e0fcd6f213a2f4d27ef26e81f2f9b4542e42a6c81b0761516cda2a172153640d8543b2a8a8b67b136292ecd22a1322e4d22a6c81b076831516cd22a1322e4d22a6c81b0a876156b2916cf62926c525db6c0e83d288ba6d150b90a9b206c1d8545b368a85c854d9036150ecaa2a2d9ec4d994bb348a84c8b9348a9b206c1d9a4545b35b48a82a5c9a454d9036290eca6d6522d9ec524d994bb6d81d3287a577951174fa2747eca5e9a4542645c9ac54d90360ec2a2d9a4542645c9ac54d9036150ecda822a2d9ec4d994bb41b48a85cc19b206c1da0c545b35b48a82a5cc19b206c521d9edaca45b3d8a49b32976db03a0f506a22e8fda4542e4d62a6c81b0761516c7ed22a0a9726b153640d8a43b36a08a8b67b13641652ec7ed22a0a973066c81b076691516cd6d2822a3d8a49b20b2976db03a650f4d62a1726b153641d955ac547b136412ecf2d6a26d81d1f87a5d3e9949d1fb297add03e3f650fcd22a172153640d83b0a8b66b29151ec4d8a4bb35948a9b60741e8a4545d1fb48a80d83b0a8b63f691501b0a8766b1516cf626cca5d8fda45406c1d9ac545b3594a08a8f62926cca5db6c0e9943d34a08a8ba7d0a93a3f652f47ed22a0360ec2a2d8fda45406c2a1d9ac545b3d89b329763f691501b0766b1516cd652822a3d8a49b32976db03a150f4d2822a2e9a4fd04547d3293a3f652f5ba6507c7eca1f97cfe7f6505d0fa65274fa7eca6e81f208a8be3f651fd3e150990a972153640d83b0b6291ec2a4da04542642a5c854d9036150ec2d8a47b33a8936bb418a84c854b93e8a9b206c1d8545b148f6536526c522a0f215264fa2a5c9f454d9036150ec2a2d8a47b0abf94936bb6d81d07a174f23e995449d408a84c854b90a9b206c1d85b3c8f61526d022a0a933025c854d9036150ec2d9e47b33a8936bb41c08a82a4c9fc54b93e8a9b206c1d8545b3c8f6536526d07022a0a933025c9f454d9036290ec522d9e47b29bf94936bb6d81d3c87a174f23e95d95443f1f53abd418a84c854b93f8a9b206c1d85b3c8f61526d07022a0a9327d152e4fe2a6c81b0a87616cf23d99d449b5da0c54152642a5cc19b206c1d8545b3c8f6536526d03062a0a9327d152e60cd9036290ec522d9e47b33bf94936bb6d81d07a79174f23e9ad449d1f8a83c854993f8a9727f153640d83b0b67b1ec2a4da0e04541526604b93f8a9b206c521d85b3d8f6675126d76818315054993f8a973066c81b0762916cf63d94d949b3fbea08a976db03a790f4f22e8fde47d3e9f8a8fe2a5c9fc54d907616c823d995fd44bb32bfa89b60747e1e8fc5d1f8fa9d5eb740f8fde43f1fbc8be6d15054b90a9b206c2a1d8545b368a82a5c854d903669150ecaa2a2d9ec2a4d95ca454152e42a6c81b3e8a8761516cae522a3d99d449b5d9aca454152e4d22a6c81b0a8767d1516cd6522a3d94d949b3f948a976db03a650f4a22e8fd5454153640d8543b0a8b66b551501b348a876551516cf61526c7eaa2a0a9b206c822a1d8545b1f94a08a8f6675126d763f6915054b9348a9b206c2a1d904545b1f94a08a8f6536526c7e52822a5db6c0e9e5943d2bbca88ba7d32a893a3f5515054d9036150ec2a2d8fd5454153640d904543b2a8a8b67b0a9367f551501b3e8a8761516c7e52822a3d99d449b5d8fca45415264ae2a5c9f454d9036150ecfa2a2d8fca504547b29b29363f2941152edb6074feca1e9e5445d1faa8a80d8543b0a8b6293f41151ec2a4d8a4fd0454bb149fa08a9b615074827eca1e904fd445d3e994fd449d5e9a4fc54152e4d62a6c81b0a8761516c7ed22a0a9726b153640d9a4543b208a8b67b0a9363f2915054992a8a9727f153640d9f4543b0a8b63f2941151eccea24daecfed22a036150ecfa2a2d8fca504547b29b29363f2941152edb6074f2ca1e9fd445d1fb48a80d8543b0a8b6293f41151ec2a4d8a4fd0454bb149fa08a9b615074d6f2ca1e904a4fc5d3e9ad449d1fbe8a80d8543b0a8b6293f41151ec2a4d8a4fd0454bb149fa08a9b615074feca1e9fd445d1fa08a8fa41293f2757add208a83e3f2941150fc7e52822a2f9fc2a0a932152e42a6c81b07616c523d8549b3f948a9767f291536c0e83d0ba791f4522a4e8fdf45406c1d85b3c8f61526c7efa2a036150ec2d9e47b3fa08a936bb1fbe8a80d83b0a8b6791ecfe822a4d9fca50454bb6d81d3c87a15174f23e9f504549d5e8fdf45406c1d85b3c8f61526c7efa2a036150ec2d9e47b3fa08a936bb1fbe8a80d83b0a8b6791ecfe822a4d9fca50454bb6d81d0a87a79174f23e9f504549d3e9fa08a97add3c83e3f790fc7ef22f8fca504547f4fafdbf00 (by decide +kernel)
def sp73_12 : Node := ⟨5,0xfc00,0x1400,8,0x3fe,0xf2⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_12 : Done 3 4 7 sp73_12 := certify (s := sp73_12) (push p73_11 plain) 0x800fc00043f00040a4fc00293f00010a4fc004183816d3f00010405104fc00413f001060e05b4fc0008108b0c149f800527e0002149f801160c103f29000fca400043f290002007b0d160c293f8355000fca60e05b4000483816d15099172513640d83b0b683551ec4d95594bb34a89b60741e85d40b6bc8fa2747ed25e8fd54dd03e0fc2fa0e05b454152e4a26c81b07616d0702da2a2a972513640d9543b288b67b13655652ecd2a26d81d07a1750702da2a2a972513640d83b0b6da3d89b33b4976535536c0e9943d288ba7d13a3f692f47eaa6e81f41aab280e9943d0ba3f691f47e6e8541f1f85554511747eaa3e8fcbd0a83e156d0fcbe7f0a93e6d8115079132152e4a26c81b07616cf6aa3d89b41c0aa8a84cc0972513640d9543b0b679551eca24daecfaa26d81d07a174aa7ef23e8549d41c0aa8a84cc0972513640d83b0b67b551ec4dc0976535536c0e9e43d0ba3f7d1f4a24eaf47eaa6e81f41aabc80e9e43d13a3f7d2f47e6e8541f1f8545f41aa8a84c854b9289b206c2a1d85b36c1aa8a80d9a4543b288b67b1368183551501b3e8a87616d02db06aa2a288b67b28936bb34a89b6074f2ca1e8545d36c1aa8a80d8543b0b6da3d89b40b6c1aa8a82db68f65126d76535536c0e9b5e5a43d288ba7d0a93a8183551501b0a87616d02db06aa2a288b67b137025d94d54db03a81657d0f42a2ea05b60d545416db47b0a937025d94d54db03a693f550f4a22e9f4a24eaf47eaa6e8541f41aa8a80d8543b0b66d8355151445b3d89b40c1aa8a82d95e0d54545116cf65126d76415136c0e8a4543d0a8ba6d83551505b6d1ec2a4d95e0d54541516db47b28936bb29aa9b6074daaa822a1e9445d3e8549d40c1aa8a82d95e0d54545116cf61526e04bb29aa9b607502aa822a1e8545d349faa8a82a4dc0976535536ca20e8fd5504543d288ba7d2893abd1faa9ba5107c7e155517cfe15551b5449d1faa97a1507c2b021f855547f4fafcdb062a0f22642a5c95454d90360ec2d9eda47b1367d652ed0702d22a132652e60cd90360ecd22d9e5a47b329367d652edb60741e85d349fbc8fa152747ed25ea0e05a454264ca5cc19b206c1d85b3db48f626cced25dc19b60741e9e45d1fbe8fa652747ed25eb740f8543f40b4bc80e9e45d13a3f2f47efa6e8541f2fa05a4542642a5c95454d90360ec2a2d9b605a45406cca1d954545b3d89b2ab29768381691501b0767d1516d06db02d22a328766d816b2916cf66526cfaca5db6c0e8543d3ca88ba6d81691501b0761516db47b13667692ed06db02d22a07681691516db47b3293667692edb6074ca1e9b5e5545d3e8549d1fb497a8381691501b0761516d06db02d22a3287669551516cf626cced25dc19b60742a1ea0d45f45d41b6c0b48a81d8545b6d1ec2a4d99da4bb8336c0e9943d419faa8ba7d3293a3f692f5ba1507c2ad21fa05a45406c1d8545b36c0b48a8ca1d9ad54545b3d89b20b29768381691503b40b48a8b66b8169151943b3594b48a8b67b3293641652edb60742a1e8a4545d36c0b48a81d8545b6d1ec2a4d99da4bb35c0b48a82a1d9ada4545b6d1ecca4d99da4bb6d81d3287a6d694115174fa152747ed25ea0e05a4540ec2a2d9ae05a454650ecd6aa2a2d9ec2a4d99da4bb8336c0e8543d40b4a08a8ba553f69150549b33b4977066d9941d3287a3f694115174fa652747ed25eb74ca0f855a43f2f9fc2ad236b293a3f693742a0f8560c5f0ab48fe9f41aa8a84c854b92a8a9b206c1d85b2abc8f61526d02dafa2a036790ec2d955e47b40b3a8936bb41b6be8a80d83b3c8b669791ed06a6ca4da0e05b5f454790ecf22d905e47b40b6bf94936bb6d81d0a87a151747ef23e995449d40b6be8a80d83b0b6557b1ec2a4dc097683816d7d1503b3c8b67b7d1ecfaa6ca4dc0976db03a790f42a2e8fdf47d40b2aa93abd41b6be8a80d83b0b6697b1ec2a4da0e05b5f454790ec2d9edf47b3eb3a8936bb8336c0e8543d3c8ba3f7d1f506a2d24ea0e05b5f4540ec2d955ec7b368a937025dc19b6074f21e9e45d1fbe8fa833f552757add0a83e157d0fc2afa2fa0d545406c2a1d8545b36c1aa8a8aa2a2d9ec2a4da060d54541516d02dad2aa2a3da059d449b5da05b60ca454db03a79650f4f2a22ea0e05b504547d32a893a836d8141152f502db06822a6ea0d541f41aa8a82a2d8fda554547b0a936818355151559d449b5da0d54547d1516c7ed2aa2a3d9a4549b41c0a0948a976db0a83a29150f4f2a22ea0cfd5504547d32a893a833f5541152f47eab06822a6ea0d541f1fa05a454150ec2a2d8fd55a4547b0a936818355150545b1fb4aa8a8f6551526d76838169291536c2a0e9e5943d148a8ba813f6941151f4a2ca4e8fda6050454bd409fb4a08a9ba816907c7ed2aa2a0a9363f4129152ec7e82522a6d8541d148a87a2915174aa7e822a3e8a4549d2a9fa08a97a693f411537452822a0f8fcbe7f36be8a80d83b0b641791ec2a4da05b5f454790ec2d905e47b3faa8a936bb41b6be8a81d9e45b20bc8f67f691526cfedafa2a3c8767916c82f23d9fca5f4549b5db6c0e8543d0a8ba3f791f4522a4ea05b5f4540ec2d955ec7b368a937025d9fdb5f454150ecf22d9edf47b3fb48a937025db6c0e9e43d0a8ba3f7d1f4dafa822a4eaf506dafa2a07616cd2f63d9b4549b3fb6be8a8f21d8545b3dbe8f67f551526d77066d81d0a87a791747efa3e9b5f504549d2a9fbe8a82a2d9f5ec7b368a937025dc19b679074f21e9e45d1fbe8fa3f7d41152757add3c83e157d0fc2afa2f9b5f454150ec2a2d9b60d5454551516cf61526d02dafa522a5da0db5f4a454db0a83a65790f4a2f22e8fdf5b504547d148a93a6d3f7d41152f4da7efa822a6e9b5f41f1fc1aa8a82a4d8fd04a454bb1fa0948a9b615074522a1e8a4545d2a9fa08a8fa2915274aa7e822a5e9f4fd0454dd14a08a83e3f1fc0b48a82a4d8fd04a454bb1fa0948a9b615074522a1e8a4545d349fa08a8fa2915274fa7e822a5e9a4fd0454dd14a08a83e3f2941150fcbe7f4fafdbf00618304051ad5cac00413f2b000134d16188b0e (by decide +kernel)
def sp73_13 : Node := ⟨5,0xfc00,0x1400,8,0x3fe,0x1f2⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_13 : Done 3 4 7 sp73_13 := certify (s := sp73_13) (push p73_10 (push p73_9 (push p73_12 plain))) 0x205e003f5700040a5ad5c00835705b3f8f626cd65d95cdb03a0f42e9fc7d13a6b2f4ae6e81f07e17d06ae0b66b571ec4d9acbb2b9b60741e85d36b5ab80e8fc3d1f8ba7d13a6b2f4ae6e81f3587e5717cfe27d06ae0b67f1ec4da05fd5cbb2b9b60741e85d3f8fa27502feae03a3f0f42e9fc7d1f93abd2b9ba07cfe1f85f41ab82d9ad5c7b136297f572ecae6d81d1487a174aad6ae03a6b0f47e2e9f44ea05a5fd5cbd2b9ba07caad6ae136297f572ecae6d81d1e87a174aad6ae3e89d2abfab82e955ad5c7d1f93abd2b9ba3f07c7e5717cfe5727d7e835705b3f8f626cd65da0dfdacdb03a0f42e9fc7d13a6b2f506fed603a0f47e2e9fc7d1f93a6b2f5ba07c1f9fc5f41ab82d95dac7b1366b2ec52fed66d81d07a29174d2aed603a3f0f4ae2e9f44e9acbd36c1a09f9ba07cd61f9a55dac26cd65d8a5fdacdb03a0f47a2e9a55dac7d13a6b2f4d2827e6e8fc1f3587e5f3f9ac9f41ab82d9fc7b136297f572ec52d6fe6d81d07a174fe3e8a49d41c0a09f97a8183413f3740f9fc3f3f8be83816d413f1fcfaaefe0b67f1ec7a4d8a55dfcbb14b5bf9b60741e85d3f8fa6d3d274fa827e5e9f504fcdd1f83e7f0fcfe2f9f5b504fc7f4fafdbf00080a15b5ab80106ae0b6411ec4d904bb209b60741e85d36bf8fa27502d65ea0d5cdd03e0fc2fa0d5c16cd6ae3d89b209764136c0e83d0ba6d6b5701d1f87a3f174fa274aad65e9a55cdd03e6b0fcae2f9fc4fa0d5c16c823d89b40bfab9764136c0e83d0ba557f1f44ea05fd5c0747e1e85d2abf8fa3f2757a7d573740f9fc3f0be835705b35ab8f626caafeae5d904db03a0f42e955ad5c074ae1e8fc5d3e89d40b4bfab97a69573740f955ad5c26caafeae5d904db03a3d0f42e955ad5c7d13a557f5705d2ab5ab8fa3f2757a2b573747e0f8fcae2f9fcae4fafd06ae0b6411ec4d904bb41bfb59b60741e85d34bf8fa274fad65ea0dfdac0741e8fc5d34bf8fa3f274fad65eb740f83f3f8be835705b2bb58f626c825d955fdacdb03a0f42e9a55dac0747e1e95c5d3e89d2ab597a6d83413f3740f9ac3f34abb584d904bb34bfb59b60741e8f45d34abb58fa27456d65e9a504fcdd1f83e6b0fcbe7f3593e835705b208f626cd2feae5d955adfcdb03a0f42e955fc7d13a8381413f2f50306827e6e81f3f87e7f17d0702da827e3f9f55dfc16c823d8fc9b3eabbf9767d6b7f36c0e83d0ba2b7f1f47a4e9f504fcbd3ea09f9ba3f07cfe1f9fc5f3eb6a09f8fe9f5fb7e003f83816d00020422c302ad6ae0041ab80d83b0b6411ec4d904bb209b60741e85d3f8fa274d65e95cdd03e0fc2fa0d5c06c1d85b36b5ab8f626c825d904db03a0f42e9b5ad5c26c825d904db03a3f0f47e2e9f44e9acbd2b9ba07cd61f95c5f3f89f41ab80d83b0b6411ec4da05fd5c16c823d89b5d904db03a0f42e9fc7d13a817f5705b208f626d02feae5d904db03a3f0f42e9fc7d1f93abd2b9ba07cfe1f85f418aab82d855ad5c7b136297f572ec826d81d0a87a1742ad6ae136296b572ec826d81d3587a3f174fa274fe2aae0b6556b571ec4d8a5fd5cbb209b6074fe1e85d2ab5ab80e9ad5c3d1f8ba7d1f93abd2b9ba07cd62aae1367f15572ec826d81d208a87a1742ad6ae03a6b570f47e2e9f44e855fd5c074feae1e85d15b5ab8fa3f2757a573747e0f8fcae2f9fcae4fafd02d60360ec2d9047b136412ed06fed607616c823d89b20976db03a0f42e9fc7d13a6b2f506fed607616c823d89b20976837f6b36c0e83d1f8ba7f1f47e4e9acbd6e81f07e7f17c2b06ae0b615576b1ec4d904bb14bfb59b60741e8545d0aabb584d904bb14abb59b60747e1e95c5d3e89d3597a7f156b03b0b669576b1ec4d904bb14bfb59b60741e9fc5d34abb580e8fc3d35ab8ba7d1f93a6b2f5ba07cd61f95c55ac26c825d9fca5acdb03a0f4822a2e8555dac0747e1e9a55c5d3e89d3597a157f6b01d07a7f6b17456aed63e8fc9d3597add1f83e6b0fcbe7f3593e15835705b208f626c52feae5d8a5adfcdb03a0f42e9fc7d0a93a157f5705b208f61526c52feae5d8a55dfcdb03a3f0f42e9fc7d2b93abd358abf81d85b208f61526c52aefe5d8a5adfcdb03a0f47e2e9fc7d3593a69577f01d1f87a3f174fe3e9ad5c9d5eb740f9fc3f3f8be6b15570549b14bfab976296b5736c0e8543d0a8ba156b5701d3587a57174fa15274db02827e5e9b60d04fcdd2b83e8357293f0fd02d6527e2f9fcae2afe0b6411ec2a4d95ca5fcbb3594bf9b60741e85d3f8fa41152742aaefe03a3f0f42e9fc7d3eab93abd0ab5bf80e83d1f8ba7f1f4fad64e9f504fcbd6e8fc1f3f87e7f17cdafe527e3fa7d7edf8022c182007c2803c31161c8b10 (by decide +kernel)
def sp73_14 : Node := root 3 4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p73_14 : Done 3 4 7 sp73_14 := certify (s := sp73_14) (push p73_8 (push p73_13 plain)) 0x20020300004202400080c002b000434c31961c20002b00040ac00d3458632c38007e000815800ae560041c0b69580010211618cb0e458822c51162cd31800040641151000148001052000841950a15800560004698634c38007e00041480028560029a08001031a61c2028001500040ac002b3d38422c302a0069b2d16832187000ac0018150032c3106430e4190c411683218b000203001040010d30c698710c40007e00041f80020820020800202882002080011a618d30e0020800108200082080102da8200080a20800a682000440b6a080102da820004080c6987080a000f40008410005504e0843061e8002082002080010820041a9a080010203082002080010822a00208a9c10860cd3218700104000c4100041040083816d4100040610400411500030550400411500030434c30861c431001f00f0035ab8002056d6ae003fb5abc1c0b68007b0702da0004084586055ad5c007f6b5783816d0020c1820fed6ae570702da001e95c1c0b6800087a570702da000841c0b684ba0d5cb72aab9ae0e42c95c79132652e4a26c81b07616cda52fe3d89b4094b597683295736c0e83d0ba6d2b7f1f44ea04adacbd4195ab9ba07d061fa045f41c0b684ba0d5cb72aab9ae0e42cb68f2264ca5c944d90360ec2db68f626d0252d65da0ca55cdb03a650f4a22eb68fa2750256d65ea0cad5cdd03e57296b0fcd652ae2f9fcda4fa0db60483571dc4bc096e555735c1c8592b8f226604b9289b206c1d85b3694bf8f65126e04bb4194ab9b6074f21e85d3695bf8fa5127604bd4195ab9ba07cae52fe1fa045f40b6c194ab84bc096e555735c1c8596d1e44cc0972513640d95e0c3b288b6da3d9449b812ec52ae6d81d3fb287a51175b47d2893b025e8ad5cdd2883e816d8329570596d1e44cc0972513640d95e0d4c3b288b6da3d9449b812ec52ae6d81d419e9487a51175b47d2893b025e8ad5cdd2a83e3f3594ab8be7f3f94ab93ebf40b6c1902d63b89741ab96f066b8390b26b1e44c994b9833640d83b0b66d297f1ecae4da04a5acbb8336c0e83d3c8ba6d2b7f1f4ca4ea04adacbd833740fa0c3f3594bf8be836d81296b09741ab96f066b8390b2da3c89932973066c81b2b8766b8116db47b2b936296b2ee0cdb03a650f4fea22eb68fa6527456d65ec19ba6507cae52d61fa0db604a5ac0e42a2cb68f2264ca5cc19b206cca1d9ae059c5b6d1ecca4d8a5acbb8336c0e9943d409e948bada3e9949d15b597b066e9a41f14b587e5f3f9fca5ac9f40c1ab9482ba0d5c771492f025bc19ae0e42c9e479133025cc19b206cae1d95c5b14bf8f67f6d26e04bb8336c0e9e43d3c8ba2b7f1f4d6a24ec097b066e9e41f2b94bf87e6b297f17d0702fedad6ae5203a7f650f4fea22eb68fa6b5127604bd8337506ae0f9b60ca55c165b479133025cc19b206caf062a1d9fd4c5b6d1eca6da4dc0977066d8a41d419e9487a7f51175b47d35a893b025ec19ba835707c7e6d81296b0390a8b2da3c899812e60cd90367f670ecd7022a2db68f6676d26e04bb8336c520e9fd943d409e948bada3e95d949d812f60cdd40b583e2b6b29570fcbe7f41c0b694bf81c8593c8f21526604b9833640d9e43b3c8b6297f1ecfef6da4dc0977066d81d3c87a7917456fe3e9b4f4a49d812f60cdd3e83e297f0fc52fe2fa05b4a5fc0e42cb68f21526604b9833640d9adec3b2bbd8b6da3d8a5edb49b812ee0cdb1483a6b790f4aef22eb68fa6d3d2927604bd83374dafe0f8adfca55c3f15bf94b585706ae7e521f97cfe9f5fb7e00148b0c45a0c861c8b4190c411683218922c50862cd3218c34c8634d365a2c71a6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 8, a = 2
namespace Sieve14
def sp82_1 : Node := ⟨7,0xf800000000000000,0x1000000000000000,56,0x7fffffffffffffe,0x7fffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p82_1 : Done 2 6 6 sp82_1 := certify (s := sp82_1) plain 0x80020304060720222324262732d2b00002090b0c0d0e0f435aa000000080010582496332ad9b56ce2b6755b3cad9f474aa022462a51b568dac46d6a36b91b5eb1d82c800080c20282c30383d0d6a81046a880000025820c00105824815000540009632191629358cc2c6696336ad9c56cf2b67c44754a00005400041500025820d6091414a9162931162a00015c0008150019400650fd2fa1fcca3283ebf4be8547f7f9943f4ca0fa3f6fa151fcca3282a3ebf4ca0a8fa671b594fb36b2af6671f5fb7d33b28feffbfc000810860c150019400084322c52632cbc19d0086851d2a8843468c54000000400042c1140a8008ac126b04cac66d5b38ad9d56cf2b67d1d2a80003f00020fc0021608a0fc00456093001040009608a5824c811d2a8958aa00000096083000416092415ac35a916293582610d6acd8b189a0540015000258e364382b586b562c566c5223536ad9c56cf2b67c44754a00005400081500115824c458a811b8e9544000a800102a0020b0492e811b21d0348911aa346c8758ab46d6236b91b5eb190ec1660008101416181c1e8ab54000000200020b04a2c6616334b19b58ce2b6795b3e8ea54021a4455aa83312d62a800000858229608b00041609458260cd8a68cd8b189b58ce2b6795b3e8ab54021d62ac00000400041609458261609a47629b3562c43189c56cf2b67cd58a811b21d4358ac46d7236bd6321d82d0000810182024282c3034383d156a81146a890c6a90000002000116086000416092582510d4a8d8b109658cc2c6656334b19b58ce2c675633cad9f4752a0000ac00082b00045821960a0454ac74aa254299156aa0000008582242b00120ac0051609658cd2c66d6338b19d58cf2b67d156a8158a900000080008582282b001458259609958cdac671633ab19e56cfa2ad500007e00041f80042c114b05022a563a5512b15400000100010b044ac11466c51600082c124b04a22ad4b2c13062c53286b566c58c4d21ad58b159b163136b19c58ceac6795b3e8ab540622544ac55800000800042c11800082c124b04a22ad4b2c130b04ca1ad4d23a94d9ab16218c4e2c675633cad9f3562a054358ac0000010000858225608c35628d00041609258251156a596098316299435a9a3162c626cd58b10c6270d58b18b1129d58cf2b67cd58a8150d62b4000002000116086000416092582510d6a8d8b1096582616099435ab362c62690d6acd8b189b3562c43189c3562c43189d0ac002b00020ac0011638db50ab312a31a9e56cf9ab1501ab162a563a55123750d62b91b5eb1d82d800080c20282c30383d156a81146a880000025820d6330b19a58cdac671633cb19f11157280001500010540009608358280005500020540065001943f4be87f328ca0fafd2fa151fdfe650fd3283e8fdbe8547f328ca0a8fafd3282a3e99c6d653ecdacabd99c7d7edf4ceca3fbfeff00020421831965e0ce8043428a958e95446990d1a18954000000400042c1140a8008ac1260a800a2c12ab04b22ad4bac132b19b58ce2c675633cb19f455aa0000fc00083f00085822960a0454ac74aa2562a80000025820c000858228458ac58acd8a2c001058249056b0d6a458a4d6094455a96415ac35a911297582610d6acd8b189a0540015000205400216321c15ac35ab162b362911a9b58ce2c679633e8ab540622544000a800102a0010b0452e8043a062a5488d5188758ab0000021608c0004160925824d6098435a9a435ac626cd58b10c6271633cb19f3562a034c8750d62b000000200021608a582308d8acd8ad08e000416091582490d6a4d6098415a99435ab362c6269056acd8b0d6b189b3562c43189c455ac62d40a7415000ac00082b000858da6d42acc4a8c6a79633e6ac5406a054469d4358ae00000096083000416092415ac35a916293582610d6acd8b189a0540015000205400411b21c15ac35ab162b362911a9b3562c43189c0540015000205400411b69b50ab312a31a9e0540015000258e36d321c15a9162a162b362b50ab112a31a9f3562a0211aa23542c54a911aa346e26d321d4358af58da643b05b80018203039011921313ac71b21c6358d82e000041014181c80849094989d638da2e31ac6c174b1d6e3643 (by decide +kernel)
def sp82_2 : Node := ⟨8,0xe800000000000000,0x0,56,0x7fffffffffffffe,0x5100d1000000d0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p82_2 : Done 2 6 6 sp82_2 := certify (s := sp82_2) plain 0x100080c0e40484c4e65a560000814161c1e8ab54000000200020b04a2c6696336ad9e56cfa3a9500869118aa0000029608b00041609458268cd8a6d5b3cad9f3362a03112aa10d5a36b91b5e0008161c1e8c50000000800082c128b19b56cf2b67c003d00040f40041609458cdab6795b3e21a010d2198955a36b91b5eb190d82c6436800080c1012181a1c1e8ab5408635480000022c10c00082c1280000008b0432c68b2cb19858ccac671633ab19e56cf91b150000000400022c10cb04921a94b2c6656334b19b58ceac6795b3e463540001580022a10c1580056000815800560034b395800102116188b2cb19958ceac6795b3e003380020560033800d2ce00040845860ac0067000425e0cace188b2cb19d58cf2b67c8b4045a22422d322ad540000010b04480028b04b2c671633ab19e56cf98b150188954116a400000400021608c00049609658265609a47629b58ceac6795b3e6ac54000000200010b0460560024b04b2c132b04d21ad4dac675633cad9f350aa024000001000085823160965826d633ab19e56cf9a85500008200082080042b118b04b2c136b19d58cf2b67c006900041a4002041001a4001069001ada40010203158965626d633ab19e56cf90121416000000800042c112b0461ab14680020b0492c1288ab52cb04c18b14ca1ad4d18854d800000200010b0462c120148007a00081e80041ab1461ab1480a052001e800207a00106ac5186ac5201e80082000820800408200208002082002baaa080020406082002a80020aa00104ac0a09c6080a0c0e000000200010b044ac1186ac51ab19d58cf2b67cd58a80c42a90c44aa000000400021608958230c58a3429001258251589658268c43649b455a9c31129d58cf2b67cc58a80c42a9158a90000010000858225608c35628d0a40049609658265609a435a9b31529d58cf2b67cd58a8150d62b0b40000045821800105825000000116086582402b000ac00082b00042362862362900ac002b00040ac002b001554cac0008108b0c15800a600084ac0959c3116408b242845965826160990000004582402b000ac00102b000835628c356290140ac002b00043562900ac004100041040020410010400111b1820800aa00082a800412b028271820288d9846ce000000200020b04a2c1301480056000815800822ad4a23718993562c43189c46ce80000022c10cb1d6e368b3cad9f3562a000000102b0012582582b001958268cd8a6d609d43529e56cf918d502369000000458218001058251152b0d4a8896582615099354ac54ac7529c354ac54ac7529d0ac002b00040ac00411b45b54ac54ab352c352a31a9e56cf91b1502368ba46a14c8da2d7236bc8b0ac00008101824282c34383d1535ca0451aa20000010001058249609458cb2c6656334b19b58ceac6795b3e8a35404800000100008b04300020b0492c12886a546c5884b2c6656334b19b58ceac6795b3e8a9540001580010560008b0432c6656336002a80012c10cb19b20454aa2542990c4aa4000002582282b0014582582b001958cdac675633cad9f455aa0000fc0009608a0f40065633666c5408a95445400000102a0012b0452c11600082c124b04a22ad4b2c13266c53462c566c536b19d58cf2b67d156a80c44a88003d000258229609233629a5d02c1446225526295662554560000020520012b04680020b0492c1288ab52cb04cac134621b24d98b14eac6795b3e8ab54086b5622552a856800000400022c10cb04519b14700020b0492c12886a546c5884b2c13266c5348ea566c5368ab53a86a546c566253cad9f455aa0000ac0009608e0ac0065609b3362a0454aa2000ac00082b0004582182b00195d0291662554a857236bd63b05a2c68b6c (by decide +kernel)
def sp82_3 : Node := ⟨7,0xe440000000000000,0x0,48,0x15f555f555f554,0x15f555f555f554⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p82_3 : Done 2 6 6 sp82_3 := certify (s := sp82_3) plain 0x2000820283034383d156a81146a890d6aa000000200021608a00041609258251156a596098000000200021608a58cd2c671633ab19e54cf99b150000000400042c11415800a2c12cb04c23a54d2c671633ab19e54cf99895011000000400042c114b0492c12c86b534b19d58cf2a67ccc4a80003f00020fc0021588a582583f000fc00083f00080fc003f00020fc006b673f0002080a1a58ceac679533e003380010ce00101f800ce000433800d6ce00041014ac4b07e003380010ce00104bc19f9c50d2c675633ca99f2022282a0000021608c00049609a58ceac679533e6ac54000000200010b0460560024b04b2c134b19d58cf2a67cd42a80004100085623041001256269633ab19e54cf800d2001020800d20035b48002041a631589a58ceac679533e69a034d2141a6b000000858231608d000416092582610d6a680000021608c582402900104001041000835628c3562901040041000810400410015d5504001020d31820800aa00104ac0a09c61a640d32830699c000000858230d58a3563699d58cf2a67cd58a80d42aa0d42b50d62b0d35a00000100020b0492c1300000004b04805600158001056001066c51466c520241580056000466c520158007e00041f800407e001f8001236283f0014c000853000825604fce2840491b308d9a00160900ac002b00043562900ac00410008104011b698c104005500082560504e30d320699446cc23713699c000001058260d58b10c62711b89b4ce80000012c75ba9c6e26d33ca99f3562a000000082b001858268d58a70d58a75152b1d2a79533e46354089b4d12371369ae44d78005068707a31406625546a155a001580052c11c00082c134b04e99b14f2a67c8c6a811b5469ae44d7ac6d36000041014181a1c1e86aae50000000400082c124b19858cd2c671633ab19e54cfa18d501a6890d6aa000000200021608a000416092582510d6a596098474ab362c22696338b19d58cf2a67d0d6a80003f00020fc0021608a58ce800a60010b0452c674810d6aa148aa0000021608c0ac0049609a58ceac679533e86b540002080020820010b0462c674d58a80005300081040069001a43d4ba87b1f6415ec3e9a4690757a9752f61f5fa690f53483a8f5ba8fb0fa691a41d5ea69075358dad2769b5a56d298eaf5ba9ada47d7edf43f9a43d4ba87b3fb48ba87b7d9057b0fa7f691750f66b693ec82bd87d7e9a43d4d20ea3d6ea6b693ec3e9ada4fdbe9047f7f9a43d4ba87b209f6690f52ea1ec827ddec3e9a4690757a97535b4af61f5fa690f549b487add43d904fb35b4af61f4d6d27edf4823f9a43d4ba87b35b49f66b695ec3e9ada4fd35b4afa6b691fdff7f80040834c62c6746997833a034d221ad541a6b000000858231608d000416092582610d6a682900104002041001010400410004104002160901040055000825604e40d3283069b5629c0a40029000858da6d58a75633ca99f435aa0350aa85562d62d42ab0d35a00000100010b0452c11846c566c56ac51c00082c124b04c23a559b1611348a958e956ac5388a958e956ac53a158005600041580042c6d38a958e9546c566c56a153ca99f435aa0000ac00182b000858239609d3562a0435aa844d61a748ae44d7ac6d3b0592c6d3 (by decide +kernel)
def sp82_4 : Node := ⟨9,0xe000000000000000,0x0,60,0x1ffffffffffffffe,0x50d000d0000000c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p82_4 : Done 2 6 6 sp82_4 := certify (s := sp82_4) (push p82_3 plain) 0x1000406404446606466000c0e404c4e00101c1e8ea5408c54226b9135eb190d81a6d8d36eb1d6e3643700004080a0c0e4044484a4c4e65a56000041014181a1c1e86b54000000100020b0492c6616334ad9c56ceab679533e8e95404486b55000000100020b0492c1300000004b1d6e36695b38ad9d56cf2a67ccd8a80000002000416092582603f000fc000960900fc003f00020fc00203f000fc00091b14b19246e3a54d2b6715b3aad9e54cf8007e0004b04907e001f800107e0029800107e001fbd80010509236695b3aad9e54cfa36811b448daa46d6236b51b5c89af00020a0d0e0f4628000000200041609258cd2b6755b3ca99f000fc00083f0010582496334ad9d56cf2a67c808800000258228001058248cd8a695b3aad9e54cf8007e00141f80082c12466c534ad9d56cf2a67c80003f0002582283f0010582483f000fc00083f00100fc0053000258c919b14d2b6755b3ca99f0019c0009608a19c0040530019c000867001b59c000840483f0019c000867001025e0d4ce48cd8a695b3aad9e54cf901115236b51b5c89af58d82c6c800102834383d156a8000000400041609458cd2b6755b3ca99f4752a0243312aa46d6a36b9135e0008141a1c1e8c50000000800082c128b19a56ceab679533e001f800207e0020b04a2c6695b3aad9e54cf9012198955236b51b5c89af58d82c6d000101420283034383d156a811d4a9000000458214001058250858a556330b19a58ce2c6755b3ca99f2162a0211aa425455aa80000021608a00041609458255609833629a58ce2c6755b3ca99f3362a03312a82a0000010000858231609558269633aad9e54cf9ab150000000800042c118b04aac134b19d56cf2a67c002900045823160950fc0069633aad9e54cf9012000000800042c118b04aac134b19d56cf2a67c002900085823029001558269633aad9e54cf900008200082080042b118b04aac134b19d56cf2a67c006900041a4002041001a4001069001ada400102031589556269633aad9e54cf901214160000008b04280020b04a10b14aac130b04d00000022c120148005200081480041ab1461ab1480a052001480021ab148052002080020820010208008200088d8c10400550004154002095814138c101446cc236700000011608558eb71b3aad9e54cf9ab150108d520000008b04280020b04a10b14aac130a84d052001480022c120148005200081480040520020800223630290015400104100105f400103040511b8ea5381480052000814800810b14a236846a755b3ca99f2162a046ea14a8dad46d7226bc832ac00010142834383d1515ca00000010001058251632ab19a58ceab679533e8a3540480000022c10a00082c12842c52ab19a58ceab679533e8a3540a8529989550000008b042ac11a00082c12842c52ab04d10b14eab679533e8ab540a856a36b9135eb1d82d1636a00f6c69b70002050607202225262700080a0d0e0f4752a0462a11b548dad46d7226bd6360000410141a1c1e86b54000000100020b0492c6616334ad9d56cf2a67d1d2a8088000008000416092582616334ad9d56cf2a67d18a02800000080010582496098435ab362c62695b3aad9e54cfa3a5500007e00041f80082c124002b80012c1248da046e3a55123758aa46d6a36b9135eb1d82c80014202834383d156a80846a94000008000416095582616334b19d56cf2a67d18a0280000021608a00041609558260cd8a69633aad9e54cfa3140ac55108d6b15a8dae44d7ac760b5000206080a0d0e0f455aa0474aa20000009608600041609223629658cc2c669633ab19e54cfa3a950118d5113000001000082c124b04b2c130b19a58ceac679533e8c5014000000400042c11400082c124b04b2c13086b566c58c4d2c675633ca99f474aa0000fc00083f00085822960960015c0009608a58258811d2a8958aa0000021608d000416092582596098435a9a35629d58cf2a67d1d4a8158ad00000096086000416092236296582610d6acd8b189a582750d6acd8a8c6a79533e8ea540463544001580010560020b0492e811ba4518d5323758ae44d7ac760b634dbac75b8db858eb71b74 (by decide +kernel)
def sp82_5 : Node := ⟨8,0xd400000000000000,0x0,56,0x1d5d5d5d5d5d5d4,0x1d5d5d5d5d5d5d4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p82_5 : Done 2 6 6 sp82_5 := certify (s := sp82_5) plain 0x800406072024262732d2b00004080a0c0e0f455aa000000100010582516330b19a58ce2b6794b3e8ea540488ab5500000042c11400082c128b04c19b14d2c6715b3ca59f3362a03312a82a0000010001058251609858268000001163adc6ce2b6794b3e6ac54000000200020b04a2c130a84d07e002080022c12020800820008208004082002080022363163288dc7529c56cf2967c003f0004582503f001a104004100041040055000410400417d00040c1446ce2b6794b3e8da046d2236b11b5c85af00040a0c0e0f4628000000400041609458cd2c6715b3ca59f000fc00103f0010582516334b19c56cf2967c8090cc4aa800000458230001058251609a35629c56cf2967c0041000c0fc0041609458268d58a715b3ca59f20001040011608c1040041609458268410010400104100101040055000458ca1ab14e2b6794b3e003480022c1183480080aa003480020d20036b48002080a2c13420800d2000834800812f06aa7286ac538ad9e52cf901216236b90b5eb1b058da0004060707a2ad502189540000010b04600020b0492c13086b5340000010b0462c6d338b19e52cf9ab150000000800042c1181580092c128ac4b2c1348ab538b19e52cf9a8550000820010ac460820024ac4d082002080040820020800d6d282000810698c34ce2c6794b3e003480040820034800d6d2000810698c5626841001a4002097834138c34ce2c6794b3e69a034d2141a6b00000105826000582402b000ac0010d58a402b001040020410046da6304100154002095814138c34c81a6511b308dc4da6700058eb7538dc4e16d365a2cf2967cd58a811b89c2da6cb45ae42d780060707a31406a1558001580062c11c00082c13866c56ac53ca59f231aa044d61968b5c85af58d968b60b1b4d968b6c65b7000406072024262700080c0e0f4752a0462a11b588dae42d7ac68b6000081014181c1e8ab54000000200020b04a2c6616334b19c56cf2967d1d4a8090000008000416094582616334b19c56cf2967d18a0280000021608a00041609458260cd8a696338ad9e52cfa3140ac55000000800082c128b04c2c1348ab56ac58c4e2b6794b3e8ea540002080020820020b04a000ae0008b04a236811b8ea5488dd62b11b5c85af58ec16800080c10181c1e8ab5408635480000022c10c00082c12815800560008b1a2d1b14b2c6616338b19e52cfa3a9500005600041580022c10cb04921a951b14b11b150000ae000815800ce003387c9790fa6719c1e5f25e43ebf4ce1f2670791f3790fa6719c1e5f267079348dace7a9b59d75348f2f9bc9a59c7d7edf43f99c3e4bc87d3eb38bc87d7e99c3e4ce0f23e6f21f4d2ce7edf4563fbfcce1f25e43e99c670797c9790fafd3387ca459c3e6f21f4d2ce7edf4563f99c3e4bc87d34b39fa69675f4d2ce3fbfeff00040845860ac0067000422d1b14b0cf2f0674045a24752a422d3000001000082c128b04b2c130b19c58cf2967d18a022d4000000800042c11800082c124b04a22ad4b2c13086b5348ab56ac58c4e2c6794b3e8ea540002080020820010b0460820024b04b000ae0008b0462c12c408ea548ac560000008b04300020b04a21ad62ad51b14b2c1308ab56ac58c4e056001580022c71b45c35ac55ab362b562a31a9e52cfa3a9500005600081580092c12c46c5408dc752a4000ac00102b0010582517408da2e91a8518d532368bac57216bd6345d82d8cb6eb1d6e368b70b1d6e368b (by decide +kernel)
def sp82_6 : Node := ⟨9,0xe000000000000000,0x0,60,0x1ffffffffffffffe,0x1ffffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p82_6 : Done 2 6 6 sp82_6 := certify (s := sp82_6) (push p82_1 (push p82_2 (push p82_4 plain))) 0x81780f80080c0e0f455aa04312a80000021608c000496093582690d6a6d633cb19f3562a0000001000085823015001358259156a5d609b58cf2c67cd42a8000410008562301500135626d633cb19f001a4002041001a4006b6900040834c62b136b19e58cf9a643406990d2086a0d321ac0000021608c0016088054002b00023562880ac002b00040ac00d345860ac003f000424dfcace188b10458a34c61a6cb458e00041609158261056a640000021608c5824015000ac00102b000835628c3562900ac0041000810400410015d5504001020d31820800aa00104ac0a09c61a640d32830699c000000858230001058245156a6015000a400102900080a40041156a5118b50299455ac62d40a70d33a0000010b04611b159168472c6d365a2cf2c67cd58a808c0aa000000200021608a58230cd4a8d6ad08e054004560925624d6099435a9a415ac35a9b415a9d3352a35ab50a9e58cf9ab1501a81511a750d62b0d365a2d70000020b04c000b04802a000a80021ab14802a00208004082008db4c6082002a800412b0282718699034ca236611b89b4ce000b04811b14c02a000a800102a00208db4da855989518d4e2371385b4d968b3c002c75ba9d2e371385c0da6cb61a2d06433e6ac5408dc4e170369b2d868b4190d78869582c6d365b0d168321b700060720262700080e0f4752a0462a11b5c8daf58d064360000c101a1c1e8ab54046354c00000400020b04b2c130b19d58cf2b67d18a022d40000010b04680020b04b2c130b04d9ab14eac6795b3e8ea540ac56918d6b15c8daf58d1760b6000607080e0f455aa0411aa600054001960870004160962162a3629758cc2c679633e8ea540000a8002ac12aba022e91a8518d53106434e00000400020b04b22b14bac130b19e58cfa31404190d40002a000c00042c11c00082c12ab04b1182c92eb04c22ad4e91b14f2c67d1d4a81056a8c6a988bac570002a000cb04380020b04b10b151b14bac13046c53c22c542c546353e8ea540000a800aae811b45a31aa61162a162a31aa746d0643ac57ac68321d82dd63adc6d064370b1d6e368b4190dd80010190111198191980020303901213138004060707a3a950231508dac44d7226bd6321b000080c0e0f455aa00000020001058251609858ce2a679533e8ab54021a8000004160983562c43189c54cf2a67cd58a811b89b4c8750d62b1135c89af58da643b05a1a6d8d36eb1d6e3643700004080a0c0e4044484a4c4e65a56000041014181a1c1e86b54000000100020b0492c6616334ad9c56ceab679533e8e9540448c54000000400082c124b04c21ad59b163134ad9c56ceab679533e8e9540001f800107e0020b049000820004b049236811b8e95448dd62a91b588dad46d7226bd63b0590002040506068707a2ad50000000800082c128b19858cd2c6715b3aad9e54cfa3a9501222ad540000010b04500020b04a2c13066c534b19c56ceab679533e8ab540ac55000000800082c128b04c2c1346ac58863138ad9d56cf2a67cd58a811ba86b1588dad46d7226bd63b05a000202840506068707a2ad5023a9520000008b04280020b04a10b14aac6616334b19c58ceab679533e8ea540a852a2ad540000010b04500020b04a2c12ab04c19b14d2c671633aad9e54cfa2ad502b15400000200010b04600020b04a2c12ab04c2c1346ac58863138b19d56cf2a67cd58a8150d62b000000458214001058250858a55609858268d58b10c6270d58b10a11a9d56cf2a67cd58a811bac6a15a8dae44d7ac760b50002080a0c0d0e0f455aa0451aa24312a800000080008582280010582496094455a96582610d6acd8b189a58ce2c675633ca99f455aa0000fc00083f00085822960a0454ac74aa2562a8000008582300010582496098435a9a3562c43189c58ceac679533e6ac54069d4358ac0000021608c582340010582496098435a9a3562c43189c455ac62d09d58cf2a67cd58a80d3a86b15a00000100020b0492c13086b566c58c4d1ab16218c4e1ab16218c4e856001580012c71b69b50ab312a31a9e54cf9ab1501ab162a563a5512371369d4358ae44d7ac6d3b05b1a6dc00081014181c80889094989d638dc6358d82e163adc6dd003ddac75ba9c6e26d321bc58eb7538dc4da643 (by decide +kernel)
def sp82_7 : Node := root 2 6
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p82_7 : Done 2 6 6 sp82_7 := certify (s := sp82_7) (push p82_6 (push p82_5 plain)) 0x10040607078000240426062707200040640444660646600080c0e40484c4e0010181c1e8ea5408c54236b1135c85af58d80004060707a2ad50000001000082c128b04c2c671533ca59f455aa0280000041609800163adc6e26d338a99e52cf9ab1502371369ac44d7216bc002030383d18a00000020001058251609858ce2a6794b3e002080040820020b04a2c130b19c54cf2967c80a000000858230001058260410010400216369b5629c54cf2967c0041000c104004160981040041001058cc1a6d58a71533ca59f34d00008200082080082c128b04c08200208002082002020800ae0008b1c6cc237156ad58a71533ca59f001a40041609415c006b001b5ac0020411b3020800d600204bc1ab9cc237156ad58a71533ca59f46d0000d200202b800d200348789710f2691a41c5e25c43cbe4d21e2690711e3710f2691a41c5e269071358dad2749b5a569358e2f1b89ada4797cde43e9a43c4b88793fb48b88797c9a43c4d20e23c6e21e4d6d27cde43ebf4d21e25c43c9a469071789710f2f934878a55ada5710f26b693e6f21f4d21e25c43c9ada4f935b4af26b691f5fb7d0fe690f12e21e4fed22e21e5f2690f1348388f1b887935b49f3790fa7f691710f26b693e4d6d2bc87d7e9a43c4b887935b49f26b695e43e9ada4fdbe95c7f7f9a43c4b8879348d20e2f12e21e5f2690f14ab5b4ae21e4d6d27cde43e9a43c4b887935b49f26b695e43ebf4d21e25c43c9ada4f935b4af21f4d6d27edf4ae3f9a43c4b887935b49f26b695e43e9ada4fd35b4afa6b691fdff7f80081046cc08200348008236d38ea58ab56ac538a99e52cf8d32f067408dc4da6911b5069ac44d7216bd6369b058da6d0d36c65b758eb71b7001f7445bb58eb7538dc4da6f001ef563add4e971b89c2da6cb45be58eb753a5d0e371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 8, a = 3
namespace Sieve14
def sp83_1 : Node := ⟨6,0xf8000000,0x10000000,24,0x7fffffe,0x5d00dc⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p83_1 : Done 3 5 6 sp83_1 := certify (s := sp83_1) plain 0x200080c10181cd42a400041000215c00251b168d8c46c6a36391b1e002b80012362d1b188d8d46c72363c404800410002111a831040020570015c0008570019d5c00082028570015c0008446a0d1b218b46c6236391b1e2196a48000a6000229800102aae000aab800082aae0029cccbc180008101a18d4482aae000aab800082aae00040aab8002aaf332f0600020aabcccbc1800af332f0600020406299eab8002aaf332f0600020aabcccbc1800102aaf332f06000aabcccbc1800082aaf332f0600040612168d8c46c6a36391b1e0029b6800102b02da0029cccbc180010182b02da0029cccbc1800102aaf332f06002bcccbc180010185a36311b1a8d8e46c788000aeda00040ac0b68002aaf332f060028cccbc18000810860c15816d000555e665e0c00081557999783000555e665e0c00084306218b46c6236391b1e0020ccb680010af32da0028cccbc180010860c1581996d0015e665e0c00081557999783000310c5a36311b1c8d8f10c8086444843260020800208200108c4519894588200208002236311b1c8d8f00154001055000b10400695700040c46c72363c43202194001040008410004231a861040021188933128a154005500021540020c44a24155500055540008cc4a20537f6b0005556665e0c000855937f996b388090a0b350a8c104004100041040020c44a2441001040010d42a203d41000f504001041996b00106665e0c00102024303441001040008410004231a8646c72363c8b2d4900014c000853000414d54005355000214d540053999783000204060f5540024c431c8b431a8c350a8d14d04005341000214d0400105341000ad06665e0c00082b4199978300106665e0c00081018d42a391b1e0029b6800105702da0029cccbc180010302b02da0029cccbc1800105882da00186a18e46882da0020cccbc1800105683332f060020cccbc18001031a85472363c404800550002154001055001540008550019d5400081018550008451a8933128a3112b3128b154005500041fdad54e20305500154001055000814d0400419969000414d0400419997830004080c31128d1540055000215400102b55000ad54000855996900106665e0c000810188c51c8814d04005341000210665a4001057917d996938646c61989472363c00550004154008355000406154002c550020d5400103055000f5540010534100106665e0c0010303455000fd5400102b5500106665e0c001018534100106665e0c00104199978300060c0e46c788000aa00042a80020a6aa0029aa80010a6aa002acbc18001020307aaa00126218a45a189461a862962251a1faa8007eaa00041faa80021186296a151c8d8f00155b40008556d0004155b40055978300021565e0c00101855996d00156665e0c00082c556d001565e0c00103041996d00106665e0c0010d42a3441996d00106665e0c0008419997830004230c52d42a391b1e2024282c (by decide +kernel)
def sp83_2 : Node := ⟨5,0xf9000000,0x11000000,24,0xf9f9f8,0xf9f9f8⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p83_2 : Done 3 5 6 sp83_2 := certify (s := sp83_2) plain 0x80030406070015c00211b168d8c46c72363c4320002b80018ae00102218e45a36311b1c8d8f0015c000c570008111a8b46c6236391b1e219010c9800aa00082a8004231162b800ae00088d8c46c72363c0057000415c0020570020d5c00202c57001a55c0010999783573880c46c72363c4320219400154001118861540021188b15c0057000415c0069570004080c15c0057000415c002053410014d04001041996b00106665e0c0010203034570015c00111b46351c8d8f0015c001857000815c0055835700080b15c00835700080c15c00418357000814d04004199978300080c0d15c002b57000846c6118d472363c4000550004451a861540021146a2c57550015d54001057999783553880c0f554003d5500040f5540020d451c8d0fd54003f5500040fd540020d451ca31a8e46c7800aada00082ab6800ab2f0600080c2ab680040ab32da002acccbc18004058aada002acbc180020ab2f0600101820ccb680083332f06000820cccbc180041a8a391a20ccb680083332f06000820cccbc180041a8a3946351c8d8f1014160015c000c55000446218846a8c6a1c5500081114722c570015c001057001a55c00102030570015c001057000805504001541000410665ac00419997830004080c231a8e15c0057000446c88d508d518d47800ae000e2b8004088d458ae0041ab8004060ae0015ab800402a820020cccbc1800406070ae000aab800423630446a846a8c6a3c4320002b8002218d430ae00100aab8002aae00080aab800a3332f06000810180aab8002aae00080aab80041a85518d47000aeda001020ccb6800a3332f0600101820ccb6800af332f0600106a151c219010c88d498002aaa00062a8004088a39162baa800af332f06aa710698c0fd54003f55000834da8a391c0aaa8002aaa001069b51472446a3c00556d000815665b4005599978300080b155b400559783000834c608332da0020cccbc180041a6d451c8e10665b40041999783000834c88d5a8a391e6990c8000aada00102accb6800ab332f060010698c1060665b40055999783000834da85470aadb332f067206990c88d499a64328699610cba3643 (by decide +kernel)
def sp83_3 : Node := ⟨5,0xfc000000,0x14000000,24,0x3fffffe,0x3fffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p83_3 : Done 3 5 6 sp83_3 := certify (s := sp83_3) plain 0x200041014181ccb504900015c00051b188d8d46c72363c0057000146c6236351b1c8d8f22c811644005500041540021188946228cc4a2c570015c00111b188d8d46c72363c0057000415c0028cc51c8b15c00695700040c46c6a36391b1e2028002a80008aa000842350a2a80040ae002b80008ae0032ab80008404a31142b800ae00022b800407aae001eab80008ab32d6002bcccbc1800084049989458ae002b80020ae0034ab800204060ae002b80008ae00088da11a8d46c72363c832d4900015c00045700040a55c00295700010a55c00579783000104051455c0028cc11c8b411a8c0a55c00295700010a55c0010d40a846a351b1c8d8f0015db40004576d0015e5e0c000414576d000a0fe65b40057999783000133128b15db4003041996d0015e665e0c0004d40a846a351b1c8d8f10110015400045500040a55c0029570001156665e0d5ce10145500081555c0055570001156665e0d5ce20245557001555c001055999783573880c0a55c00295700010a55c001029570008351472c44a846a3400556d000415db40057978300040515db40057978300040c10665b400559997830004351472846a344000556d0001155b4001055996d00156665e0c00045599978300040515665b4005599978300040c15e65b400559997830001156665e0c0010d40a846a34556d99978339011331294150014c00108c6a1853000846224d42a30570015c00105700080f55c003d57000414e65ac002024d42a34570015c00111b45b50ab312a31a8e46c79165a920002a80010aa000815ab80056ae00042acccbc1ab9c2030aa00108a351229ab800aaae00082acccbc1ab9c4060aaae002aab80020aaae00106a1562251a002ab680020aeda002bcbc18002030aeda002bcbc180020608332da002acccbc180021a854688218959894a116580053000114c0010846a148c6a18570015c000457000422c88d508d518d438a600102b800ae00022b800caae000210126a15182b800ae00022b80020ae001014ab80052ae000214ab80020a732d6002bcccbc1800084049a85508d468ae002b80020ae001045b50ab312a31a8e15c0057000115c00111b45b50ab312911aa11aa31a8f22cb5240005700010ad5c00188c11c871455c0030d411c8d32d412388c11cb2d4123c00576d000115e65b4005799978300010715db4003041996d0015e665e0c0004d42a34cb5048e0fe65b400579997830001231ab2d4123c8b204591000555c000c5500041114721c550008451a8914d5c0055570004156665e0d5ce20302957000a55c001029570008350ab1128d00155b4001055996d00156665e0c00101c576d0015e5e0c00103041996d00156665e0c0010d42a34410c4acc4a5000550001154000815550005554000457999783553820315400103f55000fd54000857999783553840615400203d55000f55400045799978355388090fd54003f55000415e665e0d54e2031146a410c4b046a846acc4a540053000114c00203d53000f54c00045599978353388095c8000a6da000229b6cccbc19c8089a68b46356a1566252c459700040506070015c00211b188d8d46c72363c8b20002b80020ae00108c45198a39162b800ae00088d8c46c6a36391b1e40b6ab9c80a000ae00082b8004231146628e458ae002b800212706ae710188d8e0015c002095835738a2665e0d5cecc6a2c95835738c46c708228d508d4a800ae00082b80040ae002b800212706ae710182b800ae00082b80041a8d46800ae00104ac1ab9c61332f06ae76a351a459022e18d628d518d4b000ae00082b80040ae002b800212706ae71018002b800412b06ae718459022e18d628d488d508d518d4ba368b3000080c0e6196a48000ae00082b8004231146198a458ae002b8002236311b1c8d8f205b55ce404328002b80020ae00108c448ae002b800212706ae710182b800ae00082b8004186a191a002b80048ae001861a8646916408b86358a3546352c002b80020ae00102b800ae000849c1ab9c406000ae00184590c81164386358a3522354235823546352e8da2d06438c4ca368b (by decide +kernel)
def sp83_4 : Node := ⟨7,0xf0000000,0x10000000,28,0xffffffe,0x50d000c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p83_4 : Done 3 5 6 sp83_4 := certify (s := sp83_4) plain 0x100040620242600080c0e68480008200102080236d318898e44c7800aa001020800da820020cbc18002041a631131c898f34c8640d3219434cb1a65d1b2198000204050607350a9000104000841000815c0057000246c5236311b1a8d8e44c7800ae00042b800ceae0004148d8c46c6a3639131e20240020800208200108c4508200208002236311b1a8d8e44c7800aa00082a80050820034ab800206236351b1c898f101400104001118851040021188a104004100041fdad54e2030410010400108451c8546c6a3639131e4196a48000aa00088a350a2a8004228d450aa002a80020fed6aa710182a800aa00084228e42908a39102aa08008332d200082bc8beccb49c2a3630351b1c898f001540010550020d5400101455000a15400835500040c1540041835500040a55400419997830004051550400419997830004106665e0c001430351b1c898f10141500104000841000833128a350a8c350a8d1040041000246e26d31c898f22cb52400053000214c00203f55000fd5400083f550014e665e0c00082028d42a30d42a3453410014d0400088c31c8814d04003f4199978300020fd06665e0c001053419997830014d06665e0c0008d30c8d8a34da85472263c00536d00020fe05b4005399978300020a105b40030d431c8d105b4004199978300020fd06665e0c0041999783000214d06665e0c001828d36a151c898f34c81a648d32c69970002040506070015c00211b148d8c46c6a3639131e20002b80010ae00102b800ae00048d8a46c6236351b1c898f0015c000857000815c00675700022665e0d5ce20291b188d8d46c72263c4048005500041540021188a15c0057000446c6236351b1c898f0015c001057000815c006b5700080a15c00695700042665e0d5ce20311b1a8d8e44c7880a000aa00088c428aa00108c450ae002b80020ae0034ab800204060ae002b8002236846a351b1c898f0015c001457000815c00835700080a15c00835700080c15c002957000846c6108d46a3639131e20002a8002228d428aa00108a35142baa800aeaa00082bcccbc1aa9c4060aeaa002baa80020aeaa00106a28e508d46a3639131e002ab680020aada002acbc18002028aada00102ab6800ab2f060010142ab6800ab2f0600082acbc180040608332da0020cccbc18002083332f0600106a28e508d46a3639131e20282a002a80010aa000846350c2a80040ae002b80010ae0033ab800104050ae002b80020ae0034ab800204060ae002b80020ae001029a0800a682000820ccb580083332f06000810181a2b800ae00042b80022368c6a39131e002b80030ae00102b80106ae0010142b80106ae0010182b8008306ae001029a080083332f060010181a2b80056ae00108d8a46c6118d472263c400057000215c00102b57000ad5c00082b570015e5e0c0008101857000814d5c005357000214d5c005797830002080a14d5c005357000414d5c005797830004080c14d5c005357000414d5c0020d42a342b57000ad5c00082b5700040ad5c0020cc31cb50aa31a8e44c7800aeda00042bb6800af2f0600040c2bb680040aeda002bcbc180010af2f060010142bb6800af2f0600101820ccb680083332f0600106a151a20ccb680083332f06000420cccbc180041986396a1546351c898f10120015400085500080fd54003f55000215e665e0d54e202857550015e665e0d54e20d3182baa800aeaa001069b51472343f55000fd5400083f55000834da8a39662546351c898f00155b40020556d001565e0c002028556d001565e0c0020d31820ccb680083332f06001069b514723441996d00106665e0c0020d36a28e5989518d472263cd320002ab680010aada00102accb6800ab332f0600042acccbc18004050832b0332da71820cac0ccb69da85468832b0332da76a15662546351c898f155b6665e0ce40d32469941634cba36611b34 (by decide +kernel)
def sp83_5 : Node := ⟨8,0xe0000000,0x0,28,0x1ffffffe,0xd0d000c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p83_5 : Done 3 5 6 sp83_5 := certify (s := sp83_5) plain 0x1000406202426000c0e68481a658d32e8d90cc0001020283039989480007e00041f800407e001f8001236291b188d8d46c72263c005300020fc00675700020a46c6a3639131e2024001f800207e00148d8d46c72263c005500040fc00291b1a8d8e44c7880a0005200088c4285200108c45082002080020820035aa8002040605200148002108a390a8d8d46c72263c832d490001540011146a1455000a211472351b1c898f00154001055002460d5400101455000a1540097835500040fca400299997830004050d46c72263c405054002b00020ac0020cc4a28d42a30d42a342b000ac00091b89b4c72263c8b2d4900014c000853000814c0053000214c006b530002080a350a8c350a8d14c00530002230c7220533f000fded9c0008533f0004105ed9c002b7b9967000234c3236291318698e44c7800a60004298011f06a60004142980068a60020a980010a67e001fcccbc1800107e57332f060015cccbc1800103051a639131e699034c91a658d32e00040a0c0e002b8004236291b1a8d8e44c788000a600042980040ae002b8001236291b1a8d8e44c7800ae00042b80040ae0033ab8001106ae002bcbc180010405236351b1c898f10120015c0014550008462288451c8d46c72263c0057000515c0020570024e0d5c002028846a351b1c898f10150014c0009188614c0020570015c0008570019d5c00082029188d15c00570002231472191b1c898f0015c001857000815c0093835700080a15c0097835700080d15c00572b0006231a8846c5072263c4000530002431a8614c002057530015d4c000857530014e665e0c000820290c6a344153001054c00088c31c86230c7220536d3f0014cfe665e0c0008572b9997830015d9e665e0c0008191b141c898f0014db400082b816d0014e665e0c000818536d00080fe05b40053999783000214e665e0c00539997830002080a0a605b4005399978300080d0ae05b40053999783000214cae665e0c002b99978300020614e665e0c002b99978300060814cfe665e0c003f999783000215cae665e0c00183f99978300080a0e44c788090b1a65d1b308d9a00040607331290000f400103f000a3314722d1b1c8d8f0015400103d000b46c72363c43202194000ac00108c6a182b000846224d42a303d000f400103d000831128910400410004350a880acf4002b3d00040adfdac003d999783000408090c0d0ac002b0004231a8646d16391b1e4596a48000a600042980020aa002a80010aa0033aa800102030aa00128a35146625166228e468aa002a80010aa00081e958007a56000415beb480057332f060004080c2a9f800aa7e00042a9f80020aa7e56001e95cccbc1800107a57332f060015cccbc18001020305072363c0055000415400918355000406154002cc44a3455000fd5400103d2b000ae665e0c001018391b1e20002980020aaa6002aa9800a7332f0600040845860f54c0024c43148d1054c00415300040f5b4ac003d2b999783000ae665e0c0008108b0c458e46c7800a6da000815c0b6800a7332f060029cccbc18001021161829816d0014e665e0c0010342b816d0014e665e0c00103d2b999783000ae665e0c00108b0c458e46c7916408b24284596000540020d42a302b0023147220410010400084100055040010d30c10149f800527e00081eb595801a68b0c0abfb58007f332f0600081e95cccbc180057332f060008458622c411628d31869b2d1638150046e270b69b2d868b4190c79165a92069b2d868b4190cb800303800ae00108d8e46c79064320002b80030a600108c46918a391c8d8f0015c001857000815c0097835700080d231a8e46c7916408b2c002b8003118d438a200104628e470ae001e958003118d43a3683218f0015c001c570008231a8e15c0041150007231a8842c7106431e4190c81965883219746d0643308da2d064336 (by decide +kernel)
def sp83_6 : Node := root 3 5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p83_6 : Done 3 5 6 sp83_6 := certify (s := sp83_6) (push p83_3 (push p83_2 (push p83_1 (push p83_4 (push p83_5 plain))))) 0x8010181c000110111819000203101213000406073424000410008104011b698c44c72163c00550008104006d41002560d04001020d318898e42c79a640d328699632cba36600010181ccc4a40003f00040fc0021188a1040041000446c6236390b1e002a800207e001420800d2ae0008188d8e42c7880a0005600106a151815802371369b2d16390b1e4596a481a6cb459632cb80020303800ae00108d8c46c72163c8b20002a80020aa00108c450ae002b8002236311b1c858f0015c001057000815c00835700080a15c006957000420d5c005797830004080c46c72163c405000530004231a8614c0020570015c001057001a55c00102030570015c00108c6a191b458e42c7800ae000c2b80040ae0049c1ab8004060ae002b958003118d44236308b1c858f22c8000aa00042a800407eaa001faa800107eaa002acccbc1800104050aeaa002baa800ab332f06000810698c0fd54003f55000223147220553f00154fe665e0c0008553f999783000415cae665e0c010b6986154fe665e0c003f999783000215cae665e0c00182028536d410014d06665e0c00091b698c34c72163c00556d00080fe05b4005599978300080a10605b400559997830014e665e0c001020d31815c0b6800ab332f0600698608154fe665e0c003f999783000415cae665e0c00183f99978300080a14d06665e0c0041999783000846c51a630d31c858f34c8000a6da001020c0b680082a7332f060029cccbc18002041a6302b816d001054e665e0c00cb0c1029a0cccbc1800a683332f06000429a0cccbc180040aa7f332f060014698c34d968b1c858f00205b4002053996d0014e665e0c0020d31815c0ccb6800a7332f06001020b6cccbc180061a6cb458e42c79a6cb459034d968b24699422cb1965d1b459846d16688b368dc4da67009e07e05e00410002111a831040020cc4a2855001540008446a0c4451c8805554001555000105554000815550005556665e0c0004155599978300156665e0c0004080c556b000fe665e0c0008155599978300156665e0c00080c20157f6b0005556665e0c000815559997830005556665e0c000843062ac9bfccb59c4086242843166a1518208008200044628e4402a82000aa0800102a8200080ab3a08002a83332f0600046986155ac003f999783000205506665e0c0041999783000206080a10400410002104001541000434c30402a82000aa0800102a82000820ccb580083332f06000420cccbc18002041165a914698c34c708200208001088d41a37136990c79165a9200029800107aaa00126218e458a6aa00186a151a6a18e4702a82000aa08001188639128d8b34da8547800a6da00040ac0b6800a7332f0600041620b680061a86391a6a151c20b680083332f0600048d8b34da85479a640d32400288001088d418a200101fa88007ea200041fa8800a3332f0600041014208a800822a0004208a80040822a00208acccbc180008822b332f060004208acccbc18007e2b332f06000410208acccbc1800822b332f060004208acccbc180040862428432235166a15180aa08002a8200044618e4402a82000aa0cccbc1800102a83332f0600080aa0cccbc18002a83332f060004698605506665e0c001541999783000205506665e0c00182028d36a151c208a800822a0004208a80040822a00208acccbc180010822b332f06000a208acccbc18007e2b332f06000410146990c869478865a920002980008a6000420a980082a6000220a9800a3332f06000204068635121ea98007aa600021ea980011885488d45800a6da00040accb6800a3332f060004060accb6800a7332f060004223516699000145b4000851996d00146665e0c000843060ac0ccb6800a3332f06000421911a8b145b6665e0ce40d3219134da85491a643266990cb807cc003cd23643368dc4da643388dc4da6433a8dc4e16d365a2cf2371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 8, a = 4
namespace Sieve14
def sp84_1 : Node := root 4 4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p84_1 : Done 4 4 6 sp84_1 := certify (s := sp84_1) plain 0x4004060000840480010191110001f800207e560069a2c31961c00413f000415cac007f6d2b000ae65b40008108b0c658722c4116288b16698c00020320ca88000fc00083f0004342142b410014d040008d30c6987000fd040008996d4100051ad4d04007b6d4100020634c384050007a000845850c208a801a6cb45a0c861c4208c8822d064316000406002080021a618d30e2188001040008410004342142b410014d040008d30c6987000fd0400083f4100041fdb5040041996d0004051edb5040041996d000210665b40041996d0002040634c3840500082000421a50620800202a820029a0800102b32da820020ccb68001020302a82000aa080010869419a6430e000aa0800182a8200080accb6a08008332da00080c0aa0800822b32da000621a508698610c38862000413f0001104fc0010293f000a4fe65b40004293f996d000fe0e0665b400041014413f00104fe65b4003f8381996d00020422c30527e00149fccb680008865a9081f94ccb68002b2f2b070332da00020acbcac1c0ccb6800102b2f2b070332da0061a2c182b2f2b070332da000acbcac1c0b6800082b2f2b0702da0006080a209f95ccb68002b2f2b070332da000269a2c31161c003d6b5700040a64e0d5c003f8381996d0004050ae4e0d5c003f8381996d000fe0e05b40008108b0c0ac9c1ab8002b2f2b070332da004583040565e560e0665b40015979583816d00020565e560e05b4000c15979583816d0004050565e560e0665b40015979583816d000434c2916188b0e4588000f5ad5c00102b938357000f6560e0665b4009383816d00020422c302b2706ae000acbcac1c0ccb6801060c101597958381996d000ae5e560e05b400042b979583816d00040a65e560e05b400148b0c45a0c861c003d57996d00041ad5e65b4009383816d000422c302ad6af32da000acbcac1c0b680020572f2b0702da000c45a0c861c8b4190c411683218922c50862cd3218c34c8634d365a2c71a6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 9, a = 2
namespace Sieve14
def sp92_1 : Node := ⟨7,0xe8400000000000000000000000000000,0x0,112,0x15ff55ff55ff55ff55ff55ff55ff54,0x33510000f351000000000000f350⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p92_1 : Done 2 7 5 sp92_1 := certify (s := sp92_1) plain 0x100080c1012181a1c1e80888c9092989a9c9e8a35c00008242c3234363a3c3eab458000000200040d452356c9a36cd1b968dd346eda37ad1be66dfacc9602221ab39a4b1d658ecac76963b6b1dd58ef2b77dabd472000203080a0b0c0c8e0e8f0faad16029b1620000008d44300040d45211d5691a853356c1ab68d5b668dc346e5a378d1bd68df336fc8eab008bc47218cab45a000000200020d44a02a0044d45335164d5b668dcb46e9a376d1bd68df336fd16ab0190e83500000046a21800206a2908eab48d4299a8b045aad4360b4054002b00046aec68b8a9586a546c56cd1b868dcb46f1a37ad1be66dfa2d5602c68bc4721d06b2c76163b2b1dc58eeac7795bbed5a2f51cc00102c3a3c3eaf458000000400040d454356d9a37ad1be66dfaccd601172115784d658eeac7795bbed5a2f51d0001012282c383a3c3eaf4580b335900000043511200103515062bd654b56d1ab6cd1bc68deb46f99b7e63558045e63251599cd4000540051a89600081a8a86a2a5a8b44566b2d9a378d1bd68df336fd16ab008bd06b2c77163bab1de56efb568bd47480020406090b0c8d0d8e8f0fabd1602bb1622acd640000008000435118001035148d4541ad56a1ac56356c9ab6cd5b96add356eda37ad1be66df9ad560321cc6621ab39a400000202a0024d44b00040d45235150af4558d45921ab596cd5b96add356eda37ad1be66dfa2d560321d06b23aac9cc6ca1aac9cc741b400000402a0024d44cb51348f4d64d80040d45235150af4558d45921d3596c8ebd65ca1af5974863ae5db46f5a37ccdbf47aac0663a0db58eeac7795bbed5ea3b0001020243034404850586064686c7074787d5e8b015d8b11666b20c5564e632400000400021a88c6a2a5ab5ad5b26adb356e5ab74d5bb6adeb46f99b7e6b5580c87319800000200010d444b51186b551a001035148d45418af59526b55a86b1586b55ac58a956b56c1ab64d5b46adb356e1ab72d5ba6addb56f1ab7ad1be66df9ad560321cc66abd16821aab9d06900000080008351280a8014b515ad459356d9ab72d5ba6addb56f5a37ccdbf45aac0643a0d4000001000106a249a89445aa9600081a8a46a2a1a8a957a2ac57a2ad6a2c10d9acb245aad4360b445aad830d4ad9ab70d5b96add356edab78d5bd68df336fd16ab0190e83591d4b98e83600000086a22400106a2611eaa641500246a2b1569acad6a2c9a8b459a6b2d9ab74d5bb6ade356f5a37ccdbf47aac068398d9000002000106a249a89847aa9a0540091a8a96a2b15e9acad6a2d1569acb6475eb2e5ab76d5bc6adeb46f99b7e8f5580cc741b400000435112000835124d44c23d54ca3d54d18863936001035148d45418af5952af455862aae56b516086cd6592ab3496886ab25b23d56b1b05c23d56b162c5728f55b061ad5d23d561ad58b15db56f1ab7ad1be66dfa3d560331d06d8000008000435118000835128d44c1ad56218c4e351526abd656b51648acd65b23af59728ecd65d23aec976d5bd68df336fd1eab0190e63a0dc000001000086a225a88c35aa8d00081a8a46a2a0c57aca935aad4358ac35aad62c54ab5a8b06a2c916ab50d82d116ab50d82d91eab58d82e11eab58b162b947aad6360ba47aad62c58aec15000a400102900080a40081638ea58ab56ac5780a800520008148004357638c62ad58a95ab15eb46f99b7e8f5580b1e43a0e637563bcaddf6af51da (by decide +kernel)
def sp92_2 : Node := ⟨7,0xe8800000000000000000000000000000,0x0,112,0x7ffffffffffffffffffffffffffffe,0x7ffffffffffffffffffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p92_2 : Done 2 7 5 sp92_2 := certify (s := sp92_2) plain 0x80080c0e0f40484c4e4f451ae0000816171e1f57a2c0000002000206a2a1ab6cd5b768df346fd666b008321c845667358001500166a25c00206a2a1a8b64566b2dda37cd1bf45aac020c87a0d758ef2c77dab4190f51d0001018242634363c3eaf4580aac590000004351180010351506b55a86b158d5b26ad9b56e9ab76d1be68df9ad5601a643c87319886cce6921aab9d069a1aac9cc741b400000402a0024d449b5134875536001035148d4542bd1563516486cd659a1d3596c86ab25ba1af5974834d661ad5db46f9a37e8f558021e63a0db58ef2c77dab6990f51d80010181c20223032383a3c3eaf4580aac590000004351180a801135154d5ae6ad8b56c9ab66d5b96add356edab7ad5be68df9ad5601a790e63300000086a2308eaac8b423800206a2a0d6ab50d62b015000540021ab69a2daa559a951ad57356c1ab62d5b86adcb56f1ab7ad5be68df9ad5601a6cb45e2390e63395e8b410555ce834400000800041a8980540099a8ae6a2d5a8b659a6b2ddab7ad5be68dfa3d56011798e836000000800041a8916a2611eaa641500246a299a8ac55a2ae6a2d1569acb5556692d905564b76ade356f5ab7cd1bf47aac022f31d06c8000010d44600020d44c1ad56218c4e02a0044d4551aa7595cd458b5164b34d659a3b359728e9d65d23a6c976d5bd6adf346fd1eab00d3c8731d06e0000010d44600020d448b51308f55326b5588631388b558c5a814e80040d45135150af45546b55a86b158ab45ac5aa5573516082cd658a9b34964829b259a3d56b1b05c23d56c182b572af45b063a55d2ccd63a560ad5d82a000a800402a00200a80101a71d4b156ad58af0150005400201500106ada710c752c15ab562bd6adf346fd1eab00d3c8731d06e8000010d44611d5591684700040d4541ad56a1ac5602a000a800402a004069a2daa559a951ad5735160d458a3d56b1b05c23d56b1b05c82a000a800402a0040b1b4e3a962ad5ab15e02a000a800402a0040b1b4e3a962ad5ab15e82a000a80043576369a2d116462a563a961ad5ab15f346fd1eab016369b2d1788e4398e837963bed5b4d968bd47700080c0e0f0fabd1602aad680000020d44c02a004cd453b516caacd25bb56f9ab7e8f55808da0c8798e83600000106a260d6ab10c62701500226a28da8b2536692cd1d3acba474532edab7cd5bf47aac046e26d321e4398e83700000106a260d6ab10c6270150005400411b69a2da855989518d4f00040d450b5160a2cd258a3d56b1b05c2bd16c18e85720a8002a00200a8010236d38ea58ab56ac5780a8002a00200a8010236d3a862ad63a15ab15e82a000a80083571b69a2d116462a563a961ad5ab15f356fd1eab011b89c2da6cb45e2390e63a0de0000081a8b047aad6360b80540015002058e36d38ea58ab56ac5780a8002a0040b1c6da68b445918a958ea586b56ac57c0a80357638db4d1643405161598161a162a563a948ad5ab15fa3d5602c75ba9d2e871b89c2e06d365b0d168321e0388e4398e837dab8dc4e170369b2d868b4190f51de001c1e809c9ed5d8d868321d83a0ea3c1abd1d8da6cb61a2d0643 (by decide +kernel)
def sp92_3 : Node := ⟨8,0xe4000000000000000000000000000000,0x0,120,0x1f5f5f5f5f5f5f5f5f5f5f5f5f5f5f4,0x3500f5000000f500000000000000f4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p92_3 : Done 2 7 5 sp92_3 := certify (s := sp92_3) plain 0x400102028303a0212222a323b0313232b3338005068707a02526a72780080d0e8f0faccd602c1a0adda56eeab77953bed5e046f5237b51bdc89ef6af4763e000041014181a1c1e80849094989a9c9e8635c0000420243034383a3c3ea7458000000100040d451356c1ab64d1b868dd336f19b7acdbe64dfacc5602129d1680000004001035144d45821d5691b059346e1a374cdbc66deb36f9937e875580b1e23a0d258ec2c7695bb8addd56ef2a77dabd4710004090d0e8f0fabd1600000010001035150d5b268dd336f59b7cc9bf599ac048435e534963b4addd56ef2a77dabd474000108090c0d0e0e8f0fabd1602bb16129d1680000004000835124001035144d4542bd155351608755a46c164d5b86add336f19b7acdbe64dfa1d560311d06923a5731d06c0000004001035144d45821d5691b05923d56b1b05c052001f8001357638dc74ac35ab362ba66de336f59b7cc9bf47aac058eb71bc4731d06d2b7715bbaadde54efb571bd475237b11bda8dee44f7800105068707a0212526a727b5763b0741d478357a3b1f200040a0d0e0f40444a4d4e4f451ae0000410141a1d1e1f55a2c0000001000206a291ab60d5b468dd336f59b7cc9bf5992c04455a2d0000001000206a291a8b045aad4360b468dd336f59b7cc9bf45aac058f21d06a2c7695bbaadde54efb57a8e4000a10141a1d1e1f57a2c0336653295e8b400000106a25000206a2a9a8b04566b2d1ab74cdbd66df326fd16ab01a0d43362e83695bbaadde54efb57a8ea46f6a37b913de0008141a1c1e8088949a9c9ed5d8ec1d0751e0d5e8ec7d000101420283034383d01111521293135393d146b800010546874787d568b0000000400081a8a468dab46e9a37acdbe64dfacc960222c75563b4b1dd56ef2a77dabd472000202880a0a8c0d0e0e8f0faad1602cc9620000008d44280040d45210ab594ad5b06ada356d5a370d1ba68de346f59b7cc9bf21aac064315568b4000000400041a8946a295ab6ad1ba68deb36f9937e8b5580c8741a80000023510a00103514842ad652b51608b55a86c1688b55a850b15ab46e1a374d1bc68deb36f9937e8b5580b1e8390d558ec2c76963b8b1dd56ef2a77dabd47280040a8d0e8f0fabd1600000010001035150d5b568dd346f59b7cc9bf599ac048455e335563b4b1dd56ef2a77dabd474000405080a0a8c0d0e0e8f0fabd1602ccd640000010d44500040d45419af5954d5b06ada356d5ab70d5ba68de346f59b7cc9bf33aac0663295e8b41156b500000106a251a89500081a8a86a2a9a8b04566b2d1159acb56adc356e9a378d1bd66df326fd16ab01a0d5000002000106a261a8aa6a2d5ab74d1bd66df326fd1eab0198e83600000086a22800206a2a0cd7acaa6a2c1a8b459a6b2d51eab58d82e11eab58b362ba68de346f59b7cc9bf47aac058f41cc6d2c77163baadde54efb57a8ea0004080c151a1d1e1f57a2c05792c4559ac8000001000086a23000206a291a8a835aad4358ac6adab56e9a37acdbe64df9ad560321cc660000008d44a80040d45235150af45588aad65ab56e9a37acdbe64dfa2d560321aa00000435134001035148d4542bd1563516a8ebd65d346f59b7cc9bf47aac06636963baadde54efb57a8ec000405101415181a1c1d1e1f57a2c05992c4215d9390c555a2d0000001000106a251a8a56a2b5ab6ad5ba6adeb36f9937e8b5580c8741a80000023510a0008351288b552a00103514842ad652b5150af455842aae56b51608b55a86c1688b55a850b15ab56e1ab74d5bc6adeb36f9937e8b5580d0721aa8ea5cc741b000000835130d44d00040d4523514ad4582ab34968aacd25aa3d56b1b05c2bd16c18c5d356f1ab7acdbe64dfa3d56023798e836800000400041a8946a260d6ab10c6271a8a54556b2d5a8ba6adeb36f9937e8f55808de4398e83700000046a21400206a290855aca56a2c116ab50d82d116ab50a162b547aad6360b847aad6360ba0a4002900040a40081638dc752c55ab562bc0a4002900046aec71b8863a950ad5ab15eb36f9937e8f5580b1d6e3798e8390dd56ef2a77dab8dea3b51bdc89ef00050a0d0e0f40454a4d4e4f6aec760e83a8f00004050a0d0e0f4044454a4d4e4f6aec760e83a8f46af4763ea (by decide +kernel)
def sp92_4 : Node := ⟨9,0xe0000000000000000000000000000000,0x0,124,0x1ffffffffffffffffffffffffffffffe,0x50d000d0000000d000000000000000c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p92_4 : Done 2 7 5 sp92_4 := certify (s := sp92_4) (push p92_3 plain) 0x1000406808486c0c4c6e0e4e6000c0e808c8ec0ccce00101c1e80909c9e0020303c3eb33580b0682c76153bca9df6ac8780004060787d5e8b0000001000081a8a86a2c1ab70c9be64dfabd160087400000206a2c11eab58d82e1937cc9bf47aac058eb71b21e63a0d854ef2a77dab8d90f51d089ee44f7b57a3b190f81a7d8d3eed5e8f3763adc6c87e001e000820283034383d010921293135393d146b80000860687074787d4e8b0000000200081a8a268dc346e9a378d1bd68df326fd662b00d384b1d858ed2c77163bab1de54efb56d3d4710004090b0d0e8f0fabd1600000010001035150d5b26adb346e9a37ad1be64dfaccd602421d56921af09acb1da58eeac77953bed5ea3a0000820284048505860687074787d5e8b015d8b094e6b2000000200021a88a00081a8a26a2a0ceab48d62a9ab60d5b26ada356d9ab70d5ba68de346f5a37cc9bf33aac062398ca57a2d0000000800106a2482900286a2a9ab68d5b66adc356e9a378d1bd68df326fd0eab0188e8349152b5000000200041a8926a25116aa5800206a289a8a857a2aa6a2c10eab48d82c9159acb443aad83152ad9ab70d5ba68de346f5a37cc9bf45aac0623a0d6474ae63a0d8000000800086a22800206a289a8a833aad2358aa6a2c10eab48d82c9a8b443aad2360b647aad6360b80a4002b00020ac0021abb1c74ac35ab362ba68de346f5a37cc9bf47aac058f11cc741b4b1dc58eeac77953bed5ea3a8002030486874787d5e8b01558b200000086a23000206a2a0d6ab50d62b1ab64d5ba68deb46f9937e6b558069e4398cc435673480000080a40049a89a00081a8a46a2a15e8ab1a8b243a6b2d90d7acba68deb46f9937e8f5580cc741b4b1dd58ef2a77dab69ea3b000203034404860687074787d5e8b01666b20d58b90e63300000086a231a88d00081a8a835aad4358ac559ad62d0ad6ad8356c9ab70d5ba6ade356f5a37cc9bf35aac034f21cc66abd16821aab9d0690000010000835130d456b5164d45b356e9ab7ad1be64dfa3d560331d06c0000010000835124d44c23d54d00040d45235150af4558af455ad45821b35964aacd25a21aac96c8f55ac6c1708f55b061ad5d356f1ab7ad1be64dfa3d560331d06d0000010d44600020d44c1ad56218c4e3515ad45923b35974d5bd68df326fd1eab00d3c8731d06e0000010d4463511a0010351506b55a86b158ab45ac5a15ad458351648f55ac6c1708f55ac6c174148005200101480102c6d38ea58ab56ac57814800520010d5d8da71d4b156ad58af5a37cc9bf47aac058da790e8398dd58ef2a77dab69ea3b40008404860687074787d5e8b015d8b094e8b4000000200041a8920a400a1a8aa6a2b15e8ab9ab70d5ba6ade356f5ab7cc9bf43aac034f11d06923a5731d06c0000004000835124d44c19d56118c4d00040d45135148ab454cd45821d5691b0592ab34968a745b061a95b23d56b1b05c052001580010560020d5c6e3a561ad59b15d356f1ab7ad5be64dfa3d56023788e63a0da0000041a89835aac43189c0a40089a8b2474eb2e9ab7ad5be64dfa3d5602371369e4398e83700000106a260d6ab10c6270d6ab10c627400206a289a8b0536692c91eab58d82e15e8b60c74aba0a4002900100a400811b69c752c55ab562bc0a4002900106ae36d38ea58ab56ac57ad5be64dfa3d5602371369e4398e837400000200081a8a26a2c10eab48d82c91eab58d82e029000ac00082b002058e371d2b0d6acd8ae829000ac0081638db4e3a962ad5ab15e052001480102c71b69c752c55ab562bd0a4002b00026aec71b69a22c8c54ac752c35ab562be64dfa3d5602c75ba9c6e26d3c4721cc741bca9df6ae371369ea3b913de00141a1c1e80949a9c9ed5d8da760e83a8f00002080a0c0d0e0f4042484a4c4d4e4f6aec6d3b0741d479357a3b1b4fb1a7dc000814181d010915191d818995999c00202834383d01212935393dabb1d83a0ea3c00008202834383d0109212935393dabb1d83a0ea3c80014202834383d0115212935393dabb1d83a0ea3d4000818202834383d010919212935393dabb1d83a0ea3d8d3eed5e8f3763adc6fc357a3cdd8eb71bf4 (by decide +kernel)
def sp92_5 : Node := ⟨8,0xd4000000000000000000000000000000,0x0,120,0x1d5d5d5d5d5d5d5d5d5d5d5d5d5d5d4,0x1d5d5d5d5d5d5d5d5d5d5d5d5d5d5d4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p92_5 : Done 2 7 5 sp92_5 := certify (s := sp92_5) plain 0x800406074044464760646667000c0e0f404c4e4f00101c1e1f599ac0583415bb8adde52efb568bc08dec46f7217bdabd1d8d17c00010202830383d0111212931393d146b8000104050606870787d568b0000000400081a8a46ad8356d1a370d1ba68de336f98b7eb3258088ab45a000000200040d452351608b55a86c168d1b868dd346f19b7cc5bf45aac058f21d06a2c76163b4b1dc56ef2977dabd47200040a0d0e0f0fabd1600000010001035150d5b468dd346f19b7cc5bf599ac048455e335163b4b1dc56ef2977dabd474000405080a0c0d0e0f0fabd1602ccd640000010d44500040d45419af5954d5b06ada356e1ab74d1bc66df316fcceab0198ca57a2d00000041a89400081a8a86a2a9a8b04566b2d1ab70d5ba68de336f98b7e8b5580d06a0000010000835130d45535168d5ba68de336f98b7e8f5580cc741b00000043511400103515066bd65535160d45a23d56b1b05c23d56b166c574d1bc66df316fd1eab0163d0731b4b1dc56ef2977dabd4750002080a0c0d0e0f0fabd1602bb1622ad1680000008000835128001035148d4542bd156351608b55a86c168d5b86add356f19b7cc5bf45aac0643a0d44752e63a0d80000041a8986a26800206a291a8b0556692d11eab58d82e15e8b60c62e9ab78cdbe62dfa3d56023798e836800000400081a8a46a2c116ab50d82d11eab58d82e11eab58d82e82b000fc0011abb1c6e3a962ad5ab15e336f98b7e8f5580b1d6e3790e63a0dc56ef2977dab8dea3b11bdc85ef00040a0c0e0f40444a4c4e4f6aec760e83a8f06af4763e80010181c1e8090989c9e8a35c00010282c383c3eaf458000000400040d454356d1ab6cd1bc68df316fd666b008b908acce6a000560028d44b00040d454351688acd65b346f1a37cc5bf45aac022f41acb1dc58ef2977dab45ea3a00020304048606870787d5e8b01558b200000086a23000206a2a0d6ab50d62b1ab60d5b26adc356e9ab78d1be62df9ad5601a790e63315e8b410d55ce834800000800041a8980ac0091a8ac6a2c9a8b459a6b2d9ab74d5bc68df316fd1eab0198e836000000800041a8926a2611eaa6800206a291a8a857a2ac6a2c10d9acb2556692d10d564b647aad6360b847aad830d6ae9ab78d1be62dfa3d560331d06d0000010d44600040d4541ad56a1ac5635160d45923d56b1b05c23d56b1b05d056001580043576369c752c55ab562bc68df316fd1eab016369e4398e837163bca5df6ada7a8ec0010181c1e1f57a2c0555ad00000041a8980ac0091a8a66a2d1559a4b66ade356f98b7e8f55808da2f31d06c0000020d44c1ad56218c4e00040d45135160a6cd25923d56b1b05c2bd16c18e957415800560020d5c6da71d4b156ad58af1ab7cc5bf47aac046e26d3c8731d06e0000040d45823d56b1b05c056001580102c71b69c752c55ab562bc0ac01abb1c6da68b445918a958ea586b56ac57cc5bf47aac058eb753a5c6e270b69b2d1788e4398e83794bbed5c6e270b69b2d17a8ee42f780060707a0262727b576365a2ec1d0751e0d5e8ec6d365a2fb197dc0010181d0111191d8191999c002030383d012131393dabb1a2ec1d0751e000081014181c1e80889094989c9ed5d8ec1d0751e800080c10181c1e80888c90989c9ed5d8d1760e83a8f632fbb57a3cdd8eb71b45f86af479bb1d6e368b (by decide +kernel)
def sp92_6 : Node := ⟨9,0xe0000000000000000000000000000000,0x0,124,0x1ffffffffffffffffffffffffffffffe,0x1ffffffffffffffffffffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p92_6 : Done 2 7 5 sp92_6 := certify (s := sp92_6) (push p92_2 (push p92_1 (push p92_4 plain))) 0x205e0010181d0111191d8191999c00383d01393c0040787d666b0160d056ef2b77dab4190f0237b91bded5e8ec68321f000040a0b0e0f40444a4b4e4f451ae0000410141a1b1e1f55a2c0000001000206a291ab60d5b468dd346ed9b7ccdbf5992c010e22ad1680000008001035148d45822d56a1b05a346e9a376cdbe66dfa2d5602c643c8741a8b1da58edab7795bbed590f51c86628e751d4001416202834363c3eaf458066bd2650002a0014d44580040d45519af5956d5b06ada356e9ab76cdbe66df99d56008798cb57a2d00000041a89400081a8aa6a2ada8b04566b2d1ab74d5bb66df336fd16ab0043d06a19aec9d06d0002a0014d44580040d45519af5956d4583516866cd65d18d35966c576cdbe66dfa3d5602c643d0731b6adde56efb5643d475a37b91bde0008161c1e8088969c9ed5d8c8760e83a8f06af476321f400f80040610141618191c1d1e1f57a2c05762c40000011a8866ad8356d1ab6cd5b86adcb56f1ab7ad5be66df91d5602368bc47218cab45a000000200020d44a02a0044d45335154a74d65735164d5b66adcb56e9ab76d5bd6adf336fd16ab0190e83500000046a21800106a2508eab08c425800206a2908eab48d4299a8a857a2ac53a2d428d6ab9a8b045aad4360b4054002b00040ac0041ab45c54ac352a362b66adc356e5ab78d5bd6adf336fd16ab008bc4721d06b23a9731d06c0000020d44c351320a80123514cd45a2ab3496cd5bc6adeb56f99b7e8f55808da2f31d06c8000008000835128d44c1ad56218c4e02a0044d453351648a9d65b351728e9d65d23a75976d5bd6adf336fd1eab011bc8731d06e0000008000835128d44c351326b5588631386b55886313a001035144d4522ad15335160a6cd25922d56a1b05a2ad16c18a956c8f55ac6c170af45b063172af45b063a55d2bd16c18e95760a80052000814800805200408dc752c55ab562bc054002900040a40041ab8dc55ab562c752bd6adf336fd1eab011bc8731d06e8000008d44300040d45211d5691a853351608b55a86c1680a8005600081580102c68b8a9586a546c56c8f55ac6c1708f55ac6c1720a8005600081580102c71b8ea58ab56ac5780a8005200081480102c71b8ea58ab56ac57a0a800560008d5d8e368b445918a958ea586b56ac57ccdbf47aac058eb71b45e2390e63a0de56efb571b45ea3b91bde000c1a1c1e808c9a9c9ed5d8d1760e83a8f000020406090a0b0d0e0f40424446494a4b4d4e4f6aec760e83a8f46af476345f6007f700060740464760666700080e0f40484e4f6aec68321d83a0ea3c000182034383d01192135393dabb1a2ec1d0751ec000c0e101c1e808c8e909c9ed5d8d0643b0741d47bb57a3cdd8eb71b4190fc357a3cdd8eb71b45a0c87ec00080d01090d81898dc1c9cc0010181d0111191d8191999c002030383d012131393dabb190ec1d0751e00010181c1e8090989c9ed5d8da643b0741d47a1a7d8d3eed5e8f3763adc6c87e000081014181d01091115191d81899195999c00283034383d01293135393dabb1d83a0ea3c0000820283034383d010921293135393dabb1d83a0ea3c8001020283034383d011121293135393dabb1d83a0ea3d000101420283034383d01111521293135393dabb1d83a0ea3d4000820283034383d010921293135393dabb1b4ec1d0751ec69f70002040506074042444546476aec71bac6c1cc7418c751f0d5e8f3763adc6fd000101820303a02121a22323b03131b233338005860707a025a62727b576321d83a0ea3c00008242c3034383d0109252d3135393dabb1d83a0ea3c800080c20282c30383d01090d21292d31393dabb190ec1d0751e60008101416181c1e8088909496989c9ed5d8c8760e83a8f40002040608090a0b0c0d0e0f4042444648494a4b4c4d4e4f6aec760e83a8f6000203080a0b0c0e0f404243484a4b4c4e4f6aec6d321d83a0ea3dc000c10181d010d11191dabb1c6c8758d8398e8318ea3e000041014181d01051115191dabb1c6d1758d8398e8318ea3e9abd1e6ec75b8d90fdb57a3cde4ec75ba9c6e26d321fc6af479bc9d8eb7538dc4da643 (by decide +kernel)
def sp92_7 : Node := root 2 7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p92_7 : Done 2 7 5 sp92_7 := certify (s := sp92_7) (push p92_6 (push p92_5 plain)) 0x402030383c3e0000a020b030b838bc3c800101a02121b03131b8393980020303a0222323b03233338004060707a02426272780080c0e0f0faccd602c1a0b1d856ee2a7794bbed5e00010181c1e1f57a2c0000004000206a2a1a8b06adc336f1937cc5bf57a2c0500000081a8b047aad6360b866de326f98b7e8f5580b1d6e3798e83615bb8a9de52efb571bd474237b113dc85ef6af4763e00010181c1e8090989c9e8a35c00010202830383c3eaf458000000400040d454356c1ab68d5b868de326f98b7eb3358090af45a000000835128001035150d45822b35968d5b868de326f98b7e8b5580d06a0000010001035150d458351688f55ac6c170d1bc64df316fd1eab0163cc741b0b1dc54ef2977dabd47400080c0e0f0fabd1602aad680000020d44c00040d45235160aacd25a23d56b1b05c356f1937cc5bf47aac046f31d06c0000040d45823d56b1b05c05600d5d8e36d38ea58ab56ac578c9be62dfa3d5602c75ba9c6e26d3c8731d06e2a7794bbed5c6e26d3d476227b90bde0010181c1e8090989c9ed5d8da760e83a8f06af476369f434fb197ddabd1e6ec75b8df800ffa22fdb57a3cde4ec75ba9c6e26d3f800ffad5e8f3793c5d8eb753a5c6e270b69b2d17f9abd1e6f278bc1d8eb753a5d0e371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 9, a = 3
namespace Sieve14
def sp93_1 : Node := ⟨5,0xf840000000000000,0x1000000000000000,48,0x15ff55ff55ff54,0x15ff55ff55ff54⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_1 : Done 3 6 5 sp93_1 := certify (s := sp93_1) plain 0x2000810182024282c3034383d156a800055000258ca2c6596332b19b58ce2c675633cad9f001b40009632cb19b58ce2c675633cad9f202200154001069001258cb2c6616332b19a58cdac671633ab19e56cf800d20008b19658cdac671633ab19e56cf9012000aa00042a800211b1430aa002086a5248a95282a800aa00042a80022c7152b0d4a8d8a596330b19958cd2c66d6338b19d58cf2b67c8c744a00019c0008670004055a4006769000219eb665a4e101800678300021a60c0069ad9900020620454ac74aa2001a400086900041a40069000215e65a4e101857693a05352c352c752a426001540020550014582596336b19c58ceac6795b3e003580040aa002cb19b58ce2c675633cad9f202800154002160891ac0048550014455d92596334b19b58ce2c675633cad9f31153280006b0008576289155ace810d6b156aa0a4005500021540020cd8a28550014455d9259609958cdac671633ab19e56cf998a8940003380010ce001015b5800ced6000433d6ccb59c405000cf06000435c1800d75b32000414408a958e9544003580010d6001035800d600042accb59c4050aad674086b5a6b58ab55054002a80010aa0010b04499b14518b159b1458aa002086b524b04a21ad62ad4b23a54c23a558b14c8ae002b80010ae00102b800823a561ad59b14d0ae002b80010ae0010b1c74ac35ab162b3629b58ce2c675633cad9f33147280006700020adac0024c53648b0019e0c00083daf8300156beb66400082c81152b1d2a88006b000857628b155ace810d6b156aa0006b00021ac00206b001ac000855996b3880a5d029ad61ad588954800ce00043380042bb144ae811d2b4d6acc4aa8ac004100041040020d58a3041001058249156a510d6b156a591d4a611d4a651d4b0d6a690d6b1d4a6c4100104001041000858e3a962ad5ab14e2c675633cad9f350d1280006900041a4002041576938c15da4e810d4b1d4a90006900041a4002041556b38c155ace810d6b556b156aa0b0004100041040021608935628c3162b5628d10400416092455a94435ac55a964752984752b162994752c35a9a435ab162c7529b1040041000410400204100104752c55ab5629c104004100041040021638ea56ac562253ab19e56cf988a994062a586a58ea548003480042bb1468aad674086b58ab550003480020d2001020aab59c62e81556b0d6ac44aa46b693c752c55ab152b50aac2d00104000841000423628610400410d6a49156a505500154000855000415400410d6b156a8d8a591d4a611d4a64570015c000857001046e3a961ad59b14d0ae002b80010ae00208dc35ab362c7529b1040041000410400411b8ea58ab56ac53820800820008208008237156ad58b1d4a744100104000841000458e36d42acc4a8c6a795b3e463a2501aa562a563a55119a961a963a952000ce00043380020ce0020ba046daa562a559a961a969a9518d53236b91b5e000c16181a1c1e369d0000d20020b19b58ce2c674696d3a02362a6001ac0041609658ce0d6da74062c566c556003480082c12cb04d882da7406ac558003480082c12c20b69d018b15ab15699b151b15ab157236bd63600004080c1216181a1c1e862ae50000ce00043380080cea6da72433b69d022a563a551000d20008b19958ce2c674696d3a04352a40019c000867000419c00417408a9546c586a58e954c6218a54800ce00043380082e810d6b152ac58aac006900041a4004055416d39458265740aac56a1558003480020d200202aa0b69ca2e81558ac58ad42ab40067000219c00106700105d022a563a551b169a95a8557236bd63b059000102030404850586068707a2ad50000aa0004b19958cd906da7408a954434b69e1a963a9520dad2786a546c58a958ea54c002a80042c66c6b6d3a0455aa80015400206d001258cd2e815d8ac44aa400550002154002160995d029b16bb1598955000aa00042a80040aa002036800da000435ccb69c8090aed6da730ba05362d762b162b312ab1b5a4f0d4ad58b156b1d4ab06d693c352b562d762c752b112ad1b5a4f0d4a8d8ad58b4d8b5d8acc4b1d4ab91b5eb1d82d163 (by decide +kernel)
def sp93_2 : Node := ⟨5,0xf880000000000000,0x1000000000000000,48,0x7ffffffffffffe,0x7ffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_2 : Done 3 6 5 sp93_2 := certify (s := sp93_2) plain 0x1000406101416181c1e8ab540002a80012c6656336b19c58ceac679633e003680012c66d6338b19d58cf2c67cd34069a2001540008458a0d6330b19a58cdac671633cb19f111572800067000119c0008156d00055b40004a3996d382030019e0c0008156daf8338320001960c000865af8300196beb6640008430636d7d6cc9d008685152b1d2a88d321a30015400206b001315400516096455d925d6336b19c58cf2c67c006b0008154005d6336b19c58cf2c67c434021a800154000855000833628a1ac0045057649315400511576495455d9259044a5d057649958cdac671633ab19e58cf998a8940003380010ce00100ab5800ced6000433d6ccb59c405000cf06000435c1800d75b32000414408a958e9544003580010d6001035800d600042accb59c4050aad6740a6b586b58ab55054002a800108b1418aa001066c51435800d60004358004086458ac58acd8a2c550010435a921ac006b00021ac00404382b586b522c526b04a21ad62ad4b0aa002a80010aa002021c15ac35a911297474a9815c0057000215c0020570010474ac35ab3629a15c0057000215c00216321c15ac35ab162b362911a9b58ce2c679633e223aa50000ce00040ab5800498a6c9160033c1800102ad75f06716408a958e9544003280010ca00101fb28007eca000420d6ccb29c4052e8043a2c58a9522354622b58ab550003380008ce00043380040d6003580008ab32d671012ba0115ad15ad362c15ab312aa10d58008200106ac5182080082c12486b5268ea5308ea586b5348ea582b586b53620800820010b1b4e3a962ad5ab14e2c679633e6a0a650000d20008348004082aad67182ab59d02aad61ad62ad541a6435800208001082001066c5146ac518208008200042080041a68d8acd8ad58a38410010582450d6a49056b0d6a4d1d4a611d4b056a64570015c000857000815c00411d4b0d6acd8a68570015c000857000815c00411d4acd8b056b0d6a6c4100104002041001034e3a962ad5ab14e08200208004082002069c752c55ab5029d1040041000210400216369b50ab312a31a9e58cf9a8299406a958a958e954486b546b58ab550003380010ce00083380042e80d52a8d6b4d4b056acc4aa86b693b352c752a35ac55ad352c15ab50aac34d700082000422c50620800821ad490d2003480010d2002021c15ac35a91629347529815c0057000215c00411b8ea586b566c5342b800ae00042b80082364382b586b562c566c5223536208008200208db4e3a962ad5ab14e0820020800108200208db4da855989518d4f082002080012c71b6990e0ad48b150b159b15a855889518d4f9a8299406a958a958e9544003280012e80436a858a952235468dc4da6435e0016181c1e369d0000d60020b19c1adb4e80458ac58acd8aac006900105826c416d3a034dab15611b159b15ab15708b15ab157ac6d321b00002090b0c0d0e0f431572800067000219c004067536d39219db4e81152b1d2a88c4314a90019c00086700105d021ad62a558b155800d20020b04cae80d36a155842c562c56a155a003380010ce0020ba0454ac74ab50aae0019c00086700105d021ad50b158b15aa557ac6d3b059000101840505860707a18ab940003380010da0022b19319db4e81152b1d2a8800650002194004053156d3925d0087458b152a446a8c006b00081b40051633835b69d020ad61ad54000ce00043380042e80cd8b152b056aa80065000219400206500105d0087056ac58acd8b458b152b0d6a446aac006900081a4004057416d3985d01a7558b056ad42ab00067000219c00206700105d01a7152b1d2a8d8acd8b4d4b056ad42ab80065000219400206500105d01a64342c546c562c566c58a858e9582a586b521a55eb1b4c8760b358da643 (by decide +kernel)
def sp93_3 : Node := ⟨6,0xf800000000000000,0x1000000000000000,56,0x7fffffffffffffe,0xdd00dd000000dc⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_3 : Done 3 6 5 sp93_3 := certify (s := sp93_3) (push p93_2 (push p93_1 plain)) 0x1000406080c0e404446484c4e0016181c1e8c50236ad1b588dae46d7ac6436000041216181a1c1e863aa50000ae00042b80080da003680012c6496332ad9b56ce2b6755b3cad9f001b4000853836d39256cdab6715b3aad9e56cf9011188639528dab46d6236b51b5c8daf00020b0c0d0e0f1b4e80006d00021b400406d001b400096324ad9b56ce2b6755b3cad9f20db4e80891b568dac46d6a36b91b5eb1b058d9000101840505860707a18ea940002b80010da0022b19358ccac66d5b38ad9d56cf2b67c006d000258c9ac66d5b38ad9d56cf2b67c80880057000211628315c00406d001b4000815816d390121b4006d000258c86458a4d6330b19a58cdab6715b3cad9f111d52800067000119c0008156d00055b40004a3996d38203536291055b400156d0001055b40009052a458a4c0067830002055b6be0ce0c156daf83391629320001960c000865af8300196beb6640008430636d7c1800cb5f5b320004219162931b6beb664e8043428e954421a30015c00206b001358cdab6715b3cad9f001ac00206b001358cdab6715b3cad9f10d0086a00057000215c0020cd8a286b0011415d924d057649958cdab6715b3aad9e56cf99863940003380010ce00100ab5800ced6000433d6ccb59c40502ad60022829b249800cf06000435c1800d75b320004140ab5d7c19c99023a551000d600043580040d6003580010db32d671014ad9c1b5ace81056b4d6b0d6aa0a80057000211628315c00410d6a486b001ac00086b001010e0ad61ad48b149a3a54c0ae002b80010ae00208dc74ac35ab3629a15c0057000258e364382b586b562c566c5223536ad9c56cf2b67c44754a00019c0008156b0011414d924c0067830002055aebe0ce4d1b408dc74aa2001940008650010105940041650002106b66594e40497408d90e8b169b1488d51a3643568dac46d7236bc000c2c30383c6d3a0001b400415b38ad9e20db4e804322c546003580082b6706b6d3a03162b3629162ab46d6236b91b5eb190d800008101848586068707a18ea94000368000ac6496326b19b56ce2b6755b3cad9f20db4e80840067000219c0041609119d4db4e49632633b69d023a551000ce00023380010ce002036800da000233ccb69c8088a6ceda724b05028b148b163a551800d60002ad9c58281458ac58b0d6aa40067000119c00086700101b4006d000119e65b4e404574086b5a2c522c562c58e95568dac46d6a36b91b5eb1d82c96321b30004080a0b0c0e0f455aa00015400105500101a555b4e516330b19a58cdac6715b3cad9f001a4001055836d39458cdac6715b3cad9f10d0086900055000815400516336b19c56cf2b67c006b000815400516336b19c56cf2b67c434021a8001540021608a1540051609958cdac6715b3aad9e56cf998a8940003580042bb1452c66c556b3a0455aa82a001540021608a33628b1540041609415d55ace60570015c00205700101ad555ce60cd8a68570015c00216362c566c536b19c56cf2b67ccc51ca0001ac00215d8a2ccd7649b155ace81156aa0006b0008576289315d9265740ac598955086ac004100041040041156a511d4a611d4a691d4a6c41001040011638dc752c55ab5629c56cf2b67cd451ca0001a400106900101555da4e5057693a046e3a95223643588dae46d78002058607078da740003480020d2002034aab69ca2c66d6338ad9e56cf8d2da74021a4001ac0041609458ce0d6da74062c566c556003480020d200202aa0b69ca2c13620b69d02ab15ab156236b91b5eb190d82c6436801f6c00f6e (by decide +kernel)
def sp93_4 : Node := ⟨6,0xf400000000000000,0x1000000000000000,56,0x1f5f5f5f5f5f5f4,0x3500f5000000f4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_4 : Done 3 6 5 sp93_4 := certify (s := sp93_4) plain 0x800204050607202224252627000a0c0d0e0f462811b548dac46d6a36b9135eb1b00002080a0c0d0e0f431d52800057000215c00406d001b400096324b19858cd2b6715b3aad9e54cf800da000429c1b69c92c6695b38ad9d56cf2a67c8088005700081ac00496334ad9c56ceab679533e003580040d60024b19a56ce2b6755b3ca99f20280015c0008570010435a92474a9815c0057000258e371d2b0d6acd8a695b38ad9d56cf2a67ccc31ca00019c000867001014dac00536b000219eb665ace4048006783000214daebe0ce491b408dc74aa246d5236b11b5a8dae44d7800105060687078da740003680010da002036800da0004b19258cd2b6715b3aad9e54cf906da74044003580010d6002036800da000435ccb69c8092b6715b3a35b69d029b159b155236b11b5a8dae44d7ac6c1636400081014181a1c1e8ab540002a80020aa002034aab69ca2c6616334b19c56ceab679533e003480020ab06da728b19a58ce2b6755b3ca99f202400154002055001458cd2c6715b3aad9e54cf800d600102a800a2c6696338ad9d56cf2a67c80a000550008582285500105825057556b39815c0057000858d9b14d2c6715b3aad9e54cf998a8940003580042bb14519aec9342ab59d022ad541500082000820800822ad4a23a94c23a94d082002080022c71b8ea58ab56ac538ad9d56cf2a67cd451ca0001a400106900101555da4e5057693a046e3a952236b11b5a8dae44d7800205060687078da740003480020d2002034aab69ca2c6696338ad9d56cf2a67c696d3a024001ac0041609458ce2b6746b6d3a03362aa001a4001069001015505b4e51609a105b4e81558ad58ab11b5a8dae44d7ac6c1636800080a1014181a1c1e8ab540002a80022c6556330b19a58ce2c6755b3ca99f001a40011632ab19a58ce2c6755b3ca99f2024001540011608515400405557693941540055000458d0b14aac6616334b19c58ceab679533e423a650000d20008aac50a42ab24a8aed27408ea5484a002a80040aa0028b04aac6696338b19d56cf2a67c006b000815400556334b19c58ceab679533e4050002a80042c1142a80082c1288abb24a8aeaad67302b800ae0010b1b3629a58ce2c6755b3ca99f33151280006b000857628a335d9268556b3a0455aa82a00104001041000835628c1040041156a51156a551d4a611d4a684100104001041000858e3a962ad5ab14e2c6755b3ca99f35147280006900041a4002041576938c55629515da4e811d4a90006900041a4002041556b38c57629a155ace81556b156aa0b00041000458214410010455a94455aa1629547529847529a1040041000410400411b8ea58ab56ac53820800820008b1c6e2ad5ab1508d4eab679533e423a650000d20008aac52a2bb49d02371d4a90006900041a400405557693945d023750a11aa546d6a36b9135e000a14181a1c1e369d0000d20020b19a58ce2b678696d3a02162a5001ac0041609558ce2c6746b6d3a03362aa001a40041609558268416d3a03562ac001a40041609a105b4e80858ad58ab51b5c89af58d8000202840506068707a2ad500d2da78ea54836b49d0b163a952800aa0010b19a1adb4e81156aa0005500081540040576b6d3985d02bb15989550dad276ac58ea58ab55836b49dab162ad50b163a956a36b9135eb1d82d1636a (by decide +kernel)
def sp93_5 : Node := ⟨7,0xf000000000000000,0x1000000000000000,60,0xffffffffffffffe,0x50d000d0000000c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_5 : Done 3 6 5 sp93_5 := certify (s := sp93_5) (push p93_4 plain) 0x800203202223303233000406072024262700080c0e0f46280005700101b5ad5ce615b38a99e54cf800d600202b8015732ae7208d9856ce2a679533e8d90d023643508dac44d7226bd6321b000080c0e0f455aa0001540020550010582506b576d39858ce2a679533e003580040aa00282bc1b69cc2c671533ca99f10d0086a00041001047529810401638db4e3a962ad5ab14e2a679533e6a28e50237136990d6226b9135e0010181c1e369d0000d600103580082c12835abb69cc2c671533ca99f1adb4e804350003480040d200202ba0b69cc082da74069d562d762b562ac44d7226bd636990d82c6d321b434db1a6dd63adc6c86e001e000820283034383d156a800055000258cc2c6696338b19d58cf2a67c006d000258cd2c671633ab19e54cf9a680d344002a80040d600242a800a22aec92cb19a58ce2c675633ca99f001ac002055001658cd2c671633ab19e54cf9014000aa00042a800419b1450aa002086b524b04a21ad62ad4b23a54c0ae002b80010ae0010b1c74ac35ab3629a58ce2c675633ca99f331512800067000219c00202b6b0019dac000867ad996b3880a0019e0c00086b83001aeb66400082881152b1d2a88006b00021ac00206b001ac000855996b3880a155ace814d6b0d6b156aa0a80041000835628c104004160924752984752c35a9a1040041000858da71d4b156ad58a71633ab19e54cf9a868940003480020d2001020aab59c60aad6740aab586b58ab55069ac001040020d58a30d58a34410010582491d4a611d4b0d6a684100104002041001034e3a962ad5ab14e082002080042c6d38ea58ab56ac53ab19e54cf9a868940003480042bb1468aad674086b58ab55035b49e3a962ad6aad5a85561a6b40041000210400410d6a491d4a60570015c000857001046e3a961ad59b14d08200208008236d38ea58ab56ac538208008200208db4e3a962ad5ab14e882002080012c71b69b50ab312a31a9e54cf918e89406a958a958e95448dc4da6b9135e0014181a1c1e369d0000d60020b04b2c671633a35b69d019b155000d20020b04d082da74069b562ac001a40041609a105b4e80d36ac55a46c566c56ac55c89af58da6c0000820283034383d0c55ca00019c000867001019d4db4e48676d3a0454ac74aa2001ac00206d001458ce2c6746b6d3a0435aa80019c000867000819c00417408a9566c586b58e9554003480040d200202ba0b69cc2e80d3aac5aec56a1558003480040d200202ba0b69cc2e80d3aac5aec56a155a003380010ce00103380082e80d38a958e9546c566c5aac586b56a955c89af58da760b258da6d8d36e0004080a0c0e4044484a4c4e001014181a1c1e8c500dad67508daa46d6236b51b5c89af58d80001040506068707a18ea940002b80010ae002036800da0004b19220db4e811d2a886b6d3c35aa81b5acecd8b0d6b1d2aa91b588dad46d7226bd63b0590002040506068707a3a950000ae00082b80080d2aada72834b69d023a9520d6da78ab55036b59d9b162ad550dad676ac58ab58ea5588dad46d7226bd63b05a000202840506068707a3a950000ae0008b1951a5b4e811d4a900057000415c004055696d3945d02ab1508d528d6da78ab55036b59d9b162ad550dad676ac58ea58ab55836b59e2ad5ab16aad508d56a36b9135eb1d82d40008101820283034383d1d4a800057000258ca2c658836d3a0474aa20015c00106d001258cb0d2da7408ea548002b80010ae00082b80080da003680010d332da720242ab4b69ca2e814d8b558a8c6a986b6d3c35ac55aa81b5acf0d6acd8b1d2b156aa86d6b3c35ab562c752c55aac1b5acf0d6ad58b1d4b156ab46d6b3c35ac55ab362b562d362d55aa31aae44d7ac760b634dbac75b8db858eb71b74 (by decide +kernel)
def sp93_6 : Node := ⟨6,0xe840000000000000,0x0,48,0x15ff55ff55ff54,0x33510000f350⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_6 : Done 3 6 5 sp93_6 := certify (s := sp93_6) plain 0x400203040486068707a2ad50000a600082980092c6596332b19a58cdac675633cad9f001a40011632cb19b58ceac6795b3e40480015800211b14305600208a95281580056000846c50cb1a2cb2c6616332b19c58ceac6795b3e463a250000ce00043380020d20034800102afad27080caac52434800d2000434800207a56001e95800107a575efa7080c86a52cb19958cd2c66d633ab19e56cf800d200083480132d200080c34800a6d200081ed7d6cc959c30b2c66d633ab19e56cf90000ce000814b38014b32ce70845861559c005567000422d1a6a92cb19958ceac6795b3e0033c180020cf060033d6cc8002116185567af833a34d5259633ab19e56cf916808b444845a60014c002053001658ceac6795b3e003580040a6002cb19d58cf2b67c8b4045a8000f4002160891540051157649658ce2c675633cad9f310d5280006b00085762891ac0059633ab19e56cf800d600103580132d600101235800b2c675633cad9f22d0116a08b520020800208200106ac51829800921aec92cb04ca1aec934863ae4dac675633cad9f350d1280006900041a4002069001a400107f693880c1a400490d56496556299435592691d4a6d633ab19e56cf800d200083480132d200081886a52c34800dac675633cad9f2024001a400106900081ac006b00040adfdace20315d8a595d8a6d633ab19e56cf800d600103580132d600101835800b21ad4dac675633cad9f20001a40010690008055a4006b69000429e65a4e2031556a59556a6d633ab19e56cf800d306000834c180040d3060034d6cc80020d35b3200101829b4d7c19cb02ad35f06736b19d58cf2b67c8090a0b0003d00040f40021608935628c0f4003d00040f40020c58a2441001040010d58a202b3d000acf400102b3daf7f388090c0d0f400416092455a9414c0053000414c00410d6a4855001540011156a402953000a54c00102953af813901214164752980f4003d0008315d9224c57649015c00570008311d922457001a55c00202bafad993d38910181914c0053000814c00410d6a48570015c00211d4a402953000a54c00202953af8139012181a0f4003d0008315d92243d0010310d92491d4a611d4ac42a651d4ac42a686c4100104001041000835628c355d92405500154001055000814d040041af7d000414ebeb66504e203055000f554001053afad994138c101415c0057000415c002053410014d0400105341af7f3880c15c006957000814ebeb66504e30403d55000f55400103d5500080f556be04e40d451c94181c0f4003d00040f40020c57648935628c3162b5628d58ceac6795b3e622a650000d2000834800498aac91a34800921aac92c62bb24ca1aec934621b24d98aac93ab19e56cf800d2000862a51a86a52c34800d98a94eac6795b3e4048003480042bb1468d6002caec5366abb24eac6795b3e003580040d60014ccb58004068d6002c86b53635800aad6001015d7d6cc9e9c68eac6795b3e4050001e800207a0010aec51235800d6000815bfb59c40607a001e800207a0010159e800567a0008159ed7bf9c40618b1468d60024aec5288ab52c86bb24d1886c93635800d60008358004082d60020b580020aad75efe710188ab5381e8007a00081e80040567a00159e80020567b5efe7101862253ab19e56cf9886a94000348002056d6002486aae4b21aec934b19e001a60c00102b6baf8339658cf1018a952000d60010aec51262bb246906d674086b58ab55052002080020820010aec5126ac51862a56ac51a34800921aec92c62bb24ca1aec9346215366ac562a53ab19e56cf9a868940003480020d2001020b5b49c60d6d274062a586a58ea548003480020d2001020b4b59c60d282d676ac51a34b59d021ad6aad62ad54000d20008348004082d2d6718aec54062a586b552585a (by decide +kernel)
def sp93_7 : Node := ⟨5,0xe850000000000000,0x10000000000000,48,0x5ee55ee55ee54,0x5ee55ee55ee54⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_7 : Done 3 6 5 sp93_7 := certify (s := sp93_7) plain 0x20008101824282c34383d156a800055000258ca2c6596332b19b58ceac6795b3e003680012c651632cb19b58ceac6795b3e4044002a80020aa0020b0490d2aada728b19658ccac6696336b19d58cf2b67c006900041560db4e51632cb19b58ceac6795b3e4048002a80010aa000846c50c2a800821a94922a54a0aa002a80010aa0008b1c54ac352a3629658ccac6696336b19d58cf2b67c8c51ca00019c0008670004055a4006769000219eb665a4e10196332b19b0019e0c00086983001a6b6640008196336408a9544003480010d2000834800d2000436ccb49c2030d200202ab6b49ca0dad2740a6a586a58ea5484c6218a54800aa0004b0450aa00288abb24b0da0032b19b58ceac6795b3e662a250000ce0004a6c51433b6800cac66c00678300020fdb6be0ce296336408a954454002a80010da0012b04519b1458aa002036800da00040ac0b69c8092c1282a800aa00042a800802aaa000aaa800102aab5f02720248ab52c62bb24c8da003680010da00201fb68007eda00041fb6d7c09c80919b14d0da003680012c6c58acd8a6d633ab19e56cf998a39400033800102ada0012629b24598aec932629b24d800cf0600040ab6d7c19c582adb5f06766c536408a9544003580012bb1452bb14921aec966c534ba0001ae0c00086783afad993a0223112a90019c00083d6700095762995d029b16bb159895515800aa000834800498aec91a2a80082c1248ab52886a58ab52c62bb24ca1aec934621b24d98894eac6795b3e622a650000d200083480080aadad272836b49d018a961a963a952000d200081eb480092bb14d2e81556ac44aa4b40055000215400108d8a19608a2362b3628e15400410d4a49156a505500154000855000415400410d4b156a8d8a5960994352b3629a4352c752b3629b4752c55a9d1540055000215400116386a546c566253cad9f331512800067000253628e0f5a400651d3649b0019e0c00083f69af8338e055a6be0ce6c81152a88006900041a40040556d693941b5a4e80cd4b0d4b1d4a900067000219c00106700105d019a961a962a551b163a953000ce00043380020aace002ab380010ab5b32ce7080c1eb3800cae814d4acc4aa8b91b5e00080c161a1c1e369d0000d200083480080d2aada728b19658cdac675633cad9f1a5b4e8090006900041a4004055696d39458cdac674696d3a05562a362a6001b400416094455d9258836d3a03162b362ab001a40010690010155a5b4e5069556d3c562961a5b4e80c58b558ad58ab4006900041a4004055696d3941a5b4e80cd8ad58b558a8d8ab91b5eb1b0000406090d0e0f43157280006900041a4004069556d39458ccac674696d3a04352a40019c001067001058ccae808b46c58a9586a54c6218a54800d200083480080aad2da728b05021a958b156800ce00083380082c132ba022d1b162a561a957236bd6345d82c963 (by decide +kernel)
def sp93_8 : Node := ⟨6,0xe880000000000000,0x0,48,0x7ffffffffffffe,0x7ffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_8 : Done 3 6 5 sp93_8 := certify (s := sp93_8) plain 0x80080c0e0f455aa0001440020530016455d925d633cb19f001ac002051001758cf2c67c8321a020c86a00041000835628c14c00490d76493435d9269042a6d633cb19f35053280006900041a400206b001ac0010157f6b3880c1ac004d5d8a59156a5d0d7649b58cf2c67c006b00081ac00996b00080c1ac005d0d6a6d633cb19f10d0000d200100ab48014f32d2710698c055a4004d0d55c9b58cf2c67c00698300081a60c0069ad99000834c602ad35f06736b19e58cf9a643406990d2086a0d321ac000ac0020d58a302b00235d9220410010400084100055040010d30c10149f800527e0008149fd7bf9c41168b2d48a34c61a6cb458e0ac00416091475298144005100081440041056a44570015c00211d4a402b51000ad4400202b51af813901118191040041000835628c355d9240570015c001057000805504001541000405506bdfce203057000ad5c002015afad994138c100fd54003f5500080fd56be04e40d36a28e4a0c1a67041001040020d58a3041001035059244570015c00211d4a40d32a3028800a200082880040a2002015a880056a2000815a8d7c09c80a23a95a814c88200208004082002069c752c55ab5029c34ce856001580041ab146056001580041a68b46c566c56ac51cb1b4d968b3cb19f231d1280006b000619c00208d7648e1ac00555d8a588c16497455d92748d7649e58cf800d6001046b51c35800ba2ad4e91ad4f2c67c8b4065a622d400082000420800419a9451ab14608200208001082001069b352a35ab5628e1a400455d8a490d6a4d05764993352c35a9a3352c15ac35a9b35029d104004100021040020d366a546b56a153cb19f35053280006700020f5a400651d35c9b0019e0c00081569af8339b34d01a6d52a88006900041a4002041696b38c1a5ace81556b056a8d6aa00067000419c002174045b54ab352d352a35ac15aaa34d61a6cb45ae0005400411d4a604100355d9240570015c001057000555c00211b18200aaa8002aaa00100aaad7c09c81a6d451c9446cc23713699c0ac00d576490231a981040041000210400411b69b50ab312a31a9c46e270b69b2d1678150058eb753a5c6e270b81b4d96c345a0c867cd451ca046e270b81b4d96c345a0c86bc00383c006d001058cf2c67cc34190d0000da001c3380082c13a6abb24f2c67c006d000e1b40040d58a74d58a79633e65a2d01968b5c003680071ab1478ca00206abb24f08694f800da001e3680081ab14f08b15ab14f9868321a042d71868321af58d868321b058da6cb61a2d0643 (by decide +kernel)
def sp93_9 : Node := ⟨7,0xe800000000000000,0x0,56,0x7fffffffffffffe,0xd100d1000000d0⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_9 : Done 3 6 5 sp93_9 := certify (s := sp93_9) (push p93_8 (push p93_7 (push p93_6 plain))) 0x100080c0e40484c4e001c1e8c50236b91b5eb1a0c86c00010282c383d156a80005500041540040550015400116328b19a58cdab6795b3e003480020aa003eb680020a2c66d5b3cad9f10d008690cc51caa000fc0028cd7648b0f400416094335d9268c32a6d5b3cad9f33147280006b00090fc0028cd7648b1ac00515d8a64c57649b56ceab6795b3e662a250186629525421ab46d7236bc00102c383c006d001058ca2c66d5b3cad9f10d0000d200083480080da003680022c6516336ad9e56cf800da00083680080da003eb6800215f5b32da72028b19b56cf2b67c434021a4001b4002c6b001058250cd7649b56cf2b67c006d000b1b400406d00265b4004050cd8a6d5b3cad9f10d0086ad1b5c8daf58c86c16321b4017800ac00108d8a182b0010455a940ac002b0004236286235d9240550015400085500040f4ac003d2b00020f4aebdf4e101855000fd5400103dafad992b386101054c00415300041054ebe04e408b4618a490a116591d4a611d4a6441001040010d576490154005500041540020534100106bdf400111b182a8007eaa000829d7d6cca09c6080a0ae002b80020ae0015ab800423630403f55000fd5400103f5500080fd56be04e40d451c9446cc2367041001040010410010455a9447529815c0057000415c00402b57000ad5c00102b57af813901446e3a94c8820020800208200208dc55ab562c7529c46ce8560015800211b1432c75b8da2cf2b67c8c744a00019c001069001243559258690019435592691d4a6d1d5649d3355930d4a795b3e0034800221a94b0d200368ea53a66a586a53cad9f46d023690002b00042362860ac0041152a502b000ac00102b001022e2a561a951b14b23a94c23a94c8ce003380020ce00208db54ac54ac7529c19c0067000419c00411b6a958a958ea53a158005600081580082368b6a958a9566a586a546353cad9f231d12800067000219c00102b676938619da4e814d4acd4b0d4b1d4a911b45a646d16b91b5e000c1a1c1e003680082c659633ab19e56cf91680006d000619c00408d5649658ceac6795b3e003680030da002046c52cb19d58cf2b67c8b4045a6001b4003469001058259609b355d9275633cad9f001b400346d00101b40029996d00101631629b35629d58cf2b67c80b4006d000658238670010235d9259609d235d92795b3e003680070da002046c52c6ac53a46c53cad9f22d0000ce0020aac53a0033c18008052cf5f0673a45a022d1b153116b91b5eb1a2d8007da2c68b6c00f6e (by decide +kernel)
def sp93_10 : Node := ⟨6,0xe440000000000000,0x0,48,0x15f555f555f554,0x1f5050000f504⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_10 : Done 3 6 5 sp93_10 := certify (s := sp93_10) plain 0x8002080a0c0d0e0f455aa00014c00096330b19a58ce2c675633ca99f0019c00096334b19d58cf2a67cd34069a20014c0020530012582596334b19d58cf2a67c006b000814c00596334b19d58cf2a67c80a0003f00020fc0020cd8a283f0010435a9258250530014c0008530010435a921540055000215400405553001554c00086b53af81390121416474a980fc003f00020fc0020cd8a296334b19c58ceac679533e662a250000ce00043380040ce003380010fece7101433800a22a6c92ca6c53033800ce00043380040aa7e001fd7bd80010ab5f5b327e710148e9534b19c58ceac679533e003380010ce004cb380010522a54b0ce002bb380010ab5f5b327e71434b19d58cf2a67c80880067000219c00206b001ac00082b7f6b3880a576292435d92586b001ac00086b0008154fc00553f0002154febdfce20290d6a69633ab19e54cf800d600103580132d600101435800b0d60029b580040ab5f5b327e71434b19d58cf2a67c800067000219c00202967001ad9c0008a799673880a535a9615d9c005767000215d9c0020cd35c9a58ceac679533e0033c180010cf06001033c1800cf5b32000433d6cc8004050aacf5f0672c2bb3d7c19d9a6b934b19d58cf2a67c8088a0a80041000835628c14c00490d7649a58ceac679533e6a1a250000d200083480040d600358002056fed67101835800921aec92c86bb24d2c675633ca99f001ac00206b00265ac0020306b0016435a9a58ceac679533e400034800407ed20053ccb49c41a6303f69001243557269633ab19e54cf800d306001034c1800d35b320010698c0fda6be0ce69633ab19e54cf9a680d3485069ac001040020d58a30d58a34410010582491d4a60530014c0020530010435a9215c005700084752900a54c00295300080a54ebe04e4048606841001040020d58a30d57649015c0057000415c002053410014d0400105341af7f3880c15c006957000814ebeb66504e304057550015d5400206b55af8139034da8a392830699c1040041000835628c35628d58da675633ca99f351472800069000857628d1ac00495d8a590d7649a355d9275633ca99f001ac00206b000a665ac0020346b0016435a9a1ac00556b000814ebeb66504e3475633ca99f2028001040020d58a30d58a34690012435d9268d58a75633ca99f350d1280006900041a4002041696b38c1a505aced58a34696b3a0455ad55ac35aa834d61a6b4002b00020ac00410d6a491d4a603f000fc0008cd7649014c0053000214c0020533f000febdec00091b142980082a6000429d7d6cc9f9c508090ae002b80010ae0015ab800423628404153001054c0008415300081054ebe04e40cc31c9246cc236684100355d9240570015c001057000ad5c00211b18201faa8007eaa00101faad7c09c81a6d451c9446cc23713699c104004100104752981040041001046da71d4b156ad58a711b89b4ce856001580012c75ba9c6e26d33ca99f231d12800067000219c00611d3649a474a9c474a9d354d93152b1d2a79533e0033800123a54d0ce003a6a958a958e953ca99f44da6811369a246e26d35c89af000a0d0e0f001b400416334b19d58cf2a67cd340003680050ce0020b04b19aec934b19d58cf2a67c006d000a1b400406d000ae65b4004058cd8a69633ab19e54cf9015000da001a3480082c1346abb24eac679533e003680068da0020368005332da0020346ac53ab19e54cf9a680d35a0036800519aec91c33800819aec934b04e91aec966c53ca99f001b400386d001033629a35629d2362b3629e54cf9a6811b5469ae44d7ac6d360 (by decide +kernel)
def sp93_11 : Node := ⟨6,0xe420000000000000,0x0,48,0x11f531f531f530,0x11f531f531f530⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_11 : Done 3 6 5 sp93_11 := certify (s := sp93_11) plain 0x400202840506068707a2ad50000aa0008b19558cd2c6755b3ca99f001a40011632ab19a58ceab679533e4048001480022c10a1480080aa002a8002102d2720281480052000842ab242ac6556330b19a58ce2c6755b3ca99f211d328000690004556285215592556334b19d56cf2a67c006900041a40099690004051a40029996900040febeb664a4e14556334b19d56cf2a67c8090940055000815400556334b19d56cf2a67c006b000815400556334b19d56cf2a67c80a0003f0008582283f001058251157649515c00570008205ace40603f000fc0020cd7648a58cd2c671633aad9e54cf998a8940003580042bb1450d6002a66bb24d2c6755b3ca99f001ac00206b00265ac0020286b00151ac0029996b00080a6beb664fce2869633aad9e54cf9014150008200082080041ab1462c12ab04d2c6755b3ca99f35147280006900041a4002069001a400107f693880c55629555629a58ceab679533e003480020d2004cb48002060d20014ccb480020a8d20034b19d56cf2a67c8090006900041a400206b001ac0010297f6b3880c57629557629a58ceab679533e003580040d6004cb58004060d6002a358005332d6001034b19d56cf2a67c80006900041a400203f69001ada40010a799693880c555a95555a9a58ceab679533e0034c180020d306001034c1800d35b32000834d6cc8004060ab5f06002ad7d6cc80020a87ed35f06734b19d56cf2a67c8090a0b00029000458214290010455a940a400290004215d92148576490154005500042115921455001ad5400103fafad992938510141547529847529a10400410004355d924055001540010550008155040041af7d000446c60aa0035aa80020ab5f5b328271820282b800ae00082b80052ae00108d8c1015d54005755000415d5400206b55af81390351472511b308d9c0a400290004215d921563adc6ceab679533e423a650000d20008aac52a34800d10aac93aad9e54cf800d20008348005332d200082a34800d0d2002bb480022c6551b3aad9e54cfa36811b480014800210aec90a1480080d200348002102d2720281480052000814800807e520014d7be800207f5f5b32527202842c52a8ea5308ea53434800d200086aab2480aad2002ad7be80020aad2001034d7be800835f5b3200088d8c156beb665a4e40511b8ea5381480052000814800807e520014d7be800207f5f5b3252720288da11a9d56cf2a67c8474ca0001a40011558a14855649520da4e811b8ea5488da546d6a36b9135e000a141a1c1e003680082c6556334b19d56cf2a67c80006d00051a40040855649558cd2c6755b3ca99f001b400146d001021629558cd2c6755b3ca99f2025001b400286b001058254cd7649a58ceab679533e003680050da0020368005332da00202a66c534b19d56cf2a67c80a8006d000558234690010215d9255609a215d92755b3ca99f001b400346d00102162951b40029996d00101a21629d56cf2a67c800069001055629a56cf000d30600201fb4d7c19cd2b67880858a94b51b5c89af58d800020285068707a2ad50000aa00082a80080d2aada728b19558cd2c6755b3ca99f001a4001055836d39458caac669633aad9e54cf9012000aa0008b0428aa00202ab6b49ca0aa002a80022c6858a556334b19d56cf2a67c8451ca0001a40011558a14690010155b5a4e506d55693c552a162951b5a4e811d4a9094cc4aa80055000458214857648d1540041156a51156a858a55609a455aa1629d56cf2a67cd451ca0001a40011558a34690010155b5a4e506d55693c55a951b5a4e811d4a90006900041a40040556d693945562a04752a162a52d46d7226bc0010142834383c6d3a0001a400106900101a555b4e51632ab19a58ceab679533e34b69d012000d200083480080aad2da728b19a56cf0d2da740aac542c54a003680082c1288abb24aac674836d3a03362aa001a40010690010155a5b4e51609a1a5b4e80d58b558a858ab51b5c89af58d82c6d163 (by decide +kernel)
def sp93_12 : Node := ⟨6,0xe440000000000000,0x0,48,0x15f555f555f554,0x15f555f555f554⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_12 : Done 3 6 5 sp93_12 := certify (s := sp93_12) (push p93_10 plain) 0x403c001040506068707a18ab940002980010a6002033a9b69c92c6616334b19c58ceac679533e003380010a706da724b19a58ceac679533e69a034d1000a600102980092c12cb19a58ceac679533e003680040a6002486bb24b2c669633ab19e54cf9014000a6000429800419b1450a6002086b524b04a22a561ad4b23a54c0a6002980010a60010b1c74ac35ab3629a58ce2c675633ca99f330c72800067000219c0020670019c00087f673880a19c0040536d673921b59ce81152b1d2a880067000219c00202967001ad9c0008a799673880a58ce800cf06001033c1800cf5b32001014b19d20535ac35aa82a0014c0020d58a30530012435d9269633ab19e54cf9a868940003580020d6001020b680082da000853ccb69c4062c674006b830008105b6be0ce31633a400034c180040d35f060034d7d6cc80041a631633a36d7d6cc9d01a6910d6aa0d358002980041ab1461ab1468a60020b0490da0036800405302da7203029800a60010298008052a60014a98004052a75f027203086b53436800da0010368008082da0020b68002082da001020b6d7c09c80db5f02002ad7d6cc80040ab5f5b32002069941834dab14e0da003680042c6d36ac53ab19e54cf9a863940003580042bb1469aaec93a0035c18004052db5f0671a14b6d7c19dab14e9021ad54000d20010ba034eab16bb15a85561a6b40053000214c0020cd8a28d58a30670019c000867000834d1b159b15ab1470a6002086b5248e953029800a600042980040a600208e9586b566c53433800ce00103380081a7152b1d2ad58a70670019c002067001034e2a563a55ab14e8a6002980010a60010b1b4e2a563a551b159b15a854f2a67cd4344a00019c000867001014db59ce486d673a0354ac54ac74aa2000a59c0018670008235d92395d8a7400678300081059ebe0ce382967af8339d20535ac35aa80019c000867000419c006700021f59ce10186700105d0236d52b152b4d4acd8b0d6b1d2aa9135869ae44d78001050687078da740003380010ce002033a9b69c92c669633ab19e54cf8ceda74069a20019c000867001014d9db4e4867536d3c3629658ce8ceda740a6c566c554003680082c12486bb24d106da74069b562ad0019c000867001014d9db4e48676d3a03562d362a362b362ae44d7ac6d360b1b4d92c6d3 (by decide +kernel)
def sp93_13 : Node := ⟨6,0xe500000000000000,0x100000000000000,56,0xe5e5e5e5e5e5e4,0xe5e5e5e5e5e5e4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_13 : Done 3 6 5 sp93_13 := certify (s := sp93_13) plain 0x100040a0c0e40444a4c4e0010141a1c1e8c50000ae002036b5ab9cc2b6695b3aad9e54cf800d600202b8015732ae7208d9856cd2b6755b3ca99f46d0236a11b548dad46d7226bd6360000410141a1c1e863aa50000ae00042b80080da003680012c6496330b19a56ceab679533e003680010a706da724b19858cd2b6755b3ca99f20220015c0020570010582486b576d39858cd2b6755b3ca99f001ac00206b001215e0db4e616334ad9d56cf2a67c80a00057000215c00410d6a491d2a60570015c0009638dc74ac35ab3629a56ceab679533e6618e50000ce00043380080a6d60029b580010cf5b32d6720240033c180010a6d75f067248da046e3a551236a91b5a8dae44d7800104050687078da740003680010da002036800da0004b19258cc2c6695b3aad9e54cf906da74044003580040d60020b0490d6aeda730b19a56ceab679533e35b69d014000d600043580040d6002036800da000435ccb69c8090aed6da730ad9d1adb4e814d8b5d8acd8aa91b5a8dae44d7ac6c16364000a10141a1c1e8ea54042354a002b80040ae0020b04a8d6aeda730b19a58ceab679533e003580040d6002a2bc1b69cc2c669633aad9e54cf9014000ae0010b0450ae0020b04a8aedad67302b800ae0010b1b3629a58ceab679533e6628e50000d60010aec5143580080aedad673036abb59e3ad59b14d0dad67408ab55054003580028ae002042bb24aa3a94c23a94d108d4eab679533e423a650000d20020ba046d08d52a36b51b5c89af0005080a0d0e0f1b4e80006d001058cc2c6695b3c41b69d010b152800d600103580082c12a35abb69cc2c669633aad9e54cf8d6da74050003580040d60020b04a8aed6da730b19d1adb4e815d8acd8aa8006b00081ac0040576b6d3981ad5db4f1d8a686b6d3a03562d762a162ad46d7226bd6360b1b5000206080a0d0e0f4752a00015c0009632cb19858cd2c675633ca99f001b40009632cb19858cd2c675633ca99f20220015c0009608615c00406d001b400082b816d390121b4006d000258d1b14b2c6616334b19d58cf2a67c8c744a00019c00094d8a188d364960019e0c00082b6daf833860adb6be0ce8d8a58811d2a88980057000815c00416092435d92586b576d39858cd2c675633ca99f001ac00206b001615e0db4e616334b19d58cf2a67c80a00057000215c0020cd8a28570010435a92435a96474a9815c0057000215c0021638e9586b566c534b19d58cf2a67ccc51ca00019c00086700080adac00676b000219eb665ace20294d8a5800678300021ae0c006bad9900020a0adaebe0ce58811d2a88006b00021ac00206b001ac00086d996b3880a1ac0040576d6b3981b5ace81156b4d6b0d6aa0a80057000858234570010582490d764964752984752c35a9a4752b5629d58cf2a67cd451ca0001ac00215d8a346b001015db5ace606d6b3a0455ac35aa82d0015c0009608615c00410d6a490d6a8d8a591d4a60570015c000857001046e3a961ad59b14d23a94e8ae002b80012c71b86b566c546353ca99f231d1280006700025362960019e0c00082b6baf8339646d02371d2a880067000219c004057670015d9c000857ad9967390125d02374d8a8c6a991b5c89af0006080a0d0e0f1b4e80006d001058cc2c669633a41b69d011b153000d600103580082c12c35abb69cc2c669633ab19e54cf8d6da74050003580040d60020b04b0aed6da730b19d1adb4e815d8acd8aa8006b00081ac0041609615dadb4e606b576d3c7629a1adb4e815d8ad58ab4006b00081ac0040576b6d3981adb4e80d58b5d8a8d8acd8ab9135eb1b0000206080a0d0e0f431d52800067000219c004067536d39258cb0ceda7408e9544003380010ce002029b3b69c92c14046c58e954c003580040d6002035abb69cc2c6746b6d3a0435aa80019c000867000819c004174066c58e9586b554003580040d600202bb5b69cc2c1406ac586b55a003380010ce00103380082e80cd8b0d6a8d8b1d2ab9135eb1d82c9636c69b758eb71b (by decide +kernel)
def sp93_14 : Node := ⟨8,0xe000000000000000,0x0,60,0x1ffffffffffffffe,0xd0d000d0000000c⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_14 : Done 3 6 5 sp93_14 := certify (s := sp93_14) (push p93_9 (push p93_13 (push p93_12 (push p93_11 plain)))) 0x200080c80888cc0c8cc00181c80989c0020383d18a00015c0040570058e3661533ca99f001ac0040570020d5c0057ad9900081046cc2a679533e8d90d0236435089ae44d7ac6436069b634dbac75b8d90dc0001020283039011121293138005068707a31408daa46d6a36b9135eb1b00002080a0c0d0e0f435aa00014c000853001014c0053000258c92c6616334ad9c56ceab679533e003380010a6003db68001092c6695b3aad9e54cf9011000a600102980092c6695b3aad9e54cf800d600102980092c6695b3aad9e54cf90140007e00041f800821ad4923a54c07e001f80012c75b8d9a56ce2b6755b3ca99f330c72800067000219c0040670019c0008816739012474a9819c00670002334d924067530014ebdec00086753000815e8e3ebdece2963248dc74a9a56ce2b6755b3ca99f0019c000867002659c000848670015d9c000867afad995339246cd2b6755b3ca99f46d0236891b548dac46d6a36b9135e0004141a1c1e003680082c6496334ad9d56cf2a67c800067000219c00406d001b400096324b19a56ceab679533e003680010da002036800f6da000457d6ccb69c8092c6695b3aad9e54cf9011000ce0004b0450ce002036800da00041fc0b69c8090da003680012c6cd8a695b3aad9e54cf800da00143680080da004cb68008090da001fb680082c648cd8a695b3aad9e54cf90000ce0004a6c514338008052ce0036b3800115332ce720242bb3800aece00042bb3800821a6c966c534ad9d56cf2a67c006783000219e0c0067ad9900020a19e0c004067830019eb664000867ad9900101215d9ebe0cf0d364b3629a56ceab679533e4044548dad46d7226bd6360b1b200040a0d0e0f455aa00015400105500101540055000458ca2c6695b3aad9e54cf800d200082a800fada000828b19a56ceab679533e40486625548dad46d7226bc00102834383c006d001058ca2c6695b3aad9e54cf90000d200083480080da003680022c6516334ad9d56cf2a67c006d00041b400406d001f5b40010afad996d3901458cd2b6755b3ca99f2024001b400286b001058250cd7649a56ceab679533e003680050da00203680132da00202866c534ad9d56cf2a67c80a91b5a8dae44d7ac6c1636803f6a02f6c69b700fb858eb71b7400f000c0e404c4e00101c1e8c50000ae002036b5ab9cc2b6795b3e003580080ae0055ccab9c8236615b3cad9f46d0643408da0c86a11b5c8daf58d064360000c101a1c1e8ea54046354c002b80040ae0020b04b0d6aeda730b19d58cf2b67c006b00081ac005857836d39858ceac6795b3e45a022d4000ae0010b0468ae0020b04b23a94c23a94da3a95ab14eac6795b3e6a28e50000d60010aec51a3580080aedad673036b59d021ad62ad5416800d6000c2b800811aec92c8ea5308ea53a46353cad9f231d1280006700105d02368c6a991b45ae46d78003040687078da740003680082c661633a41b69d01168d8a98006b00081ac004160961ad5db4e61633ab19e56cf8d6da74045a8001ac00206b001058258576b6d3981adb4e80c58b5d8ad58ab4006b00081ac0040576b6d3981adb4e80cd8ad58b5d8a8d8ab91b5eb1a2d82c68b6c000c0e101c1e8ea5404608e53000da000c46c50e2b800811aac92c22ab250b151b14bac661633cb19f2314728000296700055562955d01174d8b558a8c6a988321a70015c002057001058259156a5c6b576d39858cf2c67c006b00081ac005c57836d39858cf2c67c8321a020c86a0006b000615c00208d7648e15c00416095235d92588c164974752984752c55a9d231a9e58cf918e894000338004052ce002aba022d18d53000d600103580080aedad673036b59d020ad51ad54116b8006b000623628715c00408d76496115d92858a8d8a5d1d4a608c6a78458a858a8c6a7cd451ca0000a59c00557408da2d18d53000ca0020ba046c8b150b1518d53a368321af0007080e0f1b4e80006d001058cc106da74022c542c546c54e003580040d60020b04b8d6aeda730b19e58cf8d6da7404190d4000d600103580080aed6da73035b69d011b159b16bb15ab157000d600103580080aed6da73035b69d02bb148b15ab157ac68321b032db2c68321b758eb71b4190dc2c75b8da2d064376 (by decide +kernel)
def sp93_15 : Node := ⟨6,0xd500000000000000,0x100000000000000,56,0xd5d5d5d5d5d5d4,0xd5d5d5d5d5d5d4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_15 : Done 3 6 5 sp93_15 := certify (s := sp93_15) plain 0x20010181c8090989c002030383d18a00015c00406d6b5739856ce2b6794b3e003580080ae0055ccab9c8236615b38ad9e52cfa368b408da2d4236b11b5c85af58d16c00010202830383d1d4a800057000415c00406d001b400116328b19858cd2c6715b3ca59f001b4001055836d39458cc2c6696338ad9e52cf9012000ae00102b80082c12835abb69cc2c6696338ad9e52cf800d6001035800a0af06da730b19a58ce2b6794b3e4050002b80042c1142b80082c1282bb6b59cc0ae002b80042c6cd8a696338ad9e52cf998a3940003580042bb1450d600202bb6b59cc0daaed678eb566c53436b59d022ad5415000ae00082b800822ad4a23a94c23a94d0ae002b80022c71b8ea58ab56ac538ad9e52cf9a8a3940003480020d200202ab5800aad6000834d6ccb59c80a000d30600082ab5d7c19ca236811b8ea5488dac46d7216bc0010202830383c6d3a0001b400106d00101b4006d000458ca2c6616334b19c56cf2967c836d3a024001ac00206b0010582506b576d39858cd2c6715b3ca59f1adb4e80a0006b00081ac0041609415dadb4e61633835b69d02bb159b155000d600083580040d6002036800da000835ccb69c80a0aed6da73035abb69e3b14d0d6da740aac5aec56ac5588dae42d7ac6c1636800080c10181c1e8ea540002b80020da0024b19658cc2c6696338b19e52cf800da0008b19658cc2c6696338b19e52cf9012000ae000846c50c2b80080da0036800205702da7202836800da0008b1a2d1b14b2c6616338b19e52cf918e8940003480010d2000815b680056da000452ccb69c2032ab149056da0015b68001056da000886a546c52c0034c18002056db5f0670c15b6d7c19d1b14b10000cf06000833d7c1800cf5f5b32000845861b6be0c0067afad99000422d1b14b0db5f5b3274045a24752a422d3000ae00102b80082c1288ab52c35abb69cc2c671633ca59f001ac00206b001615e0db4e616338b19e52cf916808b50002b80020ae00106ac5182b80082c1248ab52886b58ab52c8ea5308ea586b5342b800ae00082b80042c71d4b156ad58a71633ca59f35147280006900041a400202b6b001a5ac001069ad996b3880c0adac00490d56496001a60c00106b83001aeb6640010302b6baf83396204752a4001ac00106b00081ac006b00041b665ace20306b001015db5ace606d6b3a0555ac35ac55aa82c0015c00108d8a18570010455a941ac006b00041ac00408b86b58ab546c52c8ea5302b800ae00082b80082371d4b156ad58a70570015c0011638da2e1ad62ad59b15ab1518d4f2967c8c744a0001a400102b6b00124355925800698300040adaebe0ce591b408dc752a40019c00106700101559c005567000415eb6659ce40517408da2e9b16ab1518d532368b5c85af0006080c0e0f1b4e80006d001058cc2c670836d3a022d1b153000d600103580082c12c35abb69cc2c671633ca59f1adb4e808b50003580040d60020b04b0aed6da73035abb69e3b14d0d6da740aec56ac558003580040d600202bb5b69cc0d6da740aec546c566c56ac55c85af58d16c00008202830383d1474ca0001b400096330b19a58ce2c6794b3e41b69d01a688006b00081ac004160921ad5db4e61633435b69d022ad54000d600043580040d6002036800da000435ccb69c8090aed6da730b05029b159b162ad55000d200103480082c124ba034dab163a962ad56000d200043480040d2002036800da000434ccb69c8092e80d346c566c5a6c56ac58ea58ab55c85af58da760b458d16d8cb6eb1d6e368b (by decide +kernel)
def sp93_16 : Node := ⟨7,0xd400000000000000,0x0,56,0x1d5d5d5d5d5d5d4,0x1d5d5d5d5d5d5d4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_16 : Done 3 6 5 sp93_16 := certify (s := sp93_16) (push p93_15 plain) 0x100080c0e40484c4e00181c1e8c50236b11b5c85af58d16c00010202830383d156a80005500041540040550015400116328b19858cd2c6715b3ca59f001a4001055001f5b40010516334b19c56cf2967c80900055000815400516334b19c56cf2967c006b000815400516334b19c56cf2967c80a0003f0008582283f001058250570015c0020816b390180fc003f0008335d92296334b19c56cf2967ccc544a0001ac00215d8a286b0014335d92696338ad9e52cf800d600103580132d600101435800a0d6001fccb580040ab5f5b327e71434b19c56cf2967c80a0a8004100041040041156a511d4a611d4a684100104001163adc6ce2b6794b3e6a28e50000d200083480080d200348002102d2720288ea5308ea53434800d200086aab2480d2aa002ad7be80020d2aa00102bd2c8d7be9c62c6511b8ea538ad9e52cf800d200083480132d200082834800d0d2002bb480020d35f5b32aa7288d9c56cf2967d1b408da446d6236b90b5e000814181c1e003680082c6516334b19c56cf2967c80006900041a400406d001b400116328b19a58ce2b6794b3e003680020da002036800fada000857d6ccb69c80a2c6696338ad9e52cf9012000da00143580082c12866bb24d2c6715b3ca59f001b400286d00101b400996d00101433629a58ce2b6794b3e4054003480022c1183480080da0036800208302da72028b04d0da003680022c6d58a715b3ca59f001b400306d00101b400996d0010141b4003f996d00101a1b400416d001058ca1ab14e2b6794b3e40003480022ab1460d200201fb4800dad2000854ccb49c80a2ab14d0aed2002bb480020aed200208aab25ab14e2b6794b3e0034c180020d3060034d6cc8002060d306002034c1800d35b32000834d6cc80080a07ed35f067342bb4d7c19e2aac96ac538ad9e52cf901216236b90b5eb1b058da0004060707a2ad50000a600102a800a22aec92cb19c58cf2967c006b000814c00596338b19e52cf916808b50002080041ab1460820020b04923a94c0a6002980040a6002086b5242b800ae00108ea52020a980082a6001020a9d7c09c8090c0d082002080041ab1462c6d338b19e52cf9a868940003480020d2001035800d6000815bfb59c4060d60024aec5288ab52c86bb24d0d6003580020d6001029a0800a682000829a0d7bf9c40622ad4e2c6794b3e003580040d6004cb58004060d6002c86b53435800aad6001029d7d6cca09c60e2c6794b3e400034800407ed20053ccb49c41a6303f6900124355726857690015da40020d36aaae4e2c6794b3e0034c180040d3060034d6cc80041a6303f69af8339a15da6be0ced555c9c58cf2967cd34069a42834d60005600208ea53020801aaec9202b800ae00082b80056ae00108d8c100fd54003f5500080fd56be04e40d36a28e4a236611b89b4ce05600b1d6ea71b89c2da6cb459e52cf918e89408dc4e16d365a2d7216bc0030383c006d001058ce2c6794b3e65a2d0000da00183480082c1346abb24e2c6794b3e003680060da0020368007f32da0020346ac538b19e52cf9a680d358003680061ab1470ce00206abb24e11aec966c56ac53ca59f001b400386d001035629c2362b362b5629e52cf9968b4089ac32d16b90b5eb1b2d16c16369b2d16d8cb6e00f70b1d6e368b (by decide +kernel)
def sp93_17 : Node := root 3 6
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p93_17 : Done 3 6 5 sp93_17 := certify (s := sp93_17) (push p93_3 (push p93_5 (push p93_14 (push p93_16 plain)))) 0x20080c0e0f000048084c0c4e0e400080c80888cc0c8cc0010181c8090989c002030383d18a00015c0040570058e36615b38a99e52cf800d600202b80106ae002bd6cc800408236615b38a99e52cfa36811b508dac44d7216bd63600010181c1e8ab540002a80040aa0020b04a0ae002b80042c6616338a99e52cf800d600102a800a0ae003fb680040c2c671533ca59f20280010400411d4a60410058eb71b89b4ce2a6794b3e6a28e502371369ac44d7216bc002030383c006d001058cc2c671533ca59f34d0000d600103580082c12836800da0010b19858ce2a6794b3e003680040da00202ac1b69ca0da003fb6800415f5b32da72030b19c54cf2967c80a00069000835628c1a400406d001b4002041816d390181b4006d000858da6d58a71533ca59f001b400306d00101b400996d0010181b400416d001058cc1a6d58a71533ca59f34d0000d600083580080aad6002ab5800215332d6720282ab58015332d67208d98155ac00556b0004155ac00411b8ebb262ad5ab14e2a6794b3e0035c180080aad75f0672835c1800d75b3200208d98155aebe0cf1d764c55ab5629c54cf2967d1b400034c180080af572f5f0673020d5cbd7c19e3a962ad5ab14e2a6794b3e34d7d6cc9d02371369a446d41a6b1135c85af58da6c16369b434db196dd63adc6dc00fdd116ed63add4e371369bc01780f8078003040607202324262700080b0c0e0f462806d6b3a846d5a36b11b5c8daf58c86c0000c202c30383d0c754a0111aa31adb4f056b0d6aa06d6b3d62446aad1b588dae46d7ac643b05980020405860707a3a950000ae00082b80080d2aada72834b69d023a9520d6da78ab55036b59d9b162ad558dad676ac58ab58ea5588dae46d7ac643b05a000203040586068707a3a950000ae0008b1961a5b4e811d4a900057000415c004055696d3945d02ab1518d530d6da786b58ab55036b59e3a559b162ad558dad676ac58ea58ab55836b59dab163a962ad568dad678ab56ac5aab546355c8daf58ec16c0006080c0e1016181c1e8ea5402228e51800ae0008368009ac65c696d3a04752a40015c00106d001358255740aac546354c002b80020ae00202ab4b69ca2e81558a458a858a8c6a9c6b6d3c35ac55aa81b5acf156a446aac6d6b3c35ab562c752c55aac1b5acf0d6ad58b558b156a8c6ab86d6b3c55ab562d5629162a11aa35aaf58c8760b758eb71b21b8000104050607202124252627000c0d0e0f462811b588dad46d7236bd6345b000010c0d0e0f411d52800057000115c00406d001b40005632241b69d023a150a36b11b5a8dae46d7ac68bb05880020404850586068707a3a950000ae00082b80080d2aada72834b69d023a9520d6da78ab55036b59d8b162ad548dad67ac5989550dad67ac58b15989558dad676ac58ab58ea5588dad46d7236bd63b05a000082028404850586068707a3a950000ae0002b19458ca906da7408e8542002b80020da0022b1951a5b4e811d4a900057000115c00105700101b4006d00011a665b4e404455696d3945d028b16ab1508d528d6da782b58ab55036b59d8b163a162ad548dad6782b566255436b59d8b163a160ad5989558dad6782b56ac58ab58ea55836b59e0ad62ad58b15ab168b16aad508d56a36b91b5eb1d82d400101820243034383d1d4a810d4b1d4a900057000415c004174045c54ac352d352a31aa6435ac55aa83162c35ac55aa91b5aced42b156b1d4ab06d6b3c752c55ad55ab162b50aad1b5acecd8ad42b152b556a8c6ab91b5eb1a2ec16c0002080a0c0e1012181a1c1e8ea540002b8000ac659632e41b69d023a150a1a963a952000ae00022b80022e81458b0d4a846a94005700041b4004574045c54ac352d352a31aa60015c000457000415c00406d001b4000467996d390115d0117152b0d4b458a458a858b4d4a8c6a9d0d6b156aa06d6b3b162d162c35ac55aa91b5acf156b1d4b056ad42ab06d6b3c15ac55ab162b562d162d562c35aa11aad1b5aced42acc4b4d4b056a8c6ab86d6b3c15ab162d162b50ab312d3529162a11aa35aaf58d1760b70004050607202425262758e368b8c6b1b05c0002030390121313ac71b45a0c8718d6360b958eb71b45ba58eb71b21bb58eb7538dc4da64378b1d6ea71b89b4c86f563add4e971b89c2da6cb45be58eb753a5d0e371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 9, a = 4
namespace Sieve14
def sp94_1 : Node := ⟨6,0xf0000000,0x10000000,28,0xffffffe,0xffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p94_1 : Done 4 5 5 sp94_1 := certify (s := sp94_1) plain 0x100040620242600080c0e6848000aa00102aa080236d318898e44c7800aeaa001036a0800835f06710698c44c72263cd3219034c8650d32c699746c866000081014181cd42a400057000215c00203f570019d5c00091b148d8c46c6a3639131e0029ab800115f06ae7148d8c46c6a3639131e2024002a80020aa00108c45082ae0034ab8002236311b1a8d8e44c7800aaae00081fc1ab800512306ae7188d8d46c72263c405000550004462145500084622841575538c155040029af8341000446d08d46a3639131e4196a48000aa00088a350a2a8004082aeaa7182ba0aa9da89508d468aedaaa7206625282a002a80010aa00106625146a15186a151a29a0800a68200048db4da855989518d472263c8b2d4900014d540008535500080fd54003f55af8300020fd56be0ce20280053996d00020fd56be0ce28d32069b50a9234cb1a65c00081014181c0057000846c5236311b1a8d8e44c788000ae00042b800407eae0033ab8001236291b188d8d46c72263c6d57390120015c0010570008462284157001a55c00111b188d8d46c72263c6d57390140015c00105700084622841555738c46c70aadaae7208a3542352a002b80010ae00082b8004056ae0033ab80010575f06ae7101420aaab9c60aa82ae76a351a2ab6ab9c8218d628d518d4b1a65d1b308d9a000203040607350a900015c00083d57000946c5a36311b1a8d8e46c7800a6ae00048d8b46c6236351b1c8d8f10120015c0008446a0c5700080555c00675700020560d5c0057af830002080a0555c001557000246c86446a2d1b188d8e46c78865a9200029ab80008a6ae00040aab8002aaf5f0600020aabd7c19c101a18d4482aae000aabd7c1800082aaf5f06000462152235160029ccb6800102aaf5f067060aabd7c19c88d4588000af32da00040aabd4ccb69c192b027b5332da72235162bd5cccbc19c808644d42a484326002b80020ae00108c45198945882ae0034ab8002236311b1c8d8f001555c0010158357000b2460d5ce311b1c8d8f10c8086500057000215c00108c6a1857000846224cc4a28c44acc4a2cd42a30d42ac44a342b57000ad5c00082b57000446da855989518d472363c8b2d4900014d5c0008535700040ad5c002b57af8300020ad5ebe0ce101853570009310c722c0053996d00020ad5ebe0ce18155357af8338b10350a920005554000815550004055540067550002056be0d54e1018155500081055d54e30576d553904312b112b312941600055540008446a0c1555000833128a05554001555000205554002043622566252235166a15181faa8007eaa00041faa80041a6d42acc4a8c6a381541000550400091b6990d8895989508d518d4869479165a9200029aa800107aaa00126218e45800a732da00040aaad7c19c59a640d36a15240020a88001082a2001020a88007ea35f06000420a8d7c19c4052e40d321c11ac31a90d29334c865c000c10181c0057000846c5a36311b1c8d8f10c8000ae00108d8c46c7102daae72021911a930015c00105700084622c4157001a55c00111b188d8e46c78daae72021940015c00105700084622c41555738c155055ced46a34556d57390451aa31a96000555c001015570008105555ce30556d57390451a911aa11aa31a9746c866000041014181ccb504900015c00051b188d8d46c72363c6d5739022c8800ae00082b80042311220ab800d2ae00088d8c46c68daae720662528002b80008ae00082b8004052ae0032ab80008535f06ae7101220aaab9c6231208235423566252a002b80020ae00108c44ae408b46356a1566252c000aab800082aae00080aab800402aae0032ab800082b5f06ae71012b9022c88d508d608d518d5a8559894ba368b8c4d23643368dc4da643 (by decide +kernel)
def sp94_2 : Node := ⟨7,0xe0000000,0x0,28,0x1ffffffe,0x1ffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p94_2 : Done 4 5 5 sp94_2 := certify (s := sp94_2) (push p94_1 plain) 0x80020310121300060734240d32c699746c866000081014181ccc4a400057000215c00203f570019d5c00091b148d8c46c6a3639131e0029ab80010ceae0047c1ab800105236351b1c898f10120015400103f57000a46c6a3639131e002aab800207f06ae00148d8d46c72263c40500055000446214550008462283f5500104fd5400107f6b553880c0fca504003f29410004211472151b1a8d8e44c79065a920002a8002228d4287eaa00144228e46a3639131e001faa800207f06aa002ad7c180020287eaa001414d7c1aa80052ab5f0600081f94aad7c19c286a3639131e20282a002a80010aa00106625146a15186a151a29a0800a68200048dc4da639131e4596a4800052a6000414a98004052a60014c1a980010d6a60029d7c1800104051a85461a8546882a60020a98001118639102a9f800a67f5f060004299fd7c18002082f6cf5f0670c8d8a34da85472263c00295300020a60d4c0053af8300020a0a54c00344153000a54ebe0c0008553faf8338a34c72263cd320699234cb1a65c000814181c0057000846c5236351b1c898f100015c00085700080fd5c006757000246c5236351b1c898f0014d5c00085357000819d5c0057af83000215ebe0ce20291b1a8d8e44c7880900052ae000a2b8004231144228e46a3639131e0014ab8002852ae001014c1ab800af5f0600101442351a8d8e44c7880a800ae00048c430ae001015ab800ceae000415c1ab800af5f06000410148c46856ae0015ab80012368c6a39131e0015ab8003056ae001015c1ab800af5f0600101414d7c1ab80052af5f0600101a15ab80056af5f0600108d8a231a8e44c788000a6ae000486350c29ab80040a6ae0015abd7c180010a6af5f067101486351a15ab80056af5f06000415abd7c1800419863946351c898f0014e65b400082b57af8338614e65b400205357af8338a0a54d5ebe0ce342b57af833b30c728c6a39131e20242c699746cc236680010181ccc4a40005700040fd5c0028cc51c8b46c72363c0055570004154555c002d1b1c8d8f10c80865000570004231a8615c00211889350a8c0aca55c0029695700040aca55c0020c44a2453410014d040010d42a202b3d000acf6be0c00102b3daf83388090c0d0ad5c002b570004231a8646d16391b1e4596a480002aaa00040aaa800202aaa0033aa800102b06aa002ad7c18001020302aaa00128a35146625166228e4687eaa001faa800107eaa00081faa80056ab5f0600041faad7c19c2031989472363c00155500040560d540055af8300040605554002cc44a343f550005556be0c00103f55af833860e46c788000aaa600082aa9800aaa75f0670845860f54c0024c43148d1054c004153af83000422d186291c8d8f0014e65b400105553af833860a54ebe0ce344153af833a30c52391b1e459022c90a11658002b510008350a8c0ad44008c51c8805504001541000205504001541af83000434c3040527e00149fd7c180020527f5f0671045a2cb5228d31869b2d163841150046e270b69b2d868b4190c79165a92069b2d868b4190cb800303800ae00108d8e46c790643200015ab80030ae00108c46918a391c8d8f000ad5c00182b5700080a6be0d5c002957af8300080d231a8e46c7916408b2c000aab8003118d4382aae00104628e47088a39423546351e000aab800382aae001046351c2235423546351e4190c81965883219746d0643308da2d06433600f388dc4da643 (by decide +kernel)
def sp94_3 : Node := root 4 5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p94_3 : Done 4 5 5 sp94_3 := certify (s := sp94_3) (push p94_2 plain) 0x20040607000044044606400080c40484c0010181cd09000154002055410046da631131c858f0015d5400206d4100106be0c0041af8300040834c6226390b1e699034ca1a658cb2e8d9800040607331290001540010550008462284157001a55c00111b188d8e42c7800aaae00081fc1ab80050d2ae0048c1ab800206236390b1e2028002980041a85460ae56008dc4da6cb458e42c79165a92069b2d1658cb2e00080c0e002b8004236311b1c858f22c8000ae00082b80042311420ab800d2ae00088d8c46c72163c00555700041555c0020af835738a1a55c0057af83000415ebe0ce20311b1c858f10140015c00108c6a185700080ad5c00695700040ae0d5c0057af830004080c0ad5c002b57000446d168c6a390b1e0015ab8003056ae001015c1ab800af5f0600101815ab80056af5f0600108d8c22d18d472163c8b20002baa80010aeaa00101faa8007eab5f0600041faad7c19c4050aeaa002baad7c19c41a6303f55000fd56be0c00083f55af83000834da8a39662546351c858f0014e65b400203f55af8338a15d56be0ce303f55af833b51472cc4a8c6a390b1e69900014e65b4002041816daf8338c0ae05b6be0ced42acc4a8c6a390b1e29d5cccbc19c81a6cb459234ca11658cb2e8da2cc2368b34459b46e26d33800f3a8dc4e16d365a2cf2371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 10, a = 3
namespace Sieve14
def sp103_1 : Node := ⟨7,0xe4000000000000000000000000000000,0x0,120,0x1f5f5f5f5f5f5f5f5f5f5f5f5f5f5f4,0xf500f5000000f500000000000000f4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p103_1 : Done 3 7 4 sp103_1 := certify (s := sp103_1) plain 0x800204050607404244454647606264656667000a0d0e0f404a4d4e4f00101a1d1e1f599ac0001b40081a8b066dd336f59b7cc9bf002040080ad996d3b066dd336f59b7cc9bf58e02c7415bb4addd56ef2a77dabc08dea46f6a37b913ded5e8ec7c0000820283034383d010921293135393d0c6b800008404860687074787d4e8b000067000219c0081a8a26a301662b094e8b400053000214c0081780b1c3aad3a2d98ad258ec2c7695bb8addd56ef2a77dabd4710004090d0e8f0fabd160000d6001035801035150d4602ccd6421af29a4b1da56eeab77953bed5ea3a00008404860687074787d5e8b015d8b094e8b400053000214c00405300205e02cc569d171d161ad6933d163a56c0007e00041f80102f01638db3aac35ad99ad3a2c78ada56ee2b7755bbca9df6ae37a8ea46f6237b51bdc89ef00020a0d0e0f40424a4d4e4f6aec760e83a8f06af4763e40008141a1c1e8088949a9c9e8a35c000082028343a3c3eab4580003480020d20040d45235180b32588ab45a0002a80020aa0040bc058e2d56ad16cc96a2c7695bbaadde54efb57a8e4000a10141a1d1e1f57a2c0336653295e8b40005500101540081a8b05e03418ab5a8d35566c5b4addd56ef2a77dabd475237b51bdc89ef00040a0d0e0f40444a4d4e4f6aec760e83a8f06af4763e800080a1014181a1c1e80888a9094989a9c9e8a35c000082a343a3c3eab4580003480020d20040d45235180b32588b1d558ed2c7755bbca9df6af51c800080a20282a3034383a3c3eab4580b32588001480020520040d4522f0190a162c555a2d045aad992d5a2d4000a400102900205e02c7568b16ab968a858b5563b0b1da58ee2c7755bbca9df6af51ca00102a343a3c3eaf4580003580040d60040d45435180b335908abc66aac76963baadde54efb57a8e800080a101415181a1c1d1e1f57a2c0599ac8000fc00203f00206a2a1780cc59b1652bd16822ad6a000aa00202a801035160bc0683156b551eab666b5e8b60003f00080fc0081780b1d7a2c7aae7a2b362da58ee2c7755bbca9df6af51d4000810182a343a3c3eaf4580af2588ab35900020800208200102080102f00d6ab5e4b566b31568b90c55ad557a2e631d4b6963baadde54efb57a8ec000405101415181a1c1d1e1f57a2c05992c45792a162c555a2d045aad992d5a2d4000a400102900100a40081780ab458b55c86bd150b16ab3d163a96c000ae00202b80102f011bb335af45cf458ea5b4002080020820020bc046e2d572cd63a95ad16e0005200081480102f01638dc55ab562e59ad5a2a11add56ef2a77dab8dea3b51bdc89ef00050a0d0e0f40454a4d4e4f6aec760e83a8f00004050a0d0e0f4044454a4d4e4f6aec760e83a8f46af4763ea00041014181a1c1e80849094989a9c9e8a35c000043034383a3c3ea74580003380010ce0040d45135180b31584b1d858ed2c77163bab1de54efb56d3d4710004090b0d0e8f0fabd160000d6001035801035150d4602ccd6421d56921af09acb1da58eeac77953bed5ea3a0000820284048505860687074787d5e8b015d8b094e6b20003f00020fc00203f00205e02bc569cd71cd59b1652bd1682cc571d161ad6922a56a000a600042980080a60040bc043aad98ad3a2c55ad667a2c74ad8000fc00083f00080fc0081780b1c3aac74ad78ae7a2b362da58ee2c77563bca9df6af51d400101824343a3c3eaf4580aac590002080040820040bc034ebc96acd72cd5ab16621ab39a4ab3586b5b4b1dd58ef2a77dab69ea3b000203034404860687074787d5e8b01666b21966ad58b3000410008104008178069d792d59ae59ab562cd57a2d055a2c35ad247aad7a2d99ad80014c002053001014c00817808f55b335ab4586b5b4002080040820020bc034e2d563c96ccd5ad16e0008200102080102f016369c5aac752d792e7a2b562dd58ef2a77dab69ea3b40008404860687074787d5e8b015d8b094e8b418eab568b0d6b499e8b1d2b60003f00020fc00403f00205e02371d2b0d6b8e6b568acd8b68004100105e0236d36b558b55c873d163a56e0008200202080102f011b69c752c55ae59ad3a2b562dd000ac00082b00205e02c71b69b3aac3aac54ad58ad792b562e7a2a31ade54efb571b89b4f51dc89ef000a0d0e0f404a4d4e4f6aec6d3b0741d4780001040506068707a02124252626a727b576369d83a0ea3c9abd1d8da7d8d3ee (by decide +kernel)
def sp103_2 : Node := ⟨7,0xe8000000000000000000000000000000,0x0,120,0x7fffffffffffffffffffffffffffffe,0x7fffffffffffffffffffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p103_2 : Done 3 7 4 sp103_2 := certify (s := sp103_2) plain 0x20010181d0111191d8191999c00383d01393c0040787d666b00006d00206a2c19b7ccdbf002040080ad996d3b066df336fd634190e02c68321d056ef2b77dab4190f0237b91bded5e8ec68321f000040a0b0e0f40444a4b4e4f451ae0000410141a1b1e1f55a2c0001a400106900206a291a8c05992c455a2d00015400105500205e02c716ab568b664b5163b4b1db56ef2b77dab21ea390cc51cea3a800282c4050686c787d5e8b00cd7a4ca31aab362cb57a2d00015400405500206a2c1780d062ad6a34d559b16d18d159b16dab7795bbed590f51d68dee46f78002058707a02225a727b576321d83a0ea3c1abd1d8c87d000101820243034383d01111921253135393d146b800010485864686c74787d568b00006900041a40081a8a46a301664b110d59cd258eb2c76563b4b1db58eeac7795bbed5ea39000101840505860647074787d568b014d8b10002b00040ac008178045d58ad392e392a362c655a2d05992e5a2c54ad4000ac00102b00205e02c68b87558a95ab15cb4546c5acb1d858ecac77163bab1de56efb568bd47300040b0e8f0fabd160000d6001035801035150d4602ccd6422af09acb1dd58ef2b77dab45ea3a000202450587074787d5e8b01666b20003d00080f40081a8a85e033162c5928acce6a21d562ad6b2c77163bab1de56efb568bd47480020406090b0c8d0d8e8f0fabd1602bb1622acd640008200082080040820040bc05792d59ae59ab562cc43567349568b90c35ad667aac752d967aac35ada47aad59ac35adb58eeac7795bbed5ea3b0001020243034404850586064686c7074787d5e8b015d8b11666b21566ac58b255e4b966ad58b30003d00040f400203d00205e02bc96acd58c95ab166abd1682ad161ad692cc972d162ad6a000a600082980080a60040bc05992d5a2c392c55ad667a2c752d83162e7a2c752d9435ae7a2c752da000f400203d00100f40081780b335af45cf4562158ea5b60020800208200102080082f01156b9e8ad58b1e4b70003d00040f400203d00205e02c71d4b156b966ac68ad58b7563bcaddf6af51da00080c20282c3032383a3c3eaf4580aec588c755af2546c58cab45a0af45cb458a95a80015800205600201580102f008b8a9586a5c725af4546c5accf458ea5b0cf55a7458ea5b2002080020820020bc046dad562d5721cf458e95b80020800208200202080102f011b8ab56ac5cf45a7258ea5ba001580020560040bc058e368b675587558a95ab15af256ac5cf454635bcaddf6ae368bd477237bc001834383d011935393dabb1a2ec1d0751e00004080c1214161a1c1e8084888c9294969a9c9ed5d8ec1d0751e8d5e8ec68bec0010181c1e8090989c9e8a35c000102c2e3c3eaf4580003580040d60040d45435180b335908acce6b21d562ad6bac77963bed5a0c87a8e800080c12131a1b1e1f57a2c05562c80010400204100205e01a75e4b566b966ad58b310d99cd241aac35ad3599ac352da55a2c19ac35adb58ef2c77dab6990f51d80010181c20223032383a3c3eaf4580aac590cb55a7356ac598001580040560040bc034d16cd4a8d6b8e4b4e6ad58b395e8b41568b056b454e8b9e8b1d4b61066b4e8b1d4b6400410008104004178069b562e5a2c59ac74adc001040020410010104008178069c5aac752d792c19ad3a2b562dd000ac00202b00205e02c6d345d3a2c3aac752c55ae392a39ab3a2b562de58efb56d365a2f51dc002030383c3eaf4580aab5a0cf55a7458ea5b0002080082f011b69b5aac5aae7a2d192c74adc000ac00402b00205e0236d345a3aab312c752d792c39ad18ad3a2b562de000540081780b1c6da68b21b1aab3aab502c54ac352e18ad7929162a19ad1a2a31adf6ae371385c0da6cb61a2d0643d477800707a02727b576361a0c8760e83a8f06af476369b2d868b4190fb800303a02323b0333380040707a0242727b57634190ec1d0751e0000c101a1c1e808c909a9c9ed5d8d1760e83a8f6000607080e0f404647484e4f6aec68321d83a0ea3ddabd1e6ec75b8da0c87e1abd1e6ec75b8da2d0643 (by decide +kernel)
def sp103_3 : Node := ⟨9,0xc0000000000000000000000000000000,0x0,126,0x3ffffffffffffffffffffffffffffffe,0x13030003000000030000000000000002⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p103_3 : Done 3 7 4 sp103_3 := certify (s := sp103_3) plain 0x100028082c0c2e0e2f0f2000406808486c0c4c6e0e4e600080c0e80888c8ec0c8ccce0010181c1e8090989c9e002030383c3eb335800036801035160d1b866de326f98b7e0040801015b32da760d1b866de326f98b7eb1c058e82c7615bb8a9de52efb578000406070787d5e8b00006b00101ac0081a8b06a3015e8b40005700205e02c71b8f55b335af45b0addc54ef2977dab8dea3a11bd889ee42f7b57a3b1f000080c0e0f40484c4e4f451ae000081014181c1e1f57a2c0001ac00206b00206a2a1a8c0599ac857a2d00015400405500206a2c1780d062ad6a000ae00102b80102f01638f55af45b335b0b1dc54ef2977dabd47400080c0e0f0fabd1602aad68000ae00202b80102f011bb335af45cf458ea5b0002080102f01638db4e2d563a96bc96ccd5ad16e2a7794bbed5c6e26d3d476227b90bde0010181c1e8090989c9ed5d8da760e83a8f06af476369f434fb197ddabd1e6ec75b8df8000406074044464760646667000c0e0f404c4e4f00101c1e1f599ac0001b40081a8b066de336f98b7e0040801015b32da760cdbc66df316fd6345c058d17415bb8adde52efb568bc08dec46f7217bdabd1d8d17c00010202830383d0111212931393d146b8000104050606870787d568b00006900041a40081a8a46a301664b11568b40005500041540081780b1c5aad5a2d992d458ec2c76963b8adde52efb57a8e40008141a1c1e1f57a2c0001ac00206b00206a2a1a8c0599ac8455e335163b4b1dc56ef2977dabd474000405080a0c0d0e0f0fabd1602ccd640007e00101f801035150bc0662cd8b295e8b40005500101540081a8b05e03418ab5a88f55b335af45b0001f800407e0040bc058ebd163d573d159b16d2c7715bbca5df6af51d4000820283034383c3eaf4580aec588ab45a0002a80020aa00202a80102f01664b568b968b156b519e8b1d4b600057001015c00817808dd99ad7a2e7a2c752da0010400104100205e02c71b6b558ab5b335ab458f25b8adde52efb571bd476237b90bde000814181c1e808894989c9ed5d8ec1d0751e0d5e8ec7d0002030383d012131393d146b800020505870787d5e8b00006b00081ac0081a8a86a301666b211599cd443aac55ad658ee2c7794bbed5a2f51d000101820243034383c3eaf4580aac590002080040820040bc034ebc96acd72cd5ab1662bd1682ad161ad692ccd73d163a96c000a600102980080a60040bc047aad99ad5a2c35ada0010400204100205e02c6d38b558ea5af25cf456ac5b8b1de52efb56d3d47600080c0e0f0fabd1602aad6833d569d163a96c0008200202080102f011b69c752c55ae59ad3a2b562dc000ac0081780b1c6da68b675587558a95ab15af256ac5cf454635bca5df6ae371385b4d968bd477217bc0030383d0131393dabb1b2d1760e83a8f06af476369b2d17d8cbee00080c0e80888c8ec0c8ccce0010181c1e8090989c9ed5d8d1760e83a8f00004080a0c0e0f4044484a4c4e4f6aec760e83a8f4000406080c0e0f404446484c4e4f6aec68bb0741d47b197ddabd1e6ec75b8da2fc357a3cdd8eb71b45fa22fdb57a3cde4ec75ba9c6e26d3f8 (by decide +kernel)
def sp103_4 : Node := root 3 7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p103_4 : Done 3 7 4 sp103_4 := certify (s := sp103_4) (push p103_2 (push p103_1 (push p103_3 plain))) 0x10080c0e0f0f802f000406808486c0c4c6e0e4e6000c0e808c8ec0ccce00101c1e80909c9e0020303c3eb335800036801035160d1b864df326fc008100202b665b4ec1a370c9be64dfac64380b190e82c76153bca9df6ac8780004060787d5e8b00006b00101ac0081a8b06a3015e8b40005700205e02c71b8f55b335af45b0a9de54efb571b21ea3a113dc89ef6af476321f034fb1a7ddabd1e6ec75b8d90fc007c001028303a02122a323b03132b333800405068707a0242526a727b5763b0741d47800010405068707a021242526a727b5763b0741d47900028405068707a022a42526a727b5763b0741d47a8001030405068707a02123242526a727b5763b0741d47b1a7ddabd1e6ec75b8df86af479bb1d6e37e801fec00080d01090d81898dc1c9cc0010181d0111191d8191999c002030383d012131393dabb190ec1d0751e00010181c1e8090989c9ed5d8da643b0741d47a1a7d8d3eed5e8f3763adc6c87e000081014181d01091115191d81899195999c00283034383d01293135393dabb1d83a0ea3c0000820283034383d010921293135393dabb1d83a0ea3c8001020283034383d011121293135393dabb1d83a0ea3d000101420283034383d01111521293135393dabb1d83a0ea3d4000820283034383d010921293135393dabb1b4ec1d0751ec69f70002040506074042444546476aec71bac6c1cc7418c751f0d5e8f3763adc6fd000101820303a02121a22323b03131b233338005860707a025a62727b576321d83a0ea3c00008242c3034383d0109252d3135393dabb1d83a0ea3c800080c20282c30383d01090d21292d31393dabb190ec1d0751e60008101416181c1e8088909496989c9ed5d8c8760e83a8f40002040608090a0b0c0d0e0f4042444648494a4b4c4d4e4f6aec760e83a8f6000203080a0b0c0e0f404243484a4b4c4e4f6aec6d321d83a0ea3dc000c10181d010d11191dabb1c6c8758d8398e8318ea3e000041014181d01051115191dabb1c6d1758d8398e8318ea3e9abd1e6ec75b8d90fdb57a3cde4ec75ba9c6e26d321fc6af479bc9d8eb7538dc4da643fad5e8f3793c5d8eb753a5c6e270b69b2d17f9abd1e6f278bc1d8eb753a5d0e371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

-- n = 10, a = 4
namespace Sieve14
def sp104_1 : Node := ⟨6,0xe400000000000000,0x0,56,0x1f5f5f5f5f5f5f4,0xf500f5000000f4⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p104_1 : Done 4 6 4 sp104_1 := certify (s := sp104_1) plain 0x800204050607202224252627000a0d0e0f462811b548dad46d7226bd636000041014181a1c1e86b540003680010da0020869b2492c6616334ad9c56ceab679533e0033b6800121a6c924b19a56ceab679533e4044003580040a6da0024b19a56ceab679533e0035b680040a732da0024b19a56ceab679533e4050003580010d6002086bb24923aec9301fab800ceae0004b1c6d9863934ad9c56ceab679533e661aa5000052ce000414b3800821a6c92414c1b39d02371d2a891b548dac46d6a36b9135e0004141a1c1e003680082c6496334ad9d56cf2a67c80006d00021b400410d3649258cd2b6755b3ca99f20db4e8088006d00021b400410d7649256ce87f06da740a6c566c5548dad46d7226bd6360b1b200040a0d0e0f455aa0001b400106d0010455592516334ad9d56cf2a67c00696d0004455592516334ad9d56cf2a67c8090cc544aa46d6a36b9135e0008141a1c1e003680082c6516334ad9d56cf2a67c80006d00041b40041155649458cd2b6755b3ca99f20db4e8090006d0010582515b3a1fc1b69d019b155236b51b5c89af58d82c6d000101420283034383d156a80006d000458caac669633aad9e54cf800d2da0008b19558cd2c6755b3ca99f2024001b4001160851b400411556494211592556330b19a58ce2c6755b3ca99f21157280003f690004556285455592543f83693a04752a425001b40020296d001558cd2c6755b3ca99f001adb4002029996d001558cd2c6755b3ca99f2028001b40021608a1b400416094455d92551d76498331d92696338b19d56cf2a67ccc754a0000a5ac00215d8a291d7649a0a60dace81156aa0a8006d00041b40020d57648c58255609a58ceab679533e6a2a6500007ed200081fb480041aaac918aabb24a87f06d27408ea5480014b58002052d600106abb2462bb14d05306d6740aab58ab55058001fb480022c10a1fb4800822aec928422b24aa3aec9308ebb24d07ed2002bb480020aed200208db51472703f29000fca40011638da162b51472755b3ca99f211d3280003f690004555d92543f83693a046e3a9520007ed200081fb480082e811b41ab26a14228e52a36b51b5c89af00050a0d0e0f001b40041632ab19a58ceab679533e40003680082c6695b3c14c1b69d010b152800da0020b04aac6743f836d3a03362aa000a5b40041609a0a60db4e80d58a858ab51b5c89af58d800020285068707a2a2b94034b69e3a9520d2da7a8508a394a662a2550dad27a8508a395a8dae44d7ac760b458da8001040506068707a2ad50000da0004b19858cd2c671633ab19e54cf800ceda0004b19a58ceac679533e69a034d1000da001029b680092c12cb19a58ceac679533e0035b6800405732da002cb19a58ceac679533e4050003680010da001066bb2450da002086bb2492c1286618a4b23aec9301fb68007eda00041fb680042c6cc31c9a58ce2c675633ca99f331d528000296700020a59c0020cd3648a0a60d9ce81152b1d2a88002b6b00020adac0020cd7648a0ae0dace81156b4d6b0d6aa0a8006d0008355d9230416d0012475d9269633ab19e54cf9a8e99400015b58002056d600106abb24605706d67408ab5aab586b55069ac000fda40020d57648c355d92343f690010582491d76498431d72683f690015da400205769001034da8a393829a0800a6820010b1b4da8a393ab19e54cf9a8e99400015b580042bb14685706d67408ab586b55035b49eaad5a85561a6b400296700020a59c00410d76492475d926029670015d9c00085767001046d986393414b380082ce00208db4da8a393829a0800a68200208db4da8a393a2b95800ae560004b1c6da68d8acc364b5147279533e463a2501aa562a563a5512371369ae44d78005068707800da0020b19a58ceac679533e69a0001b40041609658ce87f06da74066c5540014b680082c13414c1b69d01a6d58ab4d58a8d8acd8ab9135eb1b4d80001040506068707a1aab94033b69e2a563a551218ab95033b69d9b163a5618ab954003680042e80d3a6aae5a855600052da001014b680082e80d3862ae69aab96a18e568dace746c566c5863aa5aa5618ab95c89af58da760b258da6d8d36e (by decide +kernel)
def sp104_2 : Node := ⟨6,0xe800000000000000,0x0,56,0x7fffffffffffffe,0x7fffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p104_2 : Done 4 6 4 sp104_2 := certify (s := sp104_2) plain 0x8004060720242627000e0f462811b5c8daf58d064360000814161c1e8ab540003680020da00208aab24a2c6696336ad9e56cf800d2da00088aab24a2c66d5b3cad9f10d008690cc754aa000fdac0028cd7648b1ac00416094475d9268cc7649b56cf2b67ccc754a03162b31512a843568dae46d78002058707800da0020b19458cdab6795b3e21a0001b400106d0010455592516336ad9e56cf906da74021a400055b4004160940560db4e80c58acd8aad1b5c8daf58c86c16321b400040608090c0d0e0f455aa0001b40010536d001258cb2c6656334b19b58ceac6795b3e0034b680022c6596336b19d58cf2b67c8090006d0004235592186d0010455592502b6d000adb400116345a30c52596330b19958ce2c675633cad9f231572800015690002055a400108d564860560da4e814d4b0d4b1d4a908b4c00368004056da002cb19d58cf2b67c006b6d00080ae65b40059633ab19e56cf916808b50003680042c1121eb6800a22aec92cb19c58ceac6795b3e623aa5000056d60010aec51215c1b59d021ad62ad54116a4006d00041b40020d57648c105b400491576496582651d7649a475d926d633ab19e56cf9a8e9940000ab4800202ad200106aab24602b06d274086a58ea5480015b58002056d600106abb24605706d674086b5aab58ab55058000ab4800202ad20010b0449aaec91861aaa4682ad20020b04922aec928862aa4b23aec930623b24ca18eb9346218e4d82ad2002bb480020aed200102bb480081a8a3938159e800567a0008159e80042c6c58ad451c9d58cf2b67cd474ca03152c352c752a4000adac00215d8a342b836b3a0435ac55aa8000adac00102b6b00085d0186ac9aab56218a548d6d27ac58a95a8689585a0014b3800211aec90c14b3800822aec92814b3800aace00082ab380081168c31496475d92611d764990a59c00416700041059c00411b6a28e4e0a6820029a080020a68200208db51472743d2b000f4ac0011638da2d1b15986c96a28e4f2b67c8c744a03352c352c752a41a59cecd4a8b50cd352a31472991b45ae46d78003068707800da0020b19658ceac6795b3e45a0001b40041633a15c1b69d01168d8a9800296d00105825829836d3a03162b562ad3362b562a362ae46d7ac68b600004080c1214161a1c1e8a9ae50228e994434b69e1a963a9520d2da746c586a58a3a6531886a95266c58a3a6550002ada00040ab680082e80cd8b4d8ac4314ab1b5a4f50b10c52b46d693a30c52cd4b1474cae46d7ac760b458d16d8002030383d156a80006d00080adb40059157649758cf2c67c006b6d00081ad44005d633cb19f20c86808321a8001b40020d57648c105b400490d76493475d92690c75c9b58cf2c67cd474ca000055ac0010156b0008355d923015836b3a0555ac35ac55aa834c86b00029670008355d92302967001059c0020d345a2cb523829670010582451d76498411d72642967001059c00204167001034da8a39380aa08002a8200100aa080081a7056ad451c9d0f4ac003d2b000858da68b46c5661b25a8a393cb19f351d1281056a8d6aa06b693a35ab352c35ab50532b0d365a2d700056ca00208ebb24c056ca0020b28008236d36a28e4e07a56001e958008236d345a362b30d92d451c9e1045401638db4d164342c5458665a82192228e4f9a8a39408dc4e170369b2d868b4190d7800707800da0020b19e58cf9868321a02362b362b562ae1162b562af58d868321b058da6cb61a2d06436e000c0e404c4e00101c1e8c500dad67508dae46d7ac68321b00006080d0e0f474d52808c744a61adb4f0d6b156aa06d6b3d62d451cad1b5acf58a31aae46d7ac68bb05b000303840707a3a6a940460ae5310b151b16ab1488a394e35b69e1ad62ad540dad67ac5182395c36b59d0b151ad486a395eb1a0c8760b758eb71b4190dc2c75b8da2d0643 (by decide +kernel)
def sp104_3 : Node := ⟨7,0xe000000000000000,0x0,60,0x1ffffffffffffffe,0x1ffffffffffffffe⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p104_3 : Done 4 6 4 sp104_3 := certify (s := sp104_3) (push p104_2 (push p104_1 plain)) 0x200080c80888cc0c8cc00181c80989c0020383d18a0001ac00411d7649854cf2a67c006d6b001020d5c0057c59939046cc2a679533e8d90d0236435089ae44d7ac6436069b634dbac75b8d90dc007c0010283039011129313800405068707a314036b59d4236a91b5a8dae44d7ac6c00008202834383d1d354a0001b400086d0010434d9248836d3a0474aa21adb4f0d6aa06d6b3d35ab30c72a91b5a8dae44d7ac760b20005080a0d0e0f474d52808474ca51adb4f156aa06b6d3d62cc51caa1b5acf58a11aad46d7226bd63b05a8001030405068707a3a6a940003680012c658836d3a0474aa2001b400086d00105d029b15186394c35b69e2ad61ad540d6da7a6b56618e550dad67ac5a86395a36b59e1ad69ad5166395c89af58ec16c69b758eb71b70b1d6e36e801eec00080c80888cc0c8cc0010181c8090989c002030383d18a01b5acea11b5889ae44d7ac643600010181c1e8ab54035b69e2ad540aed27aab56a28e56226b9135eb1b4c8760b434db1a6dd63adc6c86e000081014181c80889094989c00283034383d18a046d5236b11b5a8dae44d7ac6c0000820283034383d0c754a0001b400086d0010434d9248836d3a0474aa21adb4f0d6aa06d6b3d35ab30c72a91b588dad46d7226bd63b0590002040506068707a2ad500d2da78ea54835b69e2ad540aad67ac598a39542ab59eaad5a8a39588dad46d7226bd63b05a000202840506068707a2ad500d2da78ea54834b69ea14228e528d6da78ab55035b69eb16628e55082da7aab56a28e560aed278ab5aab541a8e56a36b9135eb1d82d4000820283034383d156a811514cc74aa2435ac55aa81adb4f0d6b4d6acc51caa105b4f0d6b556ad451cac15da4f0d6b556ad451cad15da4ed4314c74ad55aa2cb52b9135eb1b4ec16c69b700020405060720222425262758e3718d6360b858eb71b74000406080c0e404446484c4e0016181c1e8c50236ad1b588dae46d7ac6436000041216181a1c1e863aa50000da000436800821a6c92441b69d023a5511886a9528dab46d6236b51b5c8daf58ec164000406101416181c1e863aa501a829944003680010da0020ba010c882b98e8a64886394635b69e0ad61ad540d6da766c5ac5a82995436b59e0ad68b15886a9a6b52198e55a36b11b5c8daf58c8760b30004080a0b0c0e0f455aa01a5b4f1d4a906b6d3c55aa85762b31472a8556b3b162d62cc51cab155acf556ad451cac46d7236bd6321d82d0000810182024282c3034383d156a811514cc74aa24352c752a41a5b4f0d4b4d4a8c51ca6435ac55aa85762b10c52a46b6d3d35ab31472a8556b3b10d534d6acc51cab105b4f0d6b556ad451cac15da4ec431cd55ab51472b457693d362d55ab30c528b51cae46d7ac760b6000203080a0b0c0e0f455aa035053288006d00025d00871d14c9114728d0d6b156aa06b6d3d35ab30452a8556b3d162b10552cc354d35a911472ac416d3b51473556ad410cac15da4e8c31cd55ab31472d414cae15da4f458a4331cd55aa10c528b11cb50532bd636990ec16e0006080c0e4046484c4eb1c6c8718d6360b800010405060720212425262758e368b8c6b1b05d2c75b8d90ddac75ba9c6e26d321bc58eb7538dc4da643 (by decide +kernel)
def sp104_4 : Node := root 4 6
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem p104_4 : Done 4 6 4 sp104_4 := certify (s := sp104_4) (push p104_3 plain) 0x20080c0e0f000048084c0c4e0e400080c80888cc0c8cc0010181c8090989c002030383d18a0001ac00411d7649856ce2a6794b3e0036b58008106ae002be2cc9c8236615b38a99e52cfa36811b508dac44d7216bd63600010181c1e8ab540003580040d60020b04a23aec930b19c54cf2967c006b6d000815665b400511d7649858ce2a6794b3e40500034800823aec9302aa0802c71b69b5147271533ca59f351472811b89b4d6226b90b5e0010181c1e003680082c6616338a99e52cf9a680006d00081b400416094475d92616338a99e52cf906da74050003680040da00208ebb24c08306da74069d562d762b562ac44d7216bd6369b058da6d0d36c65b758eb71b7000080c0e40484c4e00181c1e8c50236b11b5c85af58d16c00010202830383d156a80006d00041b40041155649458cc2c6696338ad9e52cf800d2da00088aab24a2c6696338ad9e52cf9012000d600102ab6800a2c6696338ad9e52cf800d6da00102accb6800a2c6696338ad9e52cf9014000d60010b0450d60020b04a23aec930663b24d2c6715b3ca59f331d5280006b000857628a475d926855836b3a0455aa82a001ac00106b0010455d92511d76498475d92684157001a55c0011638db51472715b3ca59f35153280003f6900040fda4004115564940fe0da4e811b8ea5488dac46d7216bc00102830383c006d001058ca2c6696338ad9e52cf90000da000836800822aac928b19a58ce2b6794b3e41b69d012000da0020b04a2c6703f836d3a03362aa001b400106d0010455d9251609a1060db4e81558ad58ab11b5c85af58d82c6d0002030383d156a80006d0008155b40051157649658ce2c6794b3e0035b6800405732da002cb19c58cf2967c8b4045a8001b40020d57648c1b400416092475d92610c75c9a105b400416d000858da6d451c9c58cf2967cd474ca0000adac00102b6b0008355d92302b836b3a0555ac35ac55aa834d600082ce00208ebb24c082ce0020b38008236d36a28e4e0ae5600b1c6da68b46c5661b25a8a393ca59f231d12811b89c2da6cb45ae42d780060707800da0020b19c58cf2967ccb45a0001b40041609a1060db4e80d36ac55846c566c56ac55c85af58d968b60b1b4d968b6c65b7000406072024262700080c0e0f462806d6b3a846d6236b90b5eb1a2d800020405060707a3a6a940003680020da00208aab24a106da7408ea54835b69e2ad540dad67ac598a395436b59eaad5a8a39588dae42d7ac760b4000406080c0e0f474d5280006d000414db40049632c41b69d023a952000da00083680082e808b461ae63a6a94628e530d6da786b58ab55035b69e1ad6aad5a8a395836b59e1ad69b1598a39aab545a8e57216bd6345d82d8cb6eb1d6e368b70b1d6e368b7445bb58eb7538dc4da6f001ef563add4e971b89c2da6cb45be58eb753a5d0e371385c0da6cb61a2d0643 (by decide +kernel)
end Sieve14

namespace Sieve14
open Finset Extremal OMA.S_mo_233319

/-- Exhaustive list of the possible ground sizes b+a and minimum sizes a. -/
lemma exhausted (a b : ℕ) (lo : 2 ≤ a) (hi : a ≤ 4) (few : 6 ≤ b+a) (many : b+a ≤ 10)
    (two : a = 2 → b+a ≤ 9) (four : 4 ≤ a → 8 ≤ b+a) :
    Done a b (14-(b+a)) (root a b) := by
  interval_cases a
  · have h : 4 ≤ b := by omega
    have k : b ≤ 7 := by omega
    interval_cases b
    · exact p62_10
    · exact p72_17
    · exact p82_7
    · exact p92_7
  · have h : 3 ≤ b := by omega
    have k : b ≤ 7 := by omega
    interval_cases b
    · exact p63_1
    · exact p73_14
    · exact p83_6
    · exact p93_17
    · exact p103_4
  · have h : 4 ≤ b := by omega
    have k : b ≤ 6 := by omega
    interval_cases b
    · exact p84_1
    · exact p94_3
    · exact p104_4

lemma no_family {F : Fam} (p : Packed F) : False := by
  obtain ⟨A,m,t⟩ := F.exists_min_image Finset.card (card_pos.mp (by have := p.many;omega))
  let b := (ground F).card - A.card
  have eq : (ground F).card = b + A.card := (Nat.sub_add_cancel (card_le_card (within m))).symm
  obtain ⟨G,h⟩ := model_exists (make_layout p m t rfl eq)
  have sm := p.small_min t
  apply exhausted A.card b (p.size _ m) sm.1 _ _ _ _ G h h.start
  · rw [← eq];exact p.min_points
  · rw [← eq];exact p.ten m t
  · rw [← eq];exact p.small_ground_two m
  · rw [← eq];exact sm.2

theorem pair_threshold : Works 14 2 35 := by
  intro F h many
  let G := F.filter (fun A => 2 ≤ A.card)
  have cl : Closed G := by
    intro A a B b
    obtain ⟨r,s⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨h _ r _ (mem_filter.mp b).1,s.trans (card_le_card subset_union_left)⟩
  by_contra bad
  have safe : Safe G 2 := by
    intro S hs
    by_contra! gt
    obtain ⟨T,ht,cc⟩ := exists_subset_card_eq (show 14 ≤ (up G S).card by omega)
    exact bad ⟨T,(ht.trans (filter_subset _ _)).trans (filter_subset _ _),
      cc,S,hs,fun A ha => (mem_filter.mp (ht ha)).2⟩
  obtain ⟨D,dc,ds,df,dw,dm,dp⟩ := compress_pairs cl (fun _ a => (mem_filter.mp a).2) safe many
  exact no_family (F := D) ⟨dc,ds,df,dp,dw,dm.symm ▸ (show 35 ≤ G.card from many)⟩

end Sieve14

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233319.main) :=
  Extremal.finite_gate Sieve14.pair_threshold
