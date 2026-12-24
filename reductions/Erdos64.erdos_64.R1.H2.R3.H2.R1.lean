import OMAReductions.R_Erdos64_erdos_64_R1_H2_R3

-- Reduction Erdos64.erdos_64.R1.H2.R3.H2.R1 of step Erdos64.erdos_64.R1.H2.R3.H2
-- Credit: @qtyan0721

/-!
# Hereditary expansion and disjoint representatives in the mixed case

The high vertices have degree at least four. Their neighbor sets form
a linear family of multiplicity at most two. Its intersection graph Q
is the shadow in the parent reduction by @samyycX. A square in Q would
lift to an eight-cycle, so even the last six vertices in a peeling
order give a better bound than the unrestricted degeneracy estimate.

For n selected high vertices let E be their total degree excess over
four. For n at least six, at least 2n + E + 5 cubic vertices meet this
selection, at least E + 10 of them exactly once. For all high vertices together
the degree sum rounds the first constant up to six. The small cases lead
to an exact obstruction for disjoint representatives with five bonuses.
The lemmas through local_hall apply to abstract finite set families.

The doubling argument and global density comparison are motivated by
Ducoffe and Dumitru, arXiv:2609.28594, Lemma 3.5 and Theorem 3.7.
The graph application uses lift_double and shadow_two_high_neighbors
from the parent. The vertex and edge deletions adapt the ancestor
reductions. bounded_descent keeps the maximum degree under control,
and terminal_mixed applies even when peeling is initially unavailable,
assuming the cubic case through the starting order.

The two cycle-existence questions H1 and H2 remain open here.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R3_H2_R1

open SimpleGraph Finset Function
open scoped Classical

section Counts

variable {I V : Type} (Q : SimpleGraph I) [DecidableRel Q.Adj]

lemma swap_count (s t : Finset I) :
    ∑ i ∈ s, #(t.filter (Q.Adj i)) = ∑ j ∈ t, #(s.filter (Q.Adj j)) := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    simp only [Q.adj_comm i j]

lemma split_count [DecidableEq I] {s t : Finset I} (disj : Disjoint s t) :
    ∑ i ∈ s ∪ t, #((s ∪ t).filter (Q.Adj i)) =
      (∑ i ∈ s, #(s.filter (Q.Adj i))) + (∑ i ∈ t, #(t.filter (Q.Adj i))) +
      2 * ∑ i ∈ t, #(s.filter (Q.Adj i)) := by
  have cnt (i) : #((s ∪ t).filter (Q.Adj i)) =
      #(s.filter (Q.Adj i)) + #(t.filter (Q.Adj i)) := by
    rw [filter_union,card_union_of_disjoint]
    exact disj.mono (filter_subset ..) (filter_subset ..)
  simp only [sum_union disj,cnt,sum_add_distrib]
  rw [swap_count Q s t]
  omega

lemma count_insert [DecidableEq I] {i : I} {s : Finset I} (hi : i ∉ s) :
    ∑ j ∈ insert i s, #((insert i s).filter (Q.Adj j)) =
      (∑ j ∈ s, #(s.filter (Q.Adj j))) + 2 * #(s.filter (Q.Adj i)) := by
  have h := split_count Q (s:=s) (t:={i}) (by simpa using hi)
  rw [union_comm] at h
  simpa [filter_singleton] using h

lemma cap_count (s : Finset I) (d : ℕ) (cap : ∀ i ∈ s, #(s.filter (Q.Adj i)) ≤ d) :
    ∑ i ∈ s, #(s.filter (Q.Adj i)) ≤ s.card * d := by
  simpa using (sum_le_sum cap)

lemma all_count (s : Finset I) :
    ∑ i ∈ s, #(s.filter (Q.Adj i)) ≤ s.card * (s.card-1) := by
  classical
  apply cap_count
  intro i hi
  have sub : s.filter (Q.Adj i) ⊆ s.erase i := fun j hj =>
    mem_erase.mpr ⟨(mem_filter.mp hj).2.ne.symm,(mem_filter.mp hj).1⟩
  exact (card_le_card sub).trans_eq (card_erase_of_mem hi)

variable {Q} (square : ∀ a x b y, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a →
    a = b ∨ x = y)

include square in
lemma common_cap {i j : I} (ne : i ≠ j) (s : Finset I) :
    #((s.filter (Q.Adj i)).filter (Q.Adj j)) ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨xi,xj⟩ := mem_filter.mp hx
  obtain ⟨yi,yj⟩ := mem_filter.mp hy
  exact (square i x j y (mem_filter.mp xi).2 xj.symm yj (mem_filter.mp yi).2.symm).resolve_left ne

/- Count edges about a pivot. Its neighbors induce a matching.
Every other vertex sends at most one edge to that neighborhood. -/
include square in
lemma pivot_count {s : Finset I} {i : I} (hi : i ∈ s) :
    let d := #(s.filter (Q.Adj i))
    let t := s.card - 1 - d
    d < s.card ∧
      ∑ j ∈ s, #(s.filter (Q.Adj j)) ≤ 3*d + 2*t + t*(t-1) := by
  classical
  let U := s.filter (Q.Adj i)
  let T := s.erase i \ U
  have sub : U ⊆ s.erase i := fun j hj =>
    mem_erase.mpr ⟨(mem_filter.mp hj).2.ne.symm,(mem_filter.mp hj).1⟩
  have size : T.card = s.card - 1 - U.card := by
    unfold T
    rw [card_sdiff_of_subset sub,card_erase_of_mem hi]
  have cov : U ∪ T = s.erase i := union_sdiff_of_subset sub
  have d : U.card < s.card := (card_le_card sub).trans_lt (card_erase_lt_of_mem hi)
  have a : ∑ j ∈ U, #(U.filter (Q.Adj j)) ≤ U.card := by
    simpa using cap_count Q U 1 (fun j hj => common_cap square (mem_filter.mp hj).2.ne s)
  have b : ∑ j ∈ T, #(U.filter (Q.Adj j)) ≤ T.card := by
    simpa using sum_le_sum (s:=T) (g:=fun _ => 1) (fun j hj =>
      common_cap square (mem_erase.mp (mem_sdiff.mp hj).1).1.symm s)
  have c := all_count Q T
  have h := split_count Q (s:=U) (t:=T) disjoint_sdiff_self_right
  rw [cov] at h
  have e := count_insert Q (s:=s.erase i) (i:=i) (by simp)
  have same : (s.erase i).filter (Q.Adj i) = U := by
    ext j
    simp only [U,mem_filter,mem_erase]
    grind [SimpleGraph.Adj.ne]
  rw [insert_erase hi,same] at e
  refine ⟨d,?_⟩
  rw [size] at b c
  change _ ≤ 3*U.card + 2*(s.card-1-U.card) + (s.card-1-U.card)*(s.card-1-U.card-1)
  omega

end Counts

section Family

variable {I V : Type} {Q : SimpleGraph I} [DecidableRel Q.Adj]
    (square : ∀ a x b y, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a →
      a = b ∨ x = y)
    (peel : ∀ s : Finset I, s.Nonempty → ∃ i ∈ s, #(s.filter (Q.Adj i)) ≤ 2)

/- The two critical terminal sizes are five and six. For six
vertices a pivot of degree at least three leaves at most two
vertices outside its closed neighborhood. -/
include square in
lemma terminal_count (s : Finset I) (hs : s.card ≤ 6) :
    let n := s.card
    let D := if n = 0 then 0 else if n = 1 then 2 else if n ≤ 3 then 3
      else if n ≤ 5 then 4 else 5
    (∑ i ∈ s, #(s.filter (Q.Adj i))) + 2*D ≤ 4*n+1 := by
  dsimp only
  by_cases small : s.card ≤ 2
  · have h := all_count Q s
    have ht : s.card * (s.card-1) ≤ 2 := by interval_cases s.card <;> decide
    have hz : s.card ≤ 1 → s.card * (s.card-1) = 0 := fun e => by
      rw [Nat.sub_eq_zero_of_le e,mul_zero]
    split_ifs <;> omega
  by_cases flat : ∀ i ∈ s, #(s.filter (Q.Adj i)) ≤ 2
  · have := cap_count Q s 2 flat
    split_ifs <;> omega
  push Not at flat
  obtain ⟨i,hi,big⟩ := flat
  obtain ⟨lt,h⟩ := pivot_count square hi
  have t : (s.card - 1 - #(s.filter (Q.Adj i))) *
      (s.card - 1 - #(s.filter (Q.Adj i)) - 1) ≤ 2 := by
    have : s.card - 1 - #(s.filter (Q.Adj i)) ≤ 2 := by omega
    interval_cases k : (s.card - 1 - #(s.filter (Q.Adj i))) <;> decide
  have z : s.card - 1 - #(s.filter (Q.Adj i)) ≤ 1 →
      (s.card - 1 - #(s.filter (Q.Adj i))) * (s.card - 1 - #(s.filter (Q.Adj i)) - 1) = 0 := by
    intro h'
    rw [Nat.sub_eq_zero_of_le h',mul_zero]
  split_ifs <;> omega

/- Keeping a one-unit slack in the directed count avoids a parity
assumption. It disappears when counting the union of the sets. -/
include square peel in
lemma shadow_count (s : Finset I) :
    let n := s.card
    let D := if n = 0 then 0 else if n = 1 then 2 else if n ≤ 3 then 3
      else if n ≤ 5 then 4 else 5
    (∑ i ∈ s, #(s.filter (Q.Adj i))) + 2*D ≤ 4*n+1 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ 6
    · exact terminal_count square s hs
    obtain ⟨i,hi,h⟩ := peel s (card_pos.mp (by omega))
    have r := ih _ (erase_ssubset hi)
    dsimp only at r ⊢
    rw [card_erase_of_mem hi] at r
    have e := count_insert Q (s:=s.erase i) (i:=i) (by simp)
    rw [insert_erase hi] at e
    have le : #((s.erase i).filter (Q.Adj i)) ≤ 2 :=
      (card_le_card (filter_subset_filter _ (erase_subset ..))).trans h
    split_ifs at r ⊢ <;> omega

/- The only possible tight five-set consists of two triangles
with just their center in common. -/
include square in
lemma five_shape [DecidableEq I] {s : Finset I} (hs : s.card = 5) :
    12 ≤ (∑ i ∈ s, #(s.filter (Q.Adj i))) ↔
      ∃ i ∈ s, ∀ j ∈ s, j ≠ i → Q.Adj i j ∧ #((s.erase i).filter (Q.Adj j)) = 1 := by
  have split (i : I) (hi : i ∈ s) :
      ∑ j ∈ s, #(s.filter (Q.Adj j)) =
        (∑ j ∈ s.erase i, #((s.erase i).filter (Q.Adj j))) + 2 * #(s.filter (Q.Adj i)) := by
    have e := count_insert Q (s:=s.erase i) (i:=i) (by simp)
    rw [insert_erase hi] at e
    have same : (s.erase i).filter (Q.Adj i) = s.filter (Q.Adj i) := by
      ext j
      simp only [mem_filter,mem_erase]
      grind [SimpleGraph.Adj.ne]
    rwa [same] at e
  constructor
  · intro dense
    have high : ∃ i ∈ s, 2 < #(s.filter (Q.Adj i)) := by
      by_contra! flat
      have := cap_count Q s 2 flat
      omega
    obtain ⟨i,hi,big⟩ := high
    obtain ⟨lt,h⟩ := pivot_count square hi
    rw [Nat.sub_eq_zero_of_le (show s.card - 1 - #(s.filter (Q.Adj i)) ≤ 1 by omega),
      mul_zero] at h
    have card : #(s.erase i) = 4 := by rw [card_erase_of_mem hi,hs]
    have full : s.filter (Q.Adj i) = s.erase i :=
      eq_of_subset_of_card_le (fun j hj =>
        mem_erase.mpr ⟨(mem_filter.mp hj).2.ne.symm,(mem_filter.mp hj).1⟩) (by omega)
    have one (j) (hj : j ∈ s.erase i) : #((s.erase i).filter (Q.Adj j)) ≤ 1 := by
      rw [← full]
      exact common_cap square (mem_erase.mp hj).1.symm s
    have eq := (sum_eq_sum_iff_of_le one).mp (by
      have := split i hi
      simp only [sum_const,smul_eq_mul,mul_one]
      omega)
    exact ⟨i,hi,fun j hj n =>
      ⟨(mem_filter.mp (full.symm ▸ mem_erase.mpr ⟨n,hj⟩ : j ∈ s.filter (Q.Adj i))).2,
      eq j (mem_erase.mpr ⟨n,hj⟩)⟩⟩
  · rintro ⟨i,hi,h⟩
    have full : s.erase i ⊆ s.filter (Q.Adj i) := by
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem,(h j mem ne).1⟩
    have e : ∑ j ∈ s.erase i, #((s.erase i).filter (Q.Adj j)) = (s.erase i).card := by
      simpa using (sum_congr (s₁:=s.erase i) (g:=fun _ => (1:ℕ)) rfl
        (fun j hj => (h j (mem_erase.mp hj).2 (mem_erase.mp hj).1).2))
    have := card_le_card full
    rw [split i hi,e]
    have := card_erase_of_mem hi
    omega

variable {F : I → Finset V} [DecidableEq V]
    (touch : ∀ i j, Q.Adj i j ↔ i ≠ j ∧ ∃ x, x ∈ F i ∧ x ∈ F j)
    (lin : ∀ i j, i ≠ j → ∀ x ∈ F i, x ∈ F j → ∀ y ∈ F i, y ∈ F j → x = y)
    (two : ∀ i j k, i ≠ j → ∀ x ∈ F i, x ∈ F j → x ∈ F k → k = i ∨ k = j)
    (large : ∀ i, 4 ≤ (F i).card)

/- Each shared element corresponds to exactly one shadow edge. -/
include touch lin two in
lemma shared (i : I) (s : Finset I) (hi : i ∉ s) :
    #(F i ∩ s.biUnion F) = #(s.filter (Q.Adj i)) := by
  have ex (j) (hj : j ∈ s.filter (Q.Adj i)) : ∃ x, x ∈ F i ∧ x ∈ F j :=
    ((touch i j).mp (mem_filter.mp hj).2).2
  symm
  refine card_bij (fun j hj => (ex j hj).choose) ?_ ?_ ?_
  · intro j hj
    obtain ⟨a,b⟩ := (ex j hj).choose_spec
    exact mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨j,(mem_filter.mp hj).1,b⟩⟩
  · intro j hj k hk eq
    obtain ⟨a,b⟩ := (ex j hj).choose_spec
    have c := (ex k hk).choose_spec.2
    rw [← eq] at c
    exact ((two i j k (mem_filter.mp hj).2.ne _ a b c).resolve_left
      (fun e => hi (e ▸ (mem_filter.mp hk).1))).symm
  · intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨j,hj,c⟩ := mem_biUnion.mp b
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    have mem := mem_filter.mpr ⟨hj,(touch i j).mpr ⟨ne,x,a,c⟩⟩
    obtain ⟨p,q⟩ := (ex j mem).choose_spec
    exact ⟨j,mem,lin i j ne _ p q _ a c⟩

include touch lin two in
lemma incidence (s : Finset I) :
    2 * #(s.biUnion F) + (∑ i ∈ s, #(s.filter (Q.Adj i))) =
      2 * ∑ i ∈ s, #(F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, count_insert Q hi, sum_insert hi]
    have a := card_union_add_card_inter (F i) (s.biUnion F)
    rw [shared touch lin two i s hi] at a
    omega

omit [DecidableEq V] in
include large in
lemma excess (s : Finset I) :
    ∑ i ∈ s, #(F i) = 4*s.card + ∑ i ∈ s, (#(F i)-4) := by
  calc
    _ = ∑ i ∈ s, (4 + (#(F i)-4)) := sum_congr rfl fun i _ => (Nat.add_sub_of_le (large i)).symm
    _ = _ := by rw [sum_add_distrib]; simp [mul_comm]

lemma private_count (F : I → Finset V) (s : Finset I) :
    2 * #(s.biUnion F) ≤ (∑ i ∈ s, #(F i)) +
      #((s.biUnion F).filter fun x => #(s.filter fun i => x ∈ F i) = 1) := by
  have cnt : ∑ x ∈ s.biUnion F, #(s.filter fun i => x ∈ F i) = ∑ i ∈ s, #(F i) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← card_filter]
    have e : (s.biUnion F).filter (fun x => x ∈ F i) = F i := by
      ext x
      exact mem_filter.trans ⟨And.right, fun h => ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
    rw [e]
  rw [← cnt, card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  have : 0 < #(s.filter fun i => x ∈ F i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  split <;> omega

include square peel touch lin two large in
theorem expansion (s : Finset I) :
    let n := s.card
    let D := if n = 0 then 0 else if n = 1 then 2 else if n ≤ 3 then 3
      else if n ≤ 5 then 4 else 5
    let E := ∑ i ∈ s, (#(F i)-4)
    2*n + E + D ≤ #(s.biUnion F) ∧
      E + 2*D ≤ #((s.biUnion F).filter fun x => #(s.filter fun i => x ∈ F i) = 1) := by
  have a := incidence touch lin two s
  have b := shadow_count square peel s
  have c := excess large s
  have d := private_count F s
  dsimp only at b ⊢
  omega

/- Demand version of finite Hall. A slot is a pair of its owner and
a position in that owner's quota. -/
theorem quota_hall [Finite I] (F : I → Finset V) (d : I → ℕ) :
    (∃ f : (Σ i, Fin (d i)) → V, Injective f ∧ ∀ p, f p ∈ F p.1) ↔
      ∀ s : Finset I, ∑ i ∈ s, d i ≤ #(s.biUnion F) := by
  classical
  have size (s : Finset I) : #(s.sigma fun i => (univ : Finset (Fin (d i)))) =
      ∑ i ∈ s, d i := by simp [card_sigma]
  constructor
  · rintro ⟨f,inj,hf⟩ s
    rw [← size, ← card_image_of_injective _ inj]
    apply card_le_card
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨p.1,(mem_sigma.mp hp).1,hf p⟩
  · intro h
    apply (all_card_le_biUnion_card_iff_existsInjective' (fun p : (Σ i, Fin (d i)) => F p.1)).mp
    intro t
    let s := t.image Sigma.fst
    have sub : t ⊆ s.sigma (fun i => (univ : Finset (Fin (d i)))) :=
      fun p hp => mem_sigma.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
    apply (card_le_card sub).trans
    rw [size]
    apply (h s).trans
    apply card_le_card
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨p,hp,hv⟩

omit [DecidableEq V] in
include large in
lemma quota_sum [DecidableEq I] (B s : Finset I) :
    ∑ i ∈ s, (#(F i)-2 + if i ∈ B then 1 else 0) =
      2*s.card + (∑ i ∈ s, (#(F i)-4)) + #(s ∩ B) := by
  have e : ∑ i ∈ s, (#(F i)-2) = ∑ i ∈ s, (2 + (#(F i)-4)) := by
    apply sum_congr rfl
    intro i _
    have := large i
    omega
  rw [sum_add_distrib,e,sum_add_distrib,sum_boole,filter_mem_eq_inter]
  simp [mul_comm]

/- Five requests for an additional representative can be certified
by a single local test. Even when the five-set is tight, the
remaining sets satisfy Hall's inequality. -/
include square peel touch lin two large in
theorem bonus_iff [Finite I] [DecidableEq I] (B : Finset I) (hB : B.card ≤ 5) :
    (∃ f : (Σ i, Fin (#(F i)-2 + if i ∈ B then 1 else 0)) → V,
      Injective f ∧ ∀ p, f p ∈ F p.1) ↔
    ¬ (B.card = 5 ∧ ∃ i ∈ B, ∀ j ∈ B, j ≠ i →
      Q.Adj i j ∧ #((B.erase i).filter (Q.Adj j)) = 1) := by
  rw [quota_hall]
  constructor
  · intro hall fail
    obtain ⟨size,shape⟩ := fail
    have dense := (five_shape square size).mpr shape
    have h := hall B
    rw [quota_sum large, inter_self] at h
    have a := incidence touch lin two B
    have b := excess large B
    omega
  · intro ok s
    rw [quota_sum large]
    have a := (expansion square peel touch lin two large s).1
    have b : #(s ∩ B) ≤ s.card := card_le_card inter_subset_left
    have c : #(s ∩ B) ≤ B.card := card_le_card inter_subset_right
    by_cases danger : s.card = 5 ∧ #(s ∩ B) = 5
    · have e : s ∩ B = s := eq_of_subset_of_card_le inter_subset_left (by omega)
      have r : s ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
      have same := e.symm.trans r
      subst s
      have hd : ¬12 ≤ (∑ i ∈ B, #(B.filter (Q.Adj i))) :=
        fun t => ok ⟨danger.1,(five_shape square danger.1).mp t⟩
      have u := incidence touch lin two B
      have v := excess large B
      omega
    · split_ifs at a <;> omega

/- The bonus may be concentrated on a single owner and a forbidden
element may occur in several sets. Only small subsets can fail Hall.
Among five-sets only a pair of triangles sharing a center needs testing. -/
include square peel touch lin two large in
theorem local_hall [Fintype I] [DecidableEq I] (b : I → ℕ) (Z : Finset V)
    (budget : (∑ i, b i) + Z.card ≤ 5) :
    (∃ f : (Σ i, Fin (#(F i)-2 + b i)) → V, Injective f ∧ ∀ p, f p ∈ F p.1 \ Z) ↔
      ∀ s : Finset I, (s.card ≤ 4 ∨ (s.card = 5 ∧ ∃ i ∈ s, ∀ j ∈ s, j ≠ i →
        Q.Adj i j ∧ #((s.erase i).filter (Q.Adj j)) = 1)) →
        ∑ i ∈ s, (#(F i)-2 + b i) ≤ #(s.biUnion fun i => F i \ Z) := by
  rw [quota_hall (fun i => F i \ Z)]
  refine ⟨fun h s _ => h s,?_⟩
  intro test s
  by_cases small : s.card ≤ 4
  · exact test s (Or.inl small)
  have room : 2*s.card + (∑ i ∈ s, (#(F i)-4)) + 5 ≤ #(s.biUnion F) ∨
      (s.card = 5 ∧ ∃ i ∈ s, ∀ j ∈ s, j ≠ i →
        Q.Adj i j ∧ #((s.erase i).filter (Q.Adj j)) = 1) := by
    by_cases size : s.card = 5
    · by_cases dense : 12 ≤ ∑ i ∈ s, #(s.filter (Q.Adj i))
      · exact Or.inr ⟨size,(five_shape square size).mp dense⟩
      have h := incidence touch lin two s
      have e := excess large s
      exact Or.inl (by omega)
    · have h := (expansion square peel touch lin two large s).1
      left
      split_ifs at h <;> omega
  rcases room with h | h
  · have cover : s.biUnion F ⊆ (s.biUnion fun i => F i \ Z) ∪ Z := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      by_cases xz : x ∈ Z
      · exact mem_union_right _ xz
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hx,xz⟩⟩)
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    have sub : ∑ i ∈ s, b i ≤ ∑ i, b i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)
    have base := quota_sum large ∅ s
    simp only [notMem_empty, if_false, add_zero, inter_empty, card_empty] at base
    rw [sum_add_distrib,base]
    omega
  · exact test s (Or.inr h)

/- In the nonpeelable case we can keep the degree ceiling. This
allows iteration within the same maximum-degree class. -/
include touch lin two in
lemma trace_degree [DecidableEq I] (s : Finset I) (i : I) :
    #(s.filter (Q.Adj i)) ≤ #(F i) := by
  have same : (s.erase i).filter (Q.Adj i) = s.filter (Q.Adj i) := by
    ext j
    simp only [mem_filter,mem_erase]
    grind [SimpleGraph.Adj.ne]
  rw [← same, ← shared touch lin two i _ (notMem_erase _ _)]
  exact card_le_card inter_subset_left

include touch lin two large in
lemma shadow_size [Fintype I] [DecidableEq I] :
    2*Fintype.card I ≤ #(univ.biUnion F) := by
  have a := incidence touch lin two univ
  have b := sum_le_sum (s:=univ) (fun i _ => trace_degree touch lin two univ i)
  have c := excess large univ
  rw [card_univ] at c
  omega

include touch lin two in
lemma shadow_core [Fintype I] [DecidableEq I] (D : ℕ) (cap : ∀ i, #(F i) ≤ D)
    (bad : ¬ ∀ s : Finset I, s.Nonempty → ∃ i ∈ s, #(s.filter (Q.Adj i)) ≤ 2) :
    ∃ (W : Type) (R : SimpleGraph W) (_ : Fintype W) (_ : DecidableRel R.Adj),
      Fintype.card W ≤ Fintype.card I ∧ 3 ≤ R.minDegree ∧ R.maxDegree ≤ D ∧
      R ⊑ Q := by
  classical
  push Not at bad
  obtain ⟨s,ne,floor⟩ := bad
  let W := ↥(s : Set I)
  let R : SimpleGraph W := Q.induce (s : Set I)
  let : Nonempty W := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have deg (i : W) : R.degree i = #(s.filter (Q.Adj i.val)) := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro j hj
      exact mem_filter.mpr ⟨j.property,(R.mem_neighborFinset i j).mp hj⟩
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact ⟨⟨j,a⟩,(R.mem_neighborFinset _ _).mpr b,rfl⟩
  refine ⟨W,R,inferInstance,inferInstance,Fintype.card_subtype_le _,
    R.le_minDegree_of_forall_le_degree _ ?_, R.maxDegree_le_of_forall_degree_le _ ?_,?_⟩
  · intro i
    rw [deg]
    exact floor _ i.property
  · intro i
    rw [deg]
    exact (trace_degree touch lin two s i.val).trans (cap i.val)
  · exact (Embedding.induce (G:=Q) (s : Set I)).isContained

end Family

open OMA.R_Erdos64_erdos_64_R1_H2_R3 (shadow_two_high_neighbors lift_double copy_four)

section Mixed

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (indep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (dom : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (no4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (no8 : ¬ cycleGraph 8 ⊑ G)

include indep in
lemma cubic_neighbor {i : {v : V // 3 < G.degree v}} {x : V}
    (hx : x ∈ G.neighborFinset i.val) : G.degree x = 3 :=
  (indep ((G.mem_neighborFinset _ _).mp hx)).resolve_left (ne_of_gt i.property)

include indep dom no4 in
theorem build_shadow :
    let I := {v : V // 3 < G.degree v}
    let F : I → Finset V := fun i => G.neighborFinset i.val
    ∃ Q : SimpleGraph I,
      (∀ i j, Q.Adj i j ↔ i ≠ j ∧ ∃ x, x ∈ F i ∧ x ∈ F j) ∧
      (∀ i j, i ≠ j → ∀ x ∈ F i, x ∈ F j → ∀ y ∈ F i, y ∈ F j → x = y) ∧
      (∀ i j k, i ≠ j → ∀ x ∈ F i, x ∈ F j → x ∈ F k → k = i ∨ k = j) ∧
      (∀ i, 4 ≤ (F i).card) ∧
      (∀ m : ℕ, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2*m) ⊑ G) := by
  let I := {v : V // 3 < G.degree v}
  let F : I → Finset V := fun i => G.neighborFinset i.val
  let Q : SimpleGraph I :=
    { Adj := fun i j => i ≠ j ∧ ∃ x, x ∈ F i ∧ x ∈ F j
      symm := ⟨by rintro i j ⟨n,x,a,b⟩; exact ⟨n.symm,x,b,a⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have edge (i : I) (x : V) (hx : x ∈ F i) := (G.mem_neighborFinset i.val x).mp hx
  have two : ∀ i j k, i ≠ j → ∀ x ∈ F i, x ∈ F j → x ∈ F k → k = i ∨ k = j := by
    intro i j k ne x a b c
    exact (shadow_two_high_neighbors G dom (cubic_neighbor indep (i:=i) a)
      i.property j.property k.property (edge i x a).symm (edge j x b).symm
      (edge k x c).symm (fun h => ne (Subtype.ext h))).imp Subtype.ext Subtype.ext
  have lift (m : ℕ) (hm : 3 ≤ m) (cy : cycleGraph m ⊑ Q) : cycleGraph (2*m) ⊑ G := by
    let mid (i j : I) := if h : Q.Adj i j then h.2.choose else i.val
    have spec (i j : I) (h : Q.Adj i j) : mid i j ∈ F i ∧ mid i j ∈ F j := by
      unfold mid
      rw [dif_pos h]
      exact h.2.choose_spec
    refine lift_double G Q Subtype.val Subtype.val_injective mid ?_ ?_ ?_ _ hm cy
    · intro i j h
      exact ⟨edge i _ (spec i j h).1,(edge j _ (spec i j h).2).symm⟩
    · intro i j k h eq
      have d := cubic_neighbor indep (i:=i) (spec i j h).1
      rw [eq] at d
      exact (ne_of_gt k.property) d
    · intro i j k l h g eq
      exact two i j k h.ne _ (spec i j h).1 (spec i j h).2
        (by rw [eq]; exact (spec k l g).1)
  refine ⟨Q,fun _ _ => Iff.rfl,?_,two,?_,lift⟩
  · intro i j ne x a b y c d
    exact (no4 _ _ _ _ (edge i x a) (edge j x b).symm (edge j y d)
      (edge i y c).symm).resolve_left (fun h => ne (Subtype.ext h))
  · intro i
    rw [G.card_neighborFinset_eq_degree]
    exact i.property

include indep in
lemma peel_iff {Q : SimpleGraph {v : V // 3 < G.degree v}} [DecidableRel Q.Adj]
    (touch : ∀ i j, Q.Adj i j ↔ i ≠ j ∧
      ∃ x, x ∈ G.neighborFinset i.val ∧ x ∈ G.neighborFinset j.val) :
    (∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
      ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
        G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3) ↔
    (∀ s : Finset {v : V // 3 < G.degree v}, s.Nonempty → ∃ i ∈ s, #(s.filter (Q.Adj i)) ≤ 2) := by
  have eq (s : Finset {v : V // 3 < G.degree v}) (i) :
      ({w | w ∈ (s : Set _) ∧ w ≠ i ∧ ∃ x : V, G.degree x = 3 ∧ G.Adj i.val x ∧
        G.Adj w.val x} : Set _).ncard = #(s.filter (Q.Adj i)) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,touch]
    constructor
    · rintro ⟨m,n,x,_,a,b⟩
      exact ⟨m,n.symm,x,(G.mem_neighborFinset _ _).mpr a,(G.mem_neighborFinset _ _).mpr b⟩
    · rintro ⟨m,n,x,a,b⟩
      exact ⟨m,n.symm,x,cubic_neighbor indep (i:=i) a,(G.mem_neighborFinset _ _).mp a,
        (G.mem_neighborFinset _ _).mp b⟩
  constructor
  · intro h s ne
    obtain ⟨i,hi,hc⟩ := h s ne
    rw [eq] at hc
    exact ⟨i,hi,by omega⟩
  · intro h S ne
    lift S to Finset {v : V // 3 < G.degree v} using S.toFinite
    obtain ⟨i,hi,hc⟩ := h S ne
    exact ⟨i,hi,by rw [eq]; omega⟩

/- A nonpeelable shadow yields a smaller graph with the same degree
ceiling. Every cycle length at least three in it doubles in G. -/
include indep dom no4 in
theorem bounded_descent
    (bad : ¬ ∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
      ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
        G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3) :
    let h := Fintype.card {v : V // 3 < G.degree v}
    3*h ≤ Fintype.card V ∧
    ∃ (W : Type) (R : SimpleGraph W) (_ : Fintype W) (_ : DecidableRel R.Adj),
      Fintype.card W ≤ h ∧ 3 ≤ R.minDegree ∧ R.maxDegree ≤ G.maxDegree ∧
      ∀ m : ℕ, 3 ≤ m → cycleGraph m ⊑ R → cycleGraph (2*m) ⊑ G := by
  obtain ⟨Q,touch,lin,two,large,lift⟩ := build_shadow indep dom no4
  let I := {v : V // 3 < G.degree v}
  let F : I → Finset V := fun i => G.neighborFinset i.val
  have cap (i : I) : #(F i) ≤ G.maxDegree := by
    unfold F
    rw [card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree i.val
  have fail := (peel_iff indep touch).not.mp bad
  obtain ⟨W,R,f,d,n,lo,hi,inc⟩ := shadow_core (F:=F) touch lin two _ cap fail
  refine ⟨?_, W,R,f,d,n,lo,hi,fun m hm c => lift _ hm (c.trans inc)⟩
  have a := shadow_size (F:=F) touch lin two large
  change 2*Fintype.card {v : V // 3 < G.degree v} ≤ #(univ.biUnion F) at a
  have sub : univ.biUnion F ⊆ univ.filter (fun v => ¬ 3 < G.degree v) := by
    intro x hx
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [cubic_neighbor indep (i:=i) mem]; simp⟩
  have b := card_le_card sub
  have c := card_filter_add_card_filter_not (s:=univ) (fun v => 3 < G.degree v)
  rw [card_univ,← Fintype.card_subtype] at c
  omega

include indep dom no4 no8 in
theorem mixed_structure
    (sparse : ∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
      ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
        G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3) :
    let I := {v : V // 3 < G.degree v}
    let F : I → Finset V := fun i => G.neighborFinset i.val
    let A := fun i j : I => i ≠ j ∧ ∃ x, x ∈ F i ∧ x ∈ F j
    (∀ s : Finset I,
      let n := s.card
      let D := if n = 0 then 0 else if n = 1 then 2 else if n ≤ 3 then 3
        else if n ≤ 5 then 4 else 5
      let E := ∑ i ∈ s, (#(F i)-4)
      2*n + E + D ≤ #(s.biUnion F) ∧
        E + 2*D ≤ #((s.biUnion F).filter fun x => #(s.filter fun i => x ∈ F i) = 1)) ∧
    (∀ B : Finset I, B.card ≤ 5 → (
      (∃ f : (Σ i, Fin (#(F i)-2 + if i ∈ B then 1 else 0)) → V,
        Injective f ∧ ∀ p, f p ∈ F p.1) ↔
      ¬ (B.card = 5 ∧ ∃ i ∈ B, ∀ j ∈ B, j ≠ i →
        A i j ∧ #((B.erase i).filter (A j)) = 1))) := by
  obtain ⟨Q,touch,lin,two,large,lift⟩ := build_shadow indep dom no4
  let I := {v : V // 3 < G.degree v}
  let F : I → Finset V := fun i => G.neighborFinset i.val
  have peel := (peel_iff indep touch).mp sparse
  have sq : ∀ a x b y, Q.Adj a x → Q.Adj x b → Q.Adj b y → Q.Adj y a → a = b ∨ x = y := by
    intro a x b y h g p q
    by_contra! bad
    exact no8 (lift 4 (by decide) (copy_four Q a x b y h g p q bad.1 bad.2))
  refine ⟨expansion (F:=F) sq peel touch lin two large,?_⟩
  intro B size
  rw [bonus_iff (F:=F) sq peel touch lin two large B size]
  simp only [touch]

/- For the entire set of high vertices the degree sum rounds the
constant up once more. Pairs of cubic vertices outside the union
give a further correction. -/
include indep dom no4 no8 in
theorem global_bound (minimum : 3 ≤ G.minDegree)
    (sparse : ∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
      ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
        G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3) :
    let I := {v : V // 3 < G.degree v}
    let F : I → Finset V := fun i => G.neighborFinset i.val
    let L := univ.filter (fun x => G.degree x = 3)
    let z := #(L \ univ.biUnion F)
    let E := ∑ i : I, (G.degree i.val - 4)
    6 ≤ Fintype.card I → 2*Fintype.card I + E + 6 + 2*(z/2) ≤ L.card := by
  intro I F L z E h
  have sub : univ.biUnion F ⊆ L := by
    intro x hx
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,cubic_neighbor indep (i:=i) mem⟩
  have part : L.card = #(univ.biUnion F) + z := by
    unfold z
    rw [card_sdiff_of_subset sub, Nat.add_sub_of_le (card_le_card sub)]
  have cnt : 2*Fintype.card I + E + 5 ≤ #(univ.biUnion F) := by
    have a := ((mixed_structure indep dom no4 no8 sparse).1 (univ : Finset I)).1
    simp only [card_univ,card_neighborFinset_eq_degree] at a
    change 2*Fintype.card I + E + (if Fintype.card I = 0 then 0 else
      if Fintype.card I = 1 then 2 else if Fintype.card I ≤ 3 then 3
      else if Fintype.card I ≤ 5 then 4 else 5) ≤ #(univ.biUnion F) at a
    split_ifs at a <;> omega
  have cover : univ.filter (fun v => ¬ 3 < G.degree v) = L := by
    ext v
    have d := minimum.trans (G.minDegree_le_degree v)
    simp only [L,mem_filter,mem_univ,true_and]
    omega
  have low : ∑ v ∈ L, G.degree v = 3*L.card := by
    rw [sum_congr (s₁:=L) (g:=fun _ => (3:ℕ)) rfl (fun v hv => (mem_filter.mp hv).2)]
    simp [mul_comm]
  have high : ∑ v ∈ univ.filter (fun v => 3 < G.degree v), G.degree v = 4*Fintype.card I + E := by
    rw [sum_subtype _ (p:=fun v => 3 < G.degree v) (by simp)]
    have big (i : I) : 4 ≤ #(F i) := by
      unfold F
      rw [card_neighborFinset_eq_degree]
      exact i.property
    have e := excess big univ
    simpa only [F,card_univ,card_neighborFinset_eq_degree] using e
  have total := sum_filter_add_sum_filter_not univ (fun v => 3 < G.degree v) (fun v => G.degree v)
  rw [cover,low,high,G.sum_degrees_eq_twice_card_edges] at total
  omega

end Mixed

/- Minimize edges on a fixed vertex set. This uses the single-edge
deletion bound in the ancestor, with a maximum-degree cap retained. -/
lemma thin {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lo : 3 ≤ G.minDegree) :
    ∃ (R : SimpleGraph V) (_ : DecidableRel R.Adj), R ≤ G ∧ 3 ≤ R.minDegree ∧
      ∀ ⦃a b⦄, R.Adj a b → R.degree a = 3 ∨ R.degree b = 3 := by
  let A : Set (SimpleGraph V) := {R | R ≤ G ∧ ∀ v, 3 ≤ R.degree v}
  obtain ⟨R,m⟩ := A.toFinite.exists_minimal ⟨G,le_rfl,fun v => by
    convert lo.trans (G.minDegree_le_degree v) using 2
    rfl⟩
  obtain ⟨sub,deg⟩ := m.prop
  have lower := R.le_minDegree_of_forall_le_degree 3 deg
  refine ⟨R,inferInstance,sub,lower,?_⟩
  intro a b e
  by_contra! bad
  have da := deg a
  have db := deg b
  let H := R.deleteEdges {s(a,b)}
  have le : H ≤ R := R.deleteEdges_le _
  have mem : H ∈ A := by
    refine ⟨le.trans sub,?_⟩
    intro x
    have h := OMA.R_Erdos64_erdos_64_R1.delete_edge_degree R a b lower (by omega) (by omega) x
    convert h using 2
  have edge : H.Adj a b := m.2 mem le e
  exact (deleteEdges_adj.mp edge).2 rfl

/- A vertex with no cubic neighbor can be removed within the same
degree interval. -/
lemma drop_vertex {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lo : 3 ≤ G.minDegree) (a : V) (bad : ¬ ∃ b, G.Adj a b ∧ G.degree b = 3) :
    ∃ (W : Type) (R : SimpleGraph W) (_ : Fintype W) (_ : DecidableRel R.Adj),
      Fintype.card W < Fintype.card V ∧ 3 ≤ R.minDegree ∧ R.maxDegree ≤ G.maxDegree ∧ R ⊑ G := by
  let S : Set V := {v | v ≠ a}
  let R := G.induce S
  have pos : 0 < G.degree a := lt_of_lt_of_le (by decide) (lo.trans (G.minDegree_le_degree a))
  obtain ⟨b,ab⟩ := (G.degree_pos_iff_exists_adj a).mp pos
  let : Nonempty S := ⟨⟨b,ab.ne.symm⟩⟩
  have erased (x : S) : R.degree x = #((G.neighborFinset x.val).erase a) := by
    have eq : (R.neighborFinset x).map (.subtype (· ∈ S)) =
        (G.neighborFinset x.val).erase a := by
      rw [SimpleGraph.map_neighborFinset_induce]
      ext y
      simp [S,and_comm]
    rw [← eq,card_map,card_neighborFinset_eq_degree]
  refine ⟨S,R,inferInstance,inferInstance,?_,R.le_minDegree_of_forall_le_degree 3 ?_,
    R.maxDegree_le_of_forall_degree_le _ ?_,(Embedding.induce S).isContained⟩
  · exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (b:=a) (fun ⟨x,eq⟩ => x.property eq)
  · intro x
    have d := lo.trans (G.minDegree_le_degree x.val)
    rw [erased]
    by_cases h : a ∈ G.neighborFinset x.val
    · have n : G.degree x.val ≠ 3 :=
        fun e => bad ⟨x.val,((G.mem_neighborFinset _ _).mp h).symm,e⟩
      rw [card_erase_of_mem h,card_neighborFinset_eq_degree]
      omega
    · rwa [erase_eq_of_notMem h,card_neighborFinset_eq_degree]
  · intro x
    rw [erased]
    apply (card_le_card (erase_subset _ _)).trans
    rw [card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree _

/- Application to bounded-degree quotients. In particular the
cubic induction hypothesis for a larger graph suffices for the
cubic premise here. The output is a possibly different graph. -/
theorem terminal_mixed {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lo : 3 ≤ G.minDegree)
    (none : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (cubic : ∀ (W : Type) (R : SimpleGraph W) [Fintype W] [DecidableRel R.Adj],
      Nonempty W → Fintype.card W ≤ Fintype.card V → (∀ v, R.degree v = 3) →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ R) :
    ∃ (W : Type) (R : SimpleGraph W) (_ : Fintype W) (_ : DecidableRel R.Adj),
      Fintype.card W ≤ Fintype.card V ∧ R.maxDegree ≤ G.maxDegree ∧
      3 ≤ R.minDegree ∧ (∃ v, 3 < R.degree v) ∧
      (∀ ⦃a b⦄, R.Adj a b → R.degree a = 3 ∨ R.degree b = 3) ∧
      (∀ a, ∃ b, R.Adj a b ∧ R.degree b = 3) ∧
      (∀ a x b y, R.Adj a x → R.Adj x b → R.Adj b y → R.Adj y a → a = b ∨ x = y) ∧
      (∀ S : Set {v : W // 3 < R.degree v}, S.Nonempty →
        ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : W,
          R.degree x = 3 ∧ R.Adj v.val x ∧ R.Adj w.val x} : Set _).ncard < 3) ∧
      ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ R := by
  let P (n : ℕ) := ∃ (X : Type) (H : SimpleGraph X) (_ : Fintype X) (_ : DecidableRel H.Adj),
      Fintype.card X = n ∧ 3 ≤ H.minDegree ∧ H.maxDegree ≤ G.maxDegree ∧
      ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H
  have init : P (Fintype.card V) := ⟨V,G,inferInstance,inferInstance,rfl,lo,le_rfl,none⟩
  have ex : ∃ n, P n := ⟨_,init⟩
  obtain ⟨W,H,fin,dec,size,lower,upper,empty⟩ := Nat.find_spec ex
  have bound := size.le.trans (Nat.find_min' ex init)
  let : Nonempty W := OMA.R_Erdos64_erdos_64_R1.nonempty_of_min_degree H lower
  obtain ⟨R,dr,sub,minR,indep⟩ := thin H lower
  have cap := (maxDegree_mono sub).trans upper
  have avoid : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ R := by
    rintro ⟨k,hk,hc⟩
    exact empty ⟨k,hk,hc.trans (IsContained.of_le sub)⟩
  have small (X : Type) (K : SimpleGraph X) [Fintype X] [DecidableRel K.Adj]
      (n : Fintype.card X < Fintype.card W) (l : 3 ≤ K.minDegree) (u : K.maxDegree ≤ R.maxDegree) :
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K := by
    by_contra fail
    have p : P (Fintype.card X) := ⟨X,K,inferInstance,inferInstance,rfl,l,u.trans cap,fail⟩
    exact (not_lt_of_ge (Nat.find_min' ex p)) (n.trans_eq size)
  have high : ∃ v, 3 < R.degree v := by
    by_contra! flat
    exact avoid (cubic W R inferInstance bound fun v =>
      le_antisymm (flat v) (minR.trans (R.minDegree_le_degree v)))
  have dom : ∀ a, ∃ b, R.Adj a b ∧ R.degree b = 3 := by
    intro a
    by_contra bad
    obtain ⟨X,K,f,d,n,l,u,inc⟩ := drop_vertex R minR a bad
    obtain ⟨k,hk,c⟩ := small X K n l u
    exact avoid ⟨k,hk,c.trans inc⟩
  have free : ∀ a x b y, R.Adj a x → R.Adj x b → R.Adj b y → R.Adj y a → a = b ∨ x = y := by
    intro a x b y p q r s
    by_contra! bad
    exact avoid ⟨2,le_rfl,copy_four R a x b y p q r s bad.1 bad.2⟩
  refine ⟨W,R,fin,dr,bound,cap,minR,high,indep,dom,free,?_,avoid⟩
  by_contra bad
  obtain ⟨third,X,K,f,d,n,l,u,lift⟩ := bounded_descent indep dom free bad
  have pos : 0 < Fintype.card W := Fintype.card_pos
  obtain ⟨k,hk,c⟩ := small X K (by omega) l u
  have m : 3 ≤ 2^k := (show 3 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  exact avoid ⟨k+1,by omega,by rw [pow_succ,mul_comm]; exact lift _ m c⟩

/-- Arbitrary bonuses at up to five different high vertices.
Each receives degree minus two neighbors, plus its bonus, with
all representatives distinct. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
      ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
        G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3) →
    (¬ cycleGraph 8 ⊑ G) →
    let I := {v : V // 3 < G.degree v}
    let F : I → Finset V := fun i => G.neighborFinset i.val
    (let L := univ.filter (fun x => G.degree x = 3)
     let z := #(L \ univ.biUnion F)
     let E := ∑ i : I, (G.degree i.val - 4)
     6 ≤ Fintype.card I → 2*Fintype.card I + E + 6 + 2*(z/2) ≤ L.card) →
    (∀ s : Finset I,
      let n := s.card
      let D := if n = 0 then 0 else if n = 1 then 2 else if n ≤ 3 then 3
        else if n ≤ 5 then 4 else 5
      let E := ∑ i ∈ s, (#(F i)-4)
      2*n + E + D ≤ #(s.biUnion F) ∧
        E + 2*D ≤ #((s.biUnion F).filter fun x => #(s.filter fun i => x ∈ F i) = 1)) →
    (∀ B : Finset I, B.card ≤ 5 →
      ∃ f : (Σ i, Fin (#(F i)-2 + if i ∈ B then 1 else 0)) → V,
        Injective f ∧ ∀ p, f p ∈ F p.1) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The shadow contains two triangles on five vertices sharing
one center. Precisely such five-sets obstruct the bonuses. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ S : Set {v : V // 3 < G.degree v}, S.Nonempty →
      ∃ v ∈ S, ({w | w ∈ S ∧ w ≠ v ∧ ∃ x : V,
        G.degree x = 3 ∧ G.Adj v.val x ∧ G.Adj w.val x} : Set _).ncard < 3) →
    (¬ cycleGraph 8 ⊑ G) →
    let I := {v : V // 3 < G.degree v}
    let F : I → Finset V := fun i => G.neighborFinset i.val
    (let L := univ.filter (fun x => G.degree x = 3)
     let z := #(L \ univ.biUnion F)
     let E := ∑ i : I, (G.degree i.val - 4)
     6 ≤ Fintype.card I → 2*Fintype.card I + E + 6 + 2*(z/2) ≤ L.card) →
    (∀ s : Finset I,
      let n := s.card
      let D := if n = 0 then 0 else if n = 1 then 2 else if n ≤ 3 then 3
        else if n ≤ 5 then 4 else 5
      let E := ∑ i ∈ s, (#(F i)-4)
      2*n + E + D ≤ #(s.biUnion F) ∧
        E + 2*D ≤ #((s.biUnion F).filter fun x => #(s.filter fun i => x ∈ F i) = 1)) →
    let A := fun i j : I => i ≠ j ∧ ∃ x, x ∈ F i ∧ x ∈ F j
    let obstruct := fun B : Finset I => B.card = 5 ∧ ∃ i ∈ B, ∀ j ∈ B, j ≠ i →
      A i j ∧ #((B.erase i).filter (A j)) = 1
    (∃ B, obstruct B) →
    (∀ B : Finset I, B.card ≤ 5 →
      ((∃ f : (Σ i, Fin (#(F i)-2 + if i ∈ B then 1 else 0)) → V,
        Injective f ∧ ∀ p, f p ∈ F p.1) ↔ ¬ obstruct B)) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R3.H2 := by
  intro regular exceptional V G fin dec minimum mixed indep dom no4 sparse
  by_cases h : cycleGraph 8 ⊑ G
  · obtain ⟨v,c,cy,len⟩ := (cycleGraph_isContained_iff (by decide : 2 < 8)).mp h
    exact ⟨3,v,c,by decide,cy,len⟩
  have density := global_bound indep dom no4 h minimum sparse
  obtain ⟨bounds,assign⟩ := mixed_structure indep dom no4 h sparse
  let I := {v : V // 3 < G.degree v}
  let F : I → Finset V := fun i => G.neighborFinset i.val
  let A := fun i j : I => i ≠ j ∧ ∃ x, x ∈ F i ∧ x ∈ F j
  let obstruct := fun B : Finset I => B.card = 5 ∧ ∃ i ∈ B, ∀ j ∈ B, j ≠ i →
    A i j ∧ #((B.erase i).filter (A j)) = 1
  by_cases bad : ∃ B, obstruct B
  · exact exceptional V G minimum mixed indep dom no4 sparse h density bounds bad assign
  · refine regular V G minimum mixed indep dom no4 sparse h density bounds ?_
    intro B size
    exact (assign B size).mpr (fun o => bad ⟨B,o⟩)

end OMA.R_Erdos64_erdos_64_R1_H2_R3_H2_R1
