import OMAStatements.S_oeis_a257911

/-!
# Kimberling's algorithm via the order of visits

Credit: @mariebks. The separation into values and jumps is also discussed
in note #1811415 and PR #162723. This argument proves both value assertions
unconditionally, including a deadline of 8m+8 for the first visit to m.
The only remaining questions concern the order of visits around rises.

Discard the initial jump and the first actual step. If m is still missing,
each new landing above m witnesses an already used difference m-x, where
x is the previous position. These differences are distinct. At most two
of them were among the discarded jumps. For the next n steps sum the
nonnegative quantities 2n+2 minus the jump. Telescoping bounds this sum
from above. The distinct positive positions witnessing forbidden choices
give a quadratic lower bound, forcing a visit by the stated deadline.

Finally, if a future value lies below the landing of a rise, then the
difference to that future value has already been used. The two hypotheses
concern only the order of the values. No prescribed jump size is assumed.
-/

namespace OMA.R_oeis_a257911_R2
open OMA.S_oeis_a257911
open Finset
variable (s : ℕ) (d : ℤ)

lemma delta (i : ℕ) : ((state s d (i+1)).2.getD 0 0) = (((state s d (i+1)).1.getD 0 0) : ℤ) - ((state s d i).1.getD 0 0) := rfl

lemma history (i : ℕ) :
    (state s d i).1 = ((List.range (i+1)).map ((fun i => ((state s d i).1.getD 0 0)))).reverse ∧
    (state s d i).2 = ((List.range (i+1)).map ((fun i => ((state s d i).2.getD 0 0)))).reverse := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [List.range_succ]
    simp only [List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, ← ih.1, ← ih.2]
    exact ⟨rfl,rfl⟩

lemma index_val (i : ℕ) : aSeq s d (i+1) = ((state s d i).1.getD 0 0) := by
  unfold aSeq
  rw [(history s d (i+1)).1, List.reverse_reverse]
  have h : i < (List.range (i+1+1)).length := by rw [List.length_range]; omega
  simp [List.getD, List.getElem?_eq_getElem h]

lemma index_jump (i : ℕ) : dSeq s d (i+1) = ((state s d i).2.getD 0 0) := by
  unfold dSeq
  rw [(history s d (i+1)).2, List.reverse_reverse]
  have h : i < (List.range (i+1+1)).length := by rw [List.length_range]; omega
  simp [List.getD, List.getElem?_eq_getElem h]

lemma admissible (i m : ℕ) : (1 ≤ m ∧ m ∉ (state s d i).1 ∧
      ((m : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2) ↔
    1 ≤ m ∧ (∀ j ≤ i, ((state s d j).1.getD 0 0) ≠ m) ∧
    (∀ j ≤ i, ((state s d j).2.getD 0 0) ≠ (m : ℤ) - ((state s d i).1.getD 0 0)) := by
  simp only [(history s d i).1, (history s d i).2,
    List.mem_reverse, List.mem_map, List.mem_range, Nat.lt_succ_iff, not_exists, not_and,
    ne_eq]

lemma small_candidate (i : ℕ) : ∃ m ≤ 2*i+3, (1 ≤ m ∧ m ∉ (state s d i).1 ∧
      ((m : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2) := by
  let V := (range (i+1)).image ((fun i => ((state s d i).1.getD 0 0)))
  let D := (range (i+1)).image fun j => (((state s d j).2.getD 0 0) + ((state s d i).1.getD 0 0)).toNat
  have hv : V.card ≤ i+1 := card_image_le.trans (card_range _).le
  have hd : D.card ≤ i+1 := card_image_le.trans (card_range _).le
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (V ∪ D).card < (Icc 1 (2*i+3)).card by
        rw [Nat.card_Icc]
        have := card_union_le V D
        omega)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  refine ⟨m,hu,(admissible s d i m).mpr ⟨hl,?_,?_⟩⟩
  · intro j hj he
    exact hn (mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩))
  · intro j hj he
    exact hn (mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),
      show (((state s d j).2.getD 0 0) + ((state s d i).1.getD 0 0)).toNat = m by omega⟩))

lemma choose_le {i m : ℕ} (h : (1 ≤ m ∧ m ∉ (state s d i).1 ∧
      ((m : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2)) : ((state s d (i+1)).1.getD 0 0) ≤ m :=
  Nat.sInf_le (s := {v | (1 ≤ v ∧ v ∉ (state s d i).1 ∧
      ((v : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2)}) h

lemma spec (i : ℕ) :
    1 ≤ ((state s d (i+1)).1.getD 0 0) ∧ (∀ j ≤ i, ((state s d j).1.getD 0 0) ≠ ((state s d (i+1)).1.getD 0 0)) ∧
    (∀ j ≤ i, ((state s d j).2.getD 0 0) ≠ ((state s d (i+1)).2.getD 0 0)) := by
  obtain ⟨m,_,hm⟩ := small_candidate s d i
  rw [delta, ← admissible]
  exact Nat.sInf_mem (s := {v | (1 ≤ v ∧ v ∉ (state s d i).1 ∧
      ((v : ℤ) - ((state s d i).1.getD 0 0)) ∉ (state s d i).2)}) ⟨m,hm⟩

theorem upper (i : ℕ) : ((state s d (i+1)).1.getD 0 0) ≤ 2*i + 3 := by
  obtain ⟨m,hu,hm⟩ := small_candidate s d i
  exact (choose_le s d hm).trans hu

lemma val_inj : Function.Injective ((fun i => ((state s d i).1.getD 0 0))) := by
  suffices h : ∀ i j, i < j → ((state s d i).1.getD 0 0) ≠ ((state s d j).1.getD 0 0) by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hji => h _ _ hji he.symm)
      (le_of_not_gt fun hij => h _ _ hij he)
  rintro i (_|j) hij
  · omega
  exact (spec s d j).2.1 i (by omega)

lemma jump_inj : Function.Injective ((fun i => ((state s d i).2.getD 0 0))) := by
  suffices h : ∀ i j, i < j → ((state s d i).2.getD 0 0) ≠ ((state s d j).2.getD 0 0) by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hji => h _ _ hji he.symm)
      (le_of_not_gt fun hij => h _ _ hij he)
  rintro i (_|j) hij
  · omega
  exact (spec s d j).2.2 i (by omega)

lemma triangle (S : Finset ℕ) (h : ∀ x ∈ S, 1 ≤ x) :
    (S.card : ℤ) * (S.card + 1 : ℤ) ≤ 2 * ∑ x ∈ S, (x : ℤ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => lt_irrefl a (ha _ h)
    have hp := h a (mem_insert_self _ _)
    have mid : ∀ x ∈ S, 1 ≤ x := fun x hx => h x (mem_insert_of_mem hx)
    have sub : S ⊆ Ico 1 a := fun x hx => mem_Ico.mpr ⟨mid x hx, ha x hx⟩
    have hc := card_le_card sub
    rw [Nat.card_Ico] at hc
    have hle : (S.card : ℤ) + 1 ≤ (a : ℤ) := by omega
    rw [sum_insert hn, card_insert_of_notMem hn]
    push_cast
    nlinarith [ih mid]

lemma blocked_pos (m n : ℕ) : ∀ x ∈ (((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))), 1 ≤ x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  exact (spec s d i).1

/-- All but at most m+1 of the previous positions give distinct blocked jumps.
There are at most m-1 landings below m and two exceptional initial differences. -/
lemma many_blocked {m n : ℕ} (hm : 1 ≤ m)
    (miss : ∀ i ≤ n+1, ((state s d i).1.getD 0 0) ≠ m) : n ≤ ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))).card + (m+1) := by
  let A := (range n).image fun i => ((state s d (i+1)).1.getD 0 0)
  let L := (range n).filter fun i => ((state s d (i+2)).1.getD 0 0) < m
  let E : Finset ℕ := {((m : ℤ) - ((state s d 0).2.getD 0 0)).toNat, ((m : ℤ) - ((state s d 1).2.getD 0 0)).toNat}
  have hA : A.card = n := by
    unfold A
    rw [card_image_of_injective, card_range]
    intro i j he
    exact Nat.succ.inj (val_inj s d he)
  have hL : L.card ≤ m-1 := by
    have hh : (L.image fun i => ((state s d (i+2)).1.getD 0 0)) ⊆ Ico 1 m := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_Ico.mpr ⟨(spec s d (i+1)).1,(mem_filter.mp hi).2⟩
    have hi : Function.Injective (fun i => ((state s d (i+2)).1.getD 0 0)) := by
      intro i j he
      exact Nat.add_right_cancel (val_inj s d he)
    simpa only [card_image_of_injective _ hi, Nat.card_Ico] using card_le_card hh
  have hE : E.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  let B := L.image fun i => ((state s d (i+1)).1.getD 0 0)
  have hB : B.card ≤ m-1 := card_image_le.trans hL
  have sub : A ⊆ ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))) ∪ B) ∪ E := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hin := mem_range.mp hi
    by_cases hl : ((state s d (i+2)).1.getD 0 0) < m
    · exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hl⟩,rfl⟩))
    have no : ¬ (1 ≤ m ∧ m ∉ (state s d (i+1)).1 ∧
      ((m : ℤ) - ((state s d (i+1)).1.getD 0 0)) ∉ (state s d (i+1)).2) := by
      intro he
      have : ((state s d (i+2)).1.getD 0 0) ≤ m := choose_le s d he
      exact miss (i+2) (by omega) (by omega)
    have prev : ∃ j ≤ i+1, ((state s d j).2.getD 0 0) = (m : ℤ) - ((state s d (i+1)).1.getD 0 0) := by
      by_contra h
      exact no ((admissible _ _ _ _).mpr ⟨hm,fun j hj => miss j (by omega),
        fun j hj he => h ⟨j,hj,he⟩⟩)
    obtain ⟨j,hj,he⟩ := prev
    rcases j with _|(_|j)
    · exact mem_union_right _ (mem_insert.mpr (Or.inl (by omega)))
    · change ((state s d 1).2.getD 0 0) = (m : ℤ) - ((state s d (i+1)).1.getD 0 0) at he
      exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega))))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_image.mpr ⟨i,hi,rfl⟩, mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩⟩))
  have h₁ := card_le_card sub
  have h₂ := card_union_le ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))) ∪ B) E
  have h₃ := card_union_le ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))) B
  omega

lemma move_le {n : ℕ} {z : ℤ} (h : z ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0))) : z ≤ 2*n+2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hx : ((state s d (i+2)).1.getD 0 0) ≤ 2*(i+1)+3 := upper s d (i+1)
  have ht := mem_range.mp hi
  have := (spec s d i).1
  rw [show ((state s d (i+2)).2.getD 0 0) = (((state s d (i+2)).1.getD 0 0) : ℤ) - ((state s d (i+1)).1.getD 0 0) from delta s d (i+1)]
  omega

lemma telescoping (n : ℕ) (K : ℤ) :
    (∑ z ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)), (K-z)) = n*K + ((state s d 1).1.getD 0 0) - ((state s d (n+1)).1.getD 0 0) := by
  have hi : Function.Injective (fun i => ((state s d (i+2)).2.getD 0 0)) := by
    intro i j he
    exact Nat.add_right_cancel (jump_inj s d he)
  rw [sum_image hi.injOn]
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih, show ((state s d (i+2)).2.getD 0 0) = (((state s d (i+2)).1.getD 0 0) : ℤ) - ((state s d (i+1)).1.getD 0 0)
      from delta s d (i+1)]
    push_cast
    ring

/-- A displacement missing from the choices of the algorithm must already
have been spent. Sum the unused headroom of these distinct displacements. -/
lemma budget (m n : ℕ) :
    let t : ℤ := ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))).card
    let B : ℤ := 2*n+2
    2*t*(B-m)+t*(t+1) ≤ 2*(n*B+2) := by
  let B : ℤ := 2*n+2
  let S := (((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))
  let f := fun x : ℕ => (m : ℤ) - x
  have hi : Function.Injective f := by
    intro x y h
    unfold f at h
    omega
  have sub : S.image f ⊆ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun z => B-z) sub
    (fun _ hz _ => sub_nonneg.mpr (move_le s d hz))
  rw [sum_image hi.injOn, telescoping] at hs
  have hz : (∑ x ∈ S, (B - f x)) = S.card * (B - m) + ∑ x ∈ S, (x : ℤ) := by
    simp_rw [show ∀ x : ℕ, B - f x = (B - m) + x from fun x => by unfold f; ring]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [hz] at hs
  have h₁ : (((state s d 1).1.getD 0 0) : ℤ) ≤ 3 := by exact_mod_cast upper s d 0
  have h₂ : (1 : ℤ) ≤ ((state s d (n+1)).1.getD 0 0) := by exact_mod_cast (spec s d n).1
  have ht := triangle S (blocked_pos s d m n)
  change 2*(S.card : ℤ)*(B-m)+(S.card : ℤ)*(S.card+1 : ℤ) ≤ 2*(n*B+2)
  linarith

/-- A uniform deadline, independent of both initial values. -/
theorem hit (m : ℕ) (hm : 1 ≤ m) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 8*m+8 ∧ aSeq s d i = m := by
  by_contra h
  let n := 8*m+6
  have miss : ∀ i ≤ n+1, ((state s d i).1.getD 0 0) ≠ m := by
    intro i hi he
    exact h ⟨i+1, by omega, by unfold n at hi; omega, (index_val s d i).trans he⟩
  have ht := many_blocked s d hm miss
  let t : ℤ := ((((range n).image fun i => ((state s d (i+1)).1.getD 0 0)).filter
      fun x : ℕ => (m : ℤ) - x ∈ ((range n).image fun i => ((state s d (i+2)).2.getD 0 0)))).card
  have hl : 7*(m : ℤ)+5 ≤ t := by unfold t; unfold n at *; omega
  have ha : 1 ≤ (m : ℤ) := by omega
  have hn : (n : ℤ) = 8*m+6 := by unfold n; push_cast; rfl
  have hh := budget s d m n
  change 2*t*(2*(n : ℤ)+2-m) + t*(t+1) ≤ 2*((n : ℤ)*(2*n+2)+2) at hh
  rw [hn] at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ t + 37*m + 34 by omega)]

/-- The two value-permutation claims hold without any additional hypotheses. -/
theorem values :
    (s = 0 → Set.BijOn (aSeq s d) {i : ℕ | 1 ≤ i} Set.univ) ∧
    (0 < s → Set.BijOn (aSeq s d) {i : ℕ | 1 ≤ i} {x : ℕ | 1 ≤ x}) := by
  have hi : Set.InjOn (aSeq s d) {i : ℕ | 1 ≤ i} := by
    rintro (_|i) hi (_|j) hj he <;> simp only [Set.mem_ofPred_eq] at hi hj
    all_goals try omega
    rw [index_val, index_val] at he
    exact congrArg Nat.succ (val_inj s d he)
  have hs : Set.SurjOn (aSeq s d) {i : ℕ | 1 ≤ i} {x : ℕ | 1 ≤ x} := by
    intro x hx
    obtain ⟨i,hl,_,he⟩ := hit s d x hx
    exact ⟨i,hl,he⟩
  have h0 : aSeq s d 1 = s := (index_val s d 0).trans rfl
  constructor
  · intro h
    refine ⟨fun _ _ => Set.mem_univ _,hi,?_⟩
    rintro (_|x) _
    · exact ⟨1,show 1 ≤ (1 : ℕ) from le_rfl,h0.trans h⟩
    · exact hs (Nat.succ_pos x)
  · intro h
    refine ⟨?_,hi,hs⟩
    rintro (_|(_|i)) hx
    · exact False.elim (Nat.not_succ_le_zero _ hx)
    · change 1 ≤ aSeq s d 1
      rwa [h0]
    · change 1 ≤ aSeq s d (i+2)
      rw [index_val]
      exact (spec s d i).1

/-- Once a jump has been used it cannot recur. In particular all sufficiently
late upward jumps have size greater than any prescribed bound. -/
lemma large_rises (k : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, 0 < ((state s d i).2.getD 0 0) → (k : ℤ) < ((state s d i).2.getD 0 0) := by
  induction k with
  | zero => exact ⟨0,fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ i, ((state s d i).2.getD 0 0) = (k : ℤ)+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨N+j+1,?_⟩
      intro i hi hp
      have := hN i (by omega) hp
      have hn : ((state s d i).2.getD 0 0) ≠ ((state s d j).2.getD 0 0) :=
        fun he => (show i ≠ j by omega) (jump_inj s d he)
      omega
    · refine ⟨N,?_⟩
      intro i hi hp
      have := hN i hi hp
      have hn : ((state s d i).2.getD 0 0) ≠ (k : ℤ)+1 := fun he => h ⟨i,he⟩
      omega

/-- If a later value lies below the landing of a jump, the displacement
to that value was already forbidden at the start of that jump. -/
lemma crossed {i j : ℕ} (hij : i < j) (h : ((state s d j).1.getD 0 0) < ((state s d (i+1)).1.getD 0 0)) :
    ∃ r ≤ i, ((state s d r).2.getD 0 0) = (((state s d j).1.getD 0 0) : ℤ) - ((state s d i).1.getD 0 0) := by
  by_contra hn
  have hp : 1 ≤ ((state s d j).1.getD 0 0) := by
    cases j with
    | zero => omega
    | succ j => exact (spec s d j).1
  apply (not_le_of_gt h)
  apply choose_le s d
  refine (admissible _ _ _ _).mpr ⟨hp,?_,?_⟩
  · intro r hr he
    have := val_inj s d he
    omega
  · exact fun r hr he => hn ⟨r,hr,he⟩

/-- Arbitrarily late rises beginning at a value x whose translate x+k
is still to come. The rise need not have any specified size. -/
def H1 : Prop :=
  ∀ (s : ℕ) (d : ℤ), 0 ≤ d → ∀ k : ℕ, 0 < k → ∀ N : ℕ,
    ∃ i j : ℕ, N ≤ i ∧ i < j ∧ aSeq s d (i+1) < aSeq s d (i+2) ∧
      aSeq s d (j+1) = aSeq s d (i+1) + k

/-- A rise beginning at x whose lower translate x-k is still to come. -/
def H2 : Prop :=
  ∀ (s : ℕ) (d : ℤ), 0 ≤ d → ∀ k : ℕ, 0 < k →
    ∃ i j : ℕ, i < j ∧ aSeq s d (i+1) < aSeq s d (i+2) ∧
      aSeq s d (j+1) + k = aSeq s d (i+1)

lemma all_nonzero (h₁ : H1) (h₂ : H2) (hd : 0 ≤ d) (z : ℤ) (hz : z ≠ 0) :
    ∃ r, ((state s d r).2.getD 0 0) = z := by
  by_cases h : 0 < z
  · obtain ⟨N,hN⟩ := large_rises s d z.toNat
    obtain ⟨i,j,hi,hij,hr,he⟩ := h₁ s d hd z.toNat (by omega) N
    rw [index_val, index_val] at hr he
    have hΔ := delta s d i
    have := hN (i+1) (by omega) (by omega)
    obtain ⟨r,_,heq⟩ := crossed s d hij (by omega)
    exact ⟨r,by omega⟩
  · obtain ⟨i,j,hij,hr,he⟩ := h₂ s d hd (-z).toNat (by omega)
    rw [index_val, index_val] at hr he
    obtain ⟨r,_,heq⟩ := crossed s d hij (by omega)
    exact ⟨r,by omega⟩

theorem differences (h₁ : H1) (h₂ : H2) :
    (d = 0 → Set.BijOn (dSeq s d) {i : ℕ | 1 ≤ i} Set.univ) ∧
    (0 < d → Set.BijOn (dSeq s d) {i : ℕ | 1 ≤ i} {z : ℤ | z ≠ 0}) := by
  have hi : Set.InjOn (dSeq s d) {i : ℕ | 1 ≤ i} := by
    rintro (_|i) hi (_|j) hj he <;> simp only [Set.mem_ofPred_eq] at hi hj
    all_goals try omega
    rw [index_jump, index_jump] at he
    exact congrArg Nat.succ (jump_inj s d he)
  have hs (hd : 0 ≤ d) : Set.SurjOn (dSeq s d) {i : ℕ | 1 ≤ i} {z : ℤ | z ≠ 0} := by
    intro z hz
    obtain ⟨i,he⟩ := all_nonzero s d h₁ h₂ hd z hz
    exact ⟨i+1,Nat.succ_pos i,(index_jump s d i).trans he⟩
  have h0 : dSeq s d 1 = d := (index_jump s d 0).trans rfl
  constructor
  · intro h
    refine ⟨fun _ _ => Set.mem_univ _,hi,?_⟩
    intro z _
    by_cases hz : z = 0
    · exact ⟨1,show 1 ≤ (1 : ℕ) from le_rfl,by rw [h0,h,hz]⟩
    · exact hs h.ge hz
  · intro h
    refine ⟨?_,hi,hs h.le⟩
    rintro (_|(_|i)) hx
    · exact False.elim (Nat.not_succ_le_zero _ hx)
    · change dSeq s d 1 ≠ 0
      rw [h0]
      exact ne_of_gt h
    · change dSeq s d (i+2) ≠ 0
      rw [index_jump, delta]
      have := (spec s d i).2.1 i le_rfl
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257911.main := by
  intro h₁ h₂

  exact ⟨(values 2 2).2 (by decide),
    fun a b => ⟨(values a b).1,(values a b).2,(differences a b h₁ h₂).1,
      (differences a b h₁ h₂).2⟩⟩

end OMA.R_oeis_a257911_R2
