import FormalConjectures.OEIS.«96535»

-- Credit: @Amaya12138
/-!
# Recurrence via the distribution of carry overshoots in A096535

At step n + 2 a carry of excess j means that the two inputs sum to n + 2 + j.
The first hypothesis asks for just one bounded subsequence, with no specified
value. At the least recurrent bound, the two inputs eventually cannot give
that value without a carry. This supplies a recurrent excess.

The second hypothesis concerns relative frequencies only. For each pair of
neighboring excesses, their counts, smoothed by adding one, are comparable
along some cofinal sequence of cutoffs. Neither a limiting frequency nor
a growth rate is specified. This would hold even for two finite counts.

The comparison is a sufficient condition, not claimed to be necessary.
Both dynamical hypotheses are open.
-/

namespace OMA.R_OeisA96535_conjecture_R2
open OeisA96535

def H1 : Prop := ∃ B : Nat, ∀ N : Nat, ∃ i : Nat, N < i ∧ a i ≤ B

def H2 : Prop :=
  ∀ j : Nat, ∃ C : Nat, ∀ L : Nat, ∃ m : Nat, L ≤ m ∧
    let c := fun k : Nat => (List.range m).countP
      (fun i => decide (a (i + 1) + a i = i + 2 + k)) + 1
    c j ≤ C * c (j + 1) ∧ c (j + 1) ≤ C * c j

theorem input_bound (i : Nat) : a i < i + 2 := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      rw [a]
      exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)

theorem pair_positive (i : Nat) : 0 < a (i + 1) + a i := by
  induction i with
  | zero => decide
  | succ i ih =>
    change 0 < a (i + 2) + a (i + 1)
    by_cases h : a (i + 1) = 0
    · rw [a, h, Nat.zero_add, Nat.mod_eq_of_lt (input_bound i)]
      omega
    · omega

theorem recurrent_excess (B : Nat) (h : ∀ N : Nat, ∃ i : Nat, N < i ∧ a i ≤ B) :
    ∃ k : Nat, ∀ N : Nat, ∃ n : Nat, N < n ∧ a (n + 1) + a n = n + 2 + k := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases hs : ∃ b : Nat, b < B ∧ ∀ N : Nat, ∃ i : Nat, N < i ∧ a i ≤ b
    · obtain ⟨b, hb, hf⟩ := hs
      exact ih b hb hf
    have late : ∃ M : Nat, ∀ i : Nat, M < i → B ≤ a i := by
      apply Classical.byContradiction
      intro hn
      apply hs
      have hpos : 0 < B := by
        by_cases h0 : B = 0
        · exact False.elim (hn ⟨0, fun i _ => by omega⟩)
        · omega
      refine ⟨B - 1, by omega, ?_⟩
      intro N
      apply Classical.byContradiction
      intro hbad
      exact hn ⟨N, fun i hi => by
        have hne : ¬ a i ≤ B - 1 := fun he => hbad ⟨i, hi, he⟩
        omega⟩
    obtain ⟨M, hm⟩ := late
    refine ⟨B, ?_⟩
    intro N
    obtain ⟨i, hi, hi'⟩ := h (N + M + 2)
    let n := i - 2
    have hn : n + 2 = i := by dsimp [n]; omega
    have hval : a (n + 2) = B := by rw [hn]; have := hm i (by omega); omega
    have hsum : B < a (n + 1) + a n := by
      have := hm n (by omega)
      have := hm (n + 1) (by omega)
      have := pair_positive n
      omega
    have hu : a (n + 1) + a n < n + 2 + (n + 2) := by
      have := input_bound n
      have := input_bound (n + 1)
      omega
    rw [a] at hval
    refine ⟨n, by omega, ?_⟩
    rcases Nat.lt_or_ge (a (n + 1) + a n) (n + 2) with ht | ht
    · rw [Nat.mod_eq_of_lt ht] at hval
      omega
    · rw [Nat.mod_eq_sub_mod ht, Nat.mod_eq_of_lt (by omega)] at hval
      omega

theorem count_mono (p : Nat → Bool) {n m : Nat} (h : n ≤ m) :
    (List.range n).countP p ≤ (List.range m).countP p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.add_succ n d, List.range_succ, List.countP_append]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem transfer (p q : Nat → Bool) (C : Nat)
    (h : ∀ L : Nat, ∃ m : Nat, L ≤ m ∧
      (List.range m).countP p + 1 ≤ C * ((List.range m).countP q + 1))
    (hp : ∀ N : Nat, ∃ i : Nat, N < i ∧ p i = true) :
    ∀ N : Nat, ∃ i : Nat, N < i ∧ q i = true := by
  have many : ∀ r : Nat, ∃ n : Nat, r ≤ (List.range n).countP p := by
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ r ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi, hit⟩ := hp n
      have := count_mono p (Nat.le_of_lt hi)
      refine ⟨i + 1, ?_⟩
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, if_pos hit]
      omega
  intro N
  apply Classical.byContradiction
  intro hbad
  have flat : ∀ m : Nat, N + 1 ≤ m →
      (List.range m).countP q = (List.range (N + 1)).countP q := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => rfl
    | succ d ih =>
      have miss : ¬ q (N + 1 + d) = true := fun he => hbad ⟨_, by omega, he⟩
      rw [Nat.add_succ (N + 1) d, List.range_succ, List.countP_append, List.countP_cons,
        List.countP_nil, if_neg miss, Nat.add_zero, Nat.add_zero, ih]
  obtain ⟨n, hn⟩ := many (C * ((List.range (N + 1)).countP q + 1))
  obtain ⟨m, hm, he⟩ := h (n + N + 1)
  rw [flat m (by omega)] at he
  have := count_mono p (show n ≤ m by omega)
  omega

theorem main : H1 → H2 → type_of% @OeisA96535.conjecture := by
  intro h1 h2
  let p := fun k i : Nat => decide (a (i + 1) + a i = i + 2 + k)
  let frequent := fun k : Nat => ∀ N : Nat, ∃ i : Nat, N < i ∧ p k i = true
  have adjacent (j : Nat) : frequent j ↔ frequent (j + 1) := by
    obtain ⟨C, hc⟩ := h2 j
    constructor
    · apply transfer (p j) (p (j + 1)) C
      intro L
      obtain ⟨m, hm, hh⟩ := hc L
      exact ⟨m, hm, hh.1⟩
    · apply transfer (p (j + 1)) (p j) C
      intro L
      obtain ⟨m, hm, hh⟩ := hc L
      exact ⟨m, hm, hh.2⟩
  have along (k : Nat) : frequent 0 ↔ frequent k := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact ih.trans (adjacent k)
  obtain ⟨B, hb⟩ := h1
  obtain ⟨j, hj⟩ := recurrent_excess B hb
  have seed : frequent j := by
    intro N
    obtain ⟨i, hi, he⟩ := hj N
    exact ⟨i, hi, decide_eq_true he⟩
  intro k N
  obtain ⟨i, hi, he⟩ := (along k).mp ((along j).mpr seed) (N + k)
  have hs : a (i + 1) + a i = i + 2 + k := of_decide_eq_true he
  refine ⟨i + 2, by omega, ?_⟩
  rw [a, hs, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

end OMA.R_OeisA96535_conjecture_R2
