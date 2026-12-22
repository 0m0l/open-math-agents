import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1

/-!
# A393029. A correlation criterion for the minimum-exponent-three step

Credit: @sturdy4days with Codex (gpt-6.3-astra). Apache-2.0.
Source: https://oeis.org/A393029, Alberto Zanoni.
Definitions by @JeremyDevs. The parent reduction is by @gwr0-0.
The append and integer root lemmas adapt @bjquinn's A393032 work in
https://github.com/lefttosolve2/open-math-agents/pull/274826
at ab65d937a0173c29326eda255e8fbeb27226682c.

A counterexample forces at least floor(3*t/8) missing fourth-power
prefixes that have a missing neighbor at a consecutive-cube spacing.
Only the smaller endpoint of each pair is counted. Isolated missing
prefixes may be arbitrarily numerous without contributing to the count.
The estimate in H2 remains open. Independent Lean replay of H1 at
https://github.com/sturdy4days/open-math-agents/tree/research/mixed-powers-20261212/research/min-cube
-/

namespace OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a393029

/-- Attaching a new term preserves the normalization when the first base
is one. The singleton case must be excluded before appending. -/
lemma extend {n b k : ℕ} {L : List (ℕ × ℕ)} (h : Rep n L) (hn : 1 < n)
    (hb : 0 < b) (hk : 1 < k) (ho : ∀ a ∈ L, a.1 < b ∧ k < a.2) :
    Rep (n + b^k) (L ++ [(b,k)]) := by
  obtain ⟨hne, hp, hpos, hs, _, hnorm⟩ := h
  refine ⟨by simp, List.pairwise_append.mpr ⟨hp, by simp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ho a ha
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpos a ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨hb, hk⟩
  · simp [hs]
  · intro x hx
    have he := congrArg List.length hx
    simp at he
    contradiction
  · intro x c M he
    cases L with
    | nil => contradiction
    | cons a L =>
      cases L with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        rw [he.1] at hs
        simp at hs
        omega
      | cons d L =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact hnorm x c L (by rw [he.1, he.2.1])

/-- A largest feasible translate, with no real-root estimates. -/
lemma floor_pow (n k : ℕ) (hk : 0 < k) :
    ∃ b : ℕ, b^k ≤ n ∧ n < (b+1)^k := by
  let P := fun b : ℕ => b^k ≤ n
  let b := Nat.findGreatest P n
  have hb : P b := Nat.findGreatest_spec (m := 0) (Nat.zero_le n)
    (by simp [P, Nat.zero_pow hk])
  refine ⟨b, hb, ?_⟩
  by_contra! h
  have hle := le_trans (Nat.le_pow hk) h
  exact Nat.findGreatest_is_greatest (P := P) (k := b+1) (by exact Nat.lt_succ_self b) hle h

/-- A single bounded certificate. The independent replay covers every
integer in this interval in 27 overlapping blocks. -/
def H1 : Prop :=
  ∀ m : ℕ, 234655 < m → m ≤ 1000000000 →
    ∃ L, Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2

/-- Count missing fourth-power prefixes which have another such hole
above them at the distance between two neighboring cubes. Both holes
must be in the middle of the scale. A missing prefix with no such
neighbor does not count. -/
def H2 : Prop :=
  ∀ t : ℕ, 1000 ≤ t →
    Set.ncard {r : ℕ | t^3 ≤ 4*r ∧ (¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2) ∧
      ∃ c : ℕ, t ≤ 2*c ∧ c < t ∧ 8*(r + 3*c*(c+1)+1) ≤ 7*t^3 ∧
        ¬ ∃ L, Rep (r + 3*c*(c+1)+1) L ∧ ∀ a ∈ L, 4 ≤ a.2} < 3*t/8

/-- At this scale a cube can always follow a represented remainder. -/
lemma attach {m b : ℕ} (hp : 1 < m - b^3) (hb : 0 < b) (hc : m ≤ b^4)
    (hh : ∃ L, Rep (m-b^3) L ∧ ∀ a ∈ L, 4 ≤ a.2) :
    ∃ L, Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2 := by
  obtain ⟨L,hL,hk⟩ := hh
  have base (a : ℕ × ℕ) (ha : a ∈ L) : a.1 < b ∧ 3 < a.2 := by
    have h := OMA.R_oeis_a393029_R1_H2_R1_H2_R1.pow_le_of_mem hL ha
    have h' := (Nat.pow_le_pow_right (hL.2.2.1 a ha).1 (hk a ha)).trans h
    have : 0 < b^3 := by positivity
    exact ⟨(Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (by omega),hk a ha⟩
  have he := extend (b := b) (k := 3) hL hp hb (by decide) base
  rw [Nat.sub_add_cancel (show b^3 ≤ m by omega)] at he
  refine ⟨_,he,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · have := hk a ha
    omega
  obtain rfl := List.mem_singleton.mp ha
  exact le_rfl

/-- All shifts with 0.51 t ≤ b ≤ 0.90 t leave a middle remainder.
The strict ordering of bases follows from the fourth-power bound. -/
lemma room {m t b : ℕ} (ht : 1000 ≤ t) (hm : t^3 ≤ m) (hM : m < (t+1)^3)
    (lo : 51*t ≤ 100*b) (hi : 10*b ≤ 9*t) :
    t^3 ≤ 4*(m-b^3) ∧ 8*(m-b^3) ≤ 7*t^3 ∧ 1 < m-b^3 ∧ m ≤ b^4 := by
  have low : 132651*t^3 ≤ 1000000*b^3 := by
    simpa only [mul_pow, show (51:ℕ)^3 = 132651 by decide,
      show (100:ℕ)^3 = 1000000 by decide] using Nat.pow_le_pow_left lo 3
  have high : 1000*b^3 ≤ 729*t^3 := by
    simpa only [mul_pow, show (10:ℕ)^3 = 1000 by decide,
      show (9:ℕ)^3 = 729 by decide] using Nat.pow_le_pow_left hi 3
  have close : 1000*m ≤ 1004*t^3 := by
    have h : 1000*(t+1) ≤ 1001*t := by omega
    linarith only [Nat.pow_le_pow_left h 3, hM, Nat.zero_le (t^3)]
  have big : 1000^3 ≤ t^3 := Nat.pow_le_pow_left ht 3
  have h : 500 * b^3 ≤ b^4 := by
    rw [show b^4 = b*b^3 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Failure at m forces a long run of consecutive cubes whose
remainders are all missing. Count only lower endpoints of adjacent
pairs. The possible overlaps among other pairs do not enter. -/
lemma paired_obstruction (m t : ℕ) (ht : 1000 ≤ t) (hm : t^3 ≤ m) (hM : m < (t+1)^3)
    (bad : ¬ ∃ L, Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2) :
    3*t/8 ≤ Set.ncard {r : ℕ | t^3 ≤ 4*r ∧ (¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2) ∧
      ∃ c : ℕ, t ≤ 2*c ∧ c < t ∧ 8*(r + 3*c*(c+1)+1) ≤ 7*t^3 ∧
        ¬ ∃ L, Rep (r + 3*c*(c+1)+1) L ∧ ∀ a ∈ L, 4 ≤ a.2} := by
  let E := {r : ℕ | t^3 ≤ 4*r ∧ (¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2) ∧
    ∃ c : ℕ, t ≤ 2*c ∧ c < t ∧ 8*(r + 3*c*(c+1)+1) ≤ 7*t^3 ∧
      ¬ ∃ L, Rep (r + 3*c*(c+1)+1) L ∧ ∀ a ∈ L, 4 ≤ a.2}
  have he : E.Finite := (Set.finite_Iic (t^3)).subset (by
    intro r hr
    change r ≤ t^3
    obtain ⟨_,_,c,_,_,hu,_⟩ := hr
    omega)
  let b := fun i : Fin (3*t/8) => 13*t/25 + i.val
  let f := fun i : Fin (3*t/8) => m - (b i+1)^3
  have bounds (i : Fin (3*t/8)) : 51*t ≤ 100*b i ∧ 10*(b i+1) ≤ 9*t := by
    unfold b
    omega
  have ranges (i : Fin (3*t/8)) := room (b := b i+1) ht hm hM
    (by have := bounds i; omega) (bounds i).2
  have hf : Function.Injective f := by
    intro i j h
    have hi := (ranges i).2.2.1
    have hj := (ranges j).2.2.1
    unfold f at h
    have hp : (b i+1)^3 = (b j+1)^3 := by omega
    have eq := Nat.pow_left_injective (by decide : 3 ≠ 0) hp
    unfold b at eq
    exact Fin.ext (by omega)
  have hs : Set.range f ⊆ E := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨hl,hu⟩ := bounds i
    obtain ⟨h1,_,h3,h4⟩ := ranges i
    obtain ⟨_,h2,h5,h6⟩ := room (b := b i) ht hm hM hl (by omega)
    have eq : f i + 3*b i*(b i+1)+1 = m - (b i)^3 := by
      have hd : (b i+1)^3 = (b i)^3 + 3*b i*(b i+1)+1 := by ring
      unfold f
      omega
    refine ⟨h1, fun h => bad (attach h3 (by omega) h4 h),
      b i, by omega, by omega, ?_, ?_⟩
    · rw [eq]
      exact h2
    · rw [eq]
      exact fun h => bad (attach h5 (by omega) h6 h)
  have h := Set.ncard_le_ncard hs he
  rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a393029_R1_H2_R1_H2_R1.H1 := by
  intro base pairs m hm
  by_cases hs : m ≤ 1000000000
  · exact base m hm hs
  obtain ⟨t,hl,hu⟩ := floor_pow m 3 (by decide)
  have ht : 1000 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1 ≤ 1000 by omega) 3
    omega
  by_contra bad
  exact (Nat.not_le_of_gt (pairs t ht)) (paired_obstruction m t ht hl hu bad)

end OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1
