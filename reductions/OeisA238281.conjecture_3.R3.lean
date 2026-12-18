import FormalConjectures.OEIS.«238281»

-- Credit: @zianyan233

/-!
Two different one-dimensional tests for the block counts. Write x and y
for successive changes of the counts. For a positive rational r, the
projection test is the single equation y = r*x. Count its hits separately
for each distinct slope, with numerator and denominator bounded in height.
The second test records just the signs: how often is the word of three
counts strictly increasing or strictly decreasing?

Away from the origin a projection hit uses a strictly monotone window,
and that window can be charged only once, even if the same fraction has
several representations. At the origin all directions hit. Thus sufficiently
many projected hits and an upper bound on strict monotonicity force an origin.
A strictly increasing arithmetic sequence meets the first estimate without a
constant triple; an alternating two-value sequence meets the second without
one. The first estimate concerns scalar linear forms, the second only order.
There is no need to bound the largest jump, or to lift a modular witness.
-/

namespace OMA.R_OeisA238281_conjecture_3_R3

open scoped BigOperators

/-- Mean incidence lower bound, summed over distinct rational slopes. -/
def H1 : Prop := ∀ n : ℕ, 4 < n →
  let K := Finset.Ico 1 (Nat.nth Nat.Prime (n - 1))
  let A := Finset.Icc 1 (max 6 (Nat.sqrt (n - 1) + 1))
  let S := (A ×ˢ A).image (fun p => (p.1 : ℚ) / (p.2 : ℚ))
  let b (k : ℕ) := Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)
  let d (k : ℕ) := (b (k + 1) : ℚ) - (b k : ℚ)
  K.card ≤ 2 * ∑ r ∈ S, (K.filter (fun k => d (k + 1) = r * d k)).card

/-- Fewer than half of the windows have two changes with the same strict sign. -/
def H2 : Prop := ∀ n : ℕ, 4 < n →
  let K := Finset.Ico 1 (Nat.nth Nat.Prime (n - 1))
  let b (k : ℕ) := Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)
  let d (k : ℕ) := (b (k + 1) : ℚ) - (b k : ℚ)
  2 * (K.filter (fun k => 0 < d k * d (k + 1))).card < K.card

/-- The full incidence budget: a strict same-sign window can pay at most
one unit, an origin can pay the size of the slope set, and no other window
pays anything. All counts here are nonnegative integers. -/
lemma incidence_budget (K : Finset ℕ) (S : Finset ℚ) (x y : ℕ → ℚ)
    (hs : ∀ r ∈ S, 0 < r) :
    (∑ r ∈ S, (K.filter (fun k => y k = r * x k)).card) ≤
      (K.filter (fun k => 0 < x k * y k)).card +
        S.card * (K.filter (fun k => x k = 0 ∧ y k = 0)).card := by
  classical
  have swap : (∑ r ∈ S, (K.filter (fun k => y k = r * x k)).card) =
      ∑ k ∈ K, (S.filter (fun r => y k = r * x k)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [swap, Finset.card_filter (fun k => 0 < x k * y k),
    Finset.card_filter (fun k => x k = 0 ∧ y k = 0), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases ho : x k = 0 ∧ y k = 0
  · simp [ho.1, ho.2]
  rw [if_neg ho, mul_zero, add_zero]
  by_cases hpos : 0 < x k * y k
  · rw [if_pos hpos]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    have hx : x k ≠ 0 := by
      intro hz
      simp [hz] at hpos
    exact mul_right_cancel₀ hx (ea.symm.trans eb)
  · rw [if_neg hpos]
    have hempty : S.filter (fun r => y k = r * x k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hrS, e⟩ := Finset.mem_filter.mp hr
      have hx : x k ≠ 0 := by
        intro hz
        exact ho ⟨hz, by simpa [hz] using e⟩
      apply hpos
      calc
        0 < r * (x k) ^ 2 := mul_pos (hs r hrS) (sq_pos_of_ne_zero hx)
        _ = x k * y k := by rw [e]; ring
    simp [hempty]

theorem main : H1 → H2 → type_of% @OeisA238281.conjecture_3 := by
  intro hi hm n hn
  let K := Finset.Ico 1 (Nat.nth Nat.Prime (n - 1))
  let A := Finset.Icc 1 (max 6 (Nat.sqrt (n - 1) + 1))
  let S := (A ×ˢ A).image (fun p => (p.1 : ℚ) / (p.2 : ℚ))
  let b (k : ℕ) := Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)
  let d (k : ℕ) := (b (k + 1) : ℚ) - (b k : ℚ)
  have hs : ∀ r ∈ S, 0 < r := by
    intro r hr
    obtain ⟨⟨a,c⟩, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨ha, hc⟩ := Finset.mem_product.mp hp
    have ha' : 0 < a := (Finset.mem_Icc.mp ha).1
    have hc' : 0 < c := (Finset.mem_Icc.mp hc).1
    exact div_pos (by exact_mod_cast ha') (by exact_mod_cast hc')
  have hl : K.card ≤ 2 * ∑ r ∈ S, (K.filter (fun k => d (k + 1) = r * d k)).card :=
    hi n hn
  have hu : 2 * (K.filter (fun k => 0 < d k * d (k + 1))).card < K.card := hm n hn
  by_contra hnone
  have no_origin : ∀ k ∈ K, ¬ (d k = 0 ∧ d (k + 1) = 0) := by
    intro k hk hd
    apply hnone
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    refine ⟨k, hlo, hhi, ?_, ?_⟩
    · have e : (b (k + 1) : ℚ) = (b k : ℚ) := sub_eq_zero.mp hd.1
      exact_mod_cast e.symm
    · have e : (b (k + 2) : ℚ) = (b (k + 1) : ℚ) := sub_eq_zero.mp hd.2
      exact_mod_cast e.symm
  have hzero : K.filter (fun k => d k = 0 ∧ d (k + 1) = 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact no_origin k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
  have hb := incidence_budget K S d (fun k => d (k + 1)) hs
  simp only [hzero, Finset.card_empty, mul_zero, add_zero] at hb
  exact (Nat.not_lt_of_ge (hl.trans (Nat.mul_le_mul_left 2 hb))) hu

end OMA.R_OeisA238281_conjecture_3_R3
