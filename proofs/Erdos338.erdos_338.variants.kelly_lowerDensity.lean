import FormalConjectures.ErdosProblems.«338»
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! Roth's theorem applied to the two halves of an initial segment of `A`, split by whether
`n - 2 * a ∈ A`. Shortens the previously accepted proof. -/

open Finset Filter Erdos338

theorem OMA.solution : type_of% @Erdos338.erdos_338.variants.kelly_lowerDensity := by
  classical
  intro A hA hd
  obtain ⟨m, hm, hdm, hrm⟩ := ((eventually_gt_atTop 0).and ((eventually_lt_of_lt_liminf
    (show A.lowerDensity / 2 < A.lowerDensity by linarith)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => by unfold Set.partialDensity; positivity))).and
    (rothNumberNat_isLittleO_id.def (by positivity : 0 < A.lowerDensity / 4)))).exists
  let S := (range m).filter (· ∈ A)
  have hcard : (A ∩ Set.Iio m).ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp [S, and_comm]
  simp [Set.partialDensity, hcard, lt_div_iff₀, hm] at hdm hrm
  have hdense : 2 * rothNumberNat m < S.card := by
    rify; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp hA
  refine eventually_atTop.mpr ⟨3 * m + M + 1, fun n hn => ?_⟩
  by_contra hbad
  have hr {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c) : a + b + c ≠ n := fun h =>
    hbad ⟨{a, b, c}, by simp [*], card_le_three, by simp [*]; omega⟩
  let P (a : ℕ) := n - 2 * a ∈ A
  let X := S.filter P
  let Y := S.filter (¬ P ·)
  have hY (a : ℕ) (ha : a ∈ Y) : a < m ∧ a ∈ A ∧ ∃ b ∈ A, b + b = n - a := by
    simp only [Y, S, mem_filter, mem_range] at ha
    obtain ⟨⟨ham, haA⟩, hnP⟩ := ha
    refine ⟨ham, haA, ?_⟩
    obtain ⟨T, hT, hc, hs⟩ := hM (n - a) (by omega)
    rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with h0 | h1 | h2
    · simp [Multiset.card_eq_zero.mp h0] at hs; omega
    · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp h1; simp at hT hs
      have : a ≠ b := by omega
      exact (hbad ⟨{a, b}, by simp [haA, hT], by simp [this], by simp [this]; omega⟩).elim
    · obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.mp h2
      simp at hT hs
      obtain ⟨hb, hc'⟩ := hT
      by_cases h : a = b ∨ a = c
      · exact (hnP (by rcases (by omega : n - 2 * a = c ∨ n - 2 * a = b) with h | h <;> simpa only [P, h])).elim
      by_cases hbc' : b = c
      · exact ⟨b, hb, by omega⟩
      · exact (hr haA hb hc' (by omega) (by omega) hbc' (by omega)).elim
  have hXfree : ThreeAPFree (X : Set ℕ) := by
    intro a ha b hb c hc _; by_contra
    simp only [X, S, coe_filter, mem_filter, mem_range, Set.mem_setOf_eq] at ha hb hc
    exact hr ha.1.2 hc.1.2 hb.2 (by omega) (by omega) (by omega) (by omega)
  have hYfree : ThreeAPFree (Y : Set ℕ) := by
    intro a ha b hb c hc _; by_contra
    obtain ⟨_, _, x, hxA, _⟩ := hY a ha; obtain ⟨_, hbA, _⟩ := hY b hb
    obtain ⟨_, _, y, hyA, _⟩ := hY c hc
    exact hr hbA hxA hyA (by omega) (by omega) (by omega) (by omega)
  have := hXfree.le_rothNumberNat X (fun a ha => mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1) rfl
  have := hYfree.le_rothNumberNat Y (fun a ha => (hY a ha).1) rfl
  have : X.card + Y.card = S.card := card_filter_add_card_filter_not (s := S) P
  omega
