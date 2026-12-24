import OMAReductions.R_oeis_a108069_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
Reduction of `oeis-a108069.R1.H2` (`∀ x ∈ Set.range a, x ≤ 4`, Kane's factorial product
multiplicity conjecture) into three modular, unbounded structural hypotheses:
- `H1`: Consecutive-gap obstruction (no nested triple has `j₁ = j₂ + 1 ∧ j₂ = j₃ + 1`).
- `H2`: Prime-free interval obstruction (no nested triple has a prime `p` in `(j₃, j₁]`).
- `H3`: The open core — no nested triple satisfies both `H1` and `H2`.
-/

open OMA.S_oeis_a108069

namespace OMA.R_oeis_a108069_R1_H2_R1

private lemma factorial_strict_mono_pos {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    Nat.factorial x < Nat.factorial y := by
  have h1 : Nat.factorial x < Nat.factorial (x + 1) := by
    rw [Nat.factorial_succ]
    have hpos : 0 < Nat.factorial x := Nat.factorial_pos x
    calc Nat.factorial x = 1 * Nat.factorial x := (Nat.one_mul _).symm
      _ < (x + 1) * Nat.factorial x := Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have h2 : Nat.factorial (x + 1) ≤ Nat.factorial y := Nat.factorial_le (by omega)
  exact lt_of_lt_of_le h1 h2

private lemma exists_three_sorted_of_le_card
    {S : Finset (ℕ × ℕ)} (hcard : 2 < S.card)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) :
    ∃ q₁ q₂ q₃, q₁ ∈ S ∧ q₂ ∈ S ∧ q₃ ∈ S ∧ q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 := by
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hcard
  have n12 : p₁.1 ≠ p₂.1 := fun h => h12 (hinj p₁ hp₁ p₂ hp₂ h)
  have n13 : p₁.1 ≠ p₃.1 := fun h => h13 (hinj p₁ hp₁ p₃ hp₃ h)
  have n23 : p₂.1 ≠ p₃.1 := fun h => h23 (hinj p₂ hp₂ p₃ hp₃ h)
  rcases lt_or_gt_of_ne n12 with h_12 | h_21
  · rcases lt_or_gt_of_ne n23 with h_23 | h_32
    · exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h_12, h_23⟩
    · rcases lt_or_gt_of_ne n13 with h_13 | h_31
      · exact ⟨p₁, p₃, p₂, hp₁, hp₃, hp₂, h_13, h_32⟩
      · exact ⟨p₃, p₁, p₂, hp₃, hp₁, hp₂, h_31, h_12⟩
  · rcases lt_or_gt_of_ne n13 with h_13 | h_31
    · exact ⟨p₂, p₁, p₃, hp₂, hp₁, hp₃, h_21, h_13⟩
    · rcases lt_or_gt_of_ne n23 with h_23 | h_32
      · exact ⟨p₂, p₃, p₁, hp₂, hp₃, hp₁, h_23, h_31⟩
      · exact ⟨p₃, p₂, p₁, hp₃, hp₂, hp₁, h_32, h_21⟩

private lemma unordered_triple_of_a_gt_four {n : ℕ} (h : a n > 4) :
    ∃ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,
      1 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ j₃ ∧ j₃ < j₂ ∧ j₂ < j₁ ∧
      Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ ∧
      Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n)
  let S_le : Finset (ℕ × ℕ) := S.filter (fun p => p.1 ≤ p.2)
  let S_gt : Finset (ℕ × ℕ) := S.filter (fun p => p.2 < p.1)
  have hpart : S.card = S_le.card + S_gt.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p : ℕ × ℕ => p.1 ≤ p.2)
    have hneg : S.filter (fun p : ℕ × ℕ => ¬ p.1 ≤ p.2) = S_gt := by
      ext p
      simp [S_gt, not_le]
    rw [hneg] at this
    exact this.symm
  have hgt_le : S_gt.card ≤ S_le.card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, S_gt, S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨⟨⟨hp.1.1.2.1, hp.1.1.2.2⟩, ⟨hp.1.1.1.1, hp.1.1.1.2⟩⟩, ?_⟩, ?_⟩
      · rw [Nat.mul_comm]
        exact hp.1.2
      · exact le_of_lt hp.2
    · intro p _ q _ hpq
      exact Prod.swap_injective hpq
  have hS_gt_four : 4 < S.card := by
    simpa [a, S] using h
  have hSle_gt_two : 2 < S_le.card := by omega
  have hinj : ∀ p ∈ S_le, ∀ q ∈ S_le, p.1 = q.1 → p = q := by
    intro p hp q hq hfst
    simp only [S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    have hprod : Nat.factorial p.1 * Nat.factorial p.2 = Nat.factorial p.1 * Nat.factorial q.2 := by
      rw [hp.1.2, ← hq.1.2, hfst]
    have hfac : Nat.factorial p.2 = Nat.factorial q.2 :=
      Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p.1) hprod
    have hsnd : p.2 = q.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (ne_of_lt (factorial_strict_mono_pos hp.1.1.2.1 hlt)) hfac
      · exact (ne_of_gt (factorial_strict_mono_pos hq.1.1.2.1 hgt)) hfac
    exact Prod.ext hfst hsnd
  obtain ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, h12, h23⟩ := exists_three_sorted_of_le_card hSle_gt_two hinj
  simp only [S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq₁ hq₂ hq₃
  have hdec : ∀ (p q : ℕ × ℕ),
      1 ≤ p.1 → p.1 < q.1 →
      Nat.factorial p.1 * Nat.factorial p.2 = n →
      Nat.factorial q.1 * Nat.factorial q.2 = n →
      q.2 < p.2 := by
    intro p q hp1 hlt hpq_p hpq_q
    by_contra hge
    push Not at hge
    have hfp : Nat.factorial p.1 < Nat.factorial q.1 := factorial_strict_mono_pos hp1 hlt
    have hfq : Nat.factorial p.2 ≤ Nat.factorial q.2 := Nat.factorial_le hge
    have hmul : Nat.factorial p.1 * Nat.factorial p.2 < Nat.factorial q.1 * Nat.factorial q.2 :=
      calc Nat.factorial p.1 * Nat.factorial p.2
          < Nat.factorial q.1 * Nat.factorial p.2 :=
            Nat.mul_lt_mul_of_pos_right hfp (Nat.factorial_pos p.2)
        _ ≤ Nat.factorial q.1 * Nat.factorial q.2 :=
            Nat.mul_le_mul_left _ hfq
    omega
  refine ⟨q₁.1, q₂.1, q₃.1, q₁.2, q₂.2, q₃.2,
    hq₁.1.1.1.1, h12, h23, hq₃.2,
    hdec q₂ q₃ hq₂.1.1.1.1 h23 hq₂.1.2 hq₃.1.2,
    hdec q₁ q₂ hq₁.1.1.1.1 h12 hq₁.1.2 hq₂.1.2,
    hq₁.1.2.trans hq₂.1.2.symm, hq₂.1.2.trans hq₃.1.2.symm⟩

/-- Consecutive-gap obstruction: no strictly nested triple of equal factorial products
has `j₁ = j₂ + 1` and `j₂ = j₃ + 1`. -/
def H1 : Prop :=
  ∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,
    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →
    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →
    ¬ (j₁ = j₂ + 1 ∧ j₂ = j₃ + 1)

/-- Prime-free interval obstruction: for every strictly nested triple of equal factorial
products, no prime `p` lies in `(j₃, j₁]`. -/
def H2 : Prop :=
  ∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,
    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →
    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →
    ∀ p : ℕ, Nat.Prime p → j₃ < p → p ≤ j₁ → False

/-- Open core: no strictly nested triple of equal factorial products satisfies both the
non-consecutive-gap condition and the prime-free interval `(j₃, j₁]` condition. -/
def H3 : Prop :=
  ∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,
    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →
    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →
    ¬ (j₁ = j₂ + 1 ∧ j₂ = j₃ + 1) →
    (∀ p : ℕ, Nat.Prime p → j₃ < p → p ≤ j₁ → False) →
    False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a108069_R1.H2 := by
  intro h1 h2 h3 x hx
  rcases hx with ⟨n, rfl⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨i₁, i₂, i₃, j₁, j₂, j₃, hi1, h12, h23, h33, hj32, hj21, hp12, hp23⟩ :=
    unordered_triple_of_a_gt_four hgt
  exact h3 i₁ i₂ i₃ j₁ j₂ j₃ hi1 h12 h23 h33 hj32 hj21 hp12 hp23
    (h1 i₁ i₂ i₃ j₁ j₂ j₃ hi1 h12 h23 h33 hj32 hj21 hp12 hp23)
    (h2 i₁ i₂ i₃ j₁ j₂ j₃ hi1 h12 h23 h33 hj32 hj21 hp12 hp23)

end OMA.R_oeis_a108069_R1_H2_R1
