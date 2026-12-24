import OMAReductions.R_Erdos32_erdos_32_R1

/-!
Put L = 2^j and X = 2^L. We seek a small set of shifts giving high density
on progressions of length X and step two. The density need only be
1 - 2^(-t), and the cost allowed scales linearly with t. In particular,
even the tightest such test allows at least sqrt(X) misses per progression.

For each target n, test the progression n - X - 2i, 0 ≤ i < X.
Averaging over i lets us remove all but a 2^(-t) fraction of the current
targets with a single translate of the set. At most 5L/t
translates suffice, and translation supplies the lower bound on shifts.
-/

namespace OMA.R_Erdos32_erdos_32_R1_H1_R1

open Filter Finset
open scoped Classical

/-- Finite covering by averaging. R n i means test i fails on n. -/
def H1 : Prop :=
  ∀ (U D : Finset ℕ) (R : ℕ → ℕ → Prop) (q k : ℕ),
    D.Nonempty → U.card < q ^ k →
    (∀ n ∈ U, q * (D.filter (R n)).card ≤ D.card) →
    ∃ S : Finset ℕ, S ⊆ D ∧ S.card ≤ k ∧ ∀ n ∈ U, ∃ i ∈ S, ¬ R n i

/-- Local density problem. The initial shifts have no lower bound.
The saving parameter t may depend on both the budget and the scale. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop,
    ∃ (t : ℕ) (B : Finset ℕ), 0 < t ∧ 2 * t ≤ 2 ^ j ∧
      (B.card : ℝ) ≤ η * ((2 ^ j : ℕ) : ℝ) * t ∧
      ∀ n ∈ Ico (2 ^ (2 ^ (j + 1))) (2 ^ (2 ^ (j + 2))), Even n →
        2 ^ t * ((range (2 ^ (2 ^ j))).filter (fun i =>
          ¬ ∃ p : ℕ, p.Prime ∧ ∃ b ∈ B, n - (2 ^ (2 ^ j) + 2 * i) = p + b)).card
          ≤ 2 ^ (2 ^ j)

/-- Double counting finds a test with few failures, even after restricting U. -/
lemma one_test (U D : Finset ℕ) (R : ℕ → ℕ → Prop) (q : ℕ)
    (hD : D.Nonempty) (h : ∀ n ∈ U, q * (D.filter (R n)).card ≤ D.card) :
    ∃ i ∈ D, q * (U.filter (fun n => R n i)).card ≤ U.card := by
  apply Finset.exists_le_of_sum_le hD
  have swap : (∑ i ∈ D, (U.filter (fun n => R n i)).card) =
      ∑ n ∈ U, (D.filter (R n)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [← Finset.mul_sum, swap, Finset.mul_sum]
  calc
    _ ≤ ∑ _n ∈ U, D.card := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

theorem finite_cover : H1 := by
  intro U D R q k hD
  induction k generalizing U with
  | zero =>
    intro hU _
    rw [pow_zero] at hU
    have h : U = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅, empty_subset _, by simp, by simp [h]⟩
  | succ k ih =>
    intro hU h
    obtain ⟨i, hi, hiU⟩ := one_test U D R q hD h
    let V := U.filter (fun n => R n i)
    have hV : V.card < q ^ k := by
      rw [pow_succ'] at hU
      exact lt_of_mul_lt_mul_left (hiU.trans_lt hU) (Nat.zero_le q)
    obtain ⟨S, hS, hSk, hSv⟩ := ih V hV (fun n hn => h n (mem_filter.mp hn).1)
    refine ⟨insert i S, insert_subset hi hS, ?_, ?_⟩
    · exact (card_insert_le i S).trans (Nat.succ_le_succ hSk)
    · intro n hn
      by_cases fail : R n i
      · obtain ⟨a, ha, good⟩ := hSv n (mem_filter.mpr ⟨hn, fail⟩)
        exact ⟨a, mem_insert_of_mem ha, good⟩
      · exact ⟨i, mem_insert_self _ _, fail⟩

lemma rounds (L t : ℕ) (ht : 0 < t) (htL : 2 * t ≤ L) :
    ∃ k : ℕ, 4 * L < t * k ∧ t * k ≤ 5 * L := by
  refine ⟨4 * L / t + 1, ?_⟩
  rw [mul_add, mul_one]
  have := Nat.mod_add_div (4 * L) t
  have := Nat.mod_lt (4 * L) ht
  omega

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R1.H1 := by
  intro cover density ε hε
  filter_upwards [density (ε / 5) (by positivity), eventually_ge_atTop 1] with j hj hj1
  obtain ⟨t, B, ht, htL, hB, hlocal⟩ := hj
  let L : ℕ := 2 ^ j
  let X : ℕ := 2 ^ L
  let U := (Ico (2 ^ (2 ^ (j + 1))) (2 ^ (2 ^ (j + 2)))).filter (fun n : ℕ => Even n)
  let R : ℕ → ℕ → Prop := fun n i =>
    ¬ ∃ p : ℕ, p.Prime ∧ ∃ b ∈ B, n - (X + 2 * i) = p + b
  obtain ⟨k, hk, hk'⟩ := rounds L t ht htL
  have hU : U.card < (2 ^ t) ^ k := by
    have hsub : U ⊆ range (2 ^ (2 ^ (j + 2))) := by
      intro n hn
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
    apply (card_le_card hsub).trans_lt
    rw [card_range, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rwa [pow_add, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm]
  have hD : (range X).Nonempty := ⟨0, mem_range.mpr (by unfold X; positivity)⟩
  obtain ⟨S, hS, hSk, hcover⟩ := cover U (range X) R (2 ^ t) k hD hU (by
    intro n hn
    obtain ⟨hn', he⟩ := mem_filter.mp hn
    rw [card_range]
    convert hlocal n hn' he using 1
    congr 3)
  let A := S.biUnion (fun i => B.image (fun b => b + (X + 2 * i)))
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp hi
    change X ≤ _
    omega
  · have hc : A.card ≤ k * B.card := by
      calc
        A.card ≤ ∑ i ∈ S, (B.image (fun b => b + (X + 2 * i))).card := card_biUnion_le
        _ ≤ ∑ _i ∈ S, B.card := sum_le_sum fun _ _ => card_image_le
        _ = S.card * B.card := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hSk
    have hr : (t : ℝ) * k ≤ 5 * (L : ℝ) := by exact_mod_cast hk'
    calc
      (A.card : ℝ) ≤ k * (B.card : ℝ) := by exact_mod_cast hc
      _ ≤ (k : ℝ) * (ε / 5 * (L : ℝ) * t) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = ε / 5 * (L : ℝ) * ((t : ℝ) * k) := by ring
      _ ≤ ε / 5 * (L : ℝ) * (5 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = ε * (L : ℝ) ^ 2 := by ring
  · have hX : 4 ≤ X := by
      have hL : 2 ≤ L := by change 2 ^ 1 ≤ 2 ^ j; exact Nat.pow_le_pow_right (by decide) hj1
      exact Nat.pow_le_pow_right (n := 2) (by decide) hL
    have hlo : 2 ^ (2 ^ (j + 1)) = X * X := by
      rw [pow_succ, mul_two, pow_add]
    have all : ∀ n ∈ U, ∃ p : ℕ, p.Prime ∧ ∃ a ∈ A, n = p + a := by
      intro n hn
      obtain ⟨i, hi, hgood⟩ := hcover n hn
      obtain ⟨p, hp, b, hb, eq⟩ := not_not.mp hgood
      have hiX := mem_range.mp (hS hi)
      have hnX := (mem_Ico.mp (mem_filter.mp hn).1).1
      rw [hlo] at hnX
      have hdiff : X + 2 * i ≤ n := by
        have := Nat.mul_le_mul_right X hX
        omega
      refine ⟨p, hp, b + (X + 2 * i), mem_biUnion.mpr
        ⟨i, hi, mem_image.mpr ⟨b, hb, rfl⟩⟩, ?_⟩
      omega
    rw [Finset.filter_eq_empty_iff.mpr (by
      intro n hn h
      exact h.2 (all n (mem_filter.mpr ⟨hn, h.1⟩))), card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos32_erdos_32_R1_H1_R1
