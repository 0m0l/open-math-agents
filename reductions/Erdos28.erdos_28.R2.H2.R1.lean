import OMAReductions.R_Erdos28_erdos_28_R2

/-!
Count the union of the two transposed rectangles of side lengths
B(9k²) and B(16k²). Their intersection is the smaller square.
This forces an average of asymptotically at least 12/5 on square scales.
The remaining obstruction concerns only finite prefixes, with a lower
bound on cumulative representation mass in place of pointwise density.
-/

open Filter AdditiveCombinatorics Finset
open scoped Classical BigOperators

namespace OMA.R_Erdos28_erdos_28_R2_H2_R1

/-- Finite rectangle counting, by partitioning ordered pairs by their sum. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (x y : ℕ), x ≤ y →
    let a := ((Iic x).filter (· ∈ S)).card
    let b := ((Iic y).filter (· ∈ S)).card
    2 * a * b ≤ a ^ 2 + ∑ n ∈ range (x + y + 1), sumRep (S : Set ℕ) n

/-- For each cap and onset there is a finite horizon at which every
capped exact cover has a scale with insufficient representation mass. -/
def H2 : Prop :=
  ∀ (M K : ℕ), 6 ≤ M → ∃ L : ℕ, K ≤ L ∧
    ∀ S : Finset ℕ, S ⊆ Iic (25 * L ^ 2) →
      (∀ n ≤ 25 * L ^ 2, 1 ≤ sumRep (S : Set ℕ) n) →
      (∀ n : ℕ, sumRep (S : Set ℕ) n ≤ M) →
      ∃ k : ℕ, K ≤ k ∧ k ≤ L ∧
        (∑ n ∈ range (25 * k ^ 2 + 1), sumRep (S : Set ℕ) n) < 60 * k ^ 2

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R2.H2 := by
  intro rect obstruction B M hM _ bounds _ _ _ _ dense
  obtain ⟨K, hK⟩ := eventually_atTop.1 dense
  obtain ⟨L, _, bad⟩ := obstruction M K hM
  let S := (Iic (25 * L ^ 2)).filter (· ∈ B)
  have sub : (S : Set ℕ) ⊆ B := fun _ h => (mem_filter.mp h).2
  have cover : ∀ n ≤ 25 * L ^ 2, 1 ≤ sumRep (S : Set ℕ) n := by
    intro n hn
    unfold S
    rw [R_Erdos28_erdos_28_R2.sumRep_filter_eq hn]
    exact (bounds n).1
  obtain ⟨k, hk, hl, small⟩ := bad S (filter_subset _ _) cover
    (fun n => (R_Erdos28_erdos_28_R2.sumRep_monotone sub n).trans (bounds n).2)
  have trunc_eq (t : ℕ) (ht : t ≤ 25 * L ^ 2) :
      (Iic t).filter (· ∈ S) = (Iic t).filter (· ∈ B) := by
    ext i
    simp only [S, mem_filter, mem_Iic]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.trans ht, h.2⟩⟩
  have kl : k ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hl 2
  have kk : k ≤ k ^ 2 := by nlinarith
  have r := rect S (9 * k ^ 2) (16 * k ^ 2) (by omega)
  dsimp only at r
  rw [trunc_eq _ (by omega), trunc_eq _ (by omega),
    show 9 * k ^ 2 + 16 * k ^ 2 = 25 * k ^ 2 by ring] at r
  let a := ((Iic (9 * k ^ 2)).filter (· ∈ B)).card
  let b := ((Iic (16 * k ^ 2)).filter (· ∈ B)).card
  have ab : a ≤ b := by
    apply card_le_card
    intro i hi
    obtain ⟨hi, hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hi).trans (by omega)), hb⟩
  have ha : 6 * k ≤ a := by
    have d : 4 * (9 * k ^ 2) ≤ a ^ 2 := hK _ (by omega)
    by_contra! h
    nlinarith
  have hb : 8 * k ≤ b := by
    have d : 4 * (16 * k ^ 2) ≤ b ^ 2 := hK _ (by omega)
    by_contra! h
    nlinarith
  have lower : a ^ 2 + 60 * k ^ 2 ≤ 2 * a * b := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
    have v := Nat.mul_le_mul_right d (show a + 6 * k ≤ 2 * b by omega)
    rw [hd] at v ⊢
    nlinarith [Nat.mul_le_mul_right k hb]
  exact (Nat.not_le_of_lt small) (Nat.le_of_add_le_add_left (lower.trans r))

end OMA.R_Erdos28_erdos_28_R2_H2_R1
