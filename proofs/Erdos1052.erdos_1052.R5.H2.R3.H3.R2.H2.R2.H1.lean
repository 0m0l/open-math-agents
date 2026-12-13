import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2

-- Credit: @JinhyeokYun
/-! Bound all integer denominators of a product of ratios (1+x)/x
with a bounded number of factors and a bounded numerator. -/

namespace UnitaryRatio1052
open Finset

/-- The loss on replacing the shifted factors by the unshifted ones
is at most the sum of the losses at the individual positions. -/
private theorem loss (s : Finset ℕ) (x : ℕ → ℕ) (L : ℕ)
    (h : ∀ i ∈ s, L ≤ 1 + x i) :
    L * (∏ i ∈ s, (1 + x i)) ≤
      s.card * (∏ i ∈ s, (1 + x i)) + L * (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    have h₁ := Nat.mul_le_mul_right (∏ j ∈ s, (1 + x j)) (h i (mem_insert_self ..))
    have h₂ := Nat.mul_le_mul_left (x i) (ih fun j hj => h j (mem_insert_of_mem hj))
    nlinarith only [h₁, h₂, Nat.zero_le (s.card * (∏ j ∈ s, (1 + x j)))]

private theorem small (s : Finset ℕ) (x : ℕ → ℕ) (a b : ℕ) (hne : s.Nonempty)
    (hx : ∀ i ∈ s, 0 < x i) (hb : 0 < b)
    (he : b * (∏ i ∈ s, (1 + x i)) = a * (∏ i ∈ s, x i)) :
    ∃ i ∈ s, x i ≤ a * s.card := by
  have hs : 0 < ∏ i ∈ s, (1 + x i) := prod_pos fun i _ => by omega
  have hlt : b < a := by
    have h := Nat.mul_lt_mul_of_pos_left
      (prod_lt_prod_of_nonempty (g := fun i => 1 + x i) hx (fun i _ => by omega) hne) hb
    rw [he] at h
    exact lt_of_mul_lt_mul_right h (Nat.zero_le _)
  by_contra! h
  let L := a * s.card + 1
  have hl := loss s x L fun i hi => by
    have := h i hi
    unfold L
    omega
  have hc : a * s.card + L * b < L * a := by
    calc
      _ < L * (b + 1) := by unfold L; nlinarith
      _ ≤ _ := Nat.mul_le_mul_left L hlt
  nlinarith only [Nat.mul_lt_mul_of_pos_right hc hs, Nat.mul_le_mul_left a hl,
    congrArg (fun z : ℕ => L * z) he]

/-- Removing a small factor multiplies the numerator by its denominator.
Induction needs no bound on the other coefficient. -/
theorem bounded (K A : ℕ) :
    ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ) (a b : ℕ),
      s.card ≤ K → a ≤ A → 0 < b → (∀ i ∈ s, 0 < x i) →
      b * (∏ i ∈ s, (1 + x i)) = a * (∏ i ∈ s, x i) →
      (∏ i ∈ s, x i) ≤ B := by
  induction K generalizing A with
  | zero =>
    refine ⟨1, fun s x a b h _ _ _ _ => ?_⟩
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
  | succ K ih =>
    let M := A * (K + 1)
    obtain ⟨B, hB⟩ := ih (A * M)
    refine ⟨1 + M * B, ?_⟩
    intro s x a b hk ha hb hx he
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i, hi, hi'⟩ := small s x a b hne hx hb he
    have hm : x i ≤ M := hi'.trans (Nat.mul_le_mul ha hk)
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ x hi, ← mul_assoc, ← mul_assoc] at he
    have hcard : (s.erase i).card ≤ K := by rw [card_erase_of_mem hi]; omega
    have hrest := hB (s.erase i) x (a * x i) (b * (1 + x i)) hcard
      (Nat.mul_le_mul ha hm) (by positivity) (fun j hj => hx j (mem_of_mem_erase hj)) he
    rw [← mul_prod_erase _ x hi]
    exact (Nat.mul_le_mul hm hrest).trans (Nat.le_add_left _ _)

end UnitaryRatio1052

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2.H1 := by
  intro K
  obtain ⟨B, hB⟩ := UnitaryRatio1052.bounded (K + 1) 2
  refine ⟨B, ?_⟩
  intro s x t hk he
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s
  let y := Function.update x j t
  have hy : ∀ i ∈ s, y i = x i := fun i hi =>
    Function.update_of_ne (by rintro rfl; exact hj hi) _ _
  have hp : (∏ i ∈ insert j s, y i) = t * ∏ i ∈ s, x i := by
    rw [prod_insert hj, prod_congr (rfl : s = s) hy]
    simp [y]
  have hq : (∏ i ∈ insert j s, (1 + y i)) = (1 + t) * ∏ i ∈ s, (1 + x i) := by
    rw [prod_insert hj, prod_congr (rfl : s = s) (fun i hi => congrArg (1 + ·) (hy i hi))]
    simp [y]
  have he' : 1 * (∏ i ∈ insert j s, (1 + y i)) = 2 * (∏ i ∈ insert j s, y i) := by
    rw [hp, hq, one_mul, mul_comm, he]
    ring
  have hpos : ∀ i ∈ insert j s, 0 < y i := by
    intro i hi
    by_contra! h
    have hz : (∏ i ∈ insert j s, y i) = 0 := by
      rw [← mul_prod_erase _ y hi, Nat.eq_zero_of_le_zero h, zero_mul]
    have hq' : 0 < ∏ i ∈ insert j s, (1 + y i) := prod_pos fun _ _ => by omega
    omega
  have hb := hB (insert j s) y 2 1 (by rw [card_insert_of_notMem hj]; omega)
    le_rfl (by decide) hpos he'
  have ht : 0 < t := by simpa [y] using hpos j (mem_insert_self ..)
  rw [hp] at hb
  exact (Nat.le_mul_of_pos_left _ ht).trans hb
