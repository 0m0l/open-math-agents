import OMAStatements.S_arxiv_2610_40531
import Mathlib

open OMA.S_arxiv_2610_40531

theorem OMA.card_erase_real {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) = (n:ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_sub (by omega)]; simp

theorem OMA.split {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

theorem OMA.corr_off {n : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (i j : Fin n)
    (h : j ≠ i) : corr Ahat D i j =
    Ahat i j + (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) := by
  simp [corr, Ne.symm h]

theorem OMA.corr_row {n : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (i : Fin n)
    (w : Fin n → ℝ) : ∑ j, corr Ahat D i j * w j =
    ∑ j ∈ Finset.univ.erase i, Ahat i j * w j +
    (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) *
      ∑ j ∈ Finset.univ.erase i, w j := by
  rw [OMA.split i]
  simp only [corr, if_true, zero_mul, zero_add]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have : i ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
  simp only [this, if_false]; ring

theorem OMA.bc_eq {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Fin K)
    (i : Fin n) (l : Fin K) : blockCount A z i l =
    ∑ j ∈ Finset.univ.erase i, if z j = l then A i j else 0 := by
  unfold blockCount
  rw [Finset.sum_filter, OMA.split i]
  simp only [ne_eq, not_true_eq_false, false_and, if_false, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.ne_of_mem_erase hj]

theorem OMA.main_aux : ∀ (n K : ℕ), 2 ≤ n → ∀ (Ahat : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (z : Fin n → Fin K),
    (∀ i, corr Ahat D i i = 0) ∧
    (∀ i, ∑ j, corr Ahat D i j = D i) ∧
    (∀ i l, blockCount (corr Ahat D) z i l - blockCount Ahat z i l =
      (((Finset.univ.filter (fun j => z j = l)).card : ℝ) - (if z i = l then 1 else 0)) /
        ((n : ℝ) - 1) * (D i - ∑ j ∈ Finset.univ.erase i, Ahat i j)) ∧
    (∀ i, ∑ l, blockCount (corr Ahat D) z i l = D i) ∧
    (∀ (w : Fin n → ℝ) (i : Fin n),
      (corr Ahat D).mulVec w i =
        Ahat.mulVec (fun j => w j - (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1)) i
        + D i * ((∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1))
        - Ahat i i * (w i - (∑ j' ∈ Finset.univ.erase i, w j') / ((n : ℝ) - 1))) ∧
    (∀ i j, corr Ahat D i j =
      (Ahat i j + (D i - Ahat.mulVec (fun _ => 1) i) / n)
      + (Ahat i i + (D i - Ahat.mulVec (fun _ => 1) i) / n) / ((n : ℝ) - 1)
      - (n : ℝ) / ((n : ℝ) - 1) * (if i = j then Ahat i i + (D i - Ahat.mulVec (fun _ => 1) i) / n
          else 0)) := by
  intro n K hn Ahat D z
  have hn1 : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n:ℝ) ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrow : ∀ i, ∑ j, corr Ahat D i j = D i := by
    intro i
    have := OMA.corr_row Ahat D i (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, OMA.card_erase_real hn] at this
    rw [this]; field_simp; ring
  refine ⟨?_, hrow, ?_, ?_, ?_, ?_⟩
  · intro i; simp [corr]
  · intro i l
    rw [OMA.bc_eq, OMA.bc_eq, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun j => if z j = l then
        (D i - ∑ j' ∈ Finset.univ.erase i, Ahat i j') / ((n : ℝ) - 1) else 0)]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_erase,
        Finset.card_erase_eq_ite]
      by_cases hz : z i = l
      · have hm : i ∈ Finset.univ.filter (fun j => z j = l) := by simp [hz]
        have hc : 1 ≤ (Finset.univ.filter (fun j => z j = l)).card :=
          Finset.card_pos.mpr ⟨i, hm⟩
        rw [if_pos hm, if_pos hz, Nat.cast_sub hc]; push_cast; ring
      · have hm : i ∉ Finset.univ.filter (fun j => z j = l) := by simp [hz]
        rw [if_neg hm, if_neg hz]; ring
    · intro j hj
      rw [OMA.corr_off Ahat D i j (Finset.ne_of_mem_erase hj)]
      split_ifs <;> ring
  · intro i
    simp only [OMA.bc_eq]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← hrow i, OMA.split i (fun j => corr Ahat D i j)]
    simp [corr]
  · intro w i
    simp only [Matrix.mulVec, dotProduct]
    rw [OMA.corr_row]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [OMA.split i (fun j => Ahat i j * w j), OMA.split i (fun j => Ahat i j)]
    field_simp
    ring
  · intro i j
    have hm : Ahat.mulVec (fun _ => 1) i = Ahat i i + ∑ j' ∈ Finset.univ.erase i, Ahat i j' := by
      simp only [Matrix.mulVec, dotProduct, mul_one]; exact OMA.split i _
    rw [hm]
    by_cases h : i = j
    · subst h; simp only [corr, if_true]; field_simp; ring
    · simp only [corr, h, if_false]; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40531.main := OMA.main_aux
