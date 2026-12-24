import OMAStatements.S_mo_368995
import Mathlib
-- Credit: @pankajarm

namespace OMA.X188w6A

def gvF : ℕ → ℕ → ℕ → ℚ := fun i j k =>
  match i, j, k with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

lemma gvF_big1 (i j k : ℕ) (h : 3 ≤ i) : gvF i j k = 0 := by
  obtain ⟨i, rfl⟩ : ∃ t, i = t + 3 := ⟨i - 3, by omega⟩
  simp [gvF]

lemma gvF_big2 (i j k : ℕ) (h : 3 ≤ j) : gvF i j k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ t, j = t + 3 := ⟨j - 3, by omega⟩
  rcases i with _ | _ | _ | i <;> simp [gvF]

lemma gvF_big3 (i j k : ℕ) (h : 3 ≤ k) : gvF i j k = 0 := by
  obtain ⟨k, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp [gvF]

lemma gvF_anti (i j k : ℕ) : gvF j i k = -gvF i j k ∧ gvF i k j = -gvF i j k := by
  by_cases hi : 3 ≤ i
  · simp [gvF_big1 _ _ _ hi, gvF_big2 _ _ _ hi]
  by_cases hj : 3 ≤ j
  · simp [gvF_big1 _ _ _ hj, gvF_big2 _ _ _ hj, gvF_big3 _ _ _ hj]
  by_cases hk : 3 ≤ k
  · simp [gvF_big2 _ _ _ hk, gvF_big3 _ _ _ hk]
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num [gvF]

set_option maxHeartbeats 8000000 in
lemma gvF_cocycle (i j k l : ℕ) :
    -(((j : ℚ) - (i : ℚ)) * gvF (i + j - 1) k l) +
       (((k : ℚ) - (i : ℚ)) * gvF (i + k - 1) j l) -
       (((l : ℚ) - (i : ℚ)) * gvF (i + l - 1) j k) -
       (((k : ℚ) - (j : ℚ)) * gvF (j + k - 1) i l) +
       (((l : ℚ) - (j : ℚ)) * gvF (j + l - 1) i k) -
       (((l : ℚ) - (k : ℚ)) * gvF (k + l - 1) i j) = 0 := by
  by_cases hi : 4 ≤ i
  · simp [gvF_big1 _ _ _ (show 3 ≤ i + j - 1 by omega), gvF_big1 _ _ _ (show 3 ≤ i + k - 1 by omega),
      gvF_big1 _ _ _ (show 3 ≤ i + l - 1 by omega), gvF_big2 _ _ _ (show 3 ≤ i by omega)]
  by_cases hj : 4 ≤ j
  · simp [gvF_big1 _ _ _ (show 3 ≤ i + j - 1 by omega), gvF_big1 _ _ _ (show 3 ≤ j + k - 1 by omega),
      gvF_big1 _ _ _ (show 3 ≤ j + l - 1 by omega), gvF_big2 _ _ _ (show 3 ≤ j by omega),
      gvF_big3 _ _ _ (show 3 ≤ j by omega)]
  by_cases hk : 4 ≤ k
  · simp [gvF_big1 _ _ _ (show 3 ≤ i + k - 1 by omega), gvF_big1 _ _ _ (show 3 ≤ j + k - 1 by omega),
      gvF_big1 _ _ _ (show 3 ≤ k + l - 1 by omega), gvF_big2 _ _ _ (show 3 ≤ k by omega),
      gvF_big3 _ _ _ (show 3 ≤ k by omega)]
  by_cases hl : 4 ≤ l
  · simp [gvF_big1 _ _ _ (show 3 ≤ i + l - 1 by omega), gvF_big1 _ _ _ (show 3 ≤ j + l - 1 by omega),
      gvF_big1 _ _ _ (show 3 ≤ k + l - 1 by omega), gvF_big3 _ _ _ (show 3 ≤ l by omega)]
  interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;> norm_num [gvF]

lemma jac (a b c : ℕ) :
    ((b : ℚ) - (a : ℚ)) * ((c : ℚ) - ((a + b - 1 : ℕ) : ℚ)) +
        ((c : ℚ) - (b : ℚ)) * ((a : ℚ) - ((b + c - 1 : ℕ) : ℚ)) +
        ((a : ℚ) - (c : ℚ)) * ((b : ℚ) - ((c + a - 1 : ℕ) : ℚ)) = 0 := by
  have e1 : ((b : ℚ) - (a : ℚ)) * ((a + b - 1 : ℕ) : ℚ) = ((b : ℚ) - a) * (a + b - 1) := by
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · have : a = 0 := by omega
      have : b = 0 := by omega
      subst a b; simp
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((c : ℚ) - (b : ℚ)) * ((b + c - 1 : ℕ) : ℚ) = ((c : ℚ) - b) * (b + c - 1) := by
    rcases Nat.eq_zero_or_pos (b + c) with h | h
    · have : c = 0 := by omega
      have : b = 0 := by omega
      subst c b; simp
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e3 : ((a : ℚ) - (c : ℚ)) * ((c + a - 1 : ℕ) : ℚ) = ((a : ℚ) - c) * (c + a - 1) := by
    rcases Nat.eq_zero_or_pos (c + a) with h | h
    · have : a = 0 := by omega
      have : c = 0 := by omega
      subst a c; simp
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
  have : ∀ x y z w : ℚ, x * (y - z) = x * y - x * z := fun _ _ _ _ => by ring
  rw [mul_sub, mul_sub, mul_sub, e1, e2, e3]; ring

lemma h2 (ω : ℕ → ℕ → ℚ) (ha : ∀ m n, ω m n = -ω n m)
    (hc : ∀ i j k : ℕ,
        ((j : ℚ) - (i : ℚ)) * ω (i + j - 1) k +
        ((k : ℚ) - (j : ℚ)) * ω (j + k - 1) i +
        ((i : ℚ) - (k : ℚ)) * ω (k + i - 1) j = 0) :
    ∃ α : ℕ → ℚ, ∀ m n : ℕ, ω m n = ((n : ℚ) - (m : ℚ)) * α (m + n - 1) := by
  have hdiag : ∀ m, ω m m = 0 := fun m => by have := ha m m; linarith
  refine ⟨fun s => if s = 1 then ω 0 2 / 2 else -ω s 1 / ((s : ℚ) - 1), ?_⟩
  intro m n
  have key : ((m : ℚ) + n - 2) * ω m n = ((m : ℚ) - n) * ω (m + n - 1) 1 := by
    have h := hc 1 m n
    have e1 : 1 + m - 1 = m := by omega
    have e2 : n + 1 - 1 = n := by omega
    rw [e1, e2, ha n m] at h
    push_cast at h
    linarith
  by_cases hs : m + n - 1 = 1
  · simp only [hs, if_true]
    have : (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num; ring
    · simp [hdiag]
    · rw [ha]; norm_num; ring
  · simp only [hs, if_false]
    by_cases h0 : m + n = 0
    · have : m = 0 := by omega
      have : n = 0 := by omega
      subst m n; simp [hdiag]
    · have hcast : ((m + n - 1 : ℕ) : ℚ) = (m : ℚ) + n - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hne : (m : ℚ) + n - 2 ≠ 0 := by
        intro h
        have : ((m + n : ℕ) : ℚ) = 2 := by push_cast; linarith
        have : m + n = 2 := by exact_mod_cast this
        omega
      rw [hcast]
      have : (m : ℚ) + n - 1 - 1 = (m : ℚ) + n - 2 := by ring
      rw [this]
      field_simp
      linarith

lemma p4 (q : ℕ) (w : Fin q → ℤ) (h1 : ∀ i : Fin q, (-1 : ℤ) ≤ w i)
    (h2 : (∑ i : Fin q, w i) = 0) (i : Fin q) : w i ≤ (q : ℤ) - 1 := by
  have hs := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
  have hb : ∑ j ∈ Finset.univ.erase i, (-1 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, w j :=
    Finset.sum_le_sum (fun j _ => h1 j)
  simp [Finset.card_erase_of_mem] at hb
  have hq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by have := i.pos; omega
  rw [h2, hq] at hb
  omega

end OMA.X188w6A

open OMA.X188w6A in
theorem OMA.solution : type_of% @OMA.S_mo_368995.main := by
  refine ⟨⟨jac, ?_, ?_⟩, h2, ?_, p4⟩
  · intro ω h n
    have := h 0 (n + 1)
    simp at this
    rcases this with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  · intro ωX ωY hX hY _ a b
    constructor
    · have := hX 0 b (a + 1) 0
      simp at this
      rcases this with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
    · have := hY a 0 0 (b + 1)
      simp at this
      rcases this with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
  · show (∀ i j k, gvF j i k = -gvF i j k ∧ gvF i k j = -gvF i j k) ∧ _ ∧ _
    refine ⟨gvF_anti, gvF_cocycle, ?_⟩
    intro β hβ
    have h11 : β 1 1 = 0 := by have := hβ 1 1; linarith
    have h20 := hβ 2 0
    norm_num [gvF, h11, h20]
