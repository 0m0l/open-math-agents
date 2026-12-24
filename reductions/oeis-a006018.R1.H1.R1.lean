import OMAReductions.R_oeis_a006018_R1

/-!
Band-confinement reduction for the first row of each group (`8k - 1`) in
the center-two tripod completion array.

Using `rows_pair` and `period_of_band` from `oeis-a006018.R1.H2.R1.lean`,
band confinement for rows `< 8k - 1` directly implies additive period `8k`
on row `8k - 1` (`OMA.R_oeis_a006018_R1.H1`). We split `OMA.R_oeis_a006018_R1.H1`
into the base band `H1` (`k = 1`, rows `< 7`) and the inductive step `H2`
(`band(k) → band(k + 1)` for `k ≥ 1`).
-/

namespace OMA.R_oeis_a006018_R1_H1_R1

open Finset

private theorem rows_pair (C : ℕ → ℕ → ℕ)
    (h0 : ∀ i, C 0 i = (if i = 0 then 2 else if i = 2 then 0 else i) ∧
               C i 0 = (if i = 0 then 2 else if i = 2 then 0 else i))
    (hmex : ∀ i j : ℕ, 0 < i → 0 < j →
      IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)) :
    ∀ i x, C i (C i x) = x := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i prior =>
    by_cases hi : i = 0
    · subst i
      intro x
      rw [(h0 x).1, (h0 _).1]
      by_cases e : x = 0
      · simp [e]
      by_cases e' : x = 2
      · simp [e']
      simp [e, e']
    have ip : 0 < i := by omega
    have inj : Function.Injective (C i) := by
      intro u v he
      by_contra huv
      rcases lt_or_gt_of_ne huv with h | h
      · exact (hmex i v ip (by omega)).1.2 u h he
      · exact (hmex i u ip (by omega)).1.2 v h he.symm
    have legal (x a : ℕ) (ha : a < i) : C a x ≠ C i x := by
      by_cases hx : x = 0
      · subst x
        rw [(h0 a).2, (h0 i).2]
        split_ifs <;> omega
      exact (hmex i x ip (by omega)).1.1 a ha
    have back : ∀ n x y : ℕ, x + y = n → C i x = y → C i y = x := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n smaller =>
        intro x y hn hxy
        have hle : C i y ≤ x := by
          by_cases hy : y = 0
          · rw [hy] at hxy ⊢
            by_contra h
            have hx : x ≠ 0 := by intro e; subst x; omega
            rw [(h0 i).2] at h
            let a := if x = 2 then 0 else x
            have ha : a < i := by unfold a; split_ifs at h ⊢ <;> omega
            have har : C a 0 = x := by
              rw [(h0 a).2]
              by_cases ex : x = 2
              · simp [a, ex]
              · simp [a, ex, hx]
            have hax := prior a ha 0
            rw [har] at hax
            exact legal x a ha (hax.trans hxy.symm)
          apply (hmex i y ip (by omega)).2
          constructor
          · intro a ha he
            have h := prior a ha y
            rw [he] at h
            exact legal x a ha (h.trans hxy.symm)
          · intro b hb he
            have := smaller (b + x) (by omega) b x rfl he
            omega
        by_contra hne
        have hrev := smaller (y + C i y) (by omega) y (C i y) rfl rfl
        exact hne (inj (hrev.trans hxy.symm))
    intro x
    exact back (x + C i x) x (C i x) rfl rfl

private theorem anchor (f : ℕ → ℕ) (hf : ∀ j, f (f j) = j) (N : ℕ) :
    ∃ j ≥ N, j ≤ f j := by
  have bounded (k : ℕ) : ∃ B, ∀ y < k, f y < B := by
    induction k with
    | zero => exact ⟨0, fun y h => by omega⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B + f k + 1, ?_⟩
      intro y hy
      by_cases he : y = k
      · subst y; omega
      have := hB y (by omega)
      omega
  obtain ⟨B, hB⟩ := bounded N
  let x := B + N
  have hx : N ≤ f x := by
    by_contra h
    have := hB (f x) (by omega)
    rw [hf] at this
    unfold x at this
    omega
  rcases le_total x (f x) with h | h
  · exact ⟨x, by unfold x; omega, h⟩
  · exact ⟨f x, hx, by rw [hf]; exact h⟩

private theorem free_edge (C : ℕ → ℕ → ℕ)
    (hmex : ∀ i j : ℕ, 0 < i → 0 < j →
      IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j))
    (pair : ∀ i x, C i (C i x) = x)
    (m t N : ℕ) (ht : 0 < t)
    (lo : ∀ a j : ℕ, a < t → N ≤ j → j < C a j + m) :
    ∃ J ≥ N + m + 1, ∀ j ≥ J, j ≤ C t j + m := by
  obtain ⟨J, hJ, hbase⟩ := anchor (C t) (pair t) (N + m + 1)
  have lower (j : ℕ) (hj : J ≤ j) : j ≤ C t j + m := by
    induction j, hj using Nat.le_induction with
    | base => omega
    | succ j hj ih =>
      by_contra h
      have le : C t j ≤ C t (j + 1) := by
        apply (hmex t j ht (by omega)).2
        constructor
        · intro a ha
          have := lo a j ha (by omega)
          omega
        · intro b hb
          exact (hmex t (j + 1) ht (by omega)).1.2 b (by omega)
      have ne := (hmex t (j + 1) ht (by omega)).1.2 j (by omega)
      omega
  exact ⟨J, hJ, lower⟩

private theorem period_of_band (C : ℕ → ℕ → ℕ)
    (hmex : ∀ i j : ℕ, 0 < i → 0 < j →
      IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j))
    (pair : ∀ i x, C i (C i x) = x)
    (m t N : ℕ) (ht : 0 < t) (htm : t + 1 = 2 * m)
    (upper : ∀ a < t, ∀ j, N ≤ C a j → C a j < j + m) :
    ∃ J ≥ N + m + 1, (∀ j ≥ J, C t j + m = j ∨ C t j = j + m) ∧
      ∀ j ≥ J, C t (j + 2 * m) = C t j + 2 * m := by
  have lo (a j : ℕ) (ha : a < t) (hj : N ≤ j) : j < C a j + m := by
    have h := upper a ha (C a j) (by rw [pair]; exact hj)
    rw [pair] at h
    exact h
  have hi (a j : ℕ) (ha : a < t) (hj : N ≤ j) : C a j < j + m := by
    by_cases h : N ≤ C a j
    · exact upper a ha j h
    · omega
  obtain ⟨J, hJ, lower⟩ := free_edge C hmex pair m t N ht lo
  have edge (j : ℕ) (hj : J ≤ j) : C t j + m = j ∨ C t j = j + m := by
    have hlow := lower j hj
    have hupp : C t j ≤ j + m := by
      by_contra h
      have := lower (C t j) (by omega)
      rw [pair] at this
      omega
    by_contra h
    have inj : Function.Injective (fun a => C a j) := by
      intro a b he
      change C a j = C b j at he
      by_contra hab
      rcases lt_or_gt_of_ne hab with e | e
      · exact (hmex b j (by omega) (by omega)).1.1 a e he
      · exact (hmex a j (by omega) (by omega)).1.1 b e he.symm
    have sub : (range (t + 1)).image (fun a => C a j) ⊆ Ioo (j - m) (j + m) := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      have ha' := mem_range.mp ha
      apply mem_Ioo.mpr
      by_cases e : a = t
      · subst a; omega
      have h1 := lo a j (by omega) (by omega)
      have h2 := hi a j (by omega) (by omega)
      omega
    have size := card_le_card sub
    rw [card_image_of_injective _ inj, card_range, Nat.card_Ioo] at size
    omega
  refine ⟨J, hJ, edge, ?_⟩
  intro j hj
  have e0 := edge j hj
  have e1 := edge (j + m) (by omega)
  have e2 := edge (j + 2 * m) (by omega)
  rcases e1 with e | e
  · have h : C t (j + m) = j := by omega
    have h' := pair t (j + m)
    rw [h] at h'
    have ne := (hmex t (j + 2 * m) ht (by omega)).1.2 j (by omega)
    omega
  · have h : C t (j + m) = j + 2 * m := by omega
    have h' := pair t (j + m)
    rw [h] at h'
    have ne := (hmex t (j + 2 * m) ht (by omega)).1.2 j (by omega)
    omega

/-- Base band-confinement for the first seven rows (`a < 7`). -/
def H1 : Prop :=
  ∀ C : ℕ → ℕ → ℕ,
    ((∀ i, C 0 i = (if i = 0 then 2 else if i = 2 then 0 else i) ∧
             C i 0 = (if i = 0 then 2 else if i = 2 then 0 else i)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j →
        IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)) →
    ∃ N, ∀ a < 7, ∀ j, N ≤ C a j → C a j < j + 4

/-- Inductive band-confinement step from group `k` to group `k + 1`. -/
def H2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ,
    ((∀ i, C 0 i = (if i = 0 then 2 else if i = 2 then 0 else i) ∧
             C i 0 = (if i = 0 then 2 else if i = 2 then 0 else i)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j →
        IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)) →
    ∀ k : ℕ, 1 ≤ k →
      (∃ N, ∀ a < 8 * k - 1, ∀ j, N ≤ C a j → C a j < j + 4 * k) →
      ∃ N, ∀ a < 8 * (k + 1) - 1, ∀ j, N ≤ C a j → C a j < j + 4 * (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a006018_R1.H1 := by
  intro h1 h2 C hC k hk
  have band : ∀ n : ℕ, 1 ≤ n →
      ∃ N, ∀ a < 8 * n - 1, ∀ j, N ≤ C a j → C a j < j + 4 * n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa using h1 C hC
    | succ m hm ih => exact h2 C hC m hm ih
  obtain ⟨N, upper⟩ := band k (by omega)
  have pair := rows_pair C hC.1 hC.2
  have ht : 0 < 8 * k - 1 := by omega
  have htm : (8 * k - 1) + 1 = 2 * (4 * k) := by omega
  obtain ⟨J, -, -, step⟩ := period_of_band C hC.2 pair (4 * k) (8 * k - 1) N ht htm upper
  refine ⟨by omega, J, fun j hj => ?_⟩
  simpa [show 2 * (4 * k) = 8 * k by omega] using step j hj

end OMA.R_oeis_a006018_R1_H1_R1
