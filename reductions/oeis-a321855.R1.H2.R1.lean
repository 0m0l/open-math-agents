import OMAReductions.R_oeis_a321855_R1

/-!
For Sun's even permutations (OEIS A321855), reserve 7 and 13. Their two loops and
cross-edge are all allowed, so a matching on the remaining indices gives both signs.
A minimal Hall obstruction in the remaining symmetric relation must be independent,
have deficit exactly one and have no neighbour belonging to just one of its rows.
-/

namespace OMA.R_oeis_a321855_R1_H2_R1
open OMA.S_oeis_a321855 Equiv Equiv.Perm Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4de0f196667d15271dfa32a2fed3e2dd1e876837/proofs/mo-311650.R1.H2.lean#L343-L346 (via LTS Wiki)
private theorem nth_five : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]
  exact Nat.nth_count (by decide)

private theorem small (n : ℕ) (hn : n < 6) : ∃ f : Perm (Fin n), sign f = 1 ∧ Good f := by
  by_cases five : n = 5
  · subst n
    let f := swap (1 : Fin 5) 2 * swap (1 : Fin 5) 4
    refine ⟨f, ?_, ?_⟩
    · simp [f, sign_swap (by decide : (1 : Fin 5) ≠ 2),
        sign_swap (by decide : (1 : Fin 5) ≠ 4)]
    · let p : Fin 5 → ℕ := ![2,3,5,7,11]
      have hp : ∀ i : Fin 5, Nat.nth Nat.Prime i.val = p i := by
        intro i
        fin_cases i
        · exact Nat.nth_prime_zero_eq_two
        · exact Nat.nth_prime_one_eq_three
        · exact Nat.nth_prime_two_eq_five
        · exact Nat.nth_prime_three_eq_seven
        · exact Nat.nth_prime_four_eq_eleven
      have test : ∀ i, (p i * p (f i) - 2).Prime := by unfold p f; decide
      intro i
      rw [hp, hp]
      exact test i
  · refine ⟨1, sign_one, ?_⟩
    intro i
    rw [one_apply]
    have bound : i.val ≤ 3 := by omega
    interval_cases i.val <;>
      simp only [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven] <;> decide

private theorem sign_switch {n : ℕ} (hn : 6 ≤ n) (f : Perm (Fin n)) (hf : Good f)
    (h₃ : f ⟨3, by omega⟩ = ⟨3, by omega⟩) (h₅ : f ⟨5, by omega⟩ = ⟨5, by omega⟩) :
    ∃ g : Perm (Fin n), sign g = 1 ∧ Good g := by
  let a : Fin n := ⟨3, by omega⟩
  let b : Fin n := ⟨5, by omega⟩
  have hne : a ≠ b := by simp [a, b]
  rcases Int.units_eq_one_or (sign f) with h | h
  · exact ⟨f, h, hf⟩
  refine ⟨f * swap a b, by simp [sign_swap hne, h], ?_⟩
  intro i
  rw [mul_apply]
  by_cases ha : i = a
  · rw [ha, swap_apply_left, h₅]
    change (Nat.nth Nat.Prime 3 * Nat.nth Nat.Prime 5 - 2).Prime
    rw [Nat.nth_prime_three_eq_seven, nth_five]
    decide
  by_cases hb : i = b
  · rw [hb, swap_apply_right, h₃]
    change (Nat.nth Nat.Prime 5 * Nat.nth Nat.Prime 3 - 2).Prime
    rw [Nat.nth_prime_three_eq_seven, nth_five]
    decide
  rw [swap_apply_of_ne_of_ne ha hb]
  exact hf i

/-- In a smallest deficient set, erasing any one row leaves the whole neighbourhood.
Symmetry permits discarding the rows that already belong to the neighbourhood. -/
private theorem matching {α : Type} [Fintype α] [DecidableEq α] (t : α → Finset α)
    (sym : ∀ i j, j ∈ t i → i ∈ t j) (row : ∀ i, (t i).Nonempty)
    (separate : ∀ s : Finset α, 2 ≤ s.card → (∀ i ∈ s, ∀ j ∈ s, j ∉ t i) →
      (s.biUnion t).card + 1 = s.card →
      ∃ i ∈ s, ∃ j ∈ t i, ∀ k ∈ s, k ≠ i → j ∉ t k) :
    ∃ f : Perm α, ∀ i, f i ∈ t i := by
  suffices hall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), h⟩
  by_contra! fail
  let bad := univ.filter fun s : Finset α => (s.biUnion t).card < s.card
  have mem (s : Finset α) : s ∈ bad ↔ (s.biUnion t).card < s.card := by simp [bad]
  obtain ⟨s, hs, hmin⟩ := bad.exists_min_image card (by
    obtain ⟨u, hu⟩ := fail
    exact ⟨u, (mem u).mpr hu⟩)
  let N := s.biUnion t
  have deficit : N.card < s.card := (mem s).mp hs
  have ind : ∀ i ∈ s, ∀ j ∈ s, j ∉ t i := by
    intro i hi j hj hij
    have incl : (s \ N).biUnion t ⊆ N \ s := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
      obtain ⟨hx, out⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, hxy⟩,
        fun hys => out (mem_biUnion.mpr ⟨y, hys, sym x y hxy⟩)⟩
    have smaller : s \ N ⊆ s.erase j := subset_erase.mpr ⟨sdiff_subset,
      fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, hi, hij⟩)⟩
    have h₁ := card_sdiff_add_card s N
    have h₂ := card_sdiff_add_card N s
    rw [union_comm N s] at h₂
    have h₃ := card_le_card incl
    have h₄ := hmin (s \ N) ((mem _).mpr (by omega))
    have h₅ := card_le_card smaller
    have h₆ := card_lt_card (erase_ssubset hj)
    omega
  have erase_bound (i : α) (hi : i ∈ s) : s.card - 1 ≤ ((s.erase i).biUnion t).card := by
    rw [← card_erase_of_mem hi]
    exact le_of_not_gt fun h => (card_lt_card (erase_ssubset hi)).not_ge
      (hmin _ ((mem _).mpr h))
  have incl (i : α) : (s.erase i).biUnion t ⊆ N := by
    intro j hj
    obtain ⟨k, hk, hkj⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨k, (mem_erase.mp hk).2, hkj⟩
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j, hj⟩ := row i
  have pos : 0 < N.card := card_pos.mpr ⟨j, mem_biUnion.mpr ⟨i, hi, hj⟩⟩
  have bound : s.card - 1 ≤ N.card := (erase_bound i hi).trans (card_le_card (incl i))
  have tight : N.card + 1 = s.card := by omega
  obtain ⟨x, hx, y, hy, unique⟩ := separate s (by omega) ind tight
  have eq : (s.erase x).biUnion t = N := eq_of_subset_of_card_le (incl x)
    (by have := erase_bound x hx; omega)
  have h : y ∈ (s.erase x).biUnion t := eq.symm ▸ (show y ∈ N from mem_biUnion.mpr ⟨x, hx, hy⟩)
  obtain ⟨k, hk, hky⟩ := mem_biUnion.mp h
  exact unique k (mem_erase.mp hk).2 (mem_erase.mp hk).1 hky

/-- A prime from 17 onward has an allowed partner at most itself outside 7 and 13. -/
def H1 : Prop := ∀ i : ℕ, 6 ≤ i → ∃ j ≤ i, j ≠ 3 ∧ j ≠ 5 ∧
  (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j - 2).Prime

/-- For independent sets of at least two indices with exactly one too few neighbours,
some allowed partner occurs in only one row of the set. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  let B := {i : Fin n // i.val ≠ 3 ∧ i.val ≠ 5}
  let t := fun i : B => univ.filter fun j : B =>
    (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2).Prime
  ∀ s : Finset B, 2 ≤ s.card → (∀ i ∈ s, ∀ j ∈ s, j ∉ t i) →
    (s.biUnion t).card + 1 = s.card → ∃ i ∈ s, ∃ j ∈ t i, ∀ k ∈ s, k ≠ i → j ∉ t k

theorem main : H1 → H2 → OMA.R_oeis_a321855_R1.H2 := by
  intro rows sep n _
  by_cases hn : n < 6
  · exact small n hn
  have big := Nat.le_of_not_gt hn
  let B := {i : Fin n // i.val ≠ 3 ∧ i.val ≠ 5}
  let t := fun i : B => univ.filter fun j : B =>
    (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2).Prime
  have sym : ∀ i j : B, j ∈ t i → i ∈ t j := by
    intro i j hij
    exact mem_filter.mpr ⟨mem_univ _, by rw [Nat.mul_comm]; exact (mem_filter.mp hij).2⟩
  have row (i : B) : (t i).Nonempty := by
    by_cases hi : 6 ≤ i.val.val
    · obtain ⟨j, hj, h₃, h₅, p⟩ := rows _ hi
      exact ⟨⟨⟨j, hj.trans_lt i.val.isLt⟩, h₃, h₅⟩, mem_filter.mpr ⟨mem_univ _, p⟩⟩
    by_cases four : i.val.val = 4
    · refine ⟨⟨⟨1, by omega⟩, by simp, by simp⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      change (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime 1 - 2).Prime
      rw [four, Nat.nth_prime_four_eq_eleven, Nat.nth_prime_one_eq_three]
      decide
    have low : i.val.val ≤ 2 := by have := i.property; omega
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    interval_cases i.val.val <;>
      simp only [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five] <;> decide
  obtain ⟨f, hf⟩ := matching t sym row (sep n big)
  let g := f.subtypeCongr 1
  have fixed (i : Fin n) (hi : ¬(i.val ≠ 3 ∧ i.val ≠ 5)) : g i = i := by
    exact (subtypeCongr.right_apply f 1 hi).trans rfl
  have good : Good g := by
    intro i
    by_cases hi : i.val ≠ 3 ∧ i.val ≠ 5
    · unfold g
      rw [subtypeCongr.left_apply f 1 hi]
      exact (mem_filter.mp (hf ⟨i, hi⟩)).2
    rw [fixed i hi]
    rcases (show i.val = 3 ∨ i.val = 5 by omega) with h | h
    · rw [h, Nat.nth_prime_three_eq_seven]; decide
    · rw [h, nth_five]; norm_num
  exact sign_switch big g good (fixed _ (by simp)) (fixed _ (by simp))

end OMA.R_oeis_a321855_R1_H2_R1
