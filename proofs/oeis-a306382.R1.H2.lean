import OMAReductions.R_oeis_a306382_R1

-- Credit: @Deldor14

open OMA.S_oeis_a306382

-- Each bit of a mask records a sum. Extend the mask by one summand.
private def extendMask (f : ℕ → ℕ) (mask : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun i acc => (mask <<< f i) ||| acc) 0

private lemma extend_hit (f : ℕ → ℕ) {mask s i : ℕ} {xs : List ℕ}
    (hi : i ∈ xs) (hs : mask.testBit s) :
    (extendMask f mask xs).testBit (s + f i) := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    change ((mask <<< f a) ||| extendMask f mask xs).testBit (s + f i) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hi with rfl | h
    · left
      simp [Nat.testBit_shiftLeft, hs]
    · exact Or.inr (ih h)

private def reach : ℕ :=
  let xs := List.range 52
  let single := extendMask Pen 1 xs
  extendMask (fun i => 2 * Pen i) (extendMask Pen single xs) xs

private def exceptions : List ℕ :=
  [9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98,
   109, 111, 113, 134, 135, 144, 193, 202, 214, 230, 243, 260, 265,
   273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865, 878, 945,
   965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793]

private lemma certificate :
    exceptions.all (fun n => decide (0 < n ∧ n ≤ 3793 ∧ reach.testBit n = false)) = true := by
  decide +kernel

private lemma index_bound {i : ℕ} (h : Pen i ≤ 3793) : i ∈ List.range 52 := by
  apply List.mem_range.mpr
  by_contra! hi
  have hh := Nat.mul_le_mul hi (show 155 ≤ 3*i-1 by omega)
  unfold Pen at h
  omega

theorem OMA.solution : OMA.R_oeis_a306382_R1.H2 := by
  intro n hn
  have hm : n ∈ exceptions := by
    simpa only [exceptions, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff] using hn
  obtain ⟨hp, hb, hmiss⟩ := of_decide_eq_true (List.all_eq_true.mp certificate n hm)
  refine ⟨hp, ?_⟩
  rintro ⟨x, y, z, he⟩
  have hx := index_bound (i := x) (by omega)
  have hy := index_bound (i := y) (by omega)
  have hz := index_bound (i := z) (by omega)
  have hit : reach.testBit n := by
    rw [he]
    have first := extend_hit Pen hx (show (1 : ℕ).testBit 0 by decide)
    rw [zero_add] at first
    exact extend_hit (fun i => 2 * Pen i) hz (extend_hit Pen hy first)
  exact Bool.false_ne_true (hmiss.symm.trans hit)
