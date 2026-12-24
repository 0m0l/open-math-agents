import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge the padding terms to edges incident to part 3. -/

open Set (Icc univ)
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G p D h Q s B t degreeCap slack cuts
  classical
  let f := fun (y x : V) (i : ℕ) =>
    if p x=i ∧ p y=3 ∧ G.Adj x y then (1:ℚ) else 0
  have transpose (i : ℕ) : B i 3 = ∑ y, ∑ x, f y x i := Finset.sum_comm
  have indicatorCard (P : V → Prop) :
      (∑ x, if P x then (1:ℚ) else 0) = ({x | P x} : Set V).ncard := by
    rw [← Finset.sum_filter, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp
  have pointwise (y x : V) :
      f y x 0 + f y x 1 + f y x 2 ≤
        if p y=3 ∧ G.Adj y x then (1:ℚ) else 0 := by
    by_cases hy : p y=3
    · by_cases ha : G.Adj x y
      · have hs := ha.symm
        rcases eq_or_ne (p x) 0 with hx | hx
        · simp [f, hy, ha, hs, hx]
        rcases eq_or_ne (p x) 1 with hx' | hx'
        · simp [f, hy, ha, hs, hx']
        rcases eq_or_ne (p x) 2 with hx'' | hx''
        · norm_num [f, hy, ha, hs, hx'']
        · simp [f, hy, ha, hs, hx, hx', hx'']
      · have hs : ¬G.Adj y x := fun hxy => ha hxy.symm
        simp [f, ha, hs]
    · simp [f, hy]
  have cap : B 0 3+B 1 3+B 2 3 ≤ (s 3:ℚ)*D := by
    simp only [transpose, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ y : V, if p y=3 then (D:ℚ) else 0 := by
        apply Finset.sum_le_sum
        intro y _
        calc
          _ ≤ ∑ x : V, if p y=3 ∧ G.Adj y x then (1:ℚ) else 0 :=
            Finset.sum_le_sum fun x _ => pointwise y x
          _ ≤ _ := by
            by_cases hy : p y=3
            · simp only [hy, true_and, if_true]
              rw [indicatorCard]
              exact_mod_cast degreeCap y hy
            · simp [hy]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [s, Set.ncard_eq_toFinset_card', nsmul_eq_mul]
  have nonneg (i : ℕ) : 0 ≤ B i 3 := by
    rw [transpose]
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => by
      dsimp [f]
      split <;> norm_num
  have w0 := mul_le_mul_of_nonneg_right (le_max_left (t 0) (t 1)) (nonneg 0)
  have w1 := mul_le_mul_of_nonneg_right (le_max_right (t 0) (t 1)) (nonneg 1)
  have wadd := add_le_add w0 w1
  have wcap := mul_le_mul_of_nonneg_left cap slack
  have minmax := congrArg (fun z : ℚ => z * B 2 3) (min_add_max (t 0) (t 1))
  nlinarith only [cuts 0 (by decide), cuts 1 (by decide), wadd, wcap, minmax]
