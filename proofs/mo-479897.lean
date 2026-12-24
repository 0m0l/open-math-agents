import OMAStatements.S_mo_479897

open OMA.S_mo_479897 Filter Topology

private lemma lineTriple (a b c : ℝ) :
    |a-b| + |b-c| = |a-c| ∨ |a-b| + |a-c| = |b-c| ∨
    |a-c| + |b-c| = |a-b| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> first | left; linarith | right; left; linarith | right; right; linarith

theorem OMA.solution : type_of% @OMA.S_mo_479897.main := by
  intro X inst f K e L R hK hk hf hl hr he
  have pos : 0 < K := by linarith
  have bound (i : ℕ) (l : ℝ) (h : Thirds (X := X i) K l) :
      (2-K)*l ≤ 9*K*e i := by
    obtain ⟨_, a,b,c,ab,bc,ac⟩ := h
    have aux (x y : X i) (p : l ≤ 3*K*dist x y ∧ 3*dist x y ≤ l) :
        l - 3*K*e i ≤ 3*K*|f i x - f i y| ∧
        3*K*|f i x - f i y| ≤ K*l + 3*K*e i := by
      obtain ⟨u,v⟩ := abs_le.mp (hf i x y)
      constructor <;> nlinarith [p.1, mul_le_mul_of_nonneg_left p.2 pos.le,
        mul_le_mul_of_nonneg_left u pos.le, mul_le_mul_of_nonneg_left v pos.le]
    have A := aux a b ab
    have B := aux b c bc
    have C := aux a c ac
    rcases lineTriple (f i a) (f i b) (f i c) with t|t|t <;>
      linarith [congrArg (fun z => 3*K*z) t]
  have H (i : ℕ) : (2-K)*(L i + R i) ≤ 18*K*e i := by
    linarith [bound i _ (hl i), bound i _ (hr i)]
  refine ⟨H, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (g := fun _ => 0) (h := fun i => 18*K*e i / (2-K)) ?_
    (fun i => add_nonneg (hl i).1 (hr i).1) ?_⟩
  · simpa using (he.const_mul (18*K)).div_const (2-K)
  · intro i
    exact (le_div_iff₀ (by linarith : 0 < 2-K)).mpr (by linarith [H i])
