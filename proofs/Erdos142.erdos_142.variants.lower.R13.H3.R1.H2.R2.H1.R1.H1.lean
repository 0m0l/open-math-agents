import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1

-- Credit: @NathanNT
open Finset Filter Real

-- Compare the size of the union of n bad sets to the number of tuples.
private lemma below_all_tuples {n q a r : ℕ} (hn : 0 < n) (hq : 0 < q) (ha : a ≤ q)
    (h : log n * (q : ℝ) < r * (a : ℝ)) :
    n * (q - a) ^ r < q ^ r := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hp : (0 : ℝ) < q := by positivity
  have hu : ((q : ℝ) - a) / q ≤ exp (-(a : ℝ) / q) := by
    rw [sub_div, div_self hp.ne', sub_eq_add_neg, add_comm, ← neg_div]
    exact Real.add_one_le_exp _
  have hn : 0 ≤ ((q : ℝ) - a) / q :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) hp.le
  have ht : (n : ℝ) * (((q : ℝ) - a) / q) ^ r < 1 := by
    calc
      _ ≤ (n : ℝ) * exp (-(a : ℝ) / q) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu r) hn0.le
      _ = exp (log n + (r : ℝ) * (-(a : ℝ) / q)) := by
        rw [Real.exp_add, Real.exp_log hn0, Real.exp_nat_mul]
      _ < 1 := by
        apply Real.exp_lt_one_iff.mpr
        have := (lt_div_iff₀ hp).mpr h
        rw [neg_div, mul_neg, ← mul_div_assoc]
        linarith
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at ht
  have hcast : ((n * (q - a) ^ r : ℕ) : ℝ) < (↑(q ^ r : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha] using ht
  exact_mod_cast hcast

-- Each point in [1,N] admits |S| distinct shifts from [0,2N).
-- Counting missed points over all tuples gives a strict saving because log 4 < 2.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1.H1 := by
  filter_upwards [eventually_gt_atTop 0] with j hj
  intro S hs hsize
  let N := 4 ^ j
  let r := 4 * j ^ 3
  let X := Icc 1 N
  let D := range (2 * N)
  let hit := fun x => S.image fun y => y + N - x
  let bad := fun x => Fintype.piFinset fun _ : Fin r => D \ hit x
  let allT := Fintype.piFinset fun _ : Fin r => D
  have hn : 0 < N := by unfold N; positivity
  have hr : 0 < r := by unfold r; positivity
  have hX : X.card = N := by simp [X,Nat.card_Icc]
  have hS : S.card ≤ 2 * N := by
    have := (card_le_card hs).trans hX.le
    omega
  have bound : N * (2 * N - S.card) ^ r < (2 * N) ^ r := by
    refine below_all_tuples hn (by positivity) hS ?_
    have hlog : log 4 < 2 := by
      have ht := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      rw [show (4 : ℝ) = 2 * 2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have he : log (N : ℝ) ≤ (j : ℝ) * 2 := by
      unfold N
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_mul_of_nonneg_left hlog.le (by positivity)
    have hsize' : (N : ℝ) < (j : ℝ)^2 * S.card := by exact_mod_cast hsize
    calc
      _ ≤ ((j : ℝ) * 2) * (↑(2 * N : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = 4 * (j : ℝ) * N := by push_cast; ring
      _ < 4 * (j : ℝ) * ((j : ℝ)^2 * S.card) :=
        mul_lt_mul_of_pos_left hsize' (by positivity)
      _ = _ := by unfold r; push_cast; ring
  have cost (x) (hx : x ∈ X) : (bad x).card = (2 * N - S.card) ^ r := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    have sub : hit x ⊆ D := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hy' : y ≤ N := (mem_Icc.mp (hs hy)).2
      exact mem_range.mpr (by omega)
    have inj : Set.InjOn (fun y : ℕ => y + N - x) (↑S : Set ℕ) := by
      intro y _ z _ he
      dsimp at he
      omega
    have hc : (hit x).card = S.card := card_image_of_injOn inj
    simp only [bad,Fintype.card_piFinset,card_sdiff_of_subset sub,hc,prod_const,
      card_univ,Fintype.card_fin,show D.card = 2 * N from card_range _]
  have lt : (X.biUnion bad).card < allT.card := by
    calc
      _ ≤ ∑ x ∈ X, (bad x).card := card_biUnion_le
      _ = N * (2 * N - S.card) ^ r := by rw [sum_congr rfl cost]; simp [hX]
      _ < (2 * N) ^ r := bound
      _ = _ := by simp [allT,D]
  obtain ⟨t,htt,hgood⟩ := exists_mem_notMem_of_card_lt_card lt
  have select (x : ℕ) : ∃ i : Fin r, x ∈ X → ∃ y ∈ S, x + t i = y + N := by
    by_cases hx : x ∈ X
    · by_contra no
      apply hgood
      refine mem_biUnion.mpr ⟨x,hx,Fintype.mem_piFinset.mpr ?_⟩
      intro i
      refine mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp htt i,?_⟩
      intro hi
      obtain ⟨y,hy,he⟩ := mem_image.mp hi
      have hu := (mem_Icc.mp hx).2
      exact no ⟨i,fun _ => ⟨y,hy,by omega⟩⟩
    · exact ⟨⟨0,hr⟩,fun h => (hx h).elim⟩
  choose c hc using select
  exact ⟨c,t,hc⟩
