import OMAReductions.R_oeis_a164958_R1

open Finset Nat Filter OMA.S_oeis_a164958

private theorem pieces (k : ℝ) (hk : 1 < k) (M : ℕ)
    (bound : ∀ y, labosCount k y ≤ M) (y : ℕ) (hy : 0 < y) :
    let D := k*M/(k-1)
    (∑ p ∈ primesLE y, (1:ℝ)/p) ≤ k+D-D/y := by
  let D := k*M/(k-1)
  have hk0 : 0 < k := by linarith
  have hd : 0 ≤ D := by unfold D; positivity
  change _ ≤ k+D-D/y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    let z := ⌊(y:ℝ)/k⌋₊
    have py : 0 < (y:ℝ) := by positivity
    have lz : (z:ℝ) ≤ (y:ℝ)/k := Nat.floor_le (by positivity)
    have zy : z < y := by
      exact_mod_cast lz.trans_lt (div_lt_self py hk)
    by_cases hz : 0 < z
    · have old := ih z zy hz
      have sub : primesLE z ⊆ primesLE y := by
        intro p hp
        obtain ⟨le,hp⟩ := mem_primesLE.mp hp
        exact mem_primesLE.mpr ⟨by omega,hp⟩
      have card : (primesLE y \ primesLE z).card ≤ M := by
        rw [card_sdiff_of_subset sub,primesLE_card_eq_primeCounting,primesLE_card_eq_primeCounting]
        exact bound y
      have new : (∑ p ∈ primesLE y \ primesLE z, (1:ℝ)/p) ≤ M*(k/y) := calc
        _ ≤ ∑ _p ∈ primesLE y \ primesLE z, k/(y:ℝ) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
          have hpp := (mem_primesLE.mp h1).2
          have hpp0 := hpp.pos
          have hz' : z < p := lt_of_not_ge (fun he => h2 (mem_primesLE.mpr ⟨he,hpp⟩))
          have hlt : (y:ℝ)/k < p := (Nat.floor_lt (by positivity)).mp hz'
          apply (div_le_div_iff₀ (by positivity) py).mpr
          rw [one_mul,mul_comm k]
          exact ((div_lt_iff₀ hk0).mp hlt).le
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      have pz : 0 < (z:ℝ) := by positivity
      have dk : D*(k/y) ≤ D/z := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ py pz).mpr
        rw [mul_assoc,mul_comm k]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hk0).mp lz) hd
      have de : D*(k/y) = M*(k/y)+D/y := by
        have eq : D*(k-1) = k*M := div_mul_cancel₀ _ (by linarith)
        rw [← mul_div_assoc,← mul_div_assoc,← add_div]
        congr 1
        linarith
      rw [← sum_sdiff sub]
      linarith
    · have yk : (y:ℝ) < k := by
        have h1 : (y:ℝ)/k < 1 := by
          exact_mod_cast (Nat.floor_lt (show 0 ≤ (y:ℝ)/k by positivity)).mp
            (show z < 1 by omega)
        exact (div_lt_one hk0).mp h1
      have dc : D/y ≤ D := div_le_self hd (by exact_mod_cast hy)
      have base : (∑ p ∈ primesLE y, (1:ℝ)/p) ≤ y := calc
        _ ≤ ∑ _p ∈ primesLE y, (1:ℝ) := by
          apply sum_le_sum
          intro p hp
          have hp' := (mem_primesLE.mp hp).2.pos
          exact div_le_self (by norm_num) (by exact_mod_cast hp')
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          have sub : primesLE y ⊆ Icc 1 y := fun p hp =>
            mem_Icc.mpr ⟨(mem_primesLE.mp hp).2.pos,(mem_primesLE.mp hp).1⟩
          exact_mod_cast (show (primesLE y).card ≤ y by
            simpa using card_le_card sub)
      linarith

theorem OMA.solution : OMA.R_oeis_a164958_R1.H1 := by
  intro k hk M
  by_contra! h
  have divg : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1:ℝ)/p)) :=
    not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)] at divg
  let D := k*M/(k-1)
  obtain ⟨y,hy,hpos⟩ := ((divg.eventually (eventually_gt_atTop (k+D))).and
    (eventually_gt_atTop 0)).exists
  have e : ∑ i ∈ range y, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) i =
      ∑ p ∈ primesBelow y, (1:ℝ)/p := by
    rw [primesBelow_eq_filter_range,sum_filter]
    simp [Set.indicator_apply]
  rw [e] at hy
  have sub : primesBelow y ⊆ primesLE y := by
    intro p hp
    rw [primesBelow_eq_filter_range,mem_filter,mem_range] at hp
    exact mem_primesLE.mpr ⟨hp.1.le,hp.2⟩
  have ub := pieces k hk M h y hpos
  have hk0 : 0 < k := by linarith
  have hd : 0 ≤ D/y := by unfold D;positivity
  exact hy.not_ge ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (ub.trans (sub_le_self _ hd)))
