import OMAStatements.S_mo_70637

open OMA.S_mo_70637

private lemma row_add {n : ℕ} (c : Row n) (x y : G n → ℝ) :
    hadamard n c (x + y) = hadamard n c x + hadamard n c y := by
  cases c with
  | inl i => rfl
  | inr k => simp only [hadamard, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma row_sub {n : ℕ} (c : Row n) (x y : G n → ℝ) :
    hadamard n c (x - y) = hadamard n c x - hadamard n c y := by
  cases c with
  | inl i => rfl
  | inr k => simp only [hadamard, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma row_mul {n : ℕ} (c : Row n) (t : ℝ) (d : G n → ℝ) :
    hadamard n c (fun i => t * d i) = t * hadamard n c d := by
  cases c with
  | inl i => rfl
  | inr k =>
    simp only [hadamard, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

private lemma uniform_bound {ι : Type*} (p q : ι → ℝ)
    (h : ∀ i, ∃ t : ℝ, 0 < t ∧ t * |q i| ≤ p i) (s : Finset ι) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, t * |q i| ≤ p i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hus⟩ := ih
    obtain ⟨v, hv, hvi⟩ := h i
    refine ⟨min u v, lt_min hu hv, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (mul_le_mul_of_nonneg_right (min_le_right u v) (abs_nonneg _)).trans hvi
    · exact (mul_le_mul_of_nonneg_right (min_le_left u v) (abs_nonneg _)).trans (hus j hj)

theorem OMA.solution : type_of% @OMA.S_mo_70637.main := by
  classical
  intro n a b ha hb x hx
  rcases hx with ⟨hx0, hxsum, hxc⟩
  constructor
  · intro hvertex d hd0 hdsum hd
    have hstep : ∀ c : Row n, ∃ t : ℝ,
        0 < t ∧ t * |hadamard n c d| ≤ hadamard n c x := by
      intro c
      by_cases hc : hadamard n c x = 0
      · exact ⟨1, zero_lt_one, by simp [hc, hd c hc]⟩
      · have hp : 0 < hadamard n c x := lt_of_le_of_ne (hxc c) (Ne.symm hc)
        have hden : 0 < |hadamard n c d| + 1 := by positivity
        have ht : 0 < hadamard n c x / (|hadamard n c d| + 1) := div_pos hp hden
        refine ⟨_, ht, ?_⟩
        calc
          _ ≤ (hadamard n c x / (|hadamard n c d| + 1)) *
                (|hadamard n c d| + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le
          _ = _ := div_mul_cancel₀ _ hden.ne'
    obtain ⟨t, ht, htbound⟩ :=
      uniform_bound (hadamard n · x) (hadamard n · d) hstep Finset.univ
    let v : G n → ℝ := fun i => t * d i
    have hv0 : v 0 = 0 := by simp [v, hd0]
    have hvsum : (∑ i, v i) = 0 := by
      simp only [v, ← Finset.mul_sum, hdsum, mul_zero]
    have hvc (c : Row n) : hadamard n c v = t * hadamard n c d :=
      row_mul c t d
    have hy : x + v ∈ slice n a b := by
      refine ⟨by simp [hx0, hv0], ?_, ?_⟩
      · simp only [Pi.add_apply, Finset.sum_add_distrib, hxsum, hvsum, add_zero]
      · intro c
        rw [row_add, hvc]
        have hl := mul_le_mul_of_nonneg_left (neg_abs_le (hadamard n c d)) ht.le
        have hbnd := htbound c (Finset.mem_univ c)
        linarith
    have hz : x - v ∈ slice n a b := by
      refine ⟨by simp [hx0, hv0], ?_, ?_⟩
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hxsum, hvsum, sub_zero]
      · intro c
        rw [row_sub, hvc]
        have hu := mul_le_mul_of_nonneg_left (le_abs_self (hadamard n c d)) ht.le
        exact sub_nonneg.mpr (hu.trans (htbound c (Finset.mem_univ c)))
    have hmid : x + v + (x - v) = x + x := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have he := hvertex (x + v) hy (x - v) hz hmid
    funext i
    have hi := congrFun he i
    change x i + t * d i = x i - t * d i at hi
    have hm : t * d i = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left ht.ne'
  · intro hker y hy z hz hmid
    rcases hy with ⟨hy0, hysum, hyc⟩
    rcases hz with ⟨hz0, hzsum, hzc⟩
    apply sub_eq_zero.mp
    apply hker (y - z)
    · simp [hy0, hz0]
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hysum, hzsum, sub_self]
    · intro c hc
      have he : hadamard n c y + hadamard n c z = 0 := by
        simpa only [row_add, hc, add_zero] using congrArg (hadamard n c) hmid
      rw [row_sub]
      linarith [hyc c, hzc c]
