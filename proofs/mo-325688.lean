import OMAStatements.S_mo_325688

open OMA.S_mo_325688

private theorem total_simple (i : Fin 3) : total (simple i) = 1 := by
  fin_cases i <;> decide

private theorem reflect_twice (i : Fin 3) (v : RootVector) :
    reflect i (reflect i v) = v := by
  funext j
  by_cases h : j = i
  · subst j
    fin_cases i <;> simp [reflect, total] <;> ring
  · simp [reflect, h]

private theorem reflect_neg (i : Fin 3) (v : RootVector) :
    reflect i (-v) = -reflect i v := by
  funext j
  by_cases h : j = i
  · simp [reflect, total, h]
    ring
  · simp [reflect, h]

private theorem reflect_own_simple (i : Fin 3) :
    reflect i (simple i) = -simple i := by
  funext j
  by_cases h : j = i <;> simp [reflect, simple, h, total_simple]

private theorem real_neg {v : RootVector} (h : IsRealRoot v) : IsRealRoot (-v) := by
  induction h with
  | simpleRoot i => rw [← reflect_own_simple]; exact .reflectRoot i _ (.simpleRoot i)
  | reflectRoot i v _ ih => rw [← reflect_neg]; exact .reflectRoot i _ ih

private theorem real_norm {v : RootVector} (h : IsRealRoot v) : halfNorm v = 1 := by
  induction h with
  | simpleRoot i => fin_cases i <;> decide
  | reflectRoot i v _ ih =>
    suffices halfNorm (reflect i v) = halfNorm v by rwa [this]
    fin_cases i <;> simp [halfNorm, reflect, total] <;> ring

/-- Grow from a simple root by changing any entry other than the last changed entry. -/
private inductive Grown : Fin 3 → RootVector → Prop where
  | basis (i : Fin 3) : Grown i (simple i)
  | push {i j : Fin 3} {v : RootVector} :
      Grown i v → j ≠ i → Grown j (reflect j v)

private def IsPeak (i : Fin 3) (v : RootVector) : Prop :=
  0 < v i ∧ ∀ j, j ≠ i → 0 ≤ v j ∧ 2 * v j ≤ v i

private theorem peak_nonneg {i : Fin 3} {v : RootVector} (h : IsPeak i v) (j : Fin 3) :
    0 ≤ v j := by
  by_cases hj : j = i
  · subst j
    exact h.1.le
  · exact (h.2 j hj).1

private theorem peak_max {i : Fin 3} {v : RootVector} (h : IsPeak i v) (j : Fin 3) :
    v j ≤ v i := by
  by_cases hj : j = i
  · subst j
    rfl
  · have h' := h.2 j hj
    omega

private theorem peak_largest {i : Fin 3} {v : RootVector} (h : IsPeak i v) :
    largest v = i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have h1 := h.2 1 (by decide)
    have h2 := h.2 2 (by decide)
    have h10 : v 1 ≤ v 0 := by omega
    have h20 : v 2 ≤ v 0 := by omega
    simp [largest, h10, h20]
  · have h0 := h.2 0 (by decide)
    have h2 := h.2 2 (by decide)
    have hpos := h.1
    have h10 : ¬v 1 ≤ v 0 := by omega
    have h21 : v 2 ≤ v 1 := by omega
    simp [largest, h10, h21]
  · have h0 := h.2 0 (by decide)
    have h1 := h.2 1 (by decide)
    have hpos := h.1
    have h20 : ¬v 2 ≤ v 0 := by omega
    have h21 : ¬v 2 ≤ v 1 := by omega
    by_cases h10 : v 1 ≤ v 0 <;> simp [largest, h10, h20, h21]

private theorem push_doubles {i j : Fin 3} {v : RootVector}
    (h : IsPeak i v) (hj : j ≠ i) : 2 * v i ≤ reflect j v j := by
  have h0 := peak_nonneg h 0
  have h1 := peak_nonneg h 1
  have h2 := peak_nonneg h 2
  have hsum : v i + v j ≤ total v := by
    fin_cases i <;> fin_cases j <;> simp_all [total] <;> omega
  have hjv := peak_max h j
  simp [reflect]
  omega

private theorem grown_peak {i : Fin 3} {v : RootVector} (h : Grown i v) : IsPeak i v := by
  induction h with
  | basis i =>
    refine ⟨by simp [simple], ?_⟩
    intro j hj
    simp [simple, hj]
  | @push i j v _ hj ih =>
    have hg := push_doubles ih hj
    have hp := ih.1
    refine ⟨by omega, ?_⟩
    intro k hk
    have hnon := peak_nonneg ih k
    have hmax := peak_max ih k
    simp only [reflect, hk, if_false] at hg ⊢
    exact ⟨hnon, by omega⟩

private theorem grown_reflect {i : Fin 3} {v : RootVector} (h : Grown i v) (k : Fin 3) :
    ∃ j, Grown j (reflect k v) ∨ Grown j (-(reflect k v)) := by
  induction h with
  | basis i =>
    by_cases hk : k = i
    · subst k
      exact ⟨i, Or.inr (by simpa only [reflect_own_simple, neg_neg] using Grown.basis i)⟩
    · exact ⟨k, Or.inl (.push (.basis i) hk)⟩
  | @push i j v h hj _ =>
    by_cases hk : k = j
    · subst k
      exact ⟨i, Or.inl (by simpa only [reflect_twice] using h)⟩
    · exact ⟨k, Or.inl (.push (.push h hj) hk)⟩

private theorem real_grown {v : RootVector} (h : IsRealRoot v) :
    ∃ j, Grown j v ∨ Grown j (-v) := by
  induction h with
  | simpleRoot i => exact ⟨i, Or.inl (.basis i)⟩
  | reflectRoot k v _ ih =>
    obtain ⟨i, hi | hi⟩ := ih
    · exact grown_reflect hi k
    · obtain ⟨j, hj | hj⟩ := grown_reflect hi k
      · exact ⟨j, Or.inr (by simpa only [reflect_neg] using hj)⟩
      · exact ⟨j, Or.inl (by simpa only [reflect_neg, neg_neg] using hj)⟩

private theorem nonneg_total_one {v : RootVector}
    (h : 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2) (ht : total v = 1) :
    ∃ i, v = simple i := by
  unfold total at ht
  have hunit : v 0 = 1 ∨ v 1 = 1 ∨ v 2 = 1 := by omega
  rcases hunit with h0 | h1 | h2
  · refine ⟨0, ?_⟩
    funext j
    fin_cases j <;> simp [simple] <;> omega
  · refine ⟨1, ?_⟩
    funext j
    fin_cases j <;> simp [simple] <;> omega
  · refine ⟨2, ?_⟩
    funext j
    fin_cases j <;> simp [simple] <;> omega

private theorem accepts_real {n : ℕ} {v : RootVector} (h : accepts n v = true) :
    IsRealRoot v := by
  induction n generalizing v with
  | zero => simp [accepts] at h
  | succ n ih =>
    simp only [accepts] at h
    split at h
    next hnon =>
      split at h
      next ht =>
        obtain ⟨i, rfl⟩ := nonneg_total_one hnon ht
        exact .simpleRoot i
      next _ =>
        have hr := IsRealRoot.reflectRoot (largest v) _ (ih h)
        change IsRealRoot (reflect (largest v) (reflect (largest v) v)) at hr
        simpa only [reflect_twice] using hr
    next _ => contradiction

private theorem grown_accepts {i : Fin 3} {v : RootVector} (h : Grown i v)
    {n : ℕ} (hb : v i < (2 : ℤ) ^ n) : accepts n v = true := by
  induction h generalizing n with
  | basis i =>
    cases n with
    | zero => norm_num [simple] at hb
    | succ n =>
      have hp := grown_peak (.basis i)
      have hn : 0 ≤ simple i 0 ∧ 0 ≤ simple i 1 ∧ 0 ≤ simple i 2 :=
        ⟨peak_nonneg hp 0, peak_nonneg hp 1, peak_nonneg hp 2⟩
      simp [accepts, hn, total_simple]
  | @push i j v h hj ih =>
    have hp := grown_peak (.push h hj)
    have hpos := hp.1
    cases n with
    | zero =>
      norm_num at hb
      omega
    | succ n =>
      have hd := push_doubles (grown_peak h) hj
      rw [pow_succ] at hb
      have hb' : v i < (2 : ℤ) ^ n := by omega
      have hn : 0 ≤ reflect j v 0 ∧ 0 ≤ reflect j v 1 ∧ 0 ≤ reflect j v 2 :=
        ⟨peak_nonneg hp 0, peak_nonneg hp 1, peak_nonneg hp 2⟩
      have hred : reduceLargest (reflect j v) = v := by
        change reflect (largest (reflect j v)) (reflect j v) = v
        rw [peak_largest hp, reflect_twice]
      simp [accepts, hn, hred, ih hb']

private theorem grown_passes {i : Fin 3} {v : RootVector} (h : Grown i v) : passes v = true := by
  have hp := grown_peak h
  unfold passes
  rw [peak_largest hp]
  have hpos := hp.1
  have hn : (v i).toNat ≠ 0 := by omega
  have hlog : (v i).toNat < 2 ^ (Nat.log2 (v i).toNat + 1) :=
    (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have hb : ((v i).toNat : ℤ) < (2 : ℤ) ^ (Nat.log2 (v i).toNat + 1) := by
    exact_mod_cast hlog
  rw [Int.toNat_of_nonneg hp.1.le] at hb
  exact grown_accepts h hb

theorem OMA.solution : type_of% @OMA.S_mo_325688.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [cartan]
  · intro i j hij
    simp [cartan, hij, Ne.symm hij]
  · intro i v j
    by_cases h : j = i
    · subst j
      fin_cases i <;> simp [reflect, cartan, total, Fin.sum_univ_three] <;> ring
    · simp [reflect, h]
  · intro v
    simp [Fin.sum_univ_three, cartan, halfNorm]
    ring
  · decide
  · decide
  · intro v
    constructor
    · intro hv
      refine ⟨real_norm hv, ?_⟩
      obtain ⟨i, hi | hi⟩ := real_grown hv
      · exact Or.inl (grown_passes hi)
      · exact Or.inr (grown_passes hi)
    · rintro ⟨_, h | h⟩
      · exact accepts_real h
      · simpa only [neg_neg] using real_neg (accepts_real h)
