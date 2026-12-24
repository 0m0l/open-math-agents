import OMAStatements.S_mo_353604

open OMA.S_mo_353604

theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc hcoeff D N hD hN hD0 hED hEN
  have hneg_c : Eigen p q w a b (-c) false := by
    refine ⟨fun _ => 1, fun _ => 0, ⟨a, Set.left_mem_Icc.mpr hab.le, one_ne_zero⟩, ?_, rfl, rfl⟩
    intro x hx
    have hq : q x = c * w x := (hcoeff x hx).2.2
    constructor
    · simpa using hasDerivWithinAt_const x (Set.Icc a b) (1 : ℝ)
    · have hzero : -(q x + -c * w x) * (1 : ℝ) = 0 := by rw [hq]; ring
      rw [hzero]
      exact hasDerivWithinAt_const x (Set.Icc a b) (0 : ℝ)
  have hN0_lt_D0 : N 0 < D 0 := by
    rcases (hEN (-c)).mp hneg_c with ⟨k0, hk0⟩
    have h0le : N 0 ≤ N k0 := hN.monotone (Nat.zero_le k0)
    linarith
  have hD_to_N : ∀ L : ℝ, 0 < L → Eigen p q w a b L true → Eigen p q w a b L false := by
    intro L hL ⟨y, v, ⟨x0, hx0, hy0⟩, hder, hya, hyb⟩
    have h_exists_v : ∃ x ∈ Set.Icc a b, v x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hderiv0 : ∀ x ∈ Set.Icc a b, fderivWithin ℝ y (Set.Icc a b) x = 0 := by
        intro x hx
        have hd : HasDerivWithinAt y 0 (Set.Icc a b) x := by
          have := (hder x hx).1
          rwa [hall x hx, zero_div] at this
        simpa using hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab x hx)
      have hdiff : DifferentiableOn ℝ y (Set.Icc a b) := fun x hx =>
        (hder x hx).1.differentiableWithinAt
      have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b) hdiff hderiv0
        hx0 (Set.left_mem_Icc.mpr hab.le)
      exact hy0 (hconst.trans hya)
    refine ⟨v, fun x => -((c + L) * A) * y x, h_exists_v, ?_, ?_, ?_⟩
    · intro x hx
      have ⟨_, hpw, hq⟩ := hcoeff x hx
      have hp_ne : p x ≠ 0 := by
        intro hp0
        rw [hp0, zero_mul] at hpw
        linarith
      constructor
      · have hval : -(q x + L * w x) * y x = -((c + L) * A) * y x / p x := by
          rw [hq, ← hpw]
          field_simp [hp_ne]
        rw [← hval]
        exact (hder x hx).2
      · have hmul := (hder x hx).1.const_mul (-((c + L) * A))
        have hval : -((c + L) * A) * (v x / p x) = -(q x + L * w x) * v x := by
          rw [hq, ← hpw]
          field_simp [hp_ne]
        rwa [hval] at hmul
    · simp [hya]
    · simp [hyb]
  have hD_in_N : ∀ i : ℕ, ∃ k : ℕ, N k = D i := by
    intro i
    have hDi_pos : 0 < D i := lt_of_lt_of_le hD0 (hD.monotone (Nat.zero_le i))
    have hEDi : Eigen p q w a b (D i) true := (hED (D i)).mpr ⟨i, rfl⟩
    exact (hEN (D i)).mp (hD_to_N (D i) hDi_pos hEDi)
  choose f hf using hD_in_N
  have hf0 : 1 ≤ f 0 := by
    by_contra hlt
    have hf0_eq : f 0 = 0 := by omega
    have h0 : N 0 = D 0 := by simpa [hf0_eq] using hf 0
    linarith
  have hf_strict : StrictMono f := by
    intro i j hij
    have hlt : N (f i) < N (f j) := by rw [hf i, hf j]; exact hD hij
    exact hN.lt_iff_lt.mp hlt
  have hf_ge : ∀ i : ℕ, i + 1 ≤ f i := by
    intro i
    induction i with
    | zero => exact hf0
    | succ m ih =>
      have hlt : f m < f (m + 1) := hf_strict (Nat.lt_succ_self m)
      omega
  intro i
  calc N (i + 1) ≤ N (f i) := hN.monotone (hf_ge i)
    _ = D i := hf i
