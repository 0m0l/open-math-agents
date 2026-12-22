import OMAStatements.S_mo_353604

open OMA.S_mo_353604

theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc hcoeff D N hD hN hD0 hDirRange hNeuRange
  have transfer (L : ℝ) (hL : 0 < L) (hDir : Eigen p q w a b L true) :
      Eigen p q w a b L false := by
    unfold Eigen at hDir ⊢
    rcases hDir with ⟨y, v, ⟨z, hz, hyz⟩, hder, hbd⟩
    change y a = 0 ∧ y b = 0 at hbd
    have hsum (x : ℝ) (hx : x ∈ Set.Icc a b) :
        q x + L * w x = (c + L) * w x := by
      rw [(hcoeff x hx).2.2]
      ring
    have hscale (x : ℝ) (hx : x ∈ Set.Icc a b) :
        -(q x + L * w x) = -(A * (c + L)) / p x := by
      have hprod := (hcoeff x hx).2.1
      have hp : p x ≠ 0 := by
        intro hp0
        apply (ne_of_gt hA)
        simpa only [hp0, zero_mul] using hprod.symm
      apply (eq_div_iff hp).2
      rw [hsum x hx, ← hprod]
      ring
    refine ⟨v, (fun t => -(A * (c + L)) * y t), ?_, ?_, ?_⟩
    · by_contra h
      have hvzero (t : ℝ) (ht : t ∈ Set.Icc a b) : v t = 0 := by
        by_contra ht0
        exact h ⟨t, ht, ht0⟩
      have hv0 : HasDerivWithinAt v 0 (Set.Icc a b) z :=
        (hasDerivWithinAt_const z (Set.Icc a b) (0 : ℝ)).congr
          hvzero (hvzero z hz)
      have hdiff : UniqueDiffWithinAt ℝ (Set.Icc a b) z :=
        uniqueDiffOn_Icc hab z hz
      have hzder : -(q z + L * w z) * y z = 0 :=
        ((hder z hz).2.derivWithin hdiff).symm.trans (hv0.derivWithin hdiff)
      have hpos : 0 < q z + L * w z := by
        rw [hsum z hz]
        exact mul_pos (add_pos hc hL) (hcoeff z hz).1
      exact (mul_ne_zero (ne_of_lt (neg_lt_zero.mpr hpos)) hyz) hzder
    · intro x hx
      constructor
      · change HasDerivWithinAt v (-(A * (c + L)) * y x / p x) (Set.Icc a b) x
        rw [mul_div_right_comm, ← hscale x hx]
        exact (hder x hx).2
      · change HasDerivWithinAt (fun t => -(A * (c + L)) * y t)
          (-(q x + L * w x) * v x) (Set.Icc a b) x
        rw [hscale x hx, mul_comm_div]
        exact (hder x hx).1.const_mul _
    · change -(A * (c + L)) * y a = 0 ∧ -(A * (c + L)) * y b = 0
      simp only [hbd.1, hbd.2, mul_zero, and_self]

  have hconst : Eigen p q w a b (-c) false := by
    unfold Eigen
    refine ⟨(fun _ => 1), (fun _ => 0), ?_, ?_, ?_⟩
    · exact ⟨a, ⟨le_rfl, hab.le⟩, one_ne_zero⟩
    · intro x hx
      have hcancel : q x + (-c) * w x = 0 := by
        rw [(hcoeff x hx).2.2]
        ring
      constructor
      · simpa only [zero_div] using hasDerivWithinAt_const x (Set.Icc a b) (1 : ℝ)
      · simpa only [hcancel, neg_zero, zero_mul] using
          hasDerivWithinAt_const x (Set.Icc a b) (0 : ℝ)
    · exact ⟨rfl, rfl⟩

  obtain ⟨j, hj⟩ := (hNeuRange (-c)).mp hconst
  have hN0 : N 0 ≤ -c := by
    rw [← hj]
    exact hN.monotone (Nat.zero_le j)
  have hmem (i : ℕ) : D i ∈ Set.range N := by
    have hpos : 0 < D i := lt_of_lt_of_le hD0 (hD.monotone (Nat.zero_le i))
    exact (hNeuRange (D i)).mp
      (transfer (D i) hpos ((hDirRange (D i)).mpr ⟨i, rfl⟩))

  intro i
  induction i with
  | zero =>
    obtain ⟨k, hk⟩ := hmem 0
    have hn : N 0 < N k := by
      rw [hk]
      exact hN0.trans_lt (lt_trans (neg_lt_zero.mpr hc) hD0)
    have hindex : 0 < k := hN.lt_iff_lt.mp hn
    rw [← hk]
    exact hN.monotone (Nat.succ_le_of_lt hindex)
  | succ i ih =>
    obtain ⟨k, hk⟩ := hmem (i + 1)
    have hs : D i < D (i + 1) := hD (Nat.lt_succ_self i)
    have hn : N (i + 1) < N k := by
      rw [hk]
      exact lt_of_le_of_lt ih hs
    have hindex : i + 1 < k := hN.lt_iff_lt.mp hn
    change N ((i + 1) + 1) ≤ D (i + 1)
    rw [← hk]
    exact hN.monotone (Nat.succ_le_of_lt hindex)
