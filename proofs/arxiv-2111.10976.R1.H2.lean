import OMAReductions.R_arxiv_2111_10976_R1

private theorem origin_height_lower (F : Type) [Field F] (m : ℕ) :
    (m : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval (0 : Fin m → F))).height := by
  classical
  -- The kernel grows as each successive variable is set to zero.
  let T (r : ℕ) : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.aeval fun i => if i.val < r then 0 else MvPolynomial.X i
  let P (r : ℕ) := RingHom.ker (T r).toRingHom
  have hprime (r : ℕ) : (P r).IsPrime := RingHom.ker_isPrime (T r).toRingHom
  have hstep (r : ℕ) (hr : r < m) : P r < P (r + 1) := by
    have hc : (T (r + 1)).comp (T r) = T (r + 1) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      by_cases hi : i.val < r
      · simp only [AlgHom.comp_apply, T, MvPolynomial.aeval_X, if_pos hi, map_zero,
          if_pos (Nat.lt_succ_of_lt hi)]
      · simp only [AlgHom.comp_apply, T, MvPolynomial.aeval_X, if_neg hi]
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · intro p hp
      change T r p = 0 at hp
      change T (r + 1) p = 0
      calc
        _ = T (r + 1) (T r p) := (AlgHom.congr_fun hc p).symm
        _ = 0 := by rw [hp, map_zero]
    · intro h
      let i : Fin m := ⟨r, hr⟩
      have hx : MvPolynomial.X i ∈ P (r + 1) := by
        change T (r + 1) (MvPolynomial.X i) = 0
        simp [T, i]
      have hzero := h hx
      change T r (MvPolynomial.X i) = 0 at hzero
      simp [T, i, MvPolynomial.X_ne_zero] at hzero
  have hlower (r : ℕ) (hr : r ≤ m) : (r : ℕ∞) ≤ (P r).height := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt : r < m := by omega
      have := hprime r
      have := hprime (r + 1)
      rw [Nat.cast_succ]
      exact (add_le_add (ih hlt.le) le_rfl).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (hstep r hlt))
  apply (hlower m le_rfl).trans (Ideal.height_mono ?_)
  let o : MvPolynomial (Fin m) F →ₐ[F] F := MvPolynomial.aeval (0 : Fin m → F)
  have hoc : o.comp (T m) = o := by
    ext i
    simp [T, o]
  intro p hp
  change T m p = 0 at hp
  change o p = 0
  calc
    _ = o (T m p) := (AlgHom.congr_fun hoc p).symm
    _ = 0 := by rw [hp, map_zero]

open MvPolynomial in
theorem OMA.solution : OMA.R_arxiv_2111_10976_R1.H2 := by
  classical
  intro F _ hF m k f e he hf hkm
  by_contra hnone
  let I : Ideal (MvPolynomial (Fin m) F) := Ideal.span (Set.range f)
  let M : Ideal (MvPolynomial (Fin m) F) := RingHom.ker (eval (0 : Fin m → F))
  have hM : M.IsPrime := RingHom.ker_isPrime (eval (0 : Fin m → F))
  have hIM : I ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change eval (0 : Fin m → F) (f i) = 0
    rw [eval_zero]
    apply (hf i).coeff_eq_zero
    simpa only [map_zero] using (he i).ne
  have hrad : I.radical = M := by
    refine le_antisymm (hM.radical_le_iff.mpr hIM) ?_
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := F) I]
    intro p hp x hx
    have hxi (i : Fin k) : eval x (f i) = 0 :=
      hx (f i) (Ideal.subset_span (Set.mem_range_self i))
    have hx0 : x = 0 := by
      by_contra h
      exact hnone ⟨x, h, hxi⟩
    subst x
    exact hp
  -- Krull's height theorem bounds this minimal prime by the number of equations.
  have hp : M ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton M
  have hc : (Set.range f).ncard ≤ k := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using Fintype.card_range_le f
  have hu : M.height ≤ (k : ℕ∞) :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range f) hp).trans
      (by exact_mod_cast hc)
  have hm : (m : ℕ∞) ≤ k := (origin_height_lower F m).trans hu
  exact hkm.not_ge (by exact_mod_cast hm)
