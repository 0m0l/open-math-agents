import OMAReductions.R_wp_gnrs_conjecture_R1_H1_R2

-- Credit: @Aeronix-Liu
/-!
The simplex of mixing weights has compact convex image in payoff space.
If that image misses the nonnegative orthant, a strict separating functional
has nonnegative coordinates and contradicts the single-column test.
-/
theorem OMA.solution : OMA.R_wp_gnrs_conjecture_R1_H1_R2.H2 := by
  intro I J _ _ M test
  classical
  let T : (J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    ∑ j, (LinearMap.proj (R := ℝ) j).smulRight (fun i => M i j)
  have evalT (w : J → ℝ) (i : I) : T w i = ∑ j, w j * M i j := by
    simp [T, LinearMap.sum_apply, Finset.sum_apply]
  let K := T '' stdSimplex ℝ J
  let Q := Set.Ici (0 : I → ℝ)
  by_contra fail
  have hd : Disjoint K Q := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨w, hw, rfl⟩ hQ
    exact fail ⟨w, hw.1, hw.2, fun i => evalT w i ▸ hQ i⟩
  obtain ⟨f, u, v, hK, huv, hQ⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ J).linear_image T)
    ((isCompact_stdSimplex ℝ J).image T.continuous_of_finiteDimensional)
    (convex_Ici _) isClosed_Ici hd
  have hv : v < 0 := by simpa using hQ (0 : I → ℝ) (by simp)
  let d (i : I) : ℝ := f (Pi.single i 1)
  have hw (i : I) : 0 ≤ d i := by
    by_contra! h
    let k := (v-1) / d i
    have hk : 0 ≤ k := div_nonneg_of_nonpos (by linarith) h.le
    have hi : (0 : I → ℝ) ≤ Pi.single i 1 := Pi.single_nonneg.mpr zero_le_one
    have hm := hQ (k • Pi.single i (1 : ℝ)) (smul_nonneg hk hi)
    rw [map_smul] at hm
    change v < k * d i at hm
    have he : k * d i = v-1 := div_mul_cancel₀ _ h.ne
    linarith
  obtain ⟨j, hj⟩ := test d hw
  let col := fun i => M i j
  have hcol : col ∈ K := by
    refine ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, ?_⟩
    ext i
    simp [evalT, col, Pi.single_apply]
  have rep : (∑ i, col i • Pi.single i (1 : ℝ)) = col := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have val : f col = ∑ i, d i * M i j := by
    conv_lhs => rw [← rep]
    simp [map_sum, map_smul, d, col, mul_comm]
  have := hK col hcol
  linarith
