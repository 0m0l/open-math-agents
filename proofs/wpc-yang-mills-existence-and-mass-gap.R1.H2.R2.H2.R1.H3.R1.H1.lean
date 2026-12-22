import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Filter
open scoped Topology

noncomputable section

/-- Project to a closed disk, leaving coefficients already inside it unchanged. -/
private def clipDisk (b : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ b then z else (b / ‖z‖) • z

private lemma clipDisk_bound {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    ‖clipDisk b z‖ ≤ b := by
  unfold clipDisk
  split
  · assumption
  · rename_i h
    have hz : 0 < ‖z‖ := hb.trans_lt (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ b / ‖z‖),
      div_mul_cancel₀ _ hz.ne']

/-- The sum of squared displacements is at most the scale, uniformly in the
configuration, once the scale is small enough for the given arity and radius. -/
private lemma radius_bound {I : Type} [Fintype I] (M η : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (x : I → Spacetime) (o : Spacetime),
      Hierarchy.Within r M η x o → (∑ k, ‖x k - o‖ ^ 2) ≤ r := by
  let A := (Fintype.card I : ℝ) * M ^ 2
  have ht : Tendsto (fun r : ℝ => A * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := A)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with r hr hrpos
  intro x o hx
  calc
    _ ≤ ∑ _k : I, (M * r) ^ 2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hx.1 k) _
    _ = A * r * r := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; unfold A; ring
    _ ≤ r := mul_le_of_le_one_left (le_of_lt hrpos) (le_of_lt hr)

/-- Keep the original channels and actors. Clip each coefficient to the disk
of radius (sum of squared displacements)^j. This changes no correlation
or reconstruction data. The remainder estimate is a separate hypothesis. -/
theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro g _ _ h
  obtain ⟨C, reg, order, mono, T, conv, recT⟩ := h
  let U : Hierarchy C := { T with
    coefficient := fun a j i x o =>
      clipDisk ((∑ k, ‖x k - o‖ ^ 2) ^ j) (T.coefficient a j i x o) }
  have recU : U.Reconstructed :=
    ⟨recT.wightman, recT.faithful, recT.injective, recT.acts, recT.covers,
      recT.represents, recT.normalized, recT.fullSupport, recT.permutation,
      recT.smooth, recT.characterContinuity, recT.mixture, recT.analytic,
      recT.root, recT.boundary⟩
  refine ⟨C, reg, order, mono, U, conv, recU, ?_⟩
  intro I inst a M η ε _ _ hε j i
  have hw : 0 ≤ U.weight a := by unfold Hierarchy.weight; positivity
  filter_upwards [radius_bound (I := I) M η, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with r hr hrpos hrlt
  intro x o hx
  have hs : 0 ≤ ∑ k, ‖x k - o‖ ^ 2 := by positivity
  calc
    ‖U.coefficient a j i x o‖ ≤ (∑ k, ‖x k - o‖ ^ 2) ^ j :=
      clipDisk_bound (pow_nonneg hs j) (T.coefficient a j i x o)
    _ ≤ r ^ j := pow_le_pow_left₀ hs (hr x o hx) j
    _ = r ^ (j : ℝ) := (Real.rpow_natCast r j).symm
    _ ≤ r ^ ((j : ℝ) - U.weight a - ε) :=
      Real.rpow_le_rpow_of_exponent_ge hrpos (le_of_lt hrlt) (by linarith)
