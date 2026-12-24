import OMAStatements.S_mo_90405

/-!
Source: https://mathoverflow.net/questions/90405
Credit: @Kay0k1

Discrete direct-limit criterion in finite Schur multiplier tests. Take
successive quotients of one group with every limit relation eventually
valid. If for each finite approximation request the stage multipliers
can be supported on images of one fixed finite set, the same Schur
bound passes to the limit. Compactness extracts coefficients; each
finite matrix test uses only finitely many eventual relations. Uniform
support control is extra, not inferred from the constants alone.
-/

open OMA.S_mo_90405

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_90405.main := by
  intro G Q _ _ q hq H _ p he hr M F S hs ε _ h
  choose φ hφ using h
  choose r hq' using hq
  let f : ℕ → Q → ℂ := fun k y => φ k (p k (r y))
  let B := Set.pi Set.univ (fun _ : Q => Metric.closedBall (0 : ℂ) M)
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hf (k) : f k ∈ B := by
    intro y _
    simpa [Metric.mem_closedBall, f] using (hφ k).2.1 (p k (r y))
  obtain ⟨ψ,_,hc⟩ := hB.exists_mapClusterPt_of_frequently
    (show ∃ᶠ k in atTop, f k ∈ B from (Filter.Eventually.of_forall hf).frequently)
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  let L : Filter ℕ := U
  have lim (x : G) : Tendsto (fun k => φ k (p k x)) L (𝓝 (ψ (q x))) := by
    apply ((tendsto_pi_nhds.mp ht) (q x)).congr'
    filter_upwards [(he _ _ (hq' (q x))).filter_mono hU] with k hk
    exact congrArg (φ k) hk
  refine ⟨ψ, ?_, (hs.image q).subset ?_, ?_⟩
  · intro n x A hA u
    refine le_of_tendsto (x := L) ?_ (Filter.Eventually.of_forall fun k =>
      (hφ k).1 n (fun i => p k (r (x i))) A hA u)
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.pow
    apply Tendsto.norm
    apply tendsto_finsetSum
    intro j _
    have t := lim ((r (x i))⁻¹ * r (x j))
    simp only [map_mul, map_inv, hq'] at t
    exact (t.mul_const _).mul_const _
  · intro y hy
    by_contra hn
    have hz : ∀ k, f k y = 0 := by
      intro k
      by_contra hne
      obtain ⟨z,hz,eq⟩ := (hφ k).2.2.2 (show p k (r y) ∈ Function.support (φ k) from hne)
      exact hn ⟨z,hz,(hr k _ _ eq).trans (hq' y)⟩
    exact hy (tendsto_nhds_unique (tendsto_pi_nhds.mp ht y)
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => (hz k).symm)))
  · intro x hx
    exact le_of_tendsto ((lim x).sub_const 1).norm
      (Filter.Eventually.of_forall fun k => (hφ k).2.2.1 x hx)
