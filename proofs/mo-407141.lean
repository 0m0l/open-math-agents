import OMAStatements.S_mo_407141
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X245w1B

/-- No small subgroups: an element whose multiples all lie in `q (ball 0 r)` is zero. -/
theorem nss {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup Y]
    (q : V →+ Y) (r : ℝ) (hinj : Set.InjOn q (Metric.ball 0 (2*r)))
    (y : Y) (hy : ∀ n : ℕ, n • y ∈ q '' Metric.ball 0 r) : y = 0 := by
  obtain ⟨v, hv, hqv⟩ := hy 1
  rw [one_smul] at hqv
  subst hqv
  have hvr : ‖v‖ < r := by simpa using hv
  have key : ∀ n : ℕ, ‖(n : ℝ) • v‖ < r := by
    intro n
    induction n with
    | zero => simpa using (norm_nonneg v).trans_lt hvr
    | succ n ih =>
      obtain ⟨w, hw, hqw⟩ := hy (n + 1)
      have hw' : ‖w‖ < r := by simpa using hw
      have h1 : w = ((n : ℝ) • v) + v := by
        apply hinj
        · simp only [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg w]
        · simp only [Metric.mem_ball, dist_zero_right]
          calc ‖(n : ℝ) • v + v‖ ≤ ‖(n : ℝ) • v‖ + ‖v‖ := norm_add_le _ _
            _ < r + r := by linarith
            _ = 2 * r := by ring
        · rw [hqw, map_add, succ_nsmul]
          congr 1
          obtain ⟨u, hu, hqu⟩ := hy n
          have hu' : ‖u‖ < r := by simpa using hu
          have : u = (n : ℝ) • v := by
            apply hinj
            · simp only [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg u]
            · simp only [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg u]
            · rw [hqu]
              rw [show ((n : ℝ) • v) = (n • v : V) from (Nat.cast_smul_eq_nsmul ℝ n v)]
              rw [map_nsmul]
          rw [← this, hqu]
      push_cast
      rw [add_smul, one_smul, ← h1]
      exact hw'
  by_contra hne
  have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero q)
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨n, hn⟩ := exists_nat_gt (r / ‖v‖)
  have := key n
  rw [norm_smul, Real.norm_natCast] at this
  rw [div_lt_iff₀ hpos] at hn
  linarith

theorem solve : ∀ (V X Y S : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [TopologicalSpace S] (q : V →+ Y) (r : ℝ), 0 < r → IsOpenMap q →
    Set.InjOn q (Metric.ball 0 (2*r)) →
    ∀ f : S → X →+ Y, Continuous (fun p : S × X => f p.1 p.2) →
      IsLocallyConstant f ∧ (PreconnectedSpace S → ∀ s t, f s = f t) := by
  intro V X Y S _ _ _ _ _ _ _ _ _ q r hr hopen hinj f hf
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s0
    set N : Set Y := q '' Metric.ball 0 r
    have hN : IsOpen N := hopen _ Metric.isOpen_ball
    have h0N : (0 : Y) ∈ N := ⟨0, by simpa using hr, map_zero q⟩
    have hg : Continuous (fun p : S × X => f p.1 p.2 - f s0 p.2) :=
      hf.sub (hf.comp (continuous_const.prodMk continuous_snd))
    have hev : ∀ x ∈ (Set.univ : Set X),
        ∀ᶠ z : S × X in 𝓝 (s0, x), f z.1 z.2 - f s0 z.2 ∈ N := by
      intro x _
      apply hg.continuousAt.preimage_mem_nhds
      apply hN.mem_nhds
      simpa using h0N
    have := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun s x => f s x - f s0 x ∈ N) hev
    filter_upwards [this] with s hs
    ext x
    have hy : ∀ n : ℕ, n • (f s x - f s0 x) ∈ N := by
      intro n
      have := hs (n • x) trivial
      simpa [map_nsmul, smul_sub] using this
    exact sub_eq_zero.mp (nss q r hinj _ hy)
  exact ⟨hlc, fun _ s t => hlc.apply_eq_of_preconnectedSpace s t⟩

end OMA.X245w1B

theorem OMA.solution : type_of% @OMA.S_mo_407141.main := OMA.X245w1B.solve
