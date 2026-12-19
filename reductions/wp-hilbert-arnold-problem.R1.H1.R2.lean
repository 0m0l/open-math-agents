import OMAReductions.R_wp_hilbert_arnold_problem_R1

/-! Split local cyclicity away from equilibria into a compactness question about periods
and a counting question about trajectories on bounded time intervals. A period bound
is existential: a trajectory with a short period also has arbitrarily large periods.
Credit: @mrcoven94. The regular-support formulation is due to @perturbedmuffin. -/

namespace OMA.R_wp_hilbert_arnold_problem_R1_H1_R2

open Set Filter TopologicalSpace
open scoped Topology
open OMA.S_wp_hilbert_arnold_problem

/-- A sequence of cycles converging to a regular compact support cannot
escape every period cutoff: at least one cycle admits a period at most its index. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Parameters n)), IsOpen U → ∀ (F : Family n U)
    (a : Parameters n), a ∈ U → ∀ K : NonemptyCompacts Point,
    (K : Set Point) ⊆ Metric.sphere 0 1 → (∀ x ∈ (K : Set Point), F.field (a, x) ≠ 0) →
    ∀ p : ℕ → Parameters n × NonemptyCompacts Point,
      Tendsto p atTop (𝓝 (a, K)) → (∀ i, (p i).1 ∈ U) →
      (∀ i, IsLimitCycle (fun x => F.field ((p i).1, x)) ((p i).2 : Set Point)) →
      ∃ i : ℕ, ∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ T ≤ (i : ℝ) ∧ Function.Periodic γ T ∧
        (∃ s t, γ s ≠ γ t) ∧ ((p i).2 : Set Point) = range γ ∧
        ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field ((p i).1, γ t)) t

/-- For one fixed time horizon, the number of short cycles is locally bounded
for a generic family at each regular support. The generic set may depend on m. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∀ m : ℕ, ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∀ x ∈ (K : Set Point), F.field (a, x) ≠ 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧ ∀ b ∈ B,
              {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
                (∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ T ≤ (m : ℝ) ∧ Function.Periodic γ T ∧
                  (∃ s t, γ s ≠ γ t) ∧ C = range γ ∧
                  ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t) ∧
                ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

theorem main : H1 → H2 → OMA.R_wp_hilbert_arnold_problem_R1.H1 := by
  classical
  intro compactPeriods boundedTime n U B hU hB hBU
  let _ := smoothTopology n U
  choose O hOpen hCount using boundedTime n U B hU hB hBU
  refine ⟨fun j => O (Nat.unpair j).1 (Nat.unpair j).2, fun j => hOpen _ _, ?_⟩
  intro F hF a ha K hSphere hReg
  let periodAtMost (v : Point → Point) (C : Set Point) (m : ℕ) : Prop :=
    ∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ T ≤ (m : ℝ) ∧ Function.Periodic γ T ∧
      (∃ s t, γ s ≠ γ t) ∧ C = range γ ∧
      ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (v (γ t)) t
  let radius (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have localBound : ∃ m : ℕ, ∀ p : Parameters n × NonemptyCompacts Point,
      p.1 ∈ B → dist p (a, K) < radius m →
      IsLimitCycle (fun x => F.field (p.1, x)) (p.2 : Set Point) →
      periodAtMost (fun x => F.field (p.1, x)) (p.2 : Set Point) m := by
    by_contra! escape
    choose p hpB hpDist hpCycle hpLong using escape
    have hlim : Tendsto p atTop (𝓝 (a, K)) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun i => (hpDist i).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨i, hi⟩ := compactPeriods n U hU F a (hBU ha) K hSphere hReg p hlim
      (fun i => hBU (hpB i)) hpCycle
    exact hpLong i hi
  obtain ⟨m, hm⟩ := localBound
  have hFm (i : ℕ) : F ∈ O m i := by simpa using hF (Nat.pair m i)
  obtain ⟨V, N, hV, haV, hN⟩ := hCount m F hFm a ha K hSphere hReg
  have hr : 0 < radius m := by dsimp [radius]; positivity
  refine ⟨V ∩ Metric.ball (a, K) (radius m), N, hV.inter Metric.isOpen_ball,
    ⟨haV, Metric.mem_ball_self hr⟩, ?_⟩
  intro b hb
  apply le_trans (Set.encard_mono ?_) (hN b hb)
  rintro C ⟨hc, D, hD, hdV, hdBall⟩
  subst C
  exact ⟨hc, hm (b, D) hb hdBall hc, D, rfl, hdV⟩

end OMA.R_wp_hilbert_arnold_problem_R1_H1_R2
