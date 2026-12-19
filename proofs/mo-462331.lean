import OMAStatements.S_mo_462331

open OMA.S_mo_462331

theorem OMA.solution : type_of% @OMA.S_mo_462331.main := by
  intro T _ f fs _ _ lam _ hcomp hlam t ht
  refine ⟨fun n => lam n t, ?_, ?_⟩
  · exact tendsto_subtype_rng.mpr (hlam.tendsto_at t)
  · by_contra hnot
    apply ht
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hev : ∀ᶠ n in Filter.atTop, ∀ s, dist (f s) (fs n (lam n s)) < ε / 3 :=
      Metric.tendstoUniformly_iff.mp hcomp (ε / 3) (by positivity)
    have hex : ∃ n, (∀ s, dist (f s) (fs n (lam n s)) < ε / 3) ∧
        ContinuousAt (fs n) (lam n t) := by
      by_contra hnone
      push_neg at hnone
      exact hnot (hev.mono fun n hn => hnone n hn)
    rcases hex with ⟨n, hn_dist, hn_cont⟩
    have hgn : ContinuousAt (fun s => fs n (lam n s)) t :=
      hn_cont.comp (lam n).continuous.continuousAt
    have hnear : ∀ᶠ s in nhds t, dist (fs n (lam n s)) (fs n (lam n t)) < ε / 3 :=
      Metric.tendsto_nhds.mp hgn (ε / 3) (by positivity)
    refine hnear.mono fun s hs => ?_
    calc dist (f s) (f t)
        ≤ dist (f s) (fs n (lam n s)) + dist (fs n (lam n s)) (f t) := dist_triangle _ _ _
      _ ≤ dist (f s) (fs n (lam n s)) +
            (dist (fs n (lam n s)) (fs n (lam n t)) + dist (fs n (lam n t)) (f t)) := by
          gcongr
          exact dist_triangle _ _ _
      _ = dist (f s) (fs n (lam n s)) +
            (dist (fs n (lam n s)) (fs n (lam n t)) + dist (f t) (fs n (lam n t))) := by
          rw [dist_comm (fs n (lam n t)) (f t)]
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          have h1 := hn_dist s
          have h2 := hn_dist t
          linarith
      _ = ε := by ring
