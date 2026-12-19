import OMAStatements.S_mo_461106
import Mathlib

open OMA.S_mo_461106
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_461106.main := by
  intro n
  classical
  have hK : IsCompact (closedPolydisc n) := by
    have heq : closedPolydisc n =
        Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) := by
      ext z
      simp [closedPolydisc, dist_zero_right]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hTK : IsCompact (torus n) := by
    have heq : torus n =
        Set.pi Set.univ (fun _ : Fin n => Metric.sphere (0 : ℂ) 1) := by
      ext z
      simp [torus, dist_zero_right]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hTne : (torus n).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    intro i
    simp
  have hopen : IsOpen {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).norm) continuous_const
  have hopenSub : {z : Fin n → ℂ | ∀ i, ‖z i‖ < 1} ⊆ closedPolydisc n := by
    intro z hz i
    exact (hz i).le
  have hscaleStrict : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∀ z ∈ closedPolydisc n, ∀ i, ‖((r : ℂ) • z) i‖ < 1 := by
    intro r hr0 hr1 z hz i
    have hri : ‖(r : ℂ)‖ = r := by
      simp [abs_of_nonneg hr0]
    simp only [Pi.smul_apply, norm_smul, hri]
    calc
      r * ‖z i‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hz i) hr0
      _ = r := mul_one r
      _ < 1 := hr1
  have hscaleInterior : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Set.MapsTo (fun z : Fin n → ℂ => (r : ℂ) • z)
        (closedPolydisc n) (interior (closedPolydisc n)) := by
    intro r hr0 hr1 z hz
    apply interior_maximal hopenSub hopen
    exact hscaleStrict r hr0 hr1 z hz
  have hscaleMem : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∀ z ∈ closedPolydisc n, (r : ℂ) • z ∈ closedPolydisc n := by
    intro r hr0 hr1 z hz
    exact interior_subset (hscaleInterior r hr0 hr1 hz)
  have hnormMem : ∀ z ∈ closedPolydisc n, ‖z‖ ≤ 1 := by
    intro z hz
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact hz
  have hreplace :
      ∀ g : (Fin n → ℂ) → ℂ,
        ContinuousOn g (closedPolydisc n) →
        DifferentiableOn ℂ g (closedPolydisc n) →
        ∀ z ∈ closedPolydisc n, ∀ i : Fin n,
          ∃ u : ℂ, ‖u‖ = 1 ∧ ‖g z‖ ≤ ‖g (Function.update z i u)‖ := by
    intro g hgc hgd z hz i
    have hupd : ∀ t : ℂ, ‖t‖ ≤ 1 →
        Function.update z i t ∈ closedPolydisc n := by
      intro t ht j
      by_cases hji : j = i
      · subst j
        simpa using ht
      · simpa [Function.update_of_ne hji] using hz j
    have hφc : Continuous (fun t : ℂ => Function.update z i t) := by
      refine continuous_pi fun j => ?_
      by_cases hji : j = i
      · subst j
        simpa using
          (continuous_id' : Continuous fun t : ℂ => t)
      · simp only [Function.update_of_ne hji]
        exact continuous_const
    have hφd : Differentiable ℂ (fun t : ℂ => Function.update z i t) := by
      refine differentiable_pi.2 fun j => ?_
      by_cases hji : j = i
      · subst j
        simpa using
          (differentiable_id : Differentiable ℂ fun t : ℂ => t)
      · simp only [Function.update_of_ne hji]
        exact differentiable_const (z j)
    have hc : ContinuousOn (fun t : ℂ => g (Function.update z i t))
        (Metric.closedBall (0 : ℂ) 1) := by
      apply hgc.comp hφc.continuousOn
      intro t ht
      apply hupd
      simpa [dist_zero_right] using ht
    have hd : DifferentiableOn ℂ (fun t : ℂ => g (Function.update z i t))
        (Metric.ball (0 : ℂ) 1) := by
      apply hgd.comp hφd.differentiableOn
      intro t ht
      apply hupd
      have ht' : ‖t‖ < 1 := by
        simpa [dist_zero_right] using ht
      exact ht'.le
    by_cases hzi : ‖z i‖ = 1
    · refine ⟨z i, hzi, ?_⟩
      simp
    · have hzlt : ‖z i‖ < 1 := lt_of_le_of_ne (hz i) hzi
      have hsph : (Metric.sphere (0 : ℂ) 1).Nonempty := by
        refine ⟨1, ?_⟩
        simp
      have hsphsub : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 := by
        intro t ht
        have ht' : ‖t‖ = 1 := by
          simpa [dist_zero_right] using ht
        simpa [dist_zero_right, ht']
      obtain ⟨u, hu, humax⟩ :=
        (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hsph (hc.norm.mono hsphsub)
      have huNorm : ‖u‖ = 1 := by
        simpa [dist_zero_right] using hu
      refine ⟨u, huNorm, ?_⟩
      have hcl : ContinuousOn (fun t : ℂ => g (Function.update z i t))
          (closure (Metric.ball (0 : ℂ) 1)) := by
        exact hc.mono
          (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
      have hfront : ∀ t ∈ frontier (Metric.ball (0 : ℂ) 1),
          ‖g (Function.update z i t)‖ ≤ ‖g (Function.update z i u)‖ := by
        intro t ht
        apply humax
        have htclosed : t ∈ Metric.closedBall (0 : ℂ) 1 :=
          closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
            (frontier_subset_closure ht)
        have ht_not : t ∉ Metric.ball (0 : ℂ) 1 := by
          intro htb
          apply ht.2
          rwa [Metric.isOpen_ball.interior_eq]
        have ht_norm : ‖t‖ = 1 := by
          apply le_antisymm
          · simpa [dist_zero_right] using htclosed
          · by_contra! hlt
            apply ht_not
            simpa [dist_zero_right] using hlt
        simpa [dist_zero_right] using ht_norm
      have hzball : z i ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [dist_zero_right] using hzlt
      have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
        Metric.isBounded_ball ⟨hd, hcl⟩ hfront (subset_closure hzball)
      simpa using hm
  have hupd_of_mem : ∀ (w : Fin n → ℂ), w ∈ closedPolydisc n →
      ∀ i : Fin n, ∀ u : ℂ, ‖u‖ = 1 →
        Function.update w i u ∈ closedPolydisc n := by
    intro w hw i u hu j
    by_cases hji : j = i
    · subst j
      simpa [hu]
    · simpa [Function.update_of_ne hji] using hw j
  have hstrong :
      ∀ g : (Fin n → ℂ) → ℂ,
        ContinuousOn g (closedPolydisc n) →
        DifferentiableOn ℂ g (closedPolydisc n) →
        ∀ z ∈ closedPolydisc n,
          ∃ w ∈ torus n, ‖g z‖ ≤ ‖g w‖ := by
    intro g hgc hgd
    have hfin : ∀ s : Finset (Fin n), ∀ z ∈ closedPolydisc n,
        ∃ w ∈ closedPolydisc n,
          (∀ j ∈ s, ‖w j‖ = 1) ∧ ‖g z‖ ≤ ‖g w‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro z hz
          exact ⟨z, hz, by simp, le_rfl⟩
      | @insert i s hi ih =>
          intro z hz
          obtain ⟨w, hw, hunit, hle⟩ := ih z hz
          obtain ⟨u, hu, hule⟩ := hreplace g hgc hgd w hw i
          refine ⟨Function.update w i u, hupd_of_mem w hw i u hu, ?_, ?_⟩
          · intro j hj
            rw [Finset.mem_insert] at hj
            rcases hj with rfl | hj
            · simpa using hu
            · have hji : j ≠ i := by
                intro h
                subst j
                exact hi hj
              simpa [Function.update_of_ne hji] using hunit j hj
          · exact hle.trans hule
    intro z hz
    obtain ⟨w, hw, hunit, hle⟩ := hfin Finset.univ z hz
    refine ⟨w, ?_, hle⟩
    intro i
    exact hunit i (Finset.mem_univ i)
  have hTboundary : IsBoundary n (torus n) := by
    constructor
    · intro z hz i
      exact (hz i).le
    · intro f hf
      change ContinuousOn f (closedPolydisc n) ∧
        DifferentiableOn ℂ f (interior (closedPolydisc n)) at hf
      rcases hf with ⟨hfc, hfd⟩
      have hscaled : ∀ r : ℝ, 0 ≤ r → r < 1 →
          ∀ z ∈ closedPolydisc n,
            ∃ w ∈ torus n, ‖f ((r : ℂ) • z)‖ ≤ ‖f ((r : ℂ) • w)‖ := by
        intro r hr0 hr1 z hz
        have hmc : Set.MapsTo (fun p : Fin n → ℂ => (r : ℂ) • p)
            (closedPolydisc n) (closedPolydisc n) := by
          intro p hp
          exact hscaleMem r hr0 hr1 p hp
        have hgc : ContinuousOn (fun p => f ((r : ℂ) • p)) (closedPolydisc n) := by
          exact hfc.comp (by fun_prop) hmc
        have hgd : DifferentiableOn ℂ (fun p => f ((r : ℂ) • p))
            (closedPolydisc n) := by
          exact hfd.comp (by fun_prop) (hscaleInterior r hr0 hr1)
        exact hstrong (fun p => f ((r : ℂ) • p)) hgc hgd z hz
      obtain ⟨y, hyT, hymax⟩ :=
        hTK.exists_isMaxOn hTne (hfc.mono (fun z hz i => (hz i).le)).norm
      have huc : UniformContinuousOn f (closedPolydisc n) :=
        hK.uniformContinuousOn_of_continuous hfc
      have hfinal : ∀ z ∈ closedPolydisc n, ‖f z‖ ≤ ‖f y‖ := by
        intro z hz
        have heps : ∀ ε : ℝ, 0 < ε → ‖f z‖ ≤ ‖f y‖ + ε := by
          intro ε hε
          obtain ⟨δ, hδ, hstep⟩ :=
            Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
          let d := min (δ / 2) (1 / 2)
          let r := 1 - d
          have hdpos : 0 < d := by
            dsimp [d]
            exact lt_min (half_pos hδ) (by norm_num)
          have hdhalf : d ≤ 1 / 2 := by
            exact min_le_right _ _
          have hr0 : 0 ≤ r := by
            dsimp [r]
            linarith
          have hr1 : r < 1 := by
            dsimp [r]
            linarith
          have hdδ : d < δ := by
            have hle : d ≤ δ / 2 := min_le_left _ _
            linarith
          have hrd : 1 - r = d := by
            dsimp [r]
            ring
          have hdistScale : ∀ p ∈ closedPolydisc n,
              dist ((r : ℂ) • p) p ≤ 1 - r := by
            intro p hp
            have heq : (r : ℂ) • p - p = ((r : ℂ) - 1) • p := by
              rw [sub_smul, one_smul]
            have hscalar : ‖(r : ℂ) - 1‖ = 1 - r := by
              have hrc : (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) := by
                push_cast
                ring
              rw [hrc, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonpos (sub_nonpos.mpr hr1.le)]
              ring
            rw [dist_eq_norm, heq, norm_smul, hscalar]
            calc
              (1 - r) * ‖p‖ ≤ (1 - r) * 1 :=
                mul_le_mul_of_nonneg_left (hnormMem p hp) (by linarith)
              _ = 1 - r := mul_one _
          obtain ⟨w, hwT, hwle⟩ := hscaled r hr0 hr1 z hz
          have hw : w ∈ closedPolydisc n := fun i => (hwT i).le
          have hrz : (r : ℂ) • z ∈ closedPolydisc n := hscaleMem r hr0 hr1 z hz
          have hrw : (r : ℂ) • w ∈ closedPolydisc n := hscaleMem r hr0 hr1 w hw
          have hzd : dist ((r : ℂ) • z) z < δ := by
            exact (hdistScale z hz).trans_lt (by rw [hrd]; exact hdδ)
          have hwd : dist ((r : ℂ) • w) w < δ := by
            exact (hdistScale w hw).trans_lt (by rw [hrd]; exact hdδ)
          have hzf : dist (f z) (f ((r : ℂ) • z)) < ε / 2 := by
            rw [dist_comm]
            exact hstep ((r : ℂ) • z) hrz z hz hzd
          have hwf := hstep ((r : ℂ) • w) hrw w hw hwd
          have htriz :
              ‖f z‖ ≤ ‖f ((r : ℂ) • z)‖ + dist (f z) (f ((r : ℂ) • z)) := by
            rw [dist_eq_norm]
            calc
              ‖f z‖ = ‖(f z - f ((r : ℂ) • z)) + f ((r : ℂ) • z)‖ := by
                rw [sub_add_cancel]
              _ ≤ ‖f z - f ((r : ℂ) • z)‖ + ‖f ((r : ℂ) • z)‖ :=
                norm_add_le _ _
              _ = ‖f ((r : ℂ) • z)‖ + ‖f z - f ((r : ℂ) • z)‖ :=
                add_comm _ _
          have htriw :
              ‖f ((r : ℂ) • w)‖ ≤ ‖f w‖ + dist (f ((r : ℂ) • w)) (f w) := by
            rw [dist_eq_norm]
            calc
              ‖f ((r : ℂ) • w)‖ =
                  ‖(f ((r : ℂ) • w) - f w) + f w‖ := by
                rw [sub_add_cancel]
              _ ≤ ‖f ((r : ℂ) • w) - f w‖ + ‖f w‖ :=
                norm_add_le _ _
              _ = ‖f w‖ + ‖f ((r : ℂ) • w) - f w‖ :=
                add_comm _ _
          have hwy : ‖f w‖ ≤ ‖f y‖ := hymax hwT
          linarith
        by_contra hnot
        have hpos : 0 < ‖f z‖ - ‖f y‖ := sub_pos.mpr (lt_of_not_ge hnot)
        have hh := heps ((‖f z‖ - ‖f y‖) / 2) (half_pos hpos)
        linarith
      intro z hz
      have hbdd : BddAbove ((fun w : Fin n → ℂ => ‖f w‖) '' torus n) := by
        refine ⟨‖f y‖, ?_⟩
        rintro b ⟨w, hw, rfl⟩
        exact hymax hw
      calc
        ‖f z‖ ≤ ‖f y‖ := hfinal z hz
        _ ≤ sSup ((fun w : Fin n → ℂ => ‖f w‖) '' torus n) :=
          le_csSup hbdd ⟨y, hyT, rfl⟩
  have hcontain : ∀ E : Set (Fin n → ℂ), IsClosed E → IsBoundary n E →
      torus n ⊆ E := by
    intro E hEc hB w hwT
    have hw : w ∈ closedPolydisc n := fun i => (hwT i).le
    have hw0 : ∀ i, w i ≠ 0 := by
      intro i hi
      have hh := hwT i
      simp [hi] at hh
    have hfactorLe : ∀ a p : ℂ, ‖a‖ = 1 → ‖p‖ ≤ 1 →
        ‖(1 + p / a) / 2‖ ≤ 1 := by
      intro a p ha hp
      have hq : ‖p / a‖ ≤ 1 := by
        simp [norm_div, ha, hp]
      rw [norm_div]
      have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [htwo]
      have ht := norm_add_le (1 : ℂ) (p / a)
      simp only [norm_one] at ht
      linarith
    have hnormsq : ∀ q : ℂ, ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      intro q
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, pow_two]
    have hfactorLt : ∀ a p : ℂ, ‖a‖ = 1 → ‖p‖ ≤ 1 → p ≠ a →
        ‖(1 + p / a) / 2‖ < 1 := by
      intro a p ha hp hpa
      have ha0 : a ≠ 0 := by
        intro h
        simp [h] at ha
      have hq : ‖p / a‖ ≤ 1 := by
        simp [norm_div, ha, hp]
      have hq1 : p / a ≠ 1 := by
        intro h
        exact hpa ((div_eq_one_iff_eq ha0).mp h)
      let q := p / a
      have hqs : q.re ^ 2 + q.im ^ 2 ≤ 1 := by
        rw [← hnormsq q]
        dsimp [q]
        nlinarith [norm_nonneg (p / a)]
      have hqre : q.re < 1 := by
        by_contra! hre
        have himsq : q.im ^ 2 = 0 := by
          nlinarith [sq_nonneg q.re, sq_nonneg q.im]
        have him : q.im = 0 := (sq_eq_zero_iff).mp himsq
        have hreq : q.re = 1 := by
          nlinarith [sq_nonneg q.im]
        apply hq1
        apply Complex.ext
        · simpa [q] using hreq
        · simpa [q] using him
      have hb : ‖(1 + q) / 2‖ ^ 2 =
          (1 + 2 * q.re + (q.re ^ 2 + q.im ^ 2)) / 4 := by
        rw [hnormsq]
        simp [Complex.div_re, Complex.div_im]
        ring
      have hblt : ‖(1 + q) / 2‖ ^ 2 < 1 := by
        rw [hb]
        nlinarith
      change ‖(1 + q) / 2‖ < 1
      nlinarith [norm_nonneg ((1 + q) / 2)]
    let g : (Fin n → ℂ) → ℂ := fun p => ∏ j, (1 + p j / w j) / 2
    have hg : g ∈ A n := by
      change HolomorphicOnInterior n g
      constructor
      · exact (by fun_prop : Continuous g).continuousOn
      · exact (by fun_prop : Differentiable ℂ g).differentiableOn
    have hgw : g w = 1 := by
      have hterm : ∀ j : Fin n, (1 + w j / w j) / 2 = 1 := by
        intro j
        rw [div_self (hw0 j)]
        norm_num
      simp only [g, hterm, Finset.prod_const_one]
    have hgLt : ∀ p ∈ closedPolydisc n, p ≠ w → ‖g p‖ < 1 := by
      intro p hp hpw
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hpw
      have hjlt : ‖(1 + p j / w j) / 2‖ < 1 :=
        hfactorLt (w j) (p j) (hwT j) (hp j) hj
      simp only [g, norm_prod]
      have hrest : ∏ k ∈ Finset.univ.erase j, ‖(1 + p k / w k) / 2‖ ≤ 1 := by
        apply Finset.prod_le_one
        · intro k hk
          exact norm_nonneg _
        · intro k hk
          exact hfactorLe (w k) (p k) (hwT k) (hp k)
      calc
        ∏ k, ‖(1 + p k / w k) / 2‖ =
            ‖(1 + p j / w j) / 2‖ *
              ∏ k ∈ Finset.univ.erase j, ‖(1 + p k / w k) / 2‖ :=
          (Finset.mul_prod_erase Finset.univ
            (fun k => ‖(1 + p k / w k) / 2‖) (Finset.mem_univ j)).symm
        _ ≤ ‖(1 + p j / w j) / 2‖ * 1 :=
          mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
        _ = ‖(1 + p j / w j) / 2‖ := mul_one _
        _ < 1 := hjlt
    by_contra hwE
    have hEne : E.Nonempty := by
      by_contra hne
      have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hh := hB.2 g hg w hw
      norm_num [he, hgw] at hh
    have hEK : IsCompact E := hK.of_isClosed_subset hEc hB.1
    obtain ⟨x, hxE, hxmax⟩ :=
      hEK.exists_isMaxOn hEne (by fun_prop : ContinuousOn (fun p => ‖g p‖) E)
    have hx : x ∈ closedPolydisc n := hB.1 hxE
    have hxw : x ≠ w := by
      intro h
      subst x
      exact hwE hxE
    have hxlt : ‖g x‖ < 1 := hgLt x hx hxw
    have hineq := hB.2 g hg w hw
    have hone : (1 : ℝ) ≤ sSup ((fun p : Fin n → ℂ => ‖g p‖) '' E) := by
      simpa [hgw] using hineq
    have hsuple : sSup ((fun p : Fin n → ℂ => ‖g p‖) '' E) ≤ ‖g x‖ := by
      apply csSup_le (hEne.image _)
      rintro b ⟨p, hp, rfl⟩
      exact hxmax hp
    linarith
  rw [ShilovBoundary]
  ext z
  constructor
  · intro hz
    exact Set.mem_sInter.mp hz (torus n) ⟨hTK.isClosed, hTboundary⟩
  · intro hz
    apply Set.mem_sInter.mpr
    intro E hE
    exact hcontain E hE.1 hE.2 hz
