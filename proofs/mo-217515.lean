import OMAStatements.S_mo_217515
import Mathlib

open OMA.S_mo_217515 MeasureTheory Filter Topology NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217515.main) := by
  intro h
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  let f : ℝ≥0 → ℝ := fun t => if 1 ≤ t then 1 else 0
  have hm : Monotone f := fun a b h => by
    simp only [f]; split_ifs <;> first | exact absurd (‹1 ≤ a›.trans h) ‹_› | norm_num
  have hz : IsCadlag fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ) :=
    fun _ _ => ⟨continuousWithinAt_const, fun _ => ⟨_, tendsto_const_nhds⟩⟩
  have hc : IsCadlag fun (t : ℝ≥0) (_ : Unit) => f t := fun _ t => by
    refine ⟨?_, fun _ => ⟨_, hm.tendsto_nhdsLT t⟩⟩
    by_cases ht : 1 ≤ t
    · exact continuousWithinAt_const.congr (fun s hs => if_pos (ht.trans hs)) (if_pos ht)
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (((eventually_lt_nhds (not_le.1 ht)).filter_mono nhdsWithin_le_nhds).mono
          fun s hs => if_neg hs.not_ge) (if_neg ht)
  have hS : IsSemimartingale ℱ (Measure.dirac ()) fun t (_ : Unit) => f t :=
    ⟨stronglyMeasurable_const, fun _ _ => 0, fun t _ => f t,
      ⟨hz, fun _ _ => ⊤, fun _ _ => by simp, fun _ _ _ _ => le_rfl,
        .of_forall fun _ _ => .of_forall fun _ => le_top,
        fun n => martingale_zero ℝ ℱ _⟩,
      fun _ => rfl, fun _ => measurable_const, hc, fun _ => by simp [f],
      fun _ _ => (hm.monotoneOn _).boundedVariationOn (C := 1) fun x _ => by
        simp only [f]; split_ifs <;> simp,
      fun _ _ => by simp [f]⟩
  have hq : ∀ (t : ℝ≥0) (N : ℕ) (p : ℕ → ℝ≥0), p 0 = 0 → p N = t → Monotone p →
      qvSum (fun t (_ : Unit) => f t) p N () = f t := fun t N p h0 hN hp => by
    unfold qvSum
    rw [Finset.sum_congr rfl fun i _ => (show (f (p (i + 1)) - f (p i)) ^ 2 =
      f (p (i + 1)) - f (p i) by
        have := hp (Nat.le_succ i)
        simp only [f]; split_ifs <;> first | exact absurd (‹1 ≤ p i›.trans this) ‹_› | norm_num),
      Finset.sum_range_sub (fun i => f (p i)), hN, h0]
    simp [f]
  have hQ : IsQuadVar (Measure.dirac ()) (fun t (_ : Unit) => f t) fun t _ => f t :=
    fun t δ hδ η hη => ⟨1, one_pos, fun N p h0 hN hp _ => by
      convert (show (Measure.dirac ()) (∅ : Set Unit) < ENNReal.ofReal η by simpa using hη) using 2
      ext ω; cases ω
      simp [hq t N p h0 hN hp, hδ.le]⟩
  obtain ⟨ω, hω⟩ := (h Unit (Measure.dirac ()) ℱ _ _ hS hQ).exists
  have : ∀ᶠ t in atTop, f t / f t = 1 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp [f, ht]
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (this.mono fun _ h => h.symm)) hω)
