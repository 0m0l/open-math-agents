import OMAStatements.S_mo_250911
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250911.main := by
  intro d N f φ hf hφ hsymm _hnorm
  let μ : MeasureTheory.Measure (OMA.S_mo_250911.Config d N) :=
    OMA.S_mo_250911.configMeasure d N
  let ν : MeasureTheory.Measure (Fin N → OMA.S_mo_250911.Phase d) :=
    MeasureTheory.Measure.pi
      (fun _ : Fin N =>
        (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d)))
  let c : ENNReal := (((N + 1 : ℕ) : ENNReal))⁻¹
  let A : ENNReal :=
    ∫⁻ z, φ z * OMA.S_mo_250911.firstMarginal f z
      ∂(MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d))
  change (∫⁻ ω, OMA.S_mo_250911.empirical φ ω ∂μ.withDensity f) = A
  have hterm (i : Fin (N + 1)) :
      Measurable (fun ω : OMA.S_mo_250911.Config d N => φ (ω i) * f ω) :=
    (hφ.comp (measurable_pi_apply i)).mul hf
  have hemp : Measurable (OMA.S_mo_250911.empirical (d := d) (N := N) φ) := by
    unfold OMA.S_mo_250911.empirical
    exact measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ => hφ.comp (measurable_pi_apply i))
  have hS : Measurable (fun ω : OMA.S_mo_250911.Config d N =>
      Finset.univ.sum (fun i : Fin (N + 1) => φ (ω i) * f ω)) := by
    exact Finset.measurable_sum Finset.univ fun i _ => hterm i
  have hcons : Measurable
      (fun p : OMA.S_mo_250911.Phase d × (Fin N → OMA.S_mo_250911.Phase d) =>
        (Fin.cons p.1 p.2 : OMA.S_mo_250911.Config d N)) := by
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (measurable_fst : Measurable
          (fun p : OMA.S_mo_250911.Phase d × (Fin N → OMA.S_mo_250911.Phase d) => p.1))
    · simpa only [Fin.cons_succ, Function.comp_def] using
        ((measurable_pi_apply j).comp measurable_snd :
          Measurable
            (fun p : OMA.S_mo_250911.Phase d × (Fin N → OMA.S_mo_250911.Phase d) => p.2 j))
  have hconsz (z : OMA.S_mo_250911.Phase d) :
      Measurable (fun rest : Fin N → OMA.S_mo_250911.Phase d =>
        (Fin.cons z rest : OMA.S_mo_250911.Config d N)) := by
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (measurable_const : Measurable (fun _ : Fin N → OMA.S_mo_250911.Phase d => z))
    · simpa only [Fin.cons_succ] using
        (measurable_pi_apply j :
          Measurable (fun rest : Fin N → OMA.S_mo_250911.Phase d => rest j))
  have hiter (G : OMA.S_mo_250911.Config d N → ENNReal) (hG : Measurable G) :
      (∫⁻ ω, G ω ∂μ) =
        ∫⁻ z, ∫⁻ rest : Fin N → OMA.S_mo_250911.Phase d,
          G (Fin.cons z rest) ∂ν
          ∂(MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d)) := by
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d) 0
    let H : OMA.S_mo_250911.Phase d × (Fin N → OMA.S_mo_250911.Phase d) → ENNReal :=
      fun p => G (Fin.cons p.1 p.2)
    have hH : Measurable H := hG.comp hcons
    have hp : MeasureTheory.MeasurePreserving e μ
        ((MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d)).prod ν) := by
      simpa only [e, μ, ν, OMA.S_mo_250911.configMeasure, Fin.succAbove_zero] using
        (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (N + 1) =>
            (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d))) 0)
    have he (ω : OMA.S_mo_250911.Config d N) :
        Fin.cons (e ω).1 (e ω).2 = ω := by
      change Fin.cons (ω 0) (fun j => ω (Fin.succAbove 0 j)) = ω
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ, Fin.succAbove_zero]
    have hcomp := hp.lintegral_comp hH
    calc
      (∫⁻ ω, G ω ∂μ) = ∫⁻ ω, H (e ω) ∂μ := by
        apply MeasureTheory.lintegral_congr
        intro ω
        change G ω = G (Fin.cons (e ω).1 (e ω).2)
        rw [he ω]
      _ = ∫⁻ p, H p
          ∂((MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d)).prod ν) :=
        hcomp
      _ = ∫⁻ z, ∫⁻ rest : Fin N → OMA.S_mo_250911.Phase d,
            G (Fin.cons z rest) ∂ν
          ∂(MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d)) := by
        rw [MeasureTheory.lintegral_prod _ hH.aemeasurable]
  have hperm (σ : Equiv.Perm (Fin (N + 1))) :
      MeasureTheory.MeasurePreserving
        (fun ω : OMA.S_mo_250911.Config d N => ω ∘ σ) μ μ := by
    let e : OMA.S_mo_250911.Config d N ≃ᵐ OMA.S_mo_250911.Config d N :=
      MeasurableEquiv.piCongrLeft
        (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d) σ.symm
    have he : (fun ω : OMA.S_mo_250911.Config d N => e ω) =
        (fun ω => ω ∘ σ) := by
      funext ω i
      obtain ⟨j, rfl⟩ := σ.symm.surjective i
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [← he]
    simpa only [e, μ, OMA.S_mo_250911.configMeasure] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (N + 1) =>
          (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d))) σ.symm)
  let g : OMA.S_mo_250911.Config d N → ENNReal := fun ω => φ (ω 0) * f ω
  have hg : Measurable g :=
    (hφ.comp (measurable_pi_apply (0 : Fin (N + 1)))).mul hf
  have hi (i : Fin (N + 1)) :
      (∫⁻ ω, φ (ω i) * f ω ∂μ) = ∫⁻ ω, g ω ∂μ := by
    have h := (hperm (Equiv.swap (0 : Fin (N + 1)) i)).lintegral_comp hg
    simpa only [g, Function.comp_apply, Equiv.swap_apply_left,
      hsymm (Equiv.swap (0 : Fin (N + 1)) i)] using h
  have hpull (z : OMA.S_mo_250911.Phase d) :
      (∫⁻ rest : Fin N → OMA.S_mo_250911.Phase d,
          φ z * f (Fin.cons z rest) ∂ν) =
        φ z * OMA.S_mo_250911.firstMarginal f z := by
    rw [OMA.S_mo_250911.firstMarginal]
    exact MeasureTheory.lintegral_const_mul _ (hf.comp (hconsz z))
  have hg0 : (∫⁻ ω, g ω ∂μ) = A := by
    rw [hiter g hg]
    apply MeasureTheory.lintegral_congr
    intro z
    simpa only [g, Fin.cons_zero] using hpull z
  calc
    (∫⁻ ω, OMA.S_mo_250911.empirical φ ω ∂μ.withDensity f) =
        ∫⁻ ω, c * Finset.univ.sum (fun i : Fin (N + 1) => φ (ω i) * f ω) ∂μ := by
      rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul μ hf hemp]
      apply MeasureTheory.lintegral_congr
      intro ω
      change f ω * (c * Finset.univ.sum (fun i : Fin (N + 1) => φ (ω i))) =
        c * Finset.univ.sum (fun i : Fin (N + 1) => φ (ω i) * f ω)
      calc
        f ω * (c * Finset.univ.sum (fun i : Fin (N + 1) => φ (ω i))) =
            c * (f ω * Finset.univ.sum (fun i : Fin (N + 1) => φ (ω i))) := by
          ac_rfl
        _ = c * Finset.univ.sum (fun i : Fin (N + 1) => f ω * φ (ω i)) := by
          congr 1
          rw [Finset.mul_sum]
        _ = c * Finset.univ.sum (fun i : Fin (N + 1) => φ (ω i) * f ω) := by
          apply congrArg (fun x : ENNReal => c * x)
          apply Finset.sum_congr rfl
          intro i _
          exact mul_comm _ _
    _ = c * Finset.univ.sum
        (fun i : Fin (N + 1) => ∫⁻ ω, φ (ω i) * f ω ∂μ) := by
      rw [MeasureTheory.lintegral_const_mul c hS,
        MeasureTheory.lintegral_finsetSum Finset.univ (fun i _ => hterm i)]
    _ = c * Finset.univ.sum (fun _ : Fin (N + 1) => A) := by
      apply congrArg (fun x : ENNReal => c * x)
      apply Finset.sum_congr rfl
      intro i _
      rw [hi i, hg0]
    _ = A := by
      have h0 : (((N + 1 : ℕ) : ENNReal)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have ht : (((N + 1 : ℕ) : ENNReal)) ≠ ⊤ := ENNReal.natCast_ne_top (N + 1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      change (((N + 1 : ℕ) : ENNReal))⁻¹ * ((N + 1 : ℕ) : ENNReal) * A = A
      rw [ENNReal.inv_mul_cancel h0 ht, one_mul]
