import OMAStatements.S_mo_463100
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_463100.main := by
  let P2 := Projectivization ℂ (Fin 3 → ℂ)
  let P1 := Projectivization ℂ (Fin 2 → ℂ)
  let q2 : {x : Fin 3 → ℂ // x ≠ 0} → P2 := fun v => Projectivization.mk ℂ v.1 v.2
  let q1 : {x : Fin 2 → ℂ // x ≠ 0} → P1 := fun w => Projectivization.mk ℂ w.1 w.2
  let tP2 : TopologicalSpace P2 := TopologicalSpace.coinduced q2 inferInstance
  let tP1 : TopologicalSpace P1 := TopologicalSpace.coinduced q1 inferInstance
  letI := tP2
  letI := tP1
  have hcont_q2 : Continuous q2 := continuous_coinduced_rng
  have hcont_q1 : Continuous q1 := continuous_coinduced_rng
  have hopen_mk : ∀ n : ℕ,
      letI : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
        TopologicalSpace.coinduced
          (fun v : {x : Fin n → ℂ // x ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance
      IsOpenMap (fun v : {x : Fin n → ℂ // x ≠ 0} => Projectivization.mk ℂ v.1 v.2) := by
    intro n
    letI : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
      TopologicalSpace.coinduced
        (fun v : {x : Fin n → ℂ // x ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance
    let q : {x : Fin n → ℂ // x ≠ 0} → Projectivization ℂ (Fin n → ℂ) :=
      fun v => Projectivization.mk ℂ v.1 v.2
    intro U hU
    rw [isOpen_coinduced]
    have heq : q ⁻¹' (q '' U) =
        ⋃ a : ℂˣ, (fun v : {x : Fin n → ℂ // x ≠ 0} =>
          (⟨a.1 • v.1, smul_ne_zero a.ne_zero v.2⟩ : {x : Fin n → ℂ // x ≠ 0})) ⁻¹' U := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨u, hu, huv⟩
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ u.1 v.1 u.2 v.2).mp huv
        refine ⟨a, ?_⟩
        convert hu using 1
        exact Subtype.ext ha
      · rintro ⟨a, ha⟩
        refine ⟨⟨a.1 • v.1, smul_ne_zero a.ne_zero v.2⟩, ha, ?_⟩
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨a, rfl⟩
    rw [heq]
    refine isOpen_iUnion fun (a : ℂˣ) => hU.preimage ?_
    have hc : Continuous (fun v : {x : Fin n → ℂ // x ≠ 0} => a.1 • v.1) :=
      (continuous_const_smul a.1).comp continuous_subtype_val
    exact hc.subtype_mk (fun v => smul_ne_zero a.ne_zero v.2)
  have hopen_q2 : IsOpenMap q2 := hopen_mk 3
  have hopen_q1 : IsOpenMap q1 := hopen_mk 2
  have hcompact_P : ∀ n : ℕ,
      letI : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
        TopologicalSpace.coinduced
          (fun v : {x : Fin n → ℂ // x ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance
      CompactSpace (Projectivization ℂ (Fin n → ℂ)) := by
    intro n
    letI : TopologicalSpace (Projectivization ℂ (Fin n → ℂ)) :=
      TopologicalSpace.coinduced
        (fun v : {x : Fin n → ℂ // x ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance
    let S : Set (Fin n → ℂ) := Metric.sphere 0 1
    have hSc : IsCompact S := isCompact_sphere 0 1
    haveI : CompactSpace S := isCompact_iff_compactSpace.mp hSc
    have hne : ∀ x : S, x.1 ≠ 0 := by
      intro x hx
      have h1 : ‖x.1‖ = 1 := by simpa [S, Metric.mem_sphere] using x.2
      rw [hx, norm_zero] at h1
      norm_num at h1
    let φ : S → Projectivization ℂ (Fin n → ℂ) := fun x => Projectivization.mk ℂ x.1 (hne x)
    have hφ_cont : Continuous φ :=
      continuous_coinduced_rng.comp (continuous_subtype_val.subtype_mk _)
    have hφ_surj : Function.Surjective φ := by
      intro p
      have hpos : 0 < ‖p.rep‖ := norm_pos_iff.mpr p.rep_nonzero
      let x : Fin n → ℂ := ((‖p.rep‖ : ℂ)⁻¹) • p.rep
      have hxS : x ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, x, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact inv_mul_cancel₀ hpos.ne'
      refine ⟨⟨x, hxS⟩, ?_⟩
      conv_rhs => rw [← Projectivization.mk_rep p]
      exact (Projectivization.mk_eq_mk_iff ℂ x p.rep _ _).mpr
        ⟨Units.mk0 (‖p.rep‖ : ℂ)⁻¹ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')), rfl⟩
    refine ⟨by
      rw [← Set.range_eq_univ.mpr hφ_surj]
      exact isCompact_range hφ_cont⟩
  have hcompP2 : CompactSpace P2 := hcompact_P 3
  have hcompP1 : CompactSpace P1 := hcompact_P 2
  have hBl_iff : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0) (w : Fin 2 → ℂ) (hw : w ≠ 0),
      (Projectivization.mk ℂ v hv).rep 1 * (Projectivization.mk ℂ w hw).rep 0 =
        (Projectivization.mk ℂ v hv).rep 2 * (Projectivization.mk ℂ w hw).rep 1 ↔
      v 1 * w 0 = v 2 * w 1 := by
    intro v hv w hw
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
    obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
    rw [← ha, ← hb]
    simp only [Pi.smul_apply, smul_eq_mul, Units.smul_def]
    have hab : (a.1 * b.1) ≠ 0 := mul_ne_zero a.ne_zero b.ne_zero
    constructor
    · intro h
      have h' : (a.1 * b.1) * (v 1 * w 0) = (a.1 * b.1) * (v 2 * w 1) := by
        linear_combination h
      exact mul_left_cancel₀ hab h'
    · intro h; linear_combination (a.1 * b.1) * h
  let eqBl : P2 × P1 → Prop := fun qr =>
    qr.1.rep 1 * qr.2.rep 0 = qr.1.rep 2 * qr.2.rep 1
  let Bl : Set (P2 × P1) := {qr | eqBl qr}
  have hclosed_Bl : IsClosed Bl := by
    rw [← isOpen_compl_iff]
    let f : {x : Fin 3 → ℂ // x ≠ 0} × {x : Fin 2 → ℂ // x ≠ 0} → P2 × P1 :=
      Prod.map q2 q1
    have hf_open : IsOpenMap f := hopen_q2.prodMap hopen_q1
    have hf_surj : Function.Surjective f := fun ⟨p, r⟩ =>
      ⟨(⟨p.rep, p.rep_nonzero⟩, ⟨r.rep, r.rep_nonzero⟩), by
        simp [f, q2, q1, Projectivization.mk_rep]⟩
    have hpre_open : IsOpen (f ⁻¹' Blᶜ) := by
      have heq : f ⁻¹' Blᶜ =
          {vw | vw.1.1 1 * vw.2.1 0 ≠ vw.1.1 2 * vw.2.1 1} := by
        ext ⟨v, w⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Bl, eqBl, f,
          Prod.map_apply, q2, q1, not_iff_not]
        exact hBl_iff v.1 v.2 w.1 w.2
      rw [heq]
      refine isOpen_ne_fun ?_ ?_
      · exact ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
      · exact ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))
    rw [← Set.image_preimage_eq Blᶜ hf_surj]
    exact hf_open _ hpre_open
  have hcomp_Bl : IsCompact Bl := hclosed_Bl.isCompact
  let e2 : ℂ × ℂ → Fin 3 → ℂ := fun p => ![p.1, p.2, 1]
  let e1 : ℂ × ℂ → Fin 2 → ℂ := fun p => ![1, p.2]
  have he2_ne : ∀ p : ℂ × ℂ, e2 p ≠ 0 := fun p h => by
    have := congrFun h 2; simp [e2] at this
  have he1_ne : ∀ p : ℂ × ℂ, e1 p ≠ 0 := fun p h => by
    have := congrFun h 0; simp [e1] at this
  have hne_pair1 : ∀ c : ℂ, (![c, 1] : Fin 2 → ℂ) ≠ 0 := fun c h => by
    have h1 := congrFun h (1 : Fin 2)
    simp at h1
  let ptInf : P2 := Projectivization.mk ℂ ![1, 0, 0] (by
    intro h; have := congrFun h 0; norm_num at this)
  let ι1 : ℂ × ℂ → P2 := fun p => q2 ⟨e2 p, he2_ne p⟩
  let ι2 : ℂ × ℂ → P2 × P1 := fun p => (ι1 p, q1 ⟨e1 p, he1_ne p⟩)
  have hι1_inj : Function.Injective ι1 := by
    intro p q h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ (e2 p) (e2 q) _ _).mp h
    have h2 : a.1 = 1 := by simpa [e2, Units.smul_def] using congrFun ha 2
    have h0 : p.1 = q.1 := by
      have := congrFun ha 0; simp [e2, Units.smul_def, h2] at this; exact this.symm
    have h1 : p.2 = q.2 := by
      have := congrFun ha 1; simp [e2, Units.smul_def, h2] at this; exact this.symm
    exact Prod.ext h0 h1
  have hι1_cont : Continuous ι1 := by
    refine hcont_q2.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hmem_ι2 : ∀ p : ℂ × ℂ, ι2 p ∈ Bl := fun p => by
    dsimp only [Bl, eqBl, ι2, ι1, q2, q1, Set.mem_ofPred_eq]
    rw [hBl_iff]
    simp [e2, e1]
  let ι2Bl : ℂ × ℂ → Bl := fun p => ⟨ι2 p, hmem_ι2 p⟩
  have hι2_inj : Function.Injective ι2Bl := fun _ _ h =>
    hι1_inj (congrArg (fun x : Bl => x.1.1) h)
  have hι2_cont : Continuous ι2Bl := by
    refine Continuous.subtype_mk (hι1_cont.prodMk ?_) _
    refine hcont_q1.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_snd
  let ε : ℕ → ℂ := fun n => (((n : ℝ) + 1)⁻¹ : ℝ)
  have hε_ne : ∀ n, ε n ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have hε : Tendsto ε atTop (nhds 0) := by
    have hR : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hR
  have hι2_dense : DenseRange ι2Bl := by
    rw [denseRange_iff_closure_range]
    ext ⟨⟨p, r⟩, hpr⟩
    simp only [Set.mem_univ, iff_true]
    have hBl_pr : p.rep 1 * r.rep 0 = p.rep 2 * r.rep 1 := hpr
    have htend_mem : ∀ (u : ℕ → ℂ × ℂ),
        Tendsto (fun n => ι2 (u n)) atTop (nhds (p, r)) →
        (⟨(p, r), hpr⟩ : Bl) ∈ closure (Set.range ι2Bl) := by
      intro u hu
      have hu' : Tendsto (fun n => ι2Bl (u n)) atTop (nhds ⟨(p, r), hpr⟩) :=
        tendsto_subtype_rng.mpr hu
      exact mem_closure_of_tendsto hu' (Eventually.of_forall fun n => ⟨u n, rfl⟩)
    by_cases hv2 : p.rep 2 ≠ 0
    · have hw0 : r.rep 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hBl_pr
        rcases mul_eq_zero.mp hBl_pr.symm with h | h
        · exact hv2 h
        · apply r.rep_nonzero; ext i; fin_cases i <;> assumption
      have heq : ι2 (p.rep 0 / p.rep 2, p.rep 1 / p.rep 2) = (p, r) := by
        apply Prod.ext
        · conv_rhs => rw [← Projectivization.mk_rep p]
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨(Units.mk0 (p.rep 2) hv2)⁻¹, ?_⟩
          ext i; fin_cases i <;> simp [e2, Units.smul_def, div_eq_inv_mul, hv2]
        · conv_rhs => rw [← Projectivization.mk_rep r]
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨(Units.mk0 (r.rep 0) hw0)⁻¹, ?_⟩
          ext i; fin_cases i
          · simp [e1, Units.smul_def, hw0]
          · simp [e1, Units.smul_def]; field_simp [hv2, hw0]; linear_combination -hBl_pr
      exact subset_closure ⟨(p.rep 0 / p.rep 2, p.rep 1 / p.rep 2), Subtype.ext heq⟩
    · push Not at hv2
      by_cases hv1 : p.rep 1 ≠ 0
      · have hw0 : r.rep 0 = 0 := by
          rw [hv2, zero_mul] at hBl_pr
          exact (mul_eq_zero.mp hBl_pr).resolve_left hv1
        have hw1 : r.rep 1 ≠ 0 := by
          intro h1; apply r.rep_nonzero; ext i; fin_cases i <;> assumption
        refine htend_mem (fun n => (p.rep 0 / ε n, p.rep 1 / ε n)) ?_
        refine Tendsto.prodMk_nhds ?_ ?_
        · have heq : ∀ n, ι1 (p.rep 0 / ε n, p.rep 1 / ε n) =
              q2 ⟨![p.rep 0, p.rep 1, ε n], fun h => hε_ne n (by simpa using congrFun h 2)⟩ := by
            intro n
            refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨(Units.mk0 (ε n) (hε_ne n))⁻¹, ?_⟩
            ext i; fin_cases i <;> simp [e2, Units.smul_def, div_eq_inv_mul, hε_ne n]
          simp_rw [heq]
          conv_rhs => rw [← Projectivization.mk_rep p]
          refine (hcont_q2.tendsto ⟨p.rep, p.rep_nonzero⟩).comp ?_
          rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; fin_cases i
          · exact tendsto_const_nhds
          · exact tendsto_const_nhds
          · simpa [hv2] using hε
        · have heq : ∀ n, q1 ⟨e1 (p.rep 0 / ε n, p.rep 1 / ε n), he1_ne _⟩ =
              q1 ⟨![ε n / p.rep 1, 1], hne_pair1 _⟩ := by
            intro n
            refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
              ⟨Units.mk0 (p.rep 1 / ε n) (div_ne_zero hv1 (hε_ne n)), ?_⟩
            ext i; fin_cases i
            · simp [e1, Units.smul_def]; field_simp [hv1, hε_ne n]
            · simp [e1, Units.smul_def]
          simp_rw [heq]
          have hr_eq : r = q1 ⟨![0, 1], hne_pair1 0⟩ := by
            conv_lhs => rw [← Projectivization.mk_rep r]
            refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
              ⟨Units.mk0 (r.rep 1) hw1, ?_⟩
            ext i; fin_cases i <;> simp [Units.smul_def, hw0]
          rw [hr_eq]
          refine (hcont_q1.tendsto _).comp ?_
          rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; fin_cases i
          · simpa using hε.div_const (p.rep 1)
          · exact tendsto_const_nhds
      · push Not at hv1
        have hv0 : p.rep 0 ≠ 0 := by
          intro h0; apply p.rep_nonzero; ext i; fin_cases i <;> assumption
        by_cases hw0 : r.rep 0 ≠ 0
        · let t : ℂ := r.rep 1 / r.rep 0
          refine htend_mem (fun n => (p.rep 0 / ε n, t)) ?_
          refine Tendsto.prodMk_nhds ?_ ?_
          · have heq : ∀ n, ι1 (p.rep 0 / ε n, t) =
                q2 ⟨![p.rep 0, ε n * t, ε n], fun h => hε_ne n (by simpa using congrFun h 2)⟩ := by
              intro n
              refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
                ⟨(Units.mk0 (ε n) (hε_ne n))⁻¹, ?_⟩
              ext i; fin_cases i
              · simp [e2, Units.smul_def, div_eq_inv_mul]
              · simp [e2, Units.smul_def]; field_simp [hε_ne n]
              · simp [e2, Units.smul_def, hε_ne n]
            simp_rw [heq]
            conv_rhs => rw [← Projectivization.mk_rep p]
            refine (hcont_q2.tendsto ⟨p.rep, p.rep_nonzero⟩).comp ?_
            rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; fin_cases i
            · exact tendsto_const_nhds
            · simpa [hv1] using hε.mul_const t
            · simpa [hv2] using hε
          · have heq : q1 ⟨e1 (p.rep 0 / ε 0, t), he1_ne _⟩ = r := by
              conv_rhs => rw [← Projectivization.mk_rep r]
              refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
                ⟨(Units.mk0 (r.rep 0) hw0)⁻¹, ?_⟩
              ext i; fin_cases i <;> simp [e1, t, Units.smul_def, div_eq_inv_mul, hw0]
            exact tendsto_const_nhds.congr fun n => by simpa [e1] using heq.symm
        · push Not at hw0
          have hw1 : r.rep 1 ≠ 0 := by
            intro h1; apply r.rep_nonzero; ext i; fin_cases i <;> assumption
          refine htend_mem (fun n => (p.rep 0 / (ε n) ^ 2, (ε n)⁻¹)) ?_
          refine Tendsto.prodMk_nhds ?_ ?_
          · have heq : ∀ n, ι1 (p.rep 0 / (ε n) ^ 2, (ε n)⁻¹) =
                q2 ⟨![p.rep 0, ε n, (ε n) ^ 2],
                  fun h => pow_ne_zero 2 (hε_ne n) (by simpa using congrFun h 2)⟩ := by
              intro n
              refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
                ⟨(Units.mk0 ((ε n) ^ 2) (pow_ne_zero 2 (hε_ne n)))⁻¹, ?_⟩
              ext i; fin_cases i
              · simp [e2, Units.smul_def, div_eq_inv_mul]
              · simp [e2, Units.smul_def]; field_simp [hε_ne n]
              · simp [e2, Units.smul_def, pow_ne_zero 2 (hε_ne n)]
            simp_rw [heq]
            conv_rhs => rw [← Projectivization.mk_rep p]
            refine (hcont_q2.tendsto ⟨p.rep, p.rep_nonzero⟩).comp ?_
            rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; fin_cases i
            · exact tendsto_const_nhds
            · simpa [hv1] using hε
            · simpa [hv2] using hε.pow 2
          · have heq : ∀ n, q1 ⟨e1 (p.rep 0 / (ε n) ^ 2, (ε n)⁻¹), he1_ne _⟩ =
                q1 ⟨![ε n, 1], hne_pair1 _⟩ := by
              intro n
              refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
                ⟨(Units.mk0 (ε n) (hε_ne n))⁻¹, ?_⟩
              ext i; fin_cases i <;> simp [e1, Units.smul_def, hε_ne n]
            simp_rw [heq]
            have hr_eq : r = q1 ⟨![0, 1], hne_pair1 0⟩ := by
              conv_lhs => rw [← Projectivization.mk_rep r]
              refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
                ⟨Units.mk0 (r.rep 1) hw1, ?_⟩
              ext i; fin_cases i <;> simp [Units.smul_def, hw0]
            rw [hr_eq]
            refine (hcont_q1.tendsto _).comp ?_
            rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; fin_cases i
            · exact hε
            · exact tendsto_const_nhds
  have hpi1_surj : Function.Surjective (fun qr : Bl => qr.1.1) := by
    intro p
    by_cases h12 : p.rep 1 = 0 ∧ p.rep 2 = 0
    · refine ⟨⟨(p, Projectivization.mk ℂ ![1, 0] (by
        intro h; have := congrFun h 0; simp at this)), ?_⟩, rfl⟩
      dsimp only [Bl, eqBl, Set.mem_ofPred_eq]
      rw [h12.1, h12.2]; simp
    · have hwne : (![p.rep 2, p.rep 1] : Fin 2 → ℂ) ≠ 0 := by
        intro h; apply h12
        exact ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
      refine ⟨⟨(p, Projectivization.mk ℂ ![p.rep 2, p.rep 1] hwne), ?_⟩, rfl⟩
      dsimp only [Bl, eqBl, Set.mem_ofPred_eq]
      have h := (hBl_iff p.rep p.rep_nonzero ![p.rep 2, p.rep 1] hwne).mpr (by simp [mul_comm])
      rw [Projectivization.mk_rep] at h
      exact h
  have hι1_dense' : DenseRange ι1 :=
    hpi1_surj.denseRange.comp hι2_dense (continuous_fst.comp continuous_subtype_val)
  have hpi2_surj : Function.Surjective (fun qr : Bl => qr.1.2) := by
    intro w
    refine ⟨⟨(ptInf, w), ?_⟩, rfl⟩
    dsimp only [Bl, eqBl, ptInf, Set.mem_ofPred_eq]
    rw [← Projectivization.mk_rep w]
    rw [hBl_iff]; simp
  have hpi1_inj : ∀ qr : Bl, qr.1.1 ≠ ptInf →
      ∀ qr' : Bl, qr'.1.1 = qr.1.1 → qr' = qr := by
    intro ⟨⟨p, r⟩, hpr⟩ hne ⟨⟨p', r'⟩, hpr'⟩ hp'
    dsimp only at hp'
    subst p'
    have h12 : ¬ (p.rep 1 = 0 ∧ p.rep 2 = 0) := by
      rintro ⟨h1, h2⟩
      apply hne
      have h0 : p.rep 0 ≠ 0 := by
        intro h0; apply p.rep_nonzero; ext i; fin_cases i <;> assumption
      have hp_eq : p = ptInf := by
        conv_lhs => rw [← Projectivization.mk_rep p]
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 (p.rep 0) h0, by
          ext i; fin_cases i <;> simp [Units.smul_def, h1, h2]⟩
      exact hp_eq
    have hr_eq : ∀ s : P1, eqBl (p, s) →
        s = Projectivization.mk ℂ ![p.rep 2, p.rep 1] (by
          intro h; exact h12 ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩) := by
      intro s hs
      have hsb : p.rep 1 * s.rep 0 = p.rep 2 * s.rep 1 := hs
      conv_lhs => rw [← Projectivization.mk_rep s]
      by_cases h2 : p.rep 2 ≠ 0
      · have hs0 : s.rep 0 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hsb
          apply s.rep_nonzero; ext i; fin_cases i
          · exact h0
          · exact (mul_eq_zero.mp hsb.symm).resolve_left h2
        refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
          ⟨Units.mk0 (s.rep 0 / p.rep 2) (div_ne_zero hs0 h2), ?_⟩
        ext i; fin_cases i
        · simp [Units.smul_def, div_mul_cancel₀ _ h2]
        · simp [Units.smul_def]; field_simp [h2]; linear_combination hsb
      · push Not at h2
        have h1 : p.rep 1 ≠ 0 := fun h1 => h12 ⟨h1, h2⟩
        have hs0 : s.rep 0 = 0 := by
          rw [h2, zero_mul] at hsb; exact (mul_eq_zero.mp hsb).resolve_left h1
        have hs1 : s.rep 1 ≠ 0 := by
          intro h0; apply s.rep_nonzero; ext i; fin_cases i <;> assumption
        refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
          ⟨Units.mk0 (s.rep 1 / p.rep 1) (div_ne_zero hs1 h1), ?_⟩
        ext i; fin_cases i <;> simp [Units.smul_def, hs0, h2, div_mul_cancel₀ _ h1]
    exact Subtype.ext (Prod.ext rfl ((hr_eq r' hpr').trans (hr_eq r hpr).symm))
  have hptInf_fib : ∀ w : P1, (ptInf, w) ∈ Bl := fun w => by
    dsimp only [Bl, eqBl, ptInf, Set.mem_ofPred_eq]
    rw [← Projectivization.mk_rep w]
    rw [hBl_iff]; simp
  let w10 : P1 := Projectivization.mk ℂ ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  let w01 : P1 := Projectivization.mk ℂ ![0, 1] (by intro h; have := congrFun h 1; simp at this)
  have hw_ne : w10 ≠ w01 := by
    intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
    have := congrFun ha 0; simp at this
  let f1 : P1 → Bl := fun t =>
    ⟨(Projectivization.mk ℂ ![t.rep 0, 0, t.rep 1] (by
      intro h; apply t.rep_nonzero; ext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 2), w10), by
      dsimp only [Bl, eqBl, w10, Set.mem_ofPred_eq]
      rw [hBl_iff]; simp⟩
  let f2 : P1 → Bl := fun t =>
    ⟨(Projectivization.mk ℂ ![t.rep 0, t.rep 1, 0] (by
      intro h; apply t.rep_nonzero; ext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1), w01), by
      dsimp only [Bl, eqBl, w01, Set.mem_ofPred_eq]
      rw [hBl_iff]; simp⟩
  have hf1_inj : Function.Injective f1 := by
    intro t₁ t₂ h
    have hp := congrArg (fun x : Bl => x.1.1) h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hp
    conv_lhs => rw [← Projectivization.mk_rep t₁]
    conv_rhs => rw [← Projectivization.mk_rep t₂]
    exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨a, by
      ext i; fin_cases i
      · exact congrFun ha 0
      · exact congrFun ha 2⟩
  have hf2_inj : Function.Injective f2 := by
    intro t₁ t₂ h
    have hp := congrArg (fun x : Bl => x.1.1) h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hp
    conv_lhs => rw [← Projectivization.mk_rep t₁]
    conv_rhs => rw [← Projectivization.mk_rep t₂]
    exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨a, by
      ext i; fin_cases i
      · exact congrFun ha 0
      · exact congrFun ha 1⟩
  have hdisj : Set.range f1 ∩ Set.range f2 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨t₁, rfl⟩, ⟨t₂, ht⟩⟩
    exact hw_ne (congrArg (fun z : Bl => z.1.2) ht).symm
  have hP2_meet : ∀ α β : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, α ≠ 0 → β ≠ 0 →
      ∃ q : P2, α q.rep = 0 ∧ β q.rep = 0 := by
    intro α β _ _
    let L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi ![α, β]
    have hrank : Module.finrank ℂ (LinearMap.range L) ≤ 2 := by
      calc Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (Fin 2 → ℂ) :=
            Submodule.finrank_le _
        _ = 2 := by simp
    have hker : 0 < Module.finrank ℂ (LinearMap.ker L) := by
      have h := LinearMap.finrank_range_add_finrank_ker L
      have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show LinearMap.ker L ≠ ⊥ from fun h => by rw [h, finrank_bot] at hker; omega)
    have hα : α v = 0 := by simpa [L] using congrFun (LinearMap.mem_ker.mp hv_mem) 0
    have hβ : β v = 0 := by simpa [L] using congrFun (LinearMap.mem_ker.mp hv_mem) 1
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv_ne
    refine ⟨Projectivization.mk ℂ v hv_ne, ?_, ?_⟩
    · rw [← ha, Units.smul_def, map_smul, hα, smul_zero]
    · rw [← ha, Units.smul_def, map_smul, hβ, smul_zero]
  exact ⟨hBl_iff, ⟨hcompP2, hclosed_Bl, hcomp_Bl⟩, ⟨hι1_inj, hι1_cont, hι1_dense'⟩,
    ⟨hmem_ι2, hι2_inj, hι2_cont, hι2_dense⟩,
    ⟨hpi1_surj, hpi2_surj, hpi1_inj, hptInf_fib⟩,
    ⟨Set.range f1, Set.range f2, hdisj, ⟨f1, hf1_inj, rfl⟩, ⟨f2, hf2_inj, rfl⟩⟩,
    hP2_meet⟩
