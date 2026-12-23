import OMAStatements.S_mo_257565
import Mathlib

/-!
Compactness recovers the parameter of a boundary point. If a change of
coordinates collapses every boundary leaf, its derivative kills a tangent
on the rim. Normalize by the inverse derivative at the origin and use
the maximum principle on the determinant. Rotations give infinite orbits
in the product case.
-/

open OMA.S_mo_257565 Set Metric Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_257565.main := by
  have z : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have b : (2 : ℂ)⁻¹ ∈ disk := by norm_num [disk, norm_inv]
  have bc : disk ⊆ cap := ball_subset_closedBall
  have rc : rim ⊆ cap := sphere_subset_closedBall
  have cl : closure disk = cap := closure_ball (0 : ℂ) one_ne_zero
  constructor
  · intro h hm ho
    obtain ⟨h0, hd, hi, hc⟩ := hm
    have lf : ∀ w ∈ rim, DifferentiableOn ℂ (leaf h w) disk ∧
        InjOn (leaf h w) disk ∧ MapsTo (leaf h w) disk (frontier (graph h)) := by
      intro w hw
      refine ⟨differentiableOn_id.prodMk (hd w (rc hw)), fun _ _ _ _ e => congrArg Prod.fst e, ?_⟩
      intro t ht
      rw [frontier, ho.interior_eq]
      constructor
      · have m : MapsTo (fun u => (t, h t u)) disk (graph h) :=
          fun u hu => ⟨ht, u, hu, rfl⟩
        apply m.closure_of_continuousOn _ (show w ∈ closure disk by rw [cl]; exact rc hw)
        rw [cl]
        exact continuousOn_const.prodMk (hc.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hu => ⟨ht, hu⟩))
      · rintro ⟨_, u, hu, e⟩
        have eu : u = w := hi t ht (bc hu) (rc hw) e
        subst u
        exact (mem_ball.mp hu).ne (mem_sphere.mp hw)
    refine ⟨?_, lf, ?_, ?_⟩
    · intro p hp
      constructor
      · intro hf
        rw [frontier, ho.interior_eq] at hf
        obtain ⟨x, hx, tx⟩ := mem_closure_iff_seq_limit.mp hf.1
        choose u hu eu using fun n => (hx n).2
        obtain ⟨w, hw, f, mf, tw⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
          (fun n => bc (hu n))
        have tf := tx.comp mf.tendsto_atTop
        have tt : Tendsto (fun n => ((x (f n)).1, u (f n))) atTop
            (𝓝[disk ×ˢ cap] (p.1, w)) :=
          tendsto_nhdsWithin_iff.mpr ⟨tf.fst_nhds.prodMk_nhds tw,
            Eventually.of_forall fun n => ⟨(hx (f n)).1, bc (hu (f n))⟩⟩
        have th := (hc (p.1, w) ⟨hp, hw⟩).tendsto.comp tt
        have ew : h p.1 w = p.2 := tendsto_nhds_unique th
          (tf.snd_nhds.congr (fun n => (eu (f n)).symm))
        have wr : w ∈ rim := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hw)
          (le_of_not_gt fun lt => hf.2 ⟨hp, w, mem_ball.mpr lt, ew⟩))
        refine ⟨w, ⟨wr, Prod.ext rfl ew⟩, ?_⟩
        rintro v ⟨hv, ev⟩
        exact hi p.1 hp (rc hv) hw ((congrArg Prod.snd ev).trans ew.symm)
      · rintro ⟨w, ⟨hw, e⟩, _⟩
        exact e ▸ (lf w hw).2.2 hp
    · intro hs
      obtain ⟨d, i, m⟩ := lf 1 (by simp [rim])
      rcases hs _ d (fun _ ht => (m ht).1) with a | a
      · exact (m z).2 (ho.interior_eq.symm ▸ a z)
      · exact (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0)) (i b z (a _ b _ z))
    intro V hv F G hb hr hs
    obtain ⟨fm, gm, gf, _, _, gd⟩ := hb
    obtain ⟨ha, L, lc, ld⟩ := hr
    have sub : graph h ⊆ side h := fun _ hp => ⟨hp.1, subset_closure hp⟩
    have fd : ∀ p ∈ graph h, HasFDerivAt F (L p) p :=
      fun p hp => (ld p (sub hp)).hasFDerivAt (mem_of_superset (ho.mem_nhds hp) sub)
    have sl : MapsTo (fun w : ℂ => ((0 : ℂ), w)) disk (graph h) :=
      fun w hw => ⟨z, w, hw, h0 w (bc hw)⟩
    have sc : MapsTo (fun w : ℂ => ((0 : ℂ), w)) cap (side h) := by
      intro w hw
      exact ⟨z, sl.closure (continuous_const.prodMk continuous_id) (cl.symm ▸ hw)⟩
    let A := fderiv ℂ G (F (0, 0))
    have inv : ∀ v, A (L (0, 0) v) = v := by
      have g := (gd _ (fm (sl z))).differentiableAt (hv.mem_nhds (fm (sl z)))
      have e : G ∘ F =ᶠ[𝓝 ((0, 0) : Plane)] id :=
        Eventually.mono (ho.mem_nhds (sl z)) fun _ hp => gf hp
      have E := ((g.hasFDerivAt.comp (0, 0) (fd _ (sl z))).congr_of_eventuallyEq e.symm).unique
        (hasFDerivAt_id (𝕜 := ℂ) (0, 0))
      exact fun v => DFunLike.congr_fun E v
    let C (v : Plane) (w : ℂ) := A (L (0, w) v)
    have cd : ∀ v, DiffContOnCl ℂ (C v) disk := by
      intro v
      constructor
      · have de : DifferentiableOn ℂ L (graph h) :=
          ha.fderiv.differentiableOn.congr (fun p hp => (fd p hp).fderiv.symm)
        exact A.differentiable.comp_differentiableOn
          ((de.comp ((differentiableOn_const (0 : ℂ)).prodMk differentiableOn_id) sl).clm_apply
            (differentiableOn_const v))
      · rw [cl]
        exact A.continuous.comp_continuousOn
          ((lc.comp (continuousOn_const.prodMk continuousOn_id) sc).clm_apply continuousOn_const)
    let D (w : ℂ) := (C (1, 0) w).1 * (C (0, 1) w).2 - (C (1, 0) w).2 * (C (0, 1) w).1
    have dc : DiffContOnCl ℂ D disk := by
      constructor
      · exact ((cd _).1.fst.mul (cd _).1.snd).sub ((cd _).1.snd.mul (cd _).1.fst)
      · exact ((cd _).2.fst.mul (cd _).2.snd).sub ((cd _).2.snd.mul (cd _).2.fst)
    have rimzero : EqOn D (fun _ => 0) (frontier disk) := by
      rw [show frontier disk = rim from frontier_ball (0 : ℂ) one_ne_zero]
      intro w hw
      obtain ⟨dl, _, ml⟩ := lf w hw
      have ms : MapsTo (leaf h w) disk (side h) := fun _ ht => ⟨ht, (ml ht).1⟩
      have ec : F ∘ leaf h w =ᶠ[𝓝 0] fun _ => F (leaf h w 0) := by
        have df : DifferentiableOn ℂ F (side h) := fun p hp => (ld p hp).differentiableWithinAt
        have mc : MapsTo F (side h) (closure V) := fun p hp =>
          ((df.continuousOn p hp).mono sub).mem_closure hp.2 fm
        rcases hs _ (df.comp dl ms) (mc.comp ms) with a | a
        · have g := (gd _ (a z)).continuousWithinAt.continuousAt (hv.mem_nhds (a z))
          have ne := mem_closure_iff_nhdsWithin_neBot.mp (ms z).2
          have eq : G (F (leaf h w 0)) = leaf h w 0 :=
            tendsto_nhds_unique (g.tendsto.comp ((df.continuousOn _ (ms z)).mono sub).tendsto)
              ((show Tendsto id (𝓝[graph h] (leaf h w 0)) (𝓝 (leaf h w 0)) from
                  tendsto_id.mono_left nhdsWithin_le_nhds).congr'
                (eventually_mem_nhdsWithin.mono fun _ hp => (gf hp).symm))
          exact False.elim ((ml z).2 (ho.interior_eq.symm ▸ (eq ▸ gm (a z))))
        · exact Eventually.mono (isOpen_ball.mem_nhds z) fun t ht => a t ht 0 z
      let r := deriv (fun t => h t w) 0
      have dr : HasDerivAt (leaf h w) (1, r) 0 :=
        (hasDerivAt_id' 0).prodMk (((hd w (rc hw)) 0 z).differentiableAt
          (isOpen_ball.mem_nhds z)).hasDerivAt
      have k := ((ld _ (ms z)).comp_hasDerivAt 0 dr
        (Eventually.mono (isOpen_ball.mem_nhds z) fun _ ht => ms ht)).congr_of_eventuallyEq ec.symm
      have ke : L (leaf h w 0) (1, r) = 0 := k.unique (hasDerivAt_const _ _)
      rw [show leaf h w 0 = (0, w) from Prod.ext rfl (h0 w (rc hw)),
        show ((1, r) : Plane) = (1, 0) + r • ((0, 1) : Plane) by ext <;> simp,
        map_add, map_smul] at ke
      have E : C (1, 0) w + r • C (0, 1) w = 0 := by
        simpa only [C, map_add, map_smul, map_zero] using congrArg A ke
      dsimp [D]
      rw [eq_neg_of_add_eq_zero_left E]
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have bad := Complex.eqOn_of_eqOn_frontier isBounded_ball dc diffContOnCl_const rimzero z
    simp [D, C, inv] at bad
  · rintro U hu V ⟨v, hv⟩ ⟨F, G, fm, gm, gf, fg, df, dg⟩
    let W := disk ×ˢ V
    let R (a : Circle) (p : Plane) := ((a : ℂ) * p.1, p.2)
    have rm : ∀ a, MapsTo (R a) W W := by
      intro a p hp
      refine ⟨?_, hp.2⟩
      simpa [R, disk, norm_mul, Circle.norm_coe] using hp.1
    have rd : ∀ a, DifferentiableOn ℂ (R a) W :=
      fun a => ((differentiable_const _).mul differentiable_fst |>.prodMk differentiable_snd).differentiableOn
    let T (a : Circle) := G ∘ R a ∘ F
    have tm : ∀ a, MapsTo (T a) U U := fun a => gm.comp ((rm a).comp fm)
    have td : ∀ a, DifferentiableOn ℂ (T a) U :=
      fun a => dg.comp ((rd a).comp df fm) ((rm a).comp fm)
    have ti : ∀ a, LeftInvOn (T a⁻¹) (T a) U := by
      intro a p hp
      dsimp [T]
      rw [fg (rm a (fm hp)), show R a⁻¹ (R a (F p)) = F p by
        simp [R], gf hp]
    have p : ((0, v) : Plane) ∈ W := ⟨z, hv⟩
    have q : (((2 : ℂ)⁻¹, v) : Plane) ∈ W := ⟨b, hv⟩
    have fin := hu _ (gm p) _ (gm q)
    let f (t : ℝ) := G (R (Circle.exp t) ((2 : ℂ)⁻¹, v))
    have inj : InjOn f (Icc 0 1) := by
      intro t ht u hu' e
      apply Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) ht hu'
      apply Circle.coe_injective
      apply mul_right_cancel₀ (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))
      exact congrArg Prod.fst (fg.injOn (rm _ q) (rm _ q) e)
    apply ((Set.Icc_infinite zero_lt_one).image inj)
    apply fin.subset
    rintro _ ⟨t, _, rfl⟩
    let a := Circle.exp t
    refine ⟨T a, T a⁻¹, ⟨tm _, tm _, ti _, ?_, td _, td _⟩, ?_, ?_⟩
    · simpa using ti a⁻¹
    · dsimp [T]
      rw [fg p]
      simp [R]
    · dsimp [T]
      rw [fg q]
