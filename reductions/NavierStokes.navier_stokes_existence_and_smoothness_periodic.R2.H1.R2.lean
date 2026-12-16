import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2

/-!
# Maximal periodic flow from a uniform local lifespan and uniqueness

Fix the pressure at the origin. This makes whole solutions, including
pressure, agree wherever their forward lifetimes overlap. We take the
union of all solutions from the initial datum. If the supremum of their
lifetimes is finite and the speed stays bounded, a restart strictly
before the supremum gives a longer solution. Splicing on an open overlap
avoids matching derivatives at a terminal time.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R2

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry Filter Topology
open scoped Laplacian

/-- Local existence for a time uniform over a ball in the velocity sup norm. -/
def H1 : Prop :=
  let Flow := fun (a : ℝ) (D : Set ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) =>
    (∀ x, ∀ t ∈ D, derivWithin (v x ·) (Ici a) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
    (∀ x, ∀ t ∈ D, ∇⬝ (v · t) x = 0) ∧
    ContDiffOn ℝ ∞ (↿v) (univ ×ˢ D) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ D) ∧
    (∀ t ∈ D, IsOnePeriodic (v · t)) ∧ (∀ t ∈ D, IsOnePeriodic (p · t)) ∧
    ∀ t ∈ D, p 0 t = 0
  ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 ≤ a →
    ∀ u : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u → (∀ x, ‖u x‖ ≤ M) →
      ∃ v p, Flow a (Ico a (a + δ)) v p ∧ ∀ x, v x a = u x

/-- Forward uniqueness on an overlap, with equality of the velocities
required only at the later starting time. -/
def H2 : Prop :=
  let Flow := fun (a : ℝ) (D : Set ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) =>
    (∀ x, ∀ t ∈ D, derivWithin (v x ·) (Ici a) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
    (∀ x, ∀ t ∈ D, ∇⬝ (v · t) x = 0) ∧
    ContDiffOn ℝ ∞ (↿v) (univ ×ˢ D) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ D) ∧
    (∀ t ∈ D, IsOnePeriodic (v · t)) ∧ (∀ t ∈ D, IsOnePeriodic (p · t)) ∧
    ∀ t ∈ D, p 0 t = 0
  ∀ a b c : ℝ, a ∈ Ico 0 b → a < c →
    ∀ v p w q, Flow 0 (Ico 0 b) v p → Flow a (Ico a c) w q →
      (∀ x, v x a = w x a) →
        ∀ t ∈ Ico a (min b c), ∀ x, v x t = w x t ∧ p x t = q x t

theorem initial_bound {u : ℝ³ → ℝ³} (hu : InitialVelocityConditionPeriodic u) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖u x‖ ≤ M := by
  let K : Set ℝ³ := WithLp.toLp 2 '' Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  obtain ⟨B, hB⟩ := hK.bddAbove_image hu.smooth.continuous.norm.continuousOn
  refine ⟨max 1 B, by positivity, fun x => ?_⟩
  let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  have per (i : Fin 3) : Function.Periodic u (e i) := fun z => hu.isOnePeriodic z i
  let f := fun i : Fin 3 => Int.fract (x i)
  have hy : WithLp.toLp 2 f ∈ K :=
    ⟨f, fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  have he : WithLp.toLp 2 f = x - ⌊x 0⌋ • e 0 - ⌊x 1⌋ • e 1 - ⌊x 2⌋ • e 2 := by
    ext i
    fin_cases i <;> simp [f, e]
  apply le_trans _ (le_max_right 1 B)
  apply hB
  refine ⟨_, hy, ?_⟩
  change ‖u (WithLp.toLp 2 f)‖ = ‖u x‖
  rw [he, (per 2).sub_zsmul_eq, (per 1).sub_zsmul_eq, (per 0).sub_zsmul_eq]

private theorem smooth_patch {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v w : ℝ³ → ℝ → F} {D S : Set ℝ} {t : ℝ} (x : ℝ³)
    (ht : t ∈ S) (hn : S ∈ 𝓝[Ici 0] t) (hd : D ⊆ Ici 0)
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ S)) (he : ∀ s ∈ S, ∀ y, v y s = w y s) :
    ContDiffWithinAt ℝ ∞ (↿v) (univ ×ˢ D) (x, t) := by
  have h := (hw (x, t) ⟨mem_univ _, ht⟩).congr
    (show EqOn (↿v) (↿w) (univ ×ˢ S) from fun z hz => he z.2 hz.2 z.1) (he t ht x)
  apply h.mono_of_mem_nhdsWithin
  have hmap : Tendsto Prod.snd (𝓝[univ ×ˢ D] (x, t)) (𝓝[Ici 0] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hd hz.2)
  exact mem_of_superset (hmap hn) fun _ hz => ⟨mem_univ _, hz⟩

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H1 := by
  intro start uniq u hu
  let Flow := fun (a : ℝ) (D : Set ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) =>
    (∀ x, ∀ t ∈ D, derivWithin (v x ·) (Ici a) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
    (∀ x, ∀ t ∈ D, ∇⬝ (v · t) x = 0) ∧
    ContDiffOn ℝ ∞ (↿v) (univ ×ˢ D) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ D) ∧
    (∀ t ∈ D, IsOnePeriodic (v · t)) ∧ (∀ t ∈ D, IsOnePeriodic (p · t)) ∧
    ∀ t ∈ D, p 0 t = 0
  /- The equation and smoothness are local on the forward half-line. -/
  have assemble {D : Set ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
      (hd : D ⊆ Ici 0)
      (cover : ∀ t ∈ D, ∃ a b w q, Flow a (Ico a b) w q ∧
        0 ≤ a ∧ (a = 0 ∨ a < t) ∧ t < b ∧ ∀ s ∈ Ico a b, ∀ x, v x s = w x s ∧ p x s = q x s) :
      Flow 0 D v p := by
    have point (t : ℝ) (ht : t ∈ D) :
        (∀ x, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∇⬝ (v · t) x = 0) ∧
        (∀ x, ContDiffWithinAt ℝ ∞ (↿v) (univ ×ˢ D) (x, t)) ∧
        (∀ x, ContDiffWithinAt ℝ ∞ (↿p) (univ ×ˢ D) (x, t)) ∧
        IsOnePeriodic (v · t) ∧ IsOnePeriodic (p · t) ∧ p 0 t = 0 := by
      obtain ⟨a, b, w, q, h, ha0, ha, hb, he⟩ := cover t ht
      have ht0 : 0 ≤ t := hd ht
      have hs : t ∈ Ico a b := ⟨ha.elim (fun e => e ▸ ht0) LT.lt.le, hb⟩
      have hn : Ico a b ∈ 𝓝[Ici 0] t := by
        rcases ha with rfl | ha
        · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb))
        · exact mem_nhdsWithin_of_mem_nhds (Ico_mem_nhds ha hb)
      have ev : (v · t) = (w · t) := funext fun x => (he t hs x).1
      have ep : (p · t) = (q · t) := funext fun x => (he t hs x).2
      refine ⟨?_, ?_, fun x => smooth_patch x hs hn hd h.2.2.1 (fun s k y => (he s k y).1),
        fun x => smooth_patch x hs hn hd h.2.2.2.1 (fun s k y => (he s k y).2),
        ev.symm ▸ h.2.2.2.2.1 t hs, ep.symm ▸ h.2.2.2.2.2.1 t hs, (he t hs 0).2.trans (h.2.2.2.2.2.2 t hs)⟩
      · intro x
        have heq : v x =ᶠ[𝓝[Ici 0] t] w x :=
          eventually_of_mem hn fun s k => (he s k x).1
        have htEq : derivWithin (w x) (Ici 0) t = derivWithin (w x) (Ici a) t := by
          rcases ha with rfl | ha
          · rfl
          rw [derivWithin_of_mem_nhds (Ici_mem_nhds (ha0.trans_lt ha)),
            derivWithin_of_mem_nhds (Ici_mem_nhds ha)]
        rw [heq.derivWithin_eq (he t hs x).1, htEq, ev, ep, (he t hs x).1]
        exact h.1 x t hs
      · intro x
        rw [ev]
        exact h.2.1 x t hs
    exact ⟨fun x t ht => (point t ht).1 x, fun x t ht => (point t ht).2.1 x,
      fun z hz => (point z.2 hz.2).2.2.1 z.1, fun z hz => (point z.2 hz.2).2.2.2.1 z.1,
      fun t ht => (point t ht).2.2.2.2.1, fun t ht => (point t ht).2.2.2.2.2.1,
      fun t ht => (point t ht).2.2.2.2.2.2⟩

  let times : Set ℝ :=
    {b | 0 < b ∧ ∃ v p, Flow 0 (Ico 0 b) v p ∧ ∀ x, v x 0 = u x}

  /- Choose any solution reaching past each time. Uniqueness makes
  the resulting fields independent of all those choices. -/
  have union_flow {D : Set ℝ}
      (h0 : (0 : ℝ) ∈ D) (hd : D ⊆ Ici 0)
      (reach : ∀ t ∈ D, ∃ b ∈ times, t < b)
      (sub : ∀ b ∈ times, Ico 0 b ⊆ D) :
      ∃ v p, Flow 0 D v p ∧ ∀ x, v x 0 = u x := by
    classical
    have pick (t : ℝ) (ht : t ∈ D) :
        ∃ b v p, t < b ∧ Flow 0 (Ico 0 b) v p ∧ ∀ x, v x 0 = u x := by
      obtain ⟨b, ⟨_, v, p, h, hi⟩, hb⟩ := reach t ht
      exact ⟨b, v, p, hb, h, hi⟩
    choose! b w q hb hw hi using pick
    refine ⟨fun x t => w t x t, fun x t => q t x t, assemble hd ?_, hi 0 h0⟩
    intro t ht
    have bt : 0 < b t := lt_of_le_of_lt (hd ht) (hb t ht)
    refine ⟨0, b t, w t, q t, hw t ht, le_rfl, Or.inl rfl, hb t ht, ?_⟩
    intro s hs x
    have hsd := sub (b t) ⟨bt, w t, q t, hw t ht, hi t ht⟩ hs
    exact uniq 0 (b s) (b t) ⟨le_rfl, hs.1.trans_lt (hb s hsd)⟩ bt
      (w s) (q s) (w t) (q t) (hw s hsd) (hw t ht)
      (fun y => (hi s hsd y).trans (hi t ht y).symm)
      s ⟨hs.1, lt_min (hb s hsd) hs.2⟩ x

  /- Use the old fields up to the old endpoint and the new ones afterwards.
  On the whole overlap the new fields already agree with this choice. -/
  have restart {a b c : ℝ}
      {v w : ℝ³ → ℝ → ℝ³} {p q : ℝ³ → ℝ → ℝ}
      (ha : a ∈ Ico 0 b) (hc : b < c)
      (hv : Flow 0 (Ico 0 b) v p) (hi : ∀ x, v x 0 = u x)
      (hw : Flow a (Ico a c) w q) (he : ∀ x, v x a = w x a) :
      c ∈ times := by
    have hb := ha.1.trans_lt ha.2
    refine ⟨hb.trans hc, (fun x t => if t < b then v x t else w x t),
      (fun x t => if t < b then p x t else q x t), assemble (fun _ h => h.1) ?_,
      fun x => by simp [hb, hi]⟩
    intro t ht
    by_cases htb : t < b
    · refine ⟨0, b, v, p, hv, le_rfl, Or.inl rfl, htb, ?_⟩
      intro s hs x
      simp [hs.2]
    · refine ⟨a, c, w, q, hw, ha.1, Or.inr (ha.2.trans_le (le_of_not_gt htb)), ht.2, ?_⟩
      intro s hs x
      by_cases hsb : s < b
      · simpa only [if_pos hsb] using uniq a b c ha (ha.2.trans hc) v p w q hv hw he
          s ⟨hs.1, lt_min hsb hs.2⟩ x
      · simp [hsb]

  have slice {T a : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
      (h : Flow 0 (Ico 0 T) v p) (ha : a ∈ Ico 0 T) :
      InitialVelocityConditionPeriodic (v · a) := {
    div_free x := h.2.1 x a ha
    smooth := contDiffOn_univ.mp (h.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => ⟨mem_univ x, ha⟩))
    isOnePeriodic := h.2.2.2.2.1 a ha }

  obtain ⟨B, hB, bound⟩ := initial_bound hu
  obtain ⟨d, hd, run⟩ := start B hB
  obtain ⟨v₀, p₀, hv₀, hi₀⟩ := run 0 le_rfl u hu bound
  rw [zero_add] at hv₀
  have hdmem : d ∈ times := ⟨hd, v₀, p₀, hv₀, hi₀⟩
  by_cases hfin : BddAbove (times)
  · right
    let T := sSup (times)
    have hT : 0 < T := hd.trans_le (le_csSup hfin hdmem)
    obtain ⟨v, p, hv, hi⟩ := union_flow (D := Ico 0 T)
      ⟨le_rfl, hT⟩ (fun _ h => h.1)
      (fun _ h => exists_lt_of_lt_csSup ⟨d, hdmem⟩ h.2)
      (fun _ hb _ ht => ⟨ht.1, ht.2.trans_le (le_csSup hfin hb)⟩)
    refine ⟨T, hT, v, p, ⟨hv.1, hv.2.1, hi, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩, ?_⟩
    intro M
    by_contra! hbound
    obtain ⟨δ, hδ, extend⟩ := start (max 1 M) (by positivity)
    obtain ⟨a, ha, hat⟩ := exists_between (show max 0 (T - δ) < T from
      max_lt hT (sub_lt_self _ hδ))
    have ha' : a ∈ Ico 0 T := ⟨(le_max_left _ _).trans ha.le, hat⟩
    obtain ⟨w, q, hw, he⟩ := extend a ha'.1 (v · a) (slice hv ha')
      (fun x => (hbound x a ha').trans (le_max_right 1 M))
    have hlong : T < a + δ := sub_lt_iff_lt_add.mp ((le_max_right _ _).trans_lt ha)
    have hm := restart ha' hlong hv hi hw (fun x => (he x).symm)
    exact hlong.not_ge (le_csSup hfin hm)
  · left
    obtain ⟨v, p, hv, hi⟩ := union_flow (D := Ici 0)
      self_mem_Ici (Subset.refl _) (fun t _ => not_bddAbove_iff.mp hfin t)
      (fun _ _ _ ht => ht.1)
    refine ⟨v, p, ?_⟩
    exact {
      navier_stokes := fun x t ht => by simpa using hv.1 x t ht
      div_free := hv.2.1
      initial_condition := hi
      velocity_smooth := hv.2.2.1
      pressure_smooth := hv.2.2.2.1
      isOnePeriodic_velocity := hv.2.2.2.2.1
      isOnePeriodic_pressure := hv.2.2.2.2.2.1 }

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R2
