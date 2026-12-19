import OMAStatements.S_mo_182129

namespace OMAX
open OMA.S_mo_182129 Filter Topology

noncomputable def g (w : Coord 2) : ℝ := w 0 ^ 3 / (w 0 ^ 2 + w 1 ^ 2)

lemma g_smul (s : ℝ) (w : Coord 2) : g (s • w) = s * g w := by
  unfold g
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hw : w 0 ^ 2 + w 1 ^ 2 = 0
  · have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    simp [h0]
  · have : (s * w 0) ^ 2 + (s * w 1) ^ 2 = s^2 * (w 0 ^ 2 + w 1 ^ 2) := by ring
    rw [this]
    field_simp

lemma g_analyticAt {w : Coord 2} (hw : w ≠ 0) : AnalyticAt ℝ g w := by
  have hd : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h
    apply hw
    funext i
    fin_cases i
    · simp; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    · simp; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h0 : AnalyticAt ℝ (fun w : Coord 2 => w 0) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt w
  have h1 : AnalyticAt ℝ (fun w : Coord 2 => w 1) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt w
  exact (h0.pow 3).div ((h0.pow 2).add (h1.pow 2)) hd

lemma key (h : ℝ → Coord 2) (t0 : ℝ) (hh : AnalyticAt ℝ h t0) :
    AnalyticAt ℝ (fun t => g (h t)) t0 := by
  by_cases hz : ∀ᶠ z in 𝓝 t0, h z = 0
  · apply (analyticAt_const (v := (0:ℝ))).congr
    filter_upwards [hz] with z hz
    simp [hz, g]
  · obtain ⟨n, G, hG, hG0, hev⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hGg : AnalyticAt ℝ (fun t => g (G t)) t0 := (g_analyticAt hG0).comp hG
    have : AnalyticAt ℝ (fun t => (t - t0) ^ n * g (G t)) t0 :=
      (((analyticAt_id).sub analyticAt_const).pow n).mul hGg
    apply this.congr
    filter_upwards [hev] with z hz
    rw [hz, g_smul]


lemma key1 (F : Coord 1 → Coord 2) (p : Coord 1) (hF : AnalyticAt ℝ F p) :
    AnalyticAt ℝ (fun q => g (F q)) p := by
  let e : ℝ →L[ℝ] Coord 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  let pr : Coord 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hep : ∀ q, e (pr q) = q := by
    intro q; funext i; fin_cases i; rfl
  have h1 : AnalyticAt ℝ (fun t => F (e t)) (pr p) := by
    apply AnalyticAt.comp (g := F) (f := e) _ (e.analyticAt _)
    rw [hep]; exact hF
  have h2 := key _ _ h1
  have h3 : AnalyticAt ℝ ((fun t => g (F (e t))) ∘ pr) p := h2.comp (pr.analyticAt p)
  convert h3 using 2 with q
  simp [hep]

noncomputable def L : Form 2 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)

noncomputable def Φ : (Coord 1 →L[ℝ] Coord 2) →L[ℝ] Form 1 1 :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord 1) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
   ∘L ContinuousLinearMap.compL ℝ (Coord 1) (Coord 2) ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)

lemma pull (c : ℝ) (A : Coord 1 →L[ℝ] Coord 2) :
    (c • L).compContinuousLinearMap A = c • Φ A := by
  ext m
  simp [L, Φ]

end OMAX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main) := by
  intro H
  have hω := H 2 1 le_rfl Set.univ isOpen_univ (fun p => OMAX.g p • OMAX.L) ?_
  · have hd : DifferentiableAt ℝ (fun p => OMAX.g p • OMAX.L) 0 :=
      (hω.differentiableOn (by simp)).differentiableAt (Filter.univ_mem)
    have hg : DifferentiableAt ℝ OMAX.g 0 := by
      have := hd.continuousAlternatingMap_apply_const
        (fun _ : Fin 1 => (![1, 0] : OMA.S_mo_182129.Coord 2))
      have e : (fun y => (OMAX.g y • OMAX.L) fun _ : Fin 1 => (![1, 0] : OMA.S_mo_182129.Coord 2))
          = OMAX.g := by
        funext p
        simp [OMAX.L]
      rw [e] at this
      exact this
    have lin : ∀ v : OMA.S_mo_182129.Coord 2, OMAX.g v = fderiv ℝ OMAX.g 0 v := by
      intro v
      have h1 : HasDerivAt (fun t : ℝ => OMAX.g (t • v)) (fderiv ℝ OMAX.g 0 v) 0 := by
        have hg' : HasFDerivAt OMAX.g (fderiv ℝ OMAX.g 0) ((0:ℝ) • v) := by
          rw [zero_smul]; exact hg.hasFDerivAt
        have := hg'.comp_hasDerivAt (x := (0:ℝ)) (f := fun t : ℝ => t • v)
          (by simpa using (hasDerivAt_id (0:ℝ)).smul_const v)
        exact this
      have h2 : HasDerivAt (fun t : ℝ => OMAX.g (t • v)) (OMAX.g v) 0 := by
        simp only [OMAX.g_smul]
        simpa using (hasDerivAt_id (0:ℝ)).mul_const (OMAX.g v)
      exact h2.unique h1
    have hsum : (![1, 1] : OMA.S_mo_182129.Coord 2) = ![1, 0] + ![0, 1] := by
      funext i; fin_cases i <;> simp
    have := lin ![1, 1]
    rw [hsum, map_add, ← lin, ← lin, ← hsum] at this
    norm_num [OMAX.g] at this
  · intro m hm U hU f hf hmaps
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · have key : ∀ (Q : OMA.S_mo_182129.Coord 0 → OMA.S_mo_182129.Form 0 1),
          ContDiffOn ℝ ⊤ Q U := fun Q => by
        have : Q = fun _ => Q 0 := funext fun p => by rw [Subsingleton.elim p 0]
        rw [this]; exact contDiffOn_const
      exact key _
    · have hfa : AnalyticOnNhd ℝ f U := hU.analyticOn_iff_analyticOnNhd.mp hf.analyticOn
      have h1 : ContDiffOn ℝ ⊤ (fun p => OMAX.g (f p)) U :=
        AnalyticOnNhd.contDiffOn (fun p hp => OMAX.key1 f p (hfa p hp)) hU.uniqueDiffOn
      have h2 : ContDiffOn ℝ ⊤ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU le_top
      refine (h1.smul (OMAX.Φ.contDiff.comp_contDiffOn h2)).congr ?_
      intro p hp
      simp only [fderivWithin_of_isOpen hU hp, OMAX.pull]
      rfl
