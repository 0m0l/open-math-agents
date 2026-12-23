import OMAStatements.S_mo_413652
import Mathlib
open Set Filter Topology ContDiff
open OMA.S_mo_413652

lemma antideriv (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x, HasDerivAt F (g x) x := by
  refine ⟨fun u => ∫ x in (0:ℝ)..u, g x, ?_, fun x =>
    (hg.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt⟩
  have hd : ∀ x, HasDerivAt (fun u => ∫ x in (0:ℝ)..u, g x) (g x) x := fun x =>
    (hg.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have : deriv (fun u => ∫ x in (0:ℝ)..u, g x) = g := funext fun x => (hd x).deriv
  rw [this]; exact hg

lemma bump (K : Set ℝ) (hK : IsClosed K) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ s, (g s = 0 ↔ s ∈ K) := by
  obtain ⟨g, hs, hc, -⟩ := (hK.isOpen_compl).exists_contDiff_support_eq (n := ⊤)
  refine ⟨g, hc, fun s => ?_⟩
  have := congrArg (s ∈ ·) hs
  simp only [Function.mem_support, mem_compl_iff, eq_iff_iff] at this
  tauto

lemma chain (f B C : ℝ → ℝ) (hBd : ∀ x, HasDerivAt B (f x) x)
    (hCd : ∀ x, HasDerivAt C (2 * x * f x) x) :
    ∀ (a b : ℝ → ℝ) x u v, HasDerivAt a u x → HasDerivAt b v x →
      HasDerivAt (fun y => surface B C (a y) (b y)) (speed f (a x) (b x) u v) x := by
  intro a b x u v ha hb
  show HasDerivAt (fun y => (b y, a y * b y - B (a y), a y ^ 2 * b y - C (a y)))
    (v, u*(b x - f (a x)) + a x * v, 2 * a x * u * (b x - f (a x)) + a x ^ 2 * v) x
  refine hb.prodMk (HasDerivAt.prodMk ?_ ?_)
  · exact ((ha.mul hb).sub ((hBd (a x)).comp x ha)).congr_deriv (by ring)
  · exact (((ha.pow 2).mul hb).sub ((hCd (a x)).comp x ha)).congr_deriv (by
      norm_num; ring)

theorem OMA.solution : type_of% @OMA.S_mo_413652.main := by
  intro K hK hD
  obtain ⟨g, hg, hgK⟩ := bump K hK
  obtain ⟨f, hf, hfd⟩ := antideriv g hg
  obtain ⟨B, hB, hBd⟩ := antideriv f hf
  obtain ⟨C, hC, hCd⟩ := antideriv (fun s => 2 * s * f s)
    ((contDiff_const.mul contDiff_id).mul hf)
  have h2 := chain f B C hBd hCd
  refine ⟨f, B, C, hf, hB, hC, fun s => ⟨(hBd s).deriv, (hCd s).deriv, ?_⟩, h2, ?_, ?_, ?_⟩
  · rw [(hfd s).deriv]; exact hgK s
  · intro s t u v hst
    have hp : t - f s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hst)
    refine ⟨by simp only [normal, speed]; ring, ⟨fun h => ?_, fun ⟨hu, hv⟩ => ?_⟩⟩
    · simp only [speed, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
      obtain ⟨hv, h1, -⟩ := h
      subst hv
      refine ⟨?_, rfl⟩
      simpa [hp] using h1
    · subst hu; subst hv; simp [speed]
  · intro a b P V x hx hev
    have hsp : ∀ᶠ y in 𝓝 x, speed f (a y) (b y) (deriv a y) (deriv b y) = V := by
      filter_upwards [hev.eventually_nhds] with y hy
      obtain ⟨hda, hdb, -⟩ := hy.self_of_nhds
      have h1 := h2 a b y _ _ hda.hasDerivAt hdb.hasDerivAt
      have h3 : HasDerivAt (fun z => P + z • V) V y := by
        simpa using ((hasDerivAt_id y).smul_const V).const_add P
      refine h1.unique (h3.congr_of_eventuallyEq ?_)
      filter_upwards [hy] with z hz using hz.2.2
    have hq : ∀ᶠ y in 𝓝 x, -(a y)^2 * V.1 + 2 * a y * V.2.1 - V.2.2 = 0 := by
      filter_upwards [hsp] with y hy
      simp only [speed, Prod.ext_iff] at hy
      obtain ⟨h1, h2, h3⟩ := hy
      rw [← h1, ← h2, ← h3]; ring
    obtain ⟨hda, -, -⟩ := hev.self_of_nhds
    have hD0 := ((((hda.hasDerivAt.pow 2).mul_const V.1).neg).add
      ((hda.hasDerivAt.const_mul 2).mul_const V.2.1)).sub_const V.2.2
    have hD2 : HasDerivAt (fun y => -(a y)^2 * V.1 + 2 * a y * V.2.1 - V.2.2) 0 x :=
      (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hq
    have hD1 := hD0.congr_of_eventuallyEq
      (f₁ := fun y => -(a y)^2 * V.1 + 2 * a y * V.2.1 - V.2.2)
      (Eventually.of_forall fun y => by simp)
    have e := hD1.unique hD2
    have hx' := hsp.self_of_nhds
    simp only [speed, Prod.ext_iff] at hx'
    obtain ⟨h1, h2', h3⟩ := hx'
    have hp : b x - f (a x) > 0 := sub_pos.mpr hx
    have : 2 * (deriv a x)^2 * (b x - f (a x)) = 0 := by
      rw [← h1, ← h2'] at e; norm_num at e; linear_combination e
    have h4 : (deriv a x)^2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · simpa using h
      · linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4
  · intro s
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hc
      have e1 := hb (y := s) (by simp [hε])
      have e2 := hb (y := s + ε/2) (by
        rw [Real.dist_eq]; rw [abs_of_pos (by linarith)] <;> linarith)
      simp [dir] at e1 e2
      linarith
    · rintro ⟨P, hP⟩
      have hf1 : ∀ᶠ y in 𝓝 s, f y = P.1 := by
        filter_upwards [hP.eventually_nhds] with y hy
        have h1 := ((hasDerivAt_id y).mul_const P.1).sub (hBd y)
        have h3 : HasDerivAt (fun z => z * P.1 - B z) 0 y :=
          (hasDerivAt_const y P.2.1).congr_of_eventuallyEq (by
            filter_upwards [hy] with z hz
            simp only [surface, Prod.ext_iff] at hz
            exact hz.2.1)
        have := h1.unique h3
        simp at this; linarith
      have hg0 : ∀ᶠ y in 𝓝 s, y ∈ K := by
        filter_upwards [hf1.eventually_nhds] with y hy
        rw [← hgK]
        exact (hfd y).unique ((hasDerivAt_const y P.1).congr_of_eventuallyEq hy)
      obtain ⟨U, hUK, hU, hsU⟩ := mem_nhds_iff.mp hg0
      obtain ⟨z, hz1, hz2⟩ := hD.inter_open_nonempty U hU ⟨s, hsU⟩
      exact hz2 (hUK hz1)
    · intro r d henv
      filter_upwards [henv] with x ⟨hr, hs⟩
      have h1 := h2 id r x 1 (d x) (hasDerivAt_id x) hr
      have := h1.unique hs
      simp only [speed, dir, id, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
      obtain ⟨-, h, -⟩ := this
      linarith
    · constructor
      · rintro ⟨r, d, henv, hd⟩ hs
        have hrf : r =ᶠ[𝓝 s] f := by
          filter_upwards [henv] with x ⟨hr, hs⟩
          have h1 := h2 id r x 1 (d x) (hasDerivAt_id x) hr
          have := h1.unique hs
          simp only [speed, dir, id, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at this
          obtain ⟨-, h, -⟩ := this
          linarith
        have h1 := (henv.self_of_nhds.1).congr_of_eventuallyEq hrf.symm
        have := h1.unique (hfd s)
        exact hd (this.trans ((hgK s).mpr hs))
      · intro hs
        refine ⟨f, g, Eventually.of_forall fun x => ⟨hfd x, ?_⟩, fun h => hs ((hgK s).mp h)⟩
        have := h2 (fun y => y) f x 1 (g x) (hasDerivAt_id' x) (hfd x)
        convert this using 1
        all_goals first | rfl | (ext <;> simp [speed, dir] <;> ring)
