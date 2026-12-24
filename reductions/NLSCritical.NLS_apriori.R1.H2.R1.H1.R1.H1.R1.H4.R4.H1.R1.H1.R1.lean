import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H1.R1.H1.R1` of global smooth spatially-Schwartz Cauchy existence `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H1.R1.H1`
(Wave-3 reduction into 4 Wave-4 leaves: local Schwartz LWP, uniqueness, time-derivative `L^2` bootstrap,
and energy/mass/elliptic/Fourier-Sobolev bundle).
Credit: @ssydyc2

- `H1`: Local smooth spatially-Schwartz Cauchy existence with uniform `H^2`-controlled lifespan `T(B) > 0`.
- `H2`: Shifted uniqueness of `LocalSchwartzSolution` on overlapping intervals.
- `H3`: Uniform a priori `L^2` bound on `∂_t u` on `(-l, l)` from `L10_local l s.u <= M_e` (given energy conservation and Fourier Laplacian).
- `H4`: Energy conservation, mass conservation, elliptic `‖Δ u‖_2 <= ‖∂_t u‖_2` with boundary extension, gradient interpolation & `H^2 -> L^10` embedding, and Fourier Laplacian identities.
- `main`: combines `H3` and `H4` into a uniform a priori `H^2` bound, then inductively extends a local Schwartz solution in steps of `T(B)/2` and glues into global smooth `v`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1_H1_R1

open MeasureTheory Set Filter Topology Real NLSCritical Complex Function EuclideanSpace
open scoped Laplacian ContDiff ENNReal

private lemma restrict_local_sol {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) (hle : l₂ ≤ l₁)
    (s : LocalSchwartzSolution l₁) :
    ∃ s' : LocalSchwartzSolution l₂, ∀ t ∈ Icc (-l₂) l₂, ∀ y, s'.u t y = s.u t y := by
  have hsub : Icc (-l₂) l₂ ⊆ Icc (-l₁) l₁ := Icc_subset_Icc (by linarith) hle
  refine ⟨
    { u := s.u
      smooth := s.smooth.mono (Set.prod_mono hsub Subset.rfl)
      schwartz := fun t ht => s.schwartz t (hsub ht)
      L10_loc := s.L10_loc.mono_set hsub
      C0H1 := by
        obtain ⟨w, hw⟩ := s.C0H1
        exact ⟨w, fun t ht => hw t (hsub ht)⟩
      solution := fun t ht y => s.solution t (hsub ht) y },
    fun _ _ _ => rfl⟩

private lemma continuous_piecewise_three {X : Type*} [TopologicalSpace X]
    {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → X}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfa : f a = g a) (hgb : g b = h b) :
    Continuous (fun t : ℝ => if t < a then f t else if t ≤ b then g t else h t) := by
  have h1 : Continuous (fun t : ℝ => if t ≤ b then g t else h t) :=
    Continuous.if_le hg hh continuous_id continuous_const (fun t ht => by rw [ht, hgb])
  have h2 : Continuous (fun t : ℝ => if t ≤ a then f t else if t ≤ b then g t else h t) :=
    Continuous.if_le hf h1 continuous_id continuous_const (fun t ht => by rw [ht, if_pos hab, hfa])
  refine h2.congr fun t => ?_
  by_cases hlt : t < a
  · rw [if_pos hlt.le, if_pos hlt]
  · push Not at hlt
    by_cases heq : t = a
    · subst heq; rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos hab, hfa]
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne hlt (Ne.symm heq))), if_neg (not_lt.mpr hlt)]

set_option maxHeartbeats 800000 in
private lemma glue_three_local_sol {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (s₀ : LocalSchwartzSolution L) (s_neg s_pos : LocalSchwartzSolution T)
    (h_neg : ∀ t ∈ Icc (-L) (-L + min L T), ∀ y, s_neg.u (t + L) y = s₀.u t y)
    (h_pos : ∀ t ∈ Icc (L - min L T) L, ∀ y, s_pos.u (t - L) y = s₀.u t y) :
    ∃ s : LocalSchwartzSolution (L + T / 2), ∀ t ∈ Icc (-L) L, ∀ y, s.u t y = s₀.u t y := by
  set R3 := EuclideanSpace ℝ (Fin 3)
  set L' : ℝ := L + T / 2
  set δ : ℝ := min L T / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_L : δ ≤ L := by dsimp only [δ]; linarith [min_le_left L T]
  have hδ_le_T : δ ≤ T := by dsimp only [δ]; linarith [min_le_right L T]
  let u : ℝ → R3 → ℂ := fun t y =>
    if t < -L then s_neg.u (t + L) y else if t ≤ L then s₀.u t y else s_pos.u (t - L) y
  have hu_eq_neg : ∀ t : ℝ, t < -L + δ → ∀ y, u t y = s_neg.u (t + L) y := fun t ht y => by
    dsimp only [u]
    by_cases h1 : t < -L
    · rw [if_pos h1]
    · push Not at h1
      rw [if_neg (not_lt.mpr h1), if_pos (by linarith)]
      exact (h_neg t ⟨h1, by dsimp only [δ] at ht; linarith⟩ y).symm
  have hu_eq_mid : ∀ t ∈ Icc (-L) L, ∀ y, u t y = s₀.u t y := fun t ht y => by
    dsimp only [u]; rw [if_neg (not_lt.mpr ht.1), if_pos ht.2]
  have hu_eq_pos : ∀ t : ℝ, L - δ < t → ∀ y, u t y = s_pos.u (t - L) y := fun t ht y => by
    dsimp only [u]
    rw [if_neg (by linarith)]
    by_cases h2 : t ≤ L
    · rw [if_pos h2]
      exact (h_pos t ⟨by dsimp only [δ] at ht; linarith, h2⟩ y).symm
    · rw [if_neg h2]
  have hsmooth : ContDiffOn ℝ ∞ (uncurry u) (Icc (-L') L' ×ˢ univ) := by
    intro p hp
    rcases lt_or_ge p.1 (-L + δ) with h1 | h1
    · have hcd_shift : ContDiffWithinAt ℝ ∞ (fun q : ℝ × R3 => s_neg.u (q.1 + L) q.2)
          (Icc (-L') L' ×ˢ univ) p := by
        have hmap : MapsTo (fun q : ℝ × R3 => (q.1 + L, q.2)) (Icc (-L') (-L + δ) ×ˢ univ) (Icc (-T) T ×ˢ univ) := by
          intro q hq; refine ⟨⟨by dsimp only [L'] at hq; linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
        have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ × R3 => s_neg.u (q.1 + L) q.2) (Icc (-L') (-L + δ) ×ˢ univ) :=
          s_neg.smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn hmap
        have hmem : p ∈ Icc (-L') (-L + δ) ×ˢ (univ : Set R3) := ⟨⟨hp.1.1, h1.le⟩, trivial⟩
        refine (hcomp p hmem).congr_of_eventuallyEq_of_mem ?_ hmem |>.mono_of_mem_nhdsWithin ?_
        · exact EventuallyEq.rfl
        · have hopen : IsOpen (Iio (-L + δ) ×ˢ (univ : Set R3)) := isOpen_Iio.prod isOpen_univ
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨h1, trivial⟩), self_mem_nhdsWithin] with q hq1 hq2
          exact ⟨⟨hq2.1.1, hq1.1.le⟩, trivial⟩
      refine hcd_shift.congr_of_eventuallyEq ?_ (hu_eq_neg p.1 h1 p.2)
      have hopen : IsOpen (Iio (-L + δ) ×ˢ (univ : Set R3)) := isOpen_Iio.prod isOpen_univ
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨h1, trivial⟩)] with q hq
      exact hu_eq_neg q.1 hq.1 q.2
    · rcases lt_or_ge p.1 (L - δ) with h2 | h2
      · have hopen : IsOpen (Ioo (-L) L ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
        have hmem_oo : p ∈ Ioo (-L) L ×ˢ (univ : Set R3) := ⟨⟨by linarith, by linarith⟩, trivial⟩
        have hcd_mid : ContDiffAt ℝ ∞ (uncurry s₀.u) p :=
          (s₀.smooth p ⟨⟨by linarith, by linarith⟩, trivial⟩).contDiffAt
            (Filter.mem_of_superset (hopen.mem_nhds hmem_oo) (fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, trivial⟩))
        refine hcd_mid.contDiffWithinAt.congr_of_eventuallyEq ?_ (hu_eq_mid p.1 ⟨by linarith, by linarith⟩ p.2)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem_oo)] with q hq
        exact hu_eq_mid q.1 ⟨hq.1.1.le, hq.1.2.le⟩ q.2
      · have hlt_pos : L - δ < p.1 ∨ L - δ = p.1 := lt_or_eq_of_le h2
        -- Wait: if p.1 = L - δ, then -L < p.1 < L as well! Wait: L - δ > 0 > -L only if δ < 2L,
        -- and δ ≤ L, so L - δ ≥ 0 > -L ALWAYS! So p.1 = L - δ is ALSO in Ioo (-L) L!
        rcases hlt_pos with hgt | heq
        · have hcd_shift : ContDiffWithinAt ℝ ∞ (fun q : ℝ × R3 => s_pos.u (q.1 - L) q.2)
              (Icc (-L') L' ×ˢ univ) p := by
            have hmap : MapsTo (fun q : ℝ × R3 => (q.1 - L, q.2)) (Icc (L - δ) L' ×ˢ univ) (Icc (-T) T ×ˢ univ) := by
              intro q hq; refine ⟨⟨by linarith [hq.1.1], by dsimp only [L'] at hq; linarith [hq.1.2]⟩, trivial⟩
            have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ × R3 => s_pos.u (q.1 - L) q.2) (Icc (L - δ) L' ×ˢ univ) :=
              s_pos.smooth.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn hmap
            have hmem : p ∈ Icc (L - δ) L' ×ˢ (univ : Set R3) := ⟨⟨hgt.le, hp.1.2⟩, trivial⟩
            refine (hcomp p hmem).mono_of_mem_nhdsWithin ?_
            have hopen : IsOpen (Ioi (L - δ) ×ˢ (univ : Set R3)) := isOpen_Ioi.prod isOpen_univ
            filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hgt, trivial⟩), self_mem_nhdsWithin] with q hq1 hq2
            exact ⟨⟨hq1.1.le, hq2.1.2⟩, trivial⟩
          refine hcd_shift.congr_of_eventuallyEq ?_ (hu_eq_pos p.1 hgt p.2)
          have hopen : IsOpen (Ioi (L - δ) ×ˢ (univ : Set R3)) := isOpen_Ioi.prod isOpen_univ
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hgt, trivial⟩)] with q hq
          exact hu_eq_pos q.1 hq.1 q.2
        · have hopen : IsOpen (Ioo (-L) L ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
          have hmem_oo : p ∈ Ioo (-L) L ×ˢ (univ : Set R3) := ⟨⟨by linarith, by linarith⟩, trivial⟩
          have hcd_mid : ContDiffAt ℝ ∞ (uncurry s₀.u) p :=
            (s₀.smooth p ⟨⟨by linarith, by linarith⟩, trivial⟩).contDiffAt
              (Filter.mem_of_superset (hopen.mem_nhds hmem_oo) (fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, trivial⟩))
          refine hcd_mid.contDiffWithinAt.congr_of_eventuallyEq ?_ (hu_eq_mid p.1 ⟨by linarith, by linarith⟩ p.2)
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem_oo)] with q hq
          exact hu_eq_mid q.1 ⟨hq.1.1.le, hq.1.2.le⟩ q.2
  have hschwartz : ∀ t ∈ Icc (-L') L', ∃ f : SchwartzMap R3 ℂ, u t = f := fun t ht => by
    by_cases h1 : t < -L
    · obtain ⟨f, hf⟩ := s_neg.schwartz (t + L) ⟨by dsimp only [L'] at ht; linarith [ht.1], by linarith⟩
      exact ⟨f, funext fun y => by rw [hu_eq_neg t (by linarith) y, hf]⟩
    · push Not at h1
      by_cases h2 : t ≤ L
      · obtain ⟨f, hf⟩ := s₀.schwartz t ⟨h1, h2⟩
        exact ⟨f, funext fun y => by rw [hu_eq_mid t ⟨h1, h2⟩ y, hf]⟩
      · push Not at h2
        obtain ⟨f, hf⟩ := s_pos.schwartz (t - L) ⟨by linarith, by dsimp only [L'] at ht; linarith [ht.2]⟩
        exact ⟨f, funext fun y => by rw [hu_eq_pos t (by linarith) y, hf]⟩
  have hL10 : IntegrableOn (fun t => ∫ x : R3, ‖u t x‖ ^ 10) (Icc (-L') L') volume := by
    have h1 : IntegrableOn (fun t => ∫ x : R3, ‖u t x‖ ^ 10) (Icc (-L') (-L)) volume := by
      have hsh : IntegrableOn (fun t => ∫ x : R3, ‖s_neg.u (t + L) x‖ ^ 10) (Icc (-L') (-L)) volume := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) L
        have hpre : (fun t => t + L) ⁻¹' Icc (-T / 2) 0 = Icc (-L') (-L) := by
          ext t; simp only [mem_preimage, mem_Icc, L']; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight L)).mpr
          (s_neg.L10_loc.mono_set (Icc_subset_Icc (by linarith) (by linarith)))
      exact hsh.congr_fun (fun t ht => integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [hu_eq_neg t (by linarith [ht.2, hδ]) x])) measurableSet_Icc
    have h2 : IntegrableOn (fun t => ∫ x : R3, ‖u t x‖ ^ 10) (Icc (-L) L) volume :=
      s₀.L10_loc.congr_fun (fun t ht => integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [hu_eq_mid t ht x])) measurableSet_Icc
    have h3 : IntegrableOn (fun t => ∫ x : R3, ‖u t x‖ ^ 10) (Icc L L') volume := by
      have hsh : IntegrableOn (fun t => ∫ x : R3, ‖s_pos.u (t - L) x‖ ^ 10) (Icc L L') volume := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (-L)
        have hpre : (fun t => t + -L) ⁻¹' Icc 0 (T / 2) = Icc L L' := by
          ext t; simp only [mem_preimage, mem_Icc, L']; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
        have hsub : IntegrableOn (fun t => ∫ x : R3, ‖s_pos.u (t + -L) x‖ ^ 10) (Icc L L') volume := by
          rw [← hpre]
          exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight (-L))).mpr
            (s_pos.L10_loc.mono_set (Icc_subset_Icc (by linarith) (by linarith)))
        simpa only [sub_eq_add_neg] using hsub
      exact hsh.congr_fun (fun t ht => integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [hu_eq_pos t (by linarith [ht.1, hδ]) x])) measurableSet_Icc
    have hunion : Icc (-L') L' = (Icc (-L') (-L) ∪ Icc (-L) L) ∪ Icc L L' := by
      rw [Icc_union_Icc_eq_Icc (by dsimp only [L']; linarith) (by linarith),
        Icc_union_Icc_eq_Icc (by dsimp only [L']; linarith) (by dsimp only [L']; linarith)]
    rw [hunion]
    exact (h1.union h2).union h3
  have hC0H1 : ∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t ∈ Icc (-L') L', ∀ᵐ x, fderiv ℝ (u t) x = w t x := by
    obtain ⟨w₀, hw₀⟩ := s₀.C0H1
    obtain ⟨w_neg, hw_neg⟩ := s_neg.C0H1
    obtain ⟨w_pos, hw_pos⟩ := s_pos.C0H1
    have hwa : w_neg (-L + L) = w₀ (-L) := by
      apply Lp.ext
      have h0 : (-L + L : ℝ) = 0 := neg_add_cancel L
      have hfn : s_neg.u 0 = s₀.u (-L) := funext fun y => by
        simpa only [h0] using h_neg (-L) ⟨le_rfl, by linarith [lt_min hL hT]⟩ y
      filter_upwards [hw_neg 0 ⟨by linarith, by linarith⟩, hw₀ (-L) ⟨le_rfl, by linarith⟩] with y ha hb
      rw [h0, ← ha, ← hb, hfn]
    have hwb : w₀ L = w_pos (L - L) := by
      apply Lp.ext
      have h0 : (L - L : ℝ) = 0 := sub_self L
      have hfn : s_pos.u 0 = s₀.u L := funext fun y => by
        simpa only [h0] using h_pos L ⟨by linarith [lt_min hL hT], le_rfl⟩ y
      filter_upwards [hw₀ L ⟨by linarith, le_rfl⟩, hw_pos 0 ⟨by linarith, by linarith⟩] with y ha hb
      rw [h0, ← ha, ← hb, hfn]
    let wFun : ℝ → (R3 →₂[volume] R3 →L[ℝ] ℂ) := fun t =>
      if t < -L then w_neg (t + L) else if t ≤ L then w₀ t else w_pos (t - L)
    have hw_cont : Continuous wFun :=
      continuous_piecewise_three (by linarith)
        (w_neg.continuous.comp (continuous_id.add continuous_const))
        w₀.continuous
        (w_pos.continuous.comp (continuous_id.sub continuous_const)) hwa hwb
    refine ⟨⟨wFun, hw_cont⟩, fun t ht => ?_⟩
    by_cases h1 : t < -L
    · have hfn : u t = s_neg.u (t + L) := funext fun y => hu_eq_neg t (by linarith) y
      have hmem : t + L ∈ Icc (-T) T := ⟨by dsimp only [L'] at ht; linarith [ht.1], by linarith⟩
      simpa [wFun, h1, hfn] using hw_neg (t + L) hmem
    · push Not at h1
      by_cases h2 : t ≤ L
      · have hfn : u t = s₀.u t := funext fun y => hu_eq_mid t ⟨h1, h2⟩ y
        simpa [wFun, not_lt.mpr h1, h2, hfn] using hw₀ t ⟨h1, h2⟩
      · push Not at h2
        have hfn : u t = s_pos.u (t - L) := funext fun y => hu_eq_pos t (by linarith) y
        have hmem : t - L ∈ Icc (-T) T := ⟨by linarith, by dsimp only [L'] at ht; linarith [ht.2]⟩
        simpa [wFun, not_lt.mpr h1, not_le.mpr h2, hfn] using hw_pos (t - L) hmem
  have hsol : ∀ t ∈ Icc (-L') L', ∀ x, I * deriv (fun r => u r x) t + Δ (u t) x = ‖u t x‖ ^ 4 * u t x := by
    intro t ht x
    rcases lt_or_ge t (-L + δ) with h1 | h1
    · have hderiv : deriv (fun r => u r x) t = deriv (fun r => s_neg.u r x) (t + L) := by
        have hev : (fun r => u r x) =ᶠ[𝓝 t] (fun r => s_neg.u (r + L) x) := by
          filter_upwards [isOpen_Iio.mem_nhds h1] with r hr; exact hu_eq_neg r hr x
        rw [hev.deriv_eq]; exact deriv_comp_add_const (fun r => s_neg.u r x) L t
      have hslice : u t = s_neg.u (t + L) := funext fun y => hu_eq_neg t h1 y
      have hmem : t + L ∈ Icc (-T) T := ⟨by dsimp only [L'] at ht; linarith [ht.1], by linarith⟩
      rw [hderiv, hslice]; exact s_neg.solution (t + L) hmem x
    · rcases lt_or_ge t (L - δ) with h2 | h2
      · have hderiv : deriv (fun r => u r x) t = deriv (fun r => s₀.u r x) t := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-L) L from ⟨by linarith, by linarith⟩)] with r hr
          exact hu_eq_mid r ⟨hr.1.le, hr.2.le⟩ x
        have hslice : u t = s₀.u t := funext fun y => hu_eq_mid t ⟨by linarith, by linarith⟩ y
        rw [hderiv, hslice]; exact s₀.solution t ⟨by linarith, by linarith⟩ x
      · rcases lt_or_eq_of_le h2 with hgt | heq
        · have hderiv : deriv (fun r => u r x) t = deriv (fun r => s_pos.u r x) (t - L) := by
            have hev : (fun r => u r x) =ᶠ[𝓝 t] (fun r => s_pos.u (r - L) x) := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with r hr; exact hu_eq_pos r hr x
            rw [hev.deriv_eq]; exact deriv_comp_sub_const (fun r => s_pos.u r x) L t
          have hslice : u t = s_pos.u (t - L) := funext fun y => hu_eq_pos t hgt y
          have hmem : t - L ∈ Icc (-T) T := ⟨by linarith, by dsimp only [L'] at ht; linarith [ht.2]⟩
          rw [hderiv, hslice]; exact s_pos.solution (t - L) hmem x
        · have hderiv : deriv (fun r => u r x) t = deriv (fun r => s₀.u r x) t := by
            refine Filter.EventuallyEq.deriv_eq ?_
            filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-L) L from ⟨by linarith, by linarith⟩)] with r hr
            exact hu_eq_mid r ⟨hr.1.le, hr.2.le⟩ x
          have hslice : u t = s₀.u t := funext fun y => hu_eq_mid t ⟨by linarith, by linarith⟩ y
          rw [hderiv, hslice]; exact s₀.solution t ⟨by linarith, by linarith⟩ x
  exact ⟨⟨u, hsmooth, hschwartz, hL10, hC0H1, hsol⟩, hu_eq_mid⟩


/-- Local smooth spatially-Schwartz Cauchy existence with lifespan controlled by `H^2` norm. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  let H2sq (f : R3 → ℂ) := ∫ y : R3, (‖f y‖ ^ 2 + (∑ j : Fin 3, ‖fderiv ℝ f y (single j 1)‖ ^ 2) + ‖Δ f y‖ ^ 2)
  ∀ B : ℝ, 0 ≤ B → ∃ T > (0 : ℝ), ∀ φ : S, H2sq φ ≤ B →
    ∃ s : LocalSchwartzSolution T, ∀ y : R3, s.u 0 y = φ y

/-- Uniqueness of shifted local smooth spatially-Schwartz NLS solutions on overlapping intervals. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  ∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → ∀ (τ₁ τ₂ : ℝ) (s₁ : LocalSchwartzSolution l₁) (s₂ : LocalSchwartzSolution l₂),
    ∀ t₀ : ℝ, t₀ - τ₁ ∈ Icc (-l₁) l₁ → t₀ - τ₂ ∈ Icc (-l₂) l₂ → (∀ y : R3, s₁.u (t₀ - τ₁) y = s₂.u (t₀ - τ₂) y) →
    ∀ t : ℝ, t - τ₁ ∈ Icc (-l₁) l₁ → t - τ₂ ∈ Icc (-l₂) l₂ → ∀ y : R3, s₁.u (t - τ₁) y = s₂.u (t - τ₂) y

/-- Uniform a priori `L^2` bound on `∂_t u` on `(-l, l)` from `L10_local <= M_e`. -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
  (∀ f : S, ∀ ξ : R3, FourierTransform.fourier (fun x : R3 => Δ (f : R3 → ℂ) x) ξ =
    -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * FourierTransform.fourier (f : R3 → ℂ) ξ) →
  (∀ f : S, ∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ ^ 2 =
    ∫ ξ : R3, (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) →
  ∀ M_e D₀ : ℝ, 0 ≤ M_e → 0 ≤ D₀ →
    ∃ D : ℝ, 0 < D ∧ ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l,
      L10_local l s.u ≤ M_e →
      Real.sqrt (∫ x : R3, ‖Δ (s.u 0) x‖ ^ 2) + Real.sqrt (∫ x : R3, ‖s.u 0 x‖ ^ 10) ≤ D₀ →
      ∀ τ ∈ Ioo (-l) l, ∫⁻ x : R3, ENNReal.ofReal (‖deriv (fun r => s.u r x) τ‖ ^ 2) ≤ ENNReal.ofReal (D ^ 2)

/-- Energy & mass conservation, elliptic `Δ` bound with boundary extension, `H^2 -> L^10` & gradient interpolation, and Fourier Laplacian. -/
def H4 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  let H2sq (f : R3 → ℂ) := ∫ y : R3, (‖f y‖ ^ 2 + (∑ j : Fin 3, ‖fderiv ℝ f y (single j 1)‖ ^ 2) + ‖Δ f y‖ ^ 2)
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) ∧
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∫ x : R3, ‖s.u t x‖ ^ 2 = ∫ x : R3, ‖s.u 0 x‖ ^ 2) ∧
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ D : ℝ, 0 ≤ D →
    (∀ τ ∈ Ioo (-l) l, ∫⁻ x : R3, ENNReal.ofReal (‖deriv (fun r => s.u r x) τ‖ ^ 2) ≤ ENNReal.ofReal (D ^ 2)) →
    ∀ t ∈ Icc (-l) l, ∫ x : R3, ‖Δ (s.u t) x‖ ^ 2 ≤ D ^ 2) ∧
  (∃ C_inf > (0 : ℝ), ∀ f : S,
    (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (single j 1)‖ ^ 2 ≤
      Real.sqrt (∫ y : R3, ‖Δ (f : R3 → ℂ) y‖ ^ 2) * Real.sqrt (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2)) ∧
    ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 10 ≤ C_inf ^ 8 * (H2sq f) ^ 5 ∧
    H2sq f = (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2) + (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (single j 1)‖ ^ 2) +
      (∫ y : R3, ‖Δ (f : R3 → ℂ) y‖ ^ 2)) ∧
  (∀ f : S, ∀ ξ : R3, FourierTransform.fourier (fun x : R3 => Δ (f : R3 → ℂ) x) ξ =
    -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * FourierTransform.fourier (f : R3 → ℂ) ξ) ∧
  (∀ f : S, ∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ ^ 2 =
    ∫ ξ : R3, (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2)

section Main
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1.H1 := by
  intro hlwp huniq hdt hbundle
  refine ⟨?_, huniq⟩
  intro e M_e hMe hsub φ hφE
  rcases hbundle with ⟨hEcons, hMass, hEll, ⟨C_inf, hCinf_pos, hEmb⟩, hFlap, hPlanch⟩
  set R3 := EuclideanSpace ℝ (Fin 3)
  let H2sq : (R3 → ℂ) → ℝ := fun f => ∫ y : R3, (‖f y‖ ^ 2 + (∑ j : Fin 3, ‖fderiv ℝ f y (single j 1)‖ ^ 2) + ‖Δ f y‖ ^ 2)
  set B₀ : ℝ := max (H2sq φ) 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hφ_B₀ : H2sq φ ≤ B₀ := le_max_left _ _
  set D₀ : ℝ := Real.sqrt B₀ + C_inf ^ 4 * Real.sqrt (B₀ ^ 5)
  have hD₀_nn : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  obtain ⟨D, hD_pos, hD_bd⟩ := hdt hEcons hFlap hPlanch M_e D₀ hMe hD₀_nn
  set B : ℝ := B₀ + D * Real.sqrt B₀ + D ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_bd : ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l,
      energy (s.u 0) ≤ e → L10_local l s.u ≤ M_e → H2sq (s.u 0) ≤ B₀ →
      ∀ t ∈ Icc (-l) l, H2sq (s.u t) ≤ B := by
    intro l hl s _hE hL10 hH20 t ht
    obtain ⟨f₀, hf₀⟩ := s.schwartz 0 ⟨by linarith, hl.le⟩
    obtain ⟨ft, hft⟩ := s.schwartz t ht
    have hE0 := hEmb f₀
    have hEt := hEmb ft
    have hsplit0 : H2sq (s.u 0) = (∫ y : R3, ‖s.u 0 y‖ ^ 2) + (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (s.u 0) y (single j 1)‖ ^ 2) +
        (∫ y : R3, ‖Δ (s.u 0) y‖ ^ 2) := by
      rw [hf₀]; exact hE0.2.2
    have hL2_0 : ∫ y : R3, ‖s.u 0 y‖ ^ 2 ≤ B₀ := by
      have h1 : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (s.u 0) y (single j 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have h2 : 0 ≤ ∫ y : R3, ‖Δ (s.u 0) y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hLap_0 : ∫ y : R3, ‖Δ (s.u 0) y‖ ^ 2 ≤ B₀ := by
      have h1 : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (s.u 0) y (single j 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have h2 : 0 ≤ ∫ y : R3, ‖s.u 0 y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hL10_0 : Real.sqrt (∫ y : R3, ‖s.u 0 y‖ ^ 10) ≤ C_inf ^ 4 * Real.sqrt (B₀ ^ 5) := by
      have h1 : ∫ y : R3, ‖s.u 0 y‖ ^ 10 ≤ C_inf ^ 8 * (H2sq (s.u 0)) ^ 5 := by rw [hf₀]; exact hE0.2.1
      have hH20_nn : 0 ≤ H2sq (s.u 0) := by
        rw [hsplit0]
        exact add_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)
      have h2 : ∫ y : R3, ‖s.u 0 y‖ ^ 10 ≤ C_inf ^ 8 * B₀ ^ 5 :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH20_nn hH20 5) (by positivity))
      have hrt := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_mul (by positivity), show C_inf ^ 8 = (C_inf ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hrt
      exact hrt
    have hdt_oo := hD_bd l hl s hL10 (by dsimp only [D₀]; linarith [Real.sqrt_le_sqrt hLap_0])
    have hLap_t : ∫ y : R3, ‖Δ (s.u t) y‖ ^ 2 ≤ D ^ 2 := hEll l hl s D hD_pos.le hdt_oo t ht
    have hL2_t : ∫ y : R3, ‖s.u t y‖ ^ 2 ≤ B₀ := by rw [hMass l hl s t ht]; exact hL2_0
    have hGrad_t : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (s.u t) y (single j 1)‖ ^ 2 ≤ D * Real.sqrt B₀ := by
      have h1 : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (s.u t) y (single j 1)‖ ^ 2 ≤
          Real.sqrt (∫ y : R3, ‖Δ (s.u t) y‖ ^ 2) * Real.sqrt (∫ y : R3, ‖s.u t y‖ ^ 2) := by
        rw [hft]; exact hEt.1
      have h2 : Real.sqrt (∫ y : R3, ‖Δ (s.u t) y‖ ^ 2) ≤ D := by
        rw [← Real.sqrt_sq hD_pos.le]; exact Real.sqrt_le_sqrt hLap_t
      exact h1.trans (mul_le_mul h2 (Real.sqrt_le_sqrt hL2_t) (Real.sqrt_nonneg _) hD_pos.le)
    have hsplitt : H2sq (s.u t) = (∫ y : R3, ‖s.u t y‖ ^ 2) + (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (s.u t) y (single j 1)‖ ^ 2) +
        (∫ y : R3, ‖Δ (s.u t) y‖ ^ 2) := by
      rw [hft]; exact hEt.2.2
    rw [hsplitt]; dsimp only [B]; linarith
  set B' : ℝ := max B B₀
  have hB'_nn : 0 ≤ B' := le_trans hB_nn (le_max_left _ _)
  obtain ⟨T, hT_pos, hT_ex⟩ := hlwp B' hB'_nn
  have hstep_pos : 0 < T / 2 := half_pos hT_pos
  have hchain : ∀ n : ℕ, ∃ s : LocalSchwartzSolution (((n : ℝ) + 1) * (T / 2)),
      ∀ y : R3, s.u 0 y = φ y := by
    intro n; induction n with
    | zero =>
      obtain ⟨s₀, hs₀⟩ := hT_ex φ (hφ_B₀.trans (le_max_right _ _))
      have hlen : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
      rw [hlen, one_mul]
      obtain ⟨s', hs'⟩ := restrict_local_sol hstep_pos (by linarith) s₀
      exact ⟨s', fun y => by rw [hs' 0 ⟨by linarith, by linarith⟩ y, hs₀ y]⟩
    | succ n ih =>
      set L : ℝ := ((n : ℝ) + 1) * (T / 2)
      obtain ⟨sn, hsn0⟩ := ih
      have hL_pos : 0 < L := by dsimp only [L]; positivity
      have hsn0_fun : sn.u 0 = ⇑φ := funext fun y => hsn0 y
      have hsn_E : energy (sn.u 0) ≤ e := by rw [hsn0_fun]; exact hφE
      have hsn_L10 : L10_local L sn.u ≤ M_e := hsub L hL_pos sn hsn_E
      have hsn_H2 : H2sq (sn.u 0) ≤ B₀ := by rw [hsn0_fun]; exact hφ_B₀
      obtain ⟨f_pos, hf_pos⟩ := sn.schwartz L ⟨by linarith, le_rfl⟩
      obtain ⟨f_neg, hf_neg⟩ := sn.schwartz (-L) ⟨le_rfl, by linarith⟩
      have hpos_B' : H2sq f_pos ≤ B' := by
        rw [← hf_pos]; exact (hB_bd L hL_pos sn hsn_E hsn_L10 hsn_H2 L ⟨by linarith, le_rfl⟩).trans (le_max_left _ _)
      have hneg_B' : H2sq f_neg ≤ B' := by
        rw [← hf_neg]; exact (hB_bd L hL_pos sn hsn_E hsn_L10 hsn_H2 (-L) ⟨le_rfl, by linarith⟩).trans (le_max_left _ _)
      obtain ⟨s_pos, hs_pos0⟩ := hT_ex f_pos hpos_B'
      obtain ⟨s_neg, hs_neg0⟩ := hT_ex f_neg hneg_B'
      have hagree_pos : ∀ t ∈ Icc (L - min L T) L, ∀ y, s_pos.u (t - L) y = sn.u t y := fun t ht y => by
        have h := huniq T L hT_pos hL_pos L 0 s_pos sn L
          (by rw [sub_self]; exact ⟨by linarith, by linarith⟩)
          (by rw [sub_zero]; exact ⟨by linarith, le_rfl⟩)
          (fun z => by rw [sub_self, sub_zero, hs_pos0 z, hf_pos])
          t ⟨by linarith [ht.1, min_le_right L T], by linarith [ht.2]⟩
          (by rw [sub_zero]; exact ⟨by linarith [ht.1, min_le_left L T], ht.2⟩) y
        simpa only [sub_zero] using h
      have hagree_neg : ∀ t ∈ Icc (-L) (-L + min L T), ∀ y, s_neg.u (t + L) y = sn.u t y := fun t ht y => by
        have h := huniq T L hT_pos hL_pos (-L) 0 s_neg sn (-L)
          (by rw [sub_self]; exact ⟨by linarith, by linarith⟩)
          (by rw [sub_zero]; exact ⟨le_rfl, by linarith⟩)
          (fun z => by rw [sub_self, sub_zero, hs_neg0 z, hf_neg])
          t ⟨by linarith [ht.1], by linarith [ht.2, min_le_right L T]⟩
          (by rw [sub_zero]; exact ⟨ht.1, by linarith [ht.2, min_le_left L T]⟩) y
        simpa only [sub_neg_eq_add, sub_zero] using h
      obtain ⟨s_next, hs_next⟩ := glue_three_local_sol hL_pos hT_pos sn s_neg s_pos hagree_neg hagree_pos
      have heq_len : (((n + 1 : ℕ) : ℝ) + 1) * (T / 2) = L + T / 2 := by dsimp only [L]; push_cast; ring
      rw [heq_len]
      exact ⟨s_next, fun y => (hs_next 0 ⟨by linarith, by linarith⟩ y).trans (hsn0 y)⟩
  choose sn hsn0 using hchain
  have hsn_agree : ∀ (m n : ℕ) (t : ℝ),
      |t| ≤ ((m : ℝ) + 1) * (T / 2) → |t| ≤ ((n : ℝ) + 1) * (T / 2) → ∀ y : R3, (sn m).u t y = (sn n).u t y := by
    intro m n t htm htn y
    have hm_pos : 0 < ((m : ℝ) + 1) * (T / 2) := by positivity
    have hn_pos : 0 < ((n : ℝ) + 1) * (T / 2) := by positivity
    have h := huniq _ _ hm_pos hn_pos 0 0 (sn m) (sn n) 0
      (by rw [sub_zero]; exact ⟨by linarith, by linarith⟩)
      (by rw [sub_zero]; exact ⟨by linarith, by linarith⟩)
      (fun z => by rw [sub_zero, hsn0 m z, hsn0 n z])
      t (by rw [sub_zero]; exact abs_le.mp htm) (by rw [sub_zero]; exact abs_le.mp htn) y
    simpa only [sub_zero] using h
  let v : ℝ → R3 → ℂ := fun t y => (sn (Nat.ceil (|t| / (T / 2)))).u t y
  have hv_eq_sn : ∀ (n : ℕ) (t : ℝ), |t| ≤ ((n : ℝ) + 1) * (T / 2) → ∀ y : R3, (sn n).u t y = v t y := fun n t ht y => by
    dsimp only [v]
    have hc : |t| ≤ ((Nat.ceil (|t| / (T / 2)) : ℝ) + 1) * (T / 2) := by
      have h1 := (Nat.le_ceil (|t| / (T / 2))).trans (le_add_of_nonneg_right zero_le_one)
      have h2 := mul_le_mul_of_nonneg_right h1 hstep_pos.le
      rwa [div_mul_cancel₀ _ hstep_pos.ne'] at h2
    exact hsn_agree n (Nat.ceil (|t| / (T / 2))) t ht hc y
  have hv_smooth : ContDiff ℝ ∞ (uncurry v) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    set N : ℕ := Nat.ceil (|p.1| / (T / 2)) + 1
    set LN : ℝ := ((N : ℝ) + 1) * (T / 2)
    have hp_oo : p.1 ∈ Ioo (-LN) LN := by
      have h1 : |p.1| < LN := by
        have h2 := Nat.le_ceil (|p.1| / (T / 2))
        have h3 : |p.1| / (T / 2) < (N : ℝ) + 1 := by dsimp only [N]; push_cast; linarith
        exact (div_lt_iff₀ hstep_pos).mp h3
      exact abs_lt.mp h1
    have hopen : IsOpen (Ioo (-LN) LN ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
    have hcd_N : ContDiffAt ℝ ∞ (uncurry (sn N).u) p :=
      ((sn N).smooth p ⟨⟨hp_oo.1.le, hp_oo.2.le⟩, trivial⟩).contDiffAt
        (Filter.mem_of_superset (hopen.mem_nhds ⟨hp_oo, trivial⟩) (fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, trivial⟩))
    refine hcd_N.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hp_oo, trivial⟩] with q hq
    exact (hv_eq_sn N q.1 (abs_le.mpr ⟨hq.1.1.le, hq.1.2.le⟩) q.2).symm
  have hv0 : ∀ y : R3, v 0 y = φ y := fun y => by
    rw [← hv_eq_sn 0 0 (by simp [hstep_pos.le]) y, hsn0 0 y]
  have hv_loc : ∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y := fun l hl => by
    set N : ℕ := Nat.ceil (l / (T / 2))
    have hl_le : l ≤ ((N : ℝ) + 1) * (T / 2) := by
      have h1 := (Nat.le_ceil (l / (T / 2))).trans (le_add_of_nonneg_right zero_le_one)
      have h2 := mul_le_mul_of_nonneg_right h1 hstep_pos.le
      rwa [div_mul_cancel₀ _ hstep_pos.ne'] at h2
    obtain ⟨s', hs'⟩ := restrict_local_sol hl hl_le (sn N)
    exact ⟨s', fun t ht y => by rw [hs' t ht y]; exact hv_eq_sn N t ((abs_le.mpr ht).trans hl_le) y⟩
  exact ⟨v, hv_smooth, hv0, hv_loc⟩
end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1_H1_R1
