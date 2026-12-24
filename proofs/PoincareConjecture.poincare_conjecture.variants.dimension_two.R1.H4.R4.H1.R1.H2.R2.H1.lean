import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2
import Mathlib

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R2.H1`: every triangulated compact 2-manifold with boundary is homeomorphic to a
valid polygon space via the 2D disk interior lemma, combinatorial extraction, closed-disk surgery,
and spanning-tree assembly.
-/

open Set Filter Topology Finset
open scoped BigOperators Classical

namespace TriangulatedSurfaceClassification

/- Stage 1: 2D Disk Interior Lemma via winding-number lifts -/

section DiskInterior

private lemma re_div_pos_of_norm_sub_lt {z w : ℂ} (hz : z ≠ 0) (h : ‖w - z‖ < ‖z‖) :
    0 < (w / z).re := by
  have h1 : ‖w / z - 1‖ < 1 := by
    rw [show w / z - 1 = (w - z) / z by field_simp [hz], norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hz)).mpr h
  have hre : |(w / z - 1).re| ≤ ‖w / z - 1‖ := Complex.abs_re_le_norm _
  have hre' : (w / z - 1).re = (w / z).re - 1 := by simp
  rw [hre'] at hre
  have hlt : |(w / z).re - 1| < 1 := lt_of_le_of_lt hre h1
  linarith [(abs_lt.mp hlt).1]

private lemma mem_slitPlane_of_re_pos {z : ℂ} (h : 0 < z.re) : z ∈ Complex.slitPlane :=
  Or.inl h

private lemma continuous_log_div_of_re_pos {α : Type*} [TopologicalSpace α]
    {f g : α → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ a, g a ≠ 0) (hpos : ∀ a, 0 < (f a / g a).re) :
    Continuous (fun a => Complex.log (f a / g a)) := by
  have hdiv : Continuous (fun a => f a / g a) := hf.div hg hg0
  refine continuous_iff_continuousAt.mpr fun a => ?_
  exact (continuousAt_clog (mem_slitPlane_of_re_pos (hpos a))).comp
    (f := fun a => f a / g a) hdiv.continuousAt

private lemma exists_log_lift_Icc {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hnorm_cont : ContinuousOn (fun t => ‖γ t‖) (Icc 0 1) := continuous_norm.comp_continuousOn hcont
  obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn ⟨0, by norm_num⟩ hnorm_cont
  set δ : ℝ := ‖γ t₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hne t₀ ht₀)
  have huc : UniformContinuousOn γ (Icc 0 1) := hcomp.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hε, hε_bound⟩ := huc (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < 1 / ε := by positivity
    have h1 : (0 : ℝ) < (N : ℝ) := lt_trans this hN
    exact_mod_cast h1
  have hstep : (1 : ℝ) / (N : ℝ) < ε := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rw [div_lt_iff₀ hN0]
    have h1 := (div_lt_iff₀ hε).mp hN
    linarith
  have hseg : ∀ k : ℕ, k ≤ N →
      ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 ((k : ℝ) / (N : ℝ))) ∧
        ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), Complex.exp (L t) = γ t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Complex.log (γ 0), continuousOn_const, fun t ht => ?_⟩
      have ht0 : t = 0 := by simp at ht; linarith
      subst ht0
      exact Complex.exp_log (hne 0 (by norm_num))
    | succ k ih =>
      intro hkN
      obtain ⟨L₀, hL₀_cont, hL₀_exp⟩ := ih (Nat.le_of_succ_le hkN)
      set a : ℝ := (k : ℝ) / (N : ℝ)
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := by
        dsimp [a, b]
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN0.le
      have hb1 : b ≤ 1 := by
        dsimp [b]
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        rw [div_le_one hN0]
        exact_mod_cast hkN
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
      have hba_lt : b - a < ε := by
        have hsub : b - a = 1 / (N : ℝ) := by
          dsimp [a, b]
          push_cast
          ring
        rw [hsub]
        exact hstep
      have hre_pos : ∀ t ∈ Icc a b, 0 < (γ t / γ a).re := by
        intro t ht
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        have hdist : dist t a < ε := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        have hlt : ‖γ t - γ a‖ < ‖γ a‖ := by
          have h1 : ‖γ t - γ a‖ < δ / 2 := by
            simpa [dist_eq_norm] using hε_bound t ht_mem a ha_mem hdist
          have h2 : δ ≤ ‖γ a‖ := hmin ha_mem
          linarith
        exact re_div_pos_of_norm_sub_lt (hne a ha_mem) hlt
      let L₁ : ℝ → ℂ := fun t => if t ≤ a then L₀ t else L₀ a + Complex.log (γ t / γ a)
      have hL₁_right : ContinuousOn (fun t => L₀ a + Complex.log (γ t / γ a)) (Icc a b) := by
        refine continuousOn_const.add ?_
        intro t ht
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        have hdiv_cont : ContinuousWithinAt (fun s => γ s / γ a) (Icc a b) t :=
          (hcont.mono (fun s hs => ⟨ha0.trans hs.1, hs.2.trans hb1⟩) t ht).div_const (γ a)
        exact (continuousAt_clog (mem_slitPlane_of_re_pos (hre_pos t ht))).comp_continuousWithinAt
          (f := fun s => γ s / γ a) hdiv_cont
      have hL₁_eq_left : EqOn L₁ L₀ (Icc 0 a) := fun t ht => by simp [L₁, ht.2]
      have hL₁_eq_right : EqOn L₁ (fun t => L₀ a + Complex.log (γ t / γ a)) (Icc a b) := by
        intro t ht
        by_cases hta : t = a
        · subst hta
          simp [L₁, div_self (hne a ha_mem)]
        · have hgt : ¬ t ≤ a := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm hta))
          simp [L₁, hgt]
      have hL₁_cont : ContinuousOn L₁ (Icc 0 b) := by
        have hunion : Icc (0 : ℝ) b = Icc 0 a ∪ Icc a b := (Icc_union_Icc_eq_Icc ha0 hab).symm
        rw [hunion]
        exact (hL₀_cont.congr hL₁_eq_left).union_of_isClosed (hL₁_right.congr hL₁_eq_right)
          isClosed_Icc isClosed_Icc
      refine ⟨L₁, hL₁_cont, fun t ht => ?_⟩
      by_cases hta : t ≤ a
      · simp only [L₁, if_pos hta]
        exact hL₀_exp t ⟨ht.1, hta⟩
      · simp only [L₁, if_neg hta]
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hb1⟩
        have hdiv_ne : γ t / γ a ≠ 0 := div_ne_zero (hne t ht_mem) (hne a ha_mem)
        rw [Complex.exp_add, hL₀_exp a ⟨ha0, le_rfl⟩, Complex.exp_log hdiv_ne,
          mul_div_cancel₀ _ (hne a ha_mem)]
  obtain ⟨L, hL_cont, hL_exp⟩ := hseg N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (by positivity)
  rw [hNN] at hL_cont hL_exp
  exact ⟨L, hL_cont, hL_exp⟩

private lemma int_const_of_exp_eq_one_on_Icc {f : ℝ → ℂ} (hcont : ContinuousOn f (Icc 0 1))
    (hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (f t) = 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 := by
  let g : Icc (0 : ℝ) 1 → ℤ := fun t => Classical.choose (Complex.exp_eq_one_iff.mp (hexp t.1 t.2))
  have hg_spec : ∀ t : Icc (0 : ℝ) 1, f t.1 = (g t : ℂ) * (2 * Real.pi * Complex.I) :=
    fun t => Classical.choose_spec (Complex.exp_eq_one_iff.mp (hexp t.1 t.2))
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfg : ∀ t : Icc (0 : ℝ) 1, (g t : ℝ) = (f t.1 / (2 * Real.pi * Complex.I)).re := by
    intro t
    rw [hg_spec t, mul_div_cancel_right₀ _ hpiI]
    simp
  have hg_cont_real : Continuous (fun t : Icc (0 : ℝ) 1 => (g t : ℝ)) := by
    have h1 : Continuous (fun t : Icc (0 : ℝ) 1 => (f t.1 / (2 * Real.pi * Complex.I)).re) :=
      Complex.continuous_re.comp ((hcont.comp_continuous continuous_subtype_val (fun t => t.2)).div_const _)
    exact h1.congr fun t => (hfg t).symm
  have hg_loc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_continuous]
    rw [continuous_discrete_rng]
    intro k
    have hpre : g ⁻¹' {k} = (fun t : Icc (0 : ℝ) 1 => (g t : ℝ)) ⁻¹' Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo]
      constructor
      · intro h; rw [h]; constructor <;> linarith
      · intro ⟨h1, h2⟩
        have hlt1 : k - 1 < g t := by
          have : ((k - 1 : ℤ) : ℝ) < (g t : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hlt2 : g t < k + 1 := by
          have : (g t : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    rw [hpre]
    exact isOpen_Ioo.preimage hg_cont_real
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  intro t ht
  have heq : g ⟨t, ht⟩ = g ⟨0, by norm_num⟩ := hg_loc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  rw [hg_spec ⟨t, ht⟩, hg_spec ⟨0, by norm_num⟩, heq]

private lemma lift_diff_unique {γ L₁ L₂ : ℝ → ℂ}
    (hL₁ : ContinuousOn L₁ (Icc 0 1)) (hL₂ : ContinuousOn L₂ (Icc 0 1))
    (he₁ : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₁ t) = γ t)
    (he₂ : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₂ t) = γ t)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    L₁ 1 - L₁ 0 = L₂ 1 - L₂ 0 := by
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₁ t - L₂ t) = 1 := by
    intro t ht
    rw [Complex.exp_sub, he₁ t ht, he₂ t ht, div_self (hne t ht)]
  have hconst := int_const_of_exp_eq_one_on_Icc (hL₁.sub hL₂) hexp 1 (by norm_num)
  simp only [Pi.sub_apply] at hconst
  linear_combination hconst

private lemma lift_diff_homotopy {H : ℝ × ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ≠ 0)
    (hH_loop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1)) :
    ∀ L₀ L₁ : ℝ → ℂ,
      ContinuousOn L₀ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₀ t) = H (0, t)) →
      ContinuousOn L₁ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₁ t) = H (1, t)) →
      L₀ 1 - L₀ 0 = L₁ 1 - L₁ 0 := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn ⟨(0, 0), by norm_num⟩
    (continuous_norm.comp_continuousOn hH_cont)
  set δ : ℝ := ‖H p₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hH_ne p₀ hp₀)
  have huc : UniformContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hε, hε_bound⟩ := huc (δ / 2) (by positivity)
  have hclose : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, |s₂ - s₁| < ε →
      ∀ L₁ L₂ : ℝ → ℂ,
        ContinuousOn L₁ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₁ t) = H (s₁, t)) →
        ContinuousOn L₂ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₂ t) = H (s₂, t)) →
        L₁ 1 - L₁ 0 = L₂ 1 - L₂ 0 := by
    intro s₁ hs₁ s₂ hs₂ hdist L₁ L₂ hL₁ he₁ hL₂ he₂
    have hre : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (H (s₂, t) / H (s₁, t)).re := by
      intro t ht
      have hdistp : dist (s₂, t) (s₁, t) < ε := by
        rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
        exact hdist
      have hlt : ‖H (s₂, t) - H (s₁, t)‖ < ‖H (s₁, t)‖ := by
        have h1 : ‖H (s₂, t) - H (s₁, t)‖ < δ / 2 := by
          simpa [dist_eq_norm] using hε_bound (s₂, t) ⟨hs₂, ht⟩ (s₁, t) ⟨hs₁, ht⟩ hdistp
        have h2 : δ ≤ ‖H (s₁, t)‖ := hmin ⟨hs₁, ht⟩
        linarith
      exact re_div_pos_of_norm_sub_lt (hH_ne (s₁, t) ⟨hs₁, ht⟩) hlt
    let L₂' : ℝ → ℂ := fun t => L₁ t + Complex.log (H (s₂, t) / H (s₁, t))
    have hL₂'_cont : ContinuousOn L₂' (Icc 0 1) := by
      refine hL₁.add ?_
      intro t ht
      have h1 : ContinuousOn (fun u => H (s₂, u)) (Icc 0 1) :=
        hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hs₂, hu⟩)
      have h2 : ContinuousOn (fun u => H (s₁, u)) (Icc 0 1) :=
        hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hs₁, hu⟩)
      have hdiv : ContinuousWithinAt (fun u => H (s₂, u) / H (s₁, u)) (Icc 0 1) t :=
        (h1 t ht).div (h2 t ht) (hH_ne (s₁, t) ⟨hs₁, ht⟩)
      exact (continuousAt_clog (mem_slitPlane_of_re_pos (hre t ht))).comp_continuousWithinAt
        (f := fun u => H (s₂, u) / H (s₁, u)) hdiv
    have hL₂'_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₂' t) = H (s₂, t) := by
      intro t ht
      dsimp [L₂']
      rw [Complex.exp_add, he₁ t ht, Complex.exp_log (div_ne_zero (hH_ne (s₂, t) ⟨hs₂, ht⟩) (hH_ne (s₁, t) ⟨hs₁, ht⟩)),
        mul_div_cancel₀ _ (hH_ne (s₁, t) ⟨hs₁, ht⟩)]
    have huniq := lift_diff_unique hL₂'_cont hL₂ hL₂'_exp he₂ (fun t ht => hH_ne (s₂, t) ⟨hs₂, ht⟩)
    have hlog_eq : Complex.log (H (s₂, 1) / H (s₁, 1)) = Complex.log (H (s₂, 0) / H (s₁, 0)) := by
      rw [hH_loop s₂ hs₂, hH_loop s₁ hs₁]
    dsimp [L₂'] at huniq
    linear_combination huniq - hlog_eq
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
    exact_mod_cast this
  have hstep : (1 : ℝ) / (N : ℝ) < ε := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rw [div_lt_iff₀ hN0]
    linarith [(div_lt_iff₀ hε).mp hN]
  have hchain : ∀ k : ℕ, k ≤ N →
      ∀ L₀ Lk : ℝ → ℂ,
        ContinuousOn L₀ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₀ t) = H (0, t)) →
        ContinuousOn Lk (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (Lk t) = H ((k : ℝ) / (N : ℝ), t)) →
        L₀ 1 - L₀ 0 = Lk 1 - Lk 0 := by
    intro k
    induction k with
    | zero =>
      intro _ L₀ L₀' h0 e0 h0' e0'
      simp only [Nat.cast_zero, zero_div] at e0'
      exact lift_diff_unique h0 h0' e0 e0' (fun t ht => hH_ne (0, t) ⟨by norm_num, ht⟩)
    | succ k ih =>
      intro hkN L₀ Lsucc h0 e0 hsucc esucc
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hk_mem : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hN0]
        exact_mod_cast Nat.le_of_succ_le hkN
      have hs_mem : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hN0]
        exact_mod_cast hkN
      have hk_cont : ContinuousOn (fun t => H ((k : ℝ) / (N : ℝ), t)) (Icc 0 1) :=
        hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hk_mem, ht⟩)
      obtain ⟨Lk, hLk_cont, hLk_exp⟩ := exists_log_lift_Icc hk_cont
        (fun t ht => hH_ne ((k : ℝ) / (N : ℝ), t) ⟨hk_mem, ht⟩)
      have h1 := ih (Nat.le_of_succ_le hkN) L₀ Lk h0 e0 hLk_cont hLk_exp
      have hdist : |((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)| < ε := by
        have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; ring
        rw [hsub, abs_of_pos (by positivity)]
        exact hstep
      have h2 := hclose _ hk_mem _ hs_mem hdist Lk Lsucc hLk_cont hLk_exp hsucc esucc
      exact h1.trans h2
  intro L₀ L₁ h0 e0 h1 e1
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (by positivity)
  exact hchain N le_rfl L₀ L₁ h0 e0 h1 (by simpa [hNN] using e1)

private lemma odd_loop_lift_diff_ne_zero {γ L : ℝ → ℂ}
    (hL_cont : ContinuousOn L (Icc 0 1))
    (hL_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0)
    (hodd : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γ (t + 1 / 2) = -γ t) :
    L 1 - L 0 ≠ 0 := by
  let f : ℝ → ℂ := fun t => L (t / 2 + 1 / 2) - L (t / 2) - Real.pi * Complex.I
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => L (t / 2 + 1 / 2)) (Icc 0 1) :=
      hL_cont.comp ((continuousOn_id.div_const 2).add continuousOn_const)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have h2 : ContinuousOn (fun t : ℝ => L (t / 2)) (Icc 0 1) :=
      hL_cont.comp (continuousOn_id.div_const 2)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact (h1.sub h2).sub continuousOn_const
  have hf_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (f t) = 1 := by
    intro t ht
    have ht1 : t / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht1' : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨ht1.1, by linarith [ht1.2]⟩
    have ht2' : t / 2 + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
    dsimp [f]
    rw [Complex.exp_sub, Complex.exp_sub, hL_exp _ ht2', hL_exp _ ht1', hodd _ ht1,
      Complex.exp_pi_mul_I, neg_div, div_self (hne _ ht1')]
    norm_num
  have hconst := int_const_of_exp_eq_one_on_Icc hf_cont hf_exp 1 (by norm_num)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hf_exp 0 (by norm_num))
  have h0 : L (1 / 2) - L 0 = (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    dsimp [f] at hk
    norm_num at hk
    linear_combination hk
  have h1 : L 1 - L (1 / 2) = L (1 / 2) - L 0 := by
    dsimp [f] at hconst
    norm_num at hconst
    linear_combination hconst
  have htot : L 1 - L 0 = (2 * (k : ℂ) + 1) * (2 * Real.pi * Complex.I) := by
    linear_combination h1 + 2 * h0
  intro hzero
  rw [hzero] at htot
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk0 : (2 * (k : ℂ) + 1) = 0 := (mul_eq_zero.mp htot.symm).resolve_right hpiI
  have hkZ : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast hk0
  omega

theorem disk_interior_of_injective (g : Metric.closedBall (0 : ℂ) 1 → ℂ)
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) :
    g ⟨0, by simp⟩ ∈ interior (Set.range g) := by
  let D := Metric.closedBall (0 : ℂ) 1
  let z0 : D := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let zc (r t : ℝ) (hr : |r| ≤ 1) : D :=
    ⟨(r : ℂ) * Real.fourierChar t, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact hr⟩
  let H₀ : ℝ × ℝ → ℂ := fun p =>
    let s := max 0 (min 1 p.1)
    g (zc ((1 + s) / 2) p.2 (by
      have hs0 : 0 ≤ s := le_max_left _ _
      have hs1 : s ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [abs_of_nonneg (by linarith)]
      linarith)) -
    g (zc (-(1 - s) / 2) p.2 (by
      have hs0 : 0 ≤ s := le_max_left _ _
      have hs1 : s ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [abs_le]; constructor <;> linarith))
  have hH₀_cont : Continuous H₀ := by
    dsimp [H₀, zc]
    have hs : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) (min 1 p.1)) :=
      continuous_const.max (continuous_const.min continuous_fst)
    have h1 : Continuous (fun p : ℝ × ℝ =>
        (((1 + max (0 : ℝ) (min 1 p.1)) / 2 : ℝ) : ℂ) * (Real.fourierChar p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp ((continuous_const.add hs).div_const 2)).mul
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × ℝ =>
        ((-(1 - max (0 : ℝ) (min 1 p.1)) / 2 : ℝ) : ℂ) * (Real.fourierChar p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp ((continuous_const.sub hs).neg.div_const 2)).mul
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_snd))
    exact (hg_cont.comp (h1.subtype_mk _)).sub (hg_cont.comp (h2.subtype_mk _))
  have hH₀_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H₀ p ≠ 0 := by
    intro p hp h0
    have hs_eq : max 0 (min 1 p.1) = p.1 := by
      rw [min_eq_right hp.1.2, max_eq_right hp.1.1]
    have heq := hg_inj (sub_eq_zero.mp h0)
    have hval := congrArg Subtype.val heq
    dsimp [zc] at hval
    simp only [hs_eq] at hval
    have hfc : (Real.fourierChar p.2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hsum : ((((1 + p.1) / 2 : ℝ) : ℂ) - (((-(1 - p.1) / 2 : ℝ) : ℂ))) * Real.fourierChar p.2 = 0 := by
      linear_combination hval
    have hcoeff : ((((1 + p.1) / 2 : ℝ) : ℂ) - (((-(1 - p.1) / 2 : ℝ) : ℂ))) = 1 := by
      push_cast; ring
    rw [hcoeff, one_mul] at hsum
    exact hfc hsum
  have hfc_add_one : ∀ t : ℝ, (Real.fourierChar (t + 1) : ℂ) = Real.fourierChar t := by
    intro t
    rw [Real.fourierChar_apply, Real.fourierChar_apply]
    have : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hfc_add_half : ∀ t : ℝ, (Real.fourierChar (t + 1 / 2) : ℂ) = -Real.fourierChar t := by
    intro t
    rw [Real.fourierChar_apply, Real.fourierChar_apply]
    have : ((2 * Real.pi * (t + 1 / 2) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hH₀_loop : ∀ s ∈ Icc (0 : ℝ) 1, H₀ (s, 0) = H₀ (s, 1) := by
    intro s _
    dsimp [H₀, zc]
    have h01 : (Real.fourierChar 1 : ℂ) = Real.fourierChar 0 := by
      simpa using hfc_add_one 0
    congr 1 <;> congr 1 <;> apply Subtype.ext <;> simp [h01]
  have hγ₀_odd : ∀ t ∈ Icc (0 : ℝ) (1 / 2), H₀ (0, t + 1 / 2) = -H₀ (0, t) := by
    intro t _
    dsimp [H₀, zc]
    have h1 : ((-(1 - (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar (t + 1 / 2) =
        (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar t := by
      rw [hfc_add_half]; push_cast; ring
    have h2 : (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar (t + 1 / 2) =
        ((-(1 - (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar t := by
      rw [hfc_add_half]; push_cast; ring
    have hmax : max (0 : ℝ) (min 1 0) = 0 := by norm_num
    simp only [hmax]
    have hs1 : (⟨(((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar (t + 1 / 2), by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs]; norm_num⟩ : D) =
        ⟨((-(1 - (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar t, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs]; norm_num⟩ := Subtype.ext h2
    have hs2 : (⟨((-(1 - (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar (t + 1 / 2), by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs]; norm_num⟩ : D) =
        ⟨(((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * Real.fourierChar t, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs]; norm_num⟩ := Subtype.ext h1
    rw [hs1, hs2]
    ring
  let γ : ℝ → ℂ := fun t => g (zc 1 t (by norm_num)) - g z0
  have hH₀_one : ∀ t : ℝ, H₀ (1, t) = γ t := by
    intro t
    dsimp [H₀, γ, zc, z0]
    have hmax : max (0 : ℝ) (min 1 1) = 1 := by norm_num
    simp only [hmax]
    congr 1 <;> congr 1 <;> apply Subtype.ext <;> simp
  have hγ_cont : Continuous γ := by
    have h1 : Continuous (fun t : ℝ => H₀ (1, t)) := hH₀_cont.comp (continuous_const.prodMk continuous_id)
    exact h1.congr hH₀_one
  have hγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := by
    intro t ht
    rw [← hH₀_one t]
    exact hH₀_ne (1, t) ⟨by norm_num, ht⟩
  obtain ⟨L₀, hL₀_cont, hL₀_exp⟩ := exists_log_lift_Icc
    (hH₀_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht => hH₀_ne (0, t) ⟨by norm_num, ht⟩)
  obtain ⟨L₁, hL₁_cont, hL₁_exp⟩ := exists_log_lift_Icc hγ_cont.continuousOn hγ_ne
  have hL₁_ne : L₁ 1 - L₁ 0 ≠ 0 := by
    have h01 := lift_diff_homotopy hH₀_cont.continuousOn hH₀_ne hH₀_loop L₀ L₁
      hL₀_cont hL₀_exp hL₁_cont (fun t ht => by rw [hH₀_one]; exact hL₁_exp t ht)
    rw [← h01]
    exact odd_loop_lift_diff_ne_zero hL₀_cont hL₀_exp (fun t ht => hH₀_ne (0, t) ⟨by norm_num, ht⟩) hγ₀_odd
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
    (continuous_norm.comp hγ_cont).continuousOn
  set r : ℝ := ‖γ t₀‖
  have hr : 0 < r := norm_pos_iff.mpr (hγ_ne t₀ ht₀)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun w hw => ?_⟩
  by_contra hnotmem
  let H₁ : ℝ × ℝ → ℂ := fun p => g (zc 1 p.2 (by norm_num)) - (((1 - p.1 : ℝ) : ℂ) * g z0 + (p.1 : ℂ) * w)
  have hH₁_cont : Continuous H₁ := by
    dsimp [H₁, zc]
    have h1 : Continuous (fun p : ℝ × ℝ => ((1 : ℝ) : ℂ) * (Real.fourierChar p.2 : ℂ)) :=
      continuous_const.mul (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_snd))
    exact (hg_cont.comp (h1.subtype_mk _)).sub
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  have hH₁_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H₁ p ≠ 0 := by
    intro p hp h0
    have hsub : H₁ p = γ p.2 - (p.1 : ℂ) * (w - g z0) := by
      dsimp [H₁, γ]
      push_cast
      ring
    rw [hsub] at h0
    have heq : γ p.2 = (p.1 : ℂ) * (w - g z0) := sub_eq_zero.mp h0
    have hnorm : ‖γ p.2‖ = |p.1| * ‖w - g z0‖ := by
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : |p.1| ≤ 1 := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2
    have hlt_r : ‖w - g z0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hge_r : r ≤ ‖γ p.2‖ := hmin hp.2
    have hmul : |p.1| * ‖w - g z0‖ ≤ 1 * ‖w - g z0‖ :=
      mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    linarith
  have hH₁_loop : ∀ s ∈ Icc (0 : ℝ) 1, H₁ (s, 0) = H₁ (s, 1) := by
    intro s _
    dsimp [H₁, zc]
    have h01 : (Real.fourierChar 1 : ℂ) = Real.fourierChar 0 := by simpa using hfc_add_one 0
    congr 1; congr 1; apply Subtype.ext; simp [h01]
  let H₂ : ℝ × ℝ → ℂ := fun p =>
    let s := max 0 (min 1 p.1)
    g (zc s p.2 (by rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) (min_le_left _ _))) - w
  have hH₂_cont : Continuous H₂ := by
    dsimp [H₂, zc]
    have hs : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) (min 1 p.1)) :=
      continuous_const.max (continuous_const.min continuous_fst)
    have h1 : Continuous (fun p : ℝ × ℝ =>
        ((max (0 : ℝ) (min 1 p.1) : ℝ) : ℂ) * (Real.fourierChar p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp hs).mul
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_snd))
    exact (hg_cont.comp (h1.subtype_mk _)).sub continuous_const
  have hH₂_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H₂ p ≠ 0 := by
    intro p _ h0
    exact hnotmem ⟨_, sub_eq_zero.mp h0⟩
  have hH₂_loop : ∀ s ∈ Icc (0 : ℝ) 1, H₂ (s, 0) = H₂ (s, 1) := by
    intro s _
    dsimp [H₂, zc]
    have h01 : (Real.fourierChar 1 : ℂ) = Real.fourierChar 0 := by simpa using hfc_add_one 0
    congr 1; congr 1; apply Subtype.ext; simp [h01]
  obtain ⟨Lw, hLw_cont, hLw_exp⟩ := exists_log_lift_Icc
    (hH₁_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht => hH₁_ne (1, t) ⟨by norm_num, ht⟩)
  have hH₁_0 : ∀ t : ℝ, H₁ (0, t) = γ t := by
    intro t; dsimp [H₁, γ]; simp
  have hH₁_1_eq_H₂_1 : ∀ t : ℝ, H₁ (1, t) = H₂ (1, t) := by
    intro t
    dsimp [H₁, H₂, zc]
    have hmax : max (0 : ℝ) (min 1 1) = 1 := by norm_num
    congr 1
    · congr 1
      apply Subtype.ext
      simp
    · simp
  have hH₂_0 : ∀ t : ℝ, H₂ (0, t) = g z0 - w := by
    intro t
    dsimp [H₂, zc, z0]
    have hmax : max (0 : ℝ) (min 1 0) = 0 := by norm_num
    simp only [hmax]
    congr 1; congr 1; apply Subtype.ext; simp
  have hstep1 := lift_diff_homotopy hH₁_cont.continuousOn hH₁_ne hH₁_loop L₁ Lw
    hL₁_cont (fun t ht => by rw [hH₁_0]; exact hL₁_exp t ht) hLw_cont hLw_exp
  let Lc : ℝ → ℂ := fun _ => Complex.log (g z0 - w)
  have hLc_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (Lc t) = H₂ (0, t) := by
    intro t _
    rw [hH₂_0]
    exact Complex.exp_log (fun h0 => hnotmem ⟨z0, sub_eq_zero.mp h0⟩)
  have hstep2 := lift_diff_homotopy hH₂_cont.continuousOn hH₂_ne hH₂_loop Lc Lw
    continuousOn_const hLc_exp hLw_cont (fun t ht => by rw [← hH₁_1_eq_H₂_1]; exact hLw_exp t ht)
  have hLc0 : Lc 1 - Lc 0 = 0 := sub_self _
  exact hL₁_ne (hstep1.trans (hstep2.symm.trans hLc0))

end DiskInterior

/- Stage 2: Combinatorial 2-manifold extraction from a finite triangulation -/

section CombinatorialExtraction

abbrev TriCarrier {V : Type*} [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}

private lemma mem_triCarrier_basis {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {t : Finset V} (ht : t ∈ F) {v : V} (hv : v ∈ t) :
    (fun q : V => if q = v then (1 : ℝ) else 0) ∈ TriCarrier F := by
  refine ⟨⟨fun q => by dsimp only; split_ifs <;> norm_num, ?_⟩, t, ht, fun q hq => by
    dsimp only; rw [if_neg]; intro h; subst h; exact hq hv⟩
  simp

private lemma mem_triCarrier_edge_combo {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {t : Finset V} (ht : t ∈ F) {u v : V} (hu : u ∈ t) (hv : v ∈ t)
    (huv : u ≠ v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (fun q : V => if q = u then a else if q = v then b else 0) ∈ TriCarrier F := by
  refine ⟨⟨fun q => by dsimp only; split_ifs <;> linarith, ?_⟩, t, ht, fun q hq => by
    dsimp only
    have h1 : q ≠ u := fun h => hq (h ▸ hu)
    have h2 : q ≠ v := fun h => hq (h ▸ hv)
    simp [h1, h2]⟩
  have hsum : (∑ q : V, if q = u then a else if q = v then b else 0) = a + b := by
    rw [Finset.sum_eq_add u v huv]
    · simp [huv.symm]
    · intro q _ ⟨hqu, hqv⟩
      simp [hqu, hqv]
    · intro h; exact (h (Finset.mem_univ u)).elim
    · intro h; exact (h (Finset.mem_univ v)).elim
  rw [hsum, hab]

private lemma mem_triCarrier_tri_combo {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {t : Finset V} (ht : t ∈ F) {u v w : V}
    (hu : u ∈ t) (hv : v ∈ t) (hw : w ∈ t) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    (fun q : V => if q = u then a else if q = v then b else if q = w then c else 0) ∈ TriCarrier F := by
  refine ⟨⟨fun q => by dsimp only; split_ifs <;> linarith, ?_⟩, t, ht, fun q hq => by
    dsimp only
    have h1 : q ≠ u := fun h => hq (h ▸ hu)
    have h2 : q ≠ v := fun h => hq (h ▸ hv)
    have h3 : q ≠ w := fun h => hq (h ▸ hw)
    simp [h1, h2, h3]⟩
  have hsum : (∑ q : V, if q = u then a else if q = v then b else if q = w then c else 0) = a + b + c := by
    have hsub : ({u, v, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
        Finset.sum_singleton]
      simp [huv.symm, huw.symm, hvw.symm]
      ring
    · intro q _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [hq.1, hq.2.1, hq.2.2]
  rw [hsum, habc]

private lemma tri_nonempty_of_homeo {M V : Type} [TopologicalSpace M] [ConnectedSpace M]
    [Fintype V] {F : Finset (Finset V)} (eM : TriCarrier F ≃ₜ M) : F.Nonempty := by
  obtain ⟨m⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨t, ht, _⟩ := (eM.symm m).2.2
  exact ⟨t, ht⟩

private lemma exists_third_vertex {V : Type*} [DecidableEq V] {t : Finset V}
    (hcard : t.card = 3) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    ∃ w : V, w ∈ t ∧ w ≠ u ∧ w ≠ v ∧ t = {u, v, w} := by
  have hsub : ({u, v} : Finset V) ⊆ t := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hsdiff : (t \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair huv, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff
  have hw_mem : w ∈ t \ {u, v} := hw ▸ Finset.mem_singleton_self w
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
  refine ⟨w, hw_mem.1, hw_mem.2.1, hw_mem.2.2, ?_⟩
  ext q
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hq
    by_cases hqu : q = u
    · exact Or.inl hqu
    · by_cases hqv : q = v
      · exact Or.inr (Or.inl hqv)
      · right; right
        have hqs : q ∈ t \ {u, v} := Finset.mem_sdiff.mpr ⟨hq, by simp [hqu, hqv]⟩
        rw [hw, Finset.mem_singleton] at hqs
        exact hqs
  · rintro (rfl | rfl | rfl)
    · exact hu
    · exact hv
    · exact hw_mem.1

private lemma edgeTris_card_le_two {M V : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [Fintype V] [DecidableEq V] {F : Finset (Finset V)} (hcard : ∀ t ∈ F, t.card = 3)
    (eM : TriCarrier F ≃ₜ M) {u v : V} (huv : u ≠ v) :
    (F.filter fun t => u ∈ t ∧ v ∈ t).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ (F.filter fun t => u ∈ t ∧ v ∈ t).card := by omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have ht₁ : t₁ ∈ F ∧ u ∈ t₁ ∧ v ∈ t₁ := by
    have := hs_sub (hs_eq ▸ Finset.mem_insert_self t₁ {t₂, t₃})
    exact ⟨(Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
  have ht₂ : t₂ ∈ F ∧ u ∈ t₂ ∧ v ∈ t₂ := by
    have := hs_sub (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self t₂ {t₃}))
    exact ⟨(Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
  have ht₃ : t₃ ∈ F ∧ u ∈ t₃ ∧ v ∈ t₃ := by
    have := hs_sub (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self t₃)))
    exact ⟨(Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
  obtain ⟨w₁, hw₁t, hw₁u, hw₁v, ht₁_eq⟩ := exists_third_vertex (hcard t₁ ht₁.1) ht₁.2.1 ht₁.2.2 huv
  obtain ⟨w₂, hw₂t, hw₂u, hw₂v, ht₂_eq⟩ := exists_third_vertex (hcard t₂ ht₂.1) ht₂.2.1 ht₂.2.2 huv
  obtain ⟨w₃, hw₃t, hw₃u, hw₃v, ht₃_eq⟩ := exists_third_vertex (hcard t₃ ht₃.1) ht₃.2.1 ht₃.2.2 huv
  have hw₁₂ : w₁ ≠ w₂ := fun h => h12 (by rw [ht₁_eq, ht₂_eq, h])
  have hw₁₃ : w₁ ≠ w₃ := fun h => h13 (by rw [ht₁_eq, ht₃_eq, h])
  have hw₂₃ : w₂ ≠ w₃ := fun h => h23 (by rw [ht₂_eq, ht₃_eq, h])
  let m : TriCarrier F := ⟨fun q => if q = u then (1 / 2 : ℝ) else if q = v then 1 / 2 else 0,
    mem_triCarrier_edge_combo ht₁.1 ht₁.2.1 ht₁.2.2 huv (by norm_num) (by norm_num) (by norm_num)⟩
  let ch := chartAt (EuclideanHalfSpace 2) (eM m)
  let U : Set (TriCarrier F) := eM ⁻¹' ch.source
  have hU_open : IsOpen U := ch.open_source.preimage eM.continuous
  have hmU : m ∈ U := mem_chart_source (EuclideanHalfSpace 2) (eM m)
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨ρ, hρ, hballU⟩ := hU_open m hmU
  set ε : ℝ := min (1 / 4) (ρ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_rho : ε ≤ ρ / 4 := min_le_right _ _
  let D := Metric.closedBall (0 : ℂ) 1
  let ι_fun (z : D) : V → ℝ := fun q =>
    if q = u then 1 / 2 + ε * z.1.re - (ε / 2) * |z.1.im|
    else if q = v then 1 / 2 - ε * z.1.re - (ε / 2) * |z.1.im|
    else if q = w₁ then ε * max z.1.im 0
    else if q = w₂ then ε * max (-z.1.im) 0
    else 0
  have hι_mem : ∀ z : D, ι_fun z ∈ TriCarrier F := by
    intro z
    have hnorm : ‖z.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp z.2
    have hre_abs : |z.1.re| ≤ 1 := (Complex.abs_re_le_norm z.1).trans hnorm
    have him_abs : |z.1.im| ≤ 1 := (Complex.abs_im_le_norm z.1).trans hnorm
    have hre_lo : -1 ≤ z.1.re := (abs_le.mp hre_abs).1
    have hre_hi : z.1.re ≤ 1 := (abs_le.mp hre_abs).2
    have ha_nn : 0 ≤ 1 / 2 + ε * z.1.re - (ε / 2) * |z.1.im| := by nlinarith
    have hb_nn : 0 ≤ 1 / 2 - ε * z.1.re - (ε / 2) * |z.1.im| := by nlinarith
    by_cases him : 0 ≤ z.1.im
    · have habs : |z.1.im| = z.1.im := abs_of_nonneg him
      have hmax1 : max z.1.im 0 = z.1.im := max_eq_left him
      have hmax2 : max (-z.1.im) 0 = 0 := max_eq_right (by linarith)
      have heq : ι_fun z = (fun q =>
          if q = u then 1 / 2 + ε * z.1.re - (ε / 2) * z.1.im
          else if q = v then 1 / 2 - ε * z.1.re - (ε / 2) * z.1.im
          else if q = w₁ then ε * z.1.im else 0) := by
        ext q; dsimp [ι_fun]; rw [habs, hmax1, hmax2]; split_ifs <;> ring
      rw [heq]
      exact mem_triCarrier_tri_combo ht₁.1 ht₁.2.1 ht₁.2.2 hw₁t huv hw₁u.symm hw₁v.symm
        (habs ▸ ha_nn) (habs ▸ hb_nn) (by positivity) (by ring)
    · push Not at him
      have habs : |z.1.im| = -z.1.im := abs_of_neg him
      have hmax1 : max z.1.im 0 = 0 := max_eq_right him.le
      have hmax2 : max (-z.1.im) 0 = -z.1.im := max_eq_left (by linarith)
      have heq : ι_fun z = (fun q =>
          if q = u then 1 / 2 + ε * z.1.re - (ε / 2) * (-z.1.im)
          else if q = v then 1 / 2 - ε * z.1.re - (ε / 2) * (-z.1.im)
          else if q = w₂ then ε * (-z.1.im) else 0) := by
        ext q; dsimp [ι_fun]; rw [habs, hmax1, hmax2]
        by_cases hqu : q = u
        · simp [hqu]
        · by_cases hqv : q = v
          · simp [hqv]
          · by_cases hqw1 : q = w₁
            · subst hqw1; simp [hqu, hqv, hw₁₂]
            · simp [hqu, hqv, hqw1]
      rw [heq]
      exact mem_triCarrier_tri_combo ht₂.1 ht₂.2.1 ht₂.2.2 hw₂t huv hw₂u.symm hw₂v.symm
        (habs ▸ ha_nn) (habs ▸ hb_nn) (by nlinarith) (by ring)
  let ι : D → TriCarrier F := fun z => ⟨ι_fun z, hι_mem z⟩
  have hι_cont : Continuous ι := by
    refine Continuous.subtype_mk (continuous_pi fun q => ?_) _
    dsimp [ι_fun]
    split_ifs <;> fun_prop
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ heq
    have hfun : ι_fun z₁ = ι_fun z₂ := congrArg Subtype.val heq
    have hu_eq : ι_fun z₁ u = ι_fun z₂ u := congrFun hfun u
    have hv_eq : ι_fun z₁ v = ι_fun z₂ v := congrFun hfun v
    have hw1_eq : ι_fun z₁ w₁ = ι_fun z₂ w₁ := congrFun hfun w₁
    have hw2_eq : ι_fun z₁ w₂ = ι_fun z₂ w₂ := congrFun hfun w₂
    simp only [ι_fun, if_pos rfl, if_neg huv.symm, if_neg hw₁u, if_neg hw₁v, if_neg hw₂u,
      if_neg hw₂v, if_neg hw₁₂.symm, ite_true] at hu_eq hv_eq hw1_eq hw2_eq
    have hre : z₁.1.re = z₂.1.re := by
      have hdiff : 2 * ε * (z₁.1.re - z₂.1.re) = 0 := by linear_combination hu_eq - hv_eq
      have : z₁.1.re - z₂.1.re = 0 := (mul_eq_zero.mp hdiff).resolve_left (by positivity)
      linarith
    have him : z₁.1.im = z₂.1.im := by
      have h1 : max z₁.1.im 0 = max z₂.1.im 0 := mul_left_cancel₀ hε_pos.ne' hw1_eq
      have h2 : max (-z₁.1.im) 0 = max (-z₂.1.im) 0 := mul_left_cancel₀ hε_pos.ne' hw2_eq
      have h3 : z₁.1.im = max z₁.1.im 0 - max (-z₁.1.im) 0 := by
        rcases le_total 0 z₁.1.im with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have h4 : z₂.1.im = max z₂.1.im 0 - max (-z₂.1.im) 0 := by
        rcases le_total 0 z₂.1.im with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      linarith
    exact Subtype.ext (Complex.ext hre him)
  have hι_in_U : ∀ z : D, ι z ∈ U := by
    intro z
    apply hballU
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hρ]
    intro q
    have hnorm : ‖z.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp z.2
    have hre_abs : |z.1.re| ≤ 1 := (Complex.abs_re_le_norm z.1).trans hnorm
    have him_abs : |z.1.im| ≤ 1 := (Complex.abs_im_le_norm z.1).trans hnorm
    dsimp [ι, ι_fun, m]
    rw [Real.dist_eq]
    split_ifs
    · have hsub : (1 / 2 + ε * z.1.re - ε / 2 * abs z.1.im) - 1 / 2 =
          ε * z.1.re - ε / 2 * abs z.1.im := by ring
      rw [hsub]
      calc abs (ε * z.1.re - ε / 2 * abs z.1.im)
          ≤ abs (ε * z.1.re) + abs (ε / 2 * abs z.1.im) := abs_sub _ _
        _ = ε * abs z.1.re + (ε / 2) * abs z.1.im := by
            rw [abs_mul, abs_of_pos hε_pos, abs_mul, abs_of_pos (half_pos hε_pos), abs_abs]
        _ ≤ ε * 1 + (ε / 2) * 1 := by nlinarith
        _ < ρ := by linarith
    · have hsub : (1 / 2 - ε * z.1.re - ε / 2 * abs z.1.im) - 1 / 2 =
          -(ε * z.1.re + ε / 2 * abs z.1.im) := by ring
      rw [hsub, abs_neg]
      calc abs (ε * z.1.re + ε / 2 * abs z.1.im)
          ≤ abs (ε * z.1.re) + abs (ε / 2 * abs z.1.im) := abs_add_le _ _
        _ = ε * abs z.1.re + (ε / 2) * abs z.1.im := by
            rw [abs_mul, abs_of_pos hε_pos, abs_mul, abs_of_pos (half_pos hε_pos), abs_abs]
        _ ≤ ε * 1 + (ε / 2) * 1 := by nlinarith
        _ < ρ := by linarith
    · rw [sub_zero, abs_mul, abs_of_pos hε_pos, abs_of_nonneg (le_max_right _ _)]
      have : max z.1.im 0 ≤ 1 := max_le ((abs_le.mp him_abs).2) zero_le_one
      nlinarith
    · rw [sub_zero, abs_mul, abs_of_pos hε_pos, abs_of_nonneg (le_max_right _ _)]
      have : max (-z.1.im) 0 ≤ 1 := max_le (by linarith [(abs_le.mp him_abs).1]) zero_le_one
      nlinarith
    · simp [hρ]
  let toC : EuclideanHalfSpace 2 → ℂ := fun y => (y.1 0 : ℂ) + (y.1 1 : ℂ) * Complex.I
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val)).mul continuous_const)
  have htoC_inj : Function.Injective toC := by
    intro y₁ y₂ h
    apply Subtype.ext
    ext i
    fin_cases i
    · have := congrArg Complex.re h; simpa [toC] using this
    · have := congrArg Complex.im h; simpa [toC] using this
  let ψ : TriCarrier F → ℂ := fun x => toC (ch (eM x))
  have hψ_contOn : ContinuousOn ψ U :=
    htoC_cont.comp_continuousOn (ch.continuousOn.comp eM.continuous.continuousOn (fun _ hx => hx))
  have hψ_injOn : Set.InjOn ψ U := by
    intro x₁ hx₁ x₂ hx₂ heq
    exact eM.injective (ch.injOn hx₁ hx₂ (htoC_inj heq))
  let g : D → ℂ := fun z => ψ (ι z)
  have hg_cont : Continuous g := hψ_contOn.comp_continuous hι_cont hι_in_U
  have hg_inj : Function.Injective g := fun z₁ z₂ h =>
    hι_inj (hψ_injOn (hι_in_U z₁) (hι_in_U z₂) h)
  have hι0 : ι ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = m := by
    apply Subtype.ext
    ext q
    dsimp [ι, ι_fun, m]
    split_ifs <;> simp
  have hint := disk_interior_of_injective g hg_cont hg_inj
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨δ, hδ, hball_g⟩ := hint
  have hg0 : g ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = ψ m := by dsimp [g]; rw [hι0]
  rw [hg0] at hball_g
  have hψ_contAt : ContinuousAt ψ m := hψ_contOn.continuousAt (Metric.mem_nhds_iff.mpr ⟨ρ, hρ, hballU⟩)
  rw [Metric.continuousAt_iff] at hψ_contAt
  obtain ⟨η, hη, hη_bound⟩ := hψ_contAt δ hδ
  set s : ℝ := min (1 / 4) (min (ρ / 2) (η / 2))
  have hs_pos : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let x₃ : TriCarrier F :=
    ⟨fun q => if q = u then 1 / 2 - s / 2 else if q = v then 1 / 2 - s / 2 else if q = w₃ then s else 0,
      mem_triCarrier_tri_combo ht₃.1 ht₃.2.1 ht₃.2.2 hw₃t huv hw₃u.symm hw₃v.symm
        (by linarith [min_le_left (1 / 4 : ℝ) (min (ρ / 2) (η / 2))])
        (by linarith [min_le_left (1 / 4 : ℝ) (min (ρ / 2) (η / 2))]) hs_pos.le (by ring)⟩
  have hx₃_dist : dist x₃ m ≤ s := by
    rw [Subtype.dist_eq, dist_pi_le_iff hs_pos.le]
    intro q
    dsimp [x₃, m]
    rw [Real.dist_eq]
    split_ifs
    · rw [show (1 / 2 - s / 2) - 1 / 2 = -(s / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith
    · rw [show (1 / 2 - s / 2) - 1 / 2 = -(s / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith
    · rw [sub_zero, abs_of_pos hs_pos]
    · simp [hs_pos.le]
  have hx₃_U : x₃ ∈ U := hballU (lt_of_le_of_lt hx₃_dist (by linarith [min_le_right (1 / 4 : ℝ) (min (ρ / 2) (η / 2)), min_le_left (ρ / 2) (η / 2)]))
  have hx₃_ball : ψ x₃ ∈ Metric.ball (ψ m) δ :=
    hη_bound (lt_of_le_of_lt hx₃_dist (by linarith [min_le_right (1 / 4 : ℝ) (min (ρ / 2) (η / 2)), min_le_right (ρ / 2) (η / 2)]))
  obtain ⟨z, hz⟩ := hball_g hx₃_ball
  have hx₃_eq : ι z = x₃ := hψ_injOn (hι_in_U z) hx₃_U hz
  have hw3_val := congrFun (congrArg Subtype.val hx₃_eq) w₃
  dsimp [ι, ι_fun, x₃] at hw3_val
  simp only [if_neg hw₃u, if_neg hw₃v, if_neg hw₁₃.symm, if_neg hw₂₃.symm, ite_true] at hw3_val
  linarith

private lemma punctured_halfSpace_ball_isPreconnected (y₀ : EuclideanHalfSpace 2) {r : ℝ} (hr : 0 < r) :
    IsPreconnected {y : EuclideanHalfSpace 2 | dist y.1 y₀.1 < r ∧ y ≠ y₀} := by
  let S : Set (EuclideanHalfSpace 2) := {y | dist y.1 y₀.1 < r ∧ y ≠ y₀}
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1]
  let ystar : EuclideanHalfSpace 2 := ⟨y₀.1 + (r / 2) • e0, by
    have h0 : (y₀.1 + (r / 2) • e0) 0 = y₀.1 0 + r / 2 := by simp [e0]
    rw [h0]; linarith [y₀.2]⟩
  have hystar_S : ystar ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [ystar, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r / 2), he0_norm, mul_one]
      linarith
    · intro h
      have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
      simp [ystar, e0] at h0
      linarith
  let ymid : EuclideanHalfSpace 2 := ⟨y₀.1 + (r / 2) • e1, by
    have h0 : (y₀.1 + (r / 2) • e1) 0 = y₀.1 0 := by simp [e1]
    rw [h0]; exact y₀.2⟩
  have hymid_S : ymid ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [ymid, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r / 2), he1_norm, mul_one]
      linarith
    · intro h
      have h1 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
      simp [ymid, e1] at h1
      linarith
  have hseg : ∀ a b : EuclideanHalfSpace 2, a ∈ S → b ∈ S →
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a.1 + t • b.1 ≠ y₀.1) →
      JoinedIn S a b := by
    intro a b ha hb hmiss
    let γ : Path a b :=
      { toFun := fun t => ⟨(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1, by
          have h0 : ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) 0 = (1 - (t : ℝ)) * a.1 0 + (t : ℝ) * b.1 0 := by simp
          rw [h0]
          nlinarith [t.2.1, t.2.2, a.2, b.2]⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))
          (fun t => by
            change 0 ≤ ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) 0
            have h0 : ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) 0 = (1 - (t : ℝ)) * a.1 0 + (t : ℝ) * b.1 0 := by simp
            rw [h0]; nlinarith [t.2.1, t.2.2, a.2, b.2])
        source' := by apply Subtype.ext; simp
        target' := by apply Subtype.ext; simp }
    refine ⟨γ, fun t => ⟨?_, fun heq => hmiss t t.2 (congrArg Subtype.val heq)⟩⟩
    change dist ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) y₀.1 < r
    have hdiff : ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) - y₀.1 =
        (1 - (t : ℝ)) • (a.1 - y₀.1) + (t : ℝ) • (b.1 - y₀.1) := by module
    rw [dist_eq_norm, hdiff]
    calc ‖(1 - (t : ℝ)) • (a.1 - y₀.1) + (t : ℝ) • (b.1 - y₀.1)‖
        ≤ ‖(1 - (t : ℝ)) • (a.1 - y₀.1)‖ + ‖(t : ℝ) • (b.1 - y₀.1)‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) * dist a.1 y₀.1 + (t : ℝ) * dist b.1 y₀.1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1, dist_eq_norm, dist_eq_norm]
      _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
          by_cases ht0 : (t : ℝ) = 0
          · rw [ht0]; simpa using ha.1
          · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
            have h1 : (1 - (t : ℝ)) * dist a.1 y₀.1 ≤ (1 - (t : ℝ)) * r :=
              mul_le_mul_of_nonneg_left ha.1.le (sub_nonneg.mpr t.2.2)
            have h2 : (t : ℝ) * dist b.1 y₀.1 < (t : ℝ) * r :=
              mul_lt_mul_of_pos_left hb.1 ht_pos
            linarith
      _ = r := by ring
  have hjoined : ∀ y ∈ S, JoinedIn S y ystar := by
    intro y hy
    by_cases hray : y.1 1 = y₀.1 1 ∧ y.1 0 < y₀.1 0
    · have h1 : JoinedIn S y ymid := hseg y ymid hy hymid_S fun t ht heq => by
        have h1c := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ymid, e1, ite_true] at h1c
        have ht0 : t = 0 := by nlinarith [hray.1, hr]
        subst ht0
        rw [sub_zero, one_smul, zero_smul, add_zero] at heq
        exact hy.2 (Subtype.ext heq)
      have h2 : JoinedIn S ymid ystar := hseg ymid ystar hymid_S hystar_S fun t ht heq => by
        have h0c := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) heq
        have h1c := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ymid, ystar, e0, e1, ite_true,
          ite_false, mul_zero, add_zero, Fin.isValue, zero_ne_one, one_ne_zero] at h0c h1c
        nlinarith [ht.1, ht.2, hr]
      exact h1.trans h2
    · exact hseg y ystar hy hystar_S fun t ht heq => by
        have h0c := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) heq
        have h1c := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ystar, e0, ite_true, ite_false,
          mul_zero, add_zero, Fin.isValue, one_ne_zero] at h0c h1c
        by_cases ht1 : t = 1
        · subst ht1; linarith [h0c, hr]
        · have h1t : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.mpr ht.2) (sub_ne_zero.mpr (Ne.symm ht1)).symm
          have hy1 : y.1 1 = y₀.1 1 := by
            have hmul : (1 - t) * (y.1 1 - y₀.1 1) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1t.ne')
          have hy0 : y.1 0 < y₀.1 0 ∨ y.1 0 = y₀.1 0 := by
            by_cases ht0 : t = 0
            · subst ht0; right; linarith
            · left; nlinarith [lt_of_le_of_ne ht.1 (Ne.symm ht0), hr]
          rcases hy0 with hlt | heq0
          · exact hray ⟨hy1, hlt⟩
          · apply hy.2
            apply Subtype.ext
            ext i; fin_cases i <;> assumption
  have hpc : IsPathConnected S := ⟨ystar, hystar_S, fun y hy => (hjoined y hy).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma link_connected {M V : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (eM : TriCarrier F ≃ₜ M) {v : V} (hvF : ∃ t ∈ F, v ∈ t)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (_hdisj : Disjoint A B)
    (hcover : ∀ t ∈ F, v ∈ t → ∀ u ∈ t, u ≠ v → u ∈ A ∨ u ∈ B)
    (hA_edge : ∀ a ∈ A, ∃ t ∈ F, v ∈ t ∧ a ∈ t ∧ a ≠ v)
    (hB_edge : ∀ b ∈ B, ∃ t ∈ F, v ∈ t ∧ b ∈ t ∧ b ≠ v) :
    ∃ t ∈ F, v ∈ t ∧ (∃ a ∈ A, a ∈ t) ∧ (∃ b ∈ B, b ∈ t) := by
  by_contra hnone
  push Not at hnone
  obtain ⟨t₀, ht₀, hv₀⟩ := hvF
  let ev : TriCarrier F := ⟨fun q => if q = v then 1 else 0, mem_triCarrier_basis ht₀ hv₀⟩
  let St : Set (TriCarrier F) := {x | 0 < x.1 v}
  have hSt_open : IsOpen St := isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  have hev_St : ev ∈ St := by simp [St, ev]
  let ch := chartAt (EuclideanHalfSpace 2) (eM ev)
  let Vopen : Set (EuclideanHalfSpace 2) := ch '' (eM '' St ∩ ch.source)
  have hV_open : IsOpen Vopen := by
    have ho : IsOpen (eM '' St ∩ ch.source) := (eM.isOpenMap St hSt_open).inter ch.open_source
    have heq : ch '' (eM '' St ∩ ch.source) = ch.target ∩ ch.symm ⁻¹' (eM '' St ∩ ch.source) := by
      ext y
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨ch.map_source hm.2, by simpa [ch.left_inv hm.2] using hm⟩
      · rintro ⟨hyt, hm⟩
        exact ⟨ch.symm y, hm, ch.right_inv hyt⟩
    rw [show Vopen = ch '' (eM '' St ∩ ch.source) from rfl, heq]
    exact ch.continuousOn_symm.isOpen_inter_preimage ch.open_target ho
  set y₀ : EuclideanHalfSpace 2 := ch (eM ev)
  have hy₀_V : y₀ ∈ Vopen := ⟨eM ev, ⟨⟨ev, hev_St, rfl⟩, mem_chart_source _ _⟩, rfl⟩
  obtain ⟨W_amb, hW_amb_open, hW_amb⟩ := isOpen_induced_iff.mp hV_open
  rw [Metric.isOpen_iff] at hW_amb_open
  obtain ⟨r, hr, hballW⟩ := hW_amb_open y₀.1 (by rwa [← hW_amb] at hy₀_V)
  let Bset : Set (EuclideanHalfSpace 2) := {y | dist y.1 y₀.1 < r}
  have hB_sub_V : Bset ⊆ Vopen := fun y hy => by
    rw [← hW_amb]
    exact hballW (Metric.mem_ball.mpr hy)
  have hB_sub_tgt : Bset ⊆ ch.target := fun y hy => by
    obtain ⟨m, hm, rfl⟩ := hB_sub_V hy
    exact ch.map_source hm.2
  let Bpunc : Set (EuclideanHalfSpace 2) := {y | dist y.1 y₀.1 < r ∧ y ≠ y₀}
  have hBpunc_pc : IsPreconnected Bpunc := punctured_halfSpace_ball_isPreconnected y₀ hr
  let Wpunc : Set (TriCarrier F) := (fun y => eM.symm (ch.symm y)) '' Bpunc
  have hWpunc_pc : IsPreconnected Wpunc := by
    refine hBpunc_pc.image _ ?_
    exact eM.symm.continuous.comp_continuousOn (ch.continuousOn_symm.mono fun y hy => hB_sub_tgt hy.1)
  have hWpunc_sub : Wpunc ⊆ St \ {ev} := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, ⟨⟨x, hxSt, rfl⟩, hmsrc⟩, hmy⟩ := hB_sub_V hy.1
    have hch : ch.symm y = eM x := by rw [← hmy, ch.left_inv hmsrc]
    dsimp only
    rw [hch, eM.symm_apply_apply]
    refine ⟨hxSt, fun hxeq => hy.2 ?_⟩
    subst hxeq
    exact hmy.symm
  let UA : Set (TriCarrier F) := {x | 0 < ∑ a ∈ A, x.1 a}
  let UB : Set (TriCarrier F) := {x | 0 < ∑ b ∈ B, x.1 b}
  have hUA_open : IsOpen UA := isOpen_lt continuous_const
    (continuous_finsetSum A fun a _ => (continuous_apply a).comp continuous_subtype_val)
  have hUB_open : IsOpen UB := isOpen_lt continuous_const
    (continuous_finsetSum B fun b _ => (continuous_apply b).comp continuous_subtype_val)
  have hcover_W : Wpunc ⊆ UA ∪ UB := by
    intro x hx
    obtain ⟨hxSt, hxne⟩ := hWpunc_sub hx
    change 0 < x.1 v at hxSt
    obtain ⟨t, htF, hsupp⟩ := x.2.2
    have hvt : v ∈ t := by
      by_contra hnot
      have := hsupp v hnot
      linarith [hxSt]
    have hsum1 : ∑ q : V, x.1 q = 1 := x.2.1.2
    have hxlt : x.1 v < 1 := by
      by_contra hge
      push Not at hge
      have hge1 : x.1 v = 1 := le_antisymm (by
        have := Finset.single_le_sum (fun q _ => x.2.1.1 q) (Finset.mem_univ v)
        linarith) hge
      apply hxne
      apply Subtype.ext
      ext q
      dsimp [ev]
      split_ifs with hqv
      · rw [hqv, hge1]
      · have hle : x.1 v + x.1 q ≤ ∑ p : V, x.1 p :=
          Finset.add_le_sum (fun p _ => x.2.1.1 p) (Finset.mem_univ v) (Finset.mem_univ q) (Ne.symm hqv)
        linarith [x.2.1.1 q]
    have hex : ∃ u ∈ t, u ≠ v ∧ 0 < x.1 u := by
      by_contra hall
      push Not at hall
      have hsum_eq : ∑ q : V, x.1 q = x.1 v := by
        rw [Finset.sum_eq_single v]
        · intro q _ hqv
          by_cases hqt : q ∈ t
          · exact le_antisymm (hall q hqt hqv) (x.2.1.1 q)
          · exact hsupp q hqt
        · intro h; exact (h (Finset.mem_univ v)).elim
      linarith
    obtain ⟨u, hut, huv, hxu⟩ := hex
    rcases hcover t htF hvt u hut huv with huA | huB
    · left
      exact lt_of_lt_of_le hxu (Finset.single_le_sum (fun a _ => x.2.1.1 a) huA)
    · right
      exact lt_of_lt_of_le hxu (Finset.single_le_sum (fun b _ => x.2.1.1 b) huB)
  have hdisj_W : Wpunc ∩ (UA ∩ UB) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxW hApos hBpos
    have hxSt : 0 < x.1 v := (hWpunc_sub hxW).1
    change 0 < ∑ a ∈ A, x.1 a at hApos
    change 0 < ∑ b ∈ B, x.1 b at hBpos
    obtain ⟨t, htF, hsupp⟩ := x.2.2
    have hvt : v ∈ t := by
      by_contra hnot; linarith [hsupp v hnot]
    obtain ⟨a, haA, hxa⟩ : ∃ a ∈ A, 0 < x.1 a := by
      by_contra h; push Not at h
      have : ∑ a ∈ A, x.1 a ≤ 0 := Finset.sum_nonpos fun a ha => h a ha
      linarith
    obtain ⟨b, hbB, hxb⟩ : ∃ b ∈ B, 0 < x.1 b := by
      by_contra h; push Not at h
      have : ∑ b ∈ B, x.1 b ≤ 0 := Finset.sum_nonpos fun b hb => h b hb
      linarith
    have hat : a ∈ t := by by_contra hnot; linarith [hsupp a hnot]
    have hbt : b ∈ t := by by_contra hnot; linarith [hsupp b hnot]
    exact hnone t htF hvt ⟨a, haA, hat⟩ b hbB hbt
  have hW_nhds : (fun y => eM.symm (ch.symm y)) '' Bset ∈ 𝓝 ev := by
    have hBopen : IsOpen Bset := isOpen_lt
      (continuous_subtype_val.dist continuous_const) continuous_const
    have h1 : IsOpen (eM ⁻¹' (ch.symm '' Bset)) := by
      have heq : ch.symm '' Bset = ch.source ∩ ch ⁻¹' Bset := by
        ext m
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hyt := hB_sub_tgt hy
          exact ⟨ch.map_target hyt, by simpa [ch.right_inv hyt] using hy⟩
        · rintro ⟨hmsrc, hmB⟩
          exact ⟨ch m, hmB, ch.left_inv hmsrc⟩
      rw [heq]
      exact (ch.continuousOn.isOpen_inter_preimage ch.open_source hBopen).preimage eM.continuous
    have heq2 : (fun y => eM.symm (ch.symm y)) '' Bset = eM ⁻¹' (ch.symm '' Bset) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by simp⟩
      · rintro ⟨y, hy, hye⟩; exact ⟨y, hy, by dsimp only; rw [hye, eM.symm_apply_apply]⟩
    rw [heq2]
    exact h1.mem_nhds ⟨y₀, by simp [Bset, hr], ch.left_inv (mem_chart_source _ _)⟩
  have hW_meets : ∀ w : V, (∃ t ∈ F, v ∈ t ∧ w ∈ t ∧ w ≠ v) →
      ∃ x ∈ Wpunc, (∀ q, q ≠ v → q ≠ w → x.1 q = 0) ∧ 0 < x.1 w := by
    intro w ⟨tw, htwF, hvtw, hwtw, hwv⟩
    rw [Metric.mem_nhds_iff] at hW_nhds
    obtain ⟨η, hη, hη_sub⟩ := hW_nhds
    set s : ℝ := min (1 / 2) (η / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
    have hs_le : s ≤ 1 / 2 := min_le_left _ _
    let xw : TriCarrier F :=
      ⟨fun q => if q = v then 1 - s else if q = w then s else 0,
        mem_triCarrier_edge_combo htwF hvtw hwtw hwv.symm (by linarith) hs_pos.le (by ring)⟩
    have hxw_ball : xw ∈ Metric.ball ev η := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hη]
      intro q
      dsimp [xw, ev]
      rw [Real.dist_eq]
      split_ifs
      · rw [show (1 - s) - 1 = -s by ring, abs_neg, abs_of_pos hs_pos]
        linarith [min_le_right (1 / 2 : ℝ) (η / 2)]
      · rw [sub_zero, abs_of_pos hs_pos]
        linarith [min_le_right (1 / 2 : ℝ) (η / 2)]
      · simp [hη]
    obtain ⟨y, hyB, hyx⟩ := hη_sub hxw_ball
    have hy_ne : y ≠ y₀ := by
      intro h0
      subst h0
      have hxe : xw = ev := by
        dsimp only [y₀] at hyx
        rw [← hyx, ch.left_inv (mem_chart_source _ _), eM.symm_apply_apply]
      have hw0 := congrFun (congrArg Subtype.val hxe) w
      simp [xw, ev, hwv] at hw0
      linarith
    refine ⟨xw, ⟨y, ⟨hyB, hy_ne⟩, hyx⟩, fun q hqv hqw => ?_, ?_⟩
    · simp [xw, hqv, hqw]
    · simp [xw, hwv]
      exact hs_pos
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨xa, hxaW, hxa_zero, hxa_pos⟩ := hW_meets a₀ (hA_edge a₀ ha₀)
  obtain ⟨xb, hxbW, hxb_zero, hxb_pos⟩ := hW_meets b₀ (hB_edge b₀ hb₀)
  have hWA : (Wpunc ∩ UA).Nonempty :=
    ⟨xa, hxaW, lt_of_lt_of_le hxa_pos (Finset.single_le_sum (fun a _ => xa.2.1.1 a) ha₀)⟩
  have hWB : (Wpunc ∩ UB).Nonempty :=
    ⟨xb, hxbW, lt_of_lt_of_le hxb_pos (Finset.single_le_sum (fun b _ => xb.2.1.1 b) hb₀)⟩
  have hne := hWpunc_pc UA UB hUA_open hUB_open hcover_W hWA hWB
  rw [hdisj_W] at hne
  exact Set.not_nonempty_empty hne

private def TriAdj {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (t₁ t₂ : Finset V) : Prop :=
  t₁ ∈ F ∧ t₂ ∈ F ∧ 2 ≤ (t₁ ∩ t₂).card

private lemma dual_connected {M V : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [Fintype V] [DecidableEq V] {F : Finset (Finset V)} (hcard : ∀ t ∈ F, t.card = 3)
    (eM : TriCarrier F ≃ₜ M) :
    ∀ t₁ ∈ F, ∀ t₂ ∈ F, Relation.ReflTransGen (TriAdj F) t₁ t₂ := by
  intro t₁ ht₁
  let C : Finset (Finset V) := F.filter fun t => Relation.ReflTransGen (TriAdj F) t₁ t
  have hC_sub : C ⊆ F := Finset.filter_subset _ _
  have ht₁C : t₁ ∈ C := Finset.mem_filter.mpr ⟨ht₁, Relation.ReflTransGen.refl⟩
  have hC_closed : ∀ s ∈ C, ∀ t ∈ F, 2 ≤ (s ∩ t).card → t ∈ C := by
    intro s hs t ht h2
    exact Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hs).2.tail ⟨hC_sub hs, ht, h2⟩⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨t₂, ht₂F, ht₂_not⟩ := hnot
  let Dset : Finset (Finset V) := F \ C
  have ht₂D : t₂ ∈ Dset := Finset.mem_sdiff.mpr ⟨ht₂F, fun h => ht₂_not (Finset.mem_filter.mp h).2⟩
  let SC : Set (TriCarrier F) := {x | ∃ t ∈ C, ∀ v ∉ t, x.1 v = 0}
  let SD : Set (TriCarrier F) := {x | ∃ t ∈ Dset, ∀ v ∉ t, x.1 v = 0}
  have hSC_closed : IsClosed SC := by
    have heq : SC = ⋃ t ∈ (C : Set (Finset V)), {x : TriCarrier F | ∀ v ∉ t, x.1 v = 0} := by
      ext x; simp [SC]
    rw [heq]
    refine C.finite_toSet.isClosed_biUnion fun t _ => ?_
    have heq2 : {x : TriCarrier F | ∀ v ∉ t, x.1 v = 0} =
        ⋂ v ∈ ({v : V | v ∉ t} : Set V), {x : TriCarrier F | x.1 v = 0} := by
      ext x; simp
    rw [heq2]
    exact isClosed_biInter fun v _ => isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const
  have hSD_closed : IsClosed SD := by
    have heq : SD = ⋃ t ∈ (Dset : Set (Finset V)), {x : TriCarrier F | ∀ v ∉ t, x.1 v = 0} := by
      ext x; simp [SD]
    rw [heq]
    refine Dset.finite_toSet.isClosed_biUnion fun t _ => ?_
    have heq2 : {x : TriCarrier F | ∀ v ∉ t, x.1 v = 0} =
        ⋂ v ∈ ({v : V | v ∉ t} : Set V), {x : TriCarrier F | x.1 v = 0} := by
      ext x; simp
    rw [heq2]
    exact isClosed_biInter fun v _ => isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const
  have hcover : (Set.univ : Set (TriCarrier F)) ⊆ SC ∪ SD := by
    intro x _
    obtain ⟨t, htF, hsupp⟩ := x.2.2
    by_cases htC : t ∈ C
    · exact Or.inl ⟨t, htC, hsupp⟩
    · exact Or.inr ⟨t, Finset.mem_sdiff.mpr ⟨htF, htC⟩, hsupp⟩
  have hSC_ne : SC.Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard t₁ ht₁]; norm_num)
    exact ⟨⟨fun q => if q = v then 1 else 0, mem_triCarrier_basis ht₁ hv⟩,
      t₁, ht₁C, fun q hq => by dsimp only; rw [if_neg]; rintro rfl; exact hq hv⟩
  have hSD_ne : SD.Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard t₂ ht₂F]; norm_num)
    exact ⟨⟨fun q => if q = v then 1 else 0, mem_triCarrier_basis ht₂F hv⟩,
      t₂, ht₂D, fun q hq => by dsimp only; rw [if_neg]; rintro rfl; exact hq hv⟩
  have hconn : ConnectedSpace (TriCarrier F) := eM.symm.surjective.connectedSpace eM.symm.continuous
  have hinter : (SC ∩ SD).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint SC SD := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : SC ∪ SD = Set.univ := Set.univ_subset_iff.mp hcover
    have hSC_clopen : IsClopen SC := by
      refine ⟨hSC_closed, ?_⟩
      have : SC = SDᶜ := by
        ext x
        constructor
        · intro hx hxD; exact Set.disjoint_left.mp hdisj hx hxD
        · intro hxD
          rcases hcover (Set.mem_univ x) with h | h
          · exact h
          · exact (hxD h).elim
      rw [this]; exact hSD_closed.isOpen_compl
    rcases isClopen_iff.mp hSC_clopen with h0 | h1
    · rw [h0] at hSC_ne; exact Set.not_nonempty_empty hSC_ne
    · have : SD = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hxD
        exact Set.disjoint_left.mp hdisj (h1 ▸ Set.mem_univ x) hxD
      rw [this] at hSD_ne; exact Set.not_nonempty_empty hSD_ne
  obtain ⟨x, ⟨s₁, hs₁C, hsupp₁⟩, ⟨s₂, hs₂D, hsupp₂⟩⟩ := hinter
  have hs₂F : s₂ ∈ F := (Finset.mem_sdiff.mp hs₂D).1
  have hs₂_notC : s₂ ∉ C := (Finset.mem_sdiff.mp hs₂D).2
  obtain ⟨v, hxv⟩ : ∃ v : V, 0 < x.1 v := by
    by_contra h; push Not at h
    have : ∑ q : V, x.1 q ≤ 0 := Finset.sum_nonpos fun q _ => h q
    linarith [x.2.1.2]
  have hvs₁ : v ∈ s₁ := by by_contra h; linarith [hsupp₁ v h]
  have hvs₂ : v ∈ s₂ := by by_contra h; linarith [hsupp₂ v h]
  let A : Finset V := Finset.univ.filter fun u => u ≠ v ∧ ∃ t ∈ C, v ∈ t ∧ u ∈ t
  let B : Finset V := Finset.univ.filter fun u => u ≠ v ∧ ∃ t ∈ Dset, v ∈ t ∧ u ∈ t
  have hA_ne : A.Nonempty := by
    have : 1 < s₁.card := by rw [hcard s₁ (hC_sub hs₁C)]; norm_num
    obtain ⟨u, hus₁, huv⟩ := Finset.exists_mem_ne this v
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, s₁, hs₁C, hvs₁, hus₁⟩⟩
  have hB_ne : B.Nonempty := by
    have : 1 < s₂.card := by rw [hcard s₂ hs₂F]; norm_num
    obtain ⟨u, hus₂, huv⟩ := Finset.exists_mem_ne this v
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, s₂, hs₂D, hvs₂, hus₂⟩⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨_, huv, ta, htaC, hvta, huta⟩ := Finset.mem_filter.mp huA
    obtain ⟨_, _, tb, htbD, hvtb, hutb⟩ := Finset.mem_filter.mp huB
    have h2 : 2 ≤ (ta ∩ tb).card := by
      have hsub : ({v, u} : Finset V) ⊆ ta ∩ tb := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      calc 2 = ({v, u} : Finset V).card := (Finset.card_pair huv.symm).symm
        _ ≤ (ta ∩ tb).card := Finset.card_le_card hsub
    exact (Finset.mem_sdiff.mp htbD).2 (hC_closed ta htaC tb (Finset.mem_sdiff.mp htbD).1 h2)
  obtain ⟨t, htF, hvt, ⟨a, haA, hat⟩, ⟨b, hbB, hbt⟩⟩ :=
    link_connected eM ⟨s₁, hC_sub hs₁C, hvs₁⟩ hA_ne hB_ne hAB_disj
      (fun t htF hvt u hut huv => by
        by_cases htC : t ∈ C
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, t, htC, hvt, hut⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, t, Finset.mem_sdiff.mpr ⟨htF, htC⟩, hvt, hut⟩))
      (fun a ha => by
        obtain ⟨_, hav, ta, htaC, hvta, hata⟩ := Finset.mem_filter.mp ha
        exact ⟨ta, hC_sub htaC, hvta, hata, hav⟩)
      (fun b hb => by
        obtain ⟨_, hbv, tb, htbD, hvtb, hbtb⟩ := Finset.mem_filter.mp hb
        exact ⟨tb, (Finset.mem_sdiff.mp htbD).1, hvtb, hbtb, hbv⟩)
  by_cases htC : t ∈ C
  · have hbA : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hbB).2.1, t, htC, hvt, hbt⟩
    exact Finset.disjoint_left.mp hAB_disj hbA hbB
  · have haB : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp haA).2.1, t,
      Finset.mem_sdiff.mpr ⟨htF, htC⟩, hvt, hat⟩
    exact Finset.disjoint_left.mp hAB_disj haA haB

end CombinatorialExtraction

/- Stage 3A: Closed-disk surgery primitives, polygon spaces, and S^2 / triangle homeomorphisms -/

section DiskSurgery

abbrev Disk : Type := Metric.closedBall (0 : ℂ) 1

noncomputable def bdyPt (t : ℝ) : Disk :=
  ⟨Real.fourierChar t, by rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

private lemma bdyPt_val (t : ℝ) : (bdyPt t : ℂ) = Real.fourierChar t := rfl

private lemma bdyPt_add_int (t : ℝ) (k : ℤ) : bdyPt (t + k) = bdyPt t := by
  apply Subtype.ext
  change (Real.fourierChar (t + k) : ℂ) = Real.fourierChar t
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  have h : ((2 * Real.pi * (t + k) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma bdyPt_add_one (t : ℝ) : bdyPt (t + 1) = bdyPt t := by
  simpa using bdyPt_add_int t 1

private lemma bdyPt_sub_one (t : ℝ) : bdyPt (t - 1) = bdyPt t := by
  simpa [sub_eq_add_neg] using bdyPt_add_int t (-1)

private lemma bdyPt_eq_iff (s t : ℝ) : bdyPt s = bdyPt t ↔ ∃ k : ℤ, s - t = k := by
  constructor
  · intro h
    have hv : (bdyPt s : ℂ) = bdyPt t := congrArg Subtype.val h
    change (Real.fourierChar s : ℂ) = Real.fourierChar t at hv
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int] at hv
    obtain ⟨k, hk⟩ := hv
    refine ⟨k, ?_⟩
    have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (((s - t : ℝ) : ℂ) - (k : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
      push_cast at hk ⊢; linear_combination hk
    have h2 : ((s - t : ℝ) : ℂ) = (k : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpiI)
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    have hs : s = t + k := by linarith
    rw [hs, bdyPt_add_int]

private lemma bdyPt_continuous : Continuous bdyPt :=
  (continuous_subtype_val.comp Real.continuous_fourierChar).subtype_mk _

private lemma bdyPt_norm (t : ℝ) : ‖(bdyPt t : ℂ)‖ = 1 := Circle.norm_coe _

private lemma bdyPt_re_im (t : ℝ) :
    (bdyPt t : ℂ).re = Real.cos (2 * Real.pi * t) ∧
    (bdyPt t : ℂ).im = Real.sin (2 * Real.pi * t) := by
  change (Complex.exp (↑(2 * Real.pi * t) * Complex.I)).re = _ ∧
    (Complex.exp (↑(2 * Real.pi * t) * Complex.I)).im = _
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

private lemma exists_bdyPt_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (bdyPt t : ℂ) = w := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  set θ : ℝ := Complex.arg w
  have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg w
  have hθ_hi : θ ≤ Real.pi := Complex.arg_le_pi w
  have hexp : Complex.exp (↑θ * Complex.I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at this
    exact this
  by_cases hnonneg : 0 ≤ θ
  · refine ⟨θ / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith [Real.pi_pos]
    · change Complex.exp (↑(2 * Real.pi * (θ / (2 * Real.pi))) * Complex.I) = w
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      exact hexp
  · push Not at hnonneg
    refine ⟨(θ + 2 * Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [Real.pi_pos]) (by positivity)
    · rw [div_lt_one (by positivity)]; linarith
    · change Complex.exp (↑(2 * Real.pi * ((θ + 2 * Real.pi) / (2 * Real.pi))) * Complex.I) = w
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      have hadd : (↑(θ + 2 * Real.pi) : ℂ) * Complex.I = ↑θ * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hexp

/- Compact-to-T2 quotient homeomorphism helper -/

private lemma eqvGen_quot_eq {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.EqvGen r a b) : Quot.mk r a = Quot.mk r b := by
  induction h with
  | rel _ _ hr => exact Quot.sound hr
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma periodic_add_int {φ : ℝ → ℝ} (hper : ∀ t, φ (t + 1) = φ t + 1)
    (t : ℝ) (k : ℤ) : φ (t + k) = φ t + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    ring
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one]
    have h2 := hper (t + (((-(n : ℤ)) : ℤ) : ℝ) - 1)
    rw [sub_add_cancel] at h2
    rw [ih] at h2
    have h3 : t + ((((-(n : ℤ)) : ℤ) : ℝ) - 1) = t + (((-(n : ℤ)) : ℤ) : ℝ) - 1 := by ring
    rw [h3]
    linarith

private noncomputable def quotHomeoOfSurj {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace α] [T2Space β] {r : α → α → Prop} (f : α → β)
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_ker : ∀ a b, f a = f b ↔ Relation.EqvGen r a b) :
    Quot r ≃ₜ β := by
  have hresp : ∀ a b, r a b → f a = f b := fun a b h => (hf_ker a b).mpr (Relation.EqvGen.rel a b h)
  let g : Quot r → β := Quot.lift f hresp
  have hg_cont : Continuous g := continuous_quot_lift hresp hf_cont
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun b => ?_⟩
    · induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact eqvGen_quot_eq ((hf_ker a b).mp hxy)
    · obtain ⟨a, rfl⟩ := hf_surj b
      exact ⟨Quot.mk r a, rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont

private noncomputable def quotHomeoOfEqvGen {α : Type*} [TopologicalSpace α]
    {r₁ r₂ : α → α → Prop}
    (h12 : ∀ a b, r₁ a b → Relation.EqvGen r₂ a b)
    (h21 : ∀ a b, r₂ a b → Relation.EqvGen r₁ a b) :
    Quot r₁ ≃ₜ Quot r₂ :=
  { toFun := Quot.lift (Quot.mk r₂) (fun a b h => eqvGen_quot_eq (h12 a b h))
    invFun := Quot.lift (Quot.mk r₁) (fun a b h => eqvGen_quot_eq (h21 a b h))
    left_inv := fun x => by induction x using Quot.ind with | _ a => rfl
    right_inv := fun x => by induction x using Quot.ind with | _ a => rfl
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }

private noncomputable def quotHomeoOfHomeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {r₁ : α → α → Prop} {r₂ : β → β → Prop} (e : α ≃ₜ β)
    (h12 : ∀ a b, r₁ a b → Relation.EqvGen r₂ (e a) (e b))
    (h21 : ∀ a b, r₂ a b → Relation.EqvGen r₁ (e.symm a) (e.symm b)) :
    Quot r₁ ≃ₜ Quot r₂ :=
  { toFun := Quot.lift (fun a => Quot.mk r₂ (e a)) (fun a b h => eqvGen_quot_eq (h12 a b h))
    invFun := Quot.lift (fun b => Quot.mk r₁ (e.symm b)) (fun a b h => eqvGen_quot_eq (h21 a b h))
    left_inv := fun x => by induction x using Quot.ind with | _ a => simp
    right_inv := fun x => by induction x using Quot.ind with | _ b => simp
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous) }

/- Radial homeomorphism of Disk from a periodic increasing real homeomorphism -/

private noncomputable def circleFunOfPeriodic (φ : ℝ → ℝ) (c : Circle) : Circle :=
  Real.fourierChar (φ (Classical.choose (exists_bdyPt_of_norm_eq_one (Circle.norm_coe c))))

private lemma circleFunOfPeriodic_apply {φ : ℝ → ℝ} (hper : ∀ t, φ (t + 1) = φ t + 1) (t : ℝ) :
    circleFunOfPeriodic φ (Real.fourierChar t) = Real.fourierChar (φ t) := by
  dsimp [circleFunOfPeriodic]
  set s := Classical.choose (exists_bdyPt_of_norm_eq_one (Circle.norm_coe (Real.fourierChar t)))
  have hs : (bdyPt s : ℂ) = Real.fourierChar t :=
    (Classical.choose_spec (exists_bdyPt_of_norm_eq_one (Circle.norm_coe (Real.fourierChar t)))).2
  have hbt : bdyPt s = bdyPt t := Subtype.ext hs
  obtain ⟨k, hk⟩ := (bdyPt_eq_iff s t).mp hbt
  have hs_eq : s = t + k := by linarith
  rw [hs_eq, periodic_add_int hper t k]
  exact Subtype.ext (show (Real.fourierChar (φ t + k) : ℂ) = Real.fourierChar (φ t) from
    congrArg (Subtype.val : Disk → ℂ) (bdyPt_add_int (φ t) k))

private noncomputable def circleHomeoOfPeriodic (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hmono : StrictMono φ) (hper : ∀ t, φ (t + 1) = φ t + 1) :
    Circle ≃ₜ Circle := by
  have hsurj_real : Function.Surjective φ := by
    intro y
    obtain ⟨n, hn⟩ := exists_int_gt (y - φ 0)
    obtain ⟨m, hm⟩ := exists_int_lt (y - φ 0)
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by linarith
    have hlo : φ m ≤ y := by
      have := periodic_add_int hper 0 m; rw [zero_add] at this; linarith
    have hhi : y ≤ φ n := by
      have := periodic_add_int hper 0 n; rw [zero_add] at this; linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hm_le hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  have hf_cont : Continuous (circleFunOfPeriodic φ) := by
    have hquot : Function.Surjective (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) := by
      intro c
      obtain ⟨t, ht, htc⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c)
      exact ⟨⟨t, ⟨ht.1, ht.2.le⟩⟩, Subtype.ext htc⟩
    have hmap_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) :=
      Real.continuous_fourierChar.comp continuous_subtype_val
    have hqmap : Topology.IsQuotientMap (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) :=
      (hmap_cont.isClosedMap).isQuotientMap hmap_cont hquot
    rw [hqmap.continuous_iff]
    have hcomp : circleFunOfPeriodic φ ∘ (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) =
        fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar (φ t.1) := by
      funext t; exact circleFunOfPeriodic_apply hper t.1
    rw [hcomp]
    exact Real.continuous_fourierChar.comp (hcont.comp continuous_subtype_val)
  have hf_bij : Function.Bijective (circleFunOfPeriodic φ) := by
    refine ⟨fun c₁ c₂ heq => ?_, fun c => ?_⟩
    · obtain ⟨t₁, _, ht₁⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c₁)
      obtain ⟨t₂, _, ht₂⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c₂)
      have hc₁ : c₁ = Real.fourierChar t₁ := Subtype.ext ht₁.symm
      have hc₂ : c₂ = Real.fourierChar t₂ := Subtype.ext ht₂.symm
      rw [hc₁, hc₂, circleFunOfPeriodic_apply hper, circleFunOfPeriodic_apply hper] at heq
      have hbt : bdyPt (φ t₁) = bdyPt (φ t₂) :=
        Subtype.ext (show (Real.fourierChar (φ t₁) : ℂ) = Real.fourierChar (φ t₂) from congrArg Subtype.val heq)
      obtain ⟨k, hk⟩ := (bdyPt_eq_iff (φ t₁) (φ t₂)).mp hbt
      have hφ_eq : φ t₁ = φ (t₂ + k) := by rw [periodic_add_int hper]; linarith
      have ht_eq : t₁ = t₂ + k := hmono.injective hφ_eq
      rw [hc₁, hc₂, ht_eq]
      exact Subtype.ext (show (Real.fourierChar (t₂ + k) : ℂ) = Real.fourierChar t₂ from
        congrArg (Subtype.val : Disk → ℂ) (bdyPt_add_int t₂ k))
    · obtain ⟨t, _, htc⟩ := exists_bdyPt_of_norm_eq_one (Circle.norm_coe c)
      obtain ⟨s, hs⟩ := hsurj_real t
      refine ⟨Real.fourierChar s, ?_⟩
      rw [circleFunOfPeriodic_apply hper, hs]
      exact Subtype.ext htc
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (circleFunOfPeriodic φ) hf_bij) hf_cont

private lemma circleHomeoOfPeriodic_apply (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hmono : StrictMono φ) (hper : ∀ t, φ (t + 1) = φ t + 1) (t : ℝ) :
    circleHomeoOfPeriodic φ hcont hmono hper (Real.fourierChar t) = Real.fourierChar (φ t) :=
  circleFunOfPeriodic_apply hper t

private noncomputable def unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hz), div_self (norm_ne_zero_iff.mpr hz)])⟩

private noncomputable def radialFun (g : Circle → Circle) (w : Disk) : Disk :=
  if h : w.1 = 0 then ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  else ⟨(‖w.1‖ : ℂ) * (g (unitCircleOfNeZero w.1 h) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩

private lemma radialFun_continuous (g : Circle → Circle) (hg : Continuous g) :
    Continuous (radialFun g) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw0 : w.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun u hu => ?_⟩
    have hnorm_u : ‖u.1‖ < ε := by
      rw [Subtype.dist_eq, hw0, dist_zero_right] at hu
      exact hu
    rw [Subtype.dist_eq]
    have hfw : (radialFun g w).1 = 0 := by simp [radialFun, hw0]
    rw [hfw, dist_zero_right]
    by_cases hu0 : u.1 = 0
    · simp [radialFun, hu0, hε]
    · simp only [radialFun, dif_neg hu0, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hnorm_u
  · have hopen : IsOpen {u : Disk | u.1 ≠ 0} := isOpen_ne.preimage continuous_subtype_val
    let uCircle (u : Disk) : Circle :=
      if h : u.1 = 0 then 1 else unitCircleOfNeZero u.1 h
    have huCircle_cont : ContinuousOn uCircle {u : Disk | u.1 ≠ 0} := by
      have hunit : ContinuousOn (fun u : Disk => u.1 / (‖u.1‖ : ℂ)) {u : Disk | u.1 ≠ 0} :=
        continuous_subtype_val.continuousOn.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousOn
          (fun u hu => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
      have hval : ContinuousOn (fun u : Disk => (uCircle u : ℂ)) {u : Disk | u.1 ≠ 0} :=
        hunit.congr fun u hu => by dsimp [uCircle]; rw [dif_neg hu]; rfl
      rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
      exact continuous_induced_rng.mpr hval
    have hcont_on : ContinuousOn (fun u : Disk => (‖u.1‖ : ℂ) * (g (uCircle u) : ℂ))
        {u : Disk | u.1 ≠ 0} :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousOn.mul
        ((continuous_subtype_val.comp hg).comp_continuousOn huCircle_cont)
    have hca : ContinuousAt (fun u : Disk => (radialFun g u).1) w := by
      refine (hcont_on.continuousAt (hopen.mem_nhds hw0)).congr ?_
      filter_upwards [hopen.mem_nhds hw0] with u hu
      dsimp [radialFun, uCircle]
      rw [dif_neg hu, dif_neg hu]
    rw [ContinuousAt, nhds_induced Subtype.val (radialFun g w), Filter.tendsto_comap_iff]
    exact hca

private lemma radialFun_comp (g₁ g₂ : Circle → Circle) (hinv : ∀ c, g₁ (g₂ c) = c) (w : Disk) :
    radialFun g₁ (radialFun g₂ w) = w := by
  by_cases hw0 : w.1 = 0
  · apply Subtype.ext; simp [radialFun, hw0]
  · have hfw2_ne : (radialFun g₂ w).1 ≠ 0 := by
      simp only [radialFun, dif_neg hw0]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)) (Circle.coe_ne_zero _)
    have hfw2_norm : ‖(radialFun g₂ w).1‖ = ‖w.1‖ := by
      simp only [radialFun, dif_neg hw0, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hdiv_eq : unitCircleOfNeZero (radialFun g₂ w).1 hfw2_ne = g₂ (unitCircleOfNeZero w.1 hw0) := by
      apply Subtype.ext
      change (radialFun g₂ w).1 / (‖(radialFun g₂ w).1‖ : ℂ) = (g₂ (unitCircleOfNeZero w.1 hw0) : ℂ)
      rw [hfw2_norm]
      simp only [radialFun, dif_neg hw0]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))]
    apply Subtype.ext
    rw [radialFun, dif_neg hfw2_ne]
    dsimp only
    rw [hfw2_norm, hdiv_eq, hinv]
    change (‖w.1‖ : ℂ) * (w.1 / (‖w.1‖ : ℂ)) = w.1
    exact mul_div_cancel₀ w.1 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))

private noncomputable def radialHomeo (ψ : Circle ≃ₜ Circle) : Disk ≃ₜ Disk :=
  { toFun := radialFun ψ
    invFun := radialFun ψ.symm
    left_inv := radialFun_comp ψ.symm ψ ψ.left_inv
    right_inv := radialFun_comp ψ ψ.symm ψ.right_inv
    continuous_toFun := radialFun_continuous ψ ψ.continuous
    continuous_invFun := radialFun_continuous ψ.symm ψ.symm.continuous }

private lemma radialHomeo_bdyPt (ψ : Circle ≃ₜ Circle) (t : ℝ) :
    radialHomeo ψ (bdyPt t) = ⟨(ψ (Real.fourierChar t) : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩ := by
  have hne : (bdyPt t : ℂ) ≠ 0 := Circle.coe_ne_zero _
  apply Subtype.ext
  change (radialFun ψ (bdyPt t)).1 = (ψ (Real.fourierChar t) : ℂ)
  rw [radialFun, dif_neg hne]
  dsimp only
  rw [bdyPt_norm, Complex.ofReal_one, one_mul]
  congr 2
  apply Subtype.ext
  change (bdyPt t : ℂ) / (‖(bdyPt t : ℂ)‖ : ℂ) = (Real.fourierChar t : ℂ)
  rw [bdyPt_norm, Complex.ofReal_one, div_one]
  rfl

/- 2-piece piecewise-linear periodic homeomorphism mapping [0,a] -> [0,b] and [a,1] -> [b,1] -/

private noncomputable def pwLinearFun (a b : ℝ) (t : ℝ) : ℝ :=
  let k : ℤ := Int.floor t
  let u : ℝ := t - k
  (k : ℝ) + if u ≤ a then (b / a) * u else b + ((1 - b) / (1 - a)) * (u - a)

private lemma pwLinearFun_unit {a b : ℝ} (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    pwLinearFun a b u = if u ≤ a then (b / a) * u else b + ((1 - b) / (1 - a)) * (u - a) := by
  have hfl : Int.floor u = 0 := Int.floor_eq_zero_iff.mpr ⟨hu0, hu1⟩
  simp [pwLinearFun, hfl]

private lemma pwLinearFun_per (a b t : ℝ) : pwLinearFun a b (t + 1) = pwLinearFun a b t + 1 := by
  have hfl : Int.floor (t + 1) = Int.floor t + 1 := Int.floor_add_one t
  simp only [pwLinearFun, hfl]
  have hsub : t + 1 - ((Int.floor t + 1 : ℤ) : ℝ) = t - (Int.floor t : ℝ) := by push_cast; ring
  rw [hsub]
  push_cast
  ring

private lemma pwLinearFun_at_one {a b : ℝ} (ha0 : 0 ≤ a) : pwLinearFun a b 1 = 1 := by
  have h := pwLinearFun_per a b 0
  have h0 : pwLinearFun a b 0 = 0 := by
    rw [pwLinearFun_unit 0 le_rfl zero_lt_one, if_pos ha0, mul_zero]
  have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
  rw [h01, h0, zero_add] at h
  exact h

private lemma pwLinearFun_strictMono {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : StrictMono (pwLinearFun a b) := by
  have hseg : ∀ u v : ℝ, 0 ≤ u → u < v → v < 1 → pwLinearFun a b u < pwLinearFun a b v := by
    intro u v hu0 huv hv1
    rw [pwLinearFun_unit u hu0 (huv.trans hv1), pwLinearFun_unit v (hu0.trans huv.le) hv1]
    have hba : 0 < b / a := div_pos hb0 ha0
    have h1ba : 0 < (1 - b) / (1 - a) := div_pos (by linarith) (by linarith)
    split_ifs with hu hv hv
    · exact mul_lt_mul_of_pos_left huv hba
    · push Not at hv
      have h1 : (b / a) * u ≤ b := by
        calc (b / a) * u ≤ (b / a) * a := mul_le_mul_of_nonneg_left hu hba.le
          _ = b := div_mul_cancel₀ b ha0.ne'
      have h2 : 0 < ((1 - b) / (1 - a)) * (v - a) := mul_pos h1ba (by linarith)
      linarith
    · linarith
    · linarith [mul_lt_mul_of_pos_left (show u - a < v - a by linarith) h1ba]
  have hlt1 : ∀ u : ℝ, 0 ≤ u → u < 1 → pwLinearFun a b u < 1 := by
    intro u hu0 hu1
    rw [pwLinearFun_unit u hu0 hu1]
    have hba : 0 < b / a := div_pos hb0 ha0
    have h1ba : 0 < (1 - b) / (1 - a) := div_pos (by linarith) (by linarith)
    split_ifs with hu
    · have : (b / a) * u ≤ b := by
        calc (b / a) * u ≤ (b / a) * a := mul_le_mul_of_nonneg_left hu hba.le
          _ = b := div_mul_cancel₀ b ha0.ne'
      linarith
    · have : ((1 - b) / (1 - a)) * (u - a) < (1 - b) := by
        calc ((1 - b) / (1 - a)) * (u - a) < ((1 - b) / (1 - a)) * (1 - a) :=
              mul_lt_mul_of_pos_left (by linarith) h1ba
          _ = 1 - b := div_mul_cancel₀ (1 - b) (by linarith)
      linarith
  have hge0 : ∀ u : ℝ, 0 ≤ u → u < 1 → 0 ≤ pwLinearFun a b u := by
    intro u hu0 hu1
    rw [pwLinearFun_unit u hu0 hu1]
    split_ifs with hu
    · exact mul_nonneg (div_nonneg hb0.le ha0.le) hu0
    · push Not at hu
      have : 0 ≤ ((1 - b) / (1 - a)) * (u - a) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
  intro s t hst
  set ks := Int.floor s
  set kt := Int.floor t
  have hks_le : ks ≤ kt := Int.floor_mono hst.le
  have hs_eq : pwLinearFun a b s = (ks : ℝ) + pwLinearFun a b (s - ks) := by
    have := periodic_add_int (pwLinearFun_per a b) (s - ks) ks
    rw [sub_add_cancel] at this; linarith
  have ht_eq : pwLinearFun a b t = (kt : ℝ) + pwLinearFun a b (t - kt) := by
    have := periodic_add_int (pwLinearFun_per a b) (t - kt) kt
    rw [sub_add_cancel] at this; linarith
  rw [hs_eq, ht_eq]
  have hs0 : 0 ≤ s - ks := sub_nonneg.mpr (Int.floor_le s)
  have hs1 : s - ks < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)
  have ht0 : 0 ≤ t - kt := sub_nonneg.mpr (Int.floor_le t)
  have ht1 : t - kt < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  rcases eq_or_lt_of_le hks_le with heq | hlt
  · rw [heq]
    have hsub : s - kt < t - kt := by linarith
    linarith [hseg (s - kt) (t - kt) (heq ▸ hs0) hsub ht1]
  · have h1 : (ks : ℝ) + 1 ≤ (kt : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [hlt1 (s - ks) hs0 hs1, hge0 (t - kt) ht0 ht1]

private lemma pwLinearFun_continuous {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Continuous (pwLinearFun a b) := by
  have hIcc : ContinuousOn (pwLinearFun a b) (Set.Icc 0 1) := by
    let g1 : ℝ → ℝ := fun u => (b / a) * u
    let g2 : ℝ → ℝ := fun u => b + ((1 - b) / (1 - a)) * (u - a)
    have hg1 : EqOn (pwLinearFun a b) g1 (Set.Icc 0 a) := fun u hu => by
      rw [pwLinearFun_unit u hu.1 (hu.2.trans_lt ha1), if_pos hu.2]
    have hg2 : EqOn (pwLinearFun a b) g2 (Set.Icc a 1) := fun u hu => by
      by_cases hu1 : u = 1
      · subst hu1
        rw [pwLinearFun_at_one ha0.le]
        dsimp [g2]
        rw [div_mul_cancel₀ (1 - b) (by linarith)]
        ring
      · have hlt : u < 1 := lt_of_le_of_ne hu.2 hu1
        rw [pwLinearFun_unit u (ha0.le.trans hu.1) hlt]
        by_cases hua : u = a
        · subst hua
          simp [g2, div_mul_cancel₀ b ha0.ne']
        · rw [if_neg (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm hua)))]
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 a ∪ Set.Icc a 1 :=
      (Set.Icc_union_Icc_eq_Icc ha0.le ha1.le).symm
    rw [hunion]
    exact ((continuous_const.mul continuous_id).continuousOn.congr hg1).union_of_isClosed
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr hg2)
      isClosed_Icc isClosed_Icc
  have hshift : ∀ k : ℤ, ContinuousOn (pwLinearFun a b) (Set.Icc (k : ℝ) (k + 1)) := by
    intro k
    have h1 : ContinuousOn (fun t : ℝ => pwLinearFun a b (t - k) + k) (Set.Icc (k : ℝ) (k + 1)) :=
      (hIcc.comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => ⟨by dsimp only [id_eq, Pi.sub_apply]; linarith [ht.1],
          by dsimp only [id_eq, Pi.sub_apply]; linarith [ht.2]⟩)).add continuousOn_const
    refine h1.congr fun t _ => ?_
    have := periodic_add_int (pwLinearFun_per a b) (t - k) k
    rw [sub_add_cancel] at this
    exact this
  rw [continuous_iff_continuousAt]
  intro x
  set k : ℤ := Int.floor x
  have h1 : ContinuousOn (pwLinearFun a b) (Set.Icc ((k - 1 : ℤ) : ℝ) (k + 1)) := by
    have hunion : Set.Icc ((k - 1 : ℤ) : ℝ) (k + 1) = Set.Icc ((k - 1 : ℤ) : ℝ) k ∪ Set.Icc (k : ℝ) (k + 1) := by
      have hle1 : ((k - 1 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
      have hle2 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      exact (Set.Icc_union_Icc_eq_Icc hle1 hle2).symm
    rw [hunion]
    have hleft := hshift (k - 1)
    have hkeq : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    rw [hkeq] at hleft
    exact hleft.union_of_isClosed (hshift k) isClosed_Icc isClosed_Icc
  refine h1.continuousAt (Icc_mem_nhds ?_ ?_)
  · have : (k : ℝ) ≤ x := Int.floor_le x
    push_cast; linarith
  · exact Int.lt_floor_add_one x

private noncomputable def pwLinearDiskHomeo {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : Disk ≃ₜ Disk :=
  radialHomeo (circleHomeoOfPeriodic (pwLinearFun a b) (pwLinearFun_continuous ha0 ha1)
    (pwLinearFun_strictMono ha0 ha1 hb0 hb1) (pwLinearFun_per a b))

private lemma pwLinearDiskHomeo_bdyPt {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    pwLinearDiskHomeo ha0 ha1 hb0 hb1 (bdyPt t) = bdyPt (pwLinearFun a b t) := by
  dsimp [pwLinearDiskHomeo]
  rw [radialHomeo_bdyPt, circleHomeoOfPeriodic_apply]
  rfl

/- Rotation and conjugation homeomorphisms on Disk -/

private noncomputable def rotDisk (θ : ℝ) : Disk ≃ₜ Disk :=
  { toFun := fun w => ⟨(Real.fourierChar θ : ℂ) * w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    invFun := fun w => ⟨(Real.fourierChar (-θ) : ℂ) * w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    left_inv := fun w => by
      apply Subtype.ext
      dsimp only
      rw [← mul_assoc]
      have h : (Real.fourierChar (-θ) : ℂ) * Real.fourierChar θ = 1 := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        have : ↑(2 * Real.pi * -θ) * Complex.I + ↑(2 * Real.pi * θ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      rw [h, one_mul]
    right_inv := fun w => by
      apply Subtype.ext
      dsimp only
      rw [← mul_assoc]
      have h : (Real.fourierChar θ : ℂ) * Real.fourierChar (-θ) = 1 := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        have : ↑(2 * Real.pi * θ) * Complex.I + ↑(2 * Real.pi * -θ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      rw [h, one_mul]
    continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _ }

private lemma rotDisk_bdyPt (θ t : ℝ) : rotDisk θ (bdyPt t) = bdyPt (t + θ) := by
  apply Subtype.ext
  change (Real.fourierChar θ : ℂ) * Real.fourierChar t = Real.fourierChar (t + θ)
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

private noncomputable def conjDisk : Disk ≃ₜ Disk :=
  { toFun := fun w => ⟨starRingEnd ℂ w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    invFun := fun w => ⟨starRingEnd ℂ w.1, by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2⟩
    left_inv := fun w => Subtype.ext (Complex.conj_conj w.1)
    right_inv := fun w => Subtype.ext (Complex.conj_conj w.1)
    continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk (fun w => by
      change starRingEnd ℂ w.1 ∈ Metric.closedBall (0 : ℂ) 1
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj, ← dist_zero_right]
      exact Metric.mem_closedBall.mp w.2)
    continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk (fun w => by
      change starRingEnd ℂ w.1 ∈ Metric.closedBall (0 : ℂ) 1
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj, ← dist_zero_right]
      exact Metric.mem_closedBall.mp w.2) }

private lemma conjDisk_bdyPt (t : ℝ) : conjDisk (bdyPt t) = bdyPt (-t) := by
  apply Subtype.ext
  change starRingEnd ℂ (bdyPt t : ℂ) = bdyPt (-t)
  change starRingEnd ℂ (Real.fourierChar t : ℂ) = Real.fourierChar (-t)
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/- Half-disk homeomorphisms h_+ : Disk ~= D_+ and h_- : Disk ~= D_- -/

abbrev UpperHalfDisk : Type := {w : Disk // 0 ≤ w.1.im}
abbrev LowerHalfDisk : Type := {w : Disk // w.1.im ≤ 0}

private lemma disk_re_sq_le_one (w : Disk) : w.1.re ^ 2 ≤ 1 := by
  have h : ‖w.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2
  have h1 : |w.1.re| ≤ 1 := (Complex.abs_re_le_norm w.1).trans h
  nlinarith [sq_abs w.1.re, abs_nonneg w.1.re]

private lemma disk_im_le_sqrt (w : Disk) : |w.1.im| ≤ Real.sqrt (1 - w.1.re ^ 2) := by
  have h : ‖w.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp w.2
  have hsq : w.1.re ^ 2 + w.1.im ^ 2 ≤ 1 := by
    have hns : Complex.normSq w.1 = ‖w.1‖ ^ 2 := Complex.normSq_eq_norm_sq w.1
    rw [Complex.normSq_apply] at hns
    nlinarith [norm_nonneg w.1]
  rw [← Real.sqrt_sq (abs_nonneg w.1.im)]
  exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)

private lemma mem_disk_of_re_im {x y : ℝ} (hx : x ^ 2 ≤ 1)
    (hy : |y| ≤ Real.sqrt (1 - x ^ 2)) : (⟨x, y⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : x ^ 2 + y ^ 2 ≤ 1 := by
    have h1 : y ^ 2 ≤ 1 - x ^ 2 := by
      have h2 := mul_self_le_mul_self (abs_nonneg y) hy
      rw [Real.mul_self_sqrt (by linarith), ← sq, sq_abs] at h2
      exact h2
    linarith
  have hns : Complex.normSq (⟨x, y⟩ : ℂ) ≤ 1 := by
    rw [Complex.normSq_apply]; simpa [sq] using hsq
  rw [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

private noncomputable def upperHalfHomeo : Disk ≃ₜ UpperHalfDisk :=
  { toFun := fun w =>
      let s := Real.sqrt (1 - w.1.re ^ 2)
      let y' := (w.1.im + s) / 2
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have him : -s ≤ w.1.im ∧ w.1.im ≤ s := abs_le.mp (disk_im_le_sqrt w)
      have hy0 : 0 ≤ y' := by dsimp [y']; linarith
      have hys : y' ≤ s := by dsimp [y']; linarith
      ⟨⟨⟨w.1.re, y'⟩, mem_disk_of_re_im (disk_re_sq_le_one w) (by rw [abs_of_nonneg hy0]; exact hys)⟩, hy0⟩
    invFun := fun u =>
      let s := Real.sqrt (1 - u.1.1.re ^ 2)
      let y := 2 * u.1.1.im - s
      have him : u.1.1.im ≤ s := (abs_le.mp (disk_im_le_sqrt u.1)).2
      ⟨⟨u.1.1.re, y⟩, mem_disk_of_re_im (disk_re_sq_le_one u.1) (abs_le.mpr ⟨by linarith [u.2], by linarith⟩)⟩
    left_inv := fun w => by
      apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    right_inv := fun u => by
      apply Subtype.ext; apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    continuous_toFun := by
      have hre : Continuous (fun w : Disk => w.1.re) := Complex.continuous_re.comp continuous_subtype_val
      have him : Continuous (fun w : Disk => w.1.im) := Complex.continuous_im.comp continuous_subtype_val
      have hs : Continuous (fun w : Disk => Real.sqrt (1 - w.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun w : Disk => (w.1.re : ℂ) + ((w.1.im + Real.sqrt (1 - w.1.re ^ 2)) / 2 : ℝ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((him.add hs).div_const 2)).mul continuous_const)
      have hcmk : Continuous (fun w : Disk => (⟨w.1.re, (w.1.im + Real.sqrt (1 - w.1.re ^ 2)) / 2⟩ : ℂ)) :=
        hc.congr fun w => by apply Complex.ext <;> simp
      exact (hcmk.subtype_mk _).subtype_mk _
    continuous_invFun := by
      have hre : Continuous (fun u : UpperHalfDisk => u.1.1.re) :=
        Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
      have him : Continuous (fun u : UpperHalfDisk => u.1.1.im) :=
        Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hs : Continuous (fun u : UpperHalfDisk => Real.sqrt (1 - u.1.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun u : UpperHalfDisk =>
          (u.1.1.re : ℂ) + ((2 * u.1.1.im - Real.sqrt (1 - u.1.1.re ^ 2) : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((continuous_const.mul him).sub hs)).mul continuous_const)
      have hcmk : Continuous (fun u : UpperHalfDisk => (⟨u.1.1.re, 2 * u.1.1.im - Real.sqrt (1 - u.1.1.re ^ 2)⟩ : ℂ)) :=
        hc.congr fun u => by apply Complex.ext <;> simp
      exact hcmk.subtype_mk _ }

private noncomputable def lowerHalfHomeo : Disk ≃ₜ LowerHalfDisk :=
  { toFun := fun w =>
      let s := Real.sqrt (1 - w.1.re ^ 2)
      let y' := (w.1.im - s) / 2
      have him : -s ≤ w.1.im ∧ w.1.im ≤ s := abs_le.mp (disk_im_le_sqrt w)
      have hy0 : y' ≤ 0 := by dsimp [y']; linarith
      have hys : -s ≤ y' := by dsimp [y']; linarith
      ⟨⟨⟨w.1.re, y'⟩, mem_disk_of_re_im (disk_re_sq_le_one w) (abs_le.mpr ⟨hys, by linarith [Real.sqrt_nonneg (1 - w.1.re ^ 2)]⟩)⟩, hy0⟩
    invFun := fun u =>
      let s := Real.sqrt (1 - u.1.1.re ^ 2)
      let y := 2 * u.1.1.im + s
      have him : -s ≤ u.1.1.im := (abs_le.mp (disk_im_le_sqrt u.1)).1
      ⟨⟨u.1.1.re, y⟩, mem_disk_of_re_im (disk_re_sq_le_one u.1) (abs_le.mpr ⟨by linarith, by linarith [u.2]⟩)⟩
    left_inv := fun w => by
      apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    right_inv := fun u => by
      apply Subtype.ext; apply Subtype.ext; apply Complex.ext
      · rfl
      · dsimp only; ring
    continuous_toFun := by
      have hre : Continuous (fun w : Disk => w.1.re) := Complex.continuous_re.comp continuous_subtype_val
      have him : Continuous (fun w : Disk => w.1.im) := Complex.continuous_im.comp continuous_subtype_val
      have hs : Continuous (fun w : Disk => Real.sqrt (1 - w.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun w : Disk => (w.1.re : ℂ) + ((w.1.im - Real.sqrt (1 - w.1.re ^ 2)) / 2 : ℝ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((him.sub hs).div_const 2)).mul continuous_const)
      have hcmk : Continuous (fun w : Disk => (⟨w.1.re, (w.1.im - Real.sqrt (1 - w.1.re ^ 2)) / 2⟩ : ℂ)) :=
        hc.congr fun w => by apply Complex.ext <;> simp
      exact (hcmk.subtype_mk _).subtype_mk _
    continuous_invFun := by
      have hre : Continuous (fun u : LowerHalfDisk => u.1.1.re) :=
        Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
      have him : Continuous (fun u : LowerHalfDisk => u.1.1.im) :=
        Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hs : Continuous (fun u : LowerHalfDisk => Real.sqrt (1 - u.1.1.re ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
      have hc : Continuous (fun u : LowerHalfDisk =>
          (u.1.1.re : ℂ) + ((2 * u.1.1.im + Real.sqrt (1 - u.1.1.re ^ 2) : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp ((continuous_const.mul him).add hs)).mul continuous_const)
      have hcmk : Continuous (fun u : LowerHalfDisk => (⟨u.1.1.re, 2 * u.1.1.im + Real.sqrt (1 - u.1.1.re ^ 2)⟩ : ℂ)) :=
        hc.congr fun u => by apply Complex.ext <;> simp
      exact hcmk.subtype_mk _ }

private lemma upperHalfHomeo_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (upperHalfHomeo (bdyPt t)).1 = bdyPt t := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = Real.sin (2 * Real.pi * t) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq hsin
  apply Subtype.ext; apply Complex.ext
  · exact hre.symm ▸ rfl
  · change ((bdyPt t : ℂ).im + Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = (bdyPt t : ℂ).im
    rw [hre, him, hsqrt]; ring

private lemma upperHalfHomeo_lower {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    ((upperHalfHomeo (bdyPt t)).1 : ℂ) = ⟨Real.cos (2 * Real.pi * t), 0⟩ := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : Real.sin (2 * Real.pi * t) ≤ 0 := by
    have h1 : 0 ≤ Real.sin (2 * Real.pi * (1 - t)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.sin_two_pi_sub]
    linarith
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = -Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = (-Real.sin (2 * Real.pi * t)) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq (by linarith)
  apply Complex.ext
  · exact hre
  · change ((bdyPt t : ℂ).im + Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = 0
    rw [hre, him, hsqrt]; ring

private lemma lowerHalfHomeo_lower {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    (lowerHalfHomeo (bdyPt t)).1 = bdyPt t := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : Real.sin (2 * Real.pi * t) ≤ 0 := by
    have h1 : 0 ≤ Real.sin (2 * Real.pi * (1 - t)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.sin_two_pi_sub]
    linarith
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = -Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = (-Real.sin (2 * Real.pi * t)) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq (by linarith)
  apply Subtype.ext; apply Complex.ext
  · exact hre.symm ▸ rfl
  · change ((bdyPt t : ℂ).im - Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = (bdyPt t : ℂ).im
    rw [hre, him, hsqrt]; ring

private lemma lowerHalfHomeo_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((lowerHalfHomeo (bdyPt t)).1 : ℂ) = ⟨Real.cos (2 * Real.pi * t), 0⟩ := by
  obtain ⟨hre, him⟩ := bdyPt_re_im t
  have hsin : 0 ≤ Real.sin (2 * Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsqrt : Real.sqrt (1 - Real.cos (2 * Real.pi * t) ^ 2) = Real.sin (2 * Real.pi * t) := by
    rw [show 1 - Real.cos (2 * Real.pi * t) ^ 2 = Real.sin (2 * Real.pi * t) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]]
    exact Real.sqrt_sq hsin
  apply Complex.ext
  · exact hre
  · change ((bdyPt t : ℂ).im - Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2)) / 2 = 0
    rw [hre, him, hsqrt]; ring

/- Gluing two disks along a semicircle via h_+ and h_- -/

private def GlueTwoRel (p q : Disk ⊕ Disk) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), p = Sum.inl (bdyPt (1 - t)) ∧ q = Sum.inr (bdyPt t)

private noncomputable def glueTwoDisksHomeo : Quot GlueTwoRel ≃ₜ Disk := by
  let f : Disk ⊕ Disk → Disk := Sum.elim (fun w => (upperHalfHomeo w).1) (fun w => (lowerHalfHomeo w).1)
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp upperHalfHomeo.continuous).sumElim
      (continuous_subtype_val.comp lowerHalfHomeo.continuous)
  have hf_surj : Function.Surjective f := by
    intro w
    rcases le_total 0 w.1.im with him | him
    · exact ⟨Sum.inl (upperHalfHomeo.symm ⟨w, him⟩), by simp [f]⟩
    · exact ⟨Sum.inr (lowerHalfHomeo.symm ⟨w, him⟩), by simp [f]⟩
  have hdiam_eq : ∀ w₁ w₂ : Disk, (upperHalfHomeo w₁).1 = (lowerHalfHomeo w₂).1 →
      ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), w₁ = bdyPt (1 - t) ∧ w₂ = bdyPt t := by
    intro w₁ w₂ heq
    have him1 : 0 ≤ (upperHalfHomeo w₁).1.1.im := (upperHalfHomeo w₁).2
    have him2 : (lowerHalfHomeo w₂).1.1.im ≤ 0 := (lowerHalfHomeo w₂).2
    have him0 : (upperHalfHomeo w₁).1.1.im = 0 := le_antisymm (heq ▸ him2) him1
    have hre_eq : w₁.1.re = w₂.1.re := by
      have := congrArg (fun z : Disk => z.1.re) heq
      exact this
    have h1_im : w₁.1.im = -Real.sqrt (1 - w₁.1.re ^ 2) := by
      change (w₁.1.im + Real.sqrt (1 - w₁.1.re ^ 2)) / 2 = 0 at him0
      linarith
    have h2_im : w₂.1.im = Real.sqrt (1 - w₂.1.re ^ 2) := by
      have him0' : (lowerHalfHomeo w₂).1.1.im = 0 := heq ▸ him0
      change (w₂.1.im - Real.sqrt (1 - w₂.1.re ^ 2)) / 2 = 0 at him0'
      linarith
    have hx_le : |w₂.1.re| ≤ 1 := by
      have := disk_re_sq_le_one w₂
      nlinarith [sq_abs w₂.1.re, abs_nonneg w₂.1.re]
    set t : ℝ := Real.arccos w₂.1.re / (2 * Real.pi)
    have ht0 : 0 ≤ t := div_nonneg (Real.arccos_nonneg _) (by positivity)
    have ht1 : t ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.arccos_le_pi w₂.1.re]
    have hcos : Real.cos (2 * Real.pi * t) = w₂.1.re := by
      dsimp [t]
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
        Real.cos_arccos (abs_le.mp hx_le).1 (abs_le.mp hx_le).2]
    have hsin : Real.sin (2 * Real.pi * t) = Real.sqrt (1 - w₂.1.re ^ 2) := by
      dsimp [t]
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.sin_arccos]
    refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
    · apply Subtype.ext; apply Complex.ext
      · rw [(bdyPt_re_im (1 - t)).1, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
          Real.cos_two_pi_sub, hcos, hre_eq]
      · rw [(bdyPt_re_im (1 - t)).2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
          Real.sin_two_pi_sub, hsin, h1_im, hre_eq]
    · apply Subtype.ext; apply Complex.ext
      · rw [(bdyPt_re_im t).1, hcos]
      · rw [(bdyPt_re_im t).2, hsin, h2_im]
  have hf_ker : ∀ p q, f p = f q ↔ Relation.EqvGen GlueTwoRel p q := by
    intro p q
    constructor
    · intro heq
      cases p with
      | inl w₁ =>
        cases q with
        | inl w₂ =>
          have : upperHalfHomeo w₁ = upperHalfHomeo w₂ := Subtype.ext heq
          rw [upperHalfHomeo.injective this]
          exact Relation.EqvGen.refl _
        | inr w₂ =>
          obtain ⟨t, ht, rfl, rfl⟩ := hdiam_eq w₁ w₂ heq
          exact Relation.EqvGen.rel _ _ ⟨t, ht, rfl, rfl⟩
      | inr w₁ =>
        cases q with
        | inl w₂ =>
          obtain ⟨t, ht, rfl, rfl⟩ := hdiam_eq w₂ w₁ heq.symm
          exact (Relation.EqvGen.rel _ _ ⟨t, ht, rfl, rfl⟩).symm
        | inr w₂ =>
          have : lowerHalfHomeo w₁ = lowerHalfHomeo w₂ := Subtype.ext heq
          rw [lowerHalfHomeo.injective this]
          exact Relation.EqvGen.refl _
    · intro hrel
      induction hrel with
      | rel _ _ h =>
        rcases h with ⟨t, ht, rfl, rfl⟩
        apply Subtype.ext
        dsimp [f]
        rw [upperHalfHomeo_lower (by linarith [ht.2]) (by linarith [ht.1]),
          lowerHalfHomeo_upper ht.1 ht.2]
        congr 1
        rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.cos_two_pi_sub]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact quotHomeoOfSurj f hf_cont hf_surj hf_ker

/- Zipping homeomorphism w |-> (h_+ w)^2 collapsing bottom semicircle (1/2 + s ~ 1 - s) -/

private def ZipRel (u v : Disk) : Prop :=
  ∃ s ∈ Set.Icc (0 : ℝ) (1 / 4), u = bdyPt (1 / 2 + s) ∧ v = bdyPt (1 - s)

private noncomputable def zipDiskHomeo : Quot ZipRel ≃ₜ Disk := by
  let f : Disk → Disk := fun w => ⟨(upperHalfHomeo w).1.1 ^ 2, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    have h1 : ‖(upperHalfHomeo w).1.1‖ ≤ 1 := by
      rw [← dist_zero_right]; exact Metric.mem_closedBall.mp (upperHalfHomeo w).1.2
    nlinarith [norm_nonneg (upperHalfHomeo w).1.1]⟩
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.comp (continuous_subtype_val.comp upperHalfHomeo.continuous)).pow 2).subtype_mk _
  have hf_surj : Function.Surjective f := by
    intro z
    by_cases hz0 : z.1 = 0
    · refine ⟨upperHalfHomeo.symm ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, le_rfl⟩, ?_⟩
      apply Subtype.ext; simp [f, hz0]
    · have hz_norm : ‖z.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp z.2
      have hu_norm : ‖z.1 / (‖z.1‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz0),
          div_self (norm_ne_zero_iff.mpr hz0)]
      obtain ⟨t, ht, htc⟩ := exists_bdyPt_of_norm_eq_one hu_norm
      let r : ℝ := Real.sqrt ‖z.1‖
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr1 : r ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz_norm
      let uC : ℂ := (r : ℂ) * (bdyPt (t / 2) : ℂ)
      have huC_mem : uC ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, bdyPt_norm, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
        exact hr1
      have huC_im : 0 ≤ uC.im := by
        dsimp [uC]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          (bdyPt_re_im (t / 2)).2]
        exact mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
          (by nlinarith [ht.2, Real.pi_pos]))
      refine ⟨upperHalfHomeo.symm ⟨⟨uC, huC_mem⟩, huC_im⟩, ?_⟩
      apply Subtype.ext
      dsimp [f]
      rw [upperHalfHomeo.apply_symm_apply]
      dsimp [uC]
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z.1)]
      have hsq : (bdyPt (t / 2) : ℂ) ^ 2 = bdyPt t := by
        change (Real.fourierChar (t / 2) : ℂ) ^ 2 = Real.fourierChar t
        rw [sq, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hsq, htc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
  have hf_ker : ∀ w₁ w₂, f w₁ = f w₂ ↔ Relation.EqvGen ZipRel w₁ w₂ := by
    intro w₁ w₂
    constructor
    · intro heq
      have hsq : (upperHalfHomeo w₁).1.1 ^ 2 = (upperHalfHomeo w₂).1.1 ^ 2 := congrArg Subtype.val heq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have : upperHalfHomeo w₁ = upperHalfHomeo w₂ := Subtype.ext (Subtype.ext hpos)
        rw [upperHalfHomeo.injective this]
        exact Relation.EqvGen.refl _
      · have him1 : 0 ≤ (upperHalfHomeo w₁).1.1.im := (upperHalfHomeo w₁).2
        have him2 : 0 ≤ (upperHalfHomeo w₂).1.1.im := (upperHalfHomeo w₂).2
        have him_neg : (upperHalfHomeo w₁).1.1.im = -(upperHalfHomeo w₂).1.1.im := by
          simpa using congrArg Complex.im hneg
        have him1_0 : (upperHalfHomeo w₁).1.1.im = 0 := by linarith
        have him2_0 : (upperHalfHomeo w₂).1.1.im = 0 := by linarith
        have hre_neg : w₁.1.re = -w₂.1.re := by
          have := congrArg Complex.re hneg
          simpa [upperHalfHomeo] using this
        have hw1_im : w₁.1.im = -Real.sqrt (1 - w₁.1.re ^ 2) := by
          change (w₁.1.im + Real.sqrt (1 - w₁.1.re ^ 2)) / 2 = 0 at him1_0; linarith
        have hw2_im : w₂.1.im = -Real.sqrt (1 - w₂.1.re ^ 2) := by
          change (w₂.1.im + Real.sqrt (1 - w₂.1.re ^ 2)) / 2 = 0 at him2_0; linarith
        have hre_abs : |w₂.1.re| ≤ 1 := by
          have := disk_re_sq_le_one w₂; nlinarith [sq_abs w₂.1.re, abs_nonneg w₂.1.re]
        have hpair : ∀ u v : Disk, u.1.re = -v.1.re → 0 ≤ v.1.re →
            u.1.im = -Real.sqrt (1 - u.1.re ^ 2) → v.1.im = -Real.sqrt (1 - v.1.re ^ 2) →
            ZipRel u v := by
          intro u v huv hv0 huim hvim
          have hv1 : v.1.re ≤ 1 := by
            have := disk_re_sq_le_one v; nlinarith
          set s : ℝ := Real.arccos v.1.re / (2 * Real.pi)
          have hs0 : 0 ≤ s := div_nonneg (Real.arccos_nonneg _) (by positivity)
          have hs1 : s ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
            have : Real.arccos v.1.re ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hv0
            linarith
          have hcos : Real.cos (2 * Real.pi * s) = v.1.re := by
            dsimp [s]
            rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
              Real.cos_arccos (by linarith) hv1]
          have hsin : Real.sin (2 * Real.pi * s) = Real.sqrt (1 - v.1.re ^ 2) := by
            dsimp [s]
            rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.sin_arccos]
          refine ⟨s, ⟨hs0, hs1⟩, ?_, ?_⟩
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im (1 / 2 + s)).1,
                show 2 * Real.pi * (1 / 2 + s) = 2 * Real.pi * s + Real.pi by ring,
                Real.cos_add_pi, hcos, huv]
            · rw [(bdyPt_re_im (1 / 2 + s)).2,
                show 2 * Real.pi * (1 / 2 + s) = 2 * Real.pi * s + Real.pi by ring,
                Real.sin_add_pi, hsin, huim, huv, neg_sq]
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im (1 - s)).1,
                show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring,
                Real.cos_two_pi_sub, hcos]
            · rw [(bdyPt_re_im (1 - s)).2,
                show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring,
                Real.sin_two_pi_sub, hsin, hvim]
        rcases le_total 0 w₂.1.re with h2 | h2
        · exact Relation.EqvGen.rel _ _ (hpair w₁ w₂ hre_neg h2 hw1_im hw2_im)
        · exact (Relation.EqvGen.rel _ _ (hpair w₂ w₁ (by linarith) (by linarith) hw2_im hw1_im)).symm
    · intro hrel
      induction hrel with
      | rel _ _ h =>
        rcases h with ⟨s, hs, rfl, rfl⟩
        apply Subtype.ext
        change ((upperHalfHomeo (bdyPt (1 / 2 + s))).1 : ℂ) ^ 2 = ((upperHalfHomeo (bdyPt (1 - s))).1 : ℂ) ^ 2
        rw [upperHalfHomeo_lower (by linarith [hs.1]) (by linarith [hs.2]),
          upperHalfHomeo_lower (by linarith [hs.2]) (by linarith [hs.1])]
        have hcos1 : Real.cos (2 * Real.pi * (1 / 2 + s)) = -Real.cos (2 * Real.pi * s) := by
          rw [show 2 * Real.pi * (1 / 2 + s) = 2 * Real.pi * s + Real.pi by ring, Real.cos_add_pi]
        have hcos2 : Real.cos (2 * Real.pi * (1 - s)) = Real.cos (2 * Real.pi * s) := by
          rw [show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring, Real.cos_two_pi_sub]
        rw [hcos1, hcos2]
        apply Complex.ext <;> simp [sq]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact quotHomeoOfSurj f hf_cont hf_surj hf_ker

private lemma zipDiskHomeo_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    zipDiskHomeo (Quot.mk ZipRel (bdyPt t)) = bdyPt (2 * t) := by
  apply Subtype.ext
  change ((upperHalfHomeo (bdyPt t)).1 : ℂ) ^ 2 = bdyPt (2 * t)
  rw [upperHalfHomeo_upper ht0 ht1]
  change (Real.fourierChar t : ℂ) ^ 2 = Real.fourierChar (2 * t)
  rw [sq, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/- Explicit homeomorphism from the 2-gon Disk / (z ~ conj z on boundary) onto S^2 -/

private def SphereTwoRel (u v : Disk) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), u = bdyPt t ∧ v = bdyPt (1 - t)

private noncomputable def twoGonHomeoSphere :
    Quot SphereTwoRel ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let f_vec (w : Disk) : EuclideanSpace ℝ (Fin 3) :=
    let x := w.1.re
    let y := w.1.im
    let s := Real.sqrt (1 - x ^ 2)
    WithLp.toLp 2 ![x, if s = 0 then 0 else s * Real.sin (Real.pi * y / s),
      if s = 0 then 0 else s * Real.cos (Real.pi * y / s)]
  have hf_mem : ∀ w : Disk, f_vec w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro w
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hx : w.1.re ^ 2 ≤ 1 := disk_re_sq_le_one w
    set s := Real.sqrt (1 - w.1.re ^ 2)
    have hs_sq : s ^ 2 = 1 - w.1.re ^ 2 := Real.sq_sqrt (by linarith)
    have hsum : ∑ i : Fin 3, ‖f_vec w i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [f_vec]
      simp only [sq_abs]
      by_cases hs0 : s = 0
      · have hs0' : Real.sqrt (1 - w.1.re ^ 2) = 0 := hs0
        simp only [hs0', ite_true]
        have hx1 : w.1.re ^ 2 = 1 := by
          have : s ^ 2 = 0 := by rw [hs0]; ring
          linarith
        linarith
      · have hs0' : Real.sqrt (1 - w.1.re ^ 2) ≠ 0 := hs0
        simp only [hs0', ite_false]
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * w.1.im / s)
        nlinarith [hs_sq]
    rw [hsum, Real.sqrt_one]
  let f : Disk → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w => ⟨f_vec w, hf_mem w⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous (fun w : Disk => w.1.re) := Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous (fun w : Disk => w.1.im) := Complex.continuous_im.comp continuous_subtype_val
    have hs : Continuous (fun w : Disk => Real.sqrt (1 - w.1.re ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
    have hcoord : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ a, |trig a| ≤ 1) →
        Continuous (fun w : Disk =>
          let s := Real.sqrt (1 - w.1.re ^ 2)
          if s = 0 then (0 : ℝ) else s * trig (Real.pi * w.1.im / s)) := by
      intro trig htrig hbdd
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hs0 : Real.sqrt (1 - w.1.re ^ 2) = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        have hs_at : ContinuousAt (fun u : Disk => Real.sqrt (1 - u.1.re ^ 2)) w := hs.continuousAt
        rw [Metric.continuousAt_iff] at hs_at
        obtain ⟨δ, hδ, hδ_bound⟩ := hs_at ε hε
        refine ⟨δ, hδ, fun u hu => ?_⟩
        have hsu : Real.sqrt (1 - u.1.re ^ 2) < ε := by
          have := hδ_bound hu
          rw [hs0, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
          exact this
        rw [Real.dist_eq, if_pos hs0, sub_zero]
        by_cases hsu0 : Real.sqrt (1 - u.1.re ^ 2) = 0
        · simp [hsu0, hε]
        · rw [if_neg hsu0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt (1 - u.1.re ^ 2) * |trig (Real.pi * u.1.im / Real.sqrt (1 - u.1.re ^ 2))|
              ≤ Real.sqrt (1 - u.1.re ^ 2) * 1 := mul_le_mul_of_nonneg_left (hbdd _) (Real.sqrt_nonneg _)
            _ < ε := by linarith
      · have hopen : IsOpen {u : Disk | Real.sqrt (1 - u.1.re ^ 2) ≠ 0} := isOpen_ne.preimage hs
        have hcont_on : ContinuousOn (fun u : Disk =>
            Real.sqrt (1 - u.1.re ^ 2) * trig (Real.pi * u.1.im / Real.sqrt (1 - u.1.re ^ 2)))
            {u : Disk | Real.sqrt (1 - u.1.re ^ 2) ≠ 0} :=
          hs.continuousOn.mul (htrig.comp_continuousOn
            ((continuous_const.mul him).continuousOn.div hs.continuousOn (fun _ hu => hu)))
        refine (hcont_on.continuousAt (hopen.mem_nhds hs0)).congr ?_
        filter_upwards [hopen.mem_nhds hs0] with u hu
        simp [hu]
    have hc1 := hcoord Real.sin Real.continuous_sin Real.abs_sin_le_one
    have hc2 := hcoord Real.cos Real.continuous_cos Real.abs_cos_le_one
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa [f_vec] using hre
    · simpa [f_vec] using hc1
    · simpa [f_vec] using hc2
  have hf_surj : Function.Surjective f := by
    intro p
    have hp_norm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
      have h1 : ‖p.1‖ ^ 2 = 1 := by rw [hp_norm, one_pow]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    set x := p.1 0
    set s := Real.sqrt (1 - x ^ 2)
    have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
    by_cases hs0 : s = 0
    · have hs_sq : 1 - x ^ 2 = 0 := by
        have := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith)
        rw [show Real.sqrt (1 - x ^ 2) = s from rfl, hs0] at this; linarith
      have hp1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 2)]
      have hp2 : p.1 2 = 0 := by nlinarith [sq_nonneg (p.1 1)]
      refine ⟨⟨⟨x, 0⟩, mem_disk_of_re_im hx (by simp)⟩, ?_⟩
      apply Subtype.ext; ext i; fin_cases i
      · simp [f, f_vec, x]
      · simp [f, f_vec, show Real.sqrt (1 - x ^ 2) = 0 from hs0, hp1]
      · simp [f, f_vec, show Real.sqrt (1 - x ^ 2) = 0 from hs0, hp2]
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hs_sq : s ^ 2 = p.1 1 ^ 2 + p.1 2 ^ 2 := by
        have := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith); linarith
      let c : ℂ := ⟨p.1 2 / s, p.1 1 / s⟩
      have hc_norm : ‖c‖ = 1 := by
        have hns : Complex.normSq c = 1 := by
          rw [Complex.normSq_apply]; dsimp [c]
          have : (p.1 2 / s) * (p.1 2 / s) + (p.1 1 / s) * (p.1 1 / s) = (p.1 1 ^ 2 + p.1 2 ^ 2) / s ^ 2 := by ring
          rw [this, ← hs_sq, div_self (pow_ne_zero 2 hs0)]
        rw [Complex.normSq_eq_norm_sq] at hns
        nlinarith [norm_nonneg c]
      set α := Complex.arg c
      have hα_lo : -Real.pi ≤ α := (Complex.neg_pi_lt_arg c).le
      have hα_hi : α ≤ Real.pi := Complex.arg_le_pi c
      have hcos_α : Real.cos α = p.1 2 / s := by
        have := Complex.cos_arg (show c ≠ 0 by intro h; rw [h, norm_zero] at hc_norm; norm_num at hc_norm)
        simpa [c, hc_norm] using this
      have hsin_α : Real.sin α = p.1 1 / s := by
        have := Complex.sin_arg c
        simpa [c, hc_norm] using this
      set y := s * α / Real.pi
      have hy_le : |y| ≤ s := by
        dsimp [y]
        rw [abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos Real.pi_pos,
          div_le_iff₀ Real.pi_pos]
        have : |α| ≤ Real.pi := abs_le.mpr ⟨hα_lo, hα_hi⟩
        nlinarith
      refine ⟨⟨⟨x, y⟩, mem_disk_of_re_im hx hy_le⟩, ?_⟩
      apply Subtype.ext; ext i; fin_cases i
      · simp [f, f_vec, x]
      · dsimp [f, f_vec]
        have hs0' : Real.sqrt (1 - x ^ 2) ≠ 0 := hs0
        simp only [hs0', ite_false]
        have harg : Real.pi * y / s = α := by dsimp [y]; field_simp [Real.pi_ne_zero, hs0]
        rw [show Real.sqrt (1 - x ^ 2) = s from rfl, harg, hsin_α, mul_div_cancel₀ _ hs0]
      · dsimp [f, f_vec]
        have hs0' : Real.sqrt (1 - x ^ 2) ≠ 0 := hs0
        simp only [hs0', ite_false]
        have harg : Real.pi * y / s = α := by dsimp [y]; field_simp [Real.pi_ne_zero, hs0]
        rw [show Real.sqrt (1 - x ^ 2) = s from rfl, harg, hcos_α, mul_div_cancel₀ _ hs0]
  have hf_ker : ∀ w₁ w₂, f w₁ = f w₂ ↔ Relation.EqvGen SphereTwoRel w₁ w₂ := by
    intro w₁ w₂
    constructor
    · intro heq
      have hvec : f_vec w₁ = f_vec w₂ := congrArg Subtype.val heq
      have hx : w₁.1.re = w₂.1.re := by
        simpa [f_vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hvec
      set s := Real.sqrt (1 - w₁.1.re ^ 2)
      by_cases hs0 : s = 0
      · have hy1 : w₁.1.im = 0 := by
          have := disk_im_le_sqrt w₁; rw [show Real.sqrt (1 - w₁.1.re ^ 2) = 0 from hs0] at this
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        have hy2 : w₂.1.im = 0 := by
          have := disk_im_le_sqrt w₂; rw [← hx, show Real.sqrt (1 - w₁.1.re ^ 2) = 0 from hs0] at this
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        have : w₁ = w₂ := Subtype.ext (Complex.ext hx (hy1.trans hy2.symm))
        rw [this]; exact Relation.EqvGen.refl _
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        have h1 : s * Real.sin (Real.pi * w₁.1.im / s) = s * Real.sin (Real.pi * w₂.1.im / s) := by
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hvec
          dsimp [f_vec] at h
          have hs0' : Real.sqrt (1 - w₁.1.re ^ 2) ≠ 0 := hs0
          rw [← hx, if_neg hs0', if_neg hs0'] at h
          exact h
        have h2 : s * Real.cos (Real.pi * w₁.1.im / s) = s * Real.cos (Real.pi * w₂.1.im / s) := by
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hvec
          dsimp [f_vec] at h
          have hs0' : Real.sqrt (1 - w₁.1.re ^ 2) ≠ 0 := hs0
          rw [← hx, if_neg hs0', if_neg hs0'] at h
          exact h
        have hsin := mul_left_cancel₀ hs0 h1
        have hcos := mul_left_cancel₀ hs0 h2
        have hexp : Complex.exp (↑(Real.pi * w₁.1.im / s) * Complex.I) =
            Complex.exp (↑(Real.pi * w₂.1.im / s) * Complex.I) := by
          apply Complex.ext
          · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]; exact hcos
          · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]; exact hsin
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have hdiff_c : ((w₁.1.im - w₂.1.im : ℝ) : ℂ) = ((2 * s * (k : ℝ) : ℝ) : ℂ) := by
          have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
          push_cast at hk ⊢
          field_simp [hs_c] at hk
          linear_combination hk
        have hdiff : w₁.1.im - w₂.1.im = 2 * s * (k : ℝ) := Complex.ofReal_injective hdiff_c
        have hb1 : -s ≤ w₁.1.im ∧ w₁.1.im ≤ s := abs_le.mp (disk_im_le_sqrt w₁)
        have hb2 : -s ≤ w₂.1.im ∧ w₂.1.im ≤ s := by
          have := disk_im_le_sqrt w₂
          rw [← hx] at this
          exact abs_le.mp this
        have hk_lo : -1 ≤ k := by
          have : (-2 : ℝ) * s ≤ 2 * s * (k : ℝ) := by linarith
          have : (-1 : ℝ) ≤ (k : ℝ) := by nlinarith
          exact_mod_cast this
        have hk_hi : k ≤ 1 := by
          have : 2 * s * (k : ℝ) ≤ 2 * s := by linarith
          have : (k : ℝ) ≤ 1 := by nlinarith
          exact_mod_cast this
        have hpair : ∀ u v : Disk, u.1.re = v.1.re → u.1.im = Real.sqrt (1 - u.1.re ^ 2) →
            v.1.im = -Real.sqrt (1 - v.1.re ^ 2) → SphereTwoRel u v := by
          intro u v huv huim hvim
          have hu_le : |u.1.re| ≤ 1 := by
            have := disk_re_sq_le_one u; nlinarith [sq_abs u.1.re, abs_nonneg u.1.re]
          set t : ℝ := Real.arccos u.1.re / (2 * Real.pi)
          have ht0 : 0 ≤ t := div_nonneg (Real.arccos_nonneg _) (by positivity)
          have ht1 : t ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
            linarith [Real.arccos_le_pi u.1.re]
          have hcos_t : Real.cos (2 * Real.pi * t) = u.1.re := by
            dsimp [t]; rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
              Real.cos_arccos (abs_le.mp hu_le).1 (abs_le.mp hu_le).2]
          have hsin_t : Real.sin (2 * Real.pi * t) = Real.sqrt (1 - u.1.re ^ 2) := by
            dsimp [t]; rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Real.sin_arccos]
          refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im t).1, hcos_t]
            · rw [(bdyPt_re_im t).2, hsin_t, huim]
          · apply Subtype.ext; apply Complex.ext
            · rw [(bdyPt_re_im (1 - t)).1, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
                Real.cos_two_pi_sub, hcos_t, huv]
            · rw [(bdyPt_re_im (1 - t)).2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
                Real.sin_two_pi_sub, hsin_t, hvim, huv]
        have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · have hy1 : w₁.1.im = -s := by push_cast at hdiff; linarith
          have hy2 : w₂.1.im = s := by push_cast at hdiff; linarith
          exact (Relation.EqvGen.rel _ _ (hpair w₂ w₁ hx.symm (hx ▸ hy2) hy1)).symm
        · have hy : w₁.1.im = w₂.1.im := by simp at hdiff; linarith
          rw [Subtype.ext (Complex.ext hx hy)]
          exact Relation.EqvGen.refl _
        · have hy1 : w₁.1.im = s := by push_cast at hdiff; linarith
          have hy2 : w₂.1.im = -s := by push_cast at hdiff; linarith
          exact Relation.EqvGen.rel _ _ (hpair w₁ w₂ hx hy1 (hx ▸ hy2))
    · intro hrel
      induction hrel with
      | rel _ _ h =>
        rcases h with ⟨t, ht, rfl, rfl⟩
        apply Subtype.ext; ext i
        obtain ⟨hre1, him1⟩ := bdyPt_re_im t
        obtain ⟨hre2, him2⟩ := bdyPt_re_im (1 - t)
        have hre_eq : (bdyPt (1 - t) : ℂ).re = (bdyPt t : ℂ).re := by
          rw [hre1, hre2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.cos_two_pi_sub]
        have him_eq : (bdyPt (1 - t) : ℂ).im = -(bdyPt t : ℂ).im := by
          rw [him1, him2, show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.sin_two_pi_sub]
        have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
        have hsqrt : Real.sqrt (1 - (bdyPt t : ℂ).re ^ 2) = (bdyPt t : ℂ).im := by
          rw [hre1, him1, show 1 - Real.cos (2 * Real.pi * t) ^ 2 = Real.sin (2 * Real.pi * t) ^ 2 by
            linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)], Real.sqrt_sq hsin_nn]
        fin_cases i
        · simp [f, f_vec, hre_eq]
        · dsimp [f, f_vec]
          simp only [hre_eq, him_eq, hsqrt]
          by_cases hs0 : (bdyPt t : ℂ).im = 0
          · simp [hs0]
          · simp only [if_neg hs0]
            rw [mul_div_cancel_right₀ _ hs0, mul_neg, neg_div, mul_div_cancel_right₀ _ hs0,
              Real.sin_neg, Real.sin_pi, neg_zero]
        · dsimp [f, f_vec]
          simp only [hre_eq, him_eq, hsqrt]
          by_cases hs0 : (bdyPt t : ℂ).im = 0
          · simp [hs0]
          · simp only [if_neg hs0]
            rw [mul_div_cancel_right₀ _ hs0, mul_neg, neg_div, mul_div_cancel_right₀ _ hs0, Real.cos_neg]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact quotHomeoOfSurj f hf_cont hf_surj hf_ker

/- Standard 2-simplex homeomorphism onto Disk mapping the 3 edges to bdyPt((k + t)/3) -/

abbrev Simplex2 : Type := stdSimplex ℝ (Fin 3)

private noncomputable def simplex2BdyOfMinZero (μ : Fin 3 → ℝ) : Disk :=
  if μ 2 = 0 then bdyPt (μ 1 / 3)
  else if μ 0 = 0 then bdyPt ((1 + μ 2) / 3)
  else bdyPt ((2 + μ 0) / 3)

private lemma simplex2BdyOfMinZero_norm (μ : Fin 3 → ℝ) :
    ‖(simplex2BdyOfMinZero μ : ℂ)‖ = 1 := by
  dsimp [simplex2BdyOfMinZero]; split_ifs <;> exact bdyPt_norm _

private noncomputable def simplex2ToDisk (x : Simplex2) : Disk :=
  let m := min (x.1 0) (min (x.1 1) (x.1 2))
  let r := 1 - 3 * m
  if r = 0 then ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  else
    let μ (i : Fin 3) : ℝ := (x.1 i - m) / r
    ⟨(r : ℂ) * (simplex2BdyOfMinZero μ : ℂ), by
      have hm0 : 0 ≤ m := le_min (x.2.1 0) (le_min (x.2.1 1) (x.2.1 2))
      have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
        have := x.2.2; rwa [Fin.sum_univ_three] at this
      have h3m : 3 * m ≤ 1 := by
        have h0 : m ≤ x.1 0 := min_le_left _ _
        have h1 : m ≤ x.1 1 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : m ≤ x.1 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, simplex2BdyOfMinZero_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith⟩

private lemma simplex2ToDisk_val_of_eq_zero (x : Simplex2)
    (hr : 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) = 0) :
    (simplex2ToDisk x).1 = 0 := by
  dsimp [simplex2ToDisk]; rw [if_pos hr]

private lemma simplex2ToDisk_val_of_ne_zero (x : Simplex2)
    (hr : 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) ≠ 0) :
    (simplex2ToDisk x).1 = ((1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) : ℝ) : ℂ) *
      (simplex2BdyOfMinZero (fun i => (x.1 i - min (x.1 0) (min (x.1 1) (x.1 2))) /
        (1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)))) : ℂ) := by
  dsimp [simplex2ToDisk]; rw [if_neg hr]

private noncomputable def simplex2HomeoDisk : Simplex2 ≃ₜ Disk := by
  have hμ_prop : ∀ x : Simplex2,
      let m := min (x.1 0) (min (x.1 1) (x.1 2))
      let r := 1 - 3 * m
      0 ≤ m ∧ 0 ≤ r ∧ r ≤ 1 := by
    intro x
    have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by have := x.2.2; rwa [Fin.sum_univ_three] at this
    have hm0 : 0 ≤ min (x.1 0) (min (x.1 1) (x.1 2)) := le_min (x.2.1 0) (le_min (x.2.1 1) (x.2.1 2))
    have h0 : min (x.1 0) (min (x.1 1) (x.1 2)) ≤ x.1 0 := min_le_left _ _
    have h1 : min (x.1 0) (min (x.1 1) (x.1 2)) ≤ x.1 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min (x.1 0) (min (x.1 1) (x.1 2)) ≤ x.1 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨hm0, by linarith, by linarith⟩
  have hbdy_agree01 : ∀ μ : Fin 3 → ℝ, μ 0 + μ 1 + μ 2 = 1 → μ 2 = 0 → μ 0 = 0 →
      bdyPt (μ 1 / 3) = bdyPt ((1 + μ 2) / 3) := by
    intro μ hs h2 h0; rw [h2, h0] at hs; rw [h2, show μ 1 = 1 by linarith]; norm_num
  have hbdy_agree02 : ∀ μ : Fin 3 → ℝ, μ 0 + μ 1 + μ 2 = 1 → μ 2 = 0 → μ 1 = 0 →
      bdyPt (μ 1 / 3) = bdyPt ((2 + μ 0) / 3) := by
    intro μ hs h2 h1; rw [h2, h1] at hs; rw [h1, show μ 0 = 1 by linarith]
    have h : (2 + (1 : ℝ)) / 3 = (0 : ℝ) / 3 + 1 := by norm_num
    rw [h, bdyPt_add_one]
  have hbdy_agree12 : ∀ μ : Fin 3 → ℝ, μ 0 + μ 1 + μ 2 = 1 → μ 0 = 0 → μ 1 = 0 →
      bdyPt ((1 + μ 2) / 3) = bdyPt ((2 + μ 0) / 3) := by
    intro μ hs h0 h1; rw [h0, h1] at hs; rw [h0, show μ 2 = 1 by linarith]; norm_num
  have htoDisk_cont : Continuous simplex2ToDisk := by
    have hm_cont : Continuous (fun x : Simplex2 => min (x.1 0) (min (x.1 1) (x.1 2))) :=
      ((continuous_apply 0).comp continuous_subtype_val).min
        (((continuous_apply 1).comp continuous_subtype_val).min
          ((continuous_apply 2).comp continuous_subtype_val))
    have hr_cont : Continuous (fun x : Simplex2 => 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2))) :=
      continuous_const.sub (continuous_const.mul hm_cont)
    rw [continuous_iff_continuousAt]
    intro x0
    set m := min (x0.1 0) (min (x0.1 1) (x0.1 2))
    set r := 1 - 3 * m
    by_cases hr0 : r = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hr_at : ContinuousAt (fun x : Simplex2 => 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2))) x0 :=
        hr_cont.continuousAt
      rw [Metric.continuousAt_iff] at hr_at
      obtain ⟨δ, hδ, hδ_bound⟩ := hr_at ε hε
      refine ⟨δ, hδ, fun μ hμ => ?_⟩
      have hru : 1 - 3 * min (μ.1 0) (min (μ.1 1) (μ.1 2)) < ε := by
        have := hδ_bound hμ
        rw [show 1 - 3 * min (x0.1 0) (min (x0.1 1) (x0.1 2)) = 0 from hr0, Real.dist_eq, sub_zero,
          abs_of_nonneg (hμ_prop μ).2.1] at this
        exact this
      rw [Subtype.dist_eq]
      have h0 : (simplex2ToDisk x0).1 = 0 := simplex2ToDisk_val_of_eq_zero x0 hr0
      rw [h0, dist_zero_right]
      by_cases hru0 : 1 - 3 * min (μ.1 0) (min (μ.1 1) (μ.1 2)) = 0
      · rw [simplex2ToDisk_val_of_eq_zero μ hru0, norm_zero]; exact hε
      · rw [simplex2ToDisk_val_of_ne_zero μ hru0, norm_mul, simplex2BdyOfMinZero_norm, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_prop μ).2.1]
        exact hru
    · let U : Set Simplex2 := {μ | 1 - 3 * min (μ.1 0) (min (μ.1 1) (μ.1 2)) ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage hr_cont
      let μ_fn (i : Fin 3) (x : Simplex2) : ℝ :=
        (x.1 i - min (x.1 0) (min (x.1 1) (x.1 2))) / (1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)))
      have hμ_cont : ∀ i : Fin 3, ContinuousOn (μ_fn i) U := fun i =>
        (((continuous_apply i).comp continuous_subtype_val).sub hm_cont).continuousOn.div
          hr_cont.continuousOn (fun _ hx => hx)
      let S2 : Set Simplex2 := U ∩ {x | μ_fn 2 x = 0}
      let S0 : Set Simplex2 := U ∩ {x | μ_fn 0 x = 0}
      let S1 : Set Simplex2 := U ∩ {x | μ_fn 1 x = 0}
      have hμ_sum : ∀ x ∈ U, μ_fn 0 x + μ_fn 1 x + μ_fn 2 x = 1 := by
        intro x hx
        have hs : x.1 0 + x.1 1 + x.1 2 = 1 := by have := x.2.2; rwa [Fin.sum_univ_three] at this
        dsimp [μ_fn]
        have hx' : 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) ≠ 0 := hx
        rw [← add_div, ← add_div, div_eq_one_iff_eq hx']
        linarith
      have hU_eq : U = S2 ∪ (S0 ∪ S1) := by
        ext x
        simp only [S2, S0, S1, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hx
          rcases min_cases (x.1 0) (min (x.1 1) (x.1 2)) with ⟨h0, _⟩ | ⟨h12, _⟩
          · right; left; exact ⟨hx, by dsimp [μ_fn]; rw [h0, sub_self, zero_div]⟩
          · rcases min_cases (x.1 1) (x.1 2) with ⟨h1, _⟩ | ⟨h2, _⟩
            · right; right; exact ⟨hx, by dsimp [μ_fn]; rw [h12, h1, sub_self, zero_div]⟩
            · left; exact ⟨hx, by dsimp [μ_fn]; rw [h12, h2, sub_self, zero_div]⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hcont_bdy : ContinuousOn (fun x : Simplex2 => simplex2BdyOfMinZero (fun i => μ_fn i x)) U := by
        have hS2_eq : EqOn (fun x : Simplex2 => simplex2BdyOfMinZero (fun i => μ_fn i x))
            (fun x => bdyPt (μ_fn 1 x / 3)) S2 := fun x hx => by
          have h2 : μ_fn 2 x = 0 := hx.2
          dsimp [simplex2BdyOfMinZero]; rw [if_pos h2]
        have hS0_eq : EqOn (fun x : Simplex2 => simplex2BdyOfMinZero (fun i => μ_fn i x))
            (fun x => bdyPt ((1 + μ_fn 2 x) / 3)) S0 := fun x hx => by
          have h0 : μ_fn 0 x = 0 := hx.2
          dsimp [simplex2BdyOfMinZero]
          by_cases h2 : μ_fn 2 x = 0
          · rw [if_pos h2]; exact hbdy_agree01 (fun i => μ_fn i x) (hμ_sum x hx.1) h2 h0
          · rw [if_neg h2, if_pos h0]
        have hS1_eq : EqOn (fun x : Simplex2 => simplex2BdyOfMinZero (fun i => μ_fn i x))
            (fun x => bdyPt ((2 + μ_fn 0 x) / 3)) S1 := fun x hx => by
          have h1 : μ_fn 1 x = 0 := hx.2
          dsimp [simplex2BdyOfMinZero]
          by_cases h2 : μ_fn 2 x = 0
          · rw [if_pos h2]; exact hbdy_agree02 (fun i => μ_fn i x) (hμ_sum x hx.1) h2 h1
          · rw [if_neg h2]
            by_cases h0 : μ_fn 0 x = 0
            · rw [if_pos h0]; exact hbdy_agree12 (fun i => μ_fn i x) (hμ_sum x hx.1) h0 h1
            · rw [if_neg h0]
        have hc2 : ContinuousOn (fun x : Simplex2 => simplex2BdyOfMinZero (fun i => μ_fn i x)) S2 :=
          (bdyPt_continuous.comp_continuousOn ((hμ_cont 1).mono Set.inter_subset_left |>.div_const 3)).congr hS2_eq
        have hc0 : ContinuousOn (fun x : Simplex2 => simplex2BdyOfMinZero (fun i => μ_fn i x)) S0 :=
          (bdyPt_continuous.comp_continuousOn
            ((continuousOn_const.add ((hμ_cont 2).mono Set.inter_subset_left)).div_const 3)).congr hS0_eq
        have hc1 : ContinuousOn (fun x : Simplex2 => simplex2BdyOfMinZero (fun i => μ_fn i x)) S1 :=
          (bdyPt_continuous.comp_continuousOn
            ((continuousOn_const.add ((hμ_cont 0).mono Set.inter_subset_left)).div_const 3)).congr hS1_eq
        have hcl : ∀ i : Fin 3, IsClosed ({x : U | μ_fn i x.1 = 0}) := fun i =>
          isClosed_eq ((hμ_cont i).comp_continuous continuous_subtype_val (fun x => x.2)) continuous_const
        rw [continuousOn_iff_continuous_domRestrict]
        have hcov : (Set.univ : Set U) = {x : U | μ_fn 2 x.1 = 0} ∪ ({x : U | μ_fn 0 x.1 = 0} ∪ {x : U | μ_fn 1 x.1 = 0}) := by
          ext ⟨x, hx⟩
          simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
          rcases (Set.ext_iff.mp hU_eq x).mp hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        rw [← continuousOn_univ, hcov]
        refine ContinuousOn.union_of_isClosed ?_
          (ContinuousOn.union_of_isClosed ?_ ?_ (hcl 0) (hcl 1))
          (hcl 2) ((hcl 0).union (hcl 1))
        · exact hc2.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.2, hx⟩)
        · exact hc0.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.2, hx⟩)
        · exact hc1.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.2, hx⟩)
      have hcont_on : ContinuousOn (fun x : Simplex2 =>
          ((1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) : ℝ) : ℂ) * (simplex2BdyOfMinZero (fun i => μ_fn i x) : ℂ)) U :=
        (Complex.continuous_ofReal.comp hr_cont).continuousOn.mul
          (continuous_subtype_val.comp_continuousOn hcont_bdy)
      have hca : ContinuousAt (fun x : Simplex2 => (simplex2ToDisk x).1) x0 := by
        have hx0U : x0 ∈ U := hr0
        refine (hcont_on.continuousAt (hU_open.mem_nhds hx0U)).congr ?_
        filter_upwards [hU_open.mem_nhds hx0U] with x hx
        exact (simplex2ToDisk_val_of_ne_zero x hx).symm
      rw [ContinuousAt, nhds_induced Subtype.val (simplex2ToDisk x0), Filter.tendsto_comap_iff]
      exact hca
  have htoDisk_bij : Function.Bijective simplex2ToDisk := by
    constructor
    · intro x₁ x₂ heq
      have hval : (simplex2ToDisk x₁).1 = (simplex2ToDisk x₂).1 := congrArg Subtype.val heq
      set m₁ := min (x₁.1 0) (min (x₁.1 1) (x₁.1 2))
      set m₂ := min (x₂.1 0) (min (x₂.1 1) (x₂.1 2))
      set r₁ := 1 - 3 * m₁
      set r₂ := 1 - 3 * m₂
      have hr_norm : ∀ x : Simplex2, ‖(simplex2ToDisk x).1‖ = 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) := by
        intro x
        by_cases h0 : 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) = 0
        · rw [simplex2ToDisk_val_of_eq_zero x h0, norm_zero, h0]
        · rw [simplex2ToDisk_val_of_ne_zero x h0, norm_mul, simplex2BdyOfMinZero_norm, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_prop x).2.1]
      have hr_eq : r₁ = r₂ := by
        have h1 := hr_norm x₁
        have h2 := hr_norm x₂
        dsimp [r₁, r₂, m₁, m₂]
        rw [← h1, ← h2, hval]
      have hm_eq : m₁ = m₂ := by linarith
      by_cases hr0 : r₁ = 0
      · have hm1 : min (x₁.1 0) (min (x₁.1 1) (x₁.1 2)) = 1 / 3 := by dsimp [r₁, m₁] at hr0; linarith
        have hm2 : min (x₂.1 0) (min (x₂.1 1) (x₂.1 2)) = 1 / 3 := by dsimp [r₂, m₂] at hr_eq; dsimp [r₁, m₁] at hr0 hr_eq; linarith
        have hsum1 : x₁.1 0 + x₁.1 1 + x₁.1 2 = 1 := by have := x₁.2.2; rwa [Fin.sum_univ_three] at this
        have hsum2 : x₂.1 0 + x₂.1 1 + x₂.1 2 = 1 := by have := x₂.2.2; rwa [Fin.sum_univ_three] at this
        have hle1_0 : 1 / 3 ≤ x₁.1 0 := by linarith [min_le_left (x₁.1 0) (min (x₁.1 1) (x₁.1 2))]
        have hle1_1 : 1 / 3 ≤ x₁.1 1 := by linarith [(min_le_right (x₁.1 0) (min (x₁.1 1) (x₁.1 2))).trans (min_le_left _ _)]
        have hle1_2 : 1 / 3 ≤ x₁.1 2 := by linarith [(min_le_right (x₁.1 0) (min (x₁.1 1) (x₁.1 2))).trans (min_le_right _ _)]
        have hle2_0 : 1 / 3 ≤ x₂.1 0 := by linarith [min_le_left (x₂.1 0) (min (x₂.1 1) (x₂.1 2))]
        have hle2_1 : 1 / 3 ≤ x₂.1 1 := by linarith [(min_le_right (x₂.1 0) (min (x₂.1 1) (x₂.1 2))).trans (min_le_left _ _)]
        have hle2_2 : 1 / 3 ≤ x₂.1 2 := by linarith [(min_le_right (x₂.1 0) (min (x₂.1 1) (x₂.1 2))).trans (min_le_right _ _)]
        have heq0 : x₁.1 0 = x₂.1 0 := by linarith
        have heq1 : x₁.1 1 = x₂.1 1 := by linarith
        have heq2 : x₁.1 2 = x₂.1 2 := by linarith
        apply Subtype.ext; ext i; fin_cases i
        · exact heq0
        · exact heq1
        · exact heq2
      · have hr2_ne : r₂ ≠ 0 := hr_eq ▸ hr0
        let μ₁ (i : Fin 3) : ℝ := (x₁.1 i - m₁) / r₁
        let μ₂ (i : Fin 3) : ℝ := (x₂.1 i - m₂) / r₂
        have hbdy_eq : simplex2BdyOfMinZero μ₁ = simplex2BdyOfMinZero μ₂ := by
          apply Subtype.ext
          rw [simplex2ToDisk_val_of_ne_zero x₁ hr0, simplex2ToDisk_val_of_ne_zero x₂ hr2_ne] at hval
          change (r₁ : ℂ) * (simplex2BdyOfMinZero μ₁ : ℂ) = (r₂ : ℂ) * (simplex2BdyOfMinZero μ₂ : ℂ) at hval
          rw [← hr_eq] at hval
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0) hval
        have hμ_info : ∀ (x : Simplex2) (hr : 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) ≠ 0),
            let m := min (x.1 0) (min (x.1 1) (x.1 2))
            let μ (i : Fin 3) := (x.1 i - m) / (1 - 3 * m)
            (∀ i, 0 ≤ μ i) ∧ μ 0 + μ 1 + μ 2 = 1 ∧ (μ 0 = 0 ∨ μ 1 = 0 ∨ μ 2 = 0) := by
          intro x hr
          have hrpos : 0 < 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) :=
            lt_of_le_of_ne (hμ_prop x).2.1 (Ne.symm hr)
          have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by have := x.2.2; rwa [Fin.sum_univ_three] at this
          refine ⟨fun i => div_nonneg ?_ hrpos.le, ?_, ?_⟩
          · fin_cases i
            · exact sub_nonneg.mpr (min_le_left _ _)
            · exact sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _))
            · exact sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))
          · dsimp only
            rw [← add_div, ← add_div, div_eq_one_iff_eq hr]
            linarith
          · rcases min_cases (x.1 0) (min (x.1 1) (x.1 2)) with ⟨h0, _⟩ | ⟨h12, _⟩
            · left; dsimp only; rw [h0, sub_self, zero_div]
            · rcases min_cases (x.1 1) (x.1 2) with ⟨h1, _⟩ | ⟨h2, _⟩
              · right; left; dsimp only; rw [h12, h1, sub_self, zero_div]
              · right; right; dsimp only; rw [h12, h2, sub_self, zero_div]
        have hθ_def : ∀ μ : Fin 3 → ℝ, (∀ i, 0 ≤ μ i) → μ 0 + μ 1 + μ 2 = 1 →
            (μ 0 = 0 ∨ μ 1 = 0 ∨ μ 2 = 0) →
            ∃ θ ∈ Set.Ico (0 : ℝ) 1, simplex2BdyOfMinZero μ = bdyPt θ ∧
              ((θ ≤ 1 / 3 ∧ μ 0 = 1 - 3 * θ ∧ μ 1 = 3 * θ ∧ μ 2 = 0) ∨
               (1 / 3 ≤ θ ∧ θ ≤ 2 / 3 ∧ μ 0 = 0 ∧ μ 1 = 2 - 3 * θ ∧ μ 2 = 3 * θ - 1) ∨
               (2 / 3 ≤ θ ∧ μ 0 = 3 * θ - 2 ∧ μ 1 = 0 ∧ μ 2 = 3 - 3 * θ)) := by
          intro μ hnn hsum hzero
          dsimp [simplex2BdyOfMinZero]
          by_cases h2 : μ 2 = 0
          · rw [if_pos h2]
            by_cases h1 : μ 1 = 1
            · refine ⟨1 / 3, by norm_num, by rw [h1], Or.inl ⟨le_rfl, by linarith, by linarith, h2⟩⟩
            · have hlt : μ 1 < 1 := lt_of_le_of_ne (by linarith [hnn 0]) h1
              refine ⟨μ 1 / 3, ⟨by linarith [hnn 1], by linarith⟩, rfl,
                Or.inl ⟨by linarith, by linarith, by ring, h2⟩⟩
          · rw [if_neg h2]
            by_cases h0 : μ 0 = 0
            · rw [if_pos h0]
              have hle : μ 2 ≤ 1 := by linarith [hnn 1]
              refine ⟨(1 + μ 2) / 3, ⟨by linarith [hnn 2], by linarith⟩, rfl,
                Or.inr (Or.inl ⟨by linarith [hnn 2], by linarith, h0, by linarith, by ring⟩)⟩
            · rw [if_neg h0]
              have h1 : μ 1 = 0 := by rcases hzero with h | h | h <;> first | contradiction | exact h
              have hlt : μ 0 < 1 := lt_of_le_of_ne (by linarith [hnn 2]) (fun h => h2 (by linarith))
              refine ⟨(2 + μ 0) / 3, ⟨by linarith [hnn 0], by linarith⟩, rfl,
                Or.inr (Or.inr ⟨by linarith [hnn 0], by ring, h1, by linarith⟩)⟩
        obtain ⟨hnn1, hsum1, hz1⟩ := hμ_info x₁ hr0
        obtain ⟨hnn2, hsum2, hz2⟩ := hμ_info x₂ hr2_ne
        obtain ⟨θ₁, hθ₁_mem, hθ₁_eq, hθ₁_rec⟩ := hθ_def μ₁ hnn1 hsum1 hz1
        obtain ⟨θ₂, hθ₂_mem, hθ₂_eq, hθ₂_rec⟩ := hθ_def μ₂ hnn2 hsum2 hz2
        have hθ_eq : θ₁ = θ₂ := by
          rw [hθ₁_eq, hθ₂_eq] at hbdy_eq
          obtain ⟨k, hk⟩ := (bdyPt_eq_iff θ₁ θ₂).mp hbdy_eq
          have hk0 : k = 0 := by
            have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hθ₁_mem.1, hθ₂_mem.2]
            have hhi : (k : ℝ) < 1 := by linarith [hθ₁_mem.2, hθ₂_mem.1]
            have h1 : (-1 : ℤ) < k := by exact_mod_cast hlo
            have h2 : k < (1 : ℤ) := by exact_mod_cast hhi
            omega
          rw [hk0, Int.cast_zero] at hk; linarith
        subst hθ_eq
        have hμ0 : μ₁ 0 = μ₂ 0 := by
          rcases hθ₁_rec with ⟨h1, a0, a1, a2⟩ | ⟨h1, h2, a0, a1, a2⟩ | ⟨h1, a0, a1, a2⟩ <;>
          rcases hθ₂_rec with ⟨g1, b0, b1, b2⟩ | ⟨g1, g2, b0, b1, b2⟩ | ⟨g1, b0, b1, b2⟩ <;> linarith
        have hμ1 : μ₁ 1 = μ₂ 1 := by
          rcases hθ₁_rec with ⟨h1, a0, a1, a2⟩ | ⟨h1, h2, a0, a1, a2⟩ | ⟨h1, a0, a1, a2⟩ <;>
          rcases hθ₂_rec with ⟨g1, b0, b1, b2⟩ | ⟨g1, g2, b0, b1, b2⟩ | ⟨g1, b0, b1, b2⟩ <;> linarith
        have hμ2 : μ₁ 2 = μ₂ 2 := by
          rcases hθ₁_rec with ⟨h1, a0, a1, a2⟩ | ⟨h1, h2, a0, a1, a2⟩ | ⟨h1, a0, a1, a2⟩ <;>
          rcases hθ₂_rec with ⟨g1, b0, b1, b2⟩ | ⟨g1, g2, b0, b1, b2⟩ | ⟨g1, b0, b1, b2⟩ <;> linarith
        have hμ_eq : ∀ i : Fin 3, μ₁ i = μ₂ i := fun i => by fin_cases i; exact hμ0; exact hμ1; exact hμ2
        apply Subtype.ext; ext i
        have hi := hμ_eq i
        dsimp [μ₁, μ₂] at hi
        rw [← hm_eq, ← hr_eq] at hi
        have hmul := congrArg (· * r₁) hi
        rw [div_mul_cancel₀ _ hr0, div_mul_cancel₀ _ hr0] at hmul
        linarith
    · intro w
      by_cases hw0 : w.1 = 0
      · refine ⟨⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩⟩, ?_⟩
        apply Subtype.ext
        have h13 : 1 - 3 * min (1 / 3 : ℝ) (min (1 / 3) (1 / 3)) = 0 := by norm_num
        rw [simplex2ToDisk_val_of_eq_zero _ h13, hw0]
      · set r := ‖w.1‖
        have hr_pos : 0 < r := norm_pos_iff.mpr hw0
        have hr_le : r ≤ 1 := by simpa [r, dist_zero_right] using Metric.mem_closedBall.mp w.2
        have hu_norm : ‖w.1 / (r : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, div_self hr_pos.ne']
        obtain ⟨t, ht, htc⟩ := exists_bdyPt_of_norm_eq_one hu_norm
        let μ : Fin 3 → ℝ :=
          if t ≤ 1 / 3 then ![1 - 3 * t, 3 * t, 0]
          else if t ≤ 2 / 3 then ![0, 2 - 3 * t, 3 * t - 1]
          else ![3 * t - 2, 0, 3 - 3 * t]
        have hμ_nn : ∀ i : Fin 3, 0 ≤ μ i := fun i => by
          dsimp [μ]
          by_cases h1 : t ≤ 1 / 3
          · rw [if_pos h1]; fin_cases i <;> dsimp <;> linarith [ht.1, ht.2]
          · rw [if_neg h1]
            by_cases h2 : t ≤ 2 / 3
            · rw [if_pos h2]; fin_cases i <;> dsimp <;> linarith [ht.1, ht.2]
            · rw [if_neg h2]; fin_cases i <;> dsimp <;> linarith [ht.1, ht.2]
        have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by
          dsimp [μ]
          by_cases h1 : t ≤ 1 / 3
          · rw [if_pos h1]; dsimp; ring
          · rw [if_neg h1]
            by_cases h2 : t ≤ 2 / 3
            · rw [if_pos h2]; dsimp; ring
            · rw [if_neg h2]; dsimp; ring
        have hμ_min : min (μ 0) (min (μ 1) (μ 2)) = 0 := by
          dsimp [μ]
          by_cases h1 : t ≤ 1 / 3
          · rw [if_pos h1]; dsimp
            exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
              (le_min (by linarith [ht.2]) (le_min (by linarith [ht.1]) le_rfl))
          · rw [if_neg h1]
            by_cases h2 : t ≤ 2 / 3
            · rw [if_pos h2]; dsimp
              exact le_antisymm (min_le_left _ _)
                (le_min le_rfl (le_min (by linarith [h2]) (by linarith [h1])))
            · rw [if_neg h2]; dsimp
              exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
                (le_min (by linarith [h2]) (le_min le_rfl (by linarith [ht.2])))
        have hμ_bdy : simplex2BdyOfMinZero μ = bdyPt t := by
          dsimp [simplex2BdyOfMinZero, μ]
          by_cases h1 : t ≤ 1 / 3
          · simp only [h1, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
              Matrix.tail_cons, Matrix.cons_val_one, eq_self]
            congr 1; ring
          · by_cases h2 : t ≤ 2 / 3
            · have h2pos : 3 * t - 1 ≠ 0 := by linarith
              simp only [h1, h2, ↓reduceIte, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons, Matrix.cons_val_zero, h2pos, eq_self]
              congr 1; ring
            · have h2pos : 3 - 3 * t ≠ 0 := by linarith [ht.2]
              have h0pos : 3 * t - 2 ≠ 0 := by linarith
              simp only [h1, h2, ↓reduceIte, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
                Matrix.cons_val_zero, h2pos, h0pos]
              congr 1; ring
        let m := (1 - r) / 3
        let x_fn (i : Fin 3) : ℝ := m + r * μ i
        have hx_mem : x_fn ∈ stdSimplex ℝ (Fin 3) := by
          refine ⟨fun i => by dsimp [x_fn, m]; nlinarith [hμ_nn i], ?_⟩
          rw [Fin.sum_univ_three]; dsimp [x_fn, m]; nlinarith [hμ_sum]
        have hx_min : min (x_fn 0) (min (x_fn 1) (x_fn 2)) = m := by
          have h1 : min (r * μ 1) (r * μ 2) = r * min (μ 1) (μ 2) := (mul_min_of_nonneg _ _ hr_pos.le).symm
          have h2 : min (r * μ 0) (r * min (μ 1) (μ 2)) = r * min (μ 0) (min (μ 1) (μ 2)) :=
            (mul_min_of_nonneg _ _ hr_pos.le).symm
          dsimp [x_fn]
          rw [min_add_add_left, min_add_add_left, h1, h2, hμ_min, mul_zero, add_zero]
        refine ⟨⟨x_fn, hx_mem⟩, ?_⟩
        apply Subtype.ext
        have h13m : 1 - 3 * m = r := by dsimp [m]; ring
        have hhr : 1 - 3 * min (x_fn 0) (min (x_fn 1) (x_fn 2)) ≠ 0 := by
          rw [hx_min, h13m]; exact hr_pos.ne'
        rw [simplex2ToDisk_val_of_ne_zero ⟨x_fn, hx_mem⟩ hhr]
        have hμ_rec : (fun i : Fin 3 => (x_fn i - min (x_fn 0) (min (x_fn 1) (x_fn 2))) /
            (1 - 3 * min (x_fn 0) (min (x_fn 1) (x_fn 2)))) = μ := by
          ext i; rw [hx_min, h13m]; dsimp [x_fn]; field_simp [hr_pos.ne']; ring
        rw [hμ_rec, hx_min, h13m, hμ_bdy, htc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective simplex2ToDisk htoDisk_bij) htoDisk_cont

private lemma simplex2HomeoDisk_apply (x : Simplex2) :
    simplex2HomeoDisk x = simplex2ToDisk x := rfl

private lemma simplex2ToDisk_of_min_zero (x : Simplex2)
    (hmin : min (x.1 0) (min (x.1 1) (x.1 2)) = 0) :
    simplex2ToDisk x = simplex2BdyOfMinZero x.1 := by
  have hr : 1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)) = 1 := by rw [hmin]; ring
  apply Subtype.ext
  rw [simplex2ToDisk_val_of_ne_zero x (by rw [hr]; exact one_ne_zero)]
  have hμ : (fun i : Fin 3 => (x.1 i - min (x.1 0) (min (x.1 1) (x.1 2))) /
      (1 - 3 * min (x.1 0) (min (x.1 1) (x.1 2)))) = x.1 := by
    ext i; rw [hmin]; ring
  rw [hμ, hr, Complex.ofReal_one, one_mul]

private lemma simplex2HomeoDisk_edge0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    simplex2HomeoDisk ⟨![1 - t, t, 0], ⟨fun i => by fin_cases i <;> simp <;> linarith,
      by rw [Fin.sum_univ_three]; simp⟩⟩ = bdyPt (t / 3) := by
  rw [simplex2HomeoDisk_apply, simplex2ToDisk_of_min_zero]
  · simp [simplex2BdyOfMinZero]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) (le_min (by linarith) (le_min ht0 le_rfl))

private lemma simplex2HomeoDisk_edge1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    simplex2HomeoDisk ⟨![0, 1 - t, t], ⟨fun i => by fin_cases i <;> simp <;> linarith,
      by rw [Fin.sum_univ_three]; simp⟩⟩ = bdyPt ((1 + t) / 3) := by
  rw [simplex2HomeoDisk_apply, simplex2ToDisk_of_min_zero]
  · simp only [simplex2BdyOfMinZero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases ht : t = 0
    · subst ht; norm_num
    · simp [ht]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min (by linarith) ht0))

private lemma simplex2HomeoDisk_edge2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    simplex2HomeoDisk ⟨![t, 0, 1 - t], ⟨fun i => by fin_cases i <;> simp <;> linarith,
      by rw [Fin.sum_univ_three]; simp⟩⟩ = bdyPt ((2 + t) / 3) := by
  rw [simplex2HomeoDisk_apply, simplex2ToDisk_of_min_zero]
  · simp only [simplex2BdyOfMinZero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases h1 : t = 1
    · subst h1
      have : (2 + (1 : ℝ)) / 3 = (0 : ℝ) / 3 + 1 := by norm_num
      rw [if_pos (sub_self 1), this, bdyPt_add_one]
    · have hsub : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      rw [if_neg hsub]
      by_cases ht0' : t = 0
      · subst ht0'; rw [if_pos rfl]; congr 1; ring
      · rw [if_neg ht0']
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) (le_min ht0 (le_min le_rfl (by linarith)))

end DiskSurgery

/- Stage 3B: Polygon words, multi-polygon spaces, and topological surgery moves -/

section PolygonMoves

private lemma pwLinearFun_le {a b u : ℝ} (ha1 : a < 1) (hu0 : 0 ≤ u) (hua : u ≤ a) :
    pwLinearFun a b u = (b / a) * u := by
  rw [pwLinearFun_unit u hu0 (hua.trans_lt ha1), if_pos hua]

private lemma pwLinearFun_ge {a b u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hau : a ≤ u) (hu1 : u ≤ 1) :
    pwLinearFun a b u = b + ((1 - b) / (1 - a)) * (u - a) := by
  by_cases h1 : u = 1
  · subst h1
    rw [pwLinearFun_at_one ha0.le, div_mul_cancel₀ (1 - b) (by linarith)]
    ring
  · have hlt : u < 1 := lt_of_le_of_ne hu1 h1
    rw [pwLinearFun_unit u (ha0.le.trans hau) hlt]
    by_cases hua : u = a
    · subst hua; rw [if_pos le_rfl, div_mul_cancel₀ b ha0.ne']; ring
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne hau (Ne.symm hua)))]

private lemma pwLinearFun_symm_apply {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    pwLinearFun b a (pwLinearFun a b t) = t := by
  set k : ℤ := Int.floor t
  set u : ℝ := t - k
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le t)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  have ht_eq : t = u + k := by dsimp [u]; ring
  rw [ht_eq, periodic_add_int (pwLinearFun_per a b), periodic_add_int (pwLinearFun_per b a)]
  congr 1
  rcases le_total u a with hua | hau
  · rw [pwLinearFun_le ha1 hu0 hua]
    have hlo : 0 ≤ (b / a) * u := mul_nonneg (div_nonneg hb0.le ha0.le) hu0
    have hhi : (b / a) * u ≤ b := by
      calc (b / a) * u ≤ (b / a) * a := mul_le_mul_of_nonneg_left hua (div_nonneg hb0.le ha0.le)
        _ = b := div_mul_cancel₀ b ha0.ne'
    rw [pwLinearFun_le hb1 hlo hhi]
    field_simp [ha0.ne', hb0.ne']
  · rw [pwLinearFun_ge ha0 ha1 hau hu1.le]
    have hlo : b ≤ b + ((1 - b) / (1 - a)) * (u - a) := by
      have : 0 ≤ ((1 - b) / (1 - a)) * (u - a) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hhi : b + ((1 - b) / (1 - a)) * (u - a) ≤ 1 := by
      have : ((1 - b) / (1 - a)) * (u - a) ≤ ((1 - b) / (1 - a)) * (1 - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
      rw [div_mul_cancel₀ (1 - b) (by linarith)] at this
      linarith
    rw [pwLinearFun_ge hb0 hb1 hlo hhi]
    have h1a : 1 - a ≠ 0 := by linarith
    have h1b : 1 - b ≠ 0 := by linarith
    field_simp [h1a, h1b]
    ring

private lemma pwLinearDiskHomeo_symm_bdyPt {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    (pwLinearDiskHomeo ha0 ha1 hb0 hb1).symm (bdyPt t) = bdyPt (pwLinearFun b a t) := by
  apply (pwLinearDiskHomeo ha0 ha1 hb0 hb1).injective
  rw [Homeomorph.apply_symm_apply, pwLinearDiskHomeo_bdyPt, pwLinearFun_symm_apply hb0 hb1 ha0 ha1]

private noncomputable def quotHomeoOfSurjQuot {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace α] [T2Space β] {rα : α → α → Prop} {rβ : β → β → Prop}
    (g : α → β) (hg_cont : Continuous g) (hg_surj : Function.Surjective g)
    (hker : ∀ a₁ a₂, g a₁ = g a₂ → Relation.EqvGen rα a₁ a₂)
    (hfwd : ∀ a₁ a₂, rα a₁ a₂ → Relation.EqvGen rβ (g a₁) (g a₂))
    (hbwd : ∀ b₁ b₂, rβ b₁ b₂ → ∃ a₁ a₂, g a₁ = b₁ ∧ g a₂ = b₂ ∧ Relation.EqvGen rα a₁ a₂) :
    Quot rα ≃ₜ Quot rβ := by
  let e : Quot (fun a₁ a₂ => g a₁ = g a₂) ≃ₜ β :=
    quotHomeoOfSurj g hg_cont hg_surj (fun a₁ a₂ =>
      ⟨fun h => Relation.EqvGen.rel _ _ h, fun h => by
        induction h with
        | rel _ _ h => exact h
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2⟩)
  let q_of_β : β → Quot rα :=
    fun b => Quot.lift (Quot.mk rα) (fun a₁ a₂ h => eqvGen_quot_eq (hker a₁ a₂ h)) (e.symm b)
  have hq_cont : Continuous q_of_β :=
    (continuous_quot_lift _ continuous_quot_mk).comp e.symm.continuous
  have hq_g : ∀ a, q_of_β (g a) = Quot.mk rα a := by
    intro a
    have h1 : e (Quot.mk (fun a₁ a₂ => g a₁ = g a₂) a) = g a := rfl
    dsimp [q_of_β]
    rw [← h1, e.symm_apply_apply]
  have hq_resp : ∀ b₁ b₂, rβ b₁ b₂ → q_of_β b₁ = q_of_β b₂ := by
    intro b₁ b₂ hr
    obtain ⟨a₁, a₂, rfl, rfl, hα⟩ := hbwd b₁ b₂ hr
    rw [hq_g, hq_g]
    exact eqvGen_quot_eq hα
  exact
    { toFun := Quot.lift (fun a => Quot.mk rβ (g a)) (fun a₁ a₂ h => eqvGen_quot_eq (hfwd a₁ a₂ h))
      invFun := Quot.lift q_of_β hq_resp
      left_inv := fun x => by
        induction x using Quot.ind with | _ a =>
        change q_of_β (g a) = Quot.mk rα a
        exact hq_g a
      right_inv := fun y => by
        induction y using Quot.ind with | _ b =>
        obtain ⟨a, rfl⟩ := hg_surj b
        change Quot.lift (fun a => Quot.mk rβ (g a)) _ (q_of_β (g a)) = Quot.mk rβ (g a)
        rw [hq_g]
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hg_cont)
      continuous_invFun := continuous_quot_lift _ hq_cont }

inductive PolyEdge : Type
  | pair (lbl : ℕ) (dir : Bool)
  | free (id : ℕ)
  deriving DecidableEq

private def flipEdge : PolyEdge → PolyEdge
  | .pair l d => .pair l (!d)
  | .free id => .free id

private def revWord (W : List PolyEdge) : List PolyEdge := W.reverse.map flipEdge

private def flipLabelEdge (l₀ : ℕ) : PolyEdge → PolyEdge
  | .pair l d => if l = l₀ then .pair l (!d) else .pair l d
  | .free id => .free id

private def flipLabel (l₀ : ℕ) (W : List PolyEdge) : List PolyEdge := W.map (flipLabelEdge l₀)

private def hasLabel (l : ℕ) : PolyEdge → Bool
  | .pair l' _ => l' == l
  | .free _ => false

private def labelCount (l : ℕ) (W : List PolyEdge) : ℕ := W.countP (hasLabel l)

private def ValidWord (W : List PolyEdge) : Prop :=
  2 ≤ W.length ∧ ∀ l : ℕ, labelCount l W = 0 ∨ labelCount l W = 2

private lemma revWord_length (W : List PolyEdge) : (revWord W).length = W.length := by
  simp [revWord]

private lemma flipEdge_invol (e : PolyEdge) : flipEdge (flipEdge e) = e := by
  cases e <;> simp [flipEdge]

private lemma revWord_invol (W : List PolyEdge) : revWord (revWord W) = W := by
  simp [revWord, List.map_reverse, List.map_map, Function.comp_def, flipEdge_invol]

private lemma revWord_append (U V : List PolyEdge) :
    revWord (U ++ V) = revWord V ++ revWord U := by
  simp [revWord]

private lemma labelCount_eq_zero_iff (l : ℕ) (W : List PolyEdge) :
    labelCount l W = 0 ↔ ∀ (i : Fin W.length) (d : Bool), W[i] ≠ .pair l d := by
  simp only [labelCount, List.countP_eq_zero]
  constructor
  · intro h i d heq
    have hm : W[i] ∈ W := List.getElem_mem i.2
    have := h _ hm
    rw [heq] at this
    simp [hasLabel] at this
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    cases he' : W[i] with
    | pair l' d =>
      simp only [hasLabel, beq_iff_eq]
      intro hl; subst hl
      exact h ⟨i, hi⟩ d he'
    | free _ => simp [hasLabel]

private lemma labelCount_revWord (l : ℕ) (W : List PolyEdge) :
    labelCount l (revWord W) = labelCount l W := by
  simp only [labelCount, revWord, List.countP_map, List.countP_reverse]
  congr 1; funext e; cases e <;> simp [flipEdge, hasLabel]

private lemma labelCount_flipLabel (l l₀ : ℕ) (W : List PolyEdge) :
    labelCount l (flipLabel l₀ W) = labelCount l W := by
  simp only [labelCount, flipLabel, List.countP_map]
  congr 1; funext e; cases e with
  | pair l' d => dsimp [flipLabelEdge, hasLabel]; split_ifs <;> rfl
  | free _ => rfl

private lemma labelCount_append (l : ℕ) (U V : List PolyEdge) :
    labelCount l (U ++ V) = labelCount l U + labelCount l V :=
  List.countP_append

private noncomputable def edgeParam (L k : ℕ) (d : Bool) (x : ℝ) : ℝ :=
  ((k : ℝ) + if d then x else 1 - x) / (L : ℝ)

private lemma edgeParam_mem_Icc {L k : ℕ} (hk : k < L) (d : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    edgeParam L k d x ∈ Set.Icc (0 : ℝ) 1 := by
  have hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hk1 : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hk
  dsimp [edgeParam]
  constructor
  · apply div_nonneg _ hL.le
    cases d <;> simp <;> linarith [hx.1, hx.2, Nat.cast_nonneg (α := ℝ) k]
  · rw [div_le_one hL]
    cases d <;> simp <;> linarith [hx.1, hx.2]

private lemma edgeParam_sub_one_dir (L k : ℕ) (d : Bool) (x : ℝ) :
    edgeParam L k (!d) (1 - x) = edgeParam L k d x := by
  cases d <;> simp [edgeParam]

private def WordRel (W : List PolyEdge) (u v : Disk) : Prop :=
  ∃ (i j : Fin W.length) (l : ℕ) (d₁ d₂ : Bool) (x : ℝ),
    i ≠ j ∧ W[i] = .pair l d₁ ∧ W[j] = .pair l d₂ ∧
    x ∈ Set.Icc (0 : ℝ) 1 ∧
    u = bdyPt (edgeParam W.length i.1 d₁ x) ∧
    v = bdyPt (edgeParam W.length j.1 d₂ x)

abbrev PolySpace (W : List PolyEdge) : Type := Quot (WordRel W)

private def MultiWordRel (Ps : List (List PolyEdge)) (p q : Fin Ps.length × Disk) : Prop :=
  ∃ (a b : Fin Ps.length) (i : Fin Ps[a].length) (j : Fin Ps[b].length)
    (l : ℕ) (d₁ d₂ : Bool) (x : ℝ),
    (a.1 ≠ b.1 ∨ i.1 ≠ j.1) ∧
    Ps[a][i] = .pair l d₁ ∧ Ps[b][j] = .pair l d₂ ∧
    x ∈ Set.Icc (0 : ℝ) 1 ∧
    p = (a, bdyPt (edgeParam Ps[a].length i.1 d₁ x)) ∧
    q = (b, bdyPt (edgeParam Ps[b].length j.1 d₂ x))

abbrev MultiPolySpace (Ps : List (List PolyEdge)) : Type := Quot (MultiWordRel Ps)

private noncomputable def multiPoly_singleton (W : List PolyEdge) :
    MultiPolySpace [W] ≃ₜ PolySpace W := by
  let e : Fin 1 × Disk ≃ₜ Disk :=
    { toFun := fun p => p.2
      invFun := fun w => (0, w)
      left_inv := fun ⟨a, w⟩ => by fin_cases a; rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd
      continuous_invFun := continuous_const.prodMk continuous_id }
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro ⟨a, u⟩ ⟨b, v⟩ ⟨a', b', i, j, l, d₁, d₂, x, hne, hi, hj, hx, hp, hq⟩
    have ha : a = a' := (Prod.mk.inj hp).1
    have hb : b = b' := (Prod.mk.inj hq).1
    have hu : u = bdyPt (edgeParam ([W][a']).length i.1 d₁ x) := (Prod.mk.inj hp).2
    have hv : v = bdyPt (edgeParam ([W][b']).length j.1 d₂ x) := (Prod.mk.inj hq).2
    fin_cases a'; fin_cases b'
    have hij : i ≠ j := by
      intro h; rcases hne with h1 | h2
      · exact h1 rfl
      · exact h2 (congrArg Fin.val h)
    exact Relation.EqvGen.rel _ _ ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, hu, hv⟩
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, hu, hv⟩
    exact Relation.EqvGen.rel _ _ ⟨0, 0, i, j, l, d₁, d₂, x, Or.inr (Fin.val_ne_of_ne hij), hi, hj, hx,
      Prod.ext rfl hu, Prod.ext rfl hv⟩

private lemma list_getElem_congr {α : Type*} (L : List α) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (h₁ : k₁ < L.length) (h₂ : k₂ < L.length) : L[k₁]'h₁ = L[k₂]'h₂ := by
  subst h; rfl

private lemma bdyPt_edgeParam_congr {L₁ L₂ k₁ k₂ : ℕ} {d₁ d₂ : Bool} {x₁ x₂ : ℝ}
    (hL : L₁ = L₂) (hk : k₁ = k₂) (hd : d₁ = d₂) (hx : x₁ = x₂) :
    bdyPt (edgeParam L₁ k₁ d₁ x₁) = bdyPt (edgeParam L₂ k₂ d₂ x₂) := by
  subst hL hk hd hx; rfl

private lemma getElem_of_list_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂)
    (k : ℕ) (hk₁ : k < L₁.length) (hk₂ : k < L₂.length) : L₁[k]'hk₁ = L₂[k]'hk₂ := by
  subst h; rfl

private noncomputable def multiPoly_perm {Ps Qs : List (List PolyEdge)}
    (σ : Fin Ps.length ≃ Fin Qs.length) (hσ : ∀ a, Qs[σ a] = Ps[a]) :
    MultiPolySpace Ps ≃ₜ MultiPolySpace Qs := by
  let e : Fin Ps.length × Disk ≃ₜ Fin Qs.length × Disk :=
    Homeomorph.prodCongr (Equiv.toHomeomorphOfDiscrete σ) (Homeomorph.refl Disk)
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    let i' : Fin Qs[σ a].length := ⟨i.1, (hσ a).symm ▸ i.2⟩
    let j' : Fin Qs[σ b].length := ⟨j.1, (hσ b).symm ▸ j.2⟩
    have hi' : Qs[σ a][i'] = .pair l d₁ :=
      (getElem_of_list_eq (hσ a) i.1 i'.2 i.2).trans hi
    have hj' : Qs[σ b][j'] = .pair l d₂ :=
      (getElem_of_list_eq (hσ b) j.1 j'.2 j.2).trans hj
    have hne' : (σ a).1 ≠ (σ b).1 ∨ i'.1 ≠ j'.1 := by
      rcases hne with h1 | h2
      · left; intro h; exact h1 (congrArg Fin.val (σ.injective (Fin.ext h)))
      · exact Or.inr h2
    have hlenA : Qs[(σ a).1].length = Ps[a.1].length := congrArg List.length (hσ a)
    have hlenB : Qs[(σ b).1].length = Ps[b.1].length := congrArg List.length (hσ b)
    exact Relation.EqvGen.rel _ _ ⟨σ a, σ b, i', j', l, d₁, d₂, x, hne', hi', hj', hx,
      Prod.ext rfl (by change bdyPt (edgeParam Ps[a.1].length i.1 d₁ x) = bdyPt (edgeParam Qs[(σ a).1].length i.1 d₁ x); rw [hlenA]),
      Prod.ext rfl (by change bdyPt (edgeParam Ps[b.1].length j.1 d₂ x) = bdyPt (edgeParam Qs[(σ b).1].length j.1 d₂ x); rw [hlenB])⟩
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    have hinv : ∀ c, Ps[σ.symm c] = Qs[c] := fun c => by simpa using (hσ (σ.symm c)).symm
    let i' : Fin Ps[σ.symm a].length := ⟨i.1, (hinv a).symm ▸ i.2⟩
    let j' : Fin Ps[σ.symm b].length := ⟨j.1, (hinv b).symm ▸ j.2⟩
    have hi' : Ps[σ.symm a][i'] = .pair l d₁ :=
      (getElem_of_list_eq (hinv a) i.1 i'.2 i.2).trans hi
    have hj' : Ps[σ.symm b][j'] = .pair l d₂ :=
      (getElem_of_list_eq (hinv b) j.1 j'.2 j.2).trans hj
    have hne' : (σ.symm a).1 ≠ (σ.symm b).1 ∨ i'.1 ≠ j'.1 := by
      rcases hne with h1 | h2
      · left; intro h; exact h1 (congrArg Fin.val (σ.symm.injective (Fin.ext h)))
      · exact Or.inr h2
    have hlenA : Ps[(σ.symm a).1].length = Qs[a.1].length := congrArg List.length (hinv a)
    have hlenB : Ps[(σ.symm b).1].length = Qs[b.1].length := congrArg List.length (hinv b)
    exact Relation.EqvGen.rel _ _ ⟨σ.symm a, σ.symm b, i', j', l, d₁, d₂, x, hne', hi', hj', hx,
      Prod.ext rfl (by change bdyPt (edgeParam Qs[a.1].length i.1 d₁ x) = bdyPt (edgeParam Ps[(σ.symm a).1].length i.1 d₁ x); rw [hlenA]),
      Prod.ext rfl (by change bdyPt (edgeParam Qs[b.1].length j.1 d₂ x) = bdyPt (edgeParam Ps[(σ.symm b).1].length j.1 d₂ x); rw [hlenB])⟩

private noncomputable def multiPoly_mapHead {W₁ W₂ : List PolyEdge} (rest : List (List PolyEdge))
    (hDisk : Disk ≃ₜ Disk)
    (h12 : ∀ (i : Fin W₁.length) (l : ℕ) (d : Bool) (x : ℝ),
      W₁[i] = .pair l d → x ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (i' : Fin W₂.length) (d' : Bool), W₂[i'] = .pair l d' ∧
        hDisk (bdyPt (edgeParam W₁.length i.1 d x)) = bdyPt (edgeParam W₂.length i'.1 d' x) ∧
        (∀ (j : Fin W₁.length) (d₂ : Bool), W₁[j] = .pair l d₂ → i ≠ j →
          ∃ (j' : Fin W₂.length) (d₂' : Bool), i' ≠ j' ∧ W₂[j'] = .pair l d₂' ∧
            hDisk (bdyPt (edgeParam W₁.length j.1 d₂ x)) = bdyPt (edgeParam W₂.length j'.1 d₂' x)))
    (h21 : ∀ (i : Fin W₂.length) (l : ℕ) (d : Bool) (x : ℝ),
      W₂[i] = .pair l d → x ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (i' : Fin W₁.length) (d' : Bool), W₁[i'] = .pair l d' ∧
        hDisk.symm (bdyPt (edgeParam W₂.length i.1 d x)) = bdyPt (edgeParam W₁.length i'.1 d' x) ∧
        (∀ (j : Fin W₂.length) (d₂ : Bool), W₂[j] = .pair l d₂ → i ≠ j →
          ∃ (j' : Fin W₁.length) (d₂' : Bool), i' ≠ j' ∧ W₁[j'] = .pair l d₂' ∧
            hDisk.symm (bdyPt (edgeParam W₂.length j.1 d₂ x)) = bdyPt (edgeParam W₁.length j'.1 d₂' x))) :
    MultiPolySpace (W₁ :: rest) ≃ₜ MultiPolySpace (W₂ :: rest) := by
  let eFun : Fin (W₁ :: rest).length × Disk → Fin (W₂ :: rest).length × Disk := fun p =>
    (⟨p.1.1, by simpa using p.1.2⟩, if p.1.1 = 0 then hDisk p.2 else p.2)
  let eInv : Fin (W₂ :: rest).length × Disk → Fin (W₁ :: rest).length × Disk := fun p =>
    (⟨p.1.1, by simpa using p.1.2⟩, if p.1.1 = 0 then hDisk.symm p.2 else p.2)
  have he_cont : Continuous eFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun a : Fin (W₁ :: rest).length =>
        (⟨a.1, by simpa using a.2⟩ : Fin (W₂ :: rest).length))).comp continuous_fst
    · rw [continuous_iff_continuousAt]
      intro ⟨a, w⟩
      have hopen : IsOpen ({p : Fin (W₁ :: rest).length × Disk | p.1 = a}) :=
        (isOpen_discrete {a}).preimage continuous_fst
      by_cases ha0 : a.1 = 0
      · refine ((hDisk.continuous.comp continuous_snd).continuousAt).congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 = 0 := by rw [hp]; exact ha0
        simp [hp0]
      · refine continuous_snd.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 ≠ 0 := by rw [hp]; exact ha0
        simp [hp0]
  have hi_cont : Continuous eInv := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun a : Fin (W₂ :: rest).length =>
        (⟨a.1, by simpa using a.2⟩ : Fin (W₁ :: rest).length))).comp continuous_fst
    · rw [continuous_iff_continuousAt]
      intro ⟨a, w⟩
      have hopen : IsOpen ({p : Fin (W₂ :: rest).length × Disk | p.1 = a}) :=
        (isOpen_discrete {a}).preimage continuous_fst
      by_cases ha0 : a.1 = 0
      · refine ((hDisk.symm.continuous.comp continuous_snd).continuousAt).congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 = 0 := by rw [hp]; exact ha0
        simp [hp0]
      · refine continuous_snd.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds rfl] with p hp
        have hp0 : p.1.1 ≠ 0 := by rw [hp]; exact ha0
        simp [hp0]
  let e : Fin (W₁ :: rest).length × Disk ≃ₜ Fin (W₂ :: rest).length × Disk :=
    { toFun := eFun
      invFun := eInv
      left_inv := fun ⟨a, w⟩ => by
        dsimp [eFun, eInv]; split_ifs <;> simp
      right_inv := fun ⟨a, w⟩ => by
        dsimp [eFun, eInv]; split_ifs <;> simp
      continuous_toFun := he_cont
      continuous_invFun := hi_cont }
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        have hij : i ≠ j := by
          intro h; rcases hne with h1 | h2
          · exact h1 rfl
          · exact h2 (congrArg Fin.val h)
        obtain ⟨i', d₁', hi', heq1, hother⟩ := h12 i l d₁ x hi hx
        obtain ⟨j', d₂', hij', hj', heq2⟩ := hother j d₂ hj hij
        exact Relation.EqvGen.rel _ _ ⟨0, 0, i', j', l, d₁', d₂', x,
          Or.inr (Fin.val_ne_of_ne hij'), hi', hj', hx,
          Prod.ext rfl (by simpa [e, eFun] using heq1),
          Prod.ext rfl (by simpa [e, eFun] using heq2)⟩
      | succ b' =>
        obtain ⟨i', d₁', hi', heq1, _⟩ := h12 i l d₁ x hi hx
        exact Relation.EqvGen.rel _ _ ⟨0, b'.succ, i', j, l, d₁', d₂, x,
          Or.inl (Nat.zero_ne_add_one b'.1), hi', hj, hx,
          Prod.ext rfl (by simpa [e, eFun] using heq1),
          Prod.ext rfl (by simp [e, eFun])⟩
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        obtain ⟨j', d₂', hj', heq2, _⟩ := h12 j l d₂ x hj hx
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, 0, i, j', l, d₁, d₂', x,
          Or.inl (Nat.succ_ne_zero a'.1), hi, hj', hx,
          Prod.ext rfl (by simp [e, eFun]),
          Prod.ext rfl (by simpa [e, eFun] using heq2)⟩
      | succ b' =>
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, b'.succ, i, j, l, d₁, d₂, x, hne, hi, hj, hx,
          Prod.ext rfl (by simp [e, eFun]), Prod.ext rfl (by simp [e, eFun])⟩
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero =>
        have hij : i ≠ j := by
          intro h; rcases hne with h1 | h2
          · exact h1 rfl
          · exact h2 (congrArg Fin.val h)
        obtain ⟨i', d₁', hi', heq1, hother⟩ := h21 i l d₁ x hi hx
        obtain ⟨j', d₂', hij', hj', heq2⟩ := hother j d₂ hj hij
        exact Relation.EqvGen.rel _ _ ⟨0, 0, i', j', l, d₁', d₂', x,
          Or.inr (Fin.val_ne_of_ne hij'), hi', hj', hx,
          Prod.ext rfl (by simpa [e, eInv] using heq1),
          Prod.ext rfl (by simpa [e, eInv] using heq2)⟩
      | succ b' =>
        obtain ⟨i', d₁', hi', heq1, _⟩ := h21 i l d₁ x hi hx
        exact Relation.EqvGen.rel _ _ ⟨0, b'.succ, i', j, l, d₁', d₂, x,
          Or.inl (Nat.zero_ne_add_one b'.1), hi', hj, hx,
          Prod.ext rfl (by simpa [e, eInv] using heq1),
          Prod.ext rfl (by simp [e, eInv])⟩
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        obtain ⟨j', d₂', hj', heq2, _⟩ := h21 j l d₂ x hj hx
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, 0, i, j', l, d₁, d₂', x,
          Or.inl (Nat.succ_ne_zero a'.1), hi, hj', hx,
          Prod.ext rfl (by simp [e, eInv]),
          Prod.ext rfl (by simpa [e, eInv] using heq2)⟩
      | succ b' =>
        exact Relation.EqvGen.rel _ _ ⟨a'.succ, b'.succ, i, j, l, d₁, d₂, x, hne, hi, hj, hx,
          Prod.ext rfl (by simp [e, eInv]), Prod.ext rfl (by simp [e, eInv])⟩

private noncomputable def multiPoly_rotHead (e : PolyEdge) (U : List PolyEdge)
    (rest : List (List PolyEdge)) :
    MultiPolySpace ((e :: U) :: rest) ≃ₜ MultiPolySpace ((U ++ [e]) :: rest) := by
  let L : ℕ := U.length + 1
  have hL : (0 : ℝ) < (L : ℝ) := by positivity
  let idxFwd : Fin (e :: U).length → Fin (U ++ [e]).length
    | ⟨0, _⟩ => ⟨U.length, by simp⟩
    | ⟨k + 1, hk⟩ => ⟨k, by simp only [List.length_cons] at hk; simp only [List.length_append, List.length_singleton]; omega⟩
  let idxBwd : Fin (U ++ [e]).length → Fin (e :: U).length := fun ⟨k, hk⟩ =>
    if h : k = U.length then ⟨0, by simp⟩
    else ⟨k + 1, by simp only [List.length_append, List.length_singleton] at hk; simp only [List.length_cons]; omega⟩
  have hfwd_val : ∀ i : Fin (e :: U).length, (idxFwd i).1 = if i.1 = 0 then U.length else i.1 - 1 := by
    rintro ⟨_ | _, _⟩ <;> rfl
  have hbwd_val : ∀ i : Fin (U ++ [e]).length, (idxBwd i).1 = if i.1 = U.length then 0 else i.1 + 1 := by
    rintro ⟨k, hk⟩; dsimp [idxBwd]; split_ifs <;> rfl
  have hfwd_get : ∀ i : Fin (e :: U).length, (U ++ [e])[idxFwd i] = (e :: U)[i] := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change (U ++ [e])[U.length]'(by simp) = e
      simp
    | succ k' =>
      change (U ++ [e])[k']'(by simp only [List.length_cons] at hk; simp; omega) = (e :: U)[k' + 1]'hk
      rw [List.getElem_cons_succ, List.getElem_append_left (by simp at hk; omega)]
  have hbwd_get : ∀ i : Fin (U ++ [e]).length, (e :: U)[idxBwd i] = (U ++ [e])[i] := by
    rintro ⟨k, hk⟩
    by_cases hL' : k = U.length
    · subst hL'
      have hb : idxBwd ⟨U.length, hk⟩ = ⟨0, by simp⟩ := by dsimp [idxBwd]; rw [dif_pos rfl]
      exact (congrArg (fun idx : Fin (e :: U).length => (e :: U)[idx]) hb).trans (by simp)
    · have hkU : k < U.length := by simp only [List.length_append, List.length_singleton] at hk; omega
      have hb : idxBwd ⟨k, hk⟩ = ⟨k + 1, by simp only [List.length_cons]; omega⟩ := by
        dsimp [idxBwd]; rw [dif_neg hL']
      refine (congrArg (fun idx : Fin (e :: U).length => (e :: U)[idx]) hb).trans ?_
      change (e :: U)[k + 1]'(by simp only [List.length_cons]; omega) = (U ++ [e])[k]'hk
      rw [List.getElem_cons_succ, List.getElem_append_left hkU]
  have hfwd_inj : Function.Injective idxFwd := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < U.length + 1 := i₁.2
    have h2 : i₂.1 < U.length + 1 := i₂.2
    have hv := congrArg Fin.val heq
    rw [hfwd_val, hfwd_val] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hbwd_inj : Function.Injective idxBwd := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < U.length + 1 := by simpa using i₁.2
    have h2 : i₂.1 < U.length + 1 := by simpa using i₂.2
    have hv := congrArg Fin.val heq
    rw [hbwd_val, hbwd_val] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hrot_fwd : ∀ (i : Fin (e :: U).length) (d : Bool) (x : ℝ),
      rotDisk (-1 / (L : ℝ)) (bdyPt (edgeParam (e :: U).length i.1 d x)) =
        bdyPt (edgeParam (U ++ [e]).length (idxFwd i).1 d x) := by
    rintro ⟨k, hk⟩ d x
    rw [rotDisk_bdyPt]
    have hlen1 : (e :: U).length = L := rfl
    have hlen2 : (U ++ [e]).length = L := by simp [L]
    cases k with
    | zero =>
      change bdyPt (edgeParam (e :: U).length 0 d x + -1 / (L : ℝ)) =
        bdyPt (edgeParam (U ++ [e]).length U.length d x)
      rw [hlen1, hlen2]
      dsimp [edgeParam]
      have harg : ((0 : ℕ) + if d then x else 1 - x) / (L : ℝ) + -1 / (L : ℝ) =
          (((U.length : ℕ) + if d then x else 1 - x) / (L : ℝ)) + (-1 : ℤ) := by
        have hLu : (L : ℝ) = (U.length : ℝ) + 1 := by simp [L]
        push_cast; field_simp [hL.ne']; linarith
      rw [harg, bdyPt_add_int]
    | succ k' =>
      change bdyPt (edgeParam (e :: U).length (k' + 1) d x + -1 / (L : ℝ)) =
        bdyPt (edgeParam (U ++ [e]).length k' d x)
      rw [hlen1, hlen2]
      dsimp [edgeParam]
      congr 1; push_cast; field_simp [hL.ne']; ring
  have hrot_bwd : ∀ (i : Fin (U ++ [e]).length) (d : Bool) (x : ℝ),
      (rotDisk (-1 / (L : ℝ))).symm (bdyPt (edgeParam (U ++ [e]).length i.1 d x)) =
        bdyPt (edgeParam (e :: U).length (idxBwd i).1 d x) := by
    intro i d x
    apply (rotDisk (-1 / (L : ℝ))).injective
    rw [Homeomorph.apply_symm_apply, hrot_fwd]
    have hinv : idxFwd (idxBwd i) = i := by
      have hi : i.1 < U.length + 1 := by simpa using i.2
      apply Fin.ext
      rw [hfwd_val, hbwd_val]
      by_cases hiU : i.1 = U.length
      · simp [hiU]
      · simp [hiU]
    rw [hinv]
  refine multiPoly_mapHead rest (rotDisk (-1 / (L : ℝ))) ?_ ?_
  · intro i l d x hi _
    exact ⟨idxFwd i, d, by rw [hfwd_get]; exact hi, hrot_fwd i d x, fun j d₂ hj hij =>
      ⟨idxFwd j, d₂, fun h => hij (hfwd_inj h), by rw [hfwd_get]; exact hj, hrot_fwd j d₂ x⟩⟩
  · intro i l d x hi _
    exact ⟨idxBwd i, d, by rw [hbwd_get]; exact hi, hrot_bwd i d x, fun j d₂ hj hij =>
      ⟨idxBwd j, d₂, fun h => hij (hbwd_inj h), by rw [hbwd_get]; exact hj, hrot_bwd j d₂ x⟩⟩

private noncomputable def multiPoly_rotHead_append (U V : List PolyEdge)
    (rest : List (List PolyEdge)) :
    MultiPolySpace ((U ++ V) :: rest) ≃ₜ MultiPolySpace ((V ++ U) :: rest) := by
  induction U generalizing V with
  | nil => rw [List.nil_append, List.append_nil]; exact Homeomorph.refl _
  | cons e U ih =>
    have h1 : (e :: U) ++ V = e :: (U ++ V) := rfl
    have h2 : (U ++ V) ++ [e] = U ++ (V ++ [e]) := List.append_assoc U V [e]
    have h3 : (V ++ [e]) ++ U = V ++ (e :: U) := by simp [List.append_assoc]
    rw [h1]
    have step1 : MultiPolySpace ((e :: (U ++ V)) :: rest) ≃ₜ MultiPolySpace (((U ++ V) ++ [e]) :: rest) :=
      multiPoly_rotHead e (U ++ V) rest
    have step2 : MultiPolySpace (((U ++ V) ++ [e]) :: rest) ≃ₜ MultiPolySpace (((V ++ [e]) ++ U) :: rest) :=
      h2 ▸ ih (V ++ [e])
    have step3 : MultiPolySpace (((V ++ [e]) ++ U) :: rest) ≃ₜ MultiPolySpace ((V ++ (e :: U)) :: rest) :=
      h3 ▸ Homeomorph.refl _
    exact step1.trans (step2.trans step3)

private noncomputable def multiPoly_revHead (W : List PolyEdge) (rest : List (List PolyEdge)) :
    MultiPolySpace (W :: rest) ≃ₜ MultiPolySpace (revWord W :: rest) := by
  let idx (i : Fin W.length) : Fin (revWord W).length :=
    ⟨W.length - 1 - i.1, by have hi : i.1 < W.length := i.2; rw [revWord_length]; omega⟩
  let idx' (i : Fin (revWord W).length) : Fin W.length :=
    ⟨W.length - 1 - i.1, by have hi : i.1 < W.length := (revWord_length W) ▸ i.2; omega⟩
  have hget : ∀ i : Fin W.length, (revWord W)[idx i] = flipEdge W[i] := by
    intro ⟨k, hk⟩
    change (List.map flipEdge W.reverse)[W.length - 1 - k]'(by simp; omega) = flipEdge (W[k]'hk)
    rw [List.getElem_map, List.getElem_reverse]
    congr 2; omega
  have hget' : ∀ i : Fin (revWord W).length, W[idx' i] = flipEdge (revWord W)[i] := by
    intro ⟨k, hk⟩
    have hk' : k < W.length := (revWord_length W) ▸ hk
    have h1 := hget ⟨W.length - 1 - k, by omega⟩
    have hidx : idx ⟨W.length - 1 - k, by omega⟩ = ⟨k, hk⟩ := by ext; dsimp [idx]; omega
    rw [hidx] at h1
    rw [h1, flipEdge_invol]
  have hidx_val : ∀ i : Fin W.length, (idx i).1 = W.length - 1 - i.1 := fun _ => rfl
  have hidx'_val : ∀ i : Fin (revWord W).length, (idx' i).1 = W.length - 1 - i.1 := fun _ => rfl
  have hinj : Function.Injective idx := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < W.length := i₁.2
    have h2 : i₂.1 < W.length := i₂.2
    have hv := congrArg Fin.val heq
    rw [hidx_val, hidx_val] at hv
    exact Fin.ext (by omega)
  have hinj' : Function.Injective idx' := by
    intro i₁ i₂ heq
    have h1 : i₁.1 < W.length := (revWord_length W) ▸ i₁.2
    have h2 : i₂.1 < W.length := (revWord_length W) ▸ i₂.2
    have hv := congrArg Fin.val heq
    rw [hidx'_val, hidx'_val] at hv
    exact Fin.ext (by omega)
  have hconj : ∀ (i : Fin W.length) (d : Bool) (x : ℝ),
      conjDisk (bdyPt (edgeParam W.length i.1 d x)) =
        bdyPt (edgeParam (revWord W).length (idx i).1 (!d) x) := by
    intro ⟨k, hk⟩ d x
    have hL : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [conjDisk_bdyPt]
    dsimp [idx, edgeParam]
    rw [revWord_length]
    have hsub : ((W.length - 1 - k : ℕ) : ℝ) = (W.length : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    have harg : -(((k : ℝ) + if d then x else 1 - x) / (W.length : ℝ)) =
        ((((W.length : ℝ) - 1 - (k : ℝ)) + if !d then x else 1 - x) / (W.length : ℝ)) + (-1 : ℤ) := by
      cases d <;> (simp; field_simp [hL.ne']; ring)
    rw [harg, bdyPt_add_int]
  refine multiPoly_mapHead rest conjDisk ?_ ?_
  · intro i l d x hi _
    refine ⟨idx i, !d, by rw [hget, hi]; rfl, hconj i d x, fun j d₂ hj hij =>
      ⟨idx j, !d₂, fun h => hij (hinj h), by rw [hget, hj]; rfl, hconj j d₂ x⟩⟩
  · intro i l d x hi _
    have hsymm : ∀ (k : Fin (revWord W).length) (dk : Bool),
        conjDisk.symm (bdyPt (edgeParam (revWord W).length k.1 dk x)) =
          bdyPt (edgeParam W.length (idx' k).1 (!dk) x) := by
      intro k dk
      apply conjDisk.injective
      rw [Homeomorph.apply_symm_apply, hconj]
      have hidx : idx (idx' k) = k := by
        rcases k with ⟨m, hm⟩; rw [revWord_length] at hm; ext; dsimp [idx, idx']; omega
      rw [hidx, Bool.not_not]
    refine ⟨idx' i, !d, by rw [hget', hi]; rfl, hsymm i d, fun j d₂ hj hij =>
      ⟨idx' j, !d₂, fun h => hij (hinj' h), by rw [hget', hj]; rfl, hsymm j d₂⟩⟩

private noncomputable def multiPoly_flipLabel (l₀ : ℕ) (Ps : List (List PolyEdge)) :
    MultiPolySpace Ps ≃ₜ MultiPolySpace (Ps.map (flipLabel l₀)) := by
  let e : Fin Ps.length × Disk ≃ₜ Fin (Ps.map (flipLabel l₀)).length × Disk :=
    { toFun := fun p => (⟨p.1.1, by simp⟩, p.2)
      invFun := fun p => (⟨p.1.1, by simpa using p.1.2⟩, p.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      continuous_toFun := ((continuous_of_discreteTopology (f := fun a : Fin Ps.length =>
        (⟨a.1, by simp⟩ : Fin (Ps.map (flipLabel l₀)).length))).comp continuous_fst).prodMk continuous_snd
      continuous_invFun := ((continuous_of_discreteTopology (f := fun a : Fin (Ps.map (flipLabel l₀)).length =>
        (⟨a.1, by simpa using a.2⟩ : Fin Ps.length))).comp continuous_fst).prodMk continuous_snd }
  have he_to : ∀ (a : Fin Ps.length) (w : Disk), e (a, w) = (⟨a.1, by simp⟩, w) := fun _ _ => rfl
  have he_inv : ∀ (a : Fin (Ps.map (flipLabel l₀)).length) (w : Disk),
      e.symm (a, w) = (⟨a.1, by simpa using a.2⟩, w) := fun _ _ => rfl
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    let a' : Fin (Ps.map (flipLabel l₀)).length := ⟨a.1, by simp⟩
    let b' : Fin (Ps.map (flipLabel l₀)).length := ⟨b.1, by simp⟩
    let i' : Fin (Ps.map (flipLabel l₀))[a'].length := ⟨i.1, by simp [a', flipLabel]⟩
    let j' : Fin (Ps.map (flipLabel l₀))[b'].length := ⟨j.1, by simp [b', flipLabel]⟩
    have hlenA : (Ps.map (flipLabel l₀))[a'].length = Ps[a].length := by simp [a', flipLabel]
    have hlenB : (Ps.map (flipLabel l₀))[b'].length = Ps[b].length := by simp [b', flipLabel]
    rw [he_to, he_to]
    by_cases hl : l = l₀
    · subst hl
      have hi' : (Ps.map (flipLabel l))[a'][i'] = .pair l (!d₁) := by
        change ((Ps.map (flipLabel l))[a.1]'(by simp))[i.1]'(by simp [flipLabel]) = .pair l (!d₁)
        simp only [List.getElem_map, flipLabel]
        have hi0 : Ps[a.1][i.1] = .pair l d₁ := hi
        rw [hi0]; simp [flipLabelEdge]
      have hj' : (Ps.map (flipLabel l))[b'][j'] = .pair l (!d₂) := by
        change ((Ps.map (flipLabel l))[b.1]'(by simp))[j.1]'(by simp [flipLabel]) = .pair l (!d₂)
        simp only [List.getElem_map, flipLabel]
        have hj0 : Ps[b.1][j.1] = .pair l d₂ := hj
        rw [hj0]; simp [flipLabelEdge]
      have hp1 : bdyPt (edgeParam Ps[a].length i.1 d₁ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l))[a'].length i'.1 (!d₁) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenA.symm rfl rfl rfl
      have hp2 : bdyPt (edgeParam Ps[b].length j.1 d₂ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l))[b'].length j'.1 (!d₂) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenB.symm rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, !d₁, !d₂, 1 - x, hne, hi', hj',
        ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩
    · have hi' : (Ps.map (flipLabel l₀))[a'][i'] = .pair l d₁ := by
        change ((Ps.map (flipLabel l₀))[a.1]'(by simp))[i.1]'(by simp [flipLabel]) = .pair l d₁
        simp only [List.getElem_map, flipLabel]
        have hi0 : Ps[a.1][i.1] = .pair l d₁ := hi
        rw [hi0]; simp [flipLabelEdge, hl]
      have hj' : (Ps.map (flipLabel l₀))[b'][j'] = .pair l d₂ := by
        change ((Ps.map (flipLabel l₀))[b.1]'(by simp))[j.1]'(by simp [flipLabel]) = .pair l d₂
        simp only [List.getElem_map, flipLabel]
        have hj0 : Ps[b.1][j.1] = .pair l d₂ := hj
        rw [hj0]; simp [flipLabelEdge, hl]
      have hp1 : bdyPt (edgeParam Ps[a].length i.1 d₁ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l₀))[a'].length i'.1 d₁ x) :=
        bdyPt_edgeParam_congr hlenA.symm rfl rfl rfl
      have hp2 : bdyPt (edgeParam Ps[b].length j.1 d₂ x) =
          bdyPt (edgeParam (Ps.map (flipLabel l₀))[b'].length j'.1 d₂ x) :=
        bdyPt_edgeParam_congr hlenB.symm rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne, hi', hj', hx,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩
  · rintro p q ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
    let a' : Fin Ps.length := ⟨a.1, by simpa using a.2⟩
    let b' : Fin Ps.length := ⟨b.1, by simpa using b.2⟩
    let i' : Fin Ps[a'].length := ⟨i.1, by have := i.2; simp [flipLabel] at this; exact this⟩
    let j' : Fin Ps[b'].length := ⟨j.1, by have := j.2; simp [flipLabel] at this; exact this⟩
    have hlenA : (Ps.map (flipLabel l₀))[a].length = Ps[a'].length := by simp [a', flipLabel]
    have hlenB : (Ps.map (flipLabel l₀))[b].length = Ps[b'].length := by simp [b', flipLabel]
    rw [he_inv, he_inv]
    have hrec : ∀ (c : Fin (Ps.map (flipLabel l₀)).length) (k : Fin (Ps.map (flipLabel l₀))[c].length)
        (d : Bool), (Ps.map (flipLabel l₀))[c][k] = .pair l d →
        (Ps[c.1]'(by simpa using c.2))[k.1]'(by have := k.2; simp [flipLabel] at this; exact this) =
          .pair l (if l = l₀ then !d else d) := by
      intro c k d hk
      change ((Ps.map (flipLabel l₀))[c.1]'c.2)[k.1]'k.2 = .pair l d at hk
      simp only [List.getElem_map, flipLabel] at hk
      cases hval : (Ps[c.1]'(by simpa using c.2))[k.1]'(by have := k.2; simp [flipLabel] at this; exact this) with
      | free _ => simp [hval, flipLabelEdge] at hk
      | pair l' d' =>
        simp only [hval, flipLabelEdge] at hk
        split_ifs at hk with hll
        · obtain ⟨rfl, rfl⟩ := PolyEdge.pair.inj hk
          simp [hll]
        · obtain ⟨rfl, rfl⟩ := PolyEdge.pair.inj hk
          simp [hll]
    have hi0 := hrec a i d₁ hi
    have hj0 := hrec b j d₂ hj
    by_cases hl : l = l₀
    · subst hl
      simp only [↓reduceIte] at hi0 hj0
      have hp1 : bdyPt (edgeParam (Ps.map (flipLabel l))[a].length i.1 d₁ x) =
          bdyPt (edgeParam Ps[a'].length i'.1 (!d₁) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenA rfl rfl rfl
      have hp2 : bdyPt (edgeParam (Ps.map (flipLabel l))[b].length j.1 d₂ x) =
          bdyPt (edgeParam Ps[b'].length j'.1 (!d₂) (1 - x)) := by
        rw [edgeParam_sub_one_dir]; exact bdyPt_edgeParam_congr hlenB rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, !d₁, !d₂, 1 - x, hne, hi0, hj0,
        ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩
    · simp only [if_neg hl] at hi0 hj0
      have hp1 : bdyPt (edgeParam (Ps.map (flipLabel l₀))[a].length i.1 d₁ x) =
          bdyPt (edgeParam Ps[a'].length i'.1 d₁ x) :=
        bdyPt_edgeParam_congr hlenA rfl rfl rfl
      have hp2 : bdyPt (edgeParam (Ps.map (flipLabel l₀))[b].length j.1 d₂ x) =
          bdyPt (edgeParam Ps[b'].length j'.1 d₂ x) :=
        bdyPt_edgeParam_congr hlenB rfl rfl rfl
      exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne, hi0, hj0, hx,
        congrArg (Prod.mk a') hp1, congrArg (Prod.mk b') hp2⟩

/- Unified multi-polygon merge along a shared fresh edge c -/

private noncomputable def mergePhi0 (m : ℕ) (hm : 1 ≤ m) : Disk ≃ₜ Disk :=
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  pwLinearDiskHomeo (div_pos hm_pos hm1_pos) ((div_lt_one hm1_pos).mpr (by linarith))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

private noncomputable def mergePhi1 (n : ℕ) (hn : 1 ≤ n) : Disk ≃ₜ Disk :=
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  pwLinearDiskHomeo (div_pos zero_lt_one hn1_pos) ((div_lt_one hn1_pos).mpr (by linarith))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

private noncomputable def mergePsi (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : Disk ≃ₜ Disk :=
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by linarith
  pwLinearDiskHomeo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (div_pos hm_pos hmn_pos) ((div_lt_one hmn_pos).mpr (by linarith))

private noncomputable def mergeMap {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length) :
    Fin ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest).length × Disk →
      Fin ((U ++ V) :: rest).length × Disk := fun p =>
  match h : p.1.1 with
  | 0 => (0, mergePsi U.length V.length hU hV (upperHalfHomeo (mergePhi0 U.length hU p.2)).1)
  | 1 => (0, mergePsi U.length V.length hU hV (lowerHalfHomeo (mergePhi1 V.length hV p.2)).1)
  | k + 2 => (⟨k + 1, by have := p.1.2; rw [h] at this; simp at this ⊢; omega⟩, p.2)

private lemma mergeMap_cont {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length) :
    Continuous (mergeMap rest c hU hV) := by
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let Qs := (U ++ V) :: rest
  rw [continuous_iff_continuousAt]
  intro ⟨a, w⟩
  have hopen : IsOpen ({p : Fin Ps.length × Disk | p.1 = a}) :=
    (isOpen_discrete {a}).preimage continuous_fst
  rcases a with ⟨ka, hka⟩
  match ka with
  | 0 =>
    refine ((continuous_const : Continuous (fun _ : Fin Ps.length × Disk => (0 : Fin Qs.length))).prodMk
      ((mergePsi U.length V.length hU hV).continuous.comp (continuous_subtype_val.comp
        (upperHalfHomeo.continuous.comp ((mergePhi0 U.length hU).continuous.comp continuous_snd))))).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with p hp
    have hp0 : p.1.1 = 0 := congrArg Fin.val hp
    dsimp [mergeMap]; split
    · rfl
    · omega
    · omega
  | 1 =>
    refine ((continuous_const : Continuous (fun _ : Fin Ps.length × Disk => (0 : Fin Qs.length))).prodMk
      ((mergePsi U.length V.length hU hV).continuous.comp (continuous_subtype_val.comp
        (lowerHalfHomeo.continuous.comp ((mergePhi1 V.length hV).continuous.comp continuous_snd))))).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with p hp
    have hp1 : p.1.1 = 1 := congrArg Fin.val hp
    dsimp [mergeMap]; split
    · omega
    · rfl
    · omega
  | k + 2 =>
    let idx : Fin Qs.length := ⟨k + 1, by simp [Qs] at hka ⊢; omega⟩
    refine ((continuous_const : Continuous (fun _ : Fin Ps.length × Disk => idx)).prodMk
      continuous_snd).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with p hp
    have hpk : p.1.1 = k + 2 := congrArg Fin.val hp
    dsimp [mergeMap]; split
    · omega
    · omega
    · next k' hk' =>
      have : k' = k := by omega
      subst this; rfl

private lemma mergeMap_surj {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length) :
    Function.Surjective (mergeMap rest c hU hV) := by
  let φ₀ := mergePhi0 U.length hU
  let φ₁ := mergePhi1 V.length hV
  let ψ := mergePsi U.length V.length hU hV
  rintro ⟨⟨kb, hkb⟩, w⟩
  match kb with
  | 0 =>
    let z : Disk := ψ.symm w
    rcases le_total 0 z.1.im with him | him
    · refine ⟨(⟨0, by simp⟩, φ₀.symm (upperHalfHomeo.symm ⟨z, him⟩)), ?_⟩
      refine Prod.ext rfl ?_
      change ψ (upperHalfHomeo (φ₀ (φ₀.symm (upperHalfHomeo.symm ⟨z, him⟩)))).1 = w
      rw [φ₀.apply_symm_apply, upperHalfHomeo.apply_symm_apply]
      exact ψ.apply_symm_apply w
    · refine ⟨(⟨1, by simp⟩, φ₁.symm (lowerHalfHomeo.symm ⟨z, him⟩)), ?_⟩
      refine Prod.ext rfl ?_
      change ψ (lowerHalfHomeo (φ₁ (φ₁.symm (lowerHalfHomeo.symm ⟨z, him⟩)))).1 = w
      rw [φ₁.apply_symm_apply, lowerHalfHomeo.apply_symm_apply]
      exact ψ.apply_symm_apply w
  | k + 1 =>
    refine ⟨(⟨k + 2, by simp at hkb ⊢; omega⟩, w), rfl⟩

private lemma mergeMap_U {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (k : ℕ) (hk : k < U.length) (d : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mergeMap rest c hU hV (⟨0, by simp⟩, bdyPt (edgeParam (U.length + 1) k d x)) =
      (0, bdyPt (edgeParam (U.length + V.length) k d x)) := by
  let m := U.length
  let n := V.length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hU
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by linarith
  have ha1_0 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  dsimp [mergeMap, mergePhi0, mergePsi]
  congr 1
  rw [pwLinearDiskHomeo_bdyPt]
  set y : ℝ := if d then x else 1 - x
  have hy0 : 0 ≤ y := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hy1 : y ≤ 1 := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hky_le : (k : ℝ) + y ≤ (m : ℝ) := by
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
    linarith
  have ht_lo : 0 ≤ ((k : ℝ) + y) / ((m : ℝ) + 1) := div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) hm1_pos.le
  have ht_hi : ((k : ℝ) + y) / ((m : ℝ) + 1) ≤ (m : ℝ) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right hky_le hm1_pos.le
  have hpw0 : pwLinearFun ((m : ℝ) / ((m : ℝ) + 1)) (1 / 2) (((k : ℝ) + y) / ((m : ℝ) + 1)) =
      ((k : ℝ) + y) / (2 * (m : ℝ)) := by
    rw [pwLinearFun_le ha1_0 ht_lo ht_hi]
    field_simp [hm_pos.ne', hm1_pos.ne']
  have harg_eq : edgeParam (m + 1) k d x = ((k : ℝ) + y) / ((m : ℝ) + 1) := by
    dsimp [edgeParam, y]; push_cast; rfl
  rw [harg_eq, hpw0]
  have hs0 : 0 ≤ ((k : ℝ) + y) / (2 * (m : ℝ)) :=
    div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) (mul_pos two_pos hm_pos).le
  have hs1 : ((k : ℝ) + y) / (2 * (m : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos hm_pos) (by positivity : (0 : ℝ) < 2)]; linarith
  rw [upperHalfHomeo_upper hs0 hs1, pwLinearDiskHomeo_bdyPt, pwLinearFun_le hh1 hs0 hs1]
  congr 1; dsimp [edgeParam]; push_cast; field_simp [hm_pos.ne', hmn_pos.ne']; ring

private lemma mergeMap_V {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (j : ℕ) (hj : j < V.length) (d : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mergeMap rest c hU hV (⟨1, by simp⟩, bdyPt (edgeParam (V.length + 1) (j + 1) d x)) =
      (0, bdyPt (edgeParam (U.length + V.length) (U.length + j) d x)) := by
  let m := U.length
  let n := V.length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hU
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by linarith
  have ha0_1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn1_pos
  have ha1_1 : 1 / ((n : ℝ) + 1) < 1 := (div_lt_one hn1_pos).mpr (by linarith)
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  change (0, mergePsi m n hU hV (lowerHalfHomeo (mergePhi1 n hV (bdyPt (edgeParam (n + 1) (j + 1) d x)))).1) =
    (0, bdyPt (edgeParam (m + n) (m + j) d x))
  congr 1
  dsimp only [mergePhi1, mergePsi]
  rw [pwLinearDiskHomeo_bdyPt]
  set y : ℝ := if d then x else 1 - x
  have hy0 : 0 ≤ y := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hy1 : y ≤ 1 := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
  have hjy_le : (j : ℝ) + y ≤ (n : ℝ) := by
    have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
    linarith
  have harg_eq : edgeParam (n + 1) (j + 1) d x = ((j : ℝ) + 1 + y) / ((n : ℝ) + 1) := by
    dsimp [edgeParam, y]; push_cast; ring
  have ht_lo : 1 / ((n : ℝ) + 1) ≤ ((j : ℝ) + 1 + y) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hn1_pos.le
  have ht_hi : ((j : ℝ) + 1 + y) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
  have hpw1 : pwLinearFun (1 / ((n : ℝ) + 1)) (1 / 2) (((j : ℝ) + 1 + y) / ((n : ℝ) + 1)) =
      1 / 2 + ((j : ℝ) + y) / (2 * (n : ℝ)) := by
    rw [pwLinearFun_ge ha0_1 ha1_1 ht_lo ht_hi]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  rw [harg_eq, hpw1]
  have hs0 : 1 / 2 ≤ 1 / 2 + ((j : ℝ) + y) / (2 * (n : ℝ)) := by
    have : 0 ≤ ((j : ℝ) + y) / (2 * (n : ℝ)) := div_nonneg (add_nonneg (Nat.cast_nonneg j) hy0) (mul_pos two_pos hn_pos).le
    linarith
  have hs1 : 1 / 2 + ((j : ℝ) + y) / (2 * (n : ℝ)) ≤ 1 := by
    have : ((j : ℝ) + y) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos two_pos hn_pos) (by positivity : (0 : ℝ) < 2)]; linarith
    linarith
  rw [lowerHalfHomeo_lower hs0 hs1, pwLinearDiskHomeo_bdyPt, pwLinearFun_ge hh0 hh1 hs0 hs1]
  congr 1; dsimp [edgeParam]; push_cast; field_simp [hn_pos.ne', hmn_pos.ne']; ring

private lemma mergeMap_seam {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (mergePhi0 m hm).symm (bdyPt (1 - t)) = bdyPt (edgeParam (m + 1) m false (2 * t)) ∧
    (mergePhi1 n hn).symm (bdyPt t) = bdyPt (edgeParam (n + 1) 0 true (2 * t)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  constructor
  · dsimp [mergePhi0]
    rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_ge hh0 hh1 (by linarith [ht.2]) (by linarith [ht.1])]
    congr 1; dsimp [edgeParam]; push_cast; field_simp [hm1_pos.ne']; ring
  · dsimp [mergePhi1]
    rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_le hh1 ht.1 ht.2]
    congr 1; dsimp [edgeParam]; simp only [Nat.cast_zero, zero_add]; push_cast; field_simp [hn1_pos.ne']

private lemma mergeMap_ker {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (p q : Fin ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest).length × Disk)
    (heq : mergeMap rest c hU hV p = mergeMap rest c hU hV q) :
    Relation.EqvGen (MultiWordRel ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest)) p q := by
  let m := U.length
  let n := V.length
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let φ₀ := mergePhi0 m hU
  let φ₁ := mergePhi1 n hV
  let ψ := mergePsi m n hU hV
  have hker_pair : ∀ (w₁ w₂ : Disk),
      (upperHalfHomeo (φ₀ w₁)).1 = (lowerHalfHomeo (φ₁ w₂)).1 →
      Relation.EqvGen (MultiWordRel Ps) (⟨0, by simp [Ps]⟩, w₁) (⟨1, by simp [Ps]⟩, w₂) := by
    intro w₁ w₂ heq0
    have hmk : Quot.mk GlueTwoRel (Sum.inl (φ₀ w₁)) = Quot.mk GlueTwoRel (Sum.inr (φ₁ w₂)) :=
      glueTwoDisksHomeo.injective heq0
    have hrel : Relation.EqvGen GlueTwoRel (Sum.inl (φ₀ w₁)) (Sum.inr (φ₁ w₂)) := Quot.eq.mp hmk
    let a0 : Fin Ps.length := ⟨0, by simp [Ps]⟩
    let a1 : Fin Ps.length := ⟨1, by simp [Ps]⟩
    have hstep : ∀ u v : Disk ⊕ Disk, Relation.EqvGen GlueTwoRel u v →
        Relation.EqvGen (MultiWordRel Ps)
          (Sum.elim (fun z => (a0, φ₀.symm z)) (fun z => (a1, φ₁.symm z)) u)
          (Sum.elim (fun z => (a0, φ₀.symm z)) (fun z => (a1, φ₁.symm z)) v) := by
      intro u v h
      induction h with
      | rel _ _ hr =>
        rcases hr with ⟨t, ht, rfl, rfl⟩
        obtain ⟨hs0, hs1⟩ := mergeMap_seam hU hV ht
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        rw [show φ₀.symm (bdyPt (1 - t)) = bdyPt (edgeParam (m + 1) m false (2 * t)) from hs0,
          show φ₁.symm (bdyPt t) = bdyPt (edgeParam (n + 1) 0 true (2 * t)) from hs1]
        have hlen0 : Ps[a0].length = m + 1 := by simp [Ps, a0, m]
        have hlen1 : Ps[a1].length = n + 1 := by simp [Ps, a1, n]
        let im : Fin Ps[a0].length := ⟨m, by rw [hlen0]; omega⟩
        let i0 : Fin Ps[a1].length := ⟨0, by rw [hlen1]; omega⟩
        have him : Ps[a0][im] = .pair c false := by change (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = _; simp [m]
        have hi0 : Ps[a1][i0] = .pair c true := rfl
        have hp0 : bdyPt (edgeParam (m + 1) m false (2 * t)) =
            bdyPt (edgeParam Ps[a0].length im.1 false (2 * t)) :=
          bdyPt_edgeParam_congr hlen0.symm rfl rfl rfl
        have hp1 : bdyPt (edgeParam (n + 1) 0 true (2 * t)) =
            bdyPt (edgeParam Ps[a1].length i0.1 true (2 * t)) :=
          bdyPt_edgeParam_congr hlen1.symm rfl rfl rfl
        exact Relation.EqvGen.rel _ _ ⟨a0, a1, im, i0, c, false, true, 2 * t,
          Or.inl Nat.zero_ne_one, him, hi0,
          ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          congrArg (Prod.mk a0) hp0, congrArg (Prod.mk a1) hp1⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hres := hstep _ _ hrel
    simpa [a0, a1] using hres
  rcases p with ⟨⟨ka, hka⟩, w₁⟩
  rcases q with ⟨⟨kb, hkb⟩, w₂⟩
  rcases ka with _ | _ | k₁ <;> rcases kb with _ | _ | k₂
  · dsimp [mergeMap] at heq
    have hw : φ₀ w₁ = φ₀ w₂ := upperHalfHomeo.injective (Subtype.ext (ψ.injective (Prod.mk.inj heq).2))
    rw [φ₀.injective hw]; exact Relation.EqvGen.refl _
  · dsimp [mergeMap] at heq
    exact hker_pair w₁ w₂ (ψ.injective (Prod.mk.inj heq).2)
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq
    exact (hker_pair w₂ w₁ (ψ.injective (Prod.mk.inj heq).2).symm).symm
  · dsimp [mergeMap] at heq
    have hw : φ₁ w₁ = φ₁ w₂ := lowerHalfHomeo.injective (Subtype.ext (ψ.injective (Prod.mk.inj heq).2))
    rw [φ₁.injective hw]; exact Relation.EqvGen.refl _
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; simp only [Fin.val_zero] at h0; omega
  · dsimp [mergeMap] at heq
    have hk : k₁ = k₂ := by have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega
    have hw : w₁ = w₂ := (Prod.mk.inj heq).2
    subst hk hw; exact Relation.EqvGen.refl _

private lemma mergeMap_fwd {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (hcU : labelCount c U = 0) (hcV : labelCount c V = 0)
    (hcR : ∀ W ∈ rest, labelCount c W = 0)
    (p q : Fin ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest).length × Disk)
    (hr : MultiWordRel ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest) p q) :
    Relation.EqvGen (MultiWordRel ((U ++ V) :: rest))
      (mergeMap rest c hU hV p) (mergeMap rest c hU hV q) := by
  let m := U.length
  let n := V.length
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let Qs := (U ++ V) :: rest
  let g := mergeMap rest c hU hV
  change Relation.EqvGen (MultiWordRel Qs) (g p) (g q)
  rcases hr with ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
  by_cases hlc : l = c
  · rw [hlc] at hi hj
    have hi_c : a.1 = 0 ∧ i.1 = m ∨ a.1 = 1 ∧ i.1 = 0 := by
      rcases a with ⟨ka, hka⟩
      match ka with
      | 0 =>
        left; refine ⟨rfl, ?_⟩
        have hi2 : i.1 < (U ++ [PolyEdge.pair c false]).length := i.2
        have hi' : (U ++ [PolyEdge.pair c false])[i.1]'hi2 = .pair c d₁ := hi
        by_contra him
        have hlt : i.1 < m := by rw [List.length_append, List.length_singleton] at hi2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi2) him
        rw [List.getElem_append_left hlt] at hi'
        exact (labelCount_eq_zero_iff c U).mp hcU ⟨i.1, hlt⟩ d₁ hi'
      | 1 =>
        right; refine ⟨rfl, ?_⟩
        have hi2 : i.1 < (PolyEdge.pair c true :: V).length := i.2
        have hi' : (PolyEdge.pair c true :: V)[i.1]'hi2 = .pair c d₁ := hi
        cases hk' : i.1 with
        | zero => rfl
        | succ r =>
          have hr' : r < V.length := by rw [hk', List.length_cons] at hi2; omega
          simp only [hk', List.getElem_cons_succ] at hi'
          exact ((labelCount_eq_zero_iff c V).mp hcV ⟨r, hr'⟩ d₁ hi').elim
      | k + 2 =>
        have hkR : k < rest.length := by simp only [List.length_cons] at hka; omega
        have hmem : rest[k]'hkR ∈ rest := List.getElem_mem hkR
        have hi2 : i.1 < (rest[k]'hkR).length := i.2
        have hi' : (rest[k]'hkR)[i.1]'hi2 = .pair c d₁ := hi
        exact ((labelCount_eq_zero_iff c (rest[k]'hkR)).mp (hcR _ hmem) ⟨i.1, hi2⟩ d₁ hi').elim
    have hj_c : b.1 = 0 ∧ j.1 = m ∨ b.1 = 1 ∧ j.1 = 0 := by
      rcases b with ⟨kb, hkb⟩
      match kb with
      | 0 =>
        left; refine ⟨rfl, ?_⟩
        have hj2 : j.1 < (U ++ [PolyEdge.pair c false]).length := j.2
        have hj' : (U ++ [PolyEdge.pair c false])[j.1]'hj2 = .pair c d₂ := hj
        by_contra hjm
        have hlt : j.1 < m := by rw [List.length_append, List.length_singleton] at hj2; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj2) hjm
        rw [List.getElem_append_left hlt] at hj'
        exact (labelCount_eq_zero_iff c U).mp hcU ⟨j.1, hlt⟩ d₂ hj'
      | 1 =>
        right; refine ⟨rfl, ?_⟩
        have hj2 : j.1 < (PolyEdge.pair c true :: V).length := j.2
        have hj' : (PolyEdge.pair c true :: V)[j.1]'hj2 = .pair c d₂ := hj
        cases hk' : j.1 with
        | zero => rfl
        | succ r =>
          have hr' : r < V.length := by rw [hk', List.length_cons] at hj2; omega
          simp only [hk', List.getElem_cons_succ] at hj'
          exact ((labelCount_eq_zero_iff c V).mp hcV ⟨r, hr'⟩ d₂ hj').elim
      | k + 2 =>
        have hkR : k < rest.length := by simp only [List.length_cons] at hkb; omega
        have hmem : rest[k]'hkR ∈ rest := List.getElem_mem hkR
        have hj2 : j.1 < (rest[k]'hkR).length := j.2
        have hj' : (rest[k]'hkR)[j.1]'hj2 = .pair c d₂ := hj
        exact ((labelCount_eq_zero_iff c (rest[k]'hkR)).mp (hcR _ hmem) ⟨j.1, hj2⟩ d₂ hj').elim
    let a0 : Fin Ps.length := ⟨0, by simp [Ps]⟩
    let a1 : Fin Ps.length := ⟨1, by simp [Ps]⟩
    have hg_seam : g (a0, bdyPt (edgeParam (m + 1) m false x)) =
        g (a1, bdyPt (edgeParam (n + 1) 0 true x)) := by
      have ht : x / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨hs0, hs1⟩ := mergeMap_seam hU hV ht
      have hx2 : 2 * (x / 2) = x := by ring
      rw [hx2] at hs0 hs1
      dsimp only [g, mergeMap, a0, a1]
      congr 1; congr 1
      rw [← hs0, ← hs1, (mergePhi0 m hU).apply_symm_apply, (mergePhi1 n hV).apply_symm_apply]
      apply Subtype.ext
      rw [upperHalfHomeo_lower (by linarith [ht.2]) (by linarith [ht.1]),
        lowerHalfHomeo_upper ht.1 ht.2]
      congr 1
      rw [show 2 * Real.pi * (1 - x / 2) = 2 * Real.pi - 2 * Real.pi * (x / 2) by ring, Real.cos_two_pi_sub]
    rcases hi_c with ⟨ha0, him⟩ | ⟨ha1, hi0⟩ <;> rcases hj_c with ⟨hb0, hjm⟩ | ⟨hb1, hj0⟩
    · exfalso; rcases hne with h | h <;> omega
    · have ha' : a = a0 := Fin.ext ha0
      have hb' : b = a1 := Fin.ext hb1
      have hPsA : Ps[a.1]'a.2 = U ++ [PolyEdge.pair c false] :=
        list_getElem_congr Ps ha0 a.2 (by simp [Ps])
      have hPsB : Ps[b.1]'b.2 = PolyEdge.pair c true :: V :=
        list_getElem_congr Ps hb1 b.2 (by simp [Ps])
      have hlenA : Ps[a.1].length = m + 1 := (congrArg List.length hPsA).trans (by simp [m])
      have hlenB : Ps[b.1].length = n + 1 := (congrArg List.length hPsB).trans (by simp [n])
      have hd1 : d₁ = false := by
        have hi2 : i.1 < (U ++ [PolyEdge.pair c false]).length := by
          have hi_lt : i.1 < Ps[a.1].length := i.2; rw [hlenA] at hi_lt; simp; omega
        have hi_eq : (U ++ [PolyEdge.pair c false])[i.1]'hi2 = .pair c d₁ :=
          (getElem_of_list_eq hPsA.symm i.1 hi2 i.2).trans hi
        have h1 : (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = .pair c d₁ :=
          (list_getElem_congr (U ++ [PolyEdge.pair c false]) him hi2 (by simp [m])).symm.trans hi_eq
        rw [List.getElem_append_right le_rfl] at h1
        simp only [Nat.sub_self, List.getElem_singleton, PolyEdge.pair.injEq] at h1
        exact h1.2.symm
      have hd2 : d₂ = true := by
        have hj2 : j.1 < (PolyEdge.pair c true :: V).length := by
          have hj_lt : j.1 < Ps[b.1].length := j.2; rw [hlenB] at hj_lt; simp; omega
        have hj_eq : (PolyEdge.pair c true :: V)[j.1]'hj2 = .pair c d₂ :=
          (getElem_of_list_eq hPsB.symm j.1 hj2 j.2).trans hj
        have h2 : (PolyEdge.pair c true :: V)[0]'(by simp) = .pair c d₂ :=
          (list_getElem_congr (PolyEdge.pair c true :: V) hj0 hj2 (by simp)).symm.trans hj_eq
        simp only [List.getElem_cons_zero, PolyEdge.pair.injEq] at h2
        exact h2.2.symm
      have hpA : (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)) =
          (a0, bdyPt (edgeParam (m + 1) m false x)) :=
        Prod.ext ha' (bdyPt_edgeParam_congr hlenA him hd1 rfl)
      have hpB : (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)) =
          (a1, bdyPt (edgeParam (n + 1) 0 true x)) :=
        Prod.ext hb' (bdyPt_edgeParam_congr hlenB hj0 hd2 rfl)
      change Relation.EqvGen (MultiWordRel Qs)
        (g (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)))
        (g (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)))
      rw [hpA, hpB, hg_seam]
      exact Relation.EqvGen.refl _
    · have ha' : a = a1 := Fin.ext ha1
      have hb' : b = a0 := Fin.ext hb0
      have hPsA : Ps[a.1]'a.2 = PolyEdge.pair c true :: V :=
        list_getElem_congr Ps ha1 a.2 (by simp [Ps])
      have hPsB : Ps[b.1]'b.2 = U ++ [PolyEdge.pair c false] :=
        list_getElem_congr Ps hb0 b.2 (by simp [Ps])
      have hlenA : Ps[a.1].length = n + 1 := (congrArg List.length hPsA).trans (by simp [n])
      have hlenB : Ps[b.1].length = m + 1 := (congrArg List.length hPsB).trans (by simp [m])
      have hd1 : d₁ = true := by
        have hi2 : i.1 < (PolyEdge.pair c true :: V).length := by
          have hi_lt : i.1 < Ps[a.1].length := i.2; rw [hlenA] at hi_lt; simp; omega
        have hi_eq : (PolyEdge.pair c true :: V)[i.1]'hi2 = .pair c d₁ :=
          (getElem_of_list_eq hPsA.symm i.1 hi2 i.2).trans hi
        have h1 : (PolyEdge.pair c true :: V)[0]'(by simp) = .pair c d₁ :=
          (list_getElem_congr (PolyEdge.pair c true :: V) hi0 hi2 (by simp)).symm.trans hi_eq
        simp only [List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
        exact h1.2.symm
      have hd2 : d₂ = false := by
        have hj2 : j.1 < (U ++ [PolyEdge.pair c false]).length := by
          have hj_lt : j.1 < Ps[b.1].length := j.2; rw [hlenB] at hj_lt; simp; omega
        have hj_eq : (U ++ [PolyEdge.pair c false])[j.1]'hj2 = .pair c d₂ :=
          (getElem_of_list_eq hPsB.symm j.1 hj2 j.2).trans hj
        have h2 : (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = .pair c d₂ :=
          (list_getElem_congr (U ++ [PolyEdge.pair c false]) hjm hj2 (by simp [m])).symm.trans hj_eq
        rw [List.getElem_append_right le_rfl] at h2
        simp only [Nat.sub_self, List.getElem_singleton, PolyEdge.pair.injEq] at h2
        exact h2.2.symm
      have hpA : (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)) =
          (a1, bdyPt (edgeParam (n + 1) 0 true x)) :=
        Prod.ext ha' (bdyPt_edgeParam_congr hlenA hi0 hd1 rfl)
      have hpB : (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)) =
          (a0, bdyPt (edgeParam (m + 1) m false x)) :=
        Prod.ext hb' (bdyPt_edgeParam_congr hlenB hjm hd2 rfl)
      change Relation.EqvGen (MultiWordRel Qs)
        (g (a, bdyPt (edgeParam Ps[a.1].length i.1 d₁ x)))
        (g (b, bdyPt (edgeParam Ps[b.1].length j.1 d₂ x)))
      rw [hpA, hpB, ← hg_seam]
      exact Relation.EqvGen.refl _
    · exfalso; rcases hne with h | h <;> omega
  · have hmap : ∀ (a₀ : Fin Ps.length) (k₀ : Fin Ps[a₀].length) (d₀ : Bool),
        Ps[a₀][k₀] = .pair l d₀ →
        ∃ (a' : Fin Qs.length) (k' : Fin Qs[a'].length),
          Qs[a'][k'] = .pair l d₀ ∧
          g (a₀, bdyPt (edgeParam Ps[a₀].length k₀.1 d₀ x)) =
            (a', bdyPt (edgeParam Qs[a'].length k'.1 d₀ x)) ∧
          ((a₀.1 = 0 → a'.1 = 0 ∧ k'.1 = k₀.1 ∧ k₀.1 < m) ∧
           (a₀.1 = 1 → a'.1 = 0 ∧ k'.1 = m + (k₀.1 - 1) ∧ 1 ≤ k₀.1) ∧
           (2 ≤ a₀.1 → a'.1 = a₀.1 - 1 ∧ k'.1 = k₀.1)) := by
      intro a₀ k₀ d₀ hk₀
      rcases a₀ with ⟨ka, hka⟩
      match ka with
      | 0 =>
        have hlt : k₀.1 < m := by
          have hklen : k₀.1 < m + 1 := by simpa [Ps, m] using k₀.2
          by_contra hge
          have hkm : k₀.1 = m := by omega
          have h1 : (U ++ [PolyEdge.pair c false])[m]'(by simp [m]) = .pair l d₀ :=
            (list_getElem_congr (U ++ [PolyEdge.pair c false]) hkm k₀.2 (by simp [m])).symm.trans hk₀
          rw [List.getElem_append_right le_rfl] at h1
          simp only [Nat.sub_self, List.getElem_singleton, PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
        have hget : (U ++ V)[k₀.1]'(by simp; omega) = .pair l d₀ := by
          have h0 : (U ++ [PolyEdge.pair c false])[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          rw [List.getElem_append_left hlt] at h0
          rw [List.getElem_append_left hlt]; exact h0
        refine ⟨⟨0, by simp [Qs]⟩, ⟨k₀.1, by simp [Qs]; omega⟩, hget, ?_,
          ⟨fun _ => ⟨rfl, rfl, hlt⟩, fun h => by simp at h, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨0, hka⟩ : Fin Ps.length)]).length = m + 1 := by
          change (U ++ [PolyEdge.pair c false]).length = m + 1; simp [m]
        have hlen2 : (Qs[(⟨0, by simp [Qs]⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        rw [bdyPt_edgeParam_congr hlen1 rfl rfl rfl, bdyPt_edgeParam_congr hlen2 rfl rfl rfl]
        exact mergeMap_U rest c hU hV k₀.1 hlt d₀ x hx
      | 1 =>
        have hpos : 1 ≤ k₀.1 := by
          by_contra h0
          have hk0 : k₀.1 = 0 := by omega
          have h1 : (PolyEdge.pair c true :: V)[0]'(by simp) = .pair l d₀ :=
            (list_getElem_congr (PolyEdge.pair c true :: V) hk0 k₀.2 (by simp)).symm.trans hk₀
          simp only [List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
        have hlt : k₀.1 - 1 < n := by have := k₀.2; simp [Ps] at this; omega
        have hget : (U ++ V)[m + (k₀.1 - 1)]'(by simp [m]; omega) = .pair l d₀ := by
          have h0 : (PolyEdge.pair c true :: V)[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          have hkeq : k₀.1 = (k₀.1 - 1) + 1 := by omega
          have h1 : (PolyEdge.pair c true :: V)[(k₀.1 - 1) + 1]'(by simp; omega) = .pair l d₀ :=
            (list_getElem_congr (PolyEdge.pair c true :: V) hkeq k₀.2 (by simp; omega)).symm.trans h0
          rw [List.getElem_cons_succ] at h1
          rw [List.getElem_append_right (by omega)]
          simpa [m] using h1
        refine ⟨⟨0, by simp [Qs]⟩, ⟨m + (k₀.1 - 1), by simp [Qs, m]; omega⟩, hget, ?_,
          ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, hpos⟩, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨1, hka⟩ : Fin Ps.length)]).length = n + 1 := by
          change (PolyEdge.pair c true :: V).length = n + 1; simp [n]
        have hlen2 : (Qs[(⟨0, by simp [Qs]⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        have hkeq : k₀.1 = (k₀.1 - 1) + 1 := by omega
        rw [bdyPt_edgeParam_congr hlen1 hkeq rfl rfl, bdyPt_edgeParam_congr hlen2 rfl rfl rfl]
        exact mergeMap_V rest c hU hV (k₀.1 - 1) hlt d₀ x hx
      | k + 2 =>
        refine ⟨⟨k + 1, by simp [Ps, Qs] at hka ⊢; omega⟩, ⟨k₀.1, k₀.2⟩,
          hk₀, rfl, ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩⟩
    obtain ⟨a', i', hi', hga, ha_info⟩ := hmap a i d₁ hi
    obtain ⟨b', j', hj', hgb, hb_info⟩ := hmap b j d₂ hj
    have hne' : a'.1 ≠ b'.1 ∨ i'.1 ≠ j'.1 := by
      rcases Nat.lt_or_ge a.1 2 with ha2 | ha2 <;> rcases Nat.lt_or_ge b.1 2 with hb2 | hb2
      · have ha_cases : a.1 = 0 ∨ a.1 = 1 := by omega
        have hb_cases : b.1 = 0 ∨ b.1 = 1 := by omega
        rcases ha_cases with ha0 | ha1 <;> rcases hb_cases with hb0 | hb1
        · obtain ⟨_, hi1, _⟩ := ha_info.1 ha0
          obtain ⟨_, hj1, _⟩ := hb_info.1 hb0
          right; rcases hne with h | h <;> omega
        · obtain ⟨_, hi1, him⟩ := ha_info.1 ha0
          obtain ⟨_, hj1, _⟩ := hb_info.2.1 hb1
          right; omega
        · obtain ⟨_, hi1, _⟩ := ha_info.2.1 ha1
          obtain ⟨_, hj1, hjm⟩ := hb_info.1 hb0
          right; omega
        · obtain ⟨_, hi1, hi_ge⟩ := ha_info.2.1 ha1
          obtain ⟨_, hj1, hj_ge⟩ := hb_info.2.1 hb1
          right; rcases hne with h | h <;> omega
      · have ha_0 : a'.1 = 0 := by
          rcases (show a.1 = 0 ∨ a.1 = 1 by omega) with h | h
          · exact (ha_info.1 h).1
          · exact (ha_info.2.1 h).1
        have hb_pos : b'.1 = b.1 - 1 := (hb_info.2.2 hb2).1
        left; omega
      · have hb_0 : b'.1 = 0 := by
          rcases (show b.1 = 0 ∨ b.1 = 1 by omega) with h | h
          · exact (hb_info.1 h).1
          · exact (hb_info.2.1 h).1
        have ha_pos : a'.1 = a.1 - 1 := (ha_info.2.2 ha2).1
        left; omega
      · obtain ⟨ha1, hi1⟩ := ha_info.2.2 ha2
        obtain ⟨hb1, hj1⟩ := hb_info.2.2 hb2
        rcases hne with h | h
        · left; omega
        · right; omega
    exact Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne', hi', hj', hx, hga, hgb⟩

private lemma mergeMap_bwd {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (p q : Fin ((U ++ V) :: rest).length × Disk)
    (hr : MultiWordRel ((U ++ V) :: rest) p q) :
    ∃ a b, mergeMap rest c hU hV a = p ∧ mergeMap rest c hU hV b = q ∧
      Relation.EqvGen (MultiWordRel ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest)) a b := by
  let m := U.length
  let n := V.length
  let Ps := (U ++ [PolyEdge.pair c false]) :: (PolyEdge.pair c true :: V) :: rest
  let Qs := (U ++ V) :: rest
  let g := mergeMap rest c hU hV
  rcases hr with ⟨a, b, i, j, l, d₁, d₂, x, hne, hi, hj, hx, rfl, rfl⟩
  have hpre : ∀ (a₀ : Fin Qs.length) (k₀ : Fin Qs[a₀].length) (d₀ : Bool),
      Qs[a₀][k₀] = .pair l d₀ →
      ∃ (a' : Fin Ps.length) (k' : Fin Ps[a'].length),
        Ps[a'][k'] = .pair l d₀ ∧
        g (a', bdyPt (edgeParam Ps[a'].length k'.1 d₀ x)) =
          (a₀, bdyPt (edgeParam Qs[a₀].length k₀.1 d₀ x)) ∧
        ((a₀.1 = 0 ∧ k₀.1 < m → a'.1 = 0 ∧ k'.1 = k₀.1) ∧
         (a₀.1 = 0 ∧ m ≤ k₀.1 → a'.1 = 1 ∧ k'.1 = k₀.1 - m + 1) ∧
         (1 ≤ a₀.1 → a'.1 = a₀.1 + 1 ∧ k'.1 = k₀.1)) := by
    intro a₀ k₀ d₀ hk₀
    rcases a₀ with ⟨ka, hka⟩
    match ka with
    | 0 =>
      by_cases hlt : k₀.1 < m
      · have hget : (U ++ [PolyEdge.pair c false])[k₀.1]'(by simp; omega) = .pair l d₀ := by
          have h0 : (U ++ V)[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          rw [List.getElem_append_left hlt] at h0
          rw [List.getElem_append_left hlt]; exact h0
        refine ⟨⟨0, by simp [Ps]⟩, ⟨k₀.1, by simp [Ps]; omega⟩, hget, ?_,
          ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨0, by simp [Ps]⟩ : Fin Ps.length)]).length = m + 1 := by
          change (U ++ [PolyEdge.pair c false]).length = m + 1; simp [m]
        have hlen2 : (Qs[(⟨0, hka⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        rw [bdyPt_edgeParam_congr hlen1 rfl rfl rfl, bdyPt_edgeParam_congr hlen2 rfl rfl rfl]
        exact mergeMap_U rest c hU hV k₀.1 hlt d₀ x hx
      · have hge : m ≤ k₀.1 := by omega
        have hjn : k₀.1 - m < n := by have := k₀.2; simp [Qs] at this; omega
        have hget : (PolyEdge.pair c true :: V)[k₀.1 - m + 1]'(by simp; omega) = .pair l d₀ := by
          have h0 : (U ++ V)[k₀.1]'k₀.2 = .pair l d₀ := hk₀
          rw [List.getElem_append_right hge] at h0
          simpa [m] using h0
        refine ⟨⟨1, by simp [Ps]⟩, ⟨k₀.1 - m + 1, by simp [Ps]; omega⟩, hget, ?_,
          ⟨fun h => by omega, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩⟩
        have hlen1 : (Ps[(⟨1, by simp [Ps]⟩ : Fin Ps.length)]).length = n + 1 := by
          change (PolyEdge.pair c true :: V).length = n + 1; simp [n]
        have hlen2 : (Qs[(⟨0, hka⟩ : Fin Qs.length)]).length = m + n := by
          change (U ++ V).length = m + n; simp [m, n]
        have hmk : m + (k₀.1 - m) = k₀.1 := by omega
        rw [bdyPt_edgeParam_congr hlen1 rfl rfl rfl, bdyPt_edgeParam_congr hlen2 hmk.symm rfl rfl]
        exact mergeMap_V rest c hU hV (k₀.1 - m) hjn d₀ x hx
    | k + 1 =>
      refine ⟨⟨k + 2, by simp [Ps, Qs] at hka ⊢; omega⟩, ⟨k₀.1, k₀.2⟩,
        hk₀, rfl, ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩⟩
  obtain ⟨a', i', hi', hga, ha_info⟩ := hpre a i d₁ hi
  obtain ⟨b', j', hj', hgb, hb_info⟩ := hpre b j d₂ hj
  have hne' : a'.1 ≠ b'.1 ∨ i'.1 ≠ j'.1 := by
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · by_cases him : i.1 < m <;> by_cases hjm : j.1 < m
      · obtain ⟨_, hi1⟩ := ha_info.1 ⟨ha0, him⟩
        obtain ⟨_, hj1⟩ := hb_info.1 ⟨hb0, hjm⟩
        right; rcases hne with h | h <;> omega
      · obtain ⟨ha1, _⟩ := ha_info.1 ⟨ha0, him⟩
        obtain ⟨hb1, _⟩ := hb_info.2.1 ⟨hb0, by omega⟩
        left; omega
      · obtain ⟨ha1, _⟩ := ha_info.2.1 ⟨ha0, by omega⟩
        obtain ⟨hb1, _⟩ := hb_info.1 ⟨hb0, hjm⟩
        left; omega
      · obtain ⟨_, hi1⟩ := ha_info.2.1 ⟨ha0, by omega⟩
        obtain ⟨_, hj1⟩ := hb_info.2.1 ⟨hb0, by omega⟩
        right; rcases hne with h | h <;> omega
    · have hb_ge : 2 ≤ b'.1 := by obtain ⟨hb1, _⟩ := hb_info.2.2 (by omega); omega
      have ha_lt : a'.1 < 2 := by
        by_cases him : i.1 < m
        · obtain ⟨ha1, _⟩ := ha_info.1 ⟨ha0, him⟩; omega
        · obtain ⟨ha1, _⟩ := ha_info.2.1 ⟨ha0, by omega⟩; omega
      left; omega
    · have ha_ge : 2 ≤ a'.1 := by obtain ⟨ha1, _⟩ := ha_info.2.2 (by omega); omega
      have hb_lt : b'.1 < 2 := by
        by_cases hjm : j.1 < m
        · obtain ⟨hb1, _⟩ := hb_info.1 ⟨hb0, hjm⟩; omega
        · obtain ⟨hb1, _⟩ := hb_info.2.1 ⟨hb0, by omega⟩; omega
      left; omega
    · obtain ⟨ha1, hi1⟩ := ha_info.2.2 (by omega)
      obtain ⟨hb1, hj1⟩ := hb_info.2.2 (by omega)
      rcases hne with h | h
      · left; omega
      · right; omega
  exact ⟨(a', bdyPt (edgeParam Ps[a'].length i'.1 d₁ x)),
    (b', bdyPt (edgeParam Ps[b'].length j'.1 d₂ x)),
    hga, hgb, Relation.EqvGen.rel _ _ ⟨a', b', i', j', l, d₁, d₂, x, hne', hi', hj', hx, rfl, rfl⟩⟩

private noncomputable def multiPoly_merge {U V : List PolyEdge} (rest : List (List PolyEdge))
    (c : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (hcU : labelCount c U = 0) (hcV : labelCount c V = 0)
    (hcR : ∀ W ∈ rest, labelCount c W = 0) :
    MultiPolySpace ((U ++ [.pair c false]) :: (.pair c true :: V) :: rest) ≃ₜ
      MultiPolySpace ((U ++ V) :: rest) :=
  quotHomeoOfSurjQuot (mergeMap rest c hU hV)
    (mergeMap_cont rest c hU hV) (mergeMap_surj rest c hU hV)
    (mergeMap_ker rest c hU hV) (mergeMap_fwd rest c hU hV hcU hcV hcR)
    (mergeMap_bwd rest c hU hV)

/- Single-polygon surgery moves derived from MultiPolySpace and DiskSurgery -/

private noncomputable def polyRotate (U V : List PolyEdge) :
    PolySpace (U ++ V) ≃ₜ PolySpace (V ++ U) :=
  (multiPoly_singleton _).symm.trans
    ((multiPoly_rotHead_append U V []).trans (multiPoly_singleton _))

private noncomputable def polyRev (W : List PolyEdge) :
    PolySpace W ≃ₜ PolySpace (revWord W) :=
  (multiPoly_singleton _).symm.trans
    ((multiPoly_revHead W []).trans (multiPoly_singleton _))

private noncomputable def polyFlipLabel (l₀ : ℕ) (W : List PolyEdge) :
    PolySpace W ≃ₜ PolySpace (flipLabel l₀ W) :=
  (multiPoly_singleton _).symm.trans
    ((multiPoly_flipLabel l₀ [W]).trans (multiPoly_singleton _))

private noncomputable def polyMergeFree (a b : ℕ) (U : List PolyEdge) (hU : 1 ≤ U.length) :
    PolySpace (.free a :: .free b :: U) ≃ₜ PolySpace (.free a :: U) := by
  let L : ℕ := U.length + 2
  let L' : ℕ := U.length + 1
  have hL : (0 : ℝ) < (L : ℝ) := by positivity
  have hL' : (0 : ℝ) < (L' : ℝ) := by positivity
  have ha0 : (0 : ℝ) < 2 / (L : ℝ) := div_pos (by norm_num) hL
  have ha1 : 2 / (L : ℝ) < 1 := (div_lt_one hL).mpr (by
    have h3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 3 ≤ L by omega)
    linarith)
  have hb0 : (0 : ℝ) < 1 / (L' : ℝ) := div_pos zero_lt_one hL'
  have hb1 : 1 / (L' : ℝ) < 1 := (div_lt_one hL').mpr (by
    have h2 : (2 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast (show 2 ≤ L' by omega)
    linarith)
  let e : Disk ≃ₜ Disk := pwLinearDiskHomeo ha0 ha1 hb0 hb1
  have he_U : ∀ (k : ℕ) (hk : k < U.length) (d : Bool) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      e (bdyPt (edgeParam L (k + 2) d x)) = bdyPt (edgeParam L' (k + 1) d x) := by
    intro k hk d x hx
    dsimp [e]; rw [pwLinearDiskHomeo_bdyPt]
    set y : ℝ := if d then x else 1 - x
    have hy0 : 0 ≤ y := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
    have hy1 : y ≤ 1 := by dsimp [y]; cases d <;> simp <;> linarith [hx.1, hx.2]
    have hky : (k : ℝ) + y ≤ (U.length : ℝ) := by
      have : (k : ℝ) + 1 ≤ (U.length : ℝ) := by exact_mod_cast hk
      linarith
    have harg : edgeParam L (k + 2) d x = ((k : ℝ) + 2 + y) / (L : ℝ) := by simp [edgeParam, y]
    have hlo : 2 / (L : ℝ) ≤ ((k : ℝ) + 2 + y) / (L : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hL.le
    have hhi : ((k : ℝ) + 2 + y) / (L : ℝ) ≤ 1 := (div_le_one hL).mpr (by
      have hLu : (L : ℝ) = (U.length : ℝ) + 2 := by simp [L]
      linarith)
    rw [harg, pwLinearFun_ge ha0 ha1 hlo hhi]
    congr 1; dsimp [edgeParam]
    have hLu : (L : ℝ) = (U.length : ℝ) + 2 := by simp [L]
    have hL'u : (L' : ℝ) = (U.length : ℝ) + 1 := by simp [L']
    have hUpos : (0 : ℝ) < (U.length : ℝ) := by exact_mod_cast hU
    push_cast
    rw [hLu, hL'u]
    field_simp [hUpos.ne', (show (U.length : ℝ) + 2 ≠ 0 by linarith), (show (U.length : ℝ) + 1 ≠ 0 by linarith)]
    ring
  refine quotHomeoOfHomeo e ?_ ?_
  · rintro u v ⟨⟨_ | _ | ki, hki⟩, ⟨_ | _ | kj, hkj⟩, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hj
    · simp at hj
    · have hkiU : ki < U.length := by simp at hki; omega
      have hkjU : kj < U.length := by simp at hkj; omega
      let i' : Fin (.free a :: U).length := ⟨ki + 1, by simp; omega⟩
      let j' : Fin (.free a :: U).length := ⟨kj + 1, by simp; omega⟩
      have hi' : (.free a :: U)[i'] = .pair l d₁ := hi
      have hj' : (.free a :: U)[j'] = .pair l d₂ := hj
      have hij' : i' ≠ j' := by
        intro h; apply hij; apply Fin.ext
        have hv : ki + 1 = kj + 1 := congrArg Fin.val h
        dsimp only; omega
      exact Relation.EqvGen.rel _ _ ⟨i', j', l, d₁, d₂, x, hij', hi', hj', hx,
        he_U ki hkiU d₁ x hx, he_U kj hkjU d₂ x hx⟩
  · rintro u v ⟨⟨_ | ki, hki⟩, ⟨_ | kj, hkj⟩, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    · simp at hi
    · simp at hi
    · simp at hj
    · have hkiU : ki < U.length := by simp at hki; omega
      have hkjU : kj < U.length := by simp at hkj; omega
      let i' : Fin (.free a :: .free b :: U).length := ⟨ki + 2, by simp; omega⟩
      let j' : Fin (.free a :: .free b :: U).length := ⟨kj + 2, by simp; omega⟩
      have hi' : (.free a :: .free b :: U)[i'] = .pair l d₁ := hi
      have hj' : (.free a :: .free b :: U)[j'] = .pair l d₂ := hj
      have hij' : i' ≠ j' := by
        intro h; apply hij; apply Fin.ext
        have hv : ki + 2 = kj + 2 := congrArg Fin.val h
        dsimp only; omega
      have he_inv : ∀ (k : ℕ) (hk : k < U.length) (d : Bool),
          e.symm (bdyPt (edgeParam L' (k + 1) d x)) = bdyPt (edgeParam L (k + 2) d x) := by
        intro k hk d; apply e.injective; rw [e.apply_symm_apply, he_U k hk d x hx]
      exact Relation.EqvGen.rel _ _ ⟨i', j', l, d₁, d₂, x, hij', hi', hj', hx,
        he_inv ki hkiU d₁, he_inv kj hkjU d₂⟩

private noncomputable def polyCancel (U : List PolyEdge) (c : ℕ) (d : Bool)
    (hU : 1 ≤ U.length) (hcU : labelCount c U = 0) :
    PolySpace (U ++ [.pair c d, .pair c (!d)]) ≃ₜ PolySpace U := by
  let m : ℕ := U.length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hU
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have ha0 : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 2) := div_pos hm_pos hm2_pos
  have ha1 : (m : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one hm2_pos).mpr (by linarith)
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  let φ : Disk ≃ₜ Disk := pwLinearDiskHomeo ha0 ha1 hh0 hh1
  let g : Disk → Disk := fun w => zipDiskHomeo (Quot.mk ZipRel (φ w))
  have hg_cont : Continuous g :=
    zipDiskHomeo.continuous.comp (continuous_quot_mk.comp φ.continuous)
  have hg_surj : Function.Surjective g := fun z => by
    obtain ⟨q, rfl⟩ := zipDiskHomeo.surjective z
    induction q using Quot.ind with | _ u =>
    exact ⟨φ.symm u, by simp [g]⟩
  have hg_U : ∀ (k : ℕ) (hk : k < m) (d₀ : Bool) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      g (bdyPt (edgeParam (m + 2) k d₀ x)) = bdyPt (edgeParam m k d₀ x) := by
    intro k hk d₀ x hx
    dsimp [g, φ]
    rw [pwLinearDiskHomeo_bdyPt]
    set y : ℝ := if d₀ then x else 1 - x
    have hy0 : 0 ≤ y := by dsimp [y]; cases d₀ <;> simp <;> linarith [hx.1, hx.2]
    have hy1 : y ≤ 1 := by dsimp [y]; cases d₀ <;> simp <;> linarith [hx.1, hx.2]
    have hky : (k : ℝ) + y ≤ (m : ℝ) := by
      have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
      linarith
    have harg : edgeParam (m + 2) k d₀ x = ((k : ℝ) + y) / ((m : ℝ) + 2) := by
      dsimp [edgeParam, y]; push_cast; rfl
    have hlo : 0 ≤ ((k : ℝ) + y) / ((m : ℝ) + 2) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) hm2_pos.le
    have hhi : ((k : ℝ) + y) / ((m : ℝ) + 2) ≤ (m : ℝ) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_right hky hm2_pos.le
    rw [harg, pwLinearFun_le ha1 hlo hhi]
    have hval : (1 / 2 / ((m : ℝ) / ((m : ℝ) + 2))) * (((k : ℝ) + y) / ((m : ℝ) + 2)) =
        ((k : ℝ) + y) / (2 * (m : ℝ)) := by field_simp [hm_pos.ne', hm2_pos.ne']
    rw [hval]
    have hs0 : 0 ≤ ((k : ℝ) + y) / (2 * (m : ℝ)) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg k) hy0) (mul_pos two_pos hm_pos).le
    have hs1 : ((k : ℝ) + y) / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos two_pos hm_pos) (by positivity : (0 : ℝ) < 2)]; linarith
    rw [zipDiskHomeo_upper hs0 hs1]
    congr 1; dsimp [edgeParam, y]; field_simp [hm_pos.ne']
  have hzip_pair : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4),
      let x : ℝ := if d then 4 * s else 1 - 4 * s
      φ.symm (bdyPt (1 / 2 + s)) = bdyPt (edgeParam (m + 2) m d x) ∧
      φ.symm (bdyPt (1 - s)) = bdyPt (edgeParam (m + 2) (m + 1) (!d) x) := by
    intro s hs
    dsimp only
    constructor
    · dsimp [φ]
      rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_ge hh0 hh1 (by linarith [hs.1]) (by linarith [hs.2])]
      congr 1; dsimp [edgeParam]; cases d <;> (simp; field_simp [hm2_pos.ne']; ring)
    · dsimp [φ]
      rw [pwLinearDiskHomeo_symm_bdyPt, pwLinearFun_ge hh0 hh1 (by linarith [hs.2]) (by linarith [hs.1])]
      congr 1; dsimp [edgeParam]; cases d <;> (simp; field_simp [hm2_pos.ne']; ring)
  let W := U ++ [.pair c d, .pair c (!d)]
  have hWlen : W.length = m + 2 := by simp [W, m]
  refine quotHomeoOfSurjQuot g hg_cont hg_surj ?_ ?_ ?_
  · intro u v heq
    have hq : Quot.mk ZipRel (φ u) = Quot.mk ZipRel (φ v) := zipDiskHomeo.injective heq
    have hrel : Relation.EqvGen ZipRel (φ u) (φ v) := Quot.eq.mp hq
    have hstep : ∀ a b : Disk, Relation.EqvGen ZipRel a b →
        Relation.EqvGen (WordRel W) (φ.symm a) (φ.symm b) := by
      intro a b h
      induction h with
      | rel _ _ hr =>
        rcases hr with ⟨s, hs, rfl, rfl⟩
        obtain ⟨h1, h2⟩ := hzip_pair s hs
        rw [h1, h2]
        let x : ℝ := if d then 4 * s else 1 - 4 * s
        have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp [x]; cases d <;> simp <;> constructor <;> linarith [hs.1, hs.2]
        let im : Fin W.length := ⟨m, by rw [hWlen]; omega⟩
        let im1 : Fin W.length := ⟨m + 1, by rw [hWlen]; omega⟩
        have him : W[im] = .pair c d := by change (U ++ [.pair c d, .pair c (!d)])[m]'_ = _; simp [m]
        have him1 : W[im1] = .pair c (!d) := by change (U ++ [.pair c d, .pair c (!d)])[m + 1]'_ = _; simp [m]
        exact Relation.EqvGen.rel _ _ ⟨im, im1, c, d, !d, x,
          by intro h; have := congrArg Fin.val h; dsimp [im, im1] at this; omega,
          him, him1, hx,
          bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl,
          bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hres := hstep _ _ hrel
    simpa using hres
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    by_cases hlc : l = c
    · subst hlc
      have hi_ge : i.1 = m ∨ i.1 = m + 1 := by
        have hlt : i.1 < m + 2 := hWlen ▸ i.2
        by_contra hnot
        have him : i.1 < m := by omega
        have : U[i.1]'him = .pair l d₁ := by
          have hi' : (U ++ [.pair l d, .pair l (!d)])[i.1]'i.2 = .pair l d₁ := hi
          rwa [List.getElem_append_left him] at hi'
        exact (labelCount_eq_zero_iff l U).mp hcU ⟨i.1, him⟩ d₁ this
      have hj_ge : j.1 = m ∨ j.1 = m + 1 := by
        have hlt : j.1 < m + 2 := hWlen ▸ j.2
        by_contra hnot
        have hjm : j.1 < m := by omega
        have : U[j.1]'hjm = .pair l d₂ := by
          have hj' : (U ++ [.pair l d, .pair l (!d)])[j.1]'j.2 = .pair l d₂ := hj
          rwa [List.getElem_append_left hjm] at hj'
        exact (labelCount_eq_zero_iff l U).mp hcU ⟨j.1, hjm⟩ d₂ this
      have hzip_eq : g (bdyPt (edgeParam (m + 2) m d x)) = g (bdyPt (edgeParam (m + 2) (m + 1) (!d) x)) := by
        let s : ℝ := if d then x / 4 else (1 - x) / 4
        have hs : s ∈ Set.Icc (0 : ℝ) (1 / 4) := by
          dsimp [s]; cases d <;> simp <;> constructor <;> linarith [hx.1, hx.2]
        obtain ⟨h1, h2⟩ := hzip_pair s hs
        have hxs : (if d then 4 * s else 1 - 4 * s) = x := by dsimp [s]; cases d <;> simp <;> ring
        rw [hxs] at h1 h2
        dsimp [g]; rw [← h1, ← h2, φ.apply_symm_apply, φ.apply_symm_apply]
        exact congrArg zipDiskHomeo (Quot.sound ⟨s, hs, rfl, rfl⟩)
      rcases hi_ge with him | him1 <;> rcases hj_ge with hjm | hjm1
      · exact absurd (Fin.ext (him.trans hjm.symm)) hij
      · have hd1 : d₁ = d := by
          have h1 : (U ++ [.pair l d, .pair l (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W him i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right le_rfl] at h1
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
          exact h1.2.symm
        have hd2 : d₂ = !d := by
          have h2 : (U ++ [.pair l d, .pair l (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W hjm1 j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right (by omega)] at h2
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h2
          exact h2.2.symm
        subst hd1 hd2
        rw [bdyPt_edgeParam_congr hWlen him rfl rfl, bdyPt_edgeParam_congr hWlen hjm1 rfl rfl, hzip_eq]
        exact Relation.EqvGen.refl _
      · have hd1 : d₁ = !d := by
          have h1 : (U ++ [.pair l d, .pair l (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W him1 i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right (by omega)] at h1
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h1
          exact h1.2.symm
        have hd2 : d₂ = d := by
          have h2 : (U ++ [.pair l d, .pair l (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W hjm j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right le_rfl] at h2
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h2
          exact h2.2.symm
        subst hd1 hd2
        rw [bdyPt_edgeParam_congr hWlen him1 rfl rfl, bdyPt_edgeParam_congr hWlen hjm rfl rfl, ← hzip_eq]
        exact Relation.EqvGen.refl _
      · exact absurd (Fin.ext (him1.trans hjm1.symm)) hij
    · have him : i.1 < m := by
        have hlt : i.1 < m + 2 := hWlen ▸ i.2
        by_contra hge
        rcases (show i.1 = m ∨ i.1 = m + 1 by omega) with h | h
        · have h1 : (U ++ [.pair c d, .pair c (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W h i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right le_rfl] at h1
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
        · have h1 : (U ++ [.pair c d, .pair c (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₁ :=
            (list_getElem_congr W h i.2 (by rw [hWlen]; omega)).symm.trans hi
          rw [List.getElem_append_right (by omega)] at h1
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h1
          exact hlc h1.1.symm
      have hjm : j.1 < m := by
        have hlt : j.1 < m + 2 := hWlen ▸ j.2
        by_contra hge
        rcases (show j.1 = m ∨ j.1 = m + 1 by omega) with h | h
        · have h2 : (U ++ [.pair c d, .pair c (!d)])[m]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W h j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right le_rfl] at h2
          simp only [Nat.sub_self, List.getElem_cons_zero, PolyEdge.pair.injEq] at h2
          exact hlc h2.1.symm
        · have h2 : (U ++ [.pair c d, .pair c (!d)])[m + 1]'(by rw [hWlen]; omega) = .pair l d₂ :=
            (list_getElem_congr W h j.2 (by rw [hWlen]; omega)).symm.trans hj
          rw [List.getElem_append_right (by omega)] at h2
          simp only [m, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
            PolyEdge.pair.injEq] at h2
          exact hlc h2.1.symm
      have hi' : U[i.1]'him = .pair l d₁ := by
        have hi0 : (U ++ [.pair c d, .pair c (!d)])[i.1]'i.2 = .pair l d₁ := hi
        rwa [List.getElem_append_left him] at hi0
      have hj' : U[j.1]'hjm = .pair l d₂ := by
        have hj0 : (U ++ [.pair c d, .pair c (!d)])[j.1]'j.2 = .pair l d₂ := hj
        rwa [List.getElem_append_left hjm] at hj0
      rw [bdyPt_edgeParam_congr hWlen rfl rfl rfl, bdyPt_edgeParam_congr hWlen rfl rfl rfl,
        hg_U i.1 him d₁ x hx, hg_U j.1 hjm d₂ x hx]
      exact Relation.EqvGen.rel _ _ ⟨⟨i.1, him⟩, ⟨j.1, hjm⟩, l, d₁, d₂, x,
        fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)), hi', hj', hx, rfl, rfl⟩
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    refine ⟨bdyPt (edgeParam (m + 2) i.1 d₁ x), bdyPt (edgeParam (m + 2) j.1 d₂ x),
      hg_U i.1 i.2 d₁ x hx, hg_U j.1 j.2 d₂ x hx, ?_⟩
    have hiW : i.1 < W.length := by rw [hWlen]; have := i.2; omega
    have hjW : j.1 < W.length := by rw [hWlen]; have := j.2; omega
    refine Relation.EqvGen.rel _ _ ⟨⟨i.1, hiW⟩, ⟨j.1, hjW⟩,
      l, d₁, d₂, x, fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)), ?_, ?_, hx,
      bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl,
      bdyPt_edgeParam_congr hWlen.symm rfl rfl rfl⟩
    · change (U ++ [.pair c d, .pair c (!d)])[i.1]'hiW = .pair l d₁
      rw [List.getElem_append_left i.2]; exact hi
    · change (U ++ [.pair c d, .pair c (!d)])[j.1]'hjW = .pair l d₂
      rw [List.getElem_append_left j.2]; exact hj

private lemma flipLabel_eq_self {l : ℕ} {W : List PolyEdge} (h : labelCount l W = 0) :
    flipLabel l W = W := by
  apply List.ext_getElem (by simp [flipLabel])
  intro k hk _
  have hkW : k < W.length := by simpa [flipLabel] using hk
  simp only [flipLabel, List.getElem_map]
  cases he : W[k]'hkW with
  | free _ => rfl
  | pair l' d' =>
    dsimp [flipLabelEdge]
    have hne : l' ≠ l := fun hEq => by
      subst hEq; exact (labelCount_eq_zero_iff l' W).mp h ⟨k, hkW⟩ d' he
    rw [if_neg hne]

private noncomputable def polyCutPaste_opp (U₁ U₂ V₁ V₂ : List PolyEdge) (l c : ℕ) (d : Bool)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0)
    (hcl : c ≠ l) :
    PolySpace ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂)) ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) := by
  let U := U₁ ++ [.pair l d] ++ U₂
  let V := V₁ ++ [.pair l (!d)] ++ V₂
  have hU_len : 1 ≤ U.length := by simp [U]; omega
  have hV_len : 1 ≤ V.length := by simp [V]; omega
  have hcU : labelCount c U = 0 := by
    change labelCount c (U₁ ++ [.pair l d] ++ U₂) = 0
    rw [labelCount_append, labelCount_append, hc_U₁, hc_U₂]
    simp [labelCount, hasLabel, hcl.symm]
  have hcV : labelCount c V = 0 := by
    change labelCount c (V₁ ++ [.pair l (!d)] ++ V₂) = 0
    rw [labelCount_append, labelCount_append, hc_V₁, hc_V₂]
    simp [labelCount, hasLabel, hcl.symm]
  have h1 : PolySpace (U ++ V) ≃ₜ MultiPolySpace [U ++ [.pair c false], .pair c true :: V] :=
    ((multiPoly_singleton (U ++ V)).symm).trans
      (multiPoly_merge [] c hU_len hV_len hcU hcV (by simp)).symm
  have hU_rot : U ++ [.pair c false] = (U₁ ++ [.pair l d]) ++ (U₂ ++ [.pair c false]) := by
    simp [U, List.append_assoc]
  have hU_rot2 : (U₂ ++ [.pair c false]) ++ (U₁ ++ [.pair l d]) =
      (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d] := by simp [List.append_assoc]
  have h2 : MultiPolySpace [U ++ [.pair c false], .pair c true :: V] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] := by
    rw [hU_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hU_rot2 ▸ Homeomorph.refl _)
  let swap01 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hswap1 : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] ≃ₜ
      MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hV_rot : .pair c true :: V = (.pair c true :: V₁) ++ (.pair l (!d) :: V₂) := by
    simp [V, List.append_assoc]
  have hV_rot2 : (.pair l (!d) :: V₂) ++ (.pair c true :: V₁) =
      .pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁) := by simp [List.append_assoc]
  have h3 : MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [.pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] := by
    rw [hV_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hV_rot2 ▸ Homeomorph.refl _)
  have hswap2 : MultiPolySpace [.pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁)] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hmerge : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (V₂ ++ [.pair c true] ++ V₁)] ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) := by
    let A := U₂ ++ [.pair c false] ++ U₁
    let B := V₂ ++ [.pair c true] ++ V₁
    have hA_len : 1 ≤ A.length := by simp [A]; omega
    have hB_len : 1 ≤ B.length := by simp [B]; omega
    have hlA : labelCount l A = 0 := by
      change labelCount l (U₂ ++ [.pair c false] ++ U₁) = 0
      rw [labelCount_append, labelCount_append, hl_U₂, hl_U₁]
      simp [labelCount, hasLabel, hcl]
    have hlB : labelCount l B = 0 := by
      change labelCount l (V₂ ++ [.pair c true] ++ V₁) = 0
      rw [labelCount_append, labelCount_append, hl_V₂, hl_V₁]
      simp [labelCount, hasLabel, hcl]
    have hAB : A ++ B = U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁ := by
      simp [A, B, List.append_assoc]
    cases d with
    | false =>
      have hm := (multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _)
      exact hAB ▸ hm
    | true =>
      have hflip_A : flipLabel l (A ++ [.pair l true]) = A ++ [.pair l false] := by
        rw [flipLabel, List.map_append, show A.map (flipLabelEdge l) = flipLabel l A from rfl,
          flipLabel_eq_self hlA]
        simp [flipLabelEdge]
      have hflip_B : flipLabel l (.pair l false :: B) = .pair l true :: B := by
        rw [flipLabel, List.map_cons, show B.map (flipLabelEdge l) = flipLabel l B from rfl,
          flipLabel_eq_self hlB]
        simp [flipLabelEdge]
      have hmap_eq : [A ++ [.pair l true], .pair l false :: B].map (flipLabel l) =
          [A ++ [.pair l false], .pair l true :: B] := by
        simp [hflip_A, hflip_B]
      have hfl : MultiPolySpace [A ++ [.pair l true], .pair l false :: B] ≃ₜ
          MultiPolySpace [A ++ [.pair l false], .pair l true :: B] :=
        hmap_eq ▸ multiPoly_flipLabel l [A ++ [.pair l true], .pair l false :: B]
      have hm := hfl.trans ((multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _))
      exact hAB ▸ hm
  exact h1.trans (h2.trans (hswap1.trans (h3.trans (hswap2.trans hmerge))))

private noncomputable def polyCutPaste_same (U₁ U₂ V₁ V₂ : List PolyEdge) (l c : ℕ) (d : Bool)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0)
    (hcl : c ≠ l) :
    PolySpace ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂)) ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) := by
  let U := U₁ ++ [.pair l d] ++ U₂
  let V := V₁ ++ [.pair l d] ++ V₂
  have hU_len : 1 ≤ U.length := by simp [U]; omega
  have hV_len : 1 ≤ V.length := by simp [V]; omega
  have hcU : labelCount c U = 0 := by
    change labelCount c (U₁ ++ [.pair l d] ++ U₂) = 0
    rw [labelCount_append, labelCount_append, hc_U₁, hc_U₂]
    simp [labelCount, hasLabel, hcl.symm]
  have hcV : labelCount c V = 0 := by
    change labelCount c (V₁ ++ [.pair l d] ++ V₂) = 0
    rw [labelCount_append, labelCount_append, hc_V₁, hc_V₂]
    simp [labelCount, hasLabel, hcl.symm]
  have h1 : PolySpace (U ++ V) ≃ₜ MultiPolySpace [U ++ [.pair c false], .pair c true :: V] :=
    ((multiPoly_singleton (U ++ V)).symm).trans
      (multiPoly_merge [] c hU_len hV_len hcU hcV (by simp)).symm
  have hU_rot : U ++ [.pair c false] = (U₁ ++ [.pair l d]) ++ (U₂ ++ [.pair c false]) := by
    simp [U, List.append_assoc]
  have hU_rot2 : (U₂ ++ [.pair c false]) ++ (U₁ ++ [.pair l d]) =
      (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d] := by simp [List.append_assoc]
  have h2 : MultiPolySpace [U ++ [.pair c false], .pair c true :: V] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] := by
    rw [hU_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hU_rot2 ▸ Homeomorph.refl _)
  let swap01 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hswap1 : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d], .pair c true :: V] ≃ₜ
      MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hrevV : revWord (.pair c true :: V) = revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false] := by
    have hcons : .pair c true :: V = [.pair c true] ++ (V₁ ++ ([.pair l d] ++ V₂)) := by
      simp [V, List.append_assoc]
    rw [hcons, revWord_append, revWord_append, revWord_append]
    simp [revWord, flipEdge, List.append_assoc]
  have h3a : MultiPolySpace [.pair c true :: V, (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false],
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] :=
    hrevV ▸ multiPoly_revHead (.pair c true :: V) _
  have hV_rot : revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false] =
      revWord V₂ ++ (.pair l (!d) :: (revWord V₁ ++ [.pair c false])) := by simp [List.append_assoc]
  have hV_rot2 : (.pair l (!d) :: (revWord V₁ ++ [.pair c false])) ++ revWord V₂ =
      .pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂) := by simp [List.append_assoc]
  have h3b : MultiPolySpace [revWord V₂ ++ [.pair l (!d)] ++ revWord V₁ ++ [.pair c false],
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [.pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] := by
    rw [hV_rot]
    exact (multiPoly_rotHead_append _ _ _).trans (hV_rot2 ▸ Homeomorph.refl _)
  have hswap2 : MultiPolySpace [.pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂),
        (U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d]] ≃ₜ
      MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂)] :=
    multiPoly_perm swap01 (fun a => by fin_cases a <;> rfl)
  have hmerge : MultiPolySpace [(U₂ ++ [.pair c false] ++ U₁) ++ [.pair l d],
        .pair l (!d) :: (revWord V₁ ++ [.pair c false] ++ revWord V₂)] ≃ₜ
      PolySpace (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) := by
    let A := U₂ ++ [.pair c false] ++ U₁
    let B := revWord V₁ ++ [.pair c false] ++ revWord V₂
    have hA_len : 1 ≤ A.length := by simp [A]; omega
    have hB_len : 1 ≤ B.length := by simp [B]; omega
    have hlA : labelCount l A = 0 := by
      change labelCount l (U₂ ++ [.pair c false] ++ U₁) = 0
      rw [labelCount_append, labelCount_append, hl_U₂, hl_U₁]
      simp [labelCount, hasLabel, hcl]
    have hlB : labelCount l B = 0 := by
      change labelCount l (revWord V₁ ++ [.pair c false] ++ revWord V₂) = 0
      rw [labelCount_append, labelCount_append, labelCount_revWord, labelCount_revWord, hl_V₁, hl_V₂]
      simp [labelCount, hasLabel, hcl]
    have hAB : A ++ B = U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂ := by
      simp [A, B, List.append_assoc]
    cases d with
    | false =>
      have hm := (multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _)
      exact hAB ▸ hm
    | true =>
      have hflip_A : flipLabel l (A ++ [.pair l true]) = A ++ [.pair l false] := by
        rw [flipLabel, List.map_append, show A.map (flipLabelEdge l) = flipLabel l A from rfl,
          flipLabel_eq_self hlA]
        simp [flipLabelEdge]
      have hflip_B : flipLabel l (.pair l false :: B) = .pair l true :: B := by
        rw [flipLabel, List.map_cons, show B.map (flipLabelEdge l) = flipLabel l B from rfl,
          flipLabel_eq_self hlB]
        simp [flipLabelEdge]
      have hmap_eq : [A ++ [.pair l true], .pair l false :: B].map (flipLabel l) =
          [A ++ [.pair l false], .pair l true :: B] := by
        simp [hflip_A, hflip_B]
      have hfl : MultiPolySpace [A ++ [.pair l true], .pair l false :: B] ≃ₜ
          MultiPolySpace [A ++ [.pair l false], .pair l true :: B] :=
        hmap_eq ▸ multiPoly_flipLabel l [A ++ [.pair l true], .pair l false :: B]
      have hm := hfl.trans ((multiPoly_merge [] l hA_len hB_len hlA hlB (by simp)).trans (multiPoly_singleton _))
      exact hAB ▸ hm
  exact h1.trans (h2.trans (hswap1.trans (h3a.trans (h3b.trans (hswap2.trans hmerge)))))

/- Special base polygon homeomorphisms: 2-gon -> S^2, all-free -> 1-cuff disk -/

private noncomputable def twoGon_sphere_homeo (l : ℕ) (d : Bool) :
    PolySpace [.pair l d, .pair l (!d)] ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hrel : PolySpace [.pair l d, .pair l (!d)] ≃ₜ Quot SphereTwoRel := by
    refine quotHomeoOfEqvGen ?_ ?_
    · rintro u v ⟨⟨ki, hi2⟩, ⟨kj, hj2⟩, l', d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
      rcases ki with _ | _ | ki <;> rcases kj with _ | _ | kj
      · exact (hij rfl).elim
      · have hi' : PolyEdge.pair l d = PolyEdge.pair l' d₁ := hi
        have hj' : PolyEdge.pair l (!d) = PolyEdge.pair l' d₂ := hj
        injection hi' with _ hd1
        injection hj' with _ hd2
        let t : ℝ := if d then x / 2 else (1 - x) / 2
        have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          dsimp [t]; cases d <;> simp <;> constructor <;> linarith [hx.1, hx.2]
        refine Relation.EqvGen.rel _ _ ⟨t, ht, ?_, ?_⟩
        · congr 1; rw [← hd1]; dsimp [edgeParam, t]; cases d <;> simp
        · congr 1; rw [← hd2]; dsimp [edgeParam, t]; cases d <;> simp <;> ring
      · simp at hj2
      · have hi' : PolyEdge.pair l (!d) = PolyEdge.pair l' d₁ := hi
        have hj' : PolyEdge.pair l d = PolyEdge.pair l' d₂ := hj
        injection hi' with _ hd1
        injection hj' with _ hd2
        let t : ℝ := if d then x / 2 else (1 - x) / 2
        have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          dsimp [t]; cases d <;> simp <;> constructor <;> linarith [hx.1, hx.2]
        refine (Relation.EqvGen.rel _ _ ⟨t, ht, ?_, ?_⟩).symm
        · congr 1; rw [← hd2]; dsimp [edgeParam, t]; cases d <;> simp
        · congr 1; rw [← hd1]; dsimp [edgeParam, t]; cases d <;> simp <;> ring
      · exact (hij rfl).elim
      · simp at hj2
      · simp at hi2
      · simp at hi2
      · simp at hi2
    · rintro u v ⟨t, ht, rfl, rfl⟩
      let x : ℝ := if d then 2 * t else 1 - 2 * t
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [x]; cases d <;> simp <;> constructor <;> linarith [ht.1, ht.2]
      refine Relation.EqvGen.rel _ _ ⟨0, 1, l, d, !d, x, Fin.zero_ne_one, rfl, rfl, hx, ?_, ?_⟩
      · congr 1; dsimp [edgeParam, x]; cases d <;> simp
      · congr 1; dsimp [edgeParam, x]; cases d <;> simp <;> ring
  exact hrel.trans twoGonHomeoSphere

private noncomputable def freeOnly_homeo_oneCuff (W : List PolyEdge)
    (hfree : ∀ e ∈ W, ∃ id, e = .free id) :
    PolySpace W ≃ₜ PolySpace [.pair 0 true, .free 0, .pair 0 false] := by
  have h1 : PolySpace W ≃ₜ PolySpace [.free 0] := by
    refine quotHomeoOfEqvGen ?_ ?_
    · rintro u v ⟨i, _, l, d₁, _, _, _, hi, _, _, _, _⟩
      obtain ⟨id, hid⟩ := hfree W[i] (List.getElem_mem i.2)
      rw [hid] at hi; cases hi
    · rintro u v ⟨i, j, _, _, _, _, hij, _, _, _, _, _⟩
      fin_cases i; fin_cases j; exact (hij rfl).elim
  have h2 : PolySpace [.free 0, .pair 0 false, .pair 0 true] ≃ₜ PolySpace [.free 0] :=
    polyCancel [.free 0] 0 false (by simp) (by simp [labelCount, hasLabel])
  have h3 : PolySpace [.free 0, .pair 0 false, .pair 0 true] ≃ₜ
      PolySpace [.pair 0 true, .free 0, .pair 0 false] := by
    have ha : [PolyEdge.free 0, .pair 0 false, .pair 0 true] =
        [PolyEdge.free 0, .pair 0 false] ++ [PolyEdge.pair 0 true] := rfl
    have hb : [PolyEdge.pair 0 true] ++ [PolyEdge.free 0, .pair 0 false] =
        [PolyEdge.pair 0 true, .free 0, .pair 0 false] := rfl
    rw [ha]; exact (polyRotate _ _).trans (hb ▸ Homeomorph.refl _)
  exact h1.trans (h2.symm.trans h3)

private noncomputable def polyRelabel (W : List PolyEdge) (f : ℕ → ℕ)
    (hinj : ∀ l₁ l₂, 1 ≤ labelCount l₁ W → 1 ≤ labelCount l₂ W → f l₁ = f l₂ → l₁ = l₂) :
    PolySpace W ≃ₜ PolySpace (W.map fun | .pair l d => .pair (f l) d | .free _ => .free 0) := by
  let g : PolyEdge → PolyEdge
    | .pair l d => .pair (f l) d
    | .free _ => .free 0
  let W' := W.map g
  have hlen : W'.length = W.length := List.length_map g
  refine quotHomeoOfEqvGen ?_ ?_
  · rintro u v ⟨i, j, l, d₁, d₂, x, hij, hi, hj, hx, rfl, rfl⟩
    let i' : Fin W'.length := finCongr hlen.symm i
    let j' : Fin W'.length := finCongr hlen.symm j
    have hi' : W'[i'] = .pair (f l) d₁ := by
      have h0 : (W.map g)[i.1]'(by rw [List.length_map]; exact i.2) = g W[i.1] := List.getElem_map g
      exact h0.trans (by change g W[i] = _; rw [hi])
    have hj' : W'[j'] = .pair (f l) d₂ := by
      have h0 : (W.map g)[j.1]'(by rw [List.length_map]; exact j.2) = g W[j.1] := List.getElem_map g
      exact h0.trans (by change g W[j] = _; rw [hj])
    refine Relation.EqvGen.rel _ _ ⟨i', j', f l, d₁, d₂, x,
      fun h => hij ((finCongr hlen.symm).injective h), hi', hj', hx,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl⟩
  · rintro u v ⟨i', j', l', d₁, d₂, x, hij, hi', hj', hx, rfl, rfl⟩
    let i : Fin W.length := finCongr hlen i'
    let j : Fin W.length := finCongr hlen j'
    have hi_map : g W[i] = .pair l' d₁ := by simpa [W', i, List.getElem_map] using hi'
    have hj_map : g W[j] = .pair l' d₂ := by simpa [W', j, List.getElem_map] using hj'
    cases hwi : W[i] with
    | free _ => simp [g, hwi] at hi_map
    | pair l₁ d₁' =>
      cases hwj : W[j] with
      | free _ => simp [g, hwj] at hj_map
      | pair l₂ d₂' =>
        simp [g, hwi] at hi_map; rcases hi_map with ⟨hl1, rfl⟩
        simp [g, hwj] at hj_map; rcases hj_map with ⟨hl2, rfl⟩
        have hc1 : 1 ≤ labelCount l₁ W :=
          List.countP_pos_iff.mpr ⟨W[i], List.getElem_mem i.2, by simp [hwi, hasLabel]⟩
        have hc2 : 1 ≤ labelCount l₂ W :=
          List.countP_pos_iff.mpr ⟨W[j], List.getElem_mem j.2, by simp [hwj, hasLabel]⟩
        have hl12 : l₁ = l₂ := hinj l₁ l₂ hc1 hc2 (hl1.trans hl2.symm)
        subst hl12
        refine Relation.EqvGen.rel _ _ ⟨i, j, l₁, d₁', d₂', x,
          fun h => hij ((finCongr hlen).injective h), hwi, hwj, hx,
          bdyPt_edgeParam_congr hlen rfl rfl rfl,
          bdyPt_edgeParam_congr hlen rfl rfl rfl⟩

end PolygonMoves

/- Stage 3B-part2: Spanning-tree assembly from a finite triangulation to a single polygon word -/

section SpanningTreeAssembly

private lemma split_at_label {l : ℕ} {W : List PolyEdge} (h : 1 ≤ labelCount l W) :
    ∃ U₁ U₂ d, W = U₁ ++ [.pair l d] ++ U₂ ∧ labelCount l U₁ = 0 := by
  induction W with
  | nil => simp [labelCount] at h
  | cons e rest ih =>
    cases he : e with
    | pair l' d =>
      by_cases hl : l' = l
      · subst hl
        exact ⟨[], rest, d, rfl, rfl⟩
      · have hrest : 1 ≤ labelCount l rest := by
          have h0 : labelCount l (PolyEdge.pair l' d :: rest) = labelCount l rest := by
            simp [labelCount, hasLabel, hl]
          rw [he] at h; omega
        obtain ⟨U₁, U₂, d', hW, hU₁⟩ := ih hrest
        refine ⟨.pair l' d :: U₁, U₂, d', by simp [hW], ?_⟩
        rw [labelCount, List.countP_cons]; simp only [hasLabel, hl, beq_iff_eq, ↓reduceIte, add_zero]; exact hU₁
    | free id =>
      have hrest : 1 ≤ labelCount l rest := by
        have h0 : labelCount l (PolyEdge.free id :: rest) = labelCount l rest := by
          simp [labelCount, hasLabel]
        rw [he] at h; omega
      obtain ⟨U₁, U₂, d', hW, hU₁⟩ := ih hrest
      refine ⟨.free id :: U₁, U₂, d', by simp [hW], ?_⟩
      rw [labelCount, List.countP_cons]; simp only [hasLabel, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hU₁

private def multiLabelCount (l : ℕ) (Ps : List (List PolyEdge)) : ℕ :=
  (Ps.map (labelCount l)).sum

private lemma multiLabelCount_eq_sum (l : ℕ) (Ps : List (List PolyEdge)) :
    multiLabelCount l Ps = ∑ a : Fin Ps.length, labelCount l Ps[a] := by
  induction Ps with
  | nil => simp [multiLabelCount]
  | cons W rest ih =>
    simp only [multiLabelCount, List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    exact congrArg (labelCount l W + ·) ih

private lemma multiLabelCount_perm {Ps Qs : List (List PolyEdge)}
    (σ : Fin Ps.length ≃ Fin Qs.length) (hσ : ∀ a, Qs[σ a] = Ps[a]) (l : ℕ) :
    multiLabelCount l Qs = multiLabelCount l Ps := by
  rw [multiLabelCount_eq_sum, multiLabelCount_eq_sum]
  exact (Fintype.sum_equiv σ _ _ (fun a => by rw [hσ])).symm

private lemma multiLabelCount_map_flipLabel (l l₀ : ℕ) (Ps : List (List PolyEdge)) :
    multiLabelCount l (Ps.map (flipLabel l₀)) = multiLabelCount l Ps := by
  induction Ps with
  | nil => rfl
  | cons W rest ih =>
    simp only [multiLabelCount, List.map_cons, List.sum_cons, labelCount_flipLabel]
    exact congrArg (labelCount l W + ·) ih

private def ValidMultiWord (Ps : List (List PolyEdge)) : Prop :=
  1 ≤ Ps.length ∧ (∀ W ∈ Ps, 2 ≤ W.length) ∧
  (∀ l : ℕ, multiLabelCount l Ps = 0 ∨ multiLabelCount l Ps = 2)

private def MultiAdj (Ps : List (List PolyEdge)) (a b : Fin Ps.length) : Prop :=
  ∃ l : ℕ, 1 ≤ labelCount l Ps[a] ∧ 1 ≤ labelCount l Ps[b]

private def MultiConnected (Ps : List (List PolyEdge)) : Prop :=
  ∀ a b : Fin Ps.length, Relation.ReflTransGen (MultiAdj Ps) a b

private lemma exists_adj_ne_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (hne : a ≠ b) (h : Relation.ReflTransGen r a b) : ∃ c, c ≠ a ∧ r a c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head x y hab _ ih =>
    by_cases hxy : y = x
    · subst hxy; exact ih hne
    · exact ⟨y, hxy, hab⟩

private lemma multiConnected_of_perm {Ps Qs : List (List PolyEdge)}
    (σ : Fin Ps.length ≃ Fin Qs.length) (hσ : ∀ a, Qs[σ a] = Ps[a])
    (hc : MultiConnected Ps) : MultiConnected Qs := by
  intro a b
  have hpath := hc (σ.symm a) (σ.symm b)
  have hlift : ∀ x y : Fin Ps.length, Relation.ReflTransGen (MultiAdj Ps) x y →
      Relation.ReflTransGen (MultiAdj Qs) (σ x) (σ y) := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨l, hx, hy⟩
      exact ih.tail ⟨l, by rw [hσ]; exact hx, by rw [hσ]; exact hy⟩
  simpa using hlift (σ.symm a) (σ.symm b) hpath

private lemma multiConnected_of_same_labelCount {Ps Qs : List (List PolyEdge)}
    (hlen : Ps.length = Qs.length)
    (hlc : ∀ (a : Fin Ps.length) (l : ℕ), labelCount l Qs[finCongr hlen a] = labelCount l Ps[a])
    (hc : MultiConnected Ps) : MultiConnected Qs := by
  intro a b
  let a' : Fin Ps.length := finCongr hlen.symm a
  let b' : Fin Ps.length := finCongr hlen.symm b
  have hlift : ∀ x y : Fin Ps.length, Relation.ReflTransGen (MultiAdj Ps) x y →
      Relation.ReflTransGen (MultiAdj Qs) (finCongr hlen x) (finCongr hlen y) := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨l, hx, hy⟩
      exact ih.tail ⟨l, by rw [hlc]; exact hx, by rw [hlc]; exact hy⟩
  simpa [a', b'] using hlift a' b' (hc a' b')

private lemma multiPoly_assemble_step {U V : List PolyEdge} (rest : List (List PolyEdge))
    (l : ℕ) (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (hlU : labelCount l U = 0) (hlV : labelCount l V = 0)
    (hlR : ∀ W ∈ rest, labelCount l W = 0)
    (hv : ValidMultiWord ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest))
    (hc : MultiConnected ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest)) :
    ValidMultiWord ((U ++ V) :: rest) ∧ MultiConnected ((U ++ V) :: rest) := by
  let Ps := (U ++ [PolyEdge.pair l false]) :: (PolyEdge.pair l true :: V) :: rest
  let Qs := (U ++ V) :: rest
  have hlc_U : ∀ l', l' ≠ l → labelCount l' (U ++ [.pair l false]) = labelCount l' U := by
    intro l' hne; rw [labelCount_append]; simp [labelCount, hasLabel, Ne.symm hne]
  have hlc_V : ∀ l', l' ≠ l → labelCount l' (.pair l true :: V) = labelCount l' V := by
    intro l' hne; simp [labelCount, hasLabel, Ne.symm hne]
  have hvQ : ValidMultiWord Qs := by
    refine ⟨by simp [Qs], ?_, ?_⟩
    · intro W hW
      rcases List.mem_cons.mp hW with rfl | hW
      · simp; omega
      · exact hv.2.1 W (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hW))
    · intro l'
      by_cases heq : l' = l
      · subst l'; left
        change labelCount l (U ++ V) + multiLabelCount l rest = 0
        rw [labelCount_append, hlU, hlV, add_zero, zero_add, multiLabelCount_eq_sum]
        exact Finset.sum_eq_zero fun (a : Fin rest.length) _ => hlR _ (List.getElem_mem a.2)
      · have hcount : multiLabelCount l' Qs = multiLabelCount l' Ps := by
          change labelCount l' (U ++ V) + multiLabelCount l' rest =
            labelCount l' (U ++ [.pair l false]) + (labelCount l' (.pair l true :: V) + multiLabelCount l' rest)
          rw [labelCount_append, hlc_U l' heq, hlc_V l' heq]; omega
        rw [hcount]; exact hv.2.2 l'
  have hcQ : MultiConnected Qs := by
    let π : Fin Ps.length → Fin Qs.length := fun a =>
      if h : a.1 < 2 then ⟨0, by simp [Qs]⟩
      else ⟨a.1 - 1, by have := a.2; simp [Ps, Qs] at this ⊢; omega⟩
    have hπ_step : ∀ a b : Fin Ps.length, MultiAdj Ps a b →
        π a = π b ∨ MultiAdj Qs (π a) (π b) := by
      rintro a b ⟨l', ha, hb⟩
      by_cases heq : l' = l
      · subst l'; left
        have ha01 : a.1 < 2 := by
          rcases a with ⟨_ | _ | k, hka⟩
          · exact Nat.zero_lt_two
          · exact Nat.one_lt_two
          · exfalso
            have hk : k < rest.length := by simp [Ps] at hka; omega
            have h0 : labelCount l (rest[k]'hk) = 0 := hlR _ (List.getElem_mem hk)
            change 1 ≤ labelCount l (rest[k]'hk) at ha; omega
        have hb01 : b.1 < 2 := by
          rcases b with ⟨_ | _ | k, hkb⟩
          · exact Nat.zero_lt_two
          · exact Nat.one_lt_two
          · exfalso
            have hk : k < rest.length := by simp [Ps] at hkb; omega
            have h0 : labelCount l (rest[k]'hk) = 0 := hlR _ (List.getElem_mem hk)
            change 1 ≤ labelCount l (rest[k]'hk) at hb; omega
        dsimp only [π]; rw [dif_pos ha01, dif_pos hb01]
      · have hπ_get : ∀ c : Fin Ps.length,
            (c.1 = 0 → Qs[π c] = U ++ V) ∧
            (c.1 = 1 → Qs[π c] = U ++ V) ∧
            (∀ k (hk : k < rest.length), c.1 = k + 2 → Qs[π c] = rest[k]'hk) := by
          intro c
          refine ⟨fun h0 => ?_, fun h1 => ?_, fun k hk hk2 => ?_⟩
          · have hlt : c.1 < 2 := by omega
            have hv : (π c).1 = 0 := by dsimp [π]; rw [if_pos hlt]; rfl
            exact list_getElem_congr Qs hv (π c).2 (by simp [Qs])
          · have hlt : c.1 < 2 := by omega
            have hv : (π c).1 = 0 := by dsimp [π]; rw [if_pos hlt]; rfl
            exact list_getElem_congr Qs hv (π c).2 (by simp [Qs])
          · have hge : ¬(c.1 < 2) := by omega
            have hv : (π c).1 = k + 1 := by dsimp [π]; rw [if_neg hge]; dsimp; omega
            exact (list_getElem_congr Qs hv (π c).2 (by simp [Qs]; omega)).trans rfl
        have hstep_one : ∀ c : Fin Ps.length, 1 ≤ labelCount l' Ps[c] → 1 ≤ labelCount l' Qs[π c] := by
          intro c hc_pos
          rcases c with ⟨_ | _ | k, hkc⟩
          · rw [(hπ_get ⟨0, hkc⟩).1 rfl, labelCount_append]
            change 1 ≤ labelCount l' (U ++ [.pair l false]) at hc_pos
            rw [hlc_U l' heq] at hc_pos; omega
          · rw [(hπ_get ⟨1, hkc⟩).2.1 rfl, labelCount_append]
            change 1 ≤ labelCount l' (.pair l true :: V) at hc_pos
            rw [hlc_V l' heq] at hc_pos; omega
          · have hk : k < rest.length := by simp [Ps] at hkc; omega
            rw [(hπ_get ⟨k + 2, hkc⟩).2.2 k hk rfl]
            exact hc_pos
        exact Or.inr ⟨l', hstep_one a ha, hstep_one b hb⟩
    have hlift : ∀ x y : Fin Ps.length, Relation.ReflTransGen (MultiAdj Ps) x y →
        Relation.ReflTransGen (MultiAdj Qs) (π x) (π y) := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hπ_step _ _ hstep with heq | hadj
        · rwa [← heq]
        · exact ih.tail hadj
    intro a b
    have hsurj : ∀ c : Fin Qs.length, ∃ x : Fin Ps.length, π x = c := by
      rintro ⟨_ | k, hc⟩
      · exact ⟨⟨0, by simp [Ps]⟩, rfl⟩
      · refine ⟨⟨k + 2, by simp [Ps, Qs] at hc ⊢; omega⟩, ?_⟩
        ext; simp [π]
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    exact hlift x y (hc x y)
  exact ⟨hvQ, hcQ⟩

private lemma multiPoly_assemble (Ps : List (List PolyEdge))
    (hv : ValidMultiWord Ps) (hc : MultiConnected Ps) :
    ∃ W : List PolyEdge, ValidWord W ∧ Nonempty (MultiPolySpace Ps ≃ₜ PolySpace W) := by
  suffices h : ∀ (n : ℕ) (Ps : List (List PolyEdge)), Ps.length = n →
      ValidMultiWord Ps → MultiConnected Ps →
      ∃ W : List PolyEdge, ValidWord W ∧ Nonempty (MultiPolySpace Ps ≃ₜ PolySpace W) from
    h Ps.length Ps rfl hv hc
  intro n
  induction n with
  | zero => intro Ps hn hv _; exact absurd hn (by have := hv.1; omega)
  | succ k ih =>
    intro Ps hn hv hc
    cases k with
    | zero =>
      match Ps, hn, hv with
      | [W], _, hv' =>
        refine ⟨W, ⟨hv'.2.1 W (by simp), fun l => ?_⟩, ⟨multiPoly_singleton W⟩⟩
        simpa [multiLabelCount] using hv'.2.2 l
    | succ m =>
      let a0 : Fin Ps.length := ⟨0, by omega⟩
      let a1 : Fin Ps.length := ⟨1, by omega⟩
      have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
      obtain ⟨j, hj0, l, hl0, hlj⟩ := exists_adj_ne_of_reflTransGen h01 (hc a0 a1)
      let σ : Fin Ps.length ≃ Fin Ps.length := Equiv.swap a1 j
      let Ps₁ : List (List PolyEdge) := List.ofFn (fun a : Fin Ps.length => Ps[σ a])
      have hlen1 : Ps₁.length = Ps.length := List.length_ofFn
      let σ' : Fin Ps.length ≃ Fin Ps₁.length := σ.trans (finCongr hlen1.symm)
      have hσ' : ∀ a : Fin Ps.length, Ps₁[σ' a] = Ps[a] := by
        intro a
        change (List.ofFn (fun c : Fin Ps.length => Ps[σ c]))[(σ a).1]'(by simp) = Ps[a]
        rw [List.getElem_ofFn]; simp [σ]
      have he1 : MultiPolySpace Ps ≃ₜ MultiPolySpace Ps₁ := multiPoly_perm σ' hσ'
      have hv1 : ValidMultiWord Ps₁ := by
        refine ⟨by rw [hlen1]; exact hv.1, ?_, fun l' => ?_⟩
        · intro W hW
          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hW
          have hmem : Ps₁[a]'ha = Ps[σ ⟨a, hlen1 ▸ ha⟩] := by
            change (List.ofFn _)[a]'ha = _; rw [List.getElem_ofFn]
          rw [hmem]; exact hv.2.1 _ (List.getElem_mem _)
        · rw [multiLabelCount_perm σ' hσ']; exact hv.2.2 l'
      have hc1 : MultiConnected Ps₁ := multiConnected_of_perm σ' hσ' hc
      have hPs1_len : Ps₁.length = m + 2 := by rw [hlen1, hn]
      match hPs1_eq : Ps₁ with
      | [] => simp [hPs1_eq] at hPs1_len
      | [_] => simp [hPs1_eq] at hPs1_len
      | W₀ :: W₁ :: rest =>
        have hW0_eq : W₀ = Ps[a0] := by
          have h0 : σ a0 = a0 := Equiv.swap_apply_of_ne_of_ne h01 hj0.symm
          have h1 := hσ' a0
          have h2 : (σ' a0).1 = 0 := by simp [σ', h0, a0]
          have h3 : Ps₁[0]'(by omega) = W₀ := by simp [hPs1_eq]
          rw [← h3, ← h1]; exact list_getElem_congr Ps₁ h2.symm (by omega) (σ' a0).2
        have hW1_eq : W₁ = Ps[j] := by
          have h1 := hσ' j
          have h2 : (σ' j).1 = 1 := by simp [σ', σ, a1]
          have h3 : Ps₁[1]'(by omega) = W₁ := by simp [hPs1_eq]
          rw [← h3, ← h1]; exact list_getElem_congr Ps₁ h2.symm (by omega) (σ' j).2
        have hlW0_ge : 1 ≤ labelCount l W₀ := hW0_eq ▸ hl0
        have hlW1_ge : 1 ≤ labelCount l W₁ := hW1_eq ▸ hlj
        have hv1' : ValidMultiWord (W₀ :: W₁ :: rest) := hPs1_eq ▸ hv1
        have hc1' : MultiConnected (W₀ :: W₁ :: rest) := hPs1_eq ▸ hc1
        have hsum2 : labelCount l W₀ + labelCount l W₁ + multiLabelCount l rest = 2 := by
          have h02 := hv1'.2.2 l
          change labelCount l W₀ + (labelCount l W₁ + multiLabelCount l rest) = 0 ∨
            labelCount l W₀ + (labelCount l W₁ + multiLabelCount l rest) = 2 at h02
          omega
        have hlW0 : labelCount l W₀ = 1 := by omega
        have hlW1 : labelCount l W₁ = 1 := by omega
        have hlRest : ∀ W ∈ rest, labelCount l W = 0 := by
          intro W hW
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hW
          have h0 : multiLabelCount l rest = 0 := by omega
          rw [multiLabelCount_eq_sum] at h0
          exact Finset.sum_eq_zero_iff.mp h0 ⟨r, hr⟩ (Finset.mem_univ _)
        -- Rotate W₀ so its unique l-edge is at the end
        obtain ⟨U₁, U₂, d₀, hW0_split, hlU₁⟩ := split_at_label hlW0_ge
        have hlU₂ : labelCount l U₂ = 0 := by
          have h1 := hlW0; rw [hW0_split, labelCount_append, labelCount_append, hlU₁] at h1
          have hsing : labelCount l [.pair l d₀] = 1 := by simp [labelCount, hasLabel]
          rw [hsing] at h1; omega
        let U := U₂ ++ U₁
        have hU_len : 1 ≤ U.length := by
          have h2 : 2 ≤ W₀.length := hv1'.2.1 W₀ (by simp)
          rw [hW0_split] at h2; simp [U] at h2 ⊢; omega
        have hlU : labelCount l U = 0 := by simp [U, labelCount_append, hlU₁, hlU₂]
        have hW0_rot1 : W₀ = (U₁ ++ [.pair l d₀]) ++ U₂ := by rw [hW0_split]
        have hW0_rot2 : U₂ ++ (U₁ ++ [.pair l d₀]) = U ++ [.pair l d₀] := by simp [U, List.append_assoc]
        have he2 : MultiPolySpace (W₀ :: W₁ :: rest) ≃ₜ MultiPolySpace ((U ++ [.pair l d₀]) :: W₁ :: rest) := by
          rw [hW0_rot1]
          exact (multiPoly_rotHead_append (U₁ ++ [.pair l d₀]) U₂ (W₁ :: rest)).trans
            (by rw [hW0_rot2]; exact Homeomorph.refl _)
        have hlc_W0_U : ∀ l', labelCount l' (U ++ [.pair l d₀]) = labelCount l' W₀ := by
          intro l'; rw [hW0_split]; dsimp [U]; rw [labelCount_append, labelCount_append, labelCount_append, labelCount_append]; omega
        have hv2 : ValidMultiWord ((U ++ [.pair l d₀]) :: W₁ :: rest) := by
          refine ⟨by simp, ?_, fun l' => ?_⟩
          · intro W hW
            rcases List.mem_cons.mp hW with rfl | hW
            · simp; omega
            · exact hv1'.2.1 W (List.mem_cons_of_mem _ hW)
          · have : multiLabelCount l' ((U ++ [.pair l d₀]) :: W₁ :: rest) =
                multiLabelCount l' (W₀ :: W₁ :: rest) := by
              simp only [multiLabelCount, List.map_cons, List.sum_cons, hlc_W0_U]
            rw [this]; exact hv1'.2.2 l'
        have hc2 : MultiConnected ((U ++ [.pair l d₀]) :: W₁ :: rest) :=
          multiConnected_of_same_labelCount
            (rfl : (W₀ :: W₁ :: rest).length = ((U ++ [.pair l d₀]) :: W₁ :: rest).length)
            (fun a l' => by
              rcases a with ⟨_ | k, hk⟩
              · exact hlc_W0_U l'
              · rfl) hc1'
        -- Normalize d₀ to false by flipping l globally if d₀ = true
        let W₁' := if d₀ then flipLabel l W₁ else W₁
        let rest' := if d₀ then rest.map (flipLabel l) else rest
        have he3 : MultiPolySpace ((U ++ [.pair l d₀]) :: W₁ :: rest) ≃ₜ
            MultiPolySpace ((U ++ [.pair l false]) :: W₁' :: rest') := by
          cases d₀ with
          | false => exact Homeomorph.refl _
          | true =>
            have hflipU : flipLabel l (U ++ [.pair l true]) = U ++ [.pair l false] := by
              rw [flipLabel, List.map_append, show U.map (flipLabelEdge l) = flipLabel l U from rfl,
                flipLabel_eq_self hlU]
              simp [flipLabelEdge]
            have hmap : ((U ++ [.pair l true]) :: W₁ :: rest).map (flipLabel l) =
                (U ++ [.pair l false]) :: flipLabel l W₁ :: rest.map (flipLabel l) := by
              simp [hflipU]
            exact hmap ▸ multiPoly_flipLabel l ((U ++ [.pair l true]) :: W₁ :: rest)
        have hlen3 : ((U ++ [.pair l d₀]) :: W₁ :: rest).length =
            ((U ++ [.pair l false]) :: W₁' :: rest').length := by cases d₀ <;> simp [rest']
        have hlc_step3 : ∀ (a : Fin ((U ++ [.pair l d₀]) :: W₁ :: rest).length) (l' : ℕ),
            labelCount l' (((U ++ [.pair l false]) :: W₁' :: rest')[finCongr hlen3 a]) =
              labelCount l' (((U ++ [.pair l d₀]) :: W₁ :: rest)[a]) := by
          intro a l'
          rcases a with ⟨_ | _ | r, ha⟩
          · simp [labelCount, hasLabel]
          · cases d₀ <;> simp [W₁', labelCount_flipLabel]
          · cases d₀ <;> simp [rest', labelCount_flipLabel]
        have hv3 : ValidMultiWord ((U ++ [.pair l false]) :: W₁' :: rest') := by
          refine ⟨by simp, ?_, fun l' => ?_⟩
          · intro W hW
            rcases List.mem_cons.mp hW with rfl | hW
            · simp; omega
            · rcases List.mem_cons.mp hW with rfl | hW
              · have h2 : 2 ≤ W₁.length := hv1'.2.1 W₁ (by simp)
                dsimp [W₁']; cases d₀ <;> simp [flipLabel, h2]
              · dsimp [rest'] at hW; cases d₀
                · exact hv1'.2.1 W (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hW))
                · obtain ⟨W', hW', rfl⟩ := List.mem_map.mp hW
                  simpa [flipLabel] using hv1'.2.1 W' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hW'))
          · have heq_c : multiLabelCount l' ((U ++ [.pair l false]) :: W₁' :: rest') =
                multiLabelCount l' ((U ++ [.pair l d₀]) :: W₁ :: rest) := by
              rw [multiLabelCount_eq_sum, multiLabelCount_eq_sum]
              exact (Fintype.sum_equiv (finCongr hlen3) _ _ (fun a => (hlc_step3 a l').symm)).symm
            rw [heq_c]; exact hv2.2.2 l'
        have hc3 : MultiConnected ((U ++ [.pair l false]) :: W₁' :: rest') :=
          multiConnected_of_same_labelCount hlen3 hlc_step3 hc2
        have hlW1' : labelCount l W₁' = 1 := by dsimp [W₁']; cases d₀ <;> simp [labelCount_flipLabel, hlW1]
        have hlRest' : ∀ W ∈ rest', labelCount l W = 0 := by
          intro W hW; dsimp [rest'] at hW; cases d₀
          · exact hlRest W hW
          · obtain ⟨W', hW', rfl⟩ := List.mem_map.mp hW
            rw [labelCount_flipLabel]; exact hlRest W' hW'
        -- Swap 0 and 1, rotate/reverse W₁' to .pair l true :: V, swap back
        let sw : Fin (rest'.length + 2) ≃ Fin (rest'.length + 2) := Equiv.swap 0 1
        have hsw_eq1 : ∀ (A B : List PolyEdge) (a : Fin (A :: B :: rest').length),
            (B :: A :: rest')[sw a] = (A :: B :: rest')[a] := by
          rintro A B ⟨_ | _ | r, ha⟩
          · rfl
          · rfl
          · have hne0 : (⟨r + 2, ha⟩ : Fin (rest'.length + 2)) ≠ 0 := by intro h; simp at h
            have hne1 : (⟨r + 2, ha⟩ : Fin (rest'.length + 2)) ≠ 1 := by intro h; simp at h
            have hfix : sw ⟨r + 2, ha⟩ = ⟨r + 2, ha⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
            rw [hfix]; rfl
        have he4a : MultiPolySpace ((U ++ [.pair l false]) :: W₁' :: rest') ≃ₜ
            MultiPolySpace (W₁' :: (U ++ [.pair l false]) :: rest') :=
          multiPoly_perm sw (hsw_eq1 _ _)
        obtain ⟨V₁, V₂, d₁, hW1'_split, hlV₁⟩ := split_at_label (by omega : 1 ≤ labelCount l W₁')
        have hlV₂ : labelCount l V₂ = 0 := by
          have h1 := hlW1'; rw [hW1'_split, labelCount_append, labelCount_append, hlV₁] at h1
          have hsing : labelCount l [.pair l d₁] = 1 := by simp [labelCount, hasLabel]
          rw [hsing] at h1; omega
        let V' := V₂ ++ V₁
        have hV'_len : 1 ≤ V'.length := by
          have h2 : 2 ≤ W₁'.length := hv3.2.1 W₁' (by simp)
          rw [hW1'_split] at h2; simp [V'] at h2 ⊢; omega
        have hlV' : labelCount l V' = 0 := by simp [V', labelCount_append, hlV₁, hlV₂]
        have hW1'_rot1 : W₁' = V₁ ++ (.pair l d₁ :: V₂) := by simp [hW1'_split, List.append_assoc]
        have hW1'_rot2 : (.pair l d₁ :: V₂) ++ V₁ = .pair l d₁ :: V' := by simp [V']
        have he4b : MultiPolySpace (W₁' :: (U ++ [.pair l false]) :: rest') ≃ₜ
            MultiPolySpace ((.pair l d₁ :: V') :: (U ++ [.pair l false]) :: rest') := by
          rw [hW1'_rot1]
          exact (multiPoly_rotHead_append V₁ (.pair l d₁ :: V₂) _).trans (by rw [hW1'_rot2]; exact Homeomorph.refl _)
        let V := if d₁ then V' else revWord V'
        have hV_len : 1 ≤ V.length := by dsimp [V]; cases d₁ <;> simp [revWord_length, hV'_len]
        have hlV : labelCount l V = 0 := by dsimp [V]; cases d₁ <;> simp [labelCount_revWord, hlV']
        have he4c : MultiPolySpace ((.pair l d₁ :: V') :: (U ++ [.pair l false]) :: rest') ≃ₜ
            MultiPolySpace ((.pair l true :: V) :: (U ++ [.pair l false]) :: rest') := by
          cases d₁ with
          | true => exact Homeomorph.refl _
          | false =>
            have hrev : revWord (.pair l false :: V') = revWord V' ++ [.pair l true] := by
              have hc' : PolyEdge.pair l false :: V' = [.pair l false] ++ V' := rfl
              rw [hc', revWord_append]; rfl
            have hrot : [.pair l true] ++ revWord V' = .pair l true :: revWord V' := rfl
            have h1 : MultiPolySpace ((.pair l false :: V') :: (U ++ [.pair l false]) :: rest') ≃ₜ
                MultiPolySpace ((revWord V' ++ [.pair l true]) :: (U ++ [.pair l false]) :: rest') := by
              rw [← hrev]; exact multiPoly_revHead (.pair l false :: V') _
            have h2 : MultiPolySpace (([.pair l true] ++ revWord V') :: (U ++ [.pair l false]) :: rest') ≃ₜ
                MultiPolySpace ((.pair l true :: revWord V') :: (U ++ [.pair l false]) :: rest') := by
              rw [hrot]; exact Homeomorph.refl _
            exact h1.trans ((multiPoly_rotHead_append (revWord V') [.pair l true] _).trans h2)
        have he4d : MultiPolySpace ((.pair l true :: V) :: (U ++ [.pair l false]) :: rest') ≃ₜ
            MultiPolySpace ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest') :=
          multiPoly_perm sw (hsw_eq1 _ _)
        have hlc_W1'_V : ∀ l', labelCount l' (.pair l true :: V) = labelCount l' W₁' := by
          intro l'; rw [hW1'_split]
          have hV_lc : labelCount l' V = labelCount l' V' := by dsimp [V]; cases d₁ <;> simp [labelCount_revWord]
          have hcons : labelCount l' (.pair l true :: V) = labelCount l' [.pair l true] + labelCount l' V := by
            rw [← List.singleton_append, labelCount_append]
          have hsing : labelCount l' [.pair l true] = labelCount l' [.pair l d₁] := by simp [labelCount, hasLabel]
          rw [hcons, hV_lc, hsing, labelCount_append, labelCount_append, labelCount_append]; omega
        have hv4 : ValidMultiWord ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest') := by
          refine ⟨by simp, ?_, fun l' => ?_⟩
          · intro W hW
            rcases List.mem_cons.mp hW with rfl | hW
            · simp; omega
            · rcases List.mem_cons.mp hW with rfl | hW
              · simp; omega
              · exact hv3.2.1 W (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hW))
          · have : multiLabelCount l' ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest') =
                multiLabelCount l' ((U ++ [.pair l false]) :: W₁' :: rest') := by
              simp only [multiLabelCount, List.map_cons, List.sum_cons, hlc_W1'_V]
            rw [this]; exact hv3.2.2 l'
        have hc4 : MultiConnected ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest') :=
          multiConnected_of_same_labelCount
            (rfl : ((U ++ [.pair l false]) :: W₁' :: rest').length =
              ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest').length)
            (fun a l' => by
              rcases a with ⟨_ | _ | r, ha⟩
              · rfl
              · exact hlc_W1'_V l'
              · rfl) hc3
        have he5 : MultiPolySpace ((U ++ [.pair l false]) :: (.pair l true :: V) :: rest') ≃ₜ
            MultiPolySpace ((U ++ V) :: rest') :=
          multiPoly_merge rest' l hU_len hV_len hlU hlV hlRest'
        obtain ⟨hvQ, hcQ⟩ := multiPoly_assemble_step rest' l hU_len hV_len hlU hlV hlRest' hv4 hc4
        have hQlen : ((U ++ V) :: rest').length = m + 1 := by
          have h1 : rest.length = m := by simp [hPs1_eq] at hPs1_len; omega
          have h2 : rest'.length = rest.length := by dsimp [rest']; cases d₀ <;> simp
          simp [h1, h2]
        obtain ⟨W, hW_valid, ⟨heW⟩⟩ := ih ((U ++ V) :: rest') hQlen hvQ hcQ
        have he1' : MultiPolySpace Ps₁ ≃ₜ MultiPolySpace (W₀ :: W₁ :: rest) := by
          rw [hPs1_eq]; exact Homeomorph.refl _
        exact ⟨W, hW_valid, ⟨he1.trans (he1'.trans
          (he2.trans (he3.trans (he4a.trans (he4b.trans (he4c.trans (he4d.trans (he5.trans heW))))))))⟩⟩

private noncomputable def simplex2Edge (k : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Simplex2 :=
  match k with
  | ⟨0, _⟩ => ⟨![1 - t, t, 0], ⟨fun i => by fin_cases i <;> simp <;> linarith [ht.1, ht.2],
      by rw [Fin.sum_univ_three]; simp⟩⟩
  | ⟨1, _⟩ => ⟨![0, 1 - t, t], ⟨fun i => by fin_cases i <;> simp <;> linarith [ht.1, ht.2],
      by rw [Fin.sum_univ_three]; simp⟩⟩
  | ⟨2, _⟩ => ⟨![t, 0, 1 - t], ⟨fun i => by fin_cases i <;> simp <;> linarith [ht.1, ht.2],
      by rw [Fin.sum_univ_three]; simp⟩⟩

private lemma simplex2Edge_apply (k j : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (simplex2Edge k t ht).1 j = if j = k then 1 - t else if j = k + 1 then t else 0 := by
  fin_cases k <;> fin_cases j <;> simp [simplex2Edge]

private lemma simplex2HomeoDisk_simplex2Edge (k : Fin 3) (d : Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    simplex2HomeoDisk (simplex2Edge k (if d then x else 1 - x)
      (by cases d <;> simp <;> constructor <;> linarith [hx.1, hx.2])) =
      bdyPt (edgeParam 3 k.1 d x) := by
  fin_cases k
  · simpa [simplex2Edge, edgeParam] using simplex2HomeoDisk_edge0
      (t := if d then x else 1 - x) (by cases d <;> simp <;> linarith [hx.1, hx.2])
      (by cases d <;> simp <;> linarith [hx.1, hx.2])
  · simpa [simplex2Edge, edgeParam] using simplex2HomeoDisk_edge1
      (t := if d then x else 1 - x) (by cases d <;> simp <;> linarith [hx.1, hx.2])
      (by cases d <;> simp <;> linarith [hx.1, hx.2])
  · simpa [simplex2Edge, edgeParam] using simplex2HomeoDisk_edge2
      (t := if d then x else 1 - x) (by cases d <;> simp <;> linarith [hx.1, hx.2])
      (by cases d <;> simp <;> linarith [hx.1, hx.2])

private lemma edgeCode_eq_iff {V : Type*} [Fintype V] (vIdx : V ≃ Fin (Fintype.card V))
    {u₁ v₁ u₂ v₂ : V} :
    min (vIdx u₁).1 (vIdx v₁).1 * Fintype.card V + max (vIdx u₁).1 (vIdx v₁).1 =
    min (vIdx u₂).1 (vIdx v₂).1 * Fintype.card V + max (vIdx u₂).1 (vIdx v₂).1 ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  have hnat : ∀ a₁ b₁ a₂ b₂ N : ℕ, a₁ < N → b₁ < N → a₂ < N → b₂ < N →
      min a₁ b₁ * N + max a₁ b₁ = min a₂ b₂ * N + max a₂ b₂ →
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
    intro a₁ b₁ a₂ b₂ N ha₁ hb₁ ha₂ hb₂ heq
    have hmax1 : max a₁ b₁ < N := max_lt ha₁ hb₁
    have hmax2 : max a₂ b₂ < N := max_lt ha₂ hb₂
    have hmin_eq : min a₁ b₁ = min a₂ b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (min a₁ b₁ + 1) * N ≤ min a₂ b₂ * N := Nat.mul_le_mul_right N hlt
        rw [Nat.add_mul, one_mul] at h1; omega
      · have h1 : (min a₂ b₂ + 1) * N ≤ min a₁ b₁ * N := Nat.mul_le_mul_right N hgt
        rw [Nat.add_mul, one_mul] at h1; omega
    have hmax_eq : max a₁ b₁ = max a₂ b₂ := by rw [hmin_eq] at heq; omega
    omega
  constructor
  · intro heq
    rcases hnat _ _ _ _ _ (vIdx u₁).2 (vIdx v₁).2 (vIdx u₂).2 (vIdx v₂).2 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨vIdx.injective (Fin.ext h1), vIdx.injective (Fin.ext h2)⟩
    · exact Or.inr ⟨vIdx.injective (Fin.ext h1), vIdx.injective (Fin.ext h2)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [min_comm, max_comm]

private structure TriCtx (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)) where
  Fs : List (Finset V)
  nodup : Fs.Nodup
  mem_iff : ∀ t, t ∈ Fs ↔ t ∈ F
  pos : 1 ≤ Fs.length
  vEq : ∀ a : Fin Fs.length, Fin 3 ≃ {v : V // v ∈ Fs[a]}
  vIdx : V ≃ Fin (Fintype.card V)

private noncomputable def TriCtx.vert {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) (k : Fin 3) : V := (ctx.vEq a k).1

private lemma TriCtx.fs_inj {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) {a b : Fin ctx.Fs.length} (h : ctx.Fs[a] = ctx.Fs[b]) : a = b :=
  Fin.ext ((List.Nodup.getElem_inj_iff ctx.nodup).mp h)

private lemma TriCtx.vert_mem {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) (k : Fin 3) : ctx.vert a k ∈ ctx.Fs[a] :=
  (ctx.vEq a k).2

private lemma TriCtx.vert_inj {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) : Function.Injective (ctx.vert a) :=
  fun _ _ h => (ctx.vEq a).injective (Subtype.ext h)

private lemma TriCtx.vert_ne_next {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) (k : Fin 3) : ctx.vert a k ≠ ctx.vert a (k + 1) :=
  fun h => by have := ctx.vert_inj a h; fin_cases k <;> simp at this

private lemma TriCtx.exists_slot {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (c : Fin ctx.Fs.length) {u v : V}
    (hu : u ∈ ctx.Fs[c]) (hv : v ∈ ctx.Fs[c]) (huv : u ≠ v) :
    ∃ k : Fin 3, (ctx.vert c k = u ∧ ctx.vert c (k + 1) = v) ∨
      (ctx.vert c k = v ∧ ctx.vert c (k + 1) = u) := by
  obtain ⟨ku, hku⟩ : ∃ k : Fin 3, ctx.vert c k = u :=
    ⟨(ctx.vEq c).symm ⟨u, hu⟩, congrArg Subtype.val ((ctx.vEq c).apply_symm_apply ⟨u, hu⟩)⟩
  obtain ⟨kv, hkv⟩ : ∃ k : Fin 3, ctx.vert c k = v :=
    ⟨(ctx.vEq c).symm ⟨v, hv⟩, congrArg Subtype.val ((ctx.vEq c).apply_symm_apply ⟨v, hv⟩)⟩
  have hne : ku ≠ kv := fun h => huv (by rw [← hku, ← hkv, h])
  fin_cases ku <;> fin_cases kv
  · exact (hne rfl).elim
  · exact ⟨0, Or.inl ⟨hku, hkv⟩⟩
  · exact ⟨2, Or.inr ⟨hkv, hku⟩⟩
  · exact ⟨0, Or.inr ⟨hkv, hku⟩⟩
  · exact (hne rfl).elim
  · exact ⟨1, Or.inl ⟨hku, hkv⟩⟩
  · exact ⟨2, Or.inl ⟨hku, hkv⟩⟩
  · exact ⟨1, Or.inr ⟨hkv, hku⟩⟩
  · exact (hne rfl).elim

private noncomputable def TriCtx.eCode {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (u v : V) : ℕ :=
  min (ctx.vIdx u).1 (ctx.vIdx v).1 * Fintype.card V + max (ctx.vIdx u).1 (ctx.vIdx v).1

private noncomputable def TriCtx.triEdge {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) (k : Fin 3) : PolyEdge :=
  let u := ctx.vert a k
  let v := ctx.vert a (k + 1)
  if (F.filter fun t => u ∈ t ∧ v ∈ t).card = 2 then
    .pair (ctx.eCode u v) (decide ((ctx.vIdx u).1 < (ctx.vIdx v).1))
  else .free (ctx.eCode u v)

private noncomputable def TriCtx.triWord {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) : List PolyEdge :=
  [ctx.triEdge a 0, ctx.triEdge a 1, ctx.triEdge a 2]

private noncomputable def TriCtx.Ps {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) : List (List PolyEdge) := List.ofFn ctx.triWord

private lemma TriCtx.Ps_len {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) : ctx.Ps.length = ctx.Fs.length := List.length_ofFn

private lemma TriCtx.Ps_get {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) :
    ctx.Ps[a.1]'(by rw [ctx.Ps_len]; exact a.2) = ctx.triWord a := List.getElem_ofFn _

private lemma TriCtx.triWord_get {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) (k : Fin 3) :
    (ctx.triWord a)[k.1]'(by simp [TriCtx.triWord]) = ctx.triEdge a k := by
  fin_cases k <;> rfl

private noncomputable def TriCtx.projFun {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (p : Fin ctx.Fs.length × Simplex2) : V → ℝ := fun v =>
  if hv : v ∈ ctx.Fs[p.1] then p.2.1 ((ctx.vEq p.1).symm ⟨v, hv⟩) else 0

private lemma TriCtx.projFun_mem {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (p : Fin ctx.Fs.length × Simplex2) : ctx.projFun p ∈ TriCarrier F := by
  rcases p with ⟨a, x⟩
  refine ⟨⟨fun v => by dsimp [TriCtx.projFun]; split_ifs; exact x.2.1 _; exact le_rfl, ?_⟩,
    ctx.Fs[a], (ctx.mem_iff _).mp (List.getElem_mem a.2), fun v hv => by dsimp [TriCtx.projFun]; exact dif_neg hv⟩
  have hsum1 : ∑ v : V, ctx.projFun (a, x) v = ∑ v ∈ ctx.Fs[a], ctx.projFun (a, x) v := by
    rw [← Finset.sum_subset (Finset.subset_univ ctx.Fs[a])]
    intro v _ hv; dsimp [TriCtx.projFun]; exact dif_neg hv
  rw [hsum1, ← Finset.sum_coe_sort ctx.Fs[a]]
  have hsum2 : ∑ v : {v : V // v ∈ ctx.Fs[a]}, ctx.projFun (a, x) v.1 = ∑ k : Fin 3, x.1 k := by
    refine (Fintype.sum_equiv (ctx.vEq a) (fun k => x.1 k) _ (fun k => ?_)).symm
    dsimp [TriCtx.projFun]
    split_ifs with hv
    · rw [Equiv.symm_apply_apply]
    · exact (hv (ctx.vEq a k).2).elim
  rw [hsum2, x.2.2]

private noncomputable def TriCtx.proj {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (p : Fin ctx.Fs.length × Simplex2) : TriCarrier F :=
  ⟨ctx.projFun p, ctx.projFun_mem p⟩

private lemma TriCtx.proj_vert {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) (x : Simplex2) (k : Fin 3) :
    (ctx.proj (a, x)).1 (ctx.vert a k) = x.1 k := by
  dsimp [TriCtx.proj, TriCtx.projFun, TriCtx.vert]
  split_ifs with hv
  · rw [Equiv.symm_apply_apply]
  · exact (hv (ctx.vEq a k).2).elim

private lemma TriCtx.proj_inj_same {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) {x y : Simplex2}
    (h : ctx.proj (a, x) = ctx.proj (a, y)) : x = y := by
  apply Subtype.ext; ext k; rw [← ctx.proj_vert a x k, ← ctx.proj_vert a y k, h]

private lemma TriCtx.proj_cont {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) : Continuous ctx.proj := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  rw [continuous_iff_continuousAt]
  intro ⟨a, x⟩
  have hopen : IsOpen ({p : Fin ctx.Fs.length × Simplex2 | p.1 = a}) :=
    (isOpen_discrete {a}).preimage continuous_fst
  by_cases hv : v ∈ ctx.Fs[a]
  · refine ((continuous_apply ((ctx.vEq a).symm ⟨v, hv⟩)).comp
      (continuous_subtype_val.comp continuous_snd)).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with ⟨a', x'⟩ ha'
    dsimp at ha'; subst a'
    change x'.1 ((ctx.vEq a).symm ⟨v, hv⟩) = (if hv' : v ∈ ctx.Fs[a] then x'.1 ((ctx.vEq a).symm ⟨v, hv'⟩) else 0)
    rw [dif_pos hv]
  · refine (continuous_const (y := (0 : ℝ))).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds rfl] with ⟨a', x'⟩ ha'
    dsimp at ha'; subst a'
    change (0 : ℝ) = (if hv' : v ∈ ctx.Fs[a] then x'.1 ((ctx.vEq a).symm ⟨v, hv'⟩) else 0)
    rw [dif_neg hv]

private lemma TriCtx.proj_surj {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) : Function.Surjective ctx.proj := by
  intro y
  obtain ⟨t, htF, hsupp⟩ := y.2.2
  obtain ⟨idx, hidx, ht_eq⟩ := List.mem_iff_getElem.mp ((ctx.mem_iff t).mpr htF)
  let a : Fin ctx.Fs.length := ⟨idx, hidx⟩
  have ha_eq : ctx.Fs[a] = t := ht_eq
  let xf : Fin 3 → ℝ := fun k => y.1 (ctx.vert a k)
  have hxf : xf ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun k => y.2.1.1 _, ?_⟩
    have h1 : ∑ k : Fin 3, y.1 (ctx.vert a k) = ∑ v : {v : V // v ∈ ctx.Fs[a]}, y.1 v.1 :=
      Fintype.sum_equiv (ctx.vEq a) _ _ (fun _ => rfl)
    rw [h1, Finset.sum_coe_sort ctx.Fs[a]]
    have h2 : ∑ v ∈ ctx.Fs[a], y.1 v = ∑ v : V, y.1 v := by
      rw [← Finset.sum_subset (Finset.subset_univ ctx.Fs[a])]
      intro v _ hv; exact hsupp v (ha_eq ▸ hv)
    rw [h2, y.2.1.2]
  refine ⟨(a, ⟨xf, hxf⟩), Subtype.ext (funext fun v => ?_)⟩
  dsimp [TriCtx.proj, TriCtx.projFun]
  split_ifs with hv
  · dsimp [xf, TriCtx.vert]; rw [Equiv.apply_symm_apply]
  · exact (hsupp v (ha_eq ▸ hv)).symm

private noncomputable def TriCtx.eDisk {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) : Fin ctx.Fs.length × Simplex2 ≃ₜ Fin ctx.Ps.length × Disk :=
  Homeomorph.prodCongr (Equiv.toHomeomorphOfDiscrete (finCongr ctx.Ps_len.symm)) simplex2HomeoDisk

private def TriCtx.triRel {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (p q : Fin ctx.Fs.length × Simplex2) : Prop :=
  MultiWordRel ctx.Ps (ctx.eDisk p) (ctx.eDisk q)

private lemma TriCtx.edgePt_proj {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (a : Fin ctx.Fs.length) (k : Fin 3) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : V) :
    (ctx.proj (a, simplex2Edge k t ht)).1 w =
      if w = ctx.vert a k then 1 - t else if w = ctx.vert a (k + 1) then t else 0 := by
  change (if hw : w ∈ ctx.Fs[a] then (simplex2Edge k t ht).1 ((ctx.vEq a).symm ⟨w, hw⟩) else 0) = _
  by_cases hw : w ∈ ctx.Fs[a]
  · rw [dif_pos hw]
    by_cases hwu : w = ctx.vert a k
    · rw [if_pos hwu]; subst hwu
      have : (ctx.vEq a).symm ⟨ctx.vert a k, hw⟩ = k := (ctx.vEq a).symm_apply_apply k
      rw [this, simplex2Edge_apply, if_pos rfl]
    · rw [if_neg hwu]
      by_cases hwv : w = ctx.vert a (k + 1)
      · rw [if_pos hwv]; subst hwv
        have : (ctx.vEq a).symm ⟨ctx.vert a (k + 1), hw⟩ = k + 1 := (ctx.vEq a).symm_apply_apply (k + 1)
        have hne : k + 1 ≠ k := by fin_cases k <;> decide
        rw [this, simplex2Edge_apply, if_neg hne, if_pos rfl]
      · rw [if_neg hwv]
        have h1 : (ctx.vEq a).symm ⟨w, hw⟩ ≠ k := fun h => hwu (by
          have := congrArg (fun z => (ctx.vEq a z).1) h; simpa [TriCtx.vert] using this)
        have h2 : (ctx.vEq a).symm ⟨w, hw⟩ ≠ k + 1 := fun h => hwv (by
          have := congrArg (fun z => (ctx.vEq a z).1) h; simpa [TriCtx.vert] using this)
        rw [simplex2Edge_apply, if_neg h1, if_neg h2]
  · rw [dif_neg hw]
    have hwu : w ≠ ctx.vert a k := fun h => hw (h ▸ ctx.vert_mem a k)
    have hwv : w ≠ ctx.vert a (k + 1) := fun h => hw (h ▸ ctx.vert_mem a (k + 1))
    rw [if_neg hwu, if_neg hwv]

private lemma TriCtx.triRel_step {M V : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hcard : ∀ t ∈ F, t.card = 3) (eM : TriCarrier F ≃ₜ M)
    (ctx : TriCtx V F) (a b : Fin ctx.Fs.length) (ka kb : Fin 3) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hab : a ≠ b)
    (hsame : (ctx.vert a ka = ctx.vert b kb ∧ ctx.vert a (ka + 1) = ctx.vert b (kb + 1)) ∨
             (ctx.vert a ka = ctx.vert b (kb + 1) ∧ ctx.vert a (ka + 1) = ctx.vert b kb)) :
    let d₁ := decide ((ctx.vIdx (ctx.vert a ka)).1 < (ctx.vIdx (ctx.vert a (ka + 1))).1)
    let d₂ := decide ((ctx.vIdx (ctx.vert b kb)).1 < (ctx.vIdx (ctx.vert b (kb + 1))).1)
    ctx.triRel
      (a, simplex2Edge ka (if d₁ then x else 1 - x) (by split_ifs <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩))
      (b, simplex2Edge kb (if d₂ then x else 1 - x) (by split_ifs <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩)) := by
  set u₁ := ctx.vert a ka; set v₁ := ctx.vert a (ka + 1)
  set u₂ := ctx.vert b kb; set v₂ := ctx.vert b (kb + 1)
  have huv₁ : u₁ ≠ v₁ := ctx.vert_ne_next a ka
  have hcard2_1 : (F.filter fun t => u₁ ∈ t ∧ v₁ ∈ t).card = 2 := by
    have hle := edgeTris_card_le_two hcard eM huv₁
    have haF : ctx.Fs[a] ∈ F.filter fun t => u₁ ∈ t ∧ v₁ ∈ t :=
      Finset.mem_filter.mpr ⟨(ctx.mem_iff _).mp (List.getElem_mem a.2), ctx.vert_mem a ka, ctx.vert_mem a (ka + 1)⟩
    have hbF : ctx.Fs[b] ∈ F.filter fun t => u₁ ∈ t ∧ v₁ ∈ t := by
      refine Finset.mem_filter.mpr ⟨(ctx.mem_iff _).mp (List.getElem_mem b.2), ?_⟩
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ ctx.vert_mem b kb, h2 ▸ ctx.vert_mem b (kb + 1)⟩
      · exact ⟨h1 ▸ ctx.vert_mem b (kb + 1), h2 ▸ ctx.vert_mem b kb⟩
    have hne_ab : ctx.Fs[a] ≠ ctx.Fs[b] := fun h => hab (ctx.fs_inj h)
    have hge : 2 ≤ (F.filter fun t => u₁ ∈ t ∧ v₁ ∈ t).card := by
      have hsub : ({ctx.Fs[a], ctx.Fs[b]} : Finset (Finset V)) ⊆ F.filter fun t => u₁ ∈ t ∧ v₁ ∈ t := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      calc 2 = ({ctx.Fs[a], ctx.Fs[b]} : Finset (Finset V)).card := (Finset.card_pair hne_ab).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hcard2_2 : (F.filter fun t => u₂ ∈ t ∧ v₂ ∈ t).card = 2 := by
    have heq_f : (F.filter fun t => u₂ ∈ t ∧ v₂ ∈ t) = (F.filter fun t => u₁ ∈ t ∧ v₁ ∈ t) := by
      ext t; simp only [Finset.mem_filter]
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; tauto
    rw [heq_f]; exact hcard2_1
  have hcode : ctx.eCode u₁ v₁ = ctx.eCode u₂ v₂ := (edgeCode_eq_iff ctx.vIdx).mpr hsame
  let a' : Fin ctx.Ps.length := finCongr ctx.Ps_len.symm a
  let b' : Fin ctx.Ps.length := finCongr ctx.Ps_len.symm b
  have hPsA : ctx.Ps[a'] = ctx.triWord a := ctx.Ps_get a
  have hPsB : ctx.Ps[b'] = ctx.triWord b := ctx.Ps_get b
  have hlenA : ctx.Ps[a'].length = 3 := by rw [hPsA]; rfl
  have hlenB : ctx.Ps[b'].length = 3 := by rw [hPsB]; rfl
  let ia : Fin ctx.Ps[a'].length := ⟨ka.1, by rw [hlenA]; exact ka.2⟩
  let jb : Fin ctx.Ps[b'].length := ⟨kb.1, by rw [hlenB]; exact kb.2⟩
  have hia : ctx.Ps[a'][ia] = .pair (ctx.eCode u₁ v₁) (decide ((ctx.vIdx u₁).1 < (ctx.vIdx v₁).1)) := by
    change (ctx.Ps[a'])[ka.1]'ia.2 = _
    have h2 := getElem_of_list_eq hPsA ka.1 ia.2 (by simp [TriCtx.triWord])
    rw [h2, ctx.triWord_get a ka]; dsimp [TriCtx.triEdge]; rw [if_pos hcard2_1]
  have hjb : ctx.Ps[b'][jb] = .pair (ctx.eCode u₁ v₁) (decide ((ctx.vIdx u₂).1 < (ctx.vIdx v₂).1)) := by
    change (ctx.Ps[b'])[kb.1]'jb.2 = _
    have h2 := getElem_of_list_eq hPsB kb.1 jb.2 (by simp [TriCtx.triWord])
    rw [h2, ctx.triWord_get b kb]; dsimp [TriCtx.triEdge]; rw [if_pos hcard2_2, hcode]
  refine ⟨a', b', ia, jb, ctx.eCode u₁ v₁, _, _, x, Or.inl (fun h => hab (Fin.ext h)), hia, hjb, hx, ?_, ?_⟩
  · refine Prod.ext rfl ?_
    exact (simplex2HomeoDisk_simplex2Edge ka _ hx).trans (bdyPt_edgeParam_congr hlenA.symm rfl rfl rfl)
  · refine Prod.ext rfl ?_
    exact (simplex2HomeoDisk_simplex2Edge kb _ hx).trans (bdyPt_edgeParam_congr hlenB.symm rfl rfl rfl)

private lemma TriCtx.triRel_sound {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) {p q : Fin ctx.Fs.length × Simplex2} (hr : ctx.triRel p q) :
    ctx.proj p = ctx.proj q := by
  rcases p with ⟨a, x₁⟩; rcases q with ⟨b, x₂⟩
  rcases hr with ⟨a', b', ia, jb, l, d₁, d₂, x, _, hia, hjb, hx, hp, hq⟩
  have ha_eq : a' = finCongr ctx.Ps_len.symm a := (Prod.mk.inj hp).1.symm
  have hb_eq : b' = finCongr ctx.Ps_len.symm b := (Prod.mk.inj hq).1.symm
  have ha_lt : a.1 < ctx.Ps.length := by have := ctx.Ps_len; have := a.2; omega
  have hb_lt : b.1 < ctx.Ps.length := by have := ctx.Ps_len; have := b.2; omega
  have hPsA : ctx.Ps[a'.1]'a'.2 = ctx.triWord a :=
    (list_getElem_congr ctx.Ps (congrArg Fin.val ha_eq) a'.2 ha_lt).trans (ctx.Ps_get a)
  have hPsB : ctx.Ps[b'.1]'b'.2 = ctx.triWord b :=
    (list_getElem_congr ctx.Ps (congrArg Fin.val hb_eq) b'.2 hb_lt).trans (ctx.Ps_get b)
  have hlenA : ctx.Ps[a'].length = 3 := (congrArg List.length hPsA).trans rfl
  have hlenB : ctx.Ps[b'].length = 3 := (congrArg List.length hPsB).trans rfl
  have hka_lt : ia.1 < 3 := hlenA ▸ ia.2
  have hkb_lt : jb.1 < 3 := hlenB ▸ jb.2
  let ka : Fin 3 := ⟨ia.1, hka_lt⟩
  let kb : Fin 3 := ⟨jb.1, hkb_lt⟩
  have hea : ctx.triEdge a ka = .pair l d₁ := by
    rw [← ctx.triWord_get a ka]
    exact (getElem_of_list_eq hPsA.symm ia.1 (by simp [TriCtx.triWord]; exact hka_lt) ia.2).trans hia
  have heb : ctx.triEdge b kb = .pair l d₂ := by
    rw [← ctx.triWord_get b kb]
    exact (getElem_of_list_eq hPsB.symm jb.1 (by simp [TriCtx.triWord]; exact hkb_lt) jb.2).trans hjb
  set u₁ := ctx.vert a ka; set v₁ := ctx.vert a (ka + 1)
  set u₂ := ctx.vert b kb; set v₂ := ctx.vert b (kb + 1)
  have huv₁ : u₁ ≠ v₁ := ctx.vert_ne_next a ka
  have ha_info : ctx.eCode u₁ v₁ = l ∧ decide ((ctx.vIdx u₁).1 < (ctx.vIdx v₁).1) = d₁ := by
    dsimp [TriCtx.triEdge] at hea
    by_cases h2 : (F.filter fun t => u₁ ∈ t ∧ v₁ ∈ t).card = 2
    · rw [if_pos h2] at hea; injection hea with h1 h2'; exact ⟨h1, h2'⟩
    · rw [if_neg h2] at hea; cases hea
  have hb_info : ctx.eCode u₂ v₂ = l ∧ decide ((ctx.vIdx u₂).1 < (ctx.vIdx v₂).1) = d₂ := by
    dsimp [TriCtx.triEdge] at heb
    by_cases h2 : (F.filter fun t => u₂ ∈ t ∧ v₂ ∈ t).card = 2
    · rw [if_pos h2] at heb; injection heb with h1 h2'; exact ⟨h1, h2'⟩
    · rw [if_neg h2] at heb; cases heb
  have hx1_eq : x₁ = simplex2Edge ka (if d₁ then x else 1 - x)
      (by cases d₁
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
          · simp only [↓reduceIte]; exact hx) := by
    apply simplex2HomeoDisk.injective
    have h1 : simplex2HomeoDisk x₁ = bdyPt (edgeParam ctx.Ps[a'].length ia.1 d₁ x) := (Prod.mk.inj hp).2
    rw [h1, simplex2HomeoDisk_simplex2Edge ka d₁ hx]
    exact bdyPt_edgeParam_congr hlenA rfl rfl rfl
  have hx2_eq : x₂ = simplex2Edge kb (if d₂ then x else 1 - x)
      (by cases d₂
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
          · simp only [↓reduceIte]; exact hx) := by
    apply simplex2HomeoDisk.injective
    have h2 : simplex2HomeoDisk x₂ = bdyPt (edgeParam ctx.Ps[b'].length jb.1 d₂ x) := (Prod.mk.inj hq).2
    rw [h2, simplex2HomeoDisk_simplex2Edge kb d₂ hx]
    exact bdyPt_edgeParam_congr hlenB rfl rfl rfl
  have hsame : (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) :=
    (edgeCode_eq_iff ctx.vIdx).mp (ha_info.1.trans hb_info.1.symm)
  apply Subtype.ext; ext w
  rw [hx1_eq, hx2_eq, ctx.edgePt_proj, ctx.edgePt_proj]
  change (if w = u₁ then 1 - (if d₁ then x else 1 - x) else if w = v₁ then (if d₁ then x else 1 - x) else 0) =
    (if w = u₂ then 1 - (if d₂ then x else 1 - x) else if w = v₂ then (if d₂ then x else 1 - x) else 0)
  rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : d₁ = d₂ := by rw [← ha_info.2, ← hb_info.2, h1, h2]
    rw [h1, h2, hd]
  · have hd : d₂ = !d₁ := by
      rw [← ha_info.2, ← hb_info.2, ← h1, ← h2]
      have hne_i : (ctx.vIdx u₁).1 ≠ (ctx.vIdx v₁).1 := fun h => huv₁ (ctx.vIdx.injective (Fin.ext h))
      by_cases hlt : (ctx.vIdx u₁).1 < (ctx.vIdx v₁).1
      · have hgt : ¬((ctx.vIdx v₁).1 < (ctx.vIdx u₁).1) := by omega
        simp [hlt, hgt]
      · have hgt : (ctx.vIdx v₁).1 < (ctx.vIdx u₁).1 := by omega
        simp [hlt, hgt]
    rw [← h1, ← h2, hd]
    by_cases hwu : w = u₁
    · subst hwu; cases d₁ <;> simp [huv₁]
    · by_cases hwv : w = v₁
      · subst hwv; cases d₁ <;> simp [Ne.symm huv₁]
      · simp [hwu, hwv]

private lemma TriCtx.edgePt_match_proj {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) (c : Fin ctx.Fs.length) (k : Fin 3) {u v : V} (huv : u ≠ v)
    (hk : (ctx.vert c k = u ∧ ctx.vert c (k + 1) = v) ∨ (ctx.vert c k = v ∧ ctx.vert c (k + 1) = u))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) (x : Simplex2)
    (hproj : ∀ w : V, (ctx.proj (c, x)).1 w = if w = u then α else if w = v then β else 0) :
    let x0 : ℝ := if (ctx.vIdx u).1 < (ctx.vIdx v).1 then β else α
    let d := decide ((ctx.vIdx (ctx.vert c k)).1 < (ctx.vIdx (ctx.vert c (k + 1))).1)
    simplex2Edge k (if d then x0 else 1 - x0) (by dsimp [x0]; split_ifs <;> constructor <;> linarith) = x := by
  intro x0 d
  apply ctx.proj_inj_same c
  apply Subtype.ext; ext w
  rw [ctx.edgePt_proj, hproj w]
  have hne_i : (ctx.vIdx u).1 ≠ (ctx.vIdx v).1 := fun h => huv (ctx.vIdx.injective (Fin.ext h))
  rcases hk with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · have hd_eq : d = decide ((ctx.vIdx u).1 < (ctx.vIdx v).1) := by dsimp [d]; rw [p1, p2]
    rw [p1, p2, hd_eq]; dsimp [x0]
    by_cases hwu : w = u
    · subst hwu
      by_cases hlt : (ctx.vIdx w).1 < (ctx.vIdx v).1
      · simp [hlt]; linarith
      · simp [hlt]
    · by_cases hwv : w = v
      · subst hwv
        by_cases hlt : (ctx.vIdx u).1 < (ctx.vIdx w).1
        · simp [hlt, hwu]
        · simp [hlt, hwu]; linarith
      · simp [hwu, hwv]
  · have hd_eq : d = decide ((ctx.vIdx v).1 < (ctx.vIdx u).1) := by dsimp [d]; rw [p1, p2]
    rw [p1, p2, hd_eq]; dsimp [x0]
    by_cases hlt : (ctx.vIdx u).1 < (ctx.vIdx v).1
    · have hgt : ¬((ctx.vIdx v).1 < (ctx.vIdx u).1) := by omega
      by_cases hwu : w = u
      · subst hwu; simp [hlt, hgt, huv]; linarith
      · by_cases hwv : w = v
        · subst hwv; simp [hlt, hgt, hwu]
        · simp [hwu, hwv]
    · have hgt : (ctx.vIdx v).1 < (ctx.vIdx u).1 := by omega
      by_cases hwu : w = u
      · subst hwu; simp [hlt, hgt, huv]
      · by_cases hwv : w = v
        · subst hwv; simp [hlt, hgt, hwu]; linarith
        · simp [hwu, hwv]

private lemma TriCtx.triRel_complete {M V : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hcard : ∀ t ∈ F, t.card = 3) (eM : TriCarrier F ≃ₜ M)
    (ctx : TriCtx V F) {p q : Fin ctx.Fs.length × Simplex2} (heq : ctx.proj p = ctx.proj q) :
    Relation.EqvGen ctx.triRel p q := by
  rcases p with ⟨a, x₁⟩; rcases q with ⟨b, x₂⟩
  by_cases hab : a = b
  · subst hab; rw [ctx.proj_inj_same a heq]; exact Relation.EqvGen.refl _
  let supp : Finset V := Finset.univ.filter fun v => 0 < (ctx.proj (a, x₁)).1 v
  have hsupp_ne : supp.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ v : V, (ctx.proj (a, x₁)).1 v ≤ 0 := Finset.sum_nonpos fun v _ => by
      by_contra hpos; push Not at hpos
      exact Finset.notMem_empty v (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    linarith [(ctx.proj (a, x₁)).2.1.2]
  have hsupp_sub_a : supp ⊆ ctx.Fs[a] := fun v hv => by
    by_contra hna
    have hpos : 0 < (ctx.proj (a, x₁)).1 v := (Finset.mem_filter.mp hv).2
    have h0 : (ctx.proj (a, x₁)).1 v = 0 := by dsimp [TriCtx.proj, TriCtx.projFun]; exact dif_neg hna
    linarith
  have hsupp_sub_b : supp ⊆ ctx.Fs[b] := fun v hv => by
    by_contra hnb
    have hpos : 0 < (ctx.proj (b, x₂)).1 v := by rw [← heq]; exact (Finset.mem_filter.mp hv).2
    have h0 : (ctx.proj (b, x₂)).1 v = 0 := by dsimp [TriCtx.proj, TriCtx.projFun]; exact dif_neg hnb
    linarith
  have hsupp_le2 : supp.card ≤ 2 := by
    have ha3 : ctx.Fs[a].card = 3 := hcard _ ((ctx.mem_iff _).mp (List.getElem_mem a.2))
    have hb3 : ctx.Fs[b].card = 3 := hcard _ ((ctx.mem_iff _).mp (List.getElem_mem b.2))
    have hle3 : supp.card ≤ 3 := (Finset.card_le_card hsupp_sub_a).trans_eq ha3
    by_contra h3
    have hcard3 : supp.card = 3 := by omega
    have hEqA : supp = ctx.Fs[a] := Finset.eq_of_subset_of_card_le hsupp_sub_a (by omega)
    have hEqB : supp = ctx.Fs[b] := Finset.eq_of_subset_of_card_le hsupp_sub_b (by omega)
    exact hab (ctx.fs_inj (hEqA.symm.trans hEqB))
  have hcard_pos : 1 ≤ supp.card := Finset.card_pos.mpr hsupp_ne
  rcases (show supp.card = 1 ∨ supp.card = 2 by omega) with h1 | h2
  · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
    have hv_a : v ∈ ctx.Fs[a] := hsupp_sub_a (hv_eq ▸ Finset.mem_singleton_self v)
    have hv_b : v ∈ ctx.Fs[b] := hsupp_sub_b (hv_eq ▸ Finset.mem_singleton_self v)
    have hv_one : ∀ w : V, (ctx.proj (a, x₁)).1 w = if w = v then 1 else 0 := by
      have hzero : ∀ w, w ≠ v → (ctx.proj (a, x₁)).1 w = 0 := fun w hw => by
        by_contra hne0
        have hpos : 0 < (ctx.proj (a, x₁)).1 w := lt_of_le_of_ne ((ctx.proj (a, x₁)).2.1.1 w) (Ne.symm hne0)
        have hmem : w ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hv_eq, Finset.mem_singleton] at hmem; exact hw hmem
      intro w
      split_ifs with hw
      · subst hw
        have hsum := (ctx.proj (a, x₁)).2.1.2
        rw [Finset.sum_eq_single w (fun q _ hq => hzero q hq) (fun h => (h (Finset.mem_univ _)).elim)] at hsum
        exact hsum
      · exact hzero w hw
    let basisPt (c : Fin ctx.Fs.length) (hc : v ∈ ctx.Fs[c]) : Simplex2 :=
      let kv : Fin 3 := (ctx.vEq c).symm ⟨v, hc⟩
      ⟨fun i => if i = kv then 1 else 0, ⟨fun i => by dsimp; split_ifs <;> norm_num, by simp⟩⟩
    have hbasis_proj : ∀ (c : Fin ctx.Fs.length) (hc : v ∈ ctx.Fs[c]) (w : V),
        (ctx.proj (c, basisPt c hc)).1 w = if w = v then 1 else 0 := by
      intro c hc w
      dsimp only [TriCtx.proj, TriCtx.projFun, basisPt]
      by_cases hwc : w ∈ ctx.Fs[c]
      · rw [dif_pos hwc]
        by_cases hwv : w = v
        · subst hwv; simp
        · rw [if_neg hwv, if_neg (fun h => hwv (by
            have := congrArg (fun z => (ctx.vEq c z).1) h; simpa using this))]
      · rw [dif_neg hwc]
        by_cases hwv : w = v
        · subst hwv; exact (hwc hc).elim
        · rw [if_neg hwv]
    have hx1_b : x₁ = basisPt a hv_a := ctx.proj_inj_same a (Subtype.ext (funext fun w => by rw [hv_one w, hbasis_proj]))
    have hx2_b : x₂ = basisPt b hv_b := ctx.proj_inj_same b (Subtype.ext (funext fun w => by rw [← heq, hv_one w, hbasis_proj]))
    let LinkAdj (t₁ t₂ : Finset V) : Prop :=
      t₁ ∈ F ∧ t₂ ∈ F ∧ v ∈ t₁ ∧ v ∈ t₂ ∧ ∃ u : V, u ≠ v ∧ u ∈ t₁ ∧ u ∈ t₂
    have hlink_chain : Relation.ReflTransGen LinkAdj ctx.Fs[a] ctx.Fs[b] := by
      let C : Finset (Finset V) := F.filter fun t => v ∈ t ∧ Relation.ReflTransGen LinkAdj ctx.Fs[a] t
      have haC : ctx.Fs[a] ∈ C := Finset.mem_filter.mpr
        ⟨(ctx.mem_iff _).mp (List.getElem_mem a.2), hv_a, Relation.ReflTransGen.refl⟩
      by_contra hnot
      let D : Finset (Finset V) := (F.filter fun t => v ∈ t) \ C
      have hbD : ctx.Fs[b] ∈ D := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨(ctx.mem_iff _).mp (List.getElem_mem b.2), hv_b⟩,
          fun h => hnot (Finset.mem_filter.mp h).2.2⟩
      let A : Finset V := Finset.univ.filter fun u => u ≠ v ∧ ∃ t ∈ C, u ∈ t
      let B : Finset V := Finset.univ.filter fun u => u ≠ v ∧ ∃ t ∈ D, u ∈ t
      have hA_ne : A.Nonempty := by
        obtain ⟨u, hua, huv⟩ := Finset.exists_mem_ne
          (by rw [hcard _ ((ctx.mem_iff _).mp (List.getElem_mem a.2))]; norm_num) v
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ctx.Fs[a], haC, hua⟩⟩
      have hB_ne : B.Nonempty := by
        obtain ⟨u, hub, huv⟩ := Finset.exists_mem_ne
          (by rw [hcard _ ((ctx.mem_iff _).mp (List.getElem_mem b.2))]; norm_num) v
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ctx.Fs[b], hbD, hub⟩⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro u huA huB
        obtain ⟨_, huv, ta, htaC, huta⟩ := Finset.mem_filter.mp huA
        obtain ⟨_, _, tb, htbD, hutb⟩ := Finset.mem_filter.mp huB
        have htbC : tb ∈ C := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp htbD).1).1,
           (Finset.mem_filter.mp (Finset.mem_sdiff.mp htbD).1).2,
           (Finset.mem_filter.mp htaC).2.2.tail
             ⟨(Finset.mem_filter.mp htaC).1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp htbD).1).1,
              (Finset.mem_filter.mp htaC).2.1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp htbD).1).2,
              u, huv, huta, hutb⟩⟩
        exact (Finset.mem_sdiff.mp htbD).2 htbC
      obtain ⟨t, htF, hvt, ⟨ua, huaA, huat⟩, ⟨ub, hubB, hubt⟩⟩ :=
        link_connected eM ⟨ctx.Fs[a], (ctx.mem_iff _).mp (List.getElem_mem a.2), hv_a⟩ hA_ne hB_ne hdisj
          (fun t htF hvt u hut huv => by
            by_cases htC : t ∈ C
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, t, htC, hut⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, t,
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨htF, hvt⟩, htC⟩, hut⟩))
          (fun u hu => by
            obtain ⟨_, huv, ta, htaC, huta⟩ := Finset.mem_filter.mp hu
            exact ⟨ta, (Finset.mem_filter.mp htaC).1, (Finset.mem_filter.mp htaC).2.1, huta, huv⟩)
          (fun u hu => by
            obtain ⟨_, huv, tb, htbD, hutb⟩ := Finset.mem_filter.mp hu
            exact ⟨tb, (Finset.mem_filter.mp (Finset.mem_sdiff.mp htbD).1).1,
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp htbD).1).2, hutb, huv⟩)
      by_cases htC : t ∈ C
      · exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hubB).2.1, t, htC, hubt⟩) hubB
      · exact Finset.disjoint_left.mp hdisj huaA
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huaA).2.1, t,
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨htF, hvt⟩, htC⟩, huat⟩)
    have hlink_eqv : ∀ t : Finset V, Relation.ReflTransGen LinkAdj ctx.Fs[a] t →
        ∀ (c : Fin ctx.Fs.length) (hc : v ∈ ctx.Fs[c]), ctx.Fs[c] = t →
          Relation.EqvGen ctx.triRel (a, basisPt a hv_a) (c, basisPt c hc) := by
      intro t ht
      induction ht with
      | refl =>
        intro c hc hca; have hEq : c = a := ctx.fs_inj hca; subst hEq; exact Relation.EqvGen.refl _
      | @tail t₁ t₂ _ hstep ih =>
        rcases hstep with ⟨ht₁F, _, hvt₁, _, u, huv, hut₁, hut₂⟩
        intro c hc hct₂
        obtain ⟨i₁, hi₁, ht₁_eq⟩ := List.mem_iff_getElem.mp ((ctx.mem_iff t₁).mpr ht₁F)
        let c₁ : Fin ctx.Fs.length := ⟨i₁, hi₁⟩
        have hv1 : v ∈ ctx.Fs[c₁] := ht₁_eq.symm ▸ hvt₁
        have h1 := ih c₁ hv1 ht₁_eq
        by_cases hc_eq : c₁ = c
        · subst hc_eq; exact h1
        have hu1 : u ∈ ctx.Fs[c₁] := ht₁_eq.symm ▸ hut₁
        have hu2 : u ∈ ctx.Fs[c] := hct₂.symm ▸ hut₂
        obtain ⟨k₁, hk₁⟩ := ctx.exists_slot c₁ hv1 hu1 huv.symm
        obtain ⟨k₂, hk₂⟩ := ctx.exists_slot c hc hu2 huv.symm
        have hsame : (ctx.vert c₁ k₁ = ctx.vert c k₂ ∧ ctx.vert c₁ (k₁ + 1) = ctx.vert c (k₂ + 1)) ∨
            (ctx.vert c₁ k₁ = ctx.vert c (k₂ + 1) ∧ ctx.vert c₁ (k₁ + 1) = ctx.vert c k₂) := by
          rcases hk₁ with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hk₂ with ⟨q1, q2⟩ | ⟨q1, q2⟩
          · exact Or.inl ⟨p1.trans q1.symm, p2.trans q2.symm⟩
          · exact Or.inr ⟨p1.trans q2.symm, p2.trans q1.symm⟩
          · exact Or.inr ⟨p1.trans q2.symm, p2.trans q1.symm⟩
          · exact Or.inl ⟨p1.trans q1.symm, p2.trans q2.symm⟩
        let x0 : ℝ := if (ctx.vIdx v).1 < (ctx.vIdx u).1 then 0 else 1
        have hx0 : x0 ∈ Set.Icc (0 : ℝ) 1 := by dsimp [x0]; split_ifs <;> norm_num
        have hrel_step := ctx.triRel_step hcard eM c₁ c k₁ k₂ x0 hx0 hc_eq hsame
        have hb1 := ctx.edgePt_match_proj c₁ k₁ huv.symm hk₁ zero_le_one le_rfl (add_zero 1)
          (basisPt c₁ hv1) (fun w => by rw [hbasis_proj]; split_ifs <;> rfl)
        have hb2 := ctx.edgePt_match_proj c k₂ huv.symm hk₂ zero_le_one le_rfl (add_zero 1)
          (basisPt c hc) (fun w => by rw [hbasis_proj]; split_ifs <;> rfl)
        dsimp only at hrel_step hb1 hb2
        rw [hb1, hb2] at hrel_step
        exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ hrel_step)
    rw [hx1_b, hx2_b]
    exact hlink_eqv ctx.Fs[b] hlink_chain b hv_b rfl
  · obtain ⟨u, v, huv, hsupp_eq⟩ := Finset.card_eq_two.mp h2
    have hu_a : u ∈ ctx.Fs[a] := hsupp_sub_a (hsupp_eq ▸ Finset.mem_insert_self u {v})
    have hv_a : v ∈ ctx.Fs[a] := hsupp_sub_a (hsupp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hu_b : u ∈ ctx.Fs[b] := hsupp_sub_b (hsupp_eq ▸ Finset.mem_insert_self u {v})
    have hv_b : v ∈ ctx.Fs[b] := hsupp_sub_b (hsupp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    obtain ⟨ka, hka⟩ := ctx.exists_slot a hu_a hv_a huv
    obtain ⟨kb, hkb⟩ := ctx.exists_slot b hu_b hv_b huv
    have hsame : (ctx.vert a ka = ctx.vert b kb ∧ ctx.vert a (ka + 1) = ctx.vert b (kb + 1)) ∨
        (ctx.vert a ka = ctx.vert b (kb + 1) ∧ ctx.vert a (ka + 1) = ctx.vert b kb) := by
      rcases hka with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hkb with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact Or.inl ⟨p1.trans q1.symm, p2.trans q2.symm⟩
      · exact Or.inr ⟨p1.trans q2.symm, p2.trans q1.symm⟩
      · exact Or.inr ⟨p1.trans q2.symm, p2.trans q1.symm⟩
      · exact Or.inl ⟨p1.trans q1.symm, p2.trans q2.symm⟩
    have hzero : ∀ w, w ≠ u → w ≠ v → (ctx.proj (a, x₁)).1 w = 0 := fun w hwu hwv => by
      by_contra hne0
      have hpos : 0 < (ctx.proj (a, x₁)).1 w := lt_of_le_of_ne ((ctx.proj (a, x₁)).2.1.1 w) (Ne.symm hne0)
      have hmem : w ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction
    have hsum_uv : (ctx.proj (a, x₁)).1 u + (ctx.proj (a, x₁)).1 v = 1 := by
      have hsum := (ctx.proj (a, x₁)).2.1.2
      rw [Finset.sum_eq_add u v huv (fun w _ h => hzero w h.1 h.2)
        (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim)] at hsum
      exact hsum
    have hproj_uv : ∀ w : V, (ctx.proj (a, x₁)).1 w =
        if w = u then (ctx.proj (a, x₁)).1 u else if w = v then (ctx.proj (a, x₁)).1 v else 0 := by
      intro w; split_ifs with hwu hwv
      · rw [hwu]
      · rw [hwv]
      · exact hzero w hwu hwv
    let x0 : ℝ := if (ctx.vIdx u).1 < (ctx.vIdx v).1 then (ctx.proj (a, x₁)).1 v else (ctx.proj (a, x₁)).1 u
    have hx0 : x0 ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [x0]; split_ifs <;> constructor <;> linarith [(ctx.proj (a, x₁)).2.1.1 u, (ctx.proj (a, x₁)).2.1.1 v, hsum_uv]
    have hrel_step := ctx.triRel_step hcard eM a b ka kb x0 hx0 hab hsame
    have hx1_eq := ctx.edgePt_match_proj a ka huv hka ((ctx.proj (a, x₁)).2.1.1 u)
      ((ctx.proj (a, x₁)).2.1.1 v) hsum_uv x₁ hproj_uv
    have hx2_eq := ctx.edgePt_match_proj b kb huv hkb ((ctx.proj (a, x₁)).2.1.1 u)
      ((ctx.proj (a, x₁)).2.1.1 v) hsum_uv x₂ (fun w => by rw [← heq]; exact hproj_uv w)
    dsimp only at hrel_step hx1_eq hx2_eq
    rw [hx1_eq, hx2_eq] at hrel_step
    exact Relation.EqvGen.rel _ _ hrel_step

private lemma TriCtx.ps_valid {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    (ctx : TriCtx V F) : ValidMultiWord ctx.Ps := by
  refine ⟨by rw [ctx.Ps_len]; exact ctx.pos, ?_, fun l => ?_⟩
  · intro W hW
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hW
    rw [ctx.Ps_get ⟨a, ctx.Ps_len ▸ ha⟩]; simp [TriCtx.triWord]
  · by_cases hzero : multiLabelCount l ctx.Ps = 0
    · exact Or.inl hzero
    · right
      rw [multiLabelCount_eq_sum] at hzero ⊢
      obtain ⟨a', -, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzero
      let a₀ : Fin ctx.Fs.length := finCongr ctx.Ps_len a'
      have hPs_a' : ctx.Ps[a'] = ctx.triWord a₀ := ctx.Ps_get a₀
      have hex_k : ∃ k : Fin 3, hasLabel l (ctx.triEdge a₀ k) = true := by
        rw [hPs_a'] at ha_pos
        simp only [TriCtx.triWord, labelCount, List.countP_cons, List.countP_nil] at ha_pos
        by_cases h0 : hasLabel l (ctx.triEdge a₀ 0) = true
        · exact ⟨0, h0⟩
        · by_cases h1 : hasLabel l (ctx.triEdge a₀ 1) = true
          · exact ⟨1, h1⟩
          · by_cases h2 : hasLabel l (ctx.triEdge a₀ 2) = true
            · exact ⟨2, h2⟩
            · simp [h0, h1, h2] at ha_pos
      obtain ⟨k₀, hk₀⟩ := hex_k
      set u := ctx.vert a₀ k₀; set v := ctx.vert a₀ (k₀ + 1)
      have huv : u ≠ v := ctx.vert_ne_next a₀ k₀
      have hl_eq : ctx.eCode u v = l ∧ (F.filter fun t => u ∈ t ∧ v ∈ t).card = 2 := by
        dsimp [TriCtx.triEdge] at hk₀; split_ifs at hk₀ with h2
        · simp only [hasLabel, beq_iff_eq] at hk₀; exact ⟨hk₀, h2⟩
        · simp [hasLabel] at hk₀
      have hlc_one : ∀ a : Fin ctx.Fs.length,
          labelCount l (ctx.triWord a) = if u ∈ ctx.Fs[a] ∧ v ∈ ctx.Fs[a] then 1 else 0 := by
        intro a
        have hslot_iff : ∀ k : Fin 3, hasLabel l (ctx.triEdge a k) = true ↔
            (ctx.vert a k = u ∧ ctx.vert a (k + 1) = v) ∨ (ctx.vert a k = v ∧ ctx.vert a (k + 1) = u) := by
          intro k
          constructor
          · intro h
            dsimp [TriCtx.triEdge] at h; split_ifs at h
            · simp only [hasLabel, beq_iff_eq] at h
              exact (edgeCode_eq_iff ctx.vIdx).mp (h.trans hl_eq.1.symm)
            · simp [hasLabel] at h
          · intro hsame
            have hcode : ctx.eCode (ctx.vert a k) (ctx.vert a (k + 1)) = l :=
              ((edgeCode_eq_iff ctx.vIdx).mpr hsame).trans hl_eq.1
            have hcard_k : (F.filter fun t => ctx.vert a k ∈ t ∧ ctx.vert a (k + 1) ∈ t).card = 2 := by
              have heq_f : (F.filter fun t => ctx.vert a k ∈ t ∧ ctx.vert a (k + 1) ∈ t) =
                  (F.filter fun t => u ∈ t ∧ v ∈ t) := by
                ext t; simp only [Finset.mem_filter]
                rcases hsame with ⟨p1, p2⟩ | ⟨p1, p2⟩
                · rw [p1, p2]
                · rw [p1, p2]; tauto
              rw [heq_f]; exact hl_eq.2
            dsimp [TriCtx.triEdge]; rw [if_pos hcard_k]; simp [hasLabel, hcode]
        have hsum3 : labelCount l (ctx.triWord a) =
            (if hasLabel l (ctx.triEdge a 0) then 1 else 0) +
            (if hasLabel l (ctx.triEdge a 1) then 1 else 0) +
            (if hasLabel l (ctx.triEdge a 2) then 1 else 0) := by
          simp only [TriCtx.triWord, labelCount, List.countP_cons, List.countP_nil]
          cases hasLabel l (ctx.triEdge a 0) <;> cases hasLabel l (ctx.triEdge a 1) <;>
            cases hasLabel l (ctx.triEdge a 2) <;> rfl
        rw [hsum3]
        by_cases huv_a : u ∈ ctx.Fs[a] ∧ v ∈ ctx.Fs[a]
        · rw [if_pos huv_a]
          obtain ⟨k, hk⟩ := ctx.exists_slot a huv_a.1 huv_a.2 huv
          have huniq : ∀ j : Fin 3, hasLabel l (ctx.triEdge a j) = true ↔ j = k := fun j => by
            rw [hslot_iff j]
            constructor
            · intro hj
              have hne_all : ∀ p q : Fin 3, p ≠ q → ctx.vert a p ≠ ctx.vert a q :=
                fun p q hpq h => hpq (ctx.vert_inj a h)
              fin_cases k <;> fin_cases j <;> simp at hk hj ⊢ <;>
                rcases hk with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hj with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
                first | rfl | exact absurd (p1.trans q1.symm) (hne_all _ _ (by decide)) |
                  exact absurd (p1.trans q2.symm) (hne_all _ _ (by decide)) |
                  exact absurd (p2.trans q1.symm) (hne_all _ _ (by decide))
            · rintro rfl; exact hk
          fin_cases k <;> simp [huniq 0, huniq 1, huniq 2]
        · rw [if_neg huv_a]
          have hall : ∀ j : Fin 3, ¬(hasLabel l (ctx.triEdge a j) = true) := fun j hj => by
            rcases (hslot_iff j).mp hj with ⟨p1, p2⟩ | ⟨p1, p2⟩
            · exact huv_a ⟨p1 ▸ ctx.vert_mem a j, p2 ▸ ctx.vert_mem a (j + 1)⟩
            · exact huv_a ⟨p2 ▸ ctx.vert_mem a (j + 1), p1 ▸ ctx.vert_mem a j⟩
          simp [hall 0, hall 1, hall 2]
      have hsum_eq : ∑ c : Fin ctx.Ps.length, labelCount l ctx.Ps[c] =
          ∑ a : Fin ctx.Fs.length, if u ∈ ctx.Fs[a] ∧ v ∈ ctx.Fs[a] then 1 else 0 := by
        refine Fintype.sum_equiv (finCongr ctx.Ps_len) _ _ (fun c => ?_)
        have hc_eq : ctx.Ps[c] = ctx.triWord (finCongr ctx.Ps_len c) := by
          simpa using ctx.Ps_get (finCongr ctx.Ps_len c)
        rw [hc_eq, hlc_one]
      rw [hsum_eq, Finset.sum_boole, Nat.cast_id]
      have hbij : (Finset.univ.filter fun a : Fin ctx.Fs.length => u ∈ ctx.Fs[a] ∧ v ∈ ctx.Fs[a]).card =
          (F.filter fun t => u ∈ t ∧ v ∈ t).card := by
        refine Finset.card_bij (fun a _ => ctx.Fs[a]) ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_filter.mpr ⟨(ctx.mem_iff _).mp (List.getElem_mem a.2), (Finset.mem_filter.mp ha).2⟩
        · intro a₁ _ a₂ _ h; exact ctx.fs_inj h
        · intro t ht
          obtain ⟨htF, huv_t⟩ := Finset.mem_filter.mp ht
          obtain ⟨idx, hidx, ht_eq⟩ := List.mem_iff_getElem.mp ((ctx.mem_iff t).mpr htF)
          exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_eq.symm ▸ huv_t⟩, ht_eq⟩
      rw [hbij, hl_eq.2]

private lemma TriCtx.ps_connected {M V : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hcard : ∀ t ∈ F, t.card = 3) (eM : TriCarrier F ≃ₜ M)
    (ctx : TriCtx V F) : MultiConnected ctx.Ps := by
  intro a' b'
  let a : Fin ctx.Fs.length := finCongr ctx.Ps_len a'
  let b : Fin ctx.Fs.length := finCongr ctx.Ps_len b'
  have hdual := dual_connected hcard eM ctx.Fs[a] ((ctx.mem_iff _).mp (List.getElem_mem a.2))
    ctx.Fs[b] ((ctx.mem_iff _).mp (List.getElem_mem b.2))
  have hlift : ∀ t : Finset V, Relation.ReflTransGen (TriAdj F) ctx.Fs[a] t →
      ∀ c : Fin ctx.Fs.length, ctx.Fs[c] = t →
        Relation.ReflTransGen (MultiAdj ctx.Ps) a' (finCongr ctx.Ps_len.symm c) := by
    intro t ht
    induction ht with
    | refl =>
      intro c hca
      have hEq : c = a := ctx.fs_inj hca; subst hEq
      simpa [a] using Relation.ReflTransGen.refl
    | @tail t₁ t₂ _ hstep ih =>
      rcases hstep with ⟨ht₁F, _, h2⟩
      intro c hct₂
      obtain ⟨i₁, hi₁, ht₁_eq⟩ := List.mem_iff_getElem.mp ((ctx.mem_iff t₁).mpr ht₁F)
      let c₁ : Fin ctx.Fs.length := ⟨i₁, hi₁⟩
      have h1 := ih c₁ ht₁_eq
      by_cases hceq : c₁ = c
      · subst hceq; exact h1
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (t₁ ∩ t₂).card)
      have hu1 : u ∈ ctx.Fs[c₁] := ht₁_eq.symm ▸ (Finset.mem_inter.mp hu).1
      have hv1 : v ∈ ctx.Fs[c₁] := ht₁_eq.symm ▸ (Finset.mem_inter.mp hv).1
      have hu2 : u ∈ ctx.Fs[c] := hct₂.symm ▸ (Finset.mem_inter.mp hu).2
      have hv2 : v ∈ ctx.Fs[c] := hct₂.symm ▸ (Finset.mem_inter.mp hv).2
      have hcard2 : (F.filter fun t => u ∈ t ∧ v ∈ t).card = 2 := by
        have hle := edgeTris_card_le_two hcard eM huv
        have hne : ctx.Fs[c₁] ≠ ctx.Fs[c] := fun h => hceq (ctx.fs_inj h)
        have hsub : ({ctx.Fs[c₁], ctx.Fs[c]} : Finset (Finset V)) ⊆ F.filter fun t => u ∈ t ∧ v ∈ t := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(ctx.mem_iff _).mp (List.getElem_mem c₁.2), hu1, hv1⟩
          · exact Finset.mem_filter.mpr ⟨(ctx.mem_iff _).mp (List.getElem_mem c.2), hu2, hv2⟩
        have hge : 2 ≤ (F.filter fun t => u ∈ t ∧ v ∈ t).card := by
          calc 2 = ({ctx.Fs[c₁], ctx.Fs[c]} : Finset (Finset V)).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hsub
        omega
      have hhas : ∀ d : Fin ctx.Fs.length, u ∈ ctx.Fs[d] → v ∈ ctx.Fs[d] →
          1 ≤ labelCount (ctx.eCode u v) ctx.Ps[finCongr ctx.Ps_len.symm d] := by
        intro d hud hvd
        obtain ⟨kd, hkd⟩ := ctx.exists_slot d hud hvd huv
        have hcode_d : ctx.eCode (ctx.vert d kd) (ctx.vert d (kd + 1)) = ctx.eCode u v :=
          (edgeCode_eq_iff ctx.vIdx).mpr hkd
        have hcard_d : (F.filter fun t => ctx.vert d kd ∈ t ∧ ctx.vert d (kd + 1) ∈ t).card = 2 := by
          have heq_f : (F.filter fun t => ctx.vert d kd ∈ t ∧ ctx.vert d (kd + 1) ∈ t) =
              (F.filter fun t => u ∈ t ∧ v ∈ t) := by
            ext t; simp only [Finset.mem_filter]
            rcases hkd with ⟨p1, p2⟩ | ⟨p1, p2⟩
            · rw [p1, p2]
            · rw [p1, p2]; tauto
          rw [heq_f]; exact hcard2
        have hmem_e : ctx.triEdge d kd ∈ ctx.triWord d := by fin_cases kd <;> simp [TriCtx.triWord]
        have hhl : hasLabel (ctx.eCode u v) (ctx.triEdge d kd) = true := by
          dsimp [TriCtx.triEdge]; rw [if_pos hcard_d]; simp [hasLabel, hcode_d]
        rw [show ctx.Ps[finCongr ctx.Ps_len.symm d] = ctx.triWord d from ctx.Ps_get d]
        exact List.countP_pos_iff.mpr ⟨ctx.triEdge d kd, hmem_e, hhl⟩
      exact h1.tail ⟨ctx.eCode u v, hhas c₁ hu1 hv1, hhas c hu2 hv2⟩
  simpa [b] using hlift ctx.Fs[b] hdual b rfl

private lemma exists_polySpace_of_tri {M V : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [Fintype V] [DecidableEq V] {F : Finset (Finset V)} (hcard : ∀ t ∈ F, t.card = 3)
    (eM : TriCarrier F ≃ₜ M) :
    ∃ W : List PolyEdge, ValidWord W ∧ Nonempty (TriCarrier F ≃ₜ PolySpace W) := by
  have hF_ne : F.Nonempty := tri_nonempty_of_homeo eM
  let ctx : TriCtx V F :=
    { Fs := F.toList
      nodup := Finset.nodup_toList F
      mem_iff := fun _ => Finset.mem_toList
      pos := by obtain ⟨t, ht⟩ := hF_ne; exact List.length_pos_of_mem (Finset.mem_toList.mpr ht)
      vEq := fun a => (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe]; exact hcard _ (Finset.mem_toList.mp (List.getElem_mem a.2)))).symm
      vIdx := Fintype.equivFin V }
  have hTriCarrier_quot : Quot ctx.triRel ≃ₜ TriCarrier F :=
    quotHomeoOfSurj ctx.proj ctx.proj_cont ctx.proj_surj fun p q =>
      ⟨ctx.triRel_complete hcard eM, fun h => by
        induction h with
        | rel _ _ hr => exact ctx.triRel_sound hr
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2⟩
  have hQuot_multi : Quot ctx.triRel ≃ₜ MultiPolySpace ctx.Ps :=
    quotHomeoOfHomeo ctx.eDisk (fun _ _ h => Relation.EqvGen.rel _ _ h)
      (fun a b h => by
        refine Relation.EqvGen.rel _ _ ?_
        change MultiWordRel ctx.Ps (ctx.eDisk (ctx.eDisk.symm a)) (ctx.eDisk (ctx.eDisk.symm b))
        rwa [ctx.eDisk.apply_symm_apply, ctx.eDisk.apply_symm_apply])
  obtain ⟨W, hW_valid, ⟨heW⟩⟩ := multiPoly_assemble ctx.Ps ctx.ps_valid (ctx.ps_connected hcard eM)
  exact ⟨W, hW_valid, ⟨hTriCarrier_quot.symm.trans (hQuot_multi.trans heW)⟩⟩

end SpanningTreeAssembly

private def peToSum : PolyEdge → ℕ × Bool ⊕ ℕ
  | .pair l d => .inl (l, d)
  | .free k => .inr k

private def sumToPe : ℕ × Bool ⊕ ℕ → PolyEdge
  | .inl (l, d) => .pair l d
  | .inr k => .free k

private lemma peToSum_sumToPe (e : ℕ × Bool ⊕ ℕ) : peToSum (sumToPe e) = e := by rcases e with ⟨l, d⟩ | k <;> rfl

private lemma map_peToSum_sumToPe (S : List (ℕ × Bool ⊕ ℕ)) : (S.map sumToPe).map peToSum = S := by
  rw [List.map_map]; simp [Function.comp_def, peToSum_sumToPe]

private def sumLC (l : ℕ) (S : List (ℕ × Bool ⊕ ℕ)) : ℕ :=
  S.countP fun | .inl (k, _) => k == l | .inr _ => false

private lemma sumLC_map_peToSum (l : ℕ) (W : List PolyEdge) :
    sumLC l (W.map peToSum) = labelCount l W := by
  dsimp [sumLC, labelCount]; rw [List.countP_map]; congr 1; funext e; cases e <;> rfl

private lemma labelCount_map_sumToPe (l : ℕ) (S : List (ℕ × Bool ⊕ ℕ)) :
    labelCount l (S.map sumToPe) = sumLC l S := by
  dsimp [sumLC, labelCount]; rw [List.countP_map]; congr 1; funext e; rcases e with ⟨k, d⟩ | k <;> rfl

private def sumWR (S : List (ℕ × Bool ⊕ ℕ)) (u v : Disk) : Prop :=
  ∃ (i j : Fin S.length) (l : ℕ) (a b : Bool) (x : ℝ), i ≠ j ∧
    S[i] = .inl (l, a) ∧ S[j] = .inl (l, b) ∧ x ∈ Icc (0 : ℝ) 1 ∧
    u = bdyPt (((i.1 : ℝ) + if a then x else 1 - x) / S.length) ∧
    v = bdyPt (((j.1 : ℝ) + if b then x else 1 - x) / S.length)

private noncomputable def polySpace_homeo_sum (W : List PolyEdge) :
    PolySpace W ≃ₜ Quot (sumWR (W.map peToSum)) := by
  have hlen : (W.map peToSum).length = W.length := List.length_map peToSum
  refine quotHomeoOfEqvGen ?_ ?_
  · rintro u v ⟨i, j, l, a, b, x, hij, hi, hj, hx, rfl, rfl⟩
    let i' : Fin (W.map peToSum).length := finCongr hlen.symm i
    let j' : Fin (W.map peToSum).length := finCongr hlen.symm j
    have hi' : (W.map peToSum)[i'] = .inl (l, a) := by
      have h0 : (W.map peToSum)[i.1]'(by rw [hlen]; exact i.2) = peToSum W[i.1] := List.getElem_map peToSum
      exact h0.trans (by change peToSum W[i] = _; rw [hi]; rfl)
    have hj' : (W.map peToSum)[j'] = .inl (l, b) := by
      have h0 : (W.map peToSum)[j.1]'(by rw [hlen]; exact j.2) = peToSum W[j.1] := List.getElem_map peToSum
      exact h0.trans (by change peToSum W[j] = _; rw [hj]; rfl)
    refine Relation.EqvGen.rel _ _ ⟨i', j', l, a, b, x,
      fun h => hij ((finCongr hlen.symm).injective h), hi', hj', hx,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl,
      bdyPt_edgeParam_congr hlen.symm rfl rfl rfl⟩
  · rintro u v ⟨i', j', l, a, b, x, hij, hi', hj', hx, rfl, rfl⟩
    let i : Fin W.length := finCongr hlen i'
    let j : Fin W.length := finCongr hlen j'
    have hi : W[i] = .pair l a := by
      have h0 : peToSum W[i] = .inl (l, a) := by simpa [i, List.getElem_map] using hi'
      cases h : W[i] with
      | pair l' a' => rw [h] at h0; simp [peToSum] at h0; exact congrArg₂ PolyEdge.pair h0.1 h0.2
      | free _ => rw [h] at h0; simp [peToSum] at h0
    have hj : W[j] = .pair l b := by
      have h0 : peToSum W[j] = .inl (l, b) := by simpa [j, List.getElem_map] using hj'
      cases h : W[j] with
      | pair l' b' => rw [h] at h0; simp [peToSum] at h0; exact congrArg₂ PolyEdge.pair h0.1 h0.2
      | free _ => rw [h] at h0; simp [peToSum] at h0
    refine Relation.EqvGen.rel _ _ ⟨i, j, l, a, b, x,
      fun h => hij ((finCongr hlen).injective h), hi, hj, hx,
      bdyPt_edgeParam_congr hlen rfl rfl rfl,
      bdyPt_edgeParam_congr hlen rfl rfl rfl⟩

private noncomputable def sumSpace_homeo_poly (S : List (ℕ × Bool ⊕ ℕ)) :
    Quot (sumWR S) ≃ₜ PolySpace (S.map sumToPe) := by
  have h := (polySpace_homeo_sum (S.map sumToPe)).symm
  rw [map_peToSum_sumToPe] at h
  exact h

end TriangulatedSurfaceClassification

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H1 := by
  intro M _ _ _ _ _ _ V _ _ F hcard ⟨eM⟩
  obtain ⟨W, hV, ⟨heW⟩⟩ := TriangulatedSurfaceClassification.exists_polySpace_of_tri hcard eM
  refine ⟨W.map TriangulatedSurfaceClassification.peToSum, by simpa using hV.1, fun l => ?_,
    ⟨eM.symm.trans (heW.trans (TriangulatedSurfaceClassification.polySpace_homeo_sum W))⟩⟩
  change TriangulatedSurfaceClassification.sumLC l (W.map TriangulatedSurfaceClassification.peToSum) = 0 ∨
    TriangulatedSurfaceClassification.sumLC l (W.map TriangulatedSurfaceClassification.peToSum) = 2
  rw [TriangulatedSurfaceClassification.sumLC_map_peToSum]
  exact hV.2 l
