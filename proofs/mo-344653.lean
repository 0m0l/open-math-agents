import OMAStatements.S_mo_344653
import Mathlib

-- Credit: @dynamicwebpaige

namespace MO344653

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ## Section 1: Deterministic Path Properties and Order-Equivalence -/

/-- Rational-interval maximum and minimum of a path `b : ℝ≥0 → ℝ`. -/
noncomputable def pathMax (b : ℝ≥0 → ℝ) (p q : ℚ≥0) : ℝ :=
  sSup (b '' Set.Icc (p : ℝ≥0) (q : ℝ≥0))

noncomputable def pathMin (b : ℝ≥0 → ℝ) (p q : ℚ≥0) : ℝ :=
  sInf (b '' Set.Icc (p : ℝ≥0) (q : ℝ≥0))

/-- Deterministic regularity properties satisfied almost surely by Brownian paths. -/
def PathGood (b : ℝ≥0 → ℝ) : Prop :=
  Continuous b ∧
  (∀ p q : ℚ≥0, p < q → b p ≠ b q) ∧
  (∀ p₁ q₁ p₂ q₂ : ℚ≥0, p₁ < q₁ → q₁ < p₂ → p₂ < q₂ →
    pathMax b p₁ q₁ ≠ pathMax b p₂ q₂ ∧
    pathMin b p₁ q₁ ≠ pathMin b p₂ q₂ ∧
    pathMax b p₁ q₁ ≠ pathMin b p₂ q₂ ∧
    pathMin b p₁ q₁ ≠ pathMax b p₂ q₂) ∧
  (∀ p q : ℚ≥0, p < q →
    (∃ r₁ r₂ r₃ : ℚ≥0, p < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < q ∧
      b r₁ < b r₂ ∧ b r₃ < b r₂) ∧
    (∃ r₁ r₂ r₃ : ℚ≥0, p < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < q ∧
      b r₂ < b r₁ ∧ b r₂ < b r₃)) ∧
  (∀ M : ℕ, (∃ q : ℚ≥0, (M : ℝ) ≤ b q) ∧ (∃ q : ℚ≥0, b q ≤ -(M : ℝ)))

lemma pathMax_neg (b : ℝ≥0 → ℝ) (p q : ℚ≥0) :
    pathMax (fun t => -b t) p q = -pathMin b p q := by
  unfold pathMax pathMin
  have hset : (fun t => -b t) '' Set.Icc (p : ℝ≥0) (q : ℝ≥0) =
      -(b '' Set.Icc (p : ℝ≥0) (q : ℝ≥0)) := by
    ext x
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, by linarith⟩
  rw [hset, Real.sSup_neg]

lemma pathMin_neg (b : ℝ≥0 → ℝ) (p q : ℚ≥0) :
    pathMin (fun t => -b t) p q = -pathMax b p q := by
  unfold pathMax pathMin
  have hset : (fun t => -b t) '' Set.Icc (p : ℝ≥0) (q : ℝ≥0) =
      -(b '' Set.Icc (p : ℝ≥0) (q : ℝ≥0)) := by
    ext x
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, by linarith⟩
  rw [hset, Real.sInf_neg]

lemma PathGood.neg {b : ℝ≥0 → ℝ} (hb : PathGood b) : PathGood (fun t => -b t) := by
  rcases hb with ⟨hcont, hne, hdist, hloc, hunb⟩
  refine ⟨hcont.neg, ?_, ?_, ?_, ?_⟩
  · intro p q hpq h
    exact hne p q hpq (neg_inj.mp h)
  · intro p₁ q₁ p₂ q₂ h1 h2 h3
    rcases hdist p₁ q₁ p₂ q₂ h1 h2 h3 with ⟨hMM, hmm, hMm, hmM⟩
    simp only [pathMax_neg, pathMin_neg, ne_eq, neg_inj]
    exact ⟨hmm, hMM, hmM, hMm⟩
  · intro p q hpq
    rcases hloc p q hpq with ⟨hmax, hmin⟩
    refine ⟨?_, ?_⟩
    · rcases hmin with ⟨r₁, r₂, r₃, h1, h2, h3, h4, ha, hc⟩
      exact ⟨r₁, r₂, r₃, h1, h2, h3, h4, neg_lt_neg ha, neg_lt_neg hc⟩
    · rcases hmax with ⟨r₁, r₂, r₃, h1, h2, h3, h4, ha, hc⟩
      exact ⟨r₁, r₂, r₃, h1, h2, h3, h4, neg_lt_neg ha, neg_lt_neg hc⟩
  · intro M
    rcases hunb M with ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
    exact ⟨⟨q₂, by linarith⟩, ⟨q₁, by linarith⟩⟩

/-- Density of `ℚ≥0` inside `ℝ≥0`: any open interval `(a, b)` in `ℝ≥0` contains a rational. -/
lemma exists_nnrat_between {a b : ℝ≥0} (hab : a < b) :
    ∃ r : ℚ≥0, a < (r : ℝ≥0) ∧ (r : ℝ≥0) < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < (b : ℝ) from hab)
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt a.coe_nonneg h1
    exact_mod_cast this.le
  refine ⟨⟨q, hq0⟩, ?_, ?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- A continuous injective function on an interval `Set.Icc a b` in `ℝ` with `g a < g b` is
strictly monotone on `Set.Icc a b`. -/
lemma continuousOn_injOn_strictMonoOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hinj : Set.InjOn g (Set.Icc a b))
    (hlt : g a < g b) : StrictMonoOn g (Set.Icc a b) := by
  intro x hx y hy hxy
  have hab' : a < b := lt_of_le_of_lt hx.1 (hxy.trans_le hy.2)
  by_contra hge
  have hyx : g y < g x := lt_of_le_of_ne (not_lt.mp hge)
    (fun h => hxy.ne (hinj hy hx h).symm)
  by_cases hax : a < x
  · by_cases hga : g a < g x
    · let m := max (g a) (g y)
      have hm1 : m ∈ Set.Icc (g a) (g x) := ⟨le_max_left _ _, max_le hga.le hyx.le⟩
      have hm2 : m ∈ Set.Icc (g y) (g x) := ⟨le_max_right _ _, max_le hga.le hyx.le⟩
      have hsub1 : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      have hsub2 : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
      obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hax.le (hg.mono hsub1) hm1
      obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc' hxy.le (hg.mono hsub2) hm2
      have huv : u = v := hinj (hsub1 hu) (hsub2 hv) (hgu.trans hgv.symm)
      have hux : u = x := le_antisymm hu.2 (huv ▸ hv.1)
      have hmx : m = g x := hgu.symm.trans (congrArg g hux)
      have : m < g x := max_lt hga hyx
      linarith
    · have hxa : g x < g a := lt_of_le_of_ne (not_lt.mp hga)
        (fun h => hax.ne' (hinj hx ⟨le_rfl, hab'.le⟩ h))
      have hsub2 : Set.Icc y b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hy.1
      have hmem : g a ∈ Set.Icc (g y) (g b) := ⟨(hyx.trans hxa).le, hlt.le⟩
      obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc hy.2 (hg.mono hsub2) hmem
      have hva : v = a := hinj (hsub2 hv) ⟨le_rfl, hab'.le⟩ hgv
      linarith [hv.1, hax, hxy]
  · have hxa : x = a := le_antisymm (not_lt.mp hax) hx.1
    rw [hxa] at hyx hxy
    have hsub : Set.Icc y b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hy.1
    have hmem : g a ∈ Set.Icc (g y) (g b) := ⟨hyx.le, hlt.le⟩
    obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc hy.2 (hg.mono hsub) hmem
    have hva : v = a := hinj (hsub hv) ⟨le_rfl, hab'.le⟩ hgv
    linarith [hv.1, hxy]

/-- A continuous injective function on an interval `Set.Icc a b` in `ℝ` is strictly monotone or
strictly antitone. -/
lemma continuousOn_injOn_strictMonoOn_or_strictAntiOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hinj : Set.InjOn g (Set.Icc a b)) :
    StrictMonoOn g (Set.Icc a b) ∨ StrictAntiOn g (Set.Icc a b) := by
  by_cases hab : a < b
  · have hne : g a ≠ g b := fun h => hab.ne (hinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (continuousOn_injOn_strictMonoOn hg hinj hlt)
    · right
      have hmono : StrictMonoOn (fun t => -g t) (Set.Icc a b) :=
        continuousOn_injOn_strictMonoOn hg.neg
          (fun u hu v hv h => hinj hu hv (neg_inj.mp h)) (neg_lt_neg hgt)
      intro x hx y hy hxy
      exact neg_lt_neg_iff.mp (hmono hx hy hxy)
  · left
    intro x hx y hy hxy
    linarith [hx.1, hy.2]

/-- A continuous reduction `f` between nonconstant continuous paths `b₁, b₂` induces an order
equivalence (up to negating `b₂`). -/
lemma order_equiv_or_anti {b₁ b₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0}
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (hf : Continuous f)
    (hnc : b₁ 0 ≠ b₁ 1)
    (heq : ∀ t s : ℝ≥0, b₁ t = b₁ s ↔ b₂ (f t) = b₂ (f s)) :
    (∀ t s : ℝ≥0, b₁ t ≤ b₁ s ↔ b₂ (f t) ≤ b₂ (f s)) ∨
    (∀ t s : ℝ≥0, b₁ t ≤ b₁ s ↔ (-b₂ (f t)) ≤ (-b₂ (f s))) := by
  classical
  let g : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.range b₁ then b₂ (f hx.choose) else 0
  have hg_app : ∀ t : ℝ≥0, g (b₁ t) = b₂ (f t) := by
    intro t
    have hmem : b₁ t ∈ Set.range b₁ := ⟨t, rfl⟩
    simp only [g, dif_pos hmem]
    exact (heq hmem.choose t).mp hmem.choose_spec
  have hg_inj : Set.InjOn g (Set.range b₁) := by
    rintro x ⟨t, rfl⟩ y ⟨s, rfl⟩ h
    rw [hg_app, hg_app] at h
    exact (heq t s).mpr h
  have hg_mono_on : ∀ T : ℝ≥0, ∃ m M : ℝ,
      b₁ '' Set.Icc (0 : ℝ≥0) T = Set.Icc m M ∧
      (StrictMonoOn g (Set.Icc m M) ∨ StrictAntiOn g (Set.Icc m M)) := by
    intro T
    have hK : IsCompact (Set.Icc (0 : ℝ≥0) T) := isCompact_Icc
    have hKc : IsConnected (Set.Icc (0 : ℝ≥0) T) := isConnected_Icc (zero_le : (0 : ℝ≥0) ≤ T)
    have himg_comp : IsCompact (b₁ '' Set.Icc (0 : ℝ≥0) T) := hK.image hb₁
    have himg_conn : IsConnected (b₁ '' Set.Icc (0 : ℝ≥0) T) := hKc.image b₁ hb₁.continuousOn
    obtain ⟨t_min, ht_min, hmin⟩ := himg_comp.exists_isLeast himg_conn.nonempty
    obtain ⟨t_max, ht_max, hmax⟩ := himg_comp.exists_isGreatest himg_conn.nonempty
    have himg_eq : b₁ '' Set.Icc (0 : ℝ≥0) T = Set.Icc t_min t_max := by
      apply Set.Subset.antisymm
      · intro x hx
        exact ⟨hmin hx, hmax hx⟩
      · exact himg_conn.Icc_subset ht_min ht_max
    refine ⟨t_min, t_max, himg_eq, ?_⟩
    have hg_cont : ContinuousOn g (Set.Icc t_min t_max) := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [continuous_iff_isClosed]
      intro C hC
      have hpre : Set.Icc t_min t_max ∩ g ⁻¹' C =
          b₁ '' (Set.Icc (0 : ℝ≥0) T ∩ (fun t => b₂ (f t)) ⁻¹' C) := by
        ext x
        constructor
        · rintro ⟨hx, hgx⟩
          rw [← himg_eq] at hx
          rcases hx with ⟨t, ht, rfl⟩
          refine ⟨t, ⟨ht, ?_⟩, rfl⟩
          simpa [Set.mem_preimage, hg_app] using hgx
        · rintro ⟨t, ⟨ht, hft⟩, rfl⟩
          refine ⟨himg_eq ▸ ⟨t, ht, rfl⟩, ?_⟩
          simpa [Set.mem_preimage, hg_app] using hft
      have hcl_sub : IsClosed (Set.Icc (0 : ℝ≥0) T ∩ (fun t => b₂ (f t)) ⁻¹' C) :=
        isClosed_Icc.inter (hC.preimage (hb₂.comp hf))
      have hcomp_sub : IsCompact (Set.Icc (0 : ℝ≥0) T ∩ (fun t => b₂ (f t)) ⁻¹' C) :=
        hK.of_isClosed_subset hcl_sub Set.inter_subset_left
      have hcl_img : IsClosed (Set.Icc t_min t_max ∩ g ⁻¹' C) := by
        rw [hpre]
        exact (hcomp_sub.image hb₁).isClosed
      have hsub_eq : (Set.domRestrict (Set.Icc t_min t_max) g) ⁻¹' C =
          Subtype.val ⁻¹' (Set.Icc t_min t_max ∩ g ⁻¹' C) := by
        ext ⟨x, hx⟩
        simp [Set.domRestrict]
      rw [hsub_eq]
      exact hcl_img.preimage continuous_subtype_val
    have hsub_range : Set.Icc t_min t_max ⊆ Set.range b₁ := by
      rw [← himg_eq]
      exact Set.image_subset_range _ _
    exact continuousOn_injOn_strictMonoOn_or_strictAntiOn hg_cont (hg_inj.mono hsub_range)
  rcases hg_mono_on 1 with ⟨m₁, M₁, himg₁, hsign₁⟩
  have h0_mem : b₁ 0 ∈ Set.Icc m₁ M₁ := himg₁ ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h1_mem : b₁ 1 ∈ Set.Icc m₁ M₁ := himg₁ ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rcases hsign₁ with hmono₁ | hanti₁
  · left
    intro t s
    let T : ℝ≥0 := max 1 (max t s)
    rcases hg_mono_on T with ⟨mT, MT, himgT, hsignT⟩
    have hsub1T : Set.Icc m₁ M₁ ⊆ Set.Icc mT MT := by
      rw [← himg₁, ← himgT]
      exact Set.image_mono (Set.Icc_subset_Icc_right (le_max_left 1 _))
    have ht_mem : b₁ t ∈ Set.Icc mT MT :=
      himgT ▸ ⟨t, ⟨zero_le, le_trans (le_max_left t s) (le_max_right 1 _)⟩, rfl⟩
    have hs_mem : b₁ s ∈ Set.Icc mT MT :=
      himgT ▸ ⟨s, ⟨zero_le, le_trans (le_max_right t s) (le_max_right 1 _)⟩, rfl⟩
    have hmonoT : StrictMonoOn g (Set.Icc mT MT) := by
      rcases hsignT with h | h
      · exact h
      · exfalso
        rcases lt_or_gt_of_ne hnc with h01 | h10
        · linarith [hmono₁ h0_mem h1_mem h01, h (hsub1T h0_mem) (hsub1T h1_mem) h01]
        · linarith [hmono₁ h1_mem h0_mem h10, h (hsub1T h1_mem) (hsub1T h0_mem) h10]
    rw [← hg_app t, ← hg_app s]
    exact (hmonoT.le_iff_le ht_mem hs_mem).symm
  · right
    intro t s
    let T : ℝ≥0 := max 1 (max t s)
    rcases hg_mono_on T with ⟨mT, MT, himgT, hsignT⟩
    have hsub1T : Set.Icc m₁ M₁ ⊆ Set.Icc mT MT := by
      rw [← himg₁, ← himgT]
      exact Set.image_mono (Set.Icc_subset_Icc_right (le_max_left 1 _))
    have ht_mem : b₁ t ∈ Set.Icc mT MT :=
      himgT ▸ ⟨t, ⟨zero_le, le_trans (le_max_left t s) (le_max_right 1 _)⟩, rfl⟩
    have hs_mem : b₁ s ∈ Set.Icc mT MT :=
      himgT ▸ ⟨s, ⟨zero_le, le_trans (le_max_right t s) (le_max_right 1 _)⟩, rfl⟩
    have hantiT : StrictAntiOn g (Set.Icc mT MT) := by
      rcases hsignT with h | h
      · exfalso
        rcases lt_or_gt_of_ne hnc with h01 | h10
        · linarith [hanti₁ h0_mem h1_mem h01, h (hsub1T h0_mem) (hsub1T h1_mem) h01]
        · linarith [hanti₁ h1_mem h0_mem h10, h (hsub1T h1_mem) (hsub1T h0_mem) h10]
      · exact h
    rw [← hg_app t, ← hg_app s, neg_le_neg_iff]
    exact (hantiT.le_iff_ge hs_mem ht_mem).symm

/-- For good paths `b₁, b₂`, any continuous order-preserving reduction `f : ℝ≥0 → ℝ≥0` is
strictly increasing and tends to `∞`. -/
lemma f_strictMono_tendsto_atTop {b₁ b₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0}
    (hb₁ : PathGood b₁) (hb₂ : PathGood b₂) (hf : Continuous f)
    (hord : ∀ t s : ℝ≥0, b₁ t ≤ b₁ s ↔ b₂ (f t) ≤ b₂ (f s)) :
    StrictMono f ∧ Tendsto f atTop atTop := by
  have heq : ∀ t s : ℝ≥0, b₁ t = b₁ s ↔ b₂ (f t) = b₂ (f s) := fun t s => by
    simp only [le_antisymm_iff, hord]
  -- Step 1: f is injective
  have hfinj : Function.Injective f := by
    by_contra hni
    rw [Function.Injective] at hni
    push Not at hni
    obtain ⟨a₀, b₀, hfab₀, hne⟩ := hni
    wlog hab : a₀ < b₀ generalizing a₀ b₀
    · exact this b₀ a₀ hfab₀.symm hne.symm (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
    have hnotconst : ∃ x ∈ Set.Icc a₀ b₀, f x ≠ f a₀ := by
      obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_nnrat_between hab
      obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_nnrat_between hr₁b
      have h12 : (r₁ : ℝ≥0) < (r₂ : ℝ≥0) := hr₂a
      have hq12 : r₁ < r₂ := by exact_mod_cast h12
      have hne12 : b₁ r₁ ≠ b₁ r₂ := hb₁.2.1 r₁ r₂ hq12
      have hfne12 : f r₁ ≠ f r₂ := fun h => hne12 ((heq r₁ r₂).mpr (congrArg b₂ h))
      by_cases h1 : f r₁ = f a₀
      · exact ⟨r₂, ⟨(hr₁a.trans hr₂a).le, hr₂b.le⟩, fun h2 => hfne12 (h1.trans h2.symm)⟩
      · exact ⟨r₁, ⟨hr₁a.le, hr₁b.le⟩, h1⟩
    have hK : IsCompact (Set.Icc a₀ b₀) := isCompact_Icc
    have hKne : (Set.Icc a₀ b₀).Nonempty := ⟨a₀, le_rfl, hab.le⟩
    obtain ⟨c_max, hc_max_mem, hc_max⟩ := hK.exists_isMaxOn hKne hf.continuousOn
    obtain ⟨c_min, hc_min_mem, hc_min⟩ := hK.exists_isMinOn hKne hf.continuousOn
    have hcontra_interval : ∀ (c : ℝ≥0), a₀ < c → c < b₀ →
        ∀ (u v : ℝ≥0), u < v →
        (∀ y ∈ Set.Icc u v, (∃ t₁ ∈ Set.Ioo a₀ c, f t₁ = y) ∧ (∃ t₂ ∈ Set.Ioo c b₀, f t₂ = y)) →
        False := by
      intro c hac hcb u v huv hreach
      obtain ⟨p, hpu, hpv⟩ := exists_nnrat_between huv
      obtain ⟨q, hqp, hqv⟩ := exists_nnrat_between hpv
      have hpq : p < q := by exact_mod_cast hqp
      obtain ⟨r₁, r₂, r₃, hpr₁, hr₁₂, hr₂₃, hr₃q, hbr₁, hbr₃⟩ := (hb₂.2.2.2.1 p q hpq).1
      have hr₁₃ : (r₁ : ℝ≥0) ≤ (r₃ : ℝ≥0) := by exact_mod_cast (hr₁₂.trans hr₂₃).le
      obtain ⟨y, hy_mem, hy_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨(r₁ : ℝ≥0), le_rfl, hr₁₃⟩ hb₂.1.continuousOn
      have h2mem : (r₂ : ℝ≥0) ∈ Set.Icc (r₁ : ℝ≥0) (r₃ : ℝ≥0) :=
        ⟨by exact_mod_cast hr₁₂.le, by exact_mod_cast hr₂₃.le⟩
      have h2le : b₂ r₂ ≤ b₂ y := hy_max h2mem
      have hy_gt1 : (r₁ : ℝ≥0) < y := by
        refine lt_of_le_of_ne hy_mem.1 ?_
        intro heqy
        rw [← heqy] at h2le
        linarith
      have hy_lt3 : y < (r₃ : ℝ≥0) := by
        refine lt_of_le_of_ne hy_mem.2 ?_
        intro heqy
        rw [heqy] at h2le
        linarith
      have hy_uv : y ∈ Set.Icc u v := by
        have h1 : (p : ℝ≥0) < (r₁ : ℝ≥0) := by exact_mod_cast hpr₁
        have h2 : (r₃ : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast hr₃q
        exact ⟨(hpu.trans (h1.trans hy_gt1)).le, (hy_lt3.trans (h2.trans hqv)).le⟩
      obtain ⟨⟨t₁, ht₁_mem, hft₁⟩, ⟨t₂, ht₂_mem, hft₂⟩⟩ := hreach y hy_uv
      have hopen : IsOpen (f ⁻¹' Set.Ioo (r₁ : ℝ≥0) (r₃ : ℝ≥0)) :=
        isOpen_Ioo.preimage hf
      have ht₁_in : t₁ ∈ f ⁻¹' Set.Ioo (r₁ : ℝ≥0) (r₃ : ℝ≥0) ∩ Set.Ioo a₀ c :=
        ⟨by simp [hft₁, hy_gt1, hy_lt3], ht₁_mem⟩
      have ht₂_in : t₂ ∈ f ⁻¹' Set.Ioo (r₁ : ℝ≥0) (r₃ : ℝ≥0) ∩ Set.Ioo c b₀ :=
        ⟨by simp [hft₂, hy_gt1, hy_lt3], ht₂_mem⟩
      have hnhds₁ : f ⁻¹' Set.Ioo (r₁ : ℝ≥0) (r₃ : ℝ≥0) ∩ Set.Ioo a₀ c ∈ 𝓝 t₁ :=
        (hopen.inter isOpen_Ioo).mem_nhds ht₁_in
      have hnhds₂ : f ⁻¹' Set.Ioo (r₁ : ℝ≥0) (r₃ : ℝ≥0) ∩ Set.Ioo c b₀ ∈ 𝓝 t₂ :=
        (hopen.inter isOpen_Ioo).mem_nhds ht₂_in
      obtain ⟨α₁, β₁, ⟨hα₁, hβ₁⟩, hsub₁⟩ := (mem_nhds_iff_exists_Ioo_subset'
        ⟨a₀, ht₁_mem.1⟩ ⟨c, ht₁_mem.2⟩).mp hnhds₁
      obtain ⟨α₂, β₂, ⟨hα₂, hβ₂⟩, hsub₂⟩ := (mem_nhds_iff_exists_Ioo_subset'
        ⟨c, ht₂_mem.1⟩ ⟨b₀, ht₂_mem.2⟩).mp hnhds₂
      obtain ⟨p₁, hp₁_lo, hp₁_hi⟩ := exists_nnrat_between hα₁
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_nnrat_between hβ₁
      obtain ⟨p₂, hp₂_lo, hp₂_hi⟩ := exists_nnrat_between hα₂
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_nnrat_between hβ₂
      have hIcc1_sub : Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0) ⊆
          f ⁻¹' Set.Ioo (r₁ : ℝ≥0) (r₃ : ℝ≥0) ∩ Set.Ioo a₀ c := by
        intro t ht
        exact hsub₁ ⟨hp₁_lo.trans_le ht.1, ht.2.trans_lt hq₁_hi⟩
      have hIcc2_sub : Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0) ⊆
          f ⁻¹' Set.Ioo (r₁ : ℝ≥0) (r₃ : ℝ≥0) ∩ Set.Ioo c b₀ := by
        intro t ht
        exact hsub₂ ⟨hp₂_lo.trans_le ht.1, ht.2.trans_lt hq₂_hi⟩
      have ht₁_Icc : t₁ ∈ Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0) := ⟨hp₁_hi.le, hq₁_lo.le⟩
      have ht₂_Icc : t₂ ∈ Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0) := ⟨hp₂_hi.le, hq₂_lo.le⟩
      have hmax1 : pathMax b₁ p₁ q₁ = b₁ t₁ := by
        unfold pathMax
        apply le_antisymm
        · apply csSup_le (Set.Nonempty.image b₁ ⟨t₁, ht₁_Icc⟩)
          rintro _ ⟨t, ht, rfl⟩
          have hft : f t ∈ Set.Icc (r₁ : ℝ≥0) (r₃ : ℝ≥0) :=
            Set.Ioo_subset_Icc_self (hIcc1_sub ht).1
          exact (hord t t₁).mpr (by rw [hft₁]; exact hy_max hft)
        · exact le_csSup ((isCompact_Icc.image hb₁.1).bddAbove) ⟨t₁, ht₁_Icc, rfl⟩
      have hmax2 : pathMax b₁ p₂ q₂ = b₁ t₂ := by
        unfold pathMax
        apply le_antisymm
        · apply csSup_le (Set.Nonempty.image b₁ ⟨t₂, ht₂_Icc⟩)
          rintro _ ⟨t, ht, rfl⟩
          have hft : f t ∈ Set.Icc (r₁ : ℝ≥0) (r₃ : ℝ≥0) :=
            Set.Ioo_subset_Icc_self (hIcc2_sub ht).1
          exact (hord t t₂).mpr (by rw [hft₂]; exact hy_max hft)
        · exact le_csSup ((isCompact_Icc.image hb₁.1).bddAbove) ⟨t₂, ht₂_Icc, rfl⟩
      have hq1_lt_c : (q₁ : ℝ≥0) < c := (hIcc1_sub ⟨(hp₁_hi.trans hq₁_lo).le, le_rfl⟩).2.2
      have hc_lt_p2 : c < (p₂ : ℝ≥0) := (hIcc2_sub ⟨le_rfl, (hp₂_hi.trans hq₂_lo).le⟩).2.1
      have hp1q1 : p₁ < q₁ := by exact_mod_cast hp₁_hi.trans hq₁_lo
      have hq1p2 : q₁ < p₂ := by exact_mod_cast hq1_lt_c.trans hc_lt_p2
      have hp2q2 : p₂ < q₂ := by exact_mod_cast hp₂_hi.trans hq₂_lo
      have hbt12 : b₁ t₁ = b₁ t₂ := (heq t₁ t₂).mpr (by rw [hft₁, hft₂])
      exact (hb₁.2.2.1 p₁ q₁ p₂ q₂ hp1q1 hq1p2 hp2q2).1 (by rw [hmax1, hmax2, hbt12])
    rcases hnotconst with ⟨x, hx, hfx⟩
    rcases lt_or_gt_of_ne hfx with hlt | hgt
    · have hmin_lt : f c_min < f a₀ := lt_of_le_of_lt (hc_min hx) hlt
      have hac : a₀ < c_min := lt_of_le_of_ne hc_min_mem.1 (fun h => hmin_lt.ne (congrArg f h.symm))
      have hcb : c_min < b₀ := lt_of_le_of_ne hc_min_mem.2
        (fun h => hmin_lt.ne (h ▸ hfab₀.symm))
      obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between hmin_lt
      obtain ⟨v, hv1, hv2⟩ := exists_nnrat_between hu2
      exact hcontra_interval c_min hac hcb u v hv1 (fun y hy => by
        have hy1 : y ∈ Set.Icc (f c_min) (f a₀) := ⟨(hu1.trans_le hy.1).le, (hy.2.trans_lt hv2).le⟩
        have hy2 : y ∈ Set.Icc (f c_min) (f b₀) := hfab₀ ▸ hy1
        obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc' hac.le hf.continuousOn hy1
        obtain ⟨t₂, ht₂, hft₂⟩ := intermediate_value_Icc hcb.le hf.continuousOn hy2
        have ht₁_oo : t₁ ∈ Set.Ioo a₀ c_min :=
          ⟨lt_of_le_of_ne ht₁.1 (fun h => (hy.2.trans_lt hv2).ne (hft₁.symm.trans (congrArg f h.symm))),
           lt_of_le_of_ne ht₁.2 (fun h => (hu1.trans_le hy.1).ne' (hft₁.symm.trans (congrArg f h)))⟩
        have ht₂_oo : t₂ ∈ Set.Ioo c_min b₀ :=
          ⟨lt_of_le_of_ne ht₂.1 (fun h => (hu1.trans_le hy.1).ne' (hft₂.symm.trans (congrArg f h.symm))),
           lt_of_le_of_ne ht₂.2 (fun h => (hy.2.trans_lt hv2).ne (hft₂.symm.trans (by rw [h, hfab₀])))⟩
        exact ⟨⟨t₁, ht₁_oo, hft₁⟩, ⟨t₂, ht₂_oo, hft₂⟩⟩)
    · have hmax_gt : f a₀ < f c_max := lt_of_lt_of_le hgt (hc_max hx)
      have hac : a₀ < c_max := lt_of_le_of_ne hc_max_mem.1 (fun h => hmax_gt.ne (congrArg f h))
      have hcb : c_max < b₀ := lt_of_le_of_ne hc_max_mem.2
        (fun h => hmax_gt.ne (h ▸ hfab₀))
      obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between hmax_gt
      obtain ⟨v, hv1, hv2⟩ := exists_nnrat_between hu2
      exact hcontra_interval c_max hac hcb u v hv1 (fun y hy => by
        have hy1 : y ∈ Set.Icc (f a₀) (f c_max) := ⟨(hu1.trans_le hy.1).le, (hy.2.trans_lt hv2).le⟩
        have hy2 : y ∈ Set.Icc (f b₀) (f c_max) := hfab₀ ▸ hy1
        obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc hac.le hf.continuousOn hy1
        obtain ⟨t₂, ht₂, hft₂⟩ := intermediate_value_Icc' hcb.le hf.continuousOn hy2
        have ht₁_oo : t₁ ∈ Set.Ioo a₀ c_max :=
          ⟨lt_of_le_of_ne ht₁.1 (fun h => (hu1.trans_le hy.1).ne' (hft₁.symm.trans (congrArg f h.symm))),
           lt_of_le_of_ne ht₁.2 (fun h => (hy.2.trans_lt hv2).ne (hft₁.symm.trans (congrArg f h)))⟩
        have ht₂_oo : t₂ ∈ Set.Ioo c_max b₀ :=
          ⟨lt_of_le_of_ne ht₂.1 (fun h => (hy.2.trans_lt hv2).ne (hft₂.symm.trans (congrArg f h.symm))),
           lt_of_le_of_ne ht₂.2 (fun h => (hu1.trans_le hy.1).ne' (hft₂.symm.trans (by rw [h, hfab₀])))⟩
        exact ⟨⟨t₁, ht₁_oo, hft₁⟩, ⟨t₂, ht₂_oo, hft₂⟩⟩)
  -- Step 2: continuous injective f : ℝ≥0 → ℝ≥0 is StrictMono or StrictAnti
  have hf_mono_or_anti : StrictMono f ∨ StrictAnti f := by
    let g : ℝ → ℝ := fun x => (f x.toNNReal : ℝ)
    have hmono_on : ∀ T : ℕ, StrictMonoOn g (Set.Icc 0 (T : ℝ)) ∨ StrictAntiOn g (Set.Icc 0 (T : ℝ)) := by
      intro T
      apply continuousOn_injOn_strictMonoOn_or_strictAntiOn
      · exact (NNReal.continuous_coe.comp (hf.comp continuous_real_toNNReal)).continuousOn
      · intro x hx y hy hxy
        have hfx : f x.toNNReal = f y.toNNReal := NNReal.coe_injective hxy
        have hnn := hfinj hfx
        have h1 : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx.1
        have h2 : (y.toNNReal : ℝ) = y := Real.coe_toNNReal y hy.1
        rw [← h1, ← h2, hnn]
    rcases hmono_on 1 with hm1 | ha1
    · left
      intro a b hab
      obtain ⟨T, hT⟩ := exists_nat_gt (max (a : ℝ) (max (b : ℝ) 1))
      have h1T : (1 : ℝ) ≤ (T : ℝ) := by
        linarith [le_max_right (a : ℝ) (max (b : ℝ) 1), le_max_right (b : ℝ) 1]
      have hmT : StrictMonoOn g (Set.Icc 0 (T : ℝ)) := by
        rcases hmono_on T with h | h
        · exact h
        · exfalso
          have h01 := hm1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ zero_lt_one
          have h01' := h ⟨le_rfl, zero_le_one.trans h1T⟩ ⟨zero_le_one, h1T⟩ zero_lt_one
          linarith
      have haT : (a : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨a.coe_nonneg, (le_max_left _ _).trans hT.le⟩
      have hbT : (b : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
        ⟨b.coe_nonneg, ((le_max_left (b : ℝ) 1).trans (le_max_right _ _)).trans hT.le⟩
      have := hmT haT hbT (show (a : ℝ) < (b : ℝ) from hab)
      simpa [g] using this
    · right
      intro a b hab
      obtain ⟨T, hT⟩ := exists_nat_gt (max (a : ℝ) (max (b : ℝ) 1))
      have h1T : (1 : ℝ) ≤ (T : ℝ) := by
        linarith [le_max_right (a : ℝ) (max (b : ℝ) 1), le_max_right (b : ℝ) 1]
      have haT : StrictAntiOn g (Set.Icc 0 (T : ℝ)) := by
        rcases hmono_on T with h | h
        · exfalso
          have h01 := ha1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ zero_lt_one
          have h01' := h ⟨le_rfl, zero_le_one.trans h1T⟩ ⟨zero_le_one, h1T⟩ zero_lt_one
          linarith
        · exact h
      have haI : (a : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨a.coe_nonneg, (le_max_left _ _).trans hT.le⟩
      have hbI : (b : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
        ⟨b.coe_nonneg, ((le_max_left (b : ℝ) 1).trans (le_max_right _ _)).trans hT.le⟩
      have := haT haI hbI (show (a : ℝ) < (b : ℝ) from hab)
      simpa [g] using this
  -- Step 3: f cannot converge to a finite limit L : ℝ≥0 as t → ∞
  have hno_lim : ∀ L : ℝ≥0, ¬ Tendsto f atTop (nhds L) := by
    intro L hlim
    have hhit : ∀ (val : ℝ) (n : ℕ), ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧ b₁ t = val := by
      intro val n
      have hK : IsCompact (Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) := isCompact_Icc
      obtain ⟨M_hi, hM_hi⟩ := (hK.image hb₁.1).bddAbove
      obtain ⟨M_lo, hM_lo⟩ := (hK.image hb₁.1).bddBelow
      obtain ⟨N, hN⟩ := exists_nat_gt (max (max (|val| + 1) (|M_hi| + 1)) (|M_lo| + 1))
      have hN_val : |val| + 1 < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      have hN_hi : |M_hi| + 1 < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      have hN_lo : |M_lo| + 1 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      obtain ⟨q_hi, hq_hi⟩ := (hb₁.2.2.2.2 N).1
      obtain ⟨q_lo, hq_lo⟩ := (hb₁.2.2.2.2 N).2
      have hq_hi_ge : (n : ℝ≥0) ≤ (q_hi : ℝ≥0) := by
        by_contra hlt
        have hmem : b₁ q_hi ∈ b₁ '' Set.Icc (0 : ℝ≥0) (n : ℝ≥0) :=
          ⟨q_hi, ⟨zero_le, (not_le.mp hlt).le⟩, rfl⟩
        have := hM_hi hmem
        have := le_abs_self M_hi
        linarith
      have hq_lo_ge : (n : ℝ≥0) ≤ (q_lo : ℝ≥0) := by
        by_contra hlt
        have hmem : b₁ q_lo ∈ b₁ '' Set.Icc (0 : ℝ≥0) (n : ℝ≥0) :=
          ⟨q_lo, ⟨zero_le, (not_le.mp hlt).le⟩, rfl⟩
        have := hM_lo hmem
        have := neg_le_abs M_lo
        linarith
      have hval_le : val ≤ b₁ q_hi := by linarith [le_abs_self val]
      have hlo_le : b₁ q_lo ≤ val := by linarith [neg_le_abs val]
      rcases le_total (q_lo : ℝ≥0) (q_hi : ℝ≥0) with hle | hle
      · obtain ⟨t, ht, hbt⟩ := intermediate_value_Icc hle hb₁.1.continuousOn ⟨hlo_le, hval_le⟩
        exact ⟨t, hq_lo_ge.trans ht.1, hbt⟩
      · obtain ⟨t, ht, hbt⟩ := intermediate_value_Icc' hle hb₁.1.continuousOn ⟨hlo_le, hval_le⟩
        exact ⟨t, hq_hi_ge.trans ht.1, hbt⟩
    choose t0 ht0_ge ht0_eq using hhit 0
    choose t1 ht1_ge ht1_eq using hhit 1
    have ht0_top : Tendsto t0 atTop atTop :=
      tendsto_atTop_mono ht0_ge tendsto_natCast_atTop_atTop
    have ht1_top : Tendsto t1 atTop atTop :=
      tendsto_atTop_mono ht1_ge tendsto_natCast_atTop_atTop
    have hlim0 : Tendsto (fun n => b₂ (f (t0 n))) atTop (nhds (b₂ L)) :=
      (hb₂.1.tendsto L).comp (hlim.comp ht0_top)
    have hlim1 : Tendsto (fun n => b₂ (f (t1 n))) atTop (nhds (b₂ L)) :=
      (hb₂.1.tendsto L).comp (hlim.comp ht1_top)
    have hconst0 : ∀ n, b₂ (f (t0 n)) = b₂ (f (t0 0)) := fun n =>
      (heq (t0 n) (t0 0)).mp (by rw [ht0_eq n, ht0_eq 0])
    have hconst1 : ∀ n, b₂ (f (t1 n)) = b₂ (f (t1 0)) := fun n =>
      (heq (t1 n) (t1 0)).mp (by rw [ht1_eq n, ht1_eq 0])
    have h0_eq : b₂ (f (t0 0)) = b₂ L :=
      tendsto_nhds_unique (by simp [hconst0]) hlim0
    have h1_eq : b₂ (f (t1 0)) = b₂ L :=
      tendsto_nhds_unique (by simp [hconst1]) hlim1
    have : b₁ (t0 0) = b₁ (t1 0) := (heq (t0 0) (t1 0)).mpr (h0_eq.trans h1_eq.symm)
    rw [ht0_eq 0, ht1_eq 0] at this
    norm_num at this
  -- Step 4: rule out StrictAnti and bounded StrictMono
  rcases hf_mono_or_anti with hmono | hanti
  · refine ⟨hmono, ?_⟩
    by_contra hnt
    have hbdd : BddAbove (Set.range f) := by
      by_contra hnb
      apply hnt
      rw [tendsto_atTop_atTop]
      intro y
      rw [bddAbove_def] at hnb
      push Not at hnb
      obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := hnb y
      exact ⟨x, fun t ht => hxy.le.trans (hmono.monotone ht)⟩
    exact hno_lim (⨆ t, f t) (tendsto_atTop_ciSup hmono.monotone hbdd)
  · exfalso
    have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact zero_le⟩
    exact hno_lim (⨅ t, f t) (tendsto_atTop_ciInf hanti.antitone hbdd)

/-! ## Section 2: Crossing Times, Shift-Invariance, and Deterministic Reduction -/

/-- Rational-grid first hitting time of level `lvl` at or after `start : ℝ≥0∞`. -/
noncomputable def hitRat (g : ℚ≥0 → ℝ) (start : ℝ≥0∞) (lvl : ℝ) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ r : ℚ≥0, (r : ℝ≥0∞) = q ∧ start ≤ (r : ℝ≥0∞) ∧
    ∀ n : ℕ, ∃ u : ℚ≥0, u ≤ r ∧ start ≤ (u : ℝ≥0∞) ∧ |g u - lvl| < 1 / (n + 1 : ℝ)}

/-- Crossing times `σ_k` (hits of `α`) and `τ_k` (hits of `β`) starting from `t₀`. -/
noncomputable def crossSigma (g : ℚ≥0 → ℝ) (t₀ : ℝ≥0∞) (α β : ℝ) : ℕ → ℝ≥0∞
  | 0 => hitRat g t₀ α
  | k + 1 => hitRat g (hitRat g (crossSigma g t₀ α β k) β) α

noncomputable def crossTau (g : ℚ≥0 → ℝ) (t₀ : ℝ≥0∞) (α β : ℝ) (k : ℕ) : ℝ≥0∞ :=
  hitRat g (crossSigma g t₀ α β k) β

/-- Minimum value attained on the `k`-th upcrossing `[σ_k, τ_k]` over `ℚ≥0`, valued in `EReal`. -/
noncomputable def crossMin (g : ℚ≥0 → ℝ) (t₀ : ℝ≥0∞) (α β : ℝ) (k : ℕ) : EReal :=
  ⨅ u : ℚ≥0, if crossSigma g t₀ α β k ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ crossTau g t₀ α β k
    then (g u : EReal) else ⊤

/-- On a continuous path `b`, the rational approximation predicate in `hitRat` characterizes
hitting `lvl` in `[s, r]`. -/
lemma hitRat_pred_iff_continuous {b : ℝ≥0 → ℝ} (hb : Continuous b) (s : ℝ≥0) (r : ℚ≥0) (lvl : ℝ) :
    (s ≤ (r : ℝ≥0) ∧
      ∀ n : ℕ, ∃ u : ℚ≥0, u ≤ r ∧ s ≤ (u : ℝ≥0) ∧ |b u - lvl| < 1 / (n + 1 : ℝ)) ↔
    ∃ t : ℝ≥0, s ≤ t ∧ t ≤ (r : ℝ≥0) ∧ b t = lvl := by
  constructor
  · rintro ⟨hsr, happrox⟩
    choose u hu_le hsu hbu using happrox
    have hmem : ∀ n : ℕ, (u n : ℝ≥0) ∈ Set.Icc s (r : ℝ≥0) := fun n =>
      ⟨hsu n, by exact_mod_cast hu_le n⟩
    obtain ⟨t, ht_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    refine ⟨t, ht_mem.1, ht_mem.2, ?_⟩
    have hlim1 : Tendsto (fun n => b (u (φ n))) atTop (nhds (b t)) :=
      (hb.tendsto t).comp hφ_lim
    have hlim2 : Tendsto (fun n => b (u (φ n))) atTop (nhds lvl) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hφn : N ≤ φ n := le_trans hn (hφ_mono.id_le n)
      have h1 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hφn 1
      exact lt_of_lt_of_le (hbu (φ n)) (h1.trans hN.le)
    exact tendsto_nhds_unique hlim1 hlim2
  · rintro ⟨t, hst, htr, hbt⟩
    refine ⟨hst.trans htr, fun n => ?_⟩
    have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hnhds : {x : ℝ≥0 | |b x - lvl| < 1 / (n + 1 : ℝ)} ∈ 𝓝 t := by
      have hopen : IsOpen {x : ℝ≥0 | |b x - lvl| < 1 / (n + 1 : ℝ)} :=
        isOpen_Iio.preimage ((continuous_abs.comp (hb.sub continuous_const)))
      exact hopen.mem_nhds (by show |b t - lvl| < 1 / (n + 1 : ℝ); rw [hbt, sub_self, abs_zero]; exact hε)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    rcases eq_or_lt_of_le (hst.trans htr) with heq | hlt
    · have htr' : t = (r : ℝ≥0) := le_antisymm htr (heq ▸ hst)
      exact ⟨r, le_rfl, heq.le, by rw [← htr', hbt, sub_self, abs_zero]; exact hε⟩
    · rcases eq_or_lt_of_le hst with rfl | hst_lt
      · have hδnn : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.mpr hδ_pos
        obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between (lt_min (lt_add_of_pos_right s hδnn) hlt)
        refine ⟨u, by exact_mod_cast (hu2.trans_le (min_le_right _ _)).le, hu1.le, ?_⟩
        apply hball
        rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
        have h1 : (u : ℝ≥0) < s + δ.toNNReal := hu2.trans_le (min_le_left _ _)
        have h2 : ((s + δ.toNNReal : ℝ≥0) : ℝ) = (s : ℝ) + δ := by
          simp [Real.coe_toNNReal δ hδ_pos.le]
        have h3 : ((u : ℝ≥0) : ℝ) < (s : ℝ) + δ := by linarith [show ((u : ℝ≥0) : ℝ) < ((s + δ.toNNReal : ℝ≥0) : ℝ) from h1]
        have h4 : (s : ℝ) < ((u : ℝ≥0) : ℝ) := hu1
        constructor <;> linarith
      · have hδnn : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.mpr hδ_pos
        have hlo : max s (t - δ.toNNReal) < t := max_lt hst_lt (tsub_lt_self (zero_le.trans_lt hst_lt) hδnn)
        obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between hlo
        refine ⟨u, by exact_mod_cast (hu2.le.trans htr), (le_max_left _ _).trans hu1.le, ?_⟩
        apply hball
        rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
        have h1 : t - δ.toNNReal < (u : ℝ≥0) := (le_max_right _ _).trans_lt hu1
        have h2 : (t : ℝ) - δ ≤ ((t - δ.toNNReal : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sub_def, Real.coe_toNNReal δ hδ_pos.le]
          exact le_max_left _ _
        have h3 : ((t - δ.toNNReal : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := h1
        have h4 : ((u : ℝ≥0) : ℝ) < (t : ℝ) := hu2
        constructor <;> linarith

/-- On a continuous path `b`, if `b` hits `lvl` at or after `s`, then `hitRat` equals the
exact first hitting time `t* : ℝ≥0` (coerced to `ℝ≥0∞`). -/
lemma hitRat_continuous_eq {b : ℝ≥0 → ℝ} (hb : Continuous b) (s : ℝ≥0) (lvl : ℝ)
    (hne : ∃ t : ℝ≥0, s ≤ t ∧ b t = lvl) :
    ∃ tstar : ℝ≥0,
      hitRat (fun q => b q) (s : ℝ≥0∞) lvl = (tstar : ℝ≥0∞) ∧
      IsLeast {t : ℝ≥0 | s ≤ t ∧ b t = lvl} tstar := by
  let S : Set ℝ≥0 := {t : ℝ≥0 | s ≤ t ∧ b t = lvl}
  have hS_ne : S.Nonempty := hne
  have hS_cl : IsClosed S := isClosed_Ici.inter (isClosed_singleton.preimage hb)
  have hS_bdd : BddBelow S := ⟨0, fun _ _ => zero_le⟩
  have hmin : sInf S ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  refine ⟨sInf S, ?_, hmin, fun t ht => csInf_le hS_bdd ht⟩
  unfold hitRat
  apply le_antisymm
  · -- sInf ≤ tstar: for every ε : ℝ≥0 with 0 < ε, pick rational r ∈ (tstar, tstar + ε)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨r, hr1, hr2⟩ := exists_nnrat_between (lt_add_of_pos_right (sInf S) hε)
    have hmem : ((r : ℝ≥0) : ℝ≥0∞) ∈
        {q : ℝ≥0∞ | ∃ r : ℚ≥0, (r : ℝ≥0∞) = q ∧ (s : ℝ≥0∞) ≤ (r : ℝ≥0∞) ∧
          ∀ n : ℕ, ∃ u : ℚ≥0, u ≤ r ∧ (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ |b u - lvl| < 1 / (n + 1 : ℝ)} := by
      refine ⟨r, rfl, ?_, ?_⟩
      · exact_mod_cast (hmin.1.trans hr1.le)
      · have hpred := (hitRat_pred_iff_continuous hb s r lvl).mpr ⟨sInf S, hmin.1, hr1.le, hmin.2⟩
        intro n
        obtain ⟨u, hu1, hu2, hu3⟩ := hpred.2 n
        exact ⟨u, hu1, by exact_mod_cast hu2, hu3⟩
    calc sInf _ ≤ ((r : ℝ≥0) : ℝ≥0∞) := sInf_le hmem
      _ ≤ ((sInf S + ε : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hr2.le
      _ = ((sInf S : ℝ≥0) : ℝ≥0∞) + (ε : ℝ≥0∞) := ENNReal.coe_add (sInf S) ε
  · apply le_sInf
    rintro _ ⟨r, rfl, hsr, happrox⟩
    have hsr' : s ≤ (r : ℝ≥0) := by exact_mod_cast hsr
    have happrox' : ∀ n : ℕ, ∃ u : ℚ≥0, u ≤ r ∧ s ≤ (u : ℝ≥0) ∧ |b u - lvl| < 1 / (n + 1 : ℝ) := by
      intro n
      obtain ⟨u, hu1, hu2, hu3⟩ := happrox n
      exact ⟨u, hu1, by exact_mod_cast hu2, hu3⟩
    obtain ⟨t, hst, htr, hbt⟩ := (hitRat_pred_iff_continuous hb s r lvl).mp ⟨hsr', happrox'⟩
    exact_mod_cast (csInf_le hS_bdd ⟨hst, hbt⟩).trans htr

/-- An unbounded continuous path hits every real level at or after every time `s : ℝ≥0`. -/
lemma pathGood_hits_after {b : ℝ≥0 → ℝ} (hb : PathGood b) (s : ℝ≥0) (lvl : ℝ) :
    ∃ t : ℝ≥0, s ≤ t ∧ b t = lvl := by
  have hK : IsCompact (Set.Icc (0 : ℝ≥0) s) := isCompact_Icc
  obtain ⟨M_hi, hM_hi⟩ := (hK.image hb.1).bddAbove
  obtain ⟨M_lo, hM_lo⟩ := (hK.image hb.1).bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (|lvl| + 1) (|M_hi| + 1)) (|M_lo| + 1))
  have hN_val : |lvl| + 1 < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_hi : |M_hi| + 1 < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_lo : |M_lo| + 1 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  obtain ⟨q_hi, hq_hi⟩ := (hb.2.2.2.2 N).1
  obtain ⟨q_lo, hq_lo⟩ := (hb.2.2.2.2 N).2
  have hq_hi_ge : s ≤ (q_hi : ℝ≥0) := by
    by_contra hlt
    have hmem : b q_hi ∈ b '' Set.Icc (0 : ℝ≥0) s := ⟨q_hi, ⟨zero_le, (not_le.mp hlt).le⟩, rfl⟩
    have := hM_hi hmem
    have := le_abs_self M_hi
    linarith
  have hq_lo_ge : s ≤ (q_lo : ℝ≥0) := by
    by_contra hlt
    have hmem : b q_lo ∈ b '' Set.Icc (0 : ℝ≥0) s := ⟨q_lo, ⟨zero_le, (not_le.mp hlt).le⟩, rfl⟩
    have := hM_lo hmem
    have := neg_le_abs M_lo
    linarith
  have hval_le : lvl ≤ b q_hi := by linarith [le_abs_self lvl]
  have hlo_le : b q_lo ≤ lvl := by linarith [neg_le_abs lvl]
  rcases le_total (q_lo : ℝ≥0) (q_hi : ℝ≥0) with hle | hle
  · obtain ⟨t, ht, hbt⟩ := intermediate_value_Icc hle hb.1.continuousOn ⟨hlo_le, hval_le⟩
    exact ⟨t, hq_lo_ge.trans ht.1, hbt⟩
  · obtain ⟨t, ht, hbt⟩ := intermediate_value_Icc' hle hb.1.continuousOn ⟨hlo_le, hval_le⟩
    exact ⟨t, hq_hi_ge.trans ht.1, hbt⟩

/-- On a good path `b` with `α < β`, all crossing times `crossSigma` and `crossTau` are finite,
strictly alternating, and characterized as first hitting times. -/
lemma cross_spec {b : ℝ≥0 → ℝ} (hb : PathGood b) (t₀ : ℝ≥0) {α β : ℝ} (hαβ : α < β) :
    ∀ k : ℕ, ∃ s t : ℝ≥0,
      crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β k = (s : ℝ≥0∞) ∧
      crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β k = (t : ℝ≥0∞) ∧
      t₀ ≤ s ∧ s < t ∧ b s = α ∧ b t = β ∧
      IsLeast {x : ℝ≥0 | s ≤ x ∧ b x = β} t ∧
      (k = 0 → IsLeast {x : ℝ≥0 | t₀ ≤ x ∧ b x = α} s) ∧
      (∀ m, k = m + 1 →
        IsLeast {x : ℝ≥0 | (crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β m).toNNReal ≤ x ∧ b x = α} s) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨s, hs_eq, hs_least⟩ := hitRat_continuous_eq hb.1 t₀ α (pathGood_hits_after hb t₀ α)
    obtain ⟨t, ht_eq, ht_least⟩ := hitRat_continuous_eq hb.1 s β (pathGood_hits_after hb s β)
    have hst : s < t := lt_of_le_of_ne ht_least.1.1 (fun h => hαβ.ne (hs_least.1.2.symm.trans (h ▸ ht_least.1.2)))
    refine ⟨s, t, hs_eq, ?_, hs_least.1.1, hst, hs_least.1.2, ht_least.1.2, ht_least,
      fun _ => hs_least, fun m hm => absurd hm (Nat.succ_ne_zero m).symm⟩
    simp only [crossTau, crossSigma, hs_eq, ht_eq]
  | succ m ih =>
    obtain ⟨s_m, t_m, hsm_eq, htm_eq, ht0_sm, hsm_tm, _, hbtm, _, _, _⟩ := ih
    obtain ⟨s, hs_eq, hs_least⟩ := hitRat_continuous_eq hb.1 t_m α (pathGood_hits_after hb t_m α)
    obtain ⟨t, ht_eq, ht_least⟩ := hitRat_continuous_eq hb.1 s β (pathGood_hits_after hb s β)
    have hst : s < t := lt_of_le_of_ne ht_least.1.1 (fun h => hαβ.ne (hs_least.1.2.symm.trans (h ▸ ht_least.1.2)))
    have hsig_eq : crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β (m + 1) = (s : ℝ≥0∞) := by
      change hitRat (fun q => b q) (crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β m) α = (s : ℝ≥0∞)
      rw [htm_eq, hs_eq]
    have htau_eq : crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β (m + 1) = (t : ℝ≥0∞) := by
      simp only [crossTau, hsig_eq, ht_eq]
    refine ⟨s, t, hsig_eq, htau_eq, ht0_sm.trans (hsm_tm.le.trans hs_least.1.1), hst,
      hs_least.1.2, ht_least.1.2, ht_least, fun h => absurd h (Nat.succ_ne_zero m), ?_⟩
    intro m' hm'
    have hmeq : m' = m := Nat.succ.inj hm'.symm
    subst hmeq
    simpa [htm_eq] using hs_least

/-- Crossing times grow to `∞` on any good path (by uniform continuity on compact intervals). -/
lemma crossTau_unbounded {b : ℝ≥0 → ℝ} (hb : PathGood b) (t₀ : ℝ≥0) {α β : ℝ} (hαβ : α < β)
    (T : ℝ≥0) : ∃ k : ℕ, (T : ℝ≥0∞) ≤ crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β k := by
  by_contra h
  push Not at h
  -- On [0, T], b is uniformly continuous, so each crossing takes at least δ > 0 time
  have huc : UniformContinuousOn b (Set.Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hb.1.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (β - α) (sub_pos.mpr hαβ)
  have hstep : ∀ k : ℕ,
      ((crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β k).toNNReal : ℝ) + δ ≤
      ((crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β k).toNNReal : ℝ) := by
    intro k
    obtain ⟨s, t, hs, ht, _, hst, hbs, hbt, _, _, _⟩ := cross_spec hb t₀ hαβ k
    have htT : t < T := by
      have hk := h k
      rw [ht] at hk
      exact_mod_cast hk
    have hsT : s ≤ T := (hst.trans htT).le
    have hdist_ge : δ ≤ dist s t := by
      by_contra hlt
      have hbd := hδ s ⟨zero_le, hsT⟩ t ⟨zero_le, htT.le⟩ (not_le.mp hlt)
      rw [Real.dist_eq, hbs, hbt, abs_sub_comm, abs_of_pos (sub_pos.mpr hαβ)] at hbd
      exact lt_irrefl _ hbd
    have hdist_eq : dist s t = (t : ℝ) - (s : ℝ) := by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst.le))]
    simp only [hs, ht, ENNReal.toNNReal_coe]
    linarith
  have hmono_sig : ∀ k : ℕ,
      (crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β k).toNNReal ≤
      (crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β (k + 1)).toNNReal := by
    intro k
    obtain ⟨s, _, hs, _, _, _, _, _, _, _, hnext⟩ := cross_spec hb t₀ hαβ (k + 1)
    have hle := (hnext k rfl).1.1
    simpa [hs] using hle
  have hgrow : ∀ k : ℕ,
      (k : ℝ) * δ ≤ ((crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β k).toNNReal : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 := hstep m
      have h2 : ((crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β m).toNNReal : ℝ) ≤
          ((crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β (m + 1)).toNNReal : ℝ) := by
        exact_mod_cast hmono_sig m
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((T : ℝ) / δ)
  have hKδ : (T : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
  have hT_gt : ((crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β K).toNNReal : ℝ) < (T : ℝ) := by
    obtain ⟨s, t, hs, ht, _, hst, _, _, _, _, _⟩ := cross_spec hb t₀ hαβ K
    have htT : t < T := by
      have hk := h K
      rw [ht] at hk
      exact_mod_cast hk
    simp only [hs, ENNReal.toNNReal_coe]
    exact_mod_cast hst.trans htT
  linarith [hgrow K]

/-- On a good path `b` with `α < β`, `crossMin` equals the real infimum of `b` on `[σ_k, τ_k]`
coerced to `EReal`. -/
lemma crossMin_eq_sInf {b : ℝ≥0 → ℝ} (hb : PathGood b) (t₀ : ℝ≥0) {α β : ℝ} (hαβ : α < β) (k : ℕ) :
    ∃ s t : ℝ≥0,
      crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β k = (s : ℝ≥0∞) ∧
      crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β k = (t : ℝ≥0∞) ∧
      s < t ∧
      crossMin (fun q => b q) (t₀ : ℝ≥0∞) α β k = ((sInf (b '' Set.Icc s t) : ℝ) : EReal) := by
  obtain ⟨s, t, hs, ht, _, hst, _, _, _, _, _⟩ := cross_spec hb t₀ hαβ k
  refine ⟨s, t, hs, ht, hst, ?_⟩
  unfold crossMin
  rw [hs, ht]
  have hbdd : BddBelow (b '' Set.Icc s t) := (isCompact_Icc.image hb.1).bddBelow
  obtain ⟨x, hx_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hst.le⟩ hb.1.continuousOn
  have hinf_eq : sInf (b '' Set.Icc s t) = b x := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨x, hx_mem, rfl⟩
    · apply le_csInf (Set.Nonempty.image b ⟨x, hx_mem⟩)
      rintro _ ⟨y, hy, rfl⟩
      exact hx_min hy
  rw [hinf_eq]
  apply le_antisymm
  · -- Show ⨅ u, ... ≤ (b x : EReal) by showing it is ≤ (b x + ε : EReal) for every ε > 0
    have hle_add : ∀ ε : ℝ, 0 < ε →
        (⨅ u : ℚ≥0, if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞)
          then (b u : EReal) else ⊤) ≤ ((b x + ε : ℝ) : EReal) := by
      intro ε hε
      have hnhds : {y : ℝ≥0 | b y < b x + ε} ∈ 𝓝 x :=
        (isOpen_Iio.preimage hb.1).mem_nhds (by show b x < b x + ε; linarith)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hδnn : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.mpr hδ_pos
      have hex_u : ∃ u : ℚ≥0, s ≤ (u : ℝ≥0) ∧ (u : ℝ≥0) ≤ t ∧ b u < b x + ε := by
        rcases eq_or_lt_of_le hx_mem.1 with rfl | hsx
        · obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between (lt_min (lt_add_of_pos_right s hδnn) hst)
          refine ⟨u, hu1.le, (hu2.trans_le (min_le_right _ _)).le, ?_⟩
          apply hball
          rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
          have h1 : (u : ℝ≥0) < s + δ.toNNReal := hu2.trans_le (min_le_left _ _)
          have h2 : ((s + δ.toNNReal : ℝ≥0) : ℝ) = (s : ℝ) + δ := by
            simp [Real.coe_toNNReal δ hδ_pos.le]
          have h3 : ((u : ℝ≥0) : ℝ) < (s : ℝ) + δ := by linarith [show ((u : ℝ≥0) : ℝ) < ((s + δ.toNNReal : ℝ≥0) : ℝ) from h1]
          have h4 : (s : ℝ) < ((u : ℝ≥0) : ℝ) := hu1
          constructor <;> linarith
        · have hlo : max s (x - δ.toNNReal) < x :=
            max_lt hsx (tsub_lt_self (zero_le.trans_lt hsx) hδnn)
          obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between hlo
          refine ⟨u, (le_max_left _ _).trans hu1.le, hu2.le.trans hx_mem.2, ?_⟩
          apply hball
          rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
          have h1 : x - δ.toNNReal < (u : ℝ≥0) := (le_max_right _ _).trans_lt hu1
          have h2 : (x : ℝ) - δ ≤ ((x - δ.toNNReal : ℝ≥0) : ℝ) := by
            rw [NNReal.coe_sub_def, Real.coe_toNNReal δ hδ_pos.le]
            exact le_max_left _ _
          have h3 : ((x - δ.toNNReal : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := h1
          have h4 : ((u : ℝ≥0) : ℝ) < (x : ℝ) := hu2
          constructor <;> linarith
      obtain ⟨u, hus, hut, hbu⟩ := hex_u
      have hcond : (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞) :=
        ⟨by exact_mod_cast hus, by exact_mod_cast hut⟩
      calc (⨅ u : ℚ≥0, if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞)
              then (b u : EReal) else ⊤)
          ≤ if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞) then (b u : EReal) else ⊤ :=
            iInf_le _ u
        _ = (b u : EReal) := if_pos hcond
        _ ≤ ((b x + ε : ℝ) : EReal) := by exact_mod_cast hbu.le
    by_contra hgt
    have hlt := not_le.mp hgt
    generalize hval_eq : (⨅ u : ℚ≥0, if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞)
      then (b u : EReal) else ⊤) = val at hlt hle_add
    have hval_ne_top : val ≠ ⊤ := by
      intro htop
      have h1 := hle_add 1 zero_lt_one
      rw [htop] at h1
      exact (EReal.coe_lt_top (b x + 1)).not_ge h1
    have hval_ne_bot : val ≠ ⊥ := by
      intro hbot
      rw [hbot] at hlt
      exact not_lt_bot hlt
    lift val to ℝ using ⟨hval_ne_top, hval_ne_bot⟩
    have hbx_lt : b x < val := by exact_mod_cast hlt
    have hhalf := hle_add ((val - b x) / 2) (by linarith)
    have hhalf' : val ≤ b x + (val - b x) / 2 := by exact_mod_cast hhalf
    linarith
  · apply le_iInf
    intro u
    split_ifs with hcond
    · have hu_mem : (u : ℝ≥0) ∈ Set.Icc s t := ⟨by exact_mod_cast hcond.1, by exact_mod_cast hcond.2⟩
      exact_mod_cast hx_min hu_mem
    · exact le_top

/-- Shift lemma: starting crossings at a later time `t₁ ≥ t₀` yields an exact tail of the
crossing sequence starting at `t₀` from index `1` onward. -/
lemma cross_shift {b : ℝ≥0 → ℝ} (hb : PathGood b) {t₀ t₁ : ℝ≥0} (ht01 : t₀ ≤ t₁)
    {α β : ℝ} (hαβ : α < β) :
    ∃ K : ℕ, ∀ i : ℕ, 1 ≤ i →
      crossSigma (fun q => b q) (t₁ : ℝ≥0∞) α β i =
        crossSigma (fun q => b q) (t₀ : ℝ≥0∞) α β (K + i) ∧
      crossTau (fun q => b q) (t₁ : ℝ≥0∞) α β i =
        crossTau (fun q => b q) (t₀ : ℝ≥0∞) α β (K + i) := by
  classical
  let g : ℚ≥0 → ℝ := fun q => b q
  -- Helper: once σ' a = σ b, induction propagates for all j
  have hprop : ∀ a c : ℕ,
      crossSigma g (t₁ : ℝ≥0∞) α β a = crossSigma g (t₀ : ℝ≥0∞) α β c →
      ∀ j : ℕ,
        crossSigma g (t₁ : ℝ≥0∞) α β (a + j) = crossSigma g (t₀ : ℝ≥0∞) α β (c + j) ∧
        crossTau g (t₁ : ℝ≥0∞) α β (a + j) = crossTau g (t₀ : ℝ≥0∞) α β (c + j) := by
    intro a c hbase j
    induction j with
    | zero =>
      refine ⟨hbase, ?_⟩
      simp only [add_zero, crossTau, hbase]
    | succ m ih =>
      have hsig : crossSigma g (t₁ : ℝ≥0∞) α β (a + (m + 1)) =
          crossSigma g (t₀ : ℝ≥0∞) α β (c + (m + 1)) := by
        change hitRat g (crossTau g (t₁ : ℝ≥0∞) α β (a + m)) α =
          hitRat g (crossTau g (t₀ : ℝ≥0∞) α β (c + m)) α
        rw [ih.2]
      exact ⟨hsig, by simp only [crossTau, hsig]⟩
  -- Pick the least k₀ with t₁ ≤ τ₀ k₀
  have hex : ∃ k : ℕ, (t₁ : ℝ≥0∞) ≤ crossTau g (t₀ : ℝ≥0∞) α β k := crossTau_unbounded hb t₀ hαβ t₁
  let k₀ := Nat.find hex
  have hk₀_ge : (t₁ : ℝ≥0∞) ≤ crossTau g (t₀ : ℝ≥0∞) α β k₀ := Nat.find_spec hex
  obtain ⟨s₀, τ₀, hs₀_eq, hτ₀_eq, _, _, hbs₀, hbτ₀, hτ₀_least, h0_least, hsucc_least⟩ :=
    cross_spec hb t₀ hαβ k₀
  obtain ⟨s₁, τ₁, hs₁_eq, hτ₁_eq, ht1_s1, _, hbs₁, hbτ₁, hτ₁_least, hs₁_least, _⟩ :=
    cross_spec hb t₁ hαβ 0
  have ht1_le_τ0 : t₁ ≤ τ₀ := by
    rw [hτ₀_eq] at hk₀_ge
    exact_mod_cast hk₀_ge
  -- Case split on t₁ ≤ s₀ vs s₀ < t₁
  by_cases hcase1 : t₁ ≤ s₀
  · -- Case 1: t₁ ≤ s₀ ⇒ σ' 0 = σ k₀
    have hs1_eq_s0 : s₁ = s₀ := by
      apply le_antisymm
      · exact (hs₁_least rfl).2 ⟨hcase1, hbs₀⟩
      · rcases Nat.eq_zero_or_pos k₀ with hk0 | hk0
        · exact (h0_least hk0).2 ⟨ht01.trans ht1_s1, hbs₁⟩
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
          have hlt : crossTau g (t₀ : ℝ≥0∞) α β m < (t₁ : ℝ≥0∞) :=
            not_le.mp (Nat.find_min hex (by omega))
          obtain ⟨_, τm, _, hτm_eq, _, _, _, _, _, _, _⟩ := cross_spec hb t₀ hαβ m
          have hτm_lt : τm < t₁ := by rw [hτm_eq] at hlt; exact_mod_cast hlt
          have hleast := hsucc_least m hm
          rw [hτm_eq, ENNReal.toNNReal_coe] at hleast
          exact hleast.2 ⟨hτm_lt.le.trans ht1_s1, hbs₁⟩
    refine ⟨k₀, fun i _ => ?_⟩
    have hbase : crossSigma g (t₁ : ℝ≥0∞) α β 0 = crossSigma g (t₀ : ℝ≥0∞) α β k₀ := by
      rw [hs₁_eq, hs₀_eq, hs1_eq_s0]
    simpa [Nat.zero_add] using hprop 0 k₀ hbase i
  · -- Case 2: s₀ < t₁ ≤ τ₀
    have hs0_lt_t1 : s₀ < t₁ := not_le.mp hcase1
    by_cases hcase2a : s₁ ≤ τ₀
    · -- Subcase 2a: s₁ ≤ τ₀ ⇒ τ' 0 = τ k₀ ⇒ σ' 1 = σ (k₀ + 1)
      have hτ1_eq_τ0 : τ₁ = τ₀ := by
        apply le_antisymm
        · exact hτ₁_least.2 ⟨hcase2a, hbτ₀⟩
        · exact hτ₀_least.2 ⟨hs0_lt_t1.le.trans (ht1_s1.trans hτ₁_least.1.1), hbτ₁⟩
      have hbase : crossSigma g (t₁ : ℝ≥0∞) α β 1 = crossSigma g (t₀ : ℝ≥0∞) α β (k₀ + 1) := by
        change hitRat g (crossTau g (t₁ : ℝ≥0∞) α β 0) α =
          hitRat g (crossTau g (t₀ : ℝ≥0∞) α β k₀) α
        rw [hτ₁_eq, hτ₀_eq, hτ1_eq_τ0]
      refine ⟨k₀, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      have h := hprop 1 (k₀ + 1) hbase j
      simpa [Nat.add_assoc] using h
    · -- Subcase 2b: τ₀ < s₁ ⇒ σ' 0 = σ (k₀ + 1)
      have hτ0_lt_s1 : τ₀ < s₁ := not_le.mp hcase2a
      obtain ⟨s_next, _, hs_next_eq, _, _, _, hbs_next, _, _, _, hnext_least⟩ :=
        cross_spec hb t₀ hαβ (k₀ + 1)
      have hs1_eq_next : s₁ = s_next := by
        have hleast := hnext_least k₀ rfl
        rw [hτ₀_eq, ENNReal.toNNReal_coe] at hleast
        apply le_antisymm
        · exact (hs₁_least rfl).2 ⟨ht1_le_τ0.trans hleast.1.1, hbs_next⟩
        · exact hleast.2 ⟨hτ0_lt_s1.le, hbs₁⟩
      refine ⟨k₀ + 1, fun i _ => ?_⟩
      have hbase : crossSigma g (t₁ : ℝ≥0∞) α β 0 = crossSigma g (t₀ : ℝ≥0∞) α β (k₀ + 1) := by
        rw [hs₁_eq, hs_next_eq, hs1_eq_next]
      simpa [Nat.zero_add] using hprop 0 (k₀ + 1) hbase i

/-- Order-preserving homeomorphism invariance of crossing times and `crossMin` comparisons. -/
lemma cross_order_invariant {b₁ b₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0}
    (hb₁ : PathGood b₁) (hb₂ : PathGood b₂)
    (hf_cont : Continuous f) (hf_mono : StrictMono f) (hf_top : Tendsto f atTop atTop)
    (hord : ∀ t s : ℝ≥0, b₁ t ≤ b₁ s ↔ b₂ (f t) ≤ b₂ (f s))
    (t₀ u v : ℝ≥0) (huv : b₁ u < b₁ v) :
    (∀ k : ℕ,
      crossSigma (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) k =
        (f (crossSigma (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) k).toNNReal : ℝ≥0∞) ∧
      crossTau (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) k =
        (f (crossTau (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) k).toNNReal : ℝ≥0∞)) ∧
    (∀ i j : ℕ,
      crossMin (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) i <
        crossMin (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) j ↔
      crossMin (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) i <
        crossMin (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) j) := by
  have heq : ∀ t s : ℝ≥0, b₁ t = b₁ s ↔ b₂ (f t) = b₂ (f s) := fun t s => by
    simp only [le_antisymm_iff, hord]
  have hlt : ∀ t s : ℝ≥0, b₁ t < b₁ s ↔ b₂ (f t) < b₂ (f s) := fun t s => by
    simp only [lt_iff_le_not_ge, hord]
  have huv₂ : b₂ (f u) < b₂ (f v) := (hlt u v).mp huv
  -- Surjectivity of f onto [f s, ∞)
  have hf_surj : ∀ (s y : ℝ≥0), f s ≤ y → ∃ x : ℝ≥0, s ≤ x ∧ f x = y := by
    intro s y hsy
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp hf_top y).exists_forall_of_atTop
    have hle : s ≤ max s M := le_max_left _ _
    have hy_mem : y ∈ Set.Icc (f s) (f (max s M)) :=
      ⟨hsy, (hM (max s M) (le_max_right _ _))⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hle hf_cont.continuousOn hy_mem
    exact ⟨x, hx.1, hfx⟩
  -- Key step: f preserves first hitting times of values b₁ w
  have hhit_map : ∀ (s w : ℝ≥0),
      hitRat (fun q => b₂ q) (f s : ℝ≥0∞) (b₂ (f w)) =
        (f (hitRat (fun q => b₁ q) (s : ℝ≥0∞) (b₁ w)).toNNReal : ℝ≥0∞) := by
    intro s w
    obtain ⟨t₁, ht₁_eq, ht₁_least⟩ := hitRat_continuous_eq hb₁.1 s (b₁ w) (pathGood_hits_after hb₁ s (b₁ w))
    obtain ⟨t₂, ht₂_eq, ht₂_least⟩ := hitRat_continuous_eq hb₂.1 (f s) (b₂ (f w))
      (pathGood_hits_after hb₂ (f s) (b₂ (f w)))
    rw [ht₁_eq, ht₂_eq, ENNReal.toNNReal_coe]
    congr 1
    apply le_antisymm
    · exact ht₂_least.2 ⟨hf_mono.monotone ht₁_least.1.1, (heq t₁ w).mp ht₁_least.1.2⟩
    · obtain ⟨x, hsx, hfx⟩ := hf_surj s t₂ ht₂_least.1.1
      have hbx : b₁ x = b₁ w := (heq x w).mpr (hfx.symm ▸ ht₂_least.1.2)
      have ht1_le_x : t₁ ≤ x := ht₁_least.2 ⟨hsx, hbx⟩
      exact hfx ▸ hf_mono.monotone ht1_le_x
  -- Prove crossing time correspondence by induction
  have hcross : ∀ k : ℕ,
      crossSigma (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) k =
        (f (crossSigma (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) k).toNNReal : ℝ≥0∞) ∧
      crossTau (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) k =
        (f (crossTau (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) k).toNNReal : ℝ≥0∞) := by
    intro k
    induction k with
    | zero =>
      have hsig : crossSigma (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) 0 =
          (f (crossSigma (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) 0).toNNReal : ℝ≥0∞) :=
        hhit_map t₀ u
      refine ⟨hsig, ?_⟩
      obtain ⟨s, _, hs_eq, _, _, _, _, _, _, _, _⟩ := cross_spec hb₁ t₀ huv 0
      change hitRat (fun q => b₂ q) (crossSigma (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) 0)
        (b₂ (f v)) = _
      rw [hsig]
      change hitRat (fun q => b₂ q) (f (crossSigma (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) 0).toNNReal : ℝ≥0∞)
        (b₂ (f v)) = (f (hitRat (fun q => b₁ q) (crossSigma (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) 0)
          (b₁ v)).toNNReal : ℝ≥0∞)
      rw [hs_eq, ENNReal.toNNReal_coe, hhit_map s v]
    | succ m ih =>
      obtain ⟨_, tm, _, htm_eq, _, _, _, _, _, _, _⟩ := cross_spec hb₁ t₀ huv m
      have hsig : crossSigma (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) (m + 1) =
          (f (crossSigma (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) (m + 1)).toNNReal : ℝ≥0∞) := by
        change hitRat (fun q => b₂ q) (crossTau (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) m)
          (b₂ (f u)) =
          (f (hitRat (fun q => b₁ q) (crossTau (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) m)
            (b₁ u)).toNNReal : ℝ≥0∞)
        rw [ih.2, htm_eq, ENNReal.toNNReal_coe, hhit_map tm u]
      refine ⟨hsig, ?_⟩
      obtain ⟨s, _, hs_eq, _, _, _, _, _, _, _, _⟩ := cross_spec hb₁ t₀ huv (m + 1)
      change hitRat (fun q => b₂ q) (crossSigma (fun q => b₂ q) (f t₀ : ℝ≥0∞) (b₂ (f u)) (b₂ (f v)) (m + 1))
        (b₂ (f v)) =
        (f (hitRat (fun q => b₁ q) (crossSigma (fun q => b₁ q) (t₀ : ℝ≥0∞) (b₁ u) (b₁ v) (m + 1))
          (b₁ v)).toNNReal : ℝ≥0∞)
      rw [hsig, hs_eq, ENNReal.toNNReal_coe, hhit_map s v]
  refine ⟨hcross, fun i j => ?_⟩
  obtain ⟨si, ti, hsi, hti, hsiti, hmi⟩ := crossMin_eq_sInf hb₁ t₀ huv i
  obtain ⟨sj, tj, hsj, htj, hsjtj, hmj⟩ := crossMin_eq_sInf hb₁ t₀ huv j
  obtain ⟨si', ti', hsi', hti', hsiti', hmi'⟩ := crossMin_eq_sInf hb₂ (f t₀) huv₂ i
  obtain ⟨sj', tj', hsj', htj', hsjtj', hmj'⟩ := crossMin_eq_sInf hb₂ (f t₀) huv₂ j
  have hsi_eq : si' = f si := by
    have := (hcross i).1; rw [hsi', hsi, ENNReal.toNNReal_coe] at this; exact_mod_cast this
  have hti_eq : ti' = f ti := by
    have := (hcross i).2; rw [hti', hti, ENNReal.toNNReal_coe] at this; exact_mod_cast this
  have hsj_eq : sj' = f sj := by
    have := (hcross j).1; rw [hsj', hsj, ENNReal.toNNReal_coe] at this; exact_mod_cast this
  have htj_eq : tj' = f tj := by
    have := (hcross j).2; rw [htj', htj, ENNReal.toNNReal_coe] at this; exact_mod_cast this
  -- Relate sInf (b₂ '' Icc (f s) (f t)) to b₂ (f x) where x minimizes b₁ on [s, t]
  have hmin_map : ∀ (s t : ℝ≥0), s ≤ t →
      ∃ x ∈ Set.Icc s t, sInf (b₁ '' Set.Icc s t) = b₁ x ∧
        sInf (b₂ '' Set.Icc (f s) (f t)) = b₂ (f x) := by
    intro s t hst
    obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hst⟩ hb₁.1.continuousOn
    refine ⟨x, hx, ?_, ?_⟩
    · apply le_antisymm
      · exact csInf_le (isCompact_Icc.image hb₁.1).bddBelow ⟨x, hx, rfl⟩
      · apply le_csInf (Set.Nonempty.image b₁ ⟨x, hx⟩)
        rintro _ ⟨y, hy, rfl⟩
        exact hxmin hy
    · have hfx_mem : f x ∈ Set.Icc (f s) (f t) := ⟨hf_mono.monotone hx.1, hf_mono.monotone hx.2⟩
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image hb₂.1).bddBelow ⟨f x, hfx_mem, rfl⟩
      · apply le_csInf (Set.Nonempty.image b₂ ⟨f x, hfx_mem⟩)
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hsz, hfz⟩ := hf_surj s y hy.1
        have hzt : z ≤ t := by
          by_contra hgt
          have := hf_mono (not_le.mp hgt)
          rw [hfz] at this
          exact (not_lt_of_ge hy.2) this
        rw [← hfz]
        exact (hord x z).mp (hxmin ⟨hsz, hzt⟩)
  obtain ⟨xi, _, hbi1, hbi2⟩ := hmin_map si ti hsiti.le
  obtain ⟨xj, _, hbj1, hbj2⟩ := hmin_map sj tj hsjtj.le
  rw [hmi, hmj, hmi', hmj', hsi_eq, hti_eq, hsj_eq, htj_eq, hbi1, hbj1, hbi2, hbj2]
  simp only [EReal.coe_lt_coe_iff]
  exact hlt xi xj

/-- Master deterministic reduction: if `b₁, b₂` are good paths, `b₁` attains its `[0, 1]` maximum
in `(0, 1)` and its `[2, 3]` minimum in `(2, 3)`, and `f` continuously reduces `b₁` to `b₂`, then
the shifted upcrossing-minimum bit sequence of `b₁` starting at `3` matches that of `±b₂` starting
at some rational `q₂` for some rational intervals `[p₁, q₁]` and `[p₂, q₂]` and shifts `d₁, d₂`. -/
lemma deterministic_reduction {b₁ b₂ : ℝ≥0 → ℝ}
    (hb₁ : PathGood b₁) (hb₂ : PathGood b₂)
    (h0_lt : b₁ 0 < pathMax b₁ 0 1) (h1_lt : b₁ 1 < pathMax b₁ 0 1)
    (h2_gt : pathMin b₁ 2 3 < b₁ 2) (h3_gt : pathMin b₁ 2 3 < b₁ 3)
    (hred : ∃ f : ℝ≥0 → ℝ≥0, Continuous f ∧ ∀ t s : ℝ≥0, b₁ t = b₁ s ↔ b₂ (f t) = b₂ (f s)) :
    ∃ (sgn : Bool) (p₁ q₁ p₂ q₂ : ℚ≥0) (d₁ d₂ : ℕ),
      p₁ < q₁ ∧ q₁ < p₂ ∧ p₂ < q₂ ∧
      let b₂' : ℝ≥0 → ℝ := if sgn then b₂ else fun t => -b₂ t
      let a₁ := min (pathMax b₁ 0 1) (pathMin b₁ 2 3)
      let c₁ := max (pathMax b₁ 0 1) (pathMin b₁ 2 3)
      let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
      let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
      ∀ j : ℕ,
        decide (crossMin (fun q => b₁ q) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                crossMin (fun q => b₁ q) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
        decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j)) := by
  obtain ⟨f, hf_cont, heq⟩ := hred
  have hnc : b₁ 0 ≠ b₁ 1 := by simpa using hb₁.2.1 0 1 zero_lt_one
  have hord_cases := order_equiv_or_anti hb₁.1 hb₂.1 hf_cont hnc heq
  -- Uniform helper once sign is chosen
  have hcore : ∀ (b₂' : ℝ≥0 → ℝ), PathGood b₂' →
      (∀ t s : ℝ≥0, b₁ t ≤ b₁ s ↔ b₂' (f t) ≤ b₂' (f s)) →
      ∃ (p₁ q₁ p₂ q₂ : ℚ≥0) (d₁ d₂ : ℕ),
        p₁ < q₁ ∧ q₁ < p₂ ∧ p₂ < q₂ ∧
        let a₁ := min (pathMax b₁ 0 1) (pathMin b₁ 2 3)
        let c₁ := max (pathMax b₁ 0 1) (pathMin b₁ 2 3)
        let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        ∀ j : ℕ,
          decide (crossMin (fun q => b₁ q) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                  crossMin (fun q => b₁ q) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
          decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                  crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j)) := by
    intro b₂' hb₂' hord
    obtain ⟨hf_mono, hf_top⟩ := f_strictMono_tendsto_atTop hb₁ hb₂' hf_cont hord
    -- Attain u ∈ (0, 1) with b₁ u = pathMax b₁ 0 1 and v ∈ (2, 3) with b₁ v = pathMin b₁ 2 3
    obtain ⟨u, hu_mem, hu_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ≥0), le_rfl, zero_le_one⟩ hb₁.1.continuousOn
    obtain ⟨v, hv_mem, hv_min⟩ :=
      (isCompact_Icc (a := (2 : ℝ≥0)) (b := (3 : ℝ≥0))).exists_isMinOn
        ⟨(2 : ℝ≥0), le_rfl, by norm_num⟩ hb₁.1.continuousOn
    have hbu_eq : b₁ u = pathMax b₁ 0 1 := by
      unfold pathMax
      apply le_antisymm
      · exact le_csSup (isCompact_Icc.image hb₁.1).bddAbove ⟨u, by simpa using hu_mem, rfl⟩
      · apply csSup_le (Set.Nonempty.image b₁ ⟨u, by simpa using hu_mem⟩)
        rintro _ ⟨t, ht, rfl⟩
        exact hu_max (by simpa using ht)
    have hbv_eq : b₁ v = pathMin b₁ 2 3 := by
      unfold pathMin
      apply le_antisymm
      · apply le_csInf (Set.Nonempty.image b₁ ⟨v, by simpa using hv_mem⟩)
        rintro _ ⟨t, ht, rfl⟩
        exact hv_min (by simpa using ht)
      · exact csInf_le (isCompact_Icc.image hb₁.1).bddBelow ⟨v, by simpa using hv_mem, rfl⟩
    have hu_gt0 : (0 : ℝ≥0) < u := lt_of_le_of_ne hu_mem.1 (fun h => h0_lt.ne (by rw [h, hbu_eq]))
    have hu_lt1 : u < (1 : ℝ≥0) := lt_of_le_of_ne hu_mem.2 (fun h => h1_lt.ne (by rw [← h, hbu_eq]))
    have hv_gt2 : (2 : ℝ≥0) < v := lt_of_le_of_ne hv_mem.1 (fun h => h2_gt.ne' (by rw [h, hbv_eq]))
    have hv_lt3 : v < (3 : ℝ≥0) := lt_of_le_of_ne hv_mem.2 (fun h => h3_gt.ne' (by rw [← h, hbv_eq]))
    -- Choose rational intervals [p₁, q₁] around f u inside (f 0, f 1) and [p₂, q₂] around f v inside (f 2, f 3)
    obtain ⟨p₁, hp₁_lo, hp₁_hi⟩ := exists_nnrat_between (hf_mono hu_gt0)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_nnrat_between (hf_mono hu_lt1)
    obtain ⟨p₂, hp₂_lo, hp₂_hi⟩ := exists_nnrat_between (hf_mono hv_gt2)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_nnrat_between (hf_mono hv_lt3)
    have hf1_lt_f2 : f 1 < f 2 := hf_mono (by norm_num)
    have hp1q1 : p₁ < q₁ := by exact_mod_cast hp₁_hi.trans hq₁_lo
    have hq1p2 : q₁ < p₂ := by exact_mod_cast (hq₁_hi.trans hf1_lt_f2).trans hp₂_lo
    have hp2q2 : p₂ < q₂ := by exact_mod_cast hp₂_hi.trans hq₂_lo
    -- Show pathMax b₂' p₁ q₁ = b₂' (f u) and pathMin b₂' p₂ q₂ = b₂' (f v)
    have hf_inv_Icc : ∀ {a c y : ℝ≥0}, a ≤ c → f a ≤ y → y ≤ f c → ∃ x ∈ Set.Icc a c, f x = y := by
      intro a c y hac h1 h2
      exact intermediate_value_Icc hac hf_cont.continuousOn ⟨h1, h2⟩
    have hmax2 : pathMax b₂' p₁ q₁ = b₂' (f u) := by
      unfold pathMax
      have hfu_mem : f u ∈ Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0) := ⟨hp₁_hi.le, hq₁_lo.le⟩
      apply le_antisymm
      · apply csSup_le (Set.Nonempty.image b₂' ⟨f u, hfu_mem⟩)
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hf_inv_Icc zero_le_one (hp₁_lo.le.trans hy.1) (hy.2.trans hq₁_hi.le)
        exact (hord x u).mp (hu_max hx)
      · exact le_csSup (isCompact_Icc.image hb₂'.1).bddAbove ⟨f u, hfu_mem, rfl⟩
    have hmin2 : pathMin b₂' p₂ q₂ = b₂' (f v) := by
      unfold pathMin
      have hfv_mem : f v ∈ Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0) := ⟨hp₂_hi.le, hq₂_lo.le⟩
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image hb₂'.1).bddBelow ⟨f v, hfv_mem, rfl⟩
      · apply le_csInf (Set.Nonempty.image b₂' ⟨f v, hfv_mem⟩)
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hf_inv_Icc (by norm_num : (2 : ℝ≥0) ≤ 3)
          (hp₂_lo.le.trans hy.1) (hy.2.trans hq₂_hi.le)
        exact (hord v x).mp (hv_min hx)
    -- Now compare a₁ < c₁ via u and v
    have hne_uv : b₁ u ≠ b₁ v := by
      rw [hbu_eq, hbv_eq]
      exact (hb₁.2.2.1 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)).2.2.1
    -- Pick u_lo, u_hi ∈ {u, v} with b₁ u_lo = a₁ < c₁ = b₁ u_hi
    have hex_lo_hi : ∃ u_lo u_hi : ℝ≥0,
        b₁ u_lo = min (pathMax b₁ 0 1) (pathMin b₁ 2 3) ∧
        b₁ u_hi = max (pathMax b₁ 0 1) (pathMin b₁ 2 3) ∧
        b₂' (f u_lo) = min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂) ∧
        b₂' (f u_hi) = max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂) ∧
        b₁ u_lo < b₁ u_hi := by
      rcases lt_or_gt_of_ne hne_uv with hlt | hgt
      · have hlt2 : b₂' (f u) < b₂' (f v) := by
          rw [lt_iff_le_not_ge, ← hord, ← hord, ← lt_iff_le_not_ge]; exact hlt
        exact ⟨u, v, by rw [← hbu_eq, ← hbv_eq, min_eq_left hlt.le],
          by rw [← hbu_eq, ← hbv_eq, max_eq_right hlt.le],
          by rw [hmax2, hmin2, min_eq_left hlt2.le],
          by rw [hmax2, hmin2, max_eq_right hlt2.le], hlt⟩
      · have hgt2 : b₂' (f v) < b₂' (f u) := by
          rw [lt_iff_le_not_ge, ← hord, ← hord, ← lt_iff_le_not_ge]; exact hgt
        exact ⟨v, u, by rw [← hbu_eq, ← hbv_eq, min_eq_right hgt.le],
          by rw [← hbu_eq, ← hbv_eq, max_eq_left hgt.le],
          by rw [hmax2, hmin2, min_eq_right hgt2.le],
          by rw [hmax2, hmin2, max_eq_left hgt2.le], hgt⟩
    obtain ⟨u_lo, u_hi, ha₁_eq, hc₁_eq, ha₂_eq, hc₂_eq, hlo_hi⟩ := hex_lo_hi
    have hlo_hi2 : b₂' (f u_lo) < b₂' (f u_hi) := by
      rw [lt_iff_le_not_ge, ← hord, ← hord, ← lt_iff_le_not_ge]; exact hlo_hi
    -- Shift on b₁ from v to 3 (v < 3), and on b₂' from f v to q₂ (f v < q₂)
    obtain ⟨K₁, hK₁⟩ := cross_shift hb₁ hv_lt3.le hlo_hi
    obtain ⟨K₂, hK₂⟩ := cross_shift hb₂' hq₂_lo.le hlo_hi2
    have hinv := (cross_order_invariant hb₁ hb₂' hf_cont hf_mono hf_top hord v u_lo u_hi hlo_hi).2
    refine ⟨p₁, q₁, p₂, q₂, K₂ + 1, K₁ + 1, hp1q1, hq1p2, hp2q2, ?_⟩
    dsimp only
    intro j
    have hcross_eq1 : ∀ m : ℕ, 1 ≤ m →
        crossMin (fun q => b₁ q) (3 : ℝ≥0∞) (b₁ u_lo) (b₁ u_hi) m =
        crossMin (fun q => b₁ q) (v : ℝ≥0∞) (b₁ u_lo) (b₁ u_hi) (K₁ + m) := by
      intro m hm
      obtain ⟨hs, ht⟩ := hK₁ m hm
      have hs' : crossSigma (fun q => b₁ q) (3 : ℝ≥0∞) (b₁ u_lo) (b₁ u_hi) m =
          crossSigma (fun q => b₁ q) (v : ℝ≥0∞) (b₁ u_lo) (b₁ u_hi) (K₁ + m) := by
        simpa using hs
      have ht' : crossTau (fun q => b₁ q) (3 : ℝ≥0∞) (b₁ u_lo) (b₁ u_hi) m =
          crossTau (fun q => b₁ q) (v : ℝ≥0∞) (b₁ u_lo) (b₁ u_hi) (K₁ + m) := by
        simpa using ht
      simp only [crossMin, hs', ht']
    have hcross_eq2 : ∀ m : ℕ, 1 ≤ m →
        crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) (b₂' (f u_lo)) (b₂' (f u_hi)) m =
        crossMin (fun q => b₂' q) (f v : ℝ≥0∞) (b₂' (f u_lo)) (b₂' (f u_hi)) (K₂ + m) := by
      intro m hm
      obtain ⟨hs, ht⟩ := hK₂ m hm
      simp only [crossMin, hs, ht]
    rw [← ha₁_eq, ← hc₁_eq, ← ha₂_eq, ← hc₂_eq]
    rw [hcross_eq1 (K₂ + 1 + 2 * j + 1) (by omega),
        hcross_eq1 (K₂ + 1 + 2 * j) (by omega),
        hcross_eq2 (K₁ + 1 + 2 * j + 1) (by omega),
        hcross_eq2 (K₁ + 1 + 2 * j) (by omega)]
    have hidx1 : K₁ + (K₂ + 1 + 2 * j + 1) = K₂ + (K₁ + 1 + 2 * j + 1) := by omega
    have hidx2 : K₁ + (K₂ + 1 + 2 * j) = K₂ + (K₁ + 1 + 2 * j) := by omega
    rw [hidx1, hidx2]
    exact decide_eq_decide.mpr (hinv _ _)
  rcases hord_cases with hord | hanti
  · obtain ⟨p₁, q₁, p₂, q₂, d₁, d₂, h1, h2, h3, hbits⟩ := hcore b₂ hb₂ hord
    exact ⟨true, p₁, q₁, p₂, q₂, d₁, d₂, h1, h2, h3, by simpa using hbits⟩
  · obtain ⟨p₁, q₁, p₂, q₂, d₁, d₂, h1, h2, h3, hbits⟩ := hcore (fun t => -b₂ t) hb₂.neg hanti
    exact ⟨false, p₁, q₁, p₂, q₂, d₁, d₂, h1, h2, h3, by simpa using hbits⟩

/-! ## Section 3: Almost-Sure Properties of Brownian Motion -/

open OMA.S_mo_344653

lemma isBrownian_neg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) :
    IsBrownian P (fun t ω => -W t ω) := by
  refine ⟨fun t => (hW.1 t).neg, ?_, fun ω => (hW.2.2.1 ω).neg, ?_, ?_⟩
  · filter_upwards [hW.2.1] with ω hω
    simp [hω]
  · intro s t hst
    have hfun : (fun ω => -W t ω - -W s ω) = (fun x : ℝ => -x) ∘ (fun ω => W t ω - W s ω) := by
      ext ω; simp [Function.comp]; ring
    rw [hfun, ← Measure.map_map (f := fun ω => W t ω - W s ω) (g := fun x : ℝ => -x)
      measurable_neg ((hW.1 t).sub (hW.1 s)), hW.2.2.2.1 s t hst, gaussianReal_map_neg, neg_zero]
  · intro n u hu
    have hcomp := (hW.2.2.2.2 n u hu).comp (fun _ => fun x : ℝ => -x) (fun _ => measurable_neg)
    have hfun : (fun (i : Fin n) (ω : Ω) => -W (u i.succ) ω - -W (u i.castSucc) ω) =
        (fun i => (fun x : ℝ => -x) ∘ (fun ω => W (u i.succ) ω - W (u i.castSucc) ω)) := by
      ext i ω; simp [Function.comp]; ring
    rwa [hfun]

lemma isBrownian_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) (t₀ : ℝ≥0) :
    IsBrownian P (fun t ω => W (t₀ + t) ω - W t₀ ω) := by
  refine ⟨fun t => (hW.1 (t₀ + t)).sub (hW.1 t₀), ?_, ?_, ?_, ?_⟩
  · exact ae_of_all P (fun ω => by simp)
  · intro ω
    exact ((hW.2.2.1 ω).comp (continuous_const.add continuous_id)).sub continuous_const
  · intro s t hst
    have hfun : (fun ω => (W (t₀ + t) ω - W t₀ ω) - (W (t₀ + s) ω - W t₀ ω)) =
        (fun ω => W (t₀ + t) ω - W (t₀ + s) ω) := by ext ω; ring
    have hadd_le : t₀ + s ≤ t₀ + t := by gcongr
    have hsub : (t₀ + t) - (t₀ + s) = t - s := by
      apply NNReal.eq
      rw [NNReal.coe_sub hadd_le, NNReal.coe_sub hst]
      push_cast; ring
    rw [hfun, hW.2.2.2.1 (t₀ + s) (t₀ + t) hadd_le, hsub]
  · intro n u hu
    have hu' : Monotone (fun i => t₀ + u i) := fun i j hij => by dsimp; gcongr; exact hu hij
    have hfun : (fun (i : Fin n) (ω : Ω) =>
          (W (t₀ + u i.succ) ω - W t₀ ω) - (W (t₀ + u i.castSucc) ω - W t₀ ω)) =
        (fun i ω => W (t₀ + u i.succ) ω - W (t₀ + u i.castSucc) ω) := by
      ext i ω; ring
    rw [hfun]
    exact hW.2.2.2.2 n (fun i => t₀ + u i) hu'

lemma gaussianReal_singleton_eq_zero {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal 0 v {c} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  exact measure_singleton c

lemma gaussianReal_Ici_pos {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    0 < gaussianReal 0 v (Set.Ici c) := by
  rw [gaussianReal_apply_eq_integral 0 hv (Set.Ici c)]
  rw [ENNReal.ofReal_pos]
  have hint : Integrable (gaussianPDFReal 0 v) volume := integrable_gaussianPDFReal 0 v
  have hsub : Set.Icc c (c + 1) ⊆ Set.Ici c := fun x hx => hx.1
  have hcont : Continuous (gaussianPDFReal 0 v) := by
    unfold gaussianPDFReal
    fun_prop
  obtain ⟨x₀, _, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨c, le_rfl, by linarith⟩ : (Set.Icc c (c + 1)).Nonempty) hcont.continuousOn
  have hm_pos : 0 < gaussianPDFReal 0 v x₀ := gaussianPDFReal_pos 0 v x₀ hv
  have hle1 : ∫ x in Set.Icc c (c + 1), gaussianPDFReal 0 v x₀ ≤
      ∫ x in Set.Icc c (c + 1), gaussianPDFReal 0 v x := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
    intro x hx
    exact hx₀_min hx
  have hle2 : ∫ x in Set.Icc c (c + 1), gaussianPDFReal 0 v x ≤
      ∫ x in Set.Ici c, gaussianPDFReal 0 v x := by
    apply setIntegral_mono_set hint.integrableOn
    · exact ae_of_all _ (fun x => gaussianPDFReal_nonneg 0 v x)
    · exact Eventually.of_forall hsub
  have hconst_val : ∫ _ in Set.Icc c (c + 1), gaussianPDFReal 0 v x₀ = gaussianPDFReal 0 v x₀ := by
    simp
  linarith

lemma gaussianReal_Ioi_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Ioi 0) = 1 / 2 := by
  have hsymm : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Ioi 0) := by
    have hmap := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at hmap
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext x; simp
    rw [hpre]
  have hunion : Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi 0 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) {0} := Set.disjoint_singleton_right.mpr (by simp)
  have hd2 : Disjoint (Set.Iio (0 : ℝ) ∪ {0}) (Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi] at hx1 hx2
    rcases hx1 with h | h
    · exact lt_asymm h hx2
    · rw [h] at hx2; exact lt_irrefl 0 hx2
  have htot : gaussianReal 0 v Set.univ = 1 := measure_univ
  rw [← hunion, measure_union hd2 measurableSet_Ioi, measure_union hd1 (measurableSet_singleton 0),
    gaussianReal_singleton_eq_zero hv 0, add_zero, hsymm] at htot
  have h2 : 2 * gaussianReal 0 v (Set.Ioi 0) = 1 := by rw [two_mul]; exact htot
  have h12 : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
    (h2.trans h12.symm)

lemma gaussianReal_Iio_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Iio 0) = 1 / 2 := by
  have hmap := gaussianReal_map_neg (μ := 0) (v := v)
  rw [neg_zero] at hmap
  rw [← hmap, Measure.map_apply measurable_neg measurableSet_Iio]
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext x; simp
  rw [hpre]
  exact gaussianReal_Ioi_zero_eq_half hv

lemma gaussianReal_chebyshev (v : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    gaussianReal 0 v {x : ℝ | c ≤ |x|} ≤ ENNReal.ofReal ((v : ℝ) / c ^ 2) := by
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := gaussianReal 0 v)
    (X := id) (memLp_id_gaussianReal 2) hc
  simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal] at hcheb
  simpa [Real.norm_eq_abs] using hcheb

lemma gaussianReal_scale_Ici {v : ℝ≥0} (hv : 0 < v) (k : ℝ) :
    gaussianReal 0 v (Set.Ici (k * Real.sqrt v)) = gaussianReal 0 1 (Set.Ici k) := by
  have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hv_eq : NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) * 1 = v := by
    apply NNReal.eq
    simp [Real.sq_sqrt v.coe_nonneg]
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
  rw [mul_zero, hv_eq] at hmap
  rw [← hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Ici]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici]
  rw [mul_comm k (Real.sqrt v)]
  exact mul_le_mul_iff_right₀ hsqrt_pos

/-- First Borel-Cantelli lemma for a sequence of measurable sets with summable measures. -/
lemma ae_eventually_not_mem_of_tsum_lt_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Set Ω} (hsum : ∑' k, P (E k) < ⊤) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ k ≥ N, ω ∉ E k := by
  have hzero : P (⋂ N : ℕ, ⋃ k ≥ N, E k) = 0 := by
    have hle : ∀ N : ℕ, P (⋂ M : ℕ, ⋃ k ≥ M, E k) ≤ ∑' k : ℕ, P (E (N + k)) := by
      intro N
      calc P (⋂ M : ℕ, ⋃ k ≥ M, E k)
          ≤ P (⋃ k ≥ N, E k) := measure_mono (Set.iInter_subset _ N)
        _ = P (⋃ k : ℕ, E (N + k)) := by
            congr 1
            ext ω
            simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨k, hk, hmem⟩
              exact ⟨k - N, by rwa [Nat.add_sub_of_le hk]⟩
            · rintro ⟨k, hmem⟩
              exact ⟨N + k, Nat.le_add_right N k, hmem⟩
        _ ≤ ∑' k : ℕ, P (E (N + k)) := measure_iUnion_le _
    have htend : Tendsto (fun N : ℕ => ∑' k : ℕ, P (E (N + k))) atTop (nhds 0) := by
      have hsub : ∀ N : ℕ, (∑ k ∈ Finset.range N, P (E k)) + (∑' k, P (E (N + k))) = ∑' k, P (E k) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, add_assoc]
          have hshift : P (E N) + ∑' k, P (E (N + 1 + k)) = ∑' k, P (E (N + k)) := by
            symm
            rw [tsum_eq_zero_add' ENNReal.summable]
            congr 1; congr 1; ext k
            rw [show N + (k + 1) = N + 1 + k by omega]
          rw [hshift, ih]
      have hlim_part : Tendsto (fun N => ∑ k ∈ Finset.range N, P (E k)) atTop (nhds (∑' k, P (E k))) :=
        ENNReal.summable.hasSum.tendsto_sum_nat
      have htail_eq : ∀ N, ∑' k, P (E (N + k)) = (∑' k, P (E k)) - ∑ k ∈ Finset.range N, P (E k) := by
        intro N
        exact ENNReal.eq_sub_of_add_eq' hsum.ne (by rw [add_comm]; exact hsub N)
      simp_rw [htail_eq]
      have hsub_tend := ENNReal.Tendsto.sub tendsto_const_nhds hlim_part (Or.inl hsum.ne)
      simpa [tsub_self] using hsub_tend
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) (zero_le)
  rw [ae_iff]
  have hcompl : {ω | ¬ ∃ N : ℕ, ∀ k ≥ N, ω ∉ E k} = ⋂ N : ℕ, ⋃ k ≥ N, E k := by
    ext ω
    simp
  rw [hcompl]
  exact hzero

/-- Abstract oscillation lemma: if `A k ~ N(0, v k)` and `B k ~ N(0, 4 (k+2)^2 v k)` are
independent over finite blocks, then a.s. `A k + B k > (k+2) * √(v k)` for infinitely many `k`. -/
lemma ae_big_sum_io {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0}
    (hv : ∀ k, 0 < v k)
    (hAm : ∀ k, Measurable (A k)) (hBm : ∀ k, Measurable (B k))
    (hAlaw : ∀ k, P.map (A k) = gaussianReal 0 (v k))
    (hBlaw : ∀ k, P.map (B k) = gaussianReal 0 (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 * v k))
    (hBindep : ∀ N m : ℕ, iIndepFun (fun j : Fin m => B (N + j.1)) P) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ k ≥ N, ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) < A k ω + B k ω := by
  -- Part 1: |A k| < (k+2) √(v k) eventually a.s. by Chebyshev + Borel-Cantelli
  let E : ℕ → Set Ω := fun k => {ω | ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ |A k ω|}
  have hE_sum : ∑' k : ℕ, P (E k) < ⊤ := by
    have hle : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      intro k
      have hc : 0 < ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) :=
        mul_pos (by positivity) (Real.sqrt_pos.mpr (hv k))
      have hmeas_set : MeasurableSet {x : ℝ | ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ |x|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      have hpe : P (E k) = gaussianReal 0 (v k) {x : ℝ | ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ |x|} := by
        rw [← hAlaw k, Measure.map_apply (hAm k) hmeas_set]
        rfl
      rw [hpe]
      calc gaussianReal 0 (v k) {x : ℝ | ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ |x|}
          ≤ ENNReal.ofReal ((v k : ℝ) / (((k + 2 : ℕ) : ℝ) * Real.sqrt (v k)) ^ 2) :=
            gaussianReal_chebyshev (v k) hc
        _ = ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
            congr 1
            rw [mul_pow, Real.sq_sqrt (v k).coe_nonneg]
            have hvp : (v k : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hv k).ne'
            field_simp [hvp]
    have hreal_summ : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    calc ∑' k : ℕ, P (E k)
        ≤ ∑' k : ℕ, ENNReal.ofReal (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := ENNReal.tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hreal_summ).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hA_ae : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ k ≥ N, |A k ω| < ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) := by
    filter_upwards [ae_eventually_not_mem_of_tsum_lt_top hE_sum] with ω ⟨N, hN⟩
    exact ⟨N, fun k hk => not_le.mp (hN k hk)⟩
  -- Part 2: B k ≥ 2 (k+2) √(v k) infinitely often a.s. by finite independence
  let c : ℝ≥0∞ := gaussianReal 0 1 (Set.Ici 1)
  have hc_pos : 0 < c := gaussianReal_Ici_pos one_ne_zero 1
  have hc_le1 : c ≤ 1 := by calc c ≤ gaussianReal 0 1 Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ
  have hB_ae : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ k ≥ N, 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ B k ω := by
    rw [ae_all_iff]
    intro N
    rw [ae_iff]
    have hset_eq : {ω | ¬ ∃ k ≥ N, 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ B k ω} =
        ⋂ m : ℕ, ⋂ j : Fin m, {ω | B (N + j.1) ω < 2 * ((N + j.1 + 2 : ℕ) : ℝ) * Real.sqrt (v (N + j.1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le, Set.mem_iInter]
      constructor
      · intro h m j
        exact h (N + j.1) (Nat.le_add_right N j.1)
      · intro h k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact h (d + 1) ⟨d, Nat.lt_succ_self d⟩
    rw [hset_eq]
    have hle_pow : ∀ m : ℕ,
        P (⋂ m' : ℕ, ⋂ j : Fin m',
          {ω | B (N + j.1) ω < 2 * ((N + j.1 + 2 : ℕ) : ℝ) * Real.sqrt (v (N + j.1))}) ≤
        (1 - c) ^ m := by
      intro m
      calc P (⋂ m' : ℕ, ⋂ j : Fin m', _)
          ≤ P (⋂ j : Fin m,
              {ω | B (N + j.1) ω < 2 * ((N + j.1 + 2 : ℕ) : ℝ) * Real.sqrt (v (N + j.1))}) :=
            measure_mono (Set.iInter_subset _ m)
        _ = ∏ j : Fin m,
              P {ω | B (N + j.1) ω < 2 * ((N + j.1 + 2 : ℕ) : ℝ) * Real.sqrt (v (N + j.1))} := by
            have hind := hBindep N m
            have hbi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind Finset.univ
              (sets := fun j => Set.Iio (2 * ((N + j.1 + 2 : ℕ) : ℝ) * Real.sqrt (v (N + j.1))))
              (fun _ _ => measurableSet_Iio)
            simpa [Set.preimage, Set.mem_Iio] using hbi
        _ = ∏ _j : Fin m, (1 - c) := by
            apply Finset.prod_congr rfl
            intro j _
            let k := N + j.1
            let w : ℝ≥0 := 4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 * v k
            have hw_pos : 0 < w := mul_pos (mul_pos (by norm_num) (pow_pos (by positivity) 2)) (hv k)
            have hsqrt_w : Real.sqrt w = 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) := by
              have hw_coe : (w : ℝ) = (2 * ((k + 2 : ℕ) : ℝ)) ^ 2 * (v k : ℝ) := by
                simp only [w]; push_cast; ring
              rw [hw_coe, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            have hcompl_eq :
                P {ω | B k ω < 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k)} =
                1 - P {ω | 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ B k ω} := by
              have hms : MeasurableSet {ω | 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ B k ω} :=
                measurableSet_le measurable_const (hBm k)
              have hcset : {ω | B k ω < 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k)} =
                  {ω | 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ B k ω}ᶜ := by
                ext ω; simp
              rw [hcset, measure_compl hms (measure_ne_top P _), measure_univ]
            rw [hcompl_eq]
            congr 1
            have hmap_apply : P {ω | 2 * ((k + 2 : ℕ) : ℝ) * Real.sqrt (v k) ≤ B k ω} =
                gaussianReal 0 w (Set.Ici (1 * Real.sqrt w)) := by
              rw [one_mul, hsqrt_w, ← hBlaw k, Measure.map_apply (hBm k) measurableSet_Ici]
              rfl
            rw [hmap_apply, gaussianReal_scale_Ici hw_pos 1]
        _ = (1 - c) ^ m := by simp
    have hlt1 : 1 - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc_pos.ne'
    have htend : Tendsto (fun m : ℕ => (1 - c) ^ m) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_pow)) zero_le
  -- Combine Parts 1 and 2
  filter_upwards [hA_ae, hB_ae] with ω ⟨N₀, hA⟩ hB
  intro N
  obtain ⟨k, hk, hBk⟩ := hB (max N N₀)
  refine ⟨k, (le_max_left N N₀).trans hk, ?_⟩
  have hAk := hA k ((le_max_right N N₀).trans hk)
  have hneg : -(((k + 2 : ℕ) : ℝ) * Real.sqrt (v k)) < A k ω := by linarith [neg_le_abs (A k ω)]
  linarith

/-- Telescoping sum of increments over a strictly increasing finite grid `u`. -/
lemma sum_increments_eq {m : ℕ} {u : Fin (m + 1) → ℝ≥0} (hu : StrictMono u) (g : ℝ≥0 → ℝ)
    {j₁ j₂ : Fin (m + 1)} (hj : j₁ ≤ j₂) :
    g (u j₂) - g (u j₁) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => u j₁ ≤ u i.castSucc ∧ u i.succ ≤ u j₂),
        (g (u i.succ) - g (u i.castSucc)) := by
  have hfilter : Finset.univ.filter (fun i : Fin m => u j₁ ≤ u i.castSucc ∧ u i.succ ≤ u j₂) =
      Finset.univ.filter (fun i : Fin m => j₁.1 ≤ i.1 ∧ i.1 < j₂.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu.le_iff_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Nat.lt_of_succ_le h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Nat.succ_le_of_lt h2⟩
  rw [hfilter]
  clear hfilter
  generalize hd : j₂.1 - j₁.1 = d
  induction d generalizing j₂ with
  | zero =>
    have heq : j₁ = j₂ := Fin.ext (by omega)
    subst heq
    have hemp : Finset.univ.filter (fun i : Fin m => j₁.1 ≤ i.1 ∧ i.1 < j₁.1) = ∅ := by
      ext i; simp
    simp [hemp]
  | succ d ih =>
    let j₂' : Fin (m + 1) := ⟨j₂.1 - 1, by omega⟩
    let i_last : Fin m := ⟨j₂.1 - 1, by omega⟩
    have hj' : j₁ ≤ j₂' := by show j₁.1 ≤ j₂.1 - 1; omega
    have hsub_eq : j₂'.1 - j₁.1 = d := by show j₂.1 - 1 - j₁.1 = d; omega
    have hsplit : Finset.univ.filter (fun i : Fin m => j₁.1 ≤ i.1 ∧ i.1 < j₂.1) =
        insert i_last (Finset.univ.filter (fun i : Fin m => j₁.1 ≤ i.1 ∧ i.1 < j₂'.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      change (j₁.1 ≤ i.1 ∧ i.1 < j₂.1) ↔ i.1 = j₂.1 - 1 ∨ (j₁.1 ≤ i.1 ∧ i.1 < j₂.1 - 1)
      omega
    have hnotmem : i_last ∉ Finset.univ.filter (fun i : Fin m => j₁.1 ≤ i.1 ∧ i.1 < j₂'.1) := by
      simp [i_last, j₂']
    rw [hsplit, Finset.sum_insert hnotmem, ← ih hj' hsub_eq]
    have hcast : i_last.castSucc = j₂' := Fin.ext rfl
    have hsucc : i_last.succ = j₂ := Fin.ext (by change j₂.1 - 1 + 1 = j₂.1; omega)
    rw [hcast, hsucc]
    ring

/-- Finite-grid independence of left increments, gap increment, and right increments. -/
lemma indep_finset_blocks {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W)
    {a b : ℝ≥0} (hab : a ≤ b)
    (F₁ F₂ : Finset ℝ≥0) (hF₁ : ∀ x ∈ F₁, x ≤ a) (hF₂ : ∀ y ∈ F₂, b ≤ y) :
    IndepFun (fun ω (x : F₁) => W x.1 ω - W a ω) (fun ω (y : F₂) => W y.1 ω - W b ω) P ∧
    IndepFun (fun ω => W b ω - W a ω)
      (fun ω => (fun (x : F₁) => W x.1 ω - W a ω, fun (y : F₂) => W y.1 ω - W b ω)) P := by
  let S : Finset ℝ≥0 := F₁ ∪ F₂ ∪ {a, b}
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hScard : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := (Nat.sub_add_cancel hScard).symm
  let e : Fin (m + 1) ↪o ℝ≥0 := S.orderEmbOfFin hm
  let u : Fin (m + 1) → ℝ≥0 := fun i => e i
  have hu_strict : StrictMono u := e.strictMono
  have hu_mem : ∀ x ∈ S, ∃ j : Fin (m + 1), u j = x := by
    intro x hx
    have hrange : Set.range e = (S : Set ℝ≥0) := Finset.range_orderEmbOfFin S hm
    have hx' : x ∈ Set.range e := hrange.symm ▸ hx
    exact hx'
  have hind : iIndepFun (fun (i : Fin m) (ω : Ω) => W (u i.succ) ω - W (u i.castSucc) ω) P :=
    hW.2.2.2.2 m u hu_strict.monotone
  have hmeas_inc : ∀ i : Fin m, Measurable (fun ω => W (u i.succ) ω - W (u i.castSucc) ω) :=
    fun i => (hW.1 _).sub (hW.1 _)
  let I_left : Finset (Fin m) := Finset.univ.filter (fun i => u i.succ ≤ a)
  let I_mid : Finset (Fin m) := Finset.univ.filter (fun i => a ≤ u i.castSucc ∧ u i.succ ≤ b)
  let I_right : Finset (Fin m) := Finset.univ.filter (fun i => b ≤ u i.castSucc)
  have hdisj_LR : Disjoint I_left I_right := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    simp only [I_left, I_right, Finset.mem_filter, Finset.mem_univ, true_and] at hiL hiR
    have hlt : u i.castSucc < u i.succ := hu_strict Fin.castSucc_lt_succ
    exact lt_irrefl (u i.castSucc) (hlt.trans_le (hiL.trans (hab.trans hiR)))
  have hdisj_M_LR : Disjoint I_mid (I_left ∪ I_right) := by
    rw [Finset.disjoint_left]
    intro i hiM hiLR
    simp only [I_mid, I_left, I_right, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hiM hiLR
    have hlt : u i.castSucc < u i.succ := hu_strict Fin.castSucc_lt_succ
    rcases hiLR with hiL | hiR
    · exact lt_irrefl (u i.castSucc) (hlt.trans_le (hiL.trans hiM.1))
    · exact lt_irrefl (u i.castSucc) (hlt.trans_le (hiM.2.trans hiR))
  -- Express W x - W a (for x ∈ F₁) as a measurable function of increments on I_left (or I_left ∪ I_right)
  let φ_L : (I_left → ℝ) → (F₁ → ℝ) := fun v x =>
    - ∑ i ∈ I_left.attach.filter (fun i => x.1 ≤ u i.1.castSucc), v i
  let φ_R : (I_right → ℝ) → (F₂ → ℝ) := fun v y =>
    ∑ i ∈ I_right.attach.filter (fun i => u i.1.succ ≤ y.1), v i
  let φ_M : (I_mid → ℝ) → ℝ := fun v => ∑ i : I_mid, v i
  let φ_LR : ((I_left ∪ I_right : Finset (Fin m)) → ℝ) → (F₁ → ℝ) × (F₂ → ℝ) := fun v =>
    (φ_L (fun i => v ⟨i.1, Finset.mem_union_left _ i.2⟩),
     φ_R (fun i => v ⟨i.1, Finset.mem_union_right _ i.2⟩))
  have hφ_L_eq : (fun ω (x : F₁) => W x.1 ω - W a ω) =
      φ_L ∘ (fun ω (i : I_left) => W (u i.1.succ) ω - W (u i.1.castSucc) ω) := by
    ext ω x
    simp only [Function.comp, φ_L]
    obtain ⟨jx, hjx⟩ := hu_mem x.1 (by simp [S, x.2])
    obtain ⟨ja, hja⟩ := hu_mem a haS
    have hjxa : jx ≤ ja := hu_strict.le_iff_le.mp (by rw [hjx, hja]; exact hF₁ x.1 x.2)
    have htel := sum_increments_eq hu_strict (fun t => W t ω) hjxa
    rw [hjx, hja] at htel
    have hsum_eq : ∑ i ∈ I_left.attach.filter (fun i => x.1 ≤ u i.1.castSucc),
          (W (u i.1.succ) ω - W (u i.1.castSucc) ω) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => x.1 ≤ u i.castSucc ∧ u i.succ ≤ a),
          (W (u i.succ) ω - W (u i.castSucc) ω) := by
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ] at hi ⊢
        have hiL : u i.1.succ ≤ a := (Finset.mem_filter.mp i.2).2
        exact ⟨hi, hiL⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩⟩, ?_, rfl⟩
        simp [hi.1]
      · intro _ _; rfl
    rw [hsum_eq, ← htel]
    ring
  have hφ_R_eq : (fun ω (y : F₂) => W y.1 ω - W b ω) =
      φ_R ∘ (fun ω (i : I_right) => W (u i.1.succ) ω - W (u i.1.castSucc) ω) := by
    ext ω y
    simp only [Function.comp, φ_R]
    obtain ⟨jb, hjb⟩ := hu_mem b hbS
    obtain ⟨jy, hjy⟩ := hu_mem y.1 (by simp [S, y.2])
    have hjby : jb ≤ jy := hu_strict.le_iff_le.mp (by rw [hjb, hjy]; exact hF₂ y.1 y.2)
    have htel := sum_increments_eq hu_strict (fun t => W t ω) hjby
    rw [hjb, hjy] at htel
    rw [htel]
    symm
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ] at hi ⊢
      have hiR : b ≤ u i.1.castSucc := (Finset.mem_filter.mp i.2).2
      exact ⟨hiR, hi⟩
    · intro i₁ _ i₂ _ h; exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩, ?_, rfl⟩
      simp [hi.2]
    · intro _ _; rfl
  have hφ_M_eq : (fun ω => W b ω - W a ω) =
      φ_M ∘ (fun ω (i : I_mid) => W (u i.1.succ) ω - W (u i.1.castSucc) ω) := by
    ext ω
    simp only [Function.comp, φ_M]
    obtain ⟨ja, hja⟩ := hu_mem a haS
    obtain ⟨jb, hjb⟩ := hu_mem b hbS
    have hjab : ja ≤ jb := hu_strict.le_iff_le.mp (by rw [hja, hjb]; exact hab)
    have htel := sum_increments_eq hu_strict (fun t => W t ω) hjab
    rw [hja, hjb] at htel
    rw [htel]
    symm
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i _; exact i.2
    · intro i₁ _ i₂ _ h; exact Subtype.ext h
    · intro i hi; exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hφ_L_meas : Measurable φ_L := by
    apply measurable_pi_lambda
    intro x
    exact (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).neg
  have hφ_R_meas : Measurable φ_R := by
    apply measurable_pi_lambda
    intro y
    exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hφ_M_meas : Measurable φ_M :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hφ_LR_meas : Measurable φ_LR := by
    refine Measurable.prodMk ?_ ?_
    · exact hφ_L_meas.comp (measurable_pi_lambda _ fun i =>
        measurable_pi_apply (⟨i.1, Finset.mem_union_left I_right i.2⟩ : (I_left ∪ I_right : Finset (Fin m))))
    · exact hφ_R_meas.comp (measurable_pi_lambda _ fun i =>
        measurable_pi_apply (⟨i.1, Finset.mem_union_right I_left i.2⟩ : (I_left ∪ I_right : Finset (Fin m))))
  constructor
  · rw [hφ_L_eq, hφ_R_eq]
    exact (hind.indepFun_finset I_left I_right hdisj_LR hmeas_inc).comp hφ_L_meas hφ_R_meas
  · have hpair_eq : (fun ω => (fun (x : F₁) => W x.1 ω - W a ω, fun (y : F₂) => W y.1 ω - W b ω)) =
        φ_LR ∘ (fun ω (i : (I_left ∪ I_right : Finset (Fin m))) => W (u i.1.succ) ω - W (u i.1.castSucc) ω) := by
      ext ω
      · exact congrFun (congrFun hφ_L_eq ω) _
      · exact congrFun (congrFun hφ_R_eq ω) _
    rw [hφ_M_eq, hpair_eq]
    exact (hind.indepFun_finset I_mid (I_left ∪ I_right) hdisj_M_LR hmeas_inc).comp hφ_M_meas hφ_LR_meas

/-- Helper: `comap (fun ω i => f i ω)` equals the directed `⨆ F : Finset ι, comap (fun ω (x : F) => f x ω)`. -/
lemma comap_pi_eq_iSup_finset {Ω ι : Type*} (f : ι → Ω → ℝ) :
    MeasurableSpace.comap (fun ω i => f i ω) inferInstance =
    (⨆ F : Finset ι, MeasurableSpace.comap (fun ω (x : F) => f x.1 ω) inferInstance) := by
  have hpi : MeasurableSpace.comap (fun ω i => f i ω) inferInstance =
      ⨆ x : ι, MeasurableSpace.comap (f x) inferInstance := by
    change MeasurableSpace.comap (fun ω i => f i ω) (⨆ x : ι, MeasurableSpace.comap (fun g : ι → ℝ => g x) inferInstance) = _
    rw [MeasurableSpace.comap_iSup]
    congr 1; ext x; rw [MeasurableSpace.comap_comp]
  rw [hpi]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    have hcomp : f x = (fun g : ({x} : Finset ι) → ℝ => g ⟨x, Finset.mem_singleton_self x⟩) ∘
        (fun ω (y : ({x} : Finset ι)) => f y.1 ω) := rfl
    refine le_iSup_of_le {x} ?_
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · refine iSup_le fun F => ?_
    change MeasurableSpace.comap (fun ω (x : F) => f x.1 ω)
      (⨆ x : F, MeasurableSpace.comap (fun g : F → ℝ => g x) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun x => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup (fun y : ι => MeasurableSpace.comap (f y) inferInstance) x.1

/-- Past increments on `ℚ≥0 ∩ [0, d]` are independent of future increments on `d + ℚ≥0`. -/
lemma indep_past_future {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) (d : ℝ≥0) :
    IndepFun (fun ω (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ d}) => W q.1 ω - W d ω)
      (fun ω (r : ℚ≥0) => W (d + r) ω - W d ω) P := by
  rw [IndepFun_iff_Indep]
  rw [comap_pi_eq_iSup_finset (fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ d}) ω => W q.1 ω - W d ω),
      comap_pi_eq_iSup_finset (fun (r : ℚ≥0) ω => W (d + r) ω - W d ω)]
  have hleL : ∀ F : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ d},
      MeasurableSpace.comap (fun ω (x : F) => W x.1.1 ω - W d ω) inferInstance ≤ ‹MeasurableSpace Ω› := by
    intro F
    exact (measurable_pi_lambda _ fun x => (hW.1 _).sub (hW.1 _)).comap_le
  have hleR : ∀ G : Finset ℚ≥0,
      MeasurableSpace.comap (fun ω (y : G) => W (d + y.1) ω - W d ω) inferInstance ≤ ‹MeasurableSpace Ω› := by
    intro G
    exact (measurable_pi_lambda _ fun y => (hW.1 _).sub (hW.1 _)).comap_le
  have hmonoL : Monotone (fun F : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ d} =>
      MeasurableSpace.comap (fun ω (x : F) => W x.1.1 ω - W d ω) inferInstance) := by
    intro F₁ F₂ hF
    dsimp only
    have hcomp : (fun ω (x : F₁) => W x.1.1 ω - W d ω) =
        (fun g (x : F₁) => g ⟨x.1, hF x.2⟩) ∘ (fun ω (x : F₂) => W x.1.1 ω - W d ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_lambda _ fun x => measurable_pi_apply _).comap_le
  have hmonoR : Monotone (fun G : Finset ℚ≥0 =>
      MeasurableSpace.comap (fun ω (y : G) => W (d + y.1) ω - W d ω) inferInstance) := by
    intro G₁ G₂ hG
    dsimp only
    have hcomp : (fun ω (y : G₁) => W (d + y.1) ω - W d ω) =
        (fun g (y : G₁) => g ⟨y.1, hG y.2⟩) ∘ (fun ω (y : G₂) => W (d + y.1) ω - W d ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_lambda _ fun y => measurable_pi_apply _).comap_le
  refine indep_iSup_of_monotone ?_ hleL (iSup_le hleR) hmonoL
  intro F
  refine (indep_iSup_of_monotone ?_ hleR (hleL F) hmonoR).symm
  intro G
  apply Indep.symm
  rw [← IndepFun_iff_Indep]
  let F₁ : Finset ℝ≥0 := F.image (fun q => (q.1 : ℝ≥0))
  let F₂ : Finset ℝ≥0 := G.image (fun r : ℚ≥0 => d + (r : ℝ≥0))
  have hF₁ : ∀ x ∈ F₁, x ≤ d := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
    exact q.2
  have hF₂ : ∀ y ∈ F₂, d ≤ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact le_self_add
  have hind := (indep_finset_blocks hW le_rfl F₁ F₂ hF₁ hF₂).1
  have h1 : (fun ω (x : F) => W x.1.1 ω - W d ω) =
      (fun g (x : F) => g ⟨(x.1.1 : ℝ≥0), Finset.mem_image_of_mem _ x.2⟩) ∘
        (fun ω (x : F₁) => W x.1 ω - W d ω) := rfl
  have h2 : (fun ω (y : G) => W (d + y.1) ω - W d ω) =
      (fun g (y : G) => g ⟨d + (y.1 : ℝ≥0), Finset.mem_image_of_mem _ y.2⟩) ∘
        (fun ω (y : F₂) => W y.1 ω - W d ω) := rfl
  rw [h1, h2]
  exact hind.comp (measurable_pi_lambda _ fun x => measurable_pi_apply _)
    (measurable_pi_lambda _ fun y => measurable_pi_apply _)

/-- The gap increment `W b - W a` is independent of all rational increments to the left of `a`
and to the right of `b`. -/
lemma indep_gap_outer {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) {a b : ℝ≥0} (hab : a ≤ b) :
    IndepFun (fun ω => W b ω - W a ω)
      (fun ω => (fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ a}) => W q.1 ω - W a ω,
                 fun (r : {r : ℚ≥0 // b ≤ (r : ℝ≥0)}) => W r.1 ω - W b ω)) P := by
  rw [IndepFun_iff_Indep]
  have hR : MeasurableSpace.comap
        (fun ω => (fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ a}) => W q.1 ω - W a ω,
                   fun (r : {r : ℚ≥0 // b ≤ (r : ℝ≥0)}) => W r.1 ω - W b ω)) inferInstance =
      ⨆ FG : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ a} × Finset {r : ℚ≥0 // b ≤ (r : ℝ≥0)},
        MeasurableSpace.comap
          (fun ω => (fun (x : FG.1) => W x.1.1 ω - W a ω,
                     fun (y : FG.2) => W y.1.1 ω - W b ω)) inferInstance := by
    apply le_antisymm
    · change MeasurableSpace.comap _
        (MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance) ≤ _
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      apply sup_le
      · change MeasurableSpace.comap (fun ω (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ a}) => W q.1 ω - W a ω)
          (⨆ q, MeasurableSpace.comap (fun g => g q) inferInstance) ≤ _
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun q => ?_
        rw [MeasurableSpace.comap_comp]
        refine le_iSup_of_le ({q}, (∅ : Finset {r : ℚ≥0 // b ≤ (r : ℝ≥0)})) ?_
        change MeasurableSpace.comap (fun ω => W q.1 ω - W a ω) inferInstance ≤ _
        have hcomp : (fun ω => W q.1 ω - W a ω) =
            (fun p : (({q} : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ a}) → ℝ) ×
                ((∅ : Finset {r : ℚ≥0 // b ≤ (r : ℝ≥0)}) → ℝ) => p.1 ⟨q, Finset.mem_singleton_self q⟩) ∘
              (fun ω => (fun (x : ({q} : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ a})) => W x.1.1 ω - W a ω,
                         fun (y : (∅ : Finset {r : ℚ≥0 // b ≤ (r : ℝ≥0)})) => W y.1.1 ω - W b ω)) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono ((measurable_pi_apply _).comp measurable_fst).comap_le
      · change MeasurableSpace.comap (fun ω (r : {r : ℚ≥0 // b ≤ (r : ℝ≥0)}) => W r.1 ω - W b ω)
          (⨆ r, MeasurableSpace.comap (fun g => g r) inferInstance) ≤ _
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun r => ?_
        rw [MeasurableSpace.comap_comp]
        refine le_iSup_of_le ((∅ : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ a}), {r}) ?_
        change MeasurableSpace.comap (fun ω => W r.1 ω - W b ω) inferInstance ≤ _
        have hcomp : (fun ω => W r.1 ω - W b ω) =
            (fun p : ((∅ : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ a}) → ℝ) ×
                (({r} : Finset {r : ℚ≥0 // b ≤ (r : ℝ≥0)}) → ℝ) => p.2 ⟨r, Finset.mem_singleton_self r⟩) ∘
              (fun ω => (fun (x : (∅ : Finset {q : ℚ≥0 // (q : ℝ≥0) ≤ a})) => W x.1.1 ω - W a ω,
                         fun (y : ({r} : Finset {r : ℚ≥0 // b ≤ (r : ℝ≥0)})) => W y.1.1 ω - W b ω)) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono ((measurable_pi_apply _).comp measurable_snd).comap_le
    · refine iSup_le fun FG => ?_
      have hcomp : (fun ω => (fun (x : FG.1) => W x.1.1 ω - W a ω, fun (y : FG.2) => W y.1.1 ω - W b ω)) =
          (fun p : ({q : ℚ≥0 // (q : ℝ≥0) ≤ a} → ℝ) × ({r : ℚ≥0 // b ≤ (r : ℝ≥0)} → ℝ) =>
            (fun (x : FG.1) => p.1 x.1, fun (y : FG.2) => p.2 y.1)) ∘
          (fun ω => (fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ a}) => W q.1 ω - W a ω,
                     fun (r : {r : ℚ≥0 // b ≤ (r : ℝ≥0)}) => W r.1 ω - W b ω)) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      refine MeasurableSpace.comap_mono (Measurable.prodMk ?_ ?_).comap_le
      · exact (measurable_pi_lambda _ fun x : FG.1 => measurable_pi_apply x.1).comp measurable_fst
      · exact (measurable_pi_lambda _ fun y : FG.2 => measurable_pi_apply y.1).comp measurable_snd
  rw [hR]
  refine (indep_iSup_of_monotone ?_ ?_ ((hW.1 b).sub (hW.1 a)).comap_le ?_).symm
  · intro FG
    apply Indep.symm
    rw [← IndepFun_iff_Indep]
    let F₁ : Finset ℝ≥0 := FG.1.image (fun q => (q.1 : ℝ≥0))
    let F₂ : Finset ℝ≥0 := FG.2.image (fun r => (r.1 : ℝ≥0))
    have hF₁ : ∀ x ∈ F₁, x ≤ a := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩; exact q.2
    have hF₂ : ∀ y ∈ F₂, b ≤ y := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩; exact r.2
    have hind := (indep_finset_blocks hW hab F₁ F₂ hF₁ hF₂).2
    have h2 : (fun ω => (fun (x : FG.1) => W x.1.1 ω - W a ω, fun (y : FG.2) => W y.1.1 ω - W b ω)) =
        (fun p : (F₁ → ℝ) × (F₂ → ℝ) =>
          (fun (x : FG.1) => p.1 ⟨(x.1.1 : ℝ≥0), Finset.mem_image_of_mem _ x.2⟩,
           fun (y : FG.2) => p.2 ⟨(y.1.1 : ℝ≥0), Finset.mem_image_of_mem _ y.2⟩)) ∘
        (fun ω => (fun (x : F₁) => W x.1 ω - W a ω, fun (y : F₂) => W y.1 ω - W b ω)) := rfl
    rw [h2]
    exact hind.comp measurable_id (Measurable.prodMk
      ((measurable_pi_lambda _ fun x => measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_lambda _ fun y => measurable_pi_apply _).comp measurable_snd))
  · intro FG
    exact (Measurable.prodMk
      (measurable_pi_lambda _ fun x => (hW.1 _).sub (hW.1 _))
      (measurable_pi_lambda _ fun y => (hW.1 _).sub (hW.1 _))).comap_le
  · intro FG₁ FG₂ hFG
    dsimp only
    have hcomp : (fun ω => (fun (x : FG₁.1) => W x.1.1 ω - W a ω, fun (y : FG₁.2) => W y.1.1 ω - W b ω)) =
        (fun p : (FG₂.1 → ℝ) × (FG₂.2 → ℝ) =>
          (fun (x : FG₁.1) => p.1 ⟨x.1, hFG.1 x.2⟩, fun (y : FG₁.2) => p.2 ⟨y.1, hFG.2 y.2⟩)) ∘
        (fun ω => (fun (x : FG₂.1) => W x.1.1 ω - W a ω, fun (y : FG₂.2) => W y.1.1 ω - W b ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.prodMk ?_ ?_).comap_le
    · exact (measurable_pi_lambda _ fun x => measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_lambda _ fun y => measurable_pi_apply _).comp measurable_snd

/-- If `X` and `Z` are independent and `X` has no atoms, then `P {X = Z} = 0`. -/
lemma measure_eq_zero_of_indep_noAtoms {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X) (hZm : Measurable Z)
    (hind : IndepFun X Z P) (hnoatom : ∀ c : ℝ, P.map X {c} = 0) :
    P {ω | X ω = Z ω} = 0 := by
  have hset : {ω | X ω = Z ω} = (fun ω => (X ω, Z ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [hset, ← Measure.map_apply (hXm.prodMk hZm) hdiag,
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hZm.aemeasurable).mp hind,
    Measure.prod_apply_symm hdiag]
  have hslice : ∀ z : ℝ, (P.map X) ((fun x => (x, z)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro z
    have heq : (fun x => (x, z)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {z} := by ext x; simp
    rw [heq]
    exact hnoatom z
  simp only [hslice, lintegral_zero]

/-- On a continuous path, `pathMax b p q` equals the supremum over rationals in `[p, q]`. -/
lemma pathMax_eq_rat_sSup {b : ℝ≥0 → ℝ} (hb : Continuous b) {p q : ℚ≥0} (hpq : p < q) :
    pathMax b p q = sSup ((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) := by
  unfold pathMax
  have hsub : (fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q} ⊆
      b '' Set.Icc (p : ℝ≥0) (q : ℝ≥0) := by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    exact ⟨r, ⟨by exact_mod_cast hr1, by exact_mod_cast hr2⟩, rfl⟩
  have hbdd : BddAbove (b '' Set.Icc (p : ℝ≥0) (q : ℝ≥0)) := (isCompact_Icc.image hb).bddAbove
  have hbdd_rat : BddAbove ((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) := hbdd.mono hsub
  have hne_rat : ((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}).Nonempty :=
    ⟨b p, p, ⟨le_rfl, hpq.le⟩, rfl⟩
  apply le_antisymm
  · obtain ⟨x, hx_mem, hx_max⟩ :=
      (isCompact_Icc (a := (p : ℝ≥0)) (b := (q : ℝ≥0))).exists_isMaxOn
        ⟨(p : ℝ≥0), le_rfl, show (p : ℝ≥0) ≤ (q : ℝ≥0) from by exact_mod_cast hpq.le⟩ hb.continuousOn
    have hsup_eq : sSup (b '' Set.Icc (p : ℝ≥0) (q : ℝ≥0)) = b x := by
      apply le_antisymm
      · apply csSup_le (Set.Nonempty.image b ⟨x, hx_mem⟩)
        rintro _ ⟨t, ht, rfl⟩
        exact hx_max ht
      · exact le_csSup hbdd ⟨x, hx_mem, rfl⟩
    rw [hsup_eq]
    by_contra hlt
    have hε : 0 < b x - sSup ((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) :=
      sub_pos.mpr (not_le.mp hlt)
    have hnhds : {y : ℝ≥0 | sSup ((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) < b y} ∈ 𝓝 x :=
      (isOpen_Ioi.preimage hb).mem_nhds (by show _ < b x; linarith)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hδnn : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.mpr hδ_pos
    have hpq' : (p : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast hpq
    have hex_r : ∃ r : ℚ≥0, p ≤ r ∧ r ≤ q ∧
        sSup ((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) < b r := by
      rcases eq_or_lt_of_le hx_mem.1 with rfl | hpx
      · obtain ⟨r, hr1, hr2⟩ := exists_nnrat_between (lt_min (lt_add_of_pos_right (p : ℝ≥0) hδnn) hpq')
        refine ⟨r, by exact_mod_cast hr1.le, by exact_mod_cast (hr2.trans_le (min_le_right _ _)).le, ?_⟩
        apply hball
        rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
        have h1 : (r : ℝ≥0) < (p : ℝ≥0) + δ.toNNReal := hr2.trans_le (min_le_left _ _)
        have h2 : (((p : ℝ≥0) + δ.toNNReal : ℝ≥0) : ℝ) = ((p : ℝ≥0) : ℝ) + δ := by
          simp [Real.coe_toNNReal δ hδ_pos.le]
        have h3 : ((r : ℝ≥0) : ℝ) < ((p : ℝ≥0) : ℝ) + δ := by
          linarith [show ((r : ℝ≥0) : ℝ) < (((p : ℝ≥0) + δ.toNNReal : ℝ≥0) : ℝ) from h1]
        have h4 : ((p : ℝ≥0) : ℝ) < ((r : ℝ≥0) : ℝ) := hr1
        constructor <;> linarith
      · have hlo : max (p : ℝ≥0) (x - δ.toNNReal) < x :=
          max_lt hpx (tsub_lt_self (zero_le.trans_lt hpx) hδnn)
        obtain ⟨r, hr1, hr2⟩ := exists_nnrat_between hlo
        refine ⟨r, by exact_mod_cast ((le_max_left _ _).trans hr1.le),
          by exact_mod_cast (hr2.le.trans hx_mem.2), ?_⟩
        apply hball
        rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
        have h1 : x - δ.toNNReal < (r : ℝ≥0) := (le_max_right _ _).trans_lt hr1
        have h2 : (x : ℝ) - δ ≤ ((x - δ.toNNReal : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sub_def, Real.coe_toNNReal δ hδ_pos.le]
          exact le_max_left _ _
        have h3 : ((x - δ.toNNReal : ℝ≥0) : ℝ) < ((r : ℝ≥0) : ℝ) := h1
        have h4 : ((r : ℝ≥0) : ℝ) < (x : ℝ) := hr2
        constructor <;> linarith
    obtain ⟨r, hr1, hr2, hbr⟩ := hex_r
    exact hbr.not_ge (le_csSup hbdd_rat ⟨r, ⟨hr1, hr2⟩, rfl⟩)
  · exact csSup_le_csSup hbdd hne_rat hsub

lemma pathMin_eq_rat_sInf {b : ℝ≥0 → ℝ} (hb : Continuous b) {p q : ℚ≥0} (hpq : p < q) :
    pathMin b p q = sInf ((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) := by
  have h := pathMax_eq_rat_sSup (b := fun t => -b t) hb.neg hpq
  rw [pathMax_neg] at h
  have hneg : (fun r : ℚ≥0 => -b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q} =
      -((fun r : ℚ≥0 => b r) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) := by
    ext x
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, by simp⟩
    · rintro ⟨r, hr, h⟩; exact ⟨r, hr, by linarith⟩
  rw [hneg, Real.sSup_neg] at h
  exact neg_inj.mp h

lemma measurable_pathMax {Ω : Type} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω)
    {p q : ℚ≥0} (hpq : p < q) :
    Measurable (fun ω => pathMax (fun t => W t ω) p q) := by
  have heq : (fun ω => pathMax (fun t => W t ω) p q) =
      fun ω => sSup ((fun r : ℚ≥0 => W r ω) '' {r : ℚ≥0 | p ≤ r ∧ r ≤ q}) := by
    ext ω; exact pathMax_eq_rat_sSup (hWc ω) hpq
  rw [heq]
  exact Measurable.sSup (Set.to_countable _) (fun r _ => hWm r)

lemma measurable_pathMin {Ω : Type} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω)
    {p q : ℚ≥0} (hpq : p < q) :
    Measurable (fun ω => pathMin (fun t => W t ω) p q) := by
  have heq : (fun ω => pathMin (fun t => W t ω) p q) =
      fun ω => -pathMax (fun t => -W t ω) p q := by
    ext ω; rw [pathMax_neg, neg_neg]
  rw [heq]
  exact (measurable_pathMax (fun t => (hWm t).neg) (fun ω => (hWc ω).neg) hpq).neg

lemma real_sSup_add_const {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) (c : ℝ) :
    sSup ((fun x => x + c) '' s) = sSup s + c := by
  have hne' : ((fun x => x + c) '' s).Nonempty := hne.image _
  have hbdd' : BddAbove ((fun x => x + c) '' s) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M + c, by rintro _ ⟨x, hx, rfl⟩; linarith [hM hx]⟩
  apply le_antisymm
  · apply csSup_le hne'
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hbdd hx]
  · rw [← le_sub_iff_add_le]
    apply csSup_le hne
    intro x hx
    rw [le_sub_iff_add_le]
    exact le_csSup hbdd' ⟨x, hx, rfl⟩

/-- On disjoint rational intervals `[p₁, q₁]` and `[p₂, q₂]` (`q₁ < p₂`), the maxima (and minima)
of Brownian motion are almost surely distinct. -/
lemma ae_distinct_extrema {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W)
    {p₁ q₁ p₂ q₂ : ℚ≥0} (h1 : p₁ < q₁) (h2 : q₁ < p₂) (h3 : p₂ < q₂) :
    ∀ᵐ ω ∂P, pathMax (fun t => W t ω) p₁ q₁ ≠ pathMax (fun t => W t ω) p₂ q₂ := by
  -- pathMax p₁ q₁ = pathMax p₂ q₂ ↔ W p₂ - W q₁ = (pathMax p₁ q₁ - W q₁) - (pathMax p₂ q₂ - W p₂)
  let X : Ω → ℝ := fun ω => W p₂ ω - W q₁ ω
  let Φ₁ : ({q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)} → ℝ) → ℝ := fun g =>
    sSup ((fun r : {q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)} => g r) '' {r | p₁ ≤ r.1 ∧ r.1 ≤ q₁})
  let Φ₂ : ({r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)} → ℝ) → ℝ := fun g =>
    sSup ((fun r : {r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)} => g r) '' {r | p₂ ≤ r.1 ∧ r.1 ≤ q₂})
  let Φ : ({q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)} → ℝ) × ({r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)} → ℝ) → ℝ :=
    fun p => Φ₁ p.1 - Φ₂ p.2
  have hΦm : Measurable Φ := by
    refine Measurable.sub ?_ ?_
    · exact (Measurable.sSup (Set.to_countable _) (fun r _ => measurable_pi_apply r)).comp measurable_fst
    · exact (Measurable.sSup (Set.to_countable _) (fun r _ => measurable_pi_apply r)).comp measurable_snd
  let Z : Ω → ℝ := Φ ∘ fun ω =>
    (fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)}) => W q.1 ω - W q₁ ω,
     fun (r : {r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)}) => W r.1 ω - W p₂ ω)
  have hZ_eq : ∀ ω, Z ω = (pathMax (fun t => W t ω) p₁ q₁ - W q₁ ω) -
      (pathMax (fun t => W t ω) p₂ q₂ - W p₂ ω) := by
    intro ω
    have h1eq : Φ₁ (fun q => W q.1 ω - W q₁ ω) = pathMax (fun t => W t ω) p₁ q₁ - W q₁ ω := by
      have hsub : pathMax (fun t => W t ω - W q₁ ω) p₁ q₁ = pathMax (fun t => W t ω) p₁ q₁ - W q₁ ω := by
        unfold pathMax
        have himg : (fun t => W t ω - W q₁ ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0) =
            (fun x => x + (-W q₁ ω)) '' ((fun t => W t ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0)) := by
          ext x
          simp only [Set.mem_image, sub_eq_add_neg]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨W t ω, ⟨t, ht, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        have hbdd : BddAbove ((fun t => W t ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0)) :=
          (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove
        have hne : ((fun t => W t ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0)).Nonempty :=
          ⟨W p₁ ω, p₁, ⟨le_rfl, by exact_mod_cast h1.le⟩, rfl⟩
        rw [himg, real_sSup_add_const hne hbdd, sub_eq_add_neg]
      rw [← hsub, pathMax_eq_rat_sSup (b := fun t => W t ω - W q₁ ω) ((hW.2.2.1 ω).sub continuous_const) h1]
      dsimp only [Φ₁]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, _⟩, ⟨hr1, hr2⟩, rfl⟩; exact ⟨r, ⟨hr1, hr2⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; exact ⟨⟨r, by exact_mod_cast hr2⟩, ⟨hr1, hr2⟩, rfl⟩
    have h2eq : Φ₂ (fun r => W r.1 ω - W p₂ ω) = pathMax (fun t => W t ω) p₂ q₂ - W p₂ ω := by
      have hsub : pathMax (fun t => W t ω - W p₂ ω) p₂ q₂ = pathMax (fun t => W t ω) p₂ q₂ - W p₂ ω := by
        unfold pathMax
        have himg : (fun t => W t ω - W p₂ ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0) =
            (fun x => x + (-W p₂ ω)) '' ((fun t => W t ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0)) := by
          ext x
          simp only [Set.mem_image, sub_eq_add_neg]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨W t ω, ⟨t, ht, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        have hbdd : BddAbove ((fun t => W t ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0)) :=
          (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove
        have hne : ((fun t => W t ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0)).Nonempty :=
          ⟨W p₂ ω, p₂, ⟨le_rfl, by exact_mod_cast h3.le⟩, rfl⟩
        rw [himg, real_sSup_add_const hne hbdd, sub_eq_add_neg]
      rw [← hsub, pathMax_eq_rat_sSup (b := fun t => W t ω - W p₂ ω) ((hW.2.2.1 ω).sub continuous_const) h3]
      dsimp only [Φ₂]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, _⟩, ⟨hr1, hr2⟩, rfl⟩; exact ⟨r, ⟨hr1, hr2⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; exact ⟨⟨r, by exact_mod_cast hr1⟩, ⟨hr1, hr2⟩, rfl⟩
    exact congrArg₂ (· - ·) h1eq h2eq
  have hq1p2 : (q₁ : ℝ≥0) ≤ (p₂ : ℝ≥0) := by exact_mod_cast h2.le
  have hq1p2_lt : (q₁ : ℝ≥0) < (p₂ : ℝ≥0) := by exact_mod_cast h2
  have hind : IndepFun X Z P := (indep_gap_outer hW hq1p2).comp measurable_id hΦm
  have hXm : Measurable X := (hW.1 p₂).sub (hW.1 q₁)
  have hZm : Measurable Z := hΦm.comp (Measurable.prodMk
    (measurable_pi_lambda _ fun q => (hW.1 _).sub (hW.1 _))
    (measurable_pi_lambda _ fun r => (hW.1 _).sub (hW.1 _)))
  have hnoatom : ∀ c : ℝ, P.map X {c} = 0 := by
    intro c
    rw [hW.2.2.2.1 (q₁ : ℝ≥0) (p₂ : ℝ≥0) hq1p2]
    exact gaussianReal_singleton_eq_zero (tsub_pos_of_lt hq1p2_lt).ne' c
  have hzero := measure_eq_zero_of_indep_noAtoms hXm hZm hind hnoatom
  rw [ae_iff]
  have heq_set : {ω | ¬ pathMax (fun t => W t ω) p₁ q₁ ≠ pathMax (fun t => W t ω) p₂ q₂} =
      {ω | X ω = Z ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_not, hZ_eq ω, X]
    constructor <;> intro h <;> linarith
  rw [heq_set]
  exact hzero

lemma ae_distinct_max_min {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W)
    {p₁ q₁ p₂ q₂ : ℚ≥0} (h1 : p₁ < q₁) (h2 : q₁ < p₂) (h3 : p₂ < q₂) :
    ∀ᵐ ω ∂P, pathMax (fun t => W t ω) p₁ q₁ ≠ pathMin (fun t => W t ω) p₂ q₂ := by
  let X : Ω → ℝ := fun ω => W p₂ ω - W q₁ ω
  let Φ₁ : ({q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)} → ℝ) → ℝ := fun g =>
    sSup ((fun r : {q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)} => g r) '' {r | p₁ ≤ r.1 ∧ r.1 ≤ q₁})
  let Φ₂ : ({r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)} → ℝ) → ℝ := fun g =>
    -sSup ((fun r : {r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)} => -g r) '' {r | p₂ ≤ r.1 ∧ r.1 ≤ q₂})
  let Φ : ({q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)} → ℝ) × ({r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)} → ℝ) → ℝ :=
    fun p => Φ₁ p.1 - Φ₂ p.2
  have hΦm : Measurable Φ := by
    refine Measurable.sub ?_ ?_
    · exact (Measurable.sSup (Set.to_countable _) (fun r _ => measurable_pi_apply r)).comp measurable_fst
    · exact ((Measurable.sSup (Set.to_countable _) (fun r _ => (measurable_pi_apply r).neg)).neg).comp measurable_snd
  let Z : Ω → ℝ := Φ ∘ fun ω =>
    (fun (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ (q₁ : ℝ≥0)}) => W q.1 ω - W q₁ ω,
     fun (r : {r : ℚ≥0 // (p₂ : ℝ≥0) ≤ (r : ℝ≥0)}) => W r.1 ω - W p₂ ω)
  have hZ_eq : ∀ ω, Z ω = (pathMax (fun t => W t ω) p₁ q₁ - W q₁ ω) -
      (pathMin (fun t => W t ω) p₂ q₂ - W p₂ ω) := by
    intro ω
    have h1eq : Φ₁ (fun q => W q.1 ω - W q₁ ω) = pathMax (fun t => W t ω) p₁ q₁ - W q₁ ω := by
      have hsub : pathMax (fun t => W t ω - W q₁ ω) p₁ q₁ = pathMax (fun t => W t ω) p₁ q₁ - W q₁ ω := by
        unfold pathMax
        have himg : (fun t => W t ω - W q₁ ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0) =
            (fun x => x + (-W q₁ ω)) '' ((fun t => W t ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0)) := by
          ext x
          simp only [Set.mem_image, sub_eq_add_neg]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨W t ω, ⟨t, ht, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        have hbdd : BddAbove ((fun t => W t ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0)) :=
          (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove
        have hne : ((fun t => W t ω) '' Set.Icc (p₁ : ℝ≥0) (q₁ : ℝ≥0)).Nonempty :=
          ⟨W p₁ ω, p₁, ⟨le_rfl, by exact_mod_cast h1.le⟩, rfl⟩
        rw [himg, real_sSup_add_const hne hbdd, sub_eq_add_neg]
      rw [← hsub, pathMax_eq_rat_sSup (b := fun t => W t ω - W q₁ ω) ((hW.2.2.1 ω).sub continuous_const) h1]
      dsimp only [Φ₁]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, _⟩, ⟨hr1, hr2⟩, rfl⟩; exact ⟨r, ⟨hr1, hr2⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; exact ⟨⟨r, by exact_mod_cast hr2⟩, ⟨hr1, hr2⟩, rfl⟩
    have h2eq : Φ₂ (fun r => W r.1 ω - W p₂ ω) = pathMin (fun t => W t ω) p₂ q₂ - W p₂ ω := by
      have hsub : pathMax (fun t => -(W t ω - W p₂ ω)) p₂ q₂ = -(pathMin (fun t => W t ω) p₂ q₂ - W p₂ ω) := by
        have h1' : (fun t => -(W t ω - W p₂ ω)) = fun t => (-W t ω) + W p₂ ω := by ext t; ring
        rw [h1']
        unfold pathMax
        have himg : (fun t => (-W t ω) + W p₂ ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0) =
            (fun x => x + W p₂ ω) '' ((fun t => -W t ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0)) := by
          ext x
          simp only [Set.mem_image]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨-W t ω, ⟨t, ht, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        have hbdd : BddAbove ((fun t => -W t ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0)) :=
          (isCompact_Icc.image (hW.2.2.1 ω).neg).bddAbove
        have hne : ((fun t => -W t ω) '' Set.Icc (p₂ : ℝ≥0) (q₂ : ℝ≥0)).Nonempty :=
          ⟨-W p₂ ω, p₂, ⟨le_rfl, by exact_mod_cast h3.le⟩, rfl⟩
        rw [himg, real_sSup_add_const hne hbdd]
        have hpm := pathMax_neg (fun t => W t ω) p₂ q₂
        unfold pathMax at hpm
        rw [hpm]
        ring
      have hrat := pathMax_eq_rat_sSup (b := fun t => -(W t ω - W p₂ ω)) ((hW.2.2.1 ω).sub continuous_const).neg h3
      rw [hsub] at hrat
      have hneg := congrArg Neg.neg hrat
      rw [neg_neg] at hneg
      rw [hneg]
      simp only [Φ₂]
      congr 2
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, _⟩, ⟨hr1, hr2⟩, rfl⟩; exact ⟨r, ⟨hr1, hr2⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; exact ⟨⟨r, by exact_mod_cast hr1⟩, ⟨hr1, hr2⟩, rfl⟩
    exact congrArg₂ (· - ·) h1eq h2eq
  have hq1p2 : (q₁ : ℝ≥0) ≤ (p₂ : ℝ≥0) := by exact_mod_cast h2.le
  have hq1p2_lt : (q₁ : ℝ≥0) < (p₂ : ℝ≥0) := by exact_mod_cast h2
  have hind : IndepFun X Z P := (indep_gap_outer hW hq1p2).comp measurable_id hΦm
  have hXm : Measurable X := (hW.1 p₂).sub (hW.1 q₁)
  have hZm : Measurable Z := hΦm.comp (Measurable.prodMk
    (measurable_pi_lambda _ fun q => (hW.1 _).sub (hW.1 _))
    (measurable_pi_lambda _ fun r => (hW.1 _).sub (hW.1 _)))
  have hnoatom : ∀ c : ℝ, P.map X {c} = 0 := by
    intro c
    rw [hW.2.2.2.1 (q₁ : ℝ≥0) (p₂ : ℝ≥0) hq1p2]
    exact gaussianReal_singleton_eq_zero (tsub_pos_of_lt hq1p2_lt).ne' c
  have hzero := measure_eq_zero_of_indep_noAtoms hXm hZm hind hnoatom
  rw [ae_iff]
  have heq_set : {ω | ¬ pathMax (fun t => W t ω) p₁ q₁ ≠ pathMin (fun t => W t ω) p₂ q₂} =
      {ω | X ω = Z ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_not, hZ_eq ω, X]
    constructor <;> intro h <;> linarith
  rw [heq_set]
  exact hzero

/-- Almost surely, on any rational interval `(p, q)` there exist `p < r₁ < r₂ < r₃ < q` with a
rational peak `W r₁ < W r₂ ∧ W r₃ < W r₂`. -/
lemma ae_exists_rat_peak {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) {p q : ℚ≥0} (hpq : p < q) :
    ∀ᵐ ω ∂P, ∃ r₁ r₂ r₃ : ℚ≥0, p < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < q ∧
      W r₁ ω < W r₂ ω ∧ W r₃ ω < W r₂ ω := by
  rw [ae_iff]
  -- Partition (p, q) into m blocks of 3 sub-intervals using step δ = (q - p) / (3 * m + 1)
  have hle : ∀ m : ℕ, 1 ≤ m →
      P {ω | ¬ ∃ r₁ r₂ r₃ : ℚ≥0, p < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < q ∧
          W r₁ ω < W r₂ ω ∧ W r₃ ω < W r₂ ω} ≤ (3 / 4 : ℝ≥0∞) ^ m := by
    intro m hm
    let δ : ℚ≥0 := (q - p) / (3 * m + 1 : ℚ≥0)
    have hδ_pos : 0 < δ := div_pos (tsub_pos_of_lt hpq) (by positivity)
    -- Grid points u : Fin (3 * m + 1) → ℝ≥0 defined by p + (i + 1) * δ? Use p + i * δ for i = 1..3m
    -- Even simpler: u : Fin (2 * m + 1) → ℝ≥0 where u i = p + (i + 1) * δ' with δ' = (q - p) / (2 * m + 2)
    let δ' : ℚ≥0 := (q - p) / (2 * m + 2 : ℚ≥0)
    have hδ'_pos : 0 < δ' := div_pos (tsub_pos_of_lt hpq) (by positivity)
    let uq : Fin (2 * m + 1) → ℚ≥0 := fun i => p + ((i.1 + 1 : ℕ) : ℚ≥0) * δ'
    have huq_strict : StrictMono uq := by
      intro i j hij
      dsimp only [uq]
      have h1 : ((i.1 + 1 : ℕ) : ℚ≥0) < ((j.1 + 1 : ℕ) : ℚ≥0) := by exact_mod_cast Nat.add_lt_add_right hij 1
      have h2 : ((i.1 + 1 : ℕ) : ℚ≥0) * δ' < ((j.1 + 1 : ℕ) : ℚ≥0) * δ' := mul_lt_mul_of_pos_right h1 hδ'_pos
      gcongr
    have huq_gt : ∀ i : Fin (2 * m + 1), p < uq i := by
      intro i
      dsimp only [uq]
      exact lt_add_of_pos_right p (mul_pos (by positivity) hδ'_pos)
    have huq_lt : ∀ i : Fin (2 * m + 1), uq i < q := by
      intro i
      dsimp only [uq]
      have hi : ((i.1 + 1 : ℕ) : ℚ≥0) < (2 * m + 2 : ℚ≥0) := by exact_mod_cast (show i.1 + 1 < 2 * m + 2 by omega)
      have hmul : ((i.1 + 1 : ℕ) : ℚ≥0) * δ' < q - p := by
        dsimp only [δ']
        rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm (q - p)]
        exact mul_lt_mul_of_pos_right hi (tsub_pos_of_lt hpq)
      have hadd : p + ((i.1 + 1 : ℕ) : ℚ≥0) * δ' < p + (q - p) := by gcongr
      rwa [add_tsub_cancel_of_le hpq.le] at hadd
    let u : Fin (2 * m + 1) → ℝ≥0 := fun i => (uq i : ℝ≥0)
    have hu_strict : StrictMono u := fun i j hij => NNRat.cast_lt.mpr (huq_strict hij)
    have hu_mono : Monotone u := hu_strict.monotone
    have hind := hW.2.2.2.2 (2 * m) u hu_mono
    have hmeas_inc : ∀ i : Fin (2 * m), Measurable (fun ω => W (u i.succ) ω - W (u i.castSucc) ω) :=
      fun i => (hW.1 _).sub (hW.1 _)
    let Δ : Fin (2 * m) → Ω → ℝ := fun i ω => W (u i.succ) ω - W (u i.castSucc) ω
    let E : Fin m → Set Ω := fun j =>
      {ω | ¬ (0 < Δ ⟨2 * j.1, by omega⟩ ω ∧ Δ ⟨2 * j.1 + 1, by omega⟩ ω < 0)}
    have hEj_prob : ∀ j : Fin m, P (E j) = 3 / 4 := by
      intro j
      let i0 : Fin (2 * m) := ⟨2 * j.1, by omega⟩
      let i1 : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hind01 : IndepFun (Δ i0) (Δ i1) P := hind.indepFun hne
      have hcompl : E j = (Δ i0 ⁻¹' Set.Ioi 0 ∩ Δ i1 ⁻¹' Set.Iio 0)ᶜ := by ext ω; simp [E, i0, i1]
      have hm0 : MeasurableSet (Δ i0 ⁻¹' Set.Ioi 0) := measurableSet_Ioi.preimage (hmeas_inc i0)
      have hm1 : MeasurableSet (Δ i1 ⁻¹' Set.Iio 0) := measurableSet_Iio.preimage (hmeas_inc i1)
      rw [hcompl, measure_compl (hm0.inter hm1) (measure_ne_top P _), measure_univ,
        hind01.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Iio 0) measurableSet_Ioi measurableSet_Iio]
      have hv0 : u i0.succ - u i0.castSucc ≠ 0 :=
        (tsub_pos_of_lt (hu_strict Fin.castSucc_lt_succ)).ne'
      have hv1 : u i1.succ - u i1.castSucc ≠ 0 :=
        (tsub_pos_of_lt (hu_strict Fin.castSucc_lt_succ)).ne'
      have hp0 : P (Δ i0 ⁻¹' Set.Ioi 0) = 1 / 2 := by
        rw [← Measure.map_apply (hmeas_inc i0) measurableSet_Ioi,
          hW.2.2.2.1 _ _ (hu_mono (Fin.castSucc_le_succ i0))]
        exact gaussianReal_Ioi_zero_eq_half hv0
      have hp1 : P (Δ i1 ⁻¹' Set.Iio 0) = 1 / 2 := by
        rw [← Measure.map_apply (hmeas_inc i1) measurableSet_Iio,
          hW.2.2.2.1 _ _ (hu_mono (Fin.castSucc_le_succ i1))]
        exact gaussianReal_Iio_zero_eq_half hv1
      rw [hp0, hp1]
      have hmul : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 / 4 := by
        simp only [one_div]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      rw [hmul]
      have h34 : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
        apply ENNReal.sub_eq_of_eq_add (by simp)
        rw [← ENNReal.add_div]
        norm_num
        exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
      exact h34
    have hprod : ∀ k : ℕ, (hk : k ≤ m) →
        P (⋂ j : Fin k, E ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = (3 / 4 : ℝ≥0∞) ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : (⋂ j : Fin (k + 1), E ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
            (⋂ j : Fin k, E ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩) ∩ E ⟨k, hk⟩ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_inter_iff]
          constructor
          · intro h
            exact ⟨fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩, h ⟨k, Nat.lt_succ_self k⟩⟩
          · rintro ⟨h1, h2⟩ ⟨j, hj⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h1 ⟨j, hlt⟩
            · exact h2
        rw [hsplit]
        let S : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => i.1 < 2 * k)
        let T : Finset (Fin (2 * m)) := {⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩}
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro i hiS hiT
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff] at hiS hiT
          omega
        have hindST := hind.indepFun_finset S T hdisj hmeas_inc
        let A_set : Set (S → ℝ) :=
          ⋂ j : Fin k, {g : S → ℝ | ¬ (0 < g ⟨⟨2 * j.1, by omega⟩, by simp [S]⟩ ∧
            g ⟨⟨2 * j.1 + 1, by omega⟩, by simp [S]; omega⟩ < 0)}
        let B_set : Set (T → ℝ) :=
          {g : T → ℝ | ¬ (0 < g ⟨⟨2 * k, by omega⟩, by simp [T]⟩ ∧
            g ⟨⟨2 * k + 1, by omega⟩, by simp [T]⟩ < 0)}
        have hAm : MeasurableSet A_set := by
          refine MeasurableSet.iInter fun j => (MeasurableSet.inter ?_ ?_).compl
          · exact measurableSet_lt measurable_const (measurable_pi_apply _)
          · exact measurableSet_lt (measurable_pi_apply _) measurable_const
        have hBm : MeasurableSet B_set :=
          ((measurableSet_lt measurable_const (measurable_pi_apply _)).inter
            (measurableSet_lt (measurable_pi_apply _) measurable_const)).compl
        have hpreA : (fun ω (i : S) => Δ i.1 ω) ⁻¹' A_set =
            ⋂ j : Fin k, E ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := by
          ext ω; simp [A_set, E]
        have hpreB : (fun ω (i : T) => Δ i.1 ω) ⁻¹' B_set = E ⟨k, hk⟩ := by
          ext ω; simp [B_set, E]
        rw [← hpreA, ← hpreB, hindST.measure_inter_preimage_eq_mul A_set B_set hAm hBm,
          hpreA, hpreB, ih (Nat.le_of_succ_le hk), hEj_prob ⟨k, hk⟩, pow_succ]
    calc P {ω | ¬ ∃ r₁ r₂ r₃ : ℚ≥0, p < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < q ∧
              W r₁ ω < W r₂ ω ∧ W r₃ ω < W r₂ ω}
        ≤ P (⋂ j : Fin m, E j) := by
          apply measure_mono
          intro ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, E] at hω ⊢
          intro j ⟨hpos, hneg⟩
          apply hω
          refine ⟨uq ⟨2 * j.1, by omega⟩, uq ⟨2 * j.1 + 1, by omega⟩, uq ⟨2 * j.1 + 2, by omega⟩,
            huq_gt _, huq_strict (by simp [Fin.lt_def]), huq_strict (by simp [Fin.lt_def]),
            huq_lt _, ?_, ?_⟩
          · dsimp only [Δ, u] at hpos
            have h1 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)).succ = ⟨2 * j.1 + 1, by omega⟩ := rfl
            have h2 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)).castSucc = ⟨2 * j.1, by omega⟩ := rfl
            rw [h1, h2] at hpos
            linarith
          · dsimp only [Δ, u] at hneg
            have h1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)).succ = ⟨2 * j.1 + 2, by omega⟩ := rfl
            have h2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)).castSucc = ⟨2 * j.1 + 1, by omega⟩ := rfl
            rw [h1, h2] at hneg
            linarith
      _ = (3 / 4 : ℝ≥0∞) ^ m := hprod m le_rfl
  have hlt1 : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have htend : Tendsto (fun m : ℕ => (3 / 4 : ℝ≥0∞) ^ m) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
  refine le_antisymm (ge_of_tendsto htend ?_) zero_le
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hle m hm

/-- Almost surely, a Brownian motion is unbounded above on `ℚ≥0`. -/
lemma ae_unbounded_above {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) :
    ∀ᵐ ω ∂P, ∀ M : ℕ, ∃ q : ℚ≥0, (M : ℝ) ≤ W q ω := by
  let tq : ℕ → ℚ≥0 := Nat.rec 1 (fun k prev => (4 * ((k + 2 : ℕ) : ℚ≥0) ^ 2 + 1) * prev)
  have htq_ge1 : ∀ k : ℕ, 1 ≤ tq k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change 1 ≤ (4 * ((k + 2 : ℕ) : ℚ≥0) ^ 2 + 1) * tq k
      have h1 : (1 : ℚ≥0) ≤ 4 * ((k + 2 : ℕ) : ℚ≥0) ^ 2 + 1 := le_add_self
      exact le_trans (by norm_num : (1 : ℚ≥0) ≤ 1 * 1) (mul_le_mul' h1 ih)
  let tr : ℕ → ℝ≥0 := fun k => NNRat.cast (tq k)
  have htq_pos : ∀ k : ℕ, (0 : ℝ≥0) < tr k := by
    intro k
    have h1 : (1 : ℝ≥0) ≤ tr k := by
      simpa [tr] using (NNRat.cast_le (K := ℝ≥0)).mpr (htq_ge1 k)
    exact lt_of_lt_of_le zero_lt_one h1
  have htq_rec : ∀ k : ℕ, tr (k + 1) = (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) * tr k := by
    intro k
    have hq : tq (k + 1) = (4 * ((k + 2 : ℕ) : ℚ≥0) ^ 2 + 1) * tq k := rfl
    dsimp only [tr]
    rw [hq]
    push_cast
    rfl
  have htq_mono : Monotone tr := monotone_nat_of_le_succ fun k => by
    rw [htq_rec k]
    exact le_mul_of_one_le_left zero_le le_add_self
  have htq_step : ∀ k : ℕ, tr (k + 1) - tr k =
      4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 * tr k := by
    intro k
    apply NNReal.eq
    rw [NNReal.coe_sub (htq_mono (Nat.le_succ k)), htq_rec k]
    push_cast
    ring
  let A : ℕ → Ω → ℝ := fun k ω => W (tr k) ω - W 0 ω
  let B : ℕ → Ω → ℝ := fun k ω => W (tr (k + 1)) ω - W (tr k) ω
  have hbig := ae_big_sum_io (P := P) (A := A) (B := B) (v := tr)
    htq_pos
    (fun k => (hW.1 _).sub (hW.1 _))
    (fun k => (hW.1 _).sub (hW.1 _))
    (fun k => by simpa [A] using hW.2.2.2.1 0 (tr k) zero_le)
    (fun k => by
      have hle : tr k ≤ tr (k + 1) := htq_mono (Nat.le_succ k)
      rw [hW.2.2.2.1 _ _ hle, htq_step k])
    (fun N m => by
      let u : Fin (m + 1) → ℝ≥0 := fun i => tr (N + i.1)
      have hu : Monotone u := fun i j hij => htq_mono (Nat.add_le_add_left hij N)
      have hind := hW.2.2.2.2 m u hu
      have hfun : (fun (j : Fin m) (ω : Ω) => W (u j.succ) ω - W (u j.castSucc) ω) =
          (fun (j : Fin m) (ω : Ω) => B (N + j.1) ω) := by
        ext j ω
        dsimp only [B, u]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_assoc]
      rwa [hfun] at hind)
  filter_upwards [hW.2.1, hbig] with ω h0 hio
  intro M
  obtain ⟨k, hk, hlt⟩ := hio M
  refine ⟨tq (k + 1), ?_⟩
  have hsum : A k ω + B k ω = W (tr (k + 1)) ω := by
    simp only [A, B, h0, sub_zero]; ring
  rw [hsum] at hlt
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((tr k : ℝ≥0) : ℝ) := by
    rw [← Real.sqrt_one]
    have h1 : (1 : ℝ≥0) ≤ tr k := by
      simpa [tr] using (NNRat.cast_le (K := ℝ≥0)).mpr (htq_ge1 k)
    exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
  have hMk : (M : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show M ≤ k + 2 by omega)
  change (M : ℝ) ≤ W (tr (k + 1)) ω
  nlinarith

/-- Almost surely, a Brownian motion takes strictly positive values arbitrarily close to `0` on `(0, ∞)`. -/
lemma ae_osc_right_zero_pos {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ W 0 ω < W t ω := by
  let r : ℕ → ℝ≥0 := Nat.rec 1 (fun k prev => prev / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1))
  have hr_pos : ∀ k : ℕ, 0 < r k := by
    intro k
    induction k with
    | zero => exact zero_lt_one
    | succ k ih => exact div_pos ih (by positivity)
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun k => by
    change r k / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) ≤ r k
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right zero_le le_add_self
  have hr_step : ∀ k : ℕ, r k - r (k + 1) = 4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 * r (k + 1) := by
    intro k
    have hd_pos : (0 : ℝ≥0) < 4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1 := by positivity
    have hmul : (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) * r (k + 1) = r k := by
      change (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) * (r k / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1)) = r k
      exact mul_div_cancel₀ (r k) hd_pos.ne'
    apply NNReal.eq
    rw [NNReal.coe_sub (hr_anti (Nat.le_succ k))]
    have hc := congrArg NNReal.toReal hmul
    push_cast at hc ⊢
    rw [← hc]
    ring
  have hr_le_half : ∀ k : ℕ, r k ≤ (1 / 2 : ℝ≥0) ^ k := by
    intro k
    induction k with
    | zero => simp [r]
    | succ k ih =>
      change r k / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) ≤ (1 / 2 : ℝ≥0) ^ (k + 1)
      have hge2 : (2 : ℝ≥0) ≤ 4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1 := by
        have : (1 : ℝ≥0) ≤ ((k + 2 : ℕ) : ℝ≥0) ^ 2 := by
          have h1 : (1 : ℝ≥0) ≤ ((k + 2 : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 1 ≤ k + 2)
          nlinarith
        linarith
      calc r k / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1)
          ≤ r k / 2 := div_le_div_of_nonneg_left zero_le (by positivity) hge2
        _ ≤ ((1 / 2 : ℝ≥0) ^ k) / 2 := div_le_div_of_nonneg_right ih zero_le
        _ = (1 / 2 : ℝ≥0) ^ (k + 1) := by rw [pow_succ, div_eq_mul_inv, one_div]
  have hr_tend : Tendsto r atTop (nhds 0) := by
    rw [← NNReal.tendsto_coe]
    refine squeeze_zero (g := fun k : ℕ => (1 / 2 : ℝ) ^ k) (fun k => (r k).coe_nonneg) (fun k => ?_) ?_
    · exact_mod_cast hr_le_half k
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let A : ℕ → Ω → ℝ := fun k ω => W (r (k + 1)) ω - W 0 ω
  let B : ℕ → Ω → ℝ := fun k ω => W (r k) ω - W (r (k + 1)) ω
  have hbig := ae_big_sum_io (P := P) (A := A) (B := B) (v := fun k => r (k + 1))
    (fun k => hr_pos (k + 1))
    (fun k => (hW.1 _).sub (hW.1 _))
    (fun k => (hW.1 _).sub (hW.1 _))
    (fun k => by simpa [A] using hW.2.2.2.1 0 (r (k + 1)) zero_le)
    (fun k => by rw [hW.2.2.2.1 _ _ (hr_anti (Nat.le_succ k)), hr_step k])
    (fun N m => by
      -- Reverse order: u i = r (N + m - i) is monotone on Fin (m + 1)
      let u : Fin (m + 1) → ℝ≥0 := fun i => r (N + m - i.1)
      have hu : Monotone u := fun i j hij => hr_anti (Nat.sub_le_sub_left hij (N + m))
      have hind := hW.2.2.2.2 m u hu
      -- Reindex Fin m by j ↦ ⟨m - 1 - j, _⟩
      let rev : Fin m ≃ Fin m :=
        { toFun := fun j => ⟨m - 1 - j.1, by omega⟩
          invFun := fun j => ⟨m - 1 - j.1, by omega⟩
          left_inv := fun ⟨j, hj⟩ => Fin.ext (by dsimp; omega)
          right_inv := fun ⟨j, hj⟩ => Fin.ext (by dsimp; omega) }
      have hind' := hind.precomp rev.injective
      have hfun : (fun (j : Fin m) (ω : Ω) => W (u (rev j).succ) ω - W (u (rev j).castSucc) ω) =
          (fun (j : Fin m) (ω : Ω) => B (N + j.1) ω) := by
        ext j ω
        dsimp only [B, u, rev]
        have h1 : N + m - (m - 1 - j.1 + 1) = N + j.1 := by omega
        have h2 : N + m - (m - 1 - j.1) = N + j.1 + 1 := by omega
        change W (r (N + m - (m - 1 - j.1 + 1))) ω - W (r (N + m - (m - 1 - j.1))) ω =
          W (r (N + j.1)) ω - W (r (N + j.1 + 1)) ω
        rw [h1, h2]
      rwa [hfun] at hind')
  filter_upwards [hbig] with ω hio
  intro ε hε
  obtain ⟨N, hN⟩ := (hr_tend.eventually (isOpen_Iio.mem_nhds hε)).exists_forall_of_atTop
  obtain ⟨k, hk, hlt⟩ := hio N
  refine ⟨r k, hr_pos k, hN k hk, ?_⟩
  have hsum : A k ω + B k ω = W (r k) ω - W 0 ω := by simp only [A, B]; ring
  rw [hsum] at hlt
  have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * Real.sqrt (r (k + 1)) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (hr_pos (k + 1)))
  linarith

/-- Almost surely, to the left of any `t₀ ≥ 1`, Brownian motion takes values strictly above `W t₀`
arbitrarily close to `t₀`. -/
lemma ae_osc_left_pos {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) {t₀ : ℝ≥0} (ht₀ : 1 ≤ t₀) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, t₀ - 1 < t ∧ t < t₀ ∧ W t₀ ω < W t ω := by
  let r : ℕ → ℝ≥0 := Nat.rec 1 (fun k prev => prev / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1))
  have hr_pos : ∀ k : ℕ, 0 < r k := by
    intro k; induction k with | zero => exact zero_lt_one | succ k ih => exact div_pos ih (by positivity)
  have hr_le1 : ∀ k : ℕ, r k ≤ 1 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine le_trans ?_ ih
      change r k / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) ≤ r k
      rw [div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right zero_le le_add_self
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun k => by
    change r k / (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) ≤ r k
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right zero_le le_add_self
  have hr_lt1 : ∀ k : ℕ, 1 ≤ k → r k < 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    calc r (m + 1) = r m / (4 * ((m + 2 : ℕ) : ℝ≥0) ^ 2 + 1) := rfl
      _ ≤ 1 / (4 * ((m + 2 : ℕ) : ℝ≥0) ^ 2 + 1) := div_le_div_of_nonneg_right (hr_le1 m) zero_le
      _ < 1 := by
          rw [div_lt_one (by positivity)]
          have : (1 : ℝ≥0) ≤ ((m + 2 : ℕ) : ℝ≥0) ^ 2 := by
            have h1 : (1 : ℝ≥0) ≤ ((m + 2 : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 1 ≤ m + 2)
            nlinarith
          linarith
  have hr_step : ∀ k : ℕ, r k - r (k + 1) = 4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 * r (k + 1) := by
    intro k
    have hd_pos : (0 : ℝ≥0) < 4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1 := by positivity
    have hmul : (4 * ((k + 2 : ℕ) : ℝ≥0) ^ 2 + 1) * r (k + 1) = r k :=
      mul_div_cancel₀ (r k) hd_pos.ne'
    apply NNReal.eq
    rw [NNReal.coe_sub (hr_anti (Nat.le_succ k))]
    have hc := congrArg NNReal.toReal hmul
    push_cast at hc ⊢
    rw [← hc]
    ring
  let A : ℕ → Ω → ℝ := fun k ω => -(W t₀ ω - W (t₀ - r (k + 1)) ω)
  let B : ℕ → Ω → ℝ := fun k ω => -(W (t₀ - r (k + 1)) ω - W (t₀ - r k) ω)
  have ht_sub : ∀ k, t₀ - (t₀ - r k) = r k := fun k => tsub_tsub_cancel_of_le ((hr_le1 k).trans ht₀)
  have ht_sub_step : ∀ k, (t₀ - r (k + 1)) - (t₀ - r k) = r k - r (k + 1) := by
    intro k
    apply NNReal.eq
    have h1 : r (k + 1) ≤ t₀ := (hr_le1 (k + 1)).trans ht₀
    have h2 : r k ≤ t₀ := (hr_le1 k).trans ht₀
    have h3 : r (k + 1) ≤ r k := hr_anti (Nat.le_succ k)
    have h4 : t₀ - r k ≤ t₀ - r (k + 1) := tsub_le_tsub_left h3 t₀
    rw [NNReal.coe_sub h4, NNReal.coe_sub h1, NNReal.coe_sub h2, NNReal.coe_sub h3]
    ring
  have hbig := ae_big_sum_io (P := P) (A := A) (B := B) (v := fun k => r (k + 1))
    (fun k => hr_pos (k + 1))
    (fun k => ((hW.1 _).sub (hW.1 _)).neg)
    (fun k => ((hW.1 _).sub (hW.1 _)).neg)
    (fun k => by
      have hneg := (isBrownian_neg hW).2.2.2.1 (t₀ - r (k + 1)) t₀ tsub_le_self
      rw [ht_sub (k + 1)] at hneg
      have hfun : A k = fun ω => -W t₀ ω - -W (t₀ - r (k + 1)) ω := by ext ω; simp [A]; ring
      rw [hfun]; exact hneg)
    (fun k => by
      have h3 : r (k + 1) ≤ r k := hr_anti (Nat.le_succ k)
      have hneg := (isBrownian_neg hW).2.2.2.1 (t₀ - r k) (t₀ - r (k + 1)) (tsub_le_tsub_left h3 t₀)
      rw [ht_sub_step k, hr_step k] at hneg
      have hfun : B k = fun ω => -W (t₀ - r (k + 1)) ω - -W (t₀ - r k) ω := by ext ω; simp [B]; ring
      rw [hfun]; exact hneg)
    (fun N m => by
      let u : Fin (m + 1) → ℝ≥0 := fun i => t₀ - r (N + i.1)
      have hu : Monotone u := fun i j hij => tsub_le_tsub_left (hr_anti (Nat.add_le_add_left hij N)) t₀
      have hind := (isBrownian_neg hW).2.2.2.2 m u hu
      have hfun : (fun (j : Fin m) (ω : Ω) => -W (u j.succ) ω - -W (u j.castSucc) ω) =
          (fun (j : Fin m) (ω : Ω) => B (N + j.1) ω) := by
        ext j ω; dsimp only [B, u]
        have hidx : N + (j.1 + 1) = N + j.1 + 1 := (Nat.add_assoc N j.1 1).symm
        change -W (t₀ - r (N + (j.1 + 1))) ω - -W (t₀ - r (N + j.1)) ω =
          -(W (t₀ - r (N + j.1 + 1)) ω - W (t₀ - r (N + j.1)) ω)
        rw [hidx]; ring
      rwa [hfun] at hind)
  filter_upwards [hbig] with ω hio
  obtain ⟨k, hk, hlt⟩ := hio 1
  refine ⟨t₀ - r k, ?_, tsub_lt_self (lt_of_lt_of_le zero_lt_one ht₀) (hr_pos k), ?_⟩
  · have hlt1 : r k < 1 := hr_lt1 k hk
    have h1 : (t₀ : ℝ) - 1 < (t₀ : ℝ) - (r k).1 := by
      have : (r k).1 < 1 := NNReal.coe_lt_coe.mpr hlt1
      linarith
    have h2 : ((t₀ - 1 : ℝ≥0) : ℝ) = (t₀ : ℝ) - 1 := NNReal.coe_sub ht₀
    have h3 : ((t₀ - r k : ℝ≥0) : ℝ) = (t₀ : ℝ) - (r k).1 := NNReal.coe_sub ((hr_le1 k).trans ht₀)
    have h4 : ((t₀ - 1 : ℝ≥0) : ℝ) < ((t₀ - r k : ℝ≥0) : ℝ) := by linarith
    exact NNReal.coe_lt_coe.mp h4
  · have hsum : A k ω + B k ω = W (t₀ - r k) ω - W t₀ ω := by simp only [A, B]; ring
    rw [hsum] at hlt
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * Real.sqrt (r (k + 1)) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (hr_pos (k + 1)))
    linarith

/-- Almost surely, a Brownian motion satisfies `PathGood` and has interior maximum on `[0, 1]` and
interior minimum on `[2, 3]`. -/
lemma ae_pathGood_and_interior {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W) :
    ∀ᵐ ω ∂P, PathGood (fun t => W t ω) ∧
      W 0 ω < pathMax (fun t => W t ω) 0 1 ∧
      W 1 ω < pathMax (fun t => W t ω) 0 1 ∧
      pathMin (fun t => W t ω) 2 3 < W 2 ω ∧
      pathMin (fun t => W t ω) 2 3 < W 3 ω := by
  have hne : ∀ᵐ ω ∂P, ∀ p q : ℚ≥0, p < q → W p ω ≠ W q ω := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    by_cases hpq : p < q
    · have hpq' : (p : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast hpq
      have hzero : P {ω | W q ω - W p ω = 0} = 0 := by
        have hm : Measurable (fun ω => W (q : ℝ≥0) ω - W (p : ℝ≥0) ω) := (hW.1 _).sub (hW.1 _)
        have hpre : {ω | W (q : ℝ≥0) ω - W (p : ℝ≥0) ω = 0} =
            (fun ω => W (q : ℝ≥0) ω - W (p : ℝ≥0) ω) ⁻¹' {0} := rfl
        rw [hpre, ← Measure.map_apply hm (measurableSet_singleton 0), hW.2.2.2.1 _ _ hpq'.le]
        exact gaussianReal_singleton_eq_zero (tsub_pos_of_lt hpq').ne' 0
      rw [ae_iff]
      have hsub : {ω | ¬ (p < q → W p ω ≠ W q ω)} = {ω | W q ω - W p ω = 0} := by
        ext ω; simp [hpq, sub_eq_zero, eq_comm]
      rw [hsub]; exact hzero
    · exact ae_of_all P (fun _ h => absurd h hpq)
  have hdist : ∀ᵐ ω ∂P, ∀ p₁ q₁ p₂ q₂ : ℚ≥0, p₁ < q₁ → q₁ < p₂ → p₂ < q₂ →
      pathMax (fun t => W t ω) p₁ q₁ ≠ pathMax (fun t => W t ω) p₂ q₂ ∧
      pathMin (fun t => W t ω) p₁ q₁ ≠ pathMin (fun t => W t ω) p₂ q₂ ∧
      pathMax (fun t => W t ω) p₁ q₁ ≠ pathMin (fun t => W t ω) p₂ q₂ ∧
      pathMin (fun t => W t ω) p₁ q₁ ≠ pathMax (fun t => W t ω) p₂ q₂ := by
    rw [ae_all_iff]; intro p₁
    rw [ae_all_iff]; intro q₁
    rw [ae_all_iff]; intro p₂
    rw [ae_all_iff]; intro q₂
    by_cases h : p₁ < q₁ ∧ q₁ < p₂ ∧ p₂ < q₂
    · rcases h with ⟨h1, h2, h3⟩
      have hMM := ae_distinct_extrema hW h1 h2 h3
      have hmm := ae_distinct_extrema (isBrownian_neg hW) h1 h2 h3
      have hMm := ae_distinct_max_min hW h1 h2 h3
      have hmM := ae_distinct_max_min (isBrownian_neg hW) h1 h2 h3
      filter_upwards [hMM, hmm, hMm, hmM] with ω h1' h2' h3' h4' _ _ _
      simp only [pathMax_neg, pathMin_neg, ne_eq, neg_inj] at h2' h4'
      exact ⟨h1', h2', h3', h4'⟩
    · exact ae_of_all P (fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h)
  have hloc : ∀ᵐ ω ∂P, ∀ p q : ℚ≥0, p < q →
      (∃ r₁ r₂ r₃ : ℚ≥0, p < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < q ∧
        W r₁ ω < W r₂ ω ∧ W r₃ ω < W r₂ ω) ∧
      (∃ r₁ r₂ r₃ : ℚ≥0, p < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < q ∧
        W r₂ ω < W r₁ ω ∧ W r₂ ω < W r₃ ω) := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    by_cases hpq : p < q
    · have hp := ae_exists_rat_peak hW hpq
      have ht := ae_exists_rat_peak (isBrownian_neg hW) hpq
      filter_upwards [hp, ht] with ω h1 h2 _
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨r₁, r₂, r₃, a, b, c, d, e, f⟩
      exact ⟨r₁, r₂, r₃, a, b, c, d, neg_lt_neg_iff.mp e, neg_lt_neg_iff.mp f⟩
    · exact ae_of_all P (fun _ h => absurd h hpq)
  have hunb_hi := ae_unbounded_above hW
  have hunb_lo := ae_unbounded_above (isBrownian_neg hW)
  have hosc0 := ae_osc_right_zero_pos hW
  have hosc1 := ae_osc_left_pos hW (le_rfl : (1 : ℝ≥0) ≤ 1)
  have hosc2 := ae_osc_right_zero_pos (isBrownian_neg (isBrownian_shift hW 2))
  have hosc3 := ae_osc_left_pos (isBrownian_neg hW) (by norm_num : (1 : ℝ≥0) ≤ 3)
  filter_upwards [hne, hdist, hloc, hunb_hi, hunb_lo, hosc0, hosc1, hosc2, hosc3] with
      ω hne' hdist' hloc' hunb_hi' hunb_lo' hosc0' hosc1' hosc2' hosc3'
  refine ⟨⟨hW.2.2.1 ω, hne', hdist', hloc', fun M => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases hunb_hi' M with ⟨q₁, hq₁⟩
    rcases hunb_lo' M with ⟨q₂, hq₂⟩
    exact ⟨⟨q₁, hq₁⟩, ⟨q₂, by linarith⟩⟩
  · obtain ⟨t, ht0, ht1, hlt⟩ := hosc0' 1 zero_lt_one
    have hmem : W t ω ∈ (fun s => W s ω) '' Set.Icc ((0 : ℚ≥0) : ℝ≥0) ((1 : ℚ≥0) : ℝ≥0) :=
      ⟨t, ⟨by simp, by simpa using ht1.le⟩, rfl⟩
    exact lt_of_lt_of_le hlt (le_csSup (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove hmem)
  · obtain ⟨t, ht0, ht1, hlt⟩ := hosc1'
    have hmem : W t ω ∈ (fun s => W s ω) '' Set.Icc ((0 : ℚ≥0) : ℝ≥0) ((1 : ℚ≥0) : ℝ≥0) :=
      ⟨t, ⟨by simp, by simpa using ht1.le⟩, rfl⟩
    exact lt_of_lt_of_le hlt (le_csSup (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove hmem)
  · obtain ⟨t, ht0, ht1, hlt⟩ := hosc2' 1 zero_lt_one
    have hlt' : W (2 + t) ω < W 2 ω := by simp at hlt; linarith
    have hmem : W (2 + t) ω ∈ (fun s => W s ω) '' Set.Icc ((2 : ℚ≥0) : ℝ≥0) ((3 : ℚ≥0) : ℝ≥0) := by
      refine ⟨2 + t, ⟨?_, ?_⟩, rfl⟩
      · simp
      · have h23 : (2 : ℝ≥0) + t ≤ 2 + 1 := by gcongr
        simpa [show (2 : ℝ≥0) + 1 = 3 by norm_num] using h23
    exact lt_of_le_of_lt (csInf_le (isCompact_Icc.image (hW.2.2.1 ω)).bddBelow hmem) hlt'
  · obtain ⟨t, ht2, ht3, hlt⟩ := hosc3'
    have hlt' : W t ω < W 3 ω := by linarith
    have hmem : W t ω ∈ (fun s => W s ω) '' Set.Icc ((2 : ℚ≥0) : ℝ≥0) ((3 : ℚ≥0) : ℝ≥0) := by
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · have h31 : (3 : ℝ≥0) - 1 = 2 := by apply NNReal.eq; norm_num
        rw [h31] at ht2
        simpa using ht2.le
      · simpa using ht3.le
    exact lt_of_le_of_lt (csInf_le (isCompact_Icc.image (hW.2.2.1 ω)).bddBelow hmem) hlt'

/-! ## Section 4: Strong Markov Property on the Rational Filtration -/

/-- Rational filtration `ℱ_q = σ(B u | u ∈ ℚ≥0, u ≤ q)`. -/
abbrev ratFilt {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (q : ℚ≥0) : MeasurableSpace Ω :=
  ⨆ u : {u : ℚ≥0 // u ≤ q}, MeasurableSpace.comap (B u.1) inferInstance

/-- Right-continuous stopping time with respect to the rational filtration `ratFilt B`. -/
def IsRatStoppingTime {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (S : Ω → ℝ≥0∞) : Prop :=
  ∀ q : ℚ≥0, MeasurableSet[ratFilt B q] {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)}

/-- Events in the stopped σ-algebra `ℱ_S`. -/
def IsStoppedSet {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (S : Ω → ℝ≥0∞) (A : Set Ω) : Prop :=
  ∀ q : ℚ≥0, MeasurableSet[ratFilt B q] (A ∩ {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)})

lemma ratFilt_le {Ω : Type} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (q : ℚ≥0) :
    ratFilt B q ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun u => (hBm u.1).comap_le

lemma ratFilt_mono {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {q₁ q₂ : ℚ≥0} (h : q₁ ≤ q₂) :
    ratFilt B q₁ ≤ ratFilt B q₂ := by
  refine iSup_le fun u => ?_
  exact le_iSup (fun v : {v : ℚ≥0 // v ≤ q₂} => MeasurableSpace.comap (B v.1) inferInstance)
    ⟨u.1, u.2.trans h⟩

lemma measurable_ratFilt_eval {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {u q : ℚ≥0} (huq : u ≤ q) :
    @Measurable Ω ℝ (ratFilt B q) inferInstance (B u) :=
  Measurable.of_comap_le (le_iSup (fun v : {v : ℚ≥0 // v ≤ q} =>
    MeasurableSpace.comap (B v.1) inferInstance) ⟨u, huq⟩)

lemma isRatStoppingTime_const {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞) :
    IsRatStoppingTime B (fun _ => c) := by
  intro q
  by_cases h : c < ((q : ℝ≥0) : ℝ≥0∞)
  · simp [h]
  · simp [h]

lemma isRatStoppingTime_le_mem {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞}
    (hS : IsRatStoppingTime B S) {u q : ℚ≥0} (huq : u < q) :
    MeasurableSet[ratFilt B q] {ω | S ω ≤ ((u : ℝ≥0) : ℝ≥0∞)} := by
  have heq : {ω | S ω ≤ ((u : ℝ≥0) : ℝ≥0∞)} =
      ⋂ w : {w : ℚ≥0 // u < w ∧ w < q}, {ω | S ω < ((w.1 : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h w
      exact lt_of_le_of_lt h (by exact_mod_cast NNRat.cast_lt.mpr w.2.1)
    · intro h
      by_contra hgt
      have hlt : ((u : ℝ≥0) : ℝ≥0∞) < S ω := not_le.mp hgt
      cases hSω : S ω with
      | top =>
        obtain ⟨w, hw1, hw2⟩ := exists_nnrat_between (NNRat.cast_lt.mpr huq : (u : ℝ≥0) < (q : ℝ≥0))
        have hw1' : u < w := NNRat.cast_lt.mp hw1
        have hw2' : w < q := NNRat.cast_lt.mp hw2
        have := h ⟨w, hw1', hw2'⟩
        rw [hSω] at this
        exact not_top_lt this
      | coe x =>
        rw [hSω] at hlt
        have hux : (u : ℝ≥0) < x := ENNReal.coe_lt_coe.mp hlt
        obtain ⟨w, hw1, hw2⟩ := exists_nnrat_between (lt_min hux (NNRat.cast_lt.mpr huq))
        have hw1' : u < w := NNRat.cast_lt.mp hw1
        have hw2' : w < q := NNRat.cast_lt.mp (hw2.trans_le (min_le_right _ _))
        have hwx : (w : ℝ≥0) < x := hw2.trans_le (min_le_left _ _)
        have := h ⟨w, hw1', hw2'⟩
        rw [hSω] at this
        exact (ENNReal.coe_lt_coe.mp this).not_ge hwx.le
  rw [heq]
  exact MeasurableSet.iInter fun w => ratFilt_mono w.2.2.le _ (hS w.1)

lemma isRatStoppingTime_hitRat {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞}
    (hS : IsRatStoppingTime B S) (lvl : ℝ) :
    IsRatStoppingTime B (fun ω => hitRat (fun r => B r ω) (S ω) lvl) := by
  intro q
  have heq : {ω | hitRat (fun r => B r ω) (S ω) lvl < ((q : ℝ≥0) : ℝ≥0∞)} =
      ⋃ r : {r : ℚ≥0 // r < q},
        ({ω | S ω ≤ ((r.1 : ℝ≥0) : ℝ≥0∞)} ∩
         ⋂ n : ℕ, ⋃ u : {u : ℚ≥0 // u ≤ r.1},
           ({ω | S ω ≤ ((u.1 : ℝ≥0) : ℝ≥0∞)} ∩ {ω | |B u.1 ω - lvl| < 1 / (n + 1 : ℝ)})) := by
    ext ω
    simp only [Set.mem_ofPred_eq, hitRat, sInf_lt_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨r, rfl, hSr, happrox⟩, hrq⟩
      have hrq' : r < q := NNRat.cast_lt.mp (ENNReal.coe_lt_coe.mp hrq)
      refine ⟨r, hrq', hSr, fun n => ?_⟩
      obtain ⟨u, hur, hSu, hbu⟩ := happrox n
      exact ⟨u, hur, hSu, hbu⟩
    · rintro ⟨r, hrq, hSr, happrox⟩
      refine ⟨((r : ℝ≥0) : ℝ≥0∞), ⟨r, rfl, hSr, fun n => ?_⟩, ENNReal.coe_lt_coe.mpr (NNRat.cast_lt.mpr hrq)⟩
      obtain ⟨u, hur, hSu, hbu⟩ := happrox n
      exact ⟨u, hur, hSu, hbu⟩
  rw [heq]
  refine MeasurableSet.iUnion fun r => MeasurableSet.inter (isRatStoppingTime_le_mem hS r.2) ?_
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u => MeasurableSet.inter ?_ ?_
  · exact isRatStoppingTime_le_mem hS (lt_of_le_of_lt u.2 r.2)
  · have hm : @Measurable Ω ℝ (ratFilt B q) inferInstance (fun ω => |B u.1 ω - lvl|) :=
      continuous_abs.measurable.comp ((measurable_ratFilt_eval (u.2.trans r.2.le)).sub measurable_const)
    exact hm measurableSet_Iio

lemma isRatStoppingTime_crossSigma {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0∞) (α β : ℝ) :
    ∀ k : ℕ, IsRatStoppingTime B (fun ω => crossSigma (fun q => B q ω) t₀ α β k)
  | 0 => isRatStoppingTime_hitRat (isRatStoppingTime_const B t₀) α
  | k + 1 => isRatStoppingTime_hitRat (isRatStoppingTime_hitRat (isRatStoppingTime_crossSigma B t₀ α β k) β) α

lemma isRatStoppingTime_crossTau {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0∞) (α β : ℝ) (k : ℕ) :
    IsRatStoppingTime B (fun ω => crossTau (fun q => B q ω) t₀ α β k) :=
  isRatStoppingTime_hitRat (isRatStoppingTime_crossSigma B t₀ α β k) β

/-- For a Brownian motion `B` with `B 0 = 0` everywhere, `ratFilt B d` is independent of the
future increment process `r ↦ B (d + r) - B d`. -/
lemma indep_ratFilt_future {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownian P B) (hB0 : ∀ ω, B 0 ω = 0) (d : ℚ≥0) :
    Indep (ratFilt B d)
      (MeasurableSpace.comap (fun ω (r : ℚ≥0) => B ((d : ℝ≥0) + r) ω - B d ω) inferInstance) P := by
  have hind := indep_past_future hB (d : ℝ≥0)
  rw [IndepFun_iff_Indep] at hind
  refine indep_of_indep_of_le_left hind ?_
  refine iSup_le fun u => ?_
  have hcomp : B u.1 =
      (fun g : ({q : ℚ≥0 // (q : ℝ≥0) ≤ (d : ℝ≥0)} → ℝ) =>
        g ⟨u.1, NNRat.cast_le.mpr u.2⟩ - g ⟨0, by simp⟩) ∘
      (fun ω (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ (d : ℝ≥0)}) => B q.1 ω - B d ω) := by
    ext ω
    simp [Function.comp, hB0 ω]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  have hm_sub : Measurable (fun g : ({q : ℚ≥0 // (q : ℝ≥0) ≤ (d : ℝ≥0)} → ℝ) =>
      g ⟨u.1, NNRat.cast_le.mpr u.2⟩ - g ⟨0, by simp⟩) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact MeasurableSpace.comap_mono hm_sub.comap_le

/-- Finite-dimensional stationary increments: for any `d : ℝ≥0` and finite `F : Finset ℚ≥0`,
the shifted process `(B (d + r) - B d)_{r ∈ F}` has the same law as `(B r)_{r ∈ F}`. -/
lemma map_shift_finset_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownian P B) (hB0 : ∀ ω, B 0 ω = 0)
    (d : ℝ≥0) (F : Finset ℚ≥0) :
    P.map (fun ω (r : F) => B (d + r.1) ω - B d ω) = P.map (fun ω (r : F) => B r.1 ω) := by
  let S : Finset ℝ≥0 := F.image (fun r : ℚ≥0 => (r : ℝ≥0)) ∪ {0}
  have h0S : (0 : ℝ≥0) ∈ S := by simp [S]
  have hScard : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := (Nat.sub_add_cancel hScard).symm
  let e : Fin (m + 1) ↪o ℝ≥0 := S.orderEmbOfFin hm
  let u : Fin (m + 1) → ℝ≥0 := fun i => e i
  have hu_strict : StrictMono u := e.strictMono
  have hu_mem : ∀ x ∈ S, ∃ j : Fin (m + 1), u j = x := by
    intro x hx
    have hrange : Set.range e = (S : Set ℝ≥0) := Finset.range_orderEmbOfFin S hm
    have hx' : x ∈ Set.range e := hrange.symm ▸ hx
    exact hx'
  let Δ₀ : Ω → Fin m → ℝ := fun ω i => B (u i.succ) ω - B (u i.castSucc) ω
  let B' : ℝ≥0 → Ω → ℝ := fun t ω => B (d + t) ω - B d ω
  have hB' : IsBrownian P B' := isBrownian_shift hB d
  let Δd : Ω → Fin m → ℝ := fun ω i => B' (u i.succ) ω - B' (u i.castSucc) ω
  have hlaw_eq : P.map Δd = P.map Δ₀ := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map
      (f := fun (i : Fin m) (ω : Ω) => B' (u i.succ) ω - B' (u i.castSucc) ω)
      (fun i => ((hB'.1 _).sub (hB'.1 _)).aemeasurable)).mp
      (hB'.2.2.2.2 m u hu_strict.monotone)
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map
      (f := fun (i : Fin m) (ω : Ω) => B (u i.succ) ω - B (u i.castSucc) ω)
      (fun i => ((hB.1 _).sub (hB.1 _)).aemeasurable)).mp
      (hB.2.2.2.2 m u hu_strict.monotone)
    dsimp only [Δd, Δ₀]
    rw [h1, h2]
    congr 1; ext i
    rw [hB'.2.2.2.1 _ _ (hu_strict.monotone (Fin.castSucc_le_succ i)),
        hB.2.2.2.1 _ _ (hu_strict.monotone (Fin.castSucc_le_succ i))]
  let ψ : (Fin m → ℝ) → (F → ℝ) := fun v r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => (0 : ℝ≥0) ≤ u i.castSucc ∧ u i.succ ≤ (r.1 : ℝ≥0)), v i
  have hψm : Measurable ψ :=
    measurable_pi_lambda _ fun r => Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hΔ0_meas : Measurable Δ₀ := measurable_pi_lambda _ fun i => (hB.1 _).sub (hB.1 _)
  have hΔd_meas : Measurable Δd := measurable_pi_lambda _ fun i => (hB'.1 _).sub (hB'.1 _)
  have hcomp0 : (fun ω (r : F) => B r.1 ω) = ψ ∘ Δ₀ := by
    ext ω r
    simp only [Function.comp, ψ, Δ₀]
    obtain ⟨j0, hj0⟩ := hu_mem 0 h0S
    obtain ⟨jr, hjr⟩ := hu_mem (r.1 : ℝ≥0) (by simp [S, Finset.mem_image_of_mem _ r.2])
    have hjle : j0 ≤ jr := hu_strict.le_iff_le.mp (by rw [hj0, hjr]; exact zero_le)
    have htel := sum_increments_eq hu_strict (fun t => B t ω) hjle
    rw [hj0, hjr, hB0 ω, sub_zero] at htel
    exact htel
  have hcompd : (fun ω (r : F) => B (d + r.1) ω - B d ω) = ψ ∘ Δd := by
    ext ω r
    simp only [Function.comp, ψ, Δd]
    obtain ⟨j0, hj0⟩ := hu_mem 0 h0S
    obtain ⟨jr, hjr⟩ := hu_mem (r.1 : ℝ≥0) (by simp [S, Finset.mem_image_of_mem _ r.2])
    have hjle : j0 ≤ jr := hu_strict.le_iff_le.mp (by rw [hj0, hjr]; exact zero_le)
    have htel := sum_increments_eq hu_strict (fun t => B' t ω) hjle
    have hB'0 : B' 0 ω = 0 := by simp [B']
    rw [hj0, hjr, hB'0, sub_zero] at htel
    exact htel
  rw [hcompd, hcomp0, ← Measure.map_map hψm hΔd_meas, ← Measure.map_map hψm hΔ0_meas, hlaw_eq]

/-- Strong Markov Property for `IsBrownian` on `ℚ≥0 → ℝ`: for any a.s. finite rational stopping
time `S` and event `A ∈ ℱ_S`, the post-`S` path on `A` has law `(P A) • law(B)`. -/
lemma strong_markov_rat {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownian P B) (hB0 : ∀ ω, B 0 ω = 0)
    {S : Ω → ℝ≥0∞} (hS : IsRatStoppingTime B S) (hS_fin : ∀ᵐ ω ∂P, S ω ≠ ⊤)
    {A : Set Ω} (_ : MeasurableSet A) (hA : IsStoppedSet B S A) :
    (P.restrict A).map (fun ω (r : ℚ≥0) => B ((S ω).toNNReal + r) ω - B ((S ω).toNNReal) ω) =
      (P A) • P.map (fun ω (r : ℚ≥0) => B r ω) := by
  let postPath : Ω → (ℚ≥0 → ℝ) := fun ω r => B ((S ω).toNNReal + r) ω - B ((S ω).toNNReal) ω
  let basePath : Ω → (ℚ≥0 → ℝ) := fun ω r => B r ω
  -- First establish measurability of S and postPath
  have hS_meas : Measurable S := by
    apply measurable_of_Iio
    intro t
    have heq : S ⁻¹' Set.Iio t = ⋃ q : {q : ℚ≥0 // ((q : ℝ≥0) : ℝ≥0∞) < t},
        {ω | S ω < ((q.1 : ℝ≥0) : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · intro hlt
        cases hSω : S ω with
        | top => rw [hSω] at hlt; exact absurd hlt (not_top_lt)
        | coe x =>
          rw [hSω] at hlt
          cases t with
          | top =>
            obtain ⟨q, hq1, _⟩ := exists_nnrat_between (lt_add_one x)
            exact ⟨q, ENNReal.coe_lt_top, ENNReal.coe_lt_coe.mpr hq1⟩
          | coe y =>
            have hxy : x < y := ENNReal.coe_lt_coe.mp hlt
            obtain ⟨q, hq1, hq2⟩ := exists_nnrat_between hxy
            exact ⟨q, ENNReal.coe_lt_coe.mpr hq2, ENNReal.coe_lt_coe.mpr hq1⟩
      · rintro ⟨q, hqt, hSq⟩
        exact hSq.trans hqt
    rw [heq]
    exact MeasurableSet.iUnion fun q => ratFilt_le hB.1 q.1 _ (hS q.1)
  have hSnn_meas : Measurable (fun ω => (S ω).toNNReal) := hS_meas.ennreal_toNNReal
  -- Dyadic approximation of S from above on {S < ⊤}
  let d : ℕ → ℕ → ℚ≥0 := fun n k => ((k + 1 : ℕ) : ℚ≥0) / (2 : ℚ≥0) ^ n
  let d0 : ℕ → ℕ → ℚ≥0 := fun n k => (k : ℚ≥0) / (2 : ℚ≥0) ^ n
  let U : ℕ → ℕ → Set Ω := fun n k =>
    {ω | ((d0 n k : ℝ≥0) : ℝ≥0∞) ≤ S ω ∧ S ω < ((d n k : ℝ≥0) : ℝ≥0∞)}
  have hU_disj : ∀ n : ℕ, Pairwise (Function.onFun Disjoint (U n)) := by
    intro n k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this hne.symm h2 h1 (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hle : d n k₁ ≤ d0 n k₂ := by
      dsimp only [d, d0]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) zero_le
    have hle' : ((d n k₁ : ℝ≥0) : ℝ≥0∞) ≤ ((d0 n k₂ : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (NNRat.cast_le.mpr hle)
    exact (h1.2.trans_le hle').not_ge h2.1
  have hU_union : ∀ n : ℕ, ⋃ k : ℕ, U n k = {ω | S ω < ⊤} := by
    intro n
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, U]
    constructor
    · rintro ⟨k, _, hlt⟩; exact hlt.trans ENNReal.coe_lt_top
    · intro hlt
      cases hSω : S ω with
      | top => rw [hSω] at hlt; exact absurd hlt (lt_irrefl _)
      | coe x =>
        let k : ℕ := Nat.floor ((x : ℝ) * (2 : ℝ) ^ n)
        refine ⟨k, ?_, ?_⟩
        · have h1 : (k : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
          have h2 : (k : ℝ) / (2 : ℝ) ^ n ≤ (x : ℝ) := (div_le_iff₀ (by positivity)).mpr h1
          have h3 : ((d0 n k : ℝ≥0) : ℝ) ≤ (x : ℝ) := by
            simpa [d0] using h2
          exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp h3)
        · have h1 : (x : ℝ) * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (x : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ n := (lt_div_iff₀ (by positivity)).mpr h1
          have h3 : (x : ℝ) < ((d n k : ℝ≥0) : ℝ) := by
            simpa [d] using h2
          exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp h3)
  have hAU_filt : ∀ n k : ℕ, MeasurableSet[ratFilt B (d n k)] (A ∩ U n k) := by
    intro n k
    have hsplit : A ∩ U n k =
        (A ∩ {ω | S ω < ((d n k : ℝ≥0) : ℝ≥0∞)}) \ (A ∩ {ω | S ω < ((d0 n k : ℝ≥0) : ℝ≥0∞)}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, U]
      exact ⟨fun ⟨ha, h1, h2⟩ => ⟨⟨ha, h2⟩, fun ⟨_, hlt⟩ => hlt.not_ge h1⟩,
        fun ⟨⟨ha, h2⟩, hn⟩ => ⟨ha, le_of_not_gt fun hlt => hn ⟨ha, hlt⟩, h2⟩⟩
    rw [hsplit]
    have hle : d0 n k ≤ d n k := by
      dsimp only [d, d0]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) zero_le
    exact (hA (d n k)).diff (ratFilt_mono hle _ (hA (d0 n k)))
  have hAU_meas : ∀ n k : ℕ, MeasurableSet (A ∩ U n k) := fun n k =>
    ratFilt_le hB.1 (d n k) _ (hAU_filt n k)
  -- Define measurable dyadic step approximation S_n : Ω → ℝ≥0
  let Sn : ℕ → Ω → ℝ≥0 := fun n ω =>
    ((Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hSn_eq_on : ∀ n k ω, ω ∈ U n k → Sn n ω = (d n k : ℝ≥0) := by
    intro n k ω hω
    have hfin : S ω ≠ ⊤ := (hω.2.trans ENNReal.coe_lt_top).ne
    have h1 : (d0 n k : ℝ≥0) ≤ (S ω).toNNReal := by
      have := hω.1
      rw [← ENNReal.coe_toNNReal hfin] at this
      exact ENNReal.coe_le_coe.mp this
    have h2 : (S ω).toNNReal < (d n k : ℝ≥0) := by
      have := hω.2
      rw [← ENNReal.coe_toNNReal hfin] at this
      exact ENNReal.coe_lt_coe.mp this
    have hk_eq : Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      have h1' : (k : ℝ) / (2 : ℝ) ^ n ≤ ((S ω).toNNReal : ℝ) := by
        have := NNReal.coe_le_coe.mpr h1; simpa [d0] using this
      have h2' : ((S ω).toNNReal : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
        have := NNReal.coe_lt_coe.mpr h2; simpa [d] using this
      exact ⟨(div_le_iff₀ (by positivity)).mp h1', (lt_div_iff₀ (by positivity)).mp h2'⟩
    apply NNReal.eq
    simp only [Sn, hk_eq, d]
    push_cast
    rfl
  have hSn_tend : ∀ ω, Tendsto (fun n => Sn n ω) atTop (nhds (S ω).toNNReal) := by
    intro ω
    rw [← NNReal.tendsto_coe]
    have hdist : ∀ n : ℕ, |((Sn n ω : ℝ≥0) : ℝ) - ((S ω).toNNReal : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have hfl1 : (Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) ≤
          ((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      have hfl2 : ((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n <
          (Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hSn_coe : ((Sn n ω : ℝ≥0) : ℝ) =
          ((Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1) / (2 : ℝ) ^ n := by
        simp only [Sn]; push_cast; rfl
      rw [hSn_coe, abs_le]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hpow : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div_pow]
      rw [hpow]
      constructor
      · have : ((S ω).toNNReal : ℝ) < ((Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1) / (2 : ℝ) ^ n :=
          (lt_div_iff₀ h2pos).mpr hfl2
        linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ n by positivity]
      · have hle : ((Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1) / (2 : ℝ) ^ n -
            ((S ω).toNNReal : ℝ) ≤ 1 / (2 : ℝ) ^ n := by
          have hfl' : (Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤
              ((S ω).toNNReal : ℝ) := (div_le_iff₀ h2pos).mpr hfl1
          rw [add_div]
          linarith
        exact hle
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hdist n) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpost_meas_coord : ∀ r : ℚ≥0, Measurable (fun ω => postPath ω r) := by
    intro r
    have hlim : ∀ ω, Tendsto (fun n => B (Sn n ω + (r : ℝ≥0)) ω - B (Sn n ω) ω) atTop (nhds (postPath ω r)) := by
      intro ω
      exact (((hB.2.2.1 ω).tendsto _).comp ((hSn_tend ω).add tendsto_const_nhds)).sub
        (((hB.2.2.1 ω).tendsto _).comp (hSn_tend ω))
    refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr hlim)
    -- Measurability of piecewise dyadic process via K n ω = floor((S ω).toNNReal * 2^n)
    let K : Ω → ℕ := fun ω => Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n)
    have hKm : Measurable K :=
      Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp hSnn_meas).mul measurable_const)
    intro E hE
    have hpre : (fun ω => B (Sn n ω + (r : ℝ≥0)) ω - B (Sn n ω) ω) ⁻¹' E =
        ⋃ k : ℕ, (K ⁻¹' {k} ∩ (fun ω => B (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n + (r : ℝ≥0)) ω -
          B (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ⁻¹' E) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨K ω, rfl, h⟩
      · rintro ⟨k, rfl, h⟩; exact h
    rw [hpre]
    exact MeasurableSet.iUnion fun k => (hKm (measurableSet_singleton k)).inter
      (((hB.1 _).sub (hB.1 _)) hE)
  have hpost_meas : Measurable postPath := measurable_pi_lambda _ hpost_meas_coord
  have hbase_meas : Measurable basePath := measurable_pi_lambda _ fun r => hB.1 r
  -- Step 1: equality of pushforward measures on every finite projection F : Finset ℚ≥0
  have hfin_eq : ∀ F : Finset ℚ≥0,
      ((P.restrict A).map postPath).map (fun g (r : F) => g r.1) =
      ((P A) • P.map basePath).map (fun g (r : F) => g r.1) := by
    intro F
    let πF : (ℚ≥0 → ℝ) → (F → ℝ) := fun g r => g r.1
    have hπF_meas : Measurable πF := measurable_pi_lambda _ fun r => measurable_pi_apply r.1
    have hLHS_map : ((P.restrict A).map postPath).map πF = (P.restrict A).map (πF ∘ postPath) :=
      Measure.map_map hπF_meas hpost_meas
    have hRHS_map : ((P A) • P.map basePath).map πF = (P A) • P.map (πF ∘ basePath) := by
      rw [Measure.map_smul, Measure.map_map hπF_meas hbase_meas]
    rw [hLHS_map, hRHS_map]
    -- Both are finite measures on F → ℝ (which is locally compact, Hausdorff, Polish/second-countable)
    have hfin_L : IsFiniteMeasure ((P.restrict A).map (πF ∘ postPath)) :=
      Measure.isFiniteMeasure_map _ _
    have hfin_R : IsFiniteMeasure ((P A) • P.map (πF ∘ basePath)) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (measure_lt_top P A) (measure_lt_top _ _)⟩
    have hreg_L : ((P.restrict A).map (πF ∘ postPath)).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have hreg_R : ((P A) • P.map (πF ∘ basePath)).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    -- Rewrite LHS and RHS integrals back to Ω
    have hφ_cont : Continuous (φ : (F → ℝ) → ℝ) := φ.continuous
    have hφ_meas : Measurable (φ : (F → ℝ) → ℝ) := hφ_cont.measurable
    have hφ_bdd : ∀ x : F → ℝ, ‖φ x‖ ≤ ‖φ.toBoundedContinuousFunction‖ :=
      fun x => φ.toBoundedContinuousFunction.norm_coe_le_norm x
    let C : ℝ := ‖φ.toBoundedContinuousFunction‖
    rw [integral_map (hπF_meas.comp hpost_meas).aemeasurable hφ_cont.aestronglyMeasurable,
        integral_smul_measure,
        integral_map (hπF_meas.comp hbase_meas).aemeasurable hφ_cont.aestronglyMeasurable]
    simp only [smul_eq_mul]
    -- Restrict to A ∩ {S < ⊤} which agrees a.e. with A
    let A' : Set Ω := A ∩ {ω | S ω < ⊤}
    have hA'_ae : A' =ᵐ[P] A := by
      filter_upwards [hS_fin] with ω hω
      exact propext ⟨fun h => h.1, fun h => ⟨h, lt_top_iff_ne_top.mpr hω⟩⟩
    have hrestrict_eq : P.restrict A = P.restrict A' := Measure.restrict_congr_set hA'_ae.symm
    have hPA_eq : P A = P A' := measure_congr hA'_ae.symm
    rw [hrestrict_eq, hPA_eq]
    -- Apply DCT on P.restrict A' to the dyadic approximations
    let fn : ℕ → Ω → ℝ := fun n ω => φ (fun r : F => B (Sn n ω + (r.1 : ℝ≥0)) ω - B (Sn n ω) ω)
    have hfn_meas : ∀ n : ℕ, Measurable (fn n) := by
      intro n
      refine hφ_meas.comp (measurable_pi_lambda _ fun r => ?_)
      let K : Ω → ℕ := fun ω => Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n)
      have hKm : Measurable K :=
        Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp hSnn_meas).mul measurable_const)
      intro E hE
      have hpre : (fun ω => B (Sn n ω + (r.1 : ℝ≥0)) ω - B (Sn n ω) ω) ⁻¹' E =
          ⋃ k : ℕ, (K ⁻¹' {k} ∩ (fun ω => B (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n + (r.1 : ℝ≥0)) ω -
            B (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ⁻¹' E) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · intro h; exact ⟨K ω, rfl, h⟩
        · rintro ⟨k, rfl, h⟩; exact h
      rw [hpre]
      exact MeasurableSet.iUnion fun k => (hKm (measurableSet_singleton k)).inter
        (((hB.1 _).sub (hB.1 _)) hE)
    have hfn_lim : ∀ ω, Tendsto (fun n => fn n ω) atTop (nhds (φ ((πF ∘ postPath) ω))) := by
      intro ω
      refine (hφ_cont.tendsto _).comp (tendsto_pi_nhds.mpr fun r => ?_)
      exact (((hB.2.2.1 ω).tendsto _).comp ((hSn_tend ω).add tendsto_const_nhds)).sub
        (((hB.2.2.1 ω).tendsto _).comp (hSn_tend ω))
    have hdct : Tendsto (fun n => ∫ ω in A', fn n ω ∂P) atTop
        (nhds (∫ ω in A', φ ((πF ∘ postPath) ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (hfn_meas n).aestronglyMeasurable)
        (integrable_const C)
        (fun n => ae_of_all _ fun ω => hφ_bdd _)
        (ae_of_all _ hfn_lim)
    -- Show each ∫ ω in A', fn n ω ∂P equals (P A').toReal * ∫ ω, φ ((πF ∘ basePath) ω) ∂P
    have hconst_n : ∀ n : ℕ, ∫ ω in A', fn n ω ∂P =
        (P A').toReal * ∫ ω, φ ((πF ∘ basePath) ω) ∂P := by
      intro n
      have hA'_union : A' = ⋃ k : ℕ, (A ∩ U n k) := by
        simp only [A', ← hU_union n, Set.inter_iUnion]
      have hAU_disj : Pairwise (Function.onFun Disjoint (fun k => A ∩ U n k)) := fun k₁ k₂ hne =>
        (hU_disj n hne).mono Set.inter_subset_right Set.inter_subset_right
      have hfn_int : IntegrableOn (fn n) (⋃ k : ℕ, A ∩ U n k) P := by
        refine Integrable.integrableOn ?_
        exact Integrable.mono' (integrable_const C) (hfn_meas n).aestronglyMeasurable
          (ae_of_all P fun ω => hφ_bdd _)
      rw [hA'_union, integral_iUnion (hAU_meas n) hAU_disj hfn_int]
      have hterm : ∀ k : ℕ, ∫ ω in A ∩ U n k, fn n ω ∂P =
          (P (A ∩ U n k)).toReal * ∫ ω, φ ((πF ∘ basePath) ω) ∂P := by
        intro k
        let fk : Ω → ℝ := fun ω => φ (fun r : F => B ((d n k : ℝ≥0) + (r.1 : ℝ≥0)) ω - B (d n k) ω)
        have hcongr : ∫ ω in A ∩ U n k, fn n ω ∂P = ∫ ω in A ∩ U n k, fk ω ∂P := by
          refine setIntegral_congr_fun (hAU_meas n k) fun ω hω => ?_
          simp only [fn, fk, hSn_eq_on n k ω hω.2]
        rw [hcongr]
        have hind_fut := indep_ratFilt_future hB hB0 (d n k)
        have hind_ind := hind_fut.indicator_indepFun (1 : ℝ) (hAU_filt n k)
        have hφ_comp_meas : Measurable (fun g : ℚ≥0 → ℝ => φ (fun r : F => g r.1)) :=
          hφ_meas.comp hπF_meas
        have hind_mul : IndepFun ((A ∩ U n k).indicator (fun _ => (1 : ℝ))) fk P :=
          hind_ind.comp measurable_id hφ_comp_meas
        have hind_eq : ∫ ω in A ∩ U n k, fk ω ∂P =
            ∫ ω, (A ∩ U n k).indicator (fun _ => (1 : ℝ)) ω * fk ω ∂P := by
          rw [← integral_indicator (hAU_meas n k)]
          congr 1; ext ω
          by_cases h : ω ∈ A ∩ U n k <;> simp [h]
        have hfk_meas : Measurable fk :=
          hφ_meas.comp (measurable_pi_lambda _ fun r => (hB.1 _).sub (hB.1 _))
        rw [hind_eq, hind_mul.integral_fun_mul_eq_mul_integral
          ((measurable_const.indicator (hAU_meas n k)).aestronglyMeasurable)
          hfk_meas.aestronglyMeasurable]
        have hind_one : ∫ ω, (A ∩ U n k).indicator (fun _ => (1 : ℝ)) ω ∂P = (P (A ∩ U n k)).toReal := by
          rw [integral_indicator_const _ (hAU_meas n k), smul_eq_mul, mul_one]; rfl
        rw [hind_one]
        congr 1
        have hshift_meas : Measurable (fun ω (r : F) => B ((d n k : ℝ≥0) + (r.1 : ℝ≥0)) ω - B (d n k) ω) :=
          measurable_pi_lambda _ fun r => (hB.1 _).sub (hB.1 _)
        calc ∫ ω, fk ω ∂P
            = ∫ x, φ x ∂(P.map (fun ω (r : F) => B ((d n k : ℝ≥0) + (r.1 : ℝ≥0)) ω - B (d n k) ω)) :=
              (integral_map hshift_meas.aemeasurable hφ_cont.aestronglyMeasurable).symm
          _ = ∫ x, φ x ∂(P.map (πF ∘ basePath)) := by
              rw [map_shift_finset_eq hB hB0 (d n k : ℝ≥0) F]; rfl
          _ = ∫ ω, φ ((πF ∘ basePath) ω) ∂P :=
              integral_map (hπF_meas.comp hbase_meas).aemeasurable hφ_cont.aestronglyMeasurable
      simp_rw [hterm, tsum_mul_right]
      congr 1
      have hmeas_union : P (⋃ k : ℕ, A ∩ U n k) = ∑' k : ℕ, P (A ∩ U n k) :=
        measure_iUnion hAU_disj (hAU_meas n)
      rw [hmeas_union, ENNReal.tsum_toReal_eq (fun k => measure_ne_top P _)]
    have hlim_const : Tendsto (fun n => ∫ ω in A', fn n ω ∂P) atTop
        (nhds ((P A').toReal * ∫ ω, φ ((πF ∘ basePath) ω) ∂P)) := by
      simp_rw [hconst_n]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hdct hlim_const
  -- Step 2: lift from finite projections F to ℚ≥0 → ℝ using π-λ theorem
  let C_cyl : Set (Set (ℚ≥0 → ℝ)) :=
    {s | ∃ (F : Finset ℚ≥0) (E : Set (F → ℝ)), MeasurableSet E ∧ s = (fun g (r : F) => g r.1) ⁻¹' E}
  have hpi_sys : IsPiSystem C_cyl := by
    rintro s₁ ⟨F₁, E₁, hE₁, rfl⟩ s₂ ⟨F₂, E₂, hE₂, rfl⟩ _
    classical
    refine ⟨F₁ ∪ F₂,
      (fun v : (F₁ ∪ F₂ : Finset ℚ≥0) → ℝ => fun r : F₁ => v ⟨r.1, Finset.mem_union_left F₂ r.2⟩) ⁻¹' E₁ ∩
      (fun v : (F₁ ∪ F₂ : Finset ℚ≥0) → ℝ => fun r : F₂ => v ⟨r.1, Finset.mem_union_right F₁ r.2⟩) ⁻¹' E₂,
      ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · exact hE₁.preimage (measurable_pi_lambda _ fun r => measurable_pi_apply _)
      · exact hE₂.preimage (measurable_pi_lambda _ fun r => measurable_pi_apply _)
    · ext g; simp
  have hgen : (inferInstance : MeasurableSpace (ℚ≥0 → ℝ)) = MeasurableSpace.generateFrom C_cyl := by
    apply le_antisymm
    · change (⨆ q : ℚ≥0, MeasurableSpace.comap (fun g : ℚ≥0 → ℝ => g q) inferInstance) ≤ _
      refine iSup_le fun q => ?_
      rintro s ⟨t, ht, rfl⟩
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{q}, (fun v : ({q} : Finset ℚ≥0) → ℝ => v ⟨q, Finset.mem_singleton_self q⟩) ⁻¹' t,
        ht.preimage (measurable_pi_apply _), ?_⟩
      rfl
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨F, E, hE, rfl⟩
      exact hE.preimage (measurable_pi_lambda _ fun r => measurable_pi_apply r.1)
  have huniv_mem : Set.univ ∈ C_cyl := ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩
  refine Measure.ext_of_generateFrom_of_iUnion C_cyl (fun (_ : ℕ) => Set.univ) hgen hpi_sys
    (Set.iUnion_const Set.univ) (fun _ => huniv_mem) (fun _ => measure_ne_top _ _) ?_
  rintro s ⟨F, E, hE, rfl⟩
  have hπF_meas : Measurable (fun g : ℚ≥0 → ℝ => fun r : F => g r.1) :=
    measurable_pi_lambda _ fun r => measurable_pi_apply r.1
  rw [← Measure.map_apply hπF_meas hE, ← Measure.map_apply hπF_meas hE, hfin_eq F]

/-! ## Section 5: Crossing Minimum Independence and Zero-Probability Bit Sequences -/

lemma hitRat_ge_self (g : ℚ≥0 → ℝ) (start : ℝ≥0∞) (lvl : ℝ) :
    start ≤ hitRat g start lvl := by
  unfold hitRat
  refine le_sInf ?_
  rintro _ ⟨r, rfl, hsr, _⟩
  exact hsr

lemma crossSigma_le_crossTau (g : ℚ≥0 → ℝ) (t₀ : ℝ≥0∞) (α β : ℝ) (k : ℕ) :
    crossSigma g t₀ α β k ≤ crossTau g t₀ α β k :=
  hitRat_ge_self g _ β

lemma crossTau_le_crossSigma_succ (g : ℚ≥0 → ℝ) (t₀ : ℝ≥0∞) (α β : ℝ) (k : ℕ) :
    crossTau g t₀ α β k ≤ crossSigma g t₀ α β (k + 1) :=
  hitRat_ge_self g _ α

lemma measurable_hitRat {X : Type*} [MeasurableSpace X]
    {g : X → ℚ≥0 → ℝ} {S : X → ℝ≥0∞} {lvl : X → ℝ}
    (hg : Measurable g) (hS : Measurable S) (hlvl : Measurable lvl) :
    Measurable (fun x => hitRat (g x) (S x) (lvl x)) := by
  apply measurable_of_Iio
  intro t
  have heq : (fun x => hitRat (g x) (S x) (lvl x)) ⁻¹' Set.Iio t =
      ⋃ r : {r : ℚ≥0 // ((r : ℝ≥0) : ℝ≥0∞) < t},
        ({x | S x ≤ ((r.1 : ℝ≥0) : ℝ≥0∞)} ∩
         ⋂ n : ℕ, ⋃ u : {u : ℚ≥0 // u ≤ r.1},
           ({x | S x ≤ ((u.1 : ℝ≥0) : ℝ≥0∞)} ∩ {x | |g x u.1 - lvl x| < 1 / (n + 1 : ℝ)})) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, hitRat, sInf_lt_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨r, rfl, hSr, happrox⟩, hrt⟩
      refine ⟨r, hrt, hSr, fun n => ?_⟩
      obtain ⟨u, hur, hSu, hgu⟩ := happrox n
      exact ⟨u, hur, hSu, hgu⟩
    · rintro ⟨r, hrt, hSr, happrox⟩
      refine ⟨((r : ℝ≥0) : ℝ≥0∞), ⟨r, rfl, hSr, fun n => ?_⟩, hrt⟩
      obtain ⟨u, hur, hSu, hgu⟩ := happrox n
      exact ⟨u, hur, hSu, hgu⟩
  rw [heq]
  refine MeasurableSet.iUnion fun r => MeasurableSet.inter (measurableSet_le hS measurable_const) ?_
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u => MeasurableSet.inter
    (measurableSet_le hS measurable_const) ?_
  have hm : Measurable (fun x => |g x u.1 - lvl x|) :=
    continuous_abs.measurable.comp (((measurable_pi_apply u.1).comp hg).sub hlvl)
  exact measurableSet_lt hm measurable_const

lemma measurable_crossSigma {X : Type*} [MeasurableSpace X]
    {g : X → ℚ≥0 → ℝ} {t₀ : X → ℝ≥0∞} {α β : X → ℝ}
    (hg : Measurable g) (ht₀ : Measurable t₀) (hα : Measurable α) (hβ : Measurable β) :
    ∀ k : ℕ, Measurable (fun x => crossSigma (g x) (t₀ x) (α x) (β x) k)
  | 0 => measurable_hitRat hg ht₀ hα
  | k + 1 =>
    measurable_hitRat hg
      (measurable_hitRat hg (measurable_crossSigma hg ht₀ hα hβ k) hβ) hα

lemma measurable_crossTau {X : Type*} [MeasurableSpace X]
    {g : X → ℚ≥0 → ℝ} {t₀ : X → ℝ≥0∞} {α β : X → ℝ}
    (hg : Measurable g) (ht₀ : Measurable t₀) (hα : Measurable α) (hβ : Measurable β) (k : ℕ) :
    Measurable (fun x => crossTau (g x) (t₀ x) (α x) (β x) k) :=
  measurable_hitRat hg (measurable_crossSigma hg ht₀ hα hβ k) hβ

lemma measurable_crossMin {X : Type*} [MeasurableSpace X]
    {g : X → ℚ≥0 → ℝ} {t₀ : X → ℝ≥0∞} {α β : X → ℝ}
    (hg : Measurable g) (ht₀ : Measurable t₀) (hα : Measurable α) (hβ : Measurable β) (k : ℕ) :
    Measurable (fun x => crossMin (g x) (t₀ x) (α x) (β x) k) := by
  unfold crossMin
  refine Measurable.iInf fun u => ?_
  have hcond : MeasurableSet {x | crossSigma (g x) (t₀ x) (α x) (β x) k ≤ ((u : ℝ≥0) : ℝ≥0∞) ∧
      ((u : ℝ≥0) : ℝ≥0∞) ≤ crossTau (g x) (t₀ x) (α x) (β x) k} :=
    (measurableSet_le (measurable_crossSigma hg ht₀ hα hβ k) measurable_const).inter
      (measurableSet_le measurable_const (measurable_crossTau hg ht₀ hα hβ k))
  exact Measurable.ite hcond
    (continuous_coe_real_ereal.measurable.comp ((measurable_pi_apply u).comp hg))
    measurable_const

-- Closure properties of IsStoppedSet
lemma isStoppedSet_univ {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞}
    (hS : IsRatStoppingTime B S) : IsStoppedSet B S Set.univ := by
  intro q; simpa using hS q

lemma isStoppedSet_empty {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞} :
    IsStoppedSet B S ∅ := by
  intro q; simp

lemma isStoppedSet_compl {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞}
    (hS : IsRatStoppingTime B S) {A : Set Ω} (hA : IsStoppedSet B S A) :
    IsStoppedSet B S Aᶜ := by
  intro q
  have h : Aᶜ ∩ {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)} =
      {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)} \ (A ∩ {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)}) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
  rw [h]
  exact (hS q).diff (hA q)

lemma isStoppedSet_inter {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞}
    {A₁ A₂ : Set Ω} (h1 : IsStoppedSet B S A₁) (h2 : IsStoppedSet B S A₂) :
    IsStoppedSet B S (A₁ ∩ A₂) := by
  intro q
  have h : (A₁ ∩ A₂) ∩ {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)} =
      (A₁ ∩ {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)}) ∩ (A₂ ∩ {ω | S ω < ((q : ℝ≥0) : ℝ≥0∞)}) := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [h]
  exact (h1 q).inter (h2 q)

lemma isStoppedSet_iUnion {Ω : Type} {ι : Type*} [Countable ι]
    {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞} {A : ι → Set Ω}
    (hA : ∀ i, IsStoppedSet B S (A i)) :
    IsStoppedSet B S (⋃ i, A i) := by
  intro q
  rw [Set.iUnion_inter]
  exact MeasurableSet.iUnion fun i => hA i q

lemma isStoppedSet_iInter {Ω : Type} {ι : Type*} [Countable ι]
    {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0∞} (hS : IsRatStoppingTime B S) {A : ι → Set Ω}
    (hA : ∀ i, IsStoppedSet B S (A i)) :
    IsStoppedSet B S (⋂ i, A i) := by
  have h : (⋂ i, A i) = (⋃ i, (A i)ᶜ)ᶜ := by rw [Set.compl_iUnion]; simp
  rw [h]
  exact isStoppedSet_compl hS (isStoppedSet_iUnion fun i => isStoppedSet_compl hS (hA i))

lemma isStoppedSet_mono_time {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {S₁ S₂ : Ω → ℝ≥0∞}
    (hle : ∀ ω, S₁ ω ≤ S₂ ω) (hS₂ : IsRatStoppingTime B S₂)
    {A : Set Ω} (hA : IsStoppedSet B S₁ A) :
    IsStoppedSet B S₂ A := by
  intro q
  have h : A ∩ {ω | S₂ ω < ((q : ℝ≥0) : ℝ≥0∞)} =
      (A ∩ {ω | S₁ ω < ((q : ℝ≥0) : ℝ≥0∞)}) ∩ {ω | S₂ ω < ((q : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, h2⟩ => ⟨⟨ha, lt_of_le_of_lt (hle ω) h2⟩, h2⟩, fun ⟨⟨ha, _⟩, h2⟩ => ⟨ha, h2⟩⟩
  rw [h]
  exact (hA q).inter (hS₂ q)

lemma isStoppedSet_crossMin_lt_real {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (α β : ℝ) (k : ℕ) (c : ℝ) :
    IsStoppedSet B (fun ω => crossSigma (fun r => B r ω) 0 α β (k + 1))
      {ω | crossMin (fun r => B r ω) 0 α β k < (c : EReal)} := by
  intro q
  let σ : ℕ → Ω → ℝ≥0∞ := fun m ω => crossSigma (fun r => B r ω) 0 α β m
  let τ : ℕ → Ω → ℝ≥0∞ := fun m ω => crossTau (fun r => B r ω) 0 α β m
  have hσ : ∀ m, IsRatStoppingTime B (σ m) := isRatStoppingTime_crossSigma B 0 α β
  have hτ : ∀ m, IsRatStoppingTime B (τ m) := isRatStoppingTime_crossTau B 0 α β
  have heq : {ω | crossMin (fun r => B r ω) 0 α β k < (c : EReal)} ∩ {ω | σ (k + 1) ω < ((q : ℝ≥0) : ℝ≥0∞)} =
      {ω | σ (k + 1) ω < ((q : ℝ≥0) : ℝ≥0∞)} ∩
      ⋃ u : {u : ℚ≥0 // u < q},
        ({ω | σ k ω ≤ ((u.1 : ℝ≥0) : ℝ≥0∞)} ∩ {ω | ((u.1 : ℝ≥0) : ℝ≥0∞) ≤ τ k ω} ∩ {ω | B u.1 ω < c}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, crossMin, iInf_lt_iff]
    constructor
    · rintro ⟨⟨u, hu⟩, hsq⟩
      refine ⟨hsq, u, ?_, ?_⟩
      · by_cases hcond : crossSigma (fun r => B r ω) 0 α β k ≤ (u : ℝ≥0∞) ∧
            (u : ℝ≥0∞) ≤ crossTau (fun r => B r ω) 0 α β k
        · have h2 : ((u : ℝ≥0) : ℝ≥0∞) ≤ τ k ω := by exact_mod_cast hcond.2
          have hle : ((u : ℝ≥0) : ℝ≥0∞) < ((q : ℝ≥0) : ℝ≥0∞) :=
            lt_of_le_of_lt (h2.trans (crossTau_le_crossSigma_succ _ _ _ _ k)) hsq
          exact NNRat.cast_lt.mp (ENNReal.coe_lt_coe.mp hle)
        · rw [if_neg hcond] at hu
          exact absurd hu (not_top_lt)
      · by_cases hcond : crossSigma (fun r => B r ω) 0 α β k ≤ (u : ℝ≥0∞) ∧
            (u : ℝ≥0∞) ≤ crossTau (fun r => B r ω) 0 α β k
        · rw [if_pos hcond] at hu
          exact ⟨⟨by exact_mod_cast hcond.1, by exact_mod_cast hcond.2⟩, EReal.coe_lt_coe_iff.mp hu⟩
        · rw [if_neg hcond] at hu
          exact absurd hu (not_top_lt)
    · rintro ⟨hsq, u, _, ⟨⟨h1, h2⟩, h3⟩⟩
      refine ⟨⟨u, ?_⟩, hsq⟩
      have hcond : crossSigma (fun r => B r ω) 0 α β k ≤ (u : ℝ≥0∞) ∧
          (u : ℝ≥0∞) ≤ crossTau (fun r => B r ω) 0 α β k :=
        ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [if_pos hcond]
      exact EReal.coe_lt_coe_iff.mpr h3
  rw [heq]
  refine (hσ (k + 1) q).inter (MeasurableSet.iUnion fun u => ?_)
  have h1 : MeasurableSet[ratFilt B q] {ω | σ k ω ≤ ((u.1 : ℝ≥0) : ℝ≥0∞)} :=
    isRatStoppingTime_le_mem (hσ k) u.2
  have h2 : MeasurableSet[ratFilt B q] {ω | ((u.1 : ℝ≥0) : ℝ≥0∞) ≤ τ k ω} := by
    have hc : {ω | ((u.1 : ℝ≥0) : ℝ≥0∞) ≤ τ k ω} = {ω | τ k ω < ((u.1 : ℝ≥0) : ℝ≥0∞)}ᶜ := by
      ext ω; simp
    rw [hc]
    exact (ratFilt_mono u.2.le _ (hτ k u.1)).compl
  have h3 : MeasurableSet[ratFilt B q] {ω | B u.1 ω < c} :=
    (measurable_ratFilt_eval u.2.le) measurableSet_Iio
  exact (h1.inter h2).inter h3

/-- For any measurable `E : Set EReal`, `{ω | crossMin B 0 α β k ω ∈ E}` is in `ℱ_{σ (k + 1)}`. -/
lemma isStoppedSet_crossMin_preimage {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (α β : ℝ) (k : ℕ)
    {E : Set EReal} (hE : MeasurableSet E) :
    IsStoppedSet B (fun ω => crossSigma (fun r => B r ω) 0 α β (k + 1))
      ((fun ω => crossMin (fun r => B r ω) 0 α β k) ⁻¹' E) := by
  let S : Ω → ℝ≥0∞ := fun ω => crossSigma (fun r => B r ω) 0 α β (k + 1)
  have hS : IsRatStoppingTime B S := isRatStoppingTime_crossSigma B 0 α β (k + 1)
  let mS : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => IsStoppedSet B S A
      measurableSet_empty := isStoppedSet_empty
      measurableSet_compl := fun _ h => isStoppedSet_compl hS h
      measurableSet_iUnion := fun _ h => isStoppedSet_iUnion h }
  have hm : @Measurable Ω EReal mS inferInstance (fun ω => crossMin (fun r => B r ω) 0 α β k) := by
    apply measurable_of_Iio
    intro x
    cases x with
    | bot =>
      have : (fun ω => crossMin (fun r => B r ω) 0 α β k) ⁻¹' Set.Iio ⊥ = ∅ := by ext ω; simp
      rw [this]; exact isStoppedSet_empty
    | top =>
      have htop : (fun ω => crossMin (fun r => B r ω) 0 α β k) ⁻¹' Set.Iio ⊤ =
          ⋃ n : ℕ, {ω | crossMin (fun r => B r ω) 0 α β k < ((n : ℝ) : EReal)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro h
          cases hX : crossMin (fun r => B r ω) 0 α β k with
          | top => rw [hX] at h; exact absurd h (lt_irrefl _)
          | bot => exact ⟨0, EReal.bot_lt_coe _⟩
          | coe r =>
            obtain ⟨n, hn⟩ := exists_nat_gt r
            exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
        · rintro ⟨n, hn⟩; exact hn.trans (EReal.coe_lt_top _)
      rw [htop]
      exact isStoppedSet_iUnion fun n => isStoppedSet_crossMin_lt_real B α β k n
    | coe r =>
      exact isStoppedSet_crossMin_lt_real B α β k r
  exact hm hE

/-- Order comparison `{X (k + 1) < X k}` is in `ℱ_{σ (k + 2)}`. -/
lemma isStoppedSet_crossMin_pair_lt {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (α β : ℝ) (k : ℕ) :
    IsStoppedSet B (fun ω => crossSigma (fun r => B r ω) 0 α β (k + 2))
      {ω | crossMin (fun r => B r ω) 0 α β (k + 1) < crossMin (fun r => B r ω) 0 α β k} := by
  let S : Ω → ℝ≥0∞ := fun ω => crossSigma (fun r => B r ω) 0 α β (k + 2)
  have hS : IsRatStoppingTime B S := isRatStoppingTime_crossSigma B 0 α β (k + 2)
  have hle : ∀ ω, crossSigma (fun r => B r ω) 0 α β (k + 1) ≤ S ω := fun ω =>
    (crossSigma_le_crossTau _ _ _ _ (k + 1)).trans (crossTau_le_crossSigma_succ _ _ _ _ (k + 1))
  have heq : {ω | crossMin (fun r => B r ω) 0 α β (k + 1) < crossMin (fun r => B r ω) 0 α β k} =
      ⋃ c : ℚ,
        ({ω | crossMin (fun r => B r ω) 0 α β (k + 1) < ((c : ℝ) : EReal)} ∩
         {ω | ((c : ℝ) : EReal) < crossMin (fun r => B r ω) 0 α β k}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hlt
      cases hx : crossMin (fun r => B r ω) 0 α β (k + 1) with
      | bot =>
        cases hy : crossMin (fun r => B r ω) 0 α β k with
        | bot => rw [hx, hy] at hlt; exact absurd hlt (lt_irrefl _)
        | coe y =>
          obtain ⟨c, hc⟩ := exists_rat_lt y
          exact ⟨c, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr hc⟩
        | top => exact ⟨0, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
      | coe x =>
        cases hy : crossMin (fun r => B r ω) 0 α β k with
        | bot => rw [hx, hy] at hlt; exact absurd hlt not_lt_bot
        | coe y =>
          rw [hx, hy] at hlt
          obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hlt)
          exact ⟨c, EReal.coe_lt_coe_iff.mpr hc1, EReal.coe_lt_coe_iff.mpr hc2⟩
        | top =>
          obtain ⟨c, hc⟩ := exists_rat_gt x
          exact ⟨c, EReal.coe_lt_coe_iff.mpr hc, EReal.coe_lt_top _⟩
      | top => rw [hx] at hlt; exact absurd hlt not_top_lt
    · rintro ⟨c, h1, h2⟩; exact h1.trans h2
  rw [heq]
  refine isStoppedSet_iUnion fun c => isStoppedSet_inter
    (isStoppedSet_crossMin_lt_real B α β (k + 1) (c : ℝ)) ?_
  exact isStoppedSet_mono_time hle hS
    (isStoppedSet_crossMin_preimage B α β k (E := Set.Ioi ((c : ℝ) : EReal)) measurableSet_Ioi)

/-- Deterministic shift of crossing times and minima under `(t ↦ b (s + t) - b s)` at `s = σ_k`. -/
lemma cross_post_shift_eq {b : ℝ≥0 → ℝ} (hb : PathGood b) {α β : ℝ} (hαβ : α < β) (k : ℕ) :
    let s := (crossSigma (fun q => b q) 0 α β k).toNNReal
    let b' : ℝ≥0 → ℝ := fun t => b (s + t) - b s
    (crossMin (fun q => b' q) 0 0 (β - α) 1 < crossMin (fun q => b' q) 0 0 (β - α) 0 ↔
     crossMin (fun q => b q) 0 α β (k + 1) < crossMin (fun q => b q) 0 α β k) ∧
    (α = 0 → crossMin (fun q => b' q) 0 0 β 0 = crossMin (fun q => b q) 0 0 β k) := by
  dsimp only
  obtain ⟨sk, tk, hsk_eq, htk_eq, _, hsk_tk, hbsk, hbtk, htk_least, _, _⟩ := cross_spec hb 0 hαβ k
  obtain ⟨sk1, tk1, hsk1_eq, htk1_eq, _, hsk1_tk1, hbsk1, hbtk1, htk1_least, _, hsk1_least⟩ :=
    cross_spec hb 0 hαβ (k + 1)
  simp only [ENNReal.coe_zero] at hsk_eq htk_eq hsk1_eq htk1_eq
  have hs_eq : (crossSigma (fun q => b q) 0 α β k).toNNReal = sk := by rw [hsk_eq, ENNReal.toNNReal_coe]
  rw [hs_eq]
  let b' : ℝ≥0 → ℝ := fun t => b (sk + t) - b sk
  have hb'_cont : Continuous b' := (hb.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have htk_le_sk1 : tk ≤ sk1 := by
    have h := (hsk1_least k rfl).1.1
    simpa [htk_eq] using h
  -- Express hitting times of b' starting from 0 in terms of sk, tk, sk1, tk1
  have hsig0' : crossSigma (fun q => b' q) 0 0 (β - α) 0 = (0 : ℝ≥0∞) := by
    obtain ⟨t0, ht0_eq, ht0_least⟩ := hitRat_continuous_eq hb'_cont 0 0 ⟨0, le_rfl, by simp [b']⟩
    have h0 : t0 = 0 := le_antisymm (ht0_least.2 ⟨le_rfl, by simp [b']⟩) zero_le
    simpa [crossSigma, h0] using ht0_eq
  have htau0' : crossTau (fun q => b' q) 0 0 (β - α) 0 = ((tk - sk : ℝ≥0) : ℝ≥0∞) := by
    have hhit : ∃ t : ℝ≥0, 0 ≤ t ∧ b' t = β - α :=
      ⟨tk - sk, zero_le, by simp [b', add_tsub_cancel_of_le hsk_tk.le, hbsk, hbtk]⟩
    obtain ⟨t0, ht0_eq, ht0_least⟩ := hitRat_continuous_eq hb'_cont 0 (β - α) hhit
    simp only [ENNReal.coe_zero] at ht0_eq
    have heq : t0 = tk - sk := by
      apply le_antisymm
      · exact ht0_least.2 ⟨zero_le, by simp [b', add_tsub_cancel_of_le hsk_tk.le, hbsk, hbtk]⟩
      · have hbt : b (sk + t0) = β := by have := ht0_least.1.2; dsimp [b'] at this; linarith
        have hle : tk ≤ sk + t0 := htk_least.2 ⟨le_self_add, hbt⟩
        exact tsub_le_iff_left.mpr hle
    change hitRat (fun q => b' q) (crossSigma (fun q => b' q) 0 0 (β - α) 0) (β - α) = _
    rw [hsig0', ht0_eq, heq]
  have hsig1' : crossSigma (fun q => b' q) 0 0 (β - α) 1 = ((sk1 - sk : ℝ≥0) : ℝ≥0∞) := by
    have hle_diff : tk - sk ≤ sk1 - sk := tsub_le_tsub_right htk_le_sk1 sk
    have hhit : ∃ t : ℝ≥0, tk - sk ≤ t ∧ b' t = 0 :=
      ⟨sk1 - sk, hle_diff, by simp [b', add_tsub_cancel_of_le (hsk_tk.le.trans htk_le_sk1), hbsk, hbsk1]⟩
    obtain ⟨t0, ht0_eq, ht0_least⟩ := hitRat_continuous_eq hb'_cont (tk - sk) 0 hhit
    have heq : t0 = sk1 - sk := by
      apply le_antisymm
      · exact ht0_least.2 ⟨hle_diff, by simp [b', add_tsub_cancel_of_le (hsk_tk.le.trans htk_le_sk1), hbsk, hbsk1]⟩
      · have hbt : b (sk + t0) = α := by have := ht0_least.1.2; dsimp [b'] at this; linarith
        have htk_le : tk ≤ sk + t0 := by
          have := add_le_add_right ht0_least.1.1 sk
          rwa [add_tsub_cancel_of_le hsk_tk.le] at this
        have hleast := hsk1_least k rfl
        simp only [ENNReal.coe_zero] at hleast
        rw [htk_eq, ENNReal.toNNReal_coe] at hleast
        exact tsub_le_iff_left.mpr (hleast.2 ⟨htk_le, hbt⟩)
    change hitRat (fun q => b' q) (crossTau (fun q => b' q) 0 0 (β - α) 0) 0 = _
    rw [htau0', ht0_eq, heq]
  have htau1' : crossTau (fun q => b' q) 0 0 (β - α) 1 = ((tk1 - sk : ℝ≥0) : ℝ≥0∞) := by
    have hsk_le_sk1 : sk ≤ sk1 := hsk_tk.le.trans htk_le_sk1
    have hle_diff : sk1 - sk ≤ tk1 - sk := tsub_le_tsub_right hsk1_tk1.le sk
    have hhit : ∃ t : ℝ≥0, sk1 - sk ≤ t ∧ b' t = β - α :=
      ⟨tk1 - sk, hle_diff, by simp [b', add_tsub_cancel_of_le (hsk_le_sk1.trans hsk1_tk1.le), hbsk, hbtk1]⟩
    obtain ⟨t0, ht0_eq, ht0_least⟩ := hitRat_continuous_eq hb'_cont (sk1 - sk) (β - α) hhit
    have heq : t0 = tk1 - sk := by
      apply le_antisymm
      · exact ht0_least.2 ⟨hle_diff, by simp [b', add_tsub_cancel_of_le (hsk_le_sk1.trans hsk1_tk1.le), hbsk, hbtk1]⟩
      · have hbt : b (sk + t0) = β := by have := ht0_least.1.2; dsimp [b'] at this; linarith
        have hsk1_le : sk1 ≤ sk + t0 := by
          have := add_le_add_right ht0_least.1.1 sk
          rwa [add_tsub_cancel_of_le hsk_le_sk1] at this
        exact tsub_le_iff_left.mpr (htk1_least.2 ⟨hsk1_le, hbt⟩)
    change hitRat (fun q => b' q) (crossSigma (fun q => b' q) 0 0 (β - α) 1) (β - α) = _
    rw [hsig1', ht0_eq, heq]
  -- Helper: compute ⨅ over ℚ≥0 of b' on [a - sk, c - sk] = ((sInf (b '' Icc a c) - α : ℝ) : EReal)
  have hmin_shift : ∀ (a c : ℝ≥0), sk ≤ a → a < c →
      (⨅ u : ℚ≥0, if ((a - sk : ℝ≥0) : ℝ≥0∞) ≤ ((u : ℝ≥0) : ℝ≥0∞) ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ ((c - sk : ℝ≥0) : ℝ≥0∞)
        then (b' u : EReal) else ⊤) = ((sInf (b '' Set.Icc a c) - α : ℝ) : EReal) := by
    intro a c hska hac
    have hlt_diff : a - sk < c - sk := by
      have h1 : (a : ℝ) - (sk : ℝ) < (c : ℝ) - (sk : ℝ) := by linarith [show (a : ℝ) < (c : ℝ) from hac]
      rw [← NNReal.coe_sub hska, ← NNReal.coe_sub (hska.trans hac.le)] at h1
      exact NNReal.coe_lt_coe.mp h1
    have hbdd : BddBelow (b '' Set.Icc a c) := (isCompact_Icc.image hb.1).bddBelow
    obtain ⟨x, hx_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hac.le⟩ hb.1.continuousOn
    have hinf_eq : sInf (b '' Set.Icc a c) = b x := by
      apply le_antisymm
      · exact csInf_le hbdd ⟨x, hx_mem, rfl⟩
      · apply le_csInf (Set.Nonempty.image b ⟨x, hx_mem⟩)
        rintro _ ⟨y, hy, rfl⟩; exact hx_min hy
    rw [hinf_eq]
    have hx'_mem : x - sk ∈ Set.Icc (a - sk) (c - sk) :=
      ⟨tsub_le_tsub_right hx_mem.1 sk, tsub_le_tsub_right hx_mem.2 sk⟩
    have hbx'_eq : b' (x - sk) = b x - α := by
      simp [b', add_tsub_cancel_of_le (hska.trans hx_mem.1), hbsk]
    apply le_antisymm
    · have hle_add : ∀ ε : ℝ, 0 < ε →
          (⨅ u : ℚ≥0, if ((a - sk : ℝ≥0) : ℝ≥0∞) ≤ ((u : ℝ≥0) : ℝ≥0∞) ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ ((c - sk : ℝ≥0) : ℝ≥0∞)
            then (b' u : EReal) else ⊤) ≤ ((b x - α + ε : ℝ) : EReal) := by
        intro ε hε
        have hnhds : {y : ℝ≥0 | b' y < b' (x - sk) + ε} ∈ 𝓝 (x - sk) :=
          (isOpen_Iio.preimage hb'_cont).mem_nhds (by show b' (x - sk) < b' (x - sk) + ε; linarith)
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        have hδnn : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.mpr hδ_pos
        have hex_u : ∃ u : ℚ≥0, a - sk ≤ (u : ℝ≥0) ∧ (u : ℝ≥0) ≤ c - sk ∧ b' u < b x - α + ε := by
          rcases eq_or_lt_of_le hx'_mem.1 with heq | hlt'
          · rw [← heq] at hball
            obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between (lt_min (lt_add_of_pos_right (a - sk) hδnn) hlt_diff)
            refine ⟨u, hu1.le, (hu2.trans_le (min_le_right _ _)).le, ?_⟩
            rw [← hbx'_eq, ← heq]
            apply hball
            rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
            have h1 : (u : ℝ≥0) < (a - sk) + δ.toNNReal := hu2.trans_le (min_le_left _ _)
            have h2 : (((a - sk) + δ.toNNReal : ℝ≥0) : ℝ) = ((a - sk : ℝ≥0) : ℝ) + δ := by
              simp [Real.coe_toNNReal δ hδ_pos.le]
            have h3 : ((u : ℝ≥0) : ℝ) < ((a - sk : ℝ≥0) : ℝ) + δ := by
              linarith [show ((u : ℝ≥0) : ℝ) < (((a - sk) + δ.toNNReal : ℝ≥0) : ℝ) from h1]
            have h4 : ((a - sk : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := hu1
            constructor <;> linarith
          · have hlo : max (a - sk) ((x - sk) - δ.toNNReal) < x - sk :=
              max_lt hlt' (tsub_lt_self (zero_le.trans_lt hlt') hδnn)
            obtain ⟨u, hu1, hu2⟩ := exists_nnrat_between hlo
            refine ⟨u, (le_max_left _ _).trans hu1.le, hu2.le.trans hx'_mem.2, ?_⟩
            rw [← hbx'_eq]
            apply hball
            rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
            have h1 : (x - sk) - δ.toNNReal < (u : ℝ≥0) := (le_max_right _ _).trans_lt hu1
            have h2 : ((x - sk : ℝ≥0) : ℝ) - δ ≤ (((x - sk) - δ.toNNReal : ℝ≥0) : ℝ) := by
              conv_rhs => rw [NNReal.coe_sub_def, Real.coe_toNNReal δ hδ_pos.le]
              exact le_max_left _ _
            have h3 : (((x - sk) - δ.toNNReal : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := h1
            have h4 : ((u : ℝ≥0) : ℝ) < ((x - sk : ℝ≥0) : ℝ) := hu2
            constructor <;> linarith
        obtain ⟨u, hu1, hu2, hbu⟩ := hex_u
        have hcond : ((a - sk : ℝ≥0) : ℝ≥0∞) ≤ ((u : ℝ≥0) : ℝ≥0∞) ∧ ((u : ℝ≥0) : ℝ≥0∞) ≤ ((c - sk : ℝ≥0) : ℝ≥0∞) :=
          ⟨ENNReal.coe_le_coe.mpr hu1, ENNReal.coe_le_coe.mpr hu2⟩
        calc (⨅ u : ℚ≥0, if ((a - sk : ℝ≥0) : ℝ≥0∞) ≤ ((u : ℝ≥0) : ℝ≥0∞) ∧
                ((u : ℝ≥0) : ℝ≥0∞) ≤ ((c - sk : ℝ≥0) : ℝ≥0∞) then (b' u : EReal) else ⊤)
            ≤ if ((a - sk : ℝ≥0) : ℝ≥0∞) ≤ ((u : ℝ≥0) : ℝ≥0∞) ∧
                ((u : ℝ≥0) : ℝ≥0∞) ≤ ((c - sk : ℝ≥0) : ℝ≥0∞) then (b' u : EReal) else ⊤ := iInf_le _ u
          _ = (b' u : EReal) := if_pos hcond
          _ ≤ ((b x - α + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hbu.le
      by_contra hgt
      have hlt := not_le.mp hgt
      generalize hval : (⨅ u : ℚ≥0, if ((a - sk : ℝ≥0) : ℝ≥0∞) ≤ ((u : ℝ≥0) : ℝ≥0∞) ∧
        ((u : ℝ≥0) : ℝ≥0∞) ≤ ((c - sk : ℝ≥0) : ℝ≥0∞) then (b' u : EReal) else ⊤) = val at hlt hle_add
      have hnt : val ≠ ⊤ := fun ht => (EReal.coe_lt_top (b x - α + 1)).not_ge (ht ▸ hle_add 1 zero_lt_one)
      have hnb : val ≠ ⊥ := fun hb => not_lt_bot (hb ▸ hlt)
      lift val to ℝ using ⟨hnt, hnb⟩
      have hlt' : b x - α < val := EReal.coe_lt_coe_iff.mp hlt
      have hhalf : val ≤ b x - α + (val - (b x - α)) / 2 :=
        EReal.coe_le_coe_iff.mp (hle_add ((val - (b x - α)) / 2) (by linarith))
      linarith
    · apply le_iInf
      intro u
      split_ifs with hcond
      · have hu1 : a ≤ sk + (u : ℝ≥0) := by
          have := add_le_add_right (ENNReal.coe_le_coe.mp hcond.1) sk
          rwa [add_tsub_cancel_of_le hska] at this
        have hu2 : sk + (u : ℝ≥0) ≤ c := by
          have := add_le_add_right (ENNReal.coe_le_coe.mp hcond.2) sk
          rwa [add_tsub_cancel_of_le (hska.trans hac.le)] at this
        have hmin_le : b x ≤ b (sk + (u : ℝ≥0)) := hx_min ⟨hu1, hu2⟩
        exact EReal.coe_le_coe_iff.mpr (by dsimp [b']; linarith)
      · exact le_top
  obtain ⟨sk', tk', hsk', htk', _, hmin0⟩ := crossMin_eq_sInf hb 0 hαβ k
  obtain ⟨sk1', tk1', hsk1', htk1', _, hmin1⟩ := crossMin_eq_sInf hb 0 hαβ (k + 1)
  simp only [ENNReal.coe_zero] at hsk' htk' hmin0 hsk1' htk1' hmin1
  have hsk_id : sk' = sk := ENNReal.coe_injective (hsk'.symm.trans hsk_eq)
  have htk_id : tk' = tk := ENNReal.coe_injective (htk'.symm.trans htk_eq)
  have hsk1_id : sk1' = sk1 := ENNReal.coe_injective (hsk1'.symm.trans hsk1_eq)
  have htk1_id : tk1' = tk1 := ENNReal.coe_injective (htk1'.symm.trans htk1_eq)
  rw [hsk_id, htk_id] at hmin0
  rw [hsk1_id, htk1_id] at hmin1
  have hm0' : crossMin (fun q => b' q) 0 0 (β - α) 0 = ((sInf (b '' Set.Icc sk tk) - α : ℝ) : EReal) := by
    unfold crossMin
    rw [hsig0', htau0']
    have h0 : ((sk - sk : ℝ≥0) : ℝ≥0∞) = (0 : ℝ≥0∞) := by simp
    rw [← h0]
    exact hmin_shift sk tk le_rfl hsk_tk
  have hm1' : crossMin (fun q => b' q) 0 0 (β - α) 1 = ((sInf (b '' Set.Icc sk1 tk1) - α : ℝ) : EReal) := by
    unfold crossMin
    rw [hsig1', htau1']
    exact hmin_shift sk1 tk1 (hsk_tk.le.trans htk_le_sk1) hsk1_tk1
  constructor
  · rw [hm0', hm1', hmin0, hmin1, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact sub_lt_sub_iff_right α
  · intro hα0
    subst hα0
    simp only [sub_zero] at hm0'
    rw [hm0', hmin0]

/-- Measurability of the shifted rational path at any measurable time `S : Ω → ℝ≥0∞`. -/
lemma measurable_postPath {Ω : Type} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t => B t ω)
    {S : Ω → ℝ≥0∞} (hSm : Measurable S) :
    Measurable (fun (ω : Ω) (r : ℚ≥0) => B ((S ω).toNNReal + (r : ℝ≥0)) ω - B ((S ω).toNNReal) ω) := by
  have hSnn : Measurable (fun ω => (S ω).toNNReal) := hSm.ennreal_toNNReal
  refine measurable_pi_lambda _ fun r => ?_
  let Sn : ℕ → Ω → ℝ≥0 := fun n ω =>
    ((Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hlim : ∀ ω, Tendsto (fun n => B (Sn n ω + (r : ℝ≥0)) ω - B (Sn n ω) ω) atTop
      (nhds (B ((S ω).toNNReal + (r : ℝ≥0)) ω - B ((S ω).toNNReal) ω)) := by
    intro ω
    have hSn_t : Tendsto (fun n => Sn n ω) atTop (nhds (S ω).toNNReal) := by
      rw [← NNReal.tendsto_coe, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
      rw [Real.norm_eq_abs, abs_le]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n)
      have hfl2 := Nat.lt_floor_add_one (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n)
      have hSn_coe : ((Sn n ω : ℝ≥0) : ℝ) =
          ((Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1) / (2 : ℝ) ^ n := by
        simp only [Sn]; push_cast; rfl
      rw [hSn_coe, one_div_pow]
      constructor
      · have : ((S ω).toNNReal : ℝ) <
            ((Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1) / (2 : ℝ) ^ n :=
          (lt_div_iff₀ h2pos).mpr hfl2
        linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ n by positivity]
      · have hfl' : (Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤
            ((S ω).toNNReal : ℝ) := (div_le_iff₀ h2pos).mpr hfl1
        rw [add_div]; linarith
    exact (((hBc ω).tendsto _).comp (hSn_t.add tendsto_const_nhds)).sub
      (((hBc ω).tendsto _).comp hSn_t)
  refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr hlim)
  let K : Ω → ℕ := fun ω => Nat.floor (((S ω).toNNReal : ℝ) * (2 : ℝ) ^ n)
  have hKm : Measurable K :=
    Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp hSnn).mul measurable_const)
  intro E hE
  have hpre : (fun ω => B (Sn n ω + (r : ℝ≥0)) ω - B (Sn n ω) ω) ⁻¹' E =
      ⋃ k : ℕ, (K ⁻¹' {k} ∩ (fun ω => B (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n + (r : ℝ≥0)) ω -
        B (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ⁻¹' E) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨K ω, rfl, h⟩
    · rintro ⟨k, hk, h⟩
      dsimp only [Sn, K] at hk ⊢
      rw [hk]
      exact h
  rw [hpre]
  exact MeasurableSet.iUnion fun k => (hKm (measurableSet_singleton k)).inter (((hBm _).sub (hBm _)) hE)

/-- For a standard Brownian motion `B` with `B 0 = 0` and any fixed `α < β`, `d₁ : ℕ`, and fixed
bit sequence `z : ℕ → Bool`, the probability that all crossing-minimum comparisons match `z` is `0`. -/
lemma measure_crossMin_bits_eq_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownian P B) (hB0 : ∀ ω, B 0 ω = 0)
    {α β : ℝ} (hαβ : α < β) (d₁ : ℕ) (z : ℕ → Bool) :
    P {ω | ∀ j : ℕ,
      decide (crossMin (fun q => B q ω) 0 α β (d₁ + 2 * j + 1) <
              crossMin (fun q => B q ω) 0 α β (d₁ + 2 * j)) = z j} = 0 := by
  let δ : ℝ := β - α
  have hδ : 0 < δ := sub_pos.mpr hαβ
  let basePath : Ω → (ℚ≥0 → ℝ) := fun ω r => B r ω
  have hbase_meas : Measurable basePath := measurable_pi_lambda _ fun r => hB.1 r
  have hgood_ae : ∀ᵐ ω ∂P, PathGood (fun t => B t ω) := by
    filter_upwards [ae_pathGood_and_interior hB] with ω hω; exact hω.1
  -- Step 1: Compute p₀ = P {Y₁ < Y₀} = 1 / 2 where Y_i = crossMin basePath 0 0 δ i
  let Y : ℕ → Ω → EReal := fun i ω => crossMin (basePath ω) 0 0 δ i
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    measurable_crossMin hbase_meas measurable_const measurable_const measurable_const i
  let S₁ : Ω → ℝ≥0∞ := fun ω => crossSigma (basePath ω) 0 0 δ 1
  have hS₁_st : IsRatStoppingTime B S₁ := isRatStoppingTime_crossSigma B 0 0 δ 1
  have hS₁_fin : ∀ᵐ ω ∂P, S₁ ω ≠ ⊤ := by
    filter_upwards [hgood_ae] with ω hω
    obtain ⟨s, _, hs, _⟩ := cross_spec hω 0 hδ 1
    simp only [ENNReal.coe_zero] at hs
    simp [S₁, basePath, hs]
  let postPath₁ : Ω → (ℚ≥0 → ℝ) := fun ω r => B ((S₁ ω).toNNReal + (r : ℝ≥0)) ω - B ((S₁ ω).toNNReal) ω
  have hS₁_m : Measurable S₁ := measurable_crossSigma hbase_meas measurable_const measurable_const measurable_const 1
  have hpost₁_m : Measurable postPath₁ := measurable_postPath hB.1 hB.2.2.1 hS₁_m
  have hY1_ae : ∀ᵐ ω ∂P, Y 1 ω = crossMin (postPath₁ ω) 0 0 δ 0 := by
    filter_upwards [hgood_ae] with ω hω
    exact ((cross_post_shift_eq hω hδ 1).2 rfl).symm
  have hY0_law_eq : P.map (Y 1) = P.map (Y 0) := by
    have hsm := strong_markov_rat hB hB0 hS₁_st hS₁_fin MeasurableSet.univ (isStoppedSet_univ hS₁_st)
    simp only [Measure.restrict_univ, measure_univ, one_smul] at hsm
    have hcm : Measurable (fun g : ℚ≥0 → ℝ => crossMin g 0 0 δ 0) :=
      measurable_crossMin measurable_id measurable_const measurable_const measurable_const 0
    have hmap_ae : P.map (Y 1) = P.map (fun ω => crossMin (postPath₁ ω) 0 0 δ 0) :=
      Measure.map_congr hY1_ae
    rw [hmap_ae]
    change P.map ((fun g : ℚ≥0 → ℝ => crossMin g 0 0 δ 0) ∘ postPath₁) =
      P.map ((fun g : ℚ≥0 → ℝ => crossMin g 0 0 δ 0) ∘ basePath)
    rw [← Measure.map_map hcm hpost₁_m, ← Measure.map_map hcm hbase_meas, hsm]
  have hY01_indep : IndepFun (Y 0) (Y 1) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro E₁ E₂ hE₁ hE₂
    have hA_meas : MeasurableSet (Y 0 ⁻¹' E₁) := (hYm 0) hE₁
    have hA_stop : IsStoppedSet B S₁ (Y 0 ⁻¹' E₁) := isStoppedSet_crossMin_preimage B 0 δ 0 hE₁
    have hsm := strong_markov_rat hB hB0 hS₁_st hS₁_fin hA_meas hA_stop
    let Φ : (ℚ≥0 → ℝ) → EReal := fun g => crossMin g 0 0 δ 0
    have hΦm : Measurable Φ := measurable_crossMin measurable_id measurable_const measurable_const measurable_const 0
    have hset_ae : (Y 0 ⁻¹' E₁ ∩ Y 1 ⁻¹' E₂ : Set Ω) =ᵐ[P] (Y 0 ⁻¹' E₁ ∩ (Φ ∘ postPath₁) ⁻¹' E₂ : Set Ω) := by
      filter_upwards [hY1_ae] with ω hω
      exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa [Φ, hω] using h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by simpa [Φ, hω] using h2⟩⟩
    rw [measure_congr hset_ae]
    have hcalc : P (Y 0 ⁻¹' E₁ ∩ (Φ ∘ postPath₁) ⁻¹' E₂) =
        ((P.restrict (Y 0 ⁻¹' E₁)).map postPath₁) (Φ ⁻¹' E₂) := by
      rw [Measure.map_apply hpost₁_m (hΦm hE₂), Measure.restrict_apply' hA_meas, Set.inter_comm]
      rfl
    rw [hcalc, hsm, Measure.smul_apply, smul_eq_mul, Measure.map_apply hbase_meas (hΦm hE₂)]
    have hE2_eq : P (basePath ⁻¹' (Φ ⁻¹' E₂)) = P (Y 1 ⁻¹' E₂) := by
      have : P (basePath ⁻¹' (Φ ⁻¹' E₂)) = (P.map (Y 0)) E₂ := by
        rw [Measure.map_apply (hYm 0) hE₂]; rfl
      rw [this, ← hY0_law_eq, Measure.map_apply (hYm 1) hE₂]
    rw [hE2_eq]
  -- Exchangeability: P {Y 1 < Y 0} = P {Y 0 < Y 1}
  have hsymm : P {ω | Y 1 ω < Y 0 ω} = P {ω | Y 0 ω < Y 1 ω} := by
    have hlt_m : MeasurableSet {p : EReal × EReal | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hlt_m' : MeasurableSet {p : EReal × EReal | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hmap : P.map (fun ω => (Y 0 ω, Y 1 ω)) = (P.map (Y 0)).prod (P.map (Y 0)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hYm 0).aemeasurable (hYm 1).aemeasurable).mp hY01_indep,
        hY0_law_eq]
    have hswap : ((P.map (Y 0)).prod (P.map (Y 0))).map Prod.swap = (P.map (Y 0)).prod (P.map (Y 0)) :=
      Measure.prod_swap
    calc P {ω | Y 1 ω < Y 0 ω}
        = (P.map (fun ω => (Y 0 ω, Y 1 ω))) {p : EReal × EReal | p.2 < p.1} := by
          rw [Measure.map_apply ((hYm 0).prodMk (hYm 1)) hlt_m]; rfl
      _ = ((P.map (Y 0)).prod (P.map (Y 0))) {p : EReal × EReal | p.2 < p.1} := by rw [hmap]
      _ = (((P.map (Y 0)).prod (P.map (Y 0))).map Prod.swap) {p : EReal × EReal | p.2 < p.1} := by rw [hswap]
      _ = ((P.map (Y 0)).prod (P.map (Y 0))) {p : EReal × EReal | p.1 < p.2} := by
          rw [Measure.map_apply measurable_swap hlt_m]; rfl
      _ = (P.map (fun ω => (Y 0 ω, Y 1 ω))) {p : EReal × EReal | p.1 < p.2} := by rw [hmap]
      _ = P {ω | Y 0 ω < Y 1 ω} := by
          rw [Measure.map_apply ((hYm 0).prodMk (hYm 1)) hlt_m']; rfl
  -- Distinctness: P {Y 0 = Y 1} = 0
  have hY0_neg : ∀ᵐ ω ∂P, Y 0 ω < (0 : EReal) := by
    filter_upwards [hgood_ae, ae_osc_right_zero_pos (isBrownian_neg hB)] with ω hω hosc
    obtain ⟨s0, t0, hs0, ht0, _, hs0t0, _, _, _, hs0_least, _⟩ := cross_spec hω 0 hδ 0
    have hs0_zero : s0 = 0 := le_antisymm ((hs0_least rfl).2 ⟨le_rfl, hB0 ω⟩) zero_le
    rw [hs0_zero] at hs0t0
    obtain ⟨t, _, ht_lt, hneg⟩ := hosc t0 hs0t0
    have hBt_neg : B t ω < 0 := by simp [hB0 ω] at hneg; exact hneg
    obtain ⟨s0', t0', hs0', ht0', _, hmin0⟩ := crossMin_eq_sInf hω 0 hδ 0
    simp only [ENNReal.coe_zero] at hs0 ht0 hs0' ht0' hmin0
    have hs0'_eq : s0' = 0 := by
      have : (s0' : ℝ≥0∞) = (s0 : ℝ≥0∞) := hs0'.symm.trans hs0
      rw [hs0_zero] at this; exact ENNReal.coe_injective this
    have ht0'_eq : t0' = t0 := ENNReal.coe_injective (ht0'.symm.trans ht0)
    rw [hs0'_eq, ht0'_eq] at hmin0
    change crossMin (fun q => B q ω) 0 0 δ 0 < (0 : EReal)
    rw [hmin0, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    have hmem : B t ω ∈ (fun x => B x ω) '' Set.Icc (0 : ℝ≥0) t0 := ⟨t, ⟨zero_le, ht_lt.le⟩, rfl⟩
    exact lt_of_le_of_lt (csInf_le (isCompact_Icc.image (hB.2.2.1 ω)).bddBelow hmem) hBt_neg
  have hY1_neg : ∀ᵐ ω ∂P, Y 1 ω < (0 : EReal) := by
    rw [ae_iff]
    have hpre : {ω | ¬ Y 1 ω < (0 : EReal)} = Y 1 ⁻¹' (Set.Iio (0 : EReal))ᶜ := rfl
    have hpre0 : {ω | ¬ Y 0 ω < (0 : EReal)} = Y 0 ⁻¹' (Set.Iio (0 : EReal))ᶜ := rfl
    rw [hpre, ← Measure.map_apply (hYm 1) measurableSet_Iio.compl, hY0_law_eq,
      Measure.map_apply (hYm 0) measurableSet_Iio.compl, ← hpre0, ← ae_iff]
    exact hY0_neg
  have hY_ne : P {ω | Y 0 ω = Y 1 ω} = 0 := by
    have hneg_set : {ω | Y 0 ω = Y 1 ω} = {ω | ¬ Y 0 ω ≠ Y 1 ω} := by ext ω; simp
    rw [hneg_set, ← ae_iff]
    filter_upwards [hgood_ae, hY0_neg, hY1_neg] with ω hω h0neg h1neg
    obtain ⟨s0, t0, hs0, ht0, _, hs0t0, hbs0, hbt0, _, _, _⟩ := cross_spec hω 0 hδ 0
    obtain ⟨s1, t1, hs1, ht1, _, hs1t1, hbs1, hbt1, _, _, hs1_least⟩ := cross_spec hω 0 hδ 1
    obtain ⟨s0', t0', hs0', ht0', _, hmin0⟩ := crossMin_eq_sInf hω 0 hδ 0
    obtain ⟨s1', t1', hs1', ht1', _, hmin1⟩ := crossMin_eq_sInf hω 0 hδ 1
    simp only [ENNReal.coe_zero] at hs0 ht0 hs1 ht1 hs0' ht0' hmin0 hs1' ht1' hmin1
    have hs0_id : s0' = s0 := ENNReal.coe_injective (hs0'.symm.trans hs0)
    have ht0_id : t0' = t0 := ENNReal.coe_injective (ht0'.symm.trans ht0)
    have hs1_id : s1' = s1 := ENNReal.coe_injective (hs1'.symm.trans hs1)
    have ht1_id : t1' = t1 := ENNReal.coe_injective (ht1'.symm.trans ht1)
    rw [hs0_id, ht0_id] at hmin0
    rw [hs1_id, ht1_id] at hmin1
    have ht0_lt_s1 : t0 < s1 := by
      have hle : t0 ≤ s1 := by
        have := (hs1_least 0 rfl).1.1
        simpa [ht0] using this
      exact lt_of_le_of_ne hle (fun h => hδ.ne' (hbt0.symm.trans (h ▸ hbs1)))
    -- Attain interior minimizers x₀ ∈ (s0, t0) and x₁ ∈ (s1, t1)
    obtain ⟨x0, hx0_mem, hx0_min⟩ := isCompact_Icc.exists_isMinOn ⟨s0, le_rfl, hs0t0.le⟩ hω.1.continuousOn
    obtain ⟨x1, hx1_mem, hx1_min⟩ := isCompact_Icc.exists_isMinOn ⟨s1, le_rfl, hs1t1.le⟩ hω.1.continuousOn
    have hinf0_eq : sInf ((fun t => B t ω) '' Set.Icc s0 t0) = B x0 ω := by
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image hω.1).bddBelow ⟨x0, hx0_mem, rfl⟩
      · apply le_csInf (Set.Nonempty.image (fun t => B t ω) ⟨x0, hx0_mem⟩)
        rintro _ ⟨y, hy, rfl⟩; exact hx0_min hy
    have hinf1_eq : sInf ((fun t => B t ω) '' Set.Icc s1 t1) = B x1 ω := by
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image hω.1).bddBelow ⟨x1, hx1_mem, rfl⟩
      · apply le_csInf (Set.Nonempty.image (fun t => B t ω) ⟨x1, hx1_mem⟩)
        rintro _ ⟨y, hy, rfl⟩; exact hx1_min hy
    have hbx0_neg : B x0 ω < 0 := by
      have : crossMin (basePath ω) 0 0 δ 0 < (0 : EReal) := h0neg
      rw [show crossMin (basePath ω) 0 0 δ 0 = ((B x0 ω : ℝ) : EReal) by rw [hmin0, hinf0_eq]] at this
      exact EReal.coe_lt_coe_iff.mp this
    have hbx1_neg : B x1 ω < 0 := by
      have : crossMin (basePath ω) 0 0 δ 1 < (0 : EReal) := h1neg
      rw [show crossMin (basePath ω) 0 0 δ 1 = ((B x1 ω : ℝ) : EReal) by rw [hmin1, hinf1_eq]] at this
      exact EReal.coe_lt_coe_iff.mp this
    have hx0_gt : s0 < x0 := lt_of_le_of_ne hx0_mem.1 (fun h => hbx0_neg.ne (by rw [← h, hbs0]))
    have hx0_lt : x0 < t0 := lt_of_le_of_ne hx0_mem.2 (fun h => (hbx0_neg.trans hδ).ne (by rw [h, hbt0]))
    have hx1_gt : s1 < x1 := lt_of_le_of_ne hx1_mem.1 (fun h => hbx1_neg.ne (by rw [← h, hbs1]))
    have hx1_lt : x1 < t1 := lt_of_le_of_ne hx1_mem.2 (fun h => (hbx1_neg.trans hδ).ne (by rw [h, hbt1]))
    obtain ⟨p0, hp0_1, hp0_2⟩ := exists_nnrat_between hx0_gt
    obtain ⟨q0, hq0_1, hq0_2⟩ := exists_nnrat_between hx0_lt
    obtain ⟨p1, hp1_1, hp1_2⟩ := exists_nnrat_between hx1_gt
    obtain ⟨q1, hq1_1, hq1_2⟩ := exists_nnrat_between hx1_lt
    have hpm0 : pathMin (fun t => B t ω) p0 q0 = B x0 ω := by
      unfold pathMin
      have hx0_in : x0 ∈ Set.Icc (p0 : ℝ≥0) (q0 : ℝ≥0) := ⟨hp0_2.le, hq0_1.le⟩
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image hω.1).bddBelow ⟨x0, hx0_in, rfl⟩
      · apply le_csInf (Set.Nonempty.image (fun t => B t ω) ⟨x0, hx0_in⟩)
        rintro _ ⟨y, hy, rfl⟩
        exact hx0_min ⟨hp0_1.le.trans hy.1, hy.2.trans hq0_2.le⟩
    have hpm1 : pathMin (fun t => B t ω) p1 q1 = B x1 ω := by
      unfold pathMin
      have hx1_in : x1 ∈ Set.Icc (p1 : ℝ≥0) (q1 : ℝ≥0) := ⟨hp1_2.le, hq1_1.le⟩
      apply le_antisymm
      · exact csInf_le (isCompact_Icc.image hω.1).bddBelow ⟨x1, hx1_in, rfl⟩
      · apply le_csInf (Set.Nonempty.image (fun t => B t ω) ⟨x1, hx1_in⟩)
        rintro _ ⟨y, hy, rfl⟩
        exact hx1_min ⟨hp1_1.le.trans hy.1, hy.2.trans hq1_2.le⟩
    have hne_pm : pathMin (fun t => B t ω) p0 q0 ≠ pathMin (fun t => B t ω) p1 q1 :=
      (hω.2.2.1 p0 q0 p1 q1 (NNRat.cast_lt.mp (hp0_2.trans hq0_1))
        (NNRat.cast_lt.mp (hq0_2.trans (ht0_lt_s1.trans hp1_1)))
        (NNRat.cast_lt.mp (hp1_2.trans hq1_1))).2.1
    intro heq
    apply hne_pm
    rw [hpm0, hpm1]
    have heq' : ((B x0 ω : ℝ) : EReal) = ((B x1 ω : ℝ) : EReal) := by
      have : crossMin (basePath ω) 0 0 δ 0 = crossMin (basePath ω) 0 0 δ 1 := heq
      rwa [show crossMin (basePath ω) 0 0 δ 0 = ((B x0 ω : ℝ) : EReal) by rw [hmin0, hinf0_eq],
           show crossMin (basePath ω) 0 0 δ 1 = ((B x1 ω : ℝ) : EReal) by rw [hmin1, hinf1_eq]] at this
    exact EReal.coe_eq_coe_iff.mp heq'
  -- Hence P {Y 1 < Y 0} = 1 / 2
  have hp0_half : P {ω | Y 1 ω < Y 0 ω} = 1 / 2 := by
    have hunion : {ω | Y 1 ω < Y 0 ω} ∪ {ω | Y 0 ω = Y 1 ω} ∪ {ω | Y 0 ω < Y 1 ω} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases lt_trichotomy (Y 1 ω) (Y 0 ω) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h
    have hd1 : Disjoint {ω | Y 1 ω < Y 0 ω} {ω | Y 0 ω = Y 1 ω} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact h1.ne' h2
    have hd2 : Disjoint ({ω | Y 1 ω < Y 0 ω} ∪ {ω | Y 0 ω = Y 1 ω}) {ω | Y 0 ω < Y 1 ω} := by
      rw [Set.disjoint_left]; intro ω h1 h2
      simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with h | h
      · exact lt_asymm h h2
      · exact h2.ne h
    have hm_eq : MeasurableSet {ω | Y 0 ω = Y 1 ω} := measurableSet_eq_fun (hYm 0) (hYm 1)
    have hm_lt : MeasurableSet {ω | Y 0 ω < Y 1 ω} := measurableSet_lt (hYm 0) (hYm 1)
    have htot : P Set.univ = 1 := measure_univ
    rw [← hunion, measure_union hd2 hm_lt, measure_union hd1 hm_eq, hY_ne, add_zero, hsymm] at htot
    have h2 : 2 * P {ω | Y 0 ω < Y 1 ω} = 1 := by rw [two_mul]; exact htot
    have h12 : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [hsymm]
    exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
      (h2.trans h12.symm)
  -- Step 2: For any k and A ∈ ℱ_{σ k}, P (A ∩ {bit_k = b}) = (1 / 2) * P A
  let X : ℕ → Ω → EReal := fun i ω => crossMin (basePath ω) 0 α β i
  let σ : ℕ → Ω → ℝ≥0∞ := fun i ω => crossSigma (basePath ω) 0 α β i
  have hXm : ∀ i, Measurable (X i) := fun i =>
    measurable_crossMin hbase_meas measurable_const measurable_const measurable_const i
  have hstep : ∀ (k : ℕ) (b : Bool) (A : Set Ω), MeasurableSet A → IsStoppedSet B (σ k) A →
      P (A ∩ {ω | decide (X (k + 1) ω < X k ω) = b}) = (1 / 2 : ℝ≥0∞) * P A := by
    intro k b A hAm hAstop
    have hSk_st : IsRatStoppingTime B (σ k) := isRatStoppingTime_crossSigma B 0 α β k
    have hSk_fin : ∀ᵐ ω ∂P, σ k ω ≠ ⊤ := by
      filter_upwards [hgood_ae] with ω hω
      obtain ⟨s, _, hs, _⟩ := cross_spec hω 0 hαβ k
      simp only [ENNReal.coe_zero] at hs
      simp [σ, basePath, hs]
    have hsm := strong_markov_rat hB hB0 hSk_st hSk_fin hAm hAstop
    let postPath : Ω → (ℚ≥0 → ℝ) := fun ω r => B ((σ k ω).toNNReal + (r : ℝ≥0)) ω - B ((σ k ω).toNNReal) ω
    let E_b : Set (ℚ≥0 → ℝ) :=
      {g | decide (crossMin g 0 0 δ 1 < crossMin g 0 0 δ 0) = b}
    have hEb_meas : MeasurableSet E_b := by
      have hm1 : Measurable (fun g : ℚ≥0 → ℝ => crossMin g 0 0 δ 1) :=
        measurable_crossMin measurable_id measurable_const measurable_const measurable_const 1
      have hm0 : Measurable (fun g : ℚ≥0 → ℝ => crossMin g 0 0 δ 0) :=
        measurable_crossMin measurable_id measurable_const measurable_const measurable_const 0
      cases b
      · have : E_b = {g | crossMin g 0 0 δ 1 < crossMin g 0 0 δ 0}ᶜ := by ext g; simp [E_b]
        rw [this]; exact (measurableSet_lt hm1 hm0).compl
      · have : E_b = {g | crossMin g 0 0 δ 1 < crossMin g 0 0 δ 0} := by ext g; simp [E_b]
        rw [this]; exact measurableSet_lt hm1 hm0
    have hset_ae : (A ∩ {ω | decide (X (k + 1) ω < X k ω) = b} : Set Ω) =ᵐ[P]
        (A ∩ postPath ⁻¹' E_b : Set Ω) := by
      filter_upwards [hgood_ae] with ω hω
      have hiff := (cross_post_shift_eq hω hαβ k).1
      exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa [E_b, postPath, δ, X, σ, basePath, decide_eq_decide.mpr hiff] using h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by simpa [E_b, postPath, δ, X, σ, basePath, decide_eq_decide.mpr hiff] using h2⟩⟩
    rw [measure_congr hset_ae]
    have hpost_m : Measurable postPath :=
      measurable_postPath hB.1 hB.2.2.1
        (measurable_crossSigma hbase_meas measurable_const measurable_const measurable_const k)
    have hcalc : P (A ∩ postPath ⁻¹' E_b) = ((P.restrict A).map postPath) E_b := by
      rw [Measure.map_apply hpost_m hEb_meas, Measure.restrict_apply' hAm, Set.inter_comm]
    rw [hcalc, hsm, Measure.smul_apply, smul_eq_mul, Measure.map_apply hbase_meas hEb_meas, mul_comm]
    congr 1
    cases b
    · have hc : basePath ⁻¹' E_b = {ω | Y 1 ω < Y 0 ω}ᶜ := by ext ω; simp [E_b, Y]
      rw [hc, measure_compl (measurableSet_lt (hYm 1) (hYm 0)) (measure_ne_top P _), measure_univ, hp0_half]
      apply ENNReal.sub_eq_of_eq_add (by simp)
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    · have ht : basePath ⁻¹' E_b = {ω | Y 1 ω < Y 0 ω} := by ext ω; simp [E_b, Y]
      rw [ht]; exact hp0_half
  -- Step 3: Induct on prefix length M to get P (prefix M) = (1 / 2) ^ M → 0
  let pref : ℕ → Set Ω := fun M =>
    ⋂ j : Fin M, {ω | decide (X (d₁ + 2 * j.1 + 1) ω < X (d₁ + 2 * j.1) ω) = z j.1}
  have hpref_props : ∀ M : ℕ, MeasurableSet (pref M) ∧ IsStoppedSet B (σ (d₁ + 2 * M)) (pref M) ∧
      P (pref M) = (1 / 2 : ℝ≥0∞) ^ M := by
    intro M
    induction M with
    | zero =>
      have hemp : pref 0 = Set.univ := by ext ω; simp [pref]
      rw [hemp]
      exact ⟨MeasurableSet.univ, isStoppedSet_univ (isRatStoppingTime_crossSigma B 0 α β _), by simp⟩
    | succ M ih =>
      rcases ih with ⟨hmM, hstM, hpM⟩
      have hsplit : pref (M + 1) =
          pref M ∩ {ω | decide (X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω) = z M} := by
        ext ω
        simp only [pref, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩, h ⟨M, Nat.lt_succ_self M⟩⟩
        · rintro ⟨h1, h2⟩ ⟨j, hj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact h1 ⟨j, hlt⟩
          · exact h2
      have hbit_meas : MeasurableSet {ω | decide (X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω) = z M} := by
        cases hzm : z M
        · have : {ω | decide (X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω) = false} =
              {ω | X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω}ᶜ := by ext ω; simp
          rw [this]; exact (measurableSet_lt (hXm _) (hXm _)).compl
        · have : {ω | decide (X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω) = true} =
              {ω | X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω} := by ext ω; simp
          rw [this]; exact measurableSet_lt (hXm _) (hXm _)
      have hbit_stop : IsStoppedSet B (σ (d₁ + 2 * (M + 1)))
          {ω | decide (X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω) = z M} := by
        have hidx : d₁ + 2 * (M + 1) = d₁ + 2 * M + 2 := by omega
        rw [hidx]
        have hpair := isStoppedSet_crossMin_pair_lt B α β (d₁ + 2 * M)
        cases z M
        · have : {ω | decide (X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω) = false} =
              {ω | X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω}ᶜ := by ext ω; simp
          rw [this]
          exact isStoppedSet_compl (isRatStoppingTime_crossSigma B 0 α β _) hpair
        · have : {ω | decide (X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω) = true} =
              {ω | X (d₁ + 2 * M + 1) ω < X (d₁ + 2 * M) ω} := by ext ω; simp
          rw [this]; exact hpair
      have hle_sig : ∀ ω, σ (d₁ + 2 * M) ω ≤ σ (d₁ + 2 * (M + 1)) ω := by
        intro ω
        have hidx : d₁ + 2 * (M + 1) = d₁ + 2 * M + 2 := by omega
        rw [hidx]
        exact ((crossSigma_le_crossTau _ _ _ _ _).trans (crossTau_le_crossSigma_succ _ _ _ _ _)).trans
          ((crossSigma_le_crossTau _ _ _ _ _).trans (crossTau_le_crossSigma_succ _ _ _ _ _))
      rw [hsplit]
      refine ⟨hmM.inter hbit_meas,
        isStoppedSet_inter (isStoppedSet_mono_time hle_sig (isRatStoppingTime_crossSigma B 0 α β _) hstM) hbit_stop, ?_⟩
      rw [hstep (d₁ + 2 * M) (z M) (pref M) hmM hstM, hpM, pow_succ']
  have hle_pow : ∀ M : ℕ,
      P {ω | ∀ j : ℕ, decide (X (d₁ + 2 * j + 1) ω < X (d₁ + 2 * j) ω) = z j} ≤ (1 / 2 : ℝ≥0∞) ^ M := by
    intro M
    rw [← (hpref_props M).2.2]
    exact measure_mono fun ω hω => Set.mem_iInter.mpr fun j => hω j.1
  have hlt1 : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact le_antisymm
    (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) (Eventually.of_forall hle_pow))
    zero_le

/-! ## Section 6: Product Measure Fubini and Main Theorem -/

/-- Shifting time by `3` and subtracting `W 3` preserves crossing-minimum comparisons. -/
lemma crossMin_shift3_lt_iff {b : ℝ≥0 → ℝ} (hb : PathGood b) {α β : ℝ} (hαβ : α < β) (i j : ℕ) :
    let b' : ℝ≥0 → ℝ := fun t => b (3 + t) - b 3
    (crossMin (fun q => b q) (3 : ℝ≥0∞) α β i < crossMin (fun q => b q) (3 : ℝ≥0∞) α β j ↔
     crossMin (fun q => b' q) 0 (α - b 3) (β - b 3) i <
       crossMin (fun q => b' q) 0 (α - b 3) (β - b 3) j) := by
  dsimp only
  let b' : ℝ≥0 → ℝ := fun t => b (3 + t) - b 3
  have hb'_cont : Continuous b' := (hb.1.comp (continuous_const.add continuous_id)).sub continuous_const
  -- Show crossSigma b' 0 (α - b 3) (β - b 3) k = crossSigma b 3 α β k - 3 (and same for crossTau)
  have hhit_shift : ∀ (s : ℝ≥0) (lvl : ℝ),
      hitRat (fun q => b' q) (s : ℝ≥0∞) (lvl - b 3) =
      (((hitRat (fun q => b q) ((3 + s : ℝ≥0) : ℝ≥0∞) lvl).toNNReal - 3 : ℝ≥0) : ℝ≥0∞) := by
    intro s lvl
    obtain ⟨t, ht_eq, ht_least⟩ := hitRat_continuous_eq hb.1 (3 + s) lvl (pathGood_hits_after hb (3 + s) lvl)
    have hhit' : ∃ u : ℝ≥0, s ≤ u ∧ b' u = lvl - b 3 :=
      ⟨t - 3, le_tsub_of_add_le_left ht_least.1.1, by simp [b', add_tsub_cancel_of_le (le_self_add.trans ht_least.1.1), ht_least.1.2]⟩
    obtain ⟨u, hu_eq, hu_least⟩ := hitRat_continuous_eq hb'_cont s (lvl - b 3) hhit'
    rw [ht_eq, ENNReal.toNNReal_coe, hu_eq]
    congr 1
    apply le_antisymm
    · exact hu_least.2 ⟨le_tsub_of_add_le_left ht_least.1.1,
        by simp [b', add_tsub_cancel_of_le (le_self_add.trans ht_least.1.1), ht_least.1.2]⟩
    · have hbt : b (3 + u) = lvl := by have := hu_least.1.2; dsimp [b'] at this; linarith
      have hle : t ≤ 3 + u := ht_least.2 ⟨add_le_add_right hu_least.1.1 3, hbt⟩
      exact tsub_le_iff_left.mpr hle
  have hcross_eq : ∀ k : ℕ, ∃ s t : ℝ≥0,
      crossSigma (fun q => b q) (3 : ℝ≥0∞) α β k = ((3 + s : ℝ≥0) : ℝ≥0∞) ∧
      crossTau (fun q => b q) (3 : ℝ≥0∞) α β k = ((3 + t : ℝ≥0) : ℝ≥0∞) ∧
      crossSigma (fun q => b' q) 0 (α - b 3) (β - b 3) k = (s : ℝ≥0∞) ∧
      crossTau (fun q => b' q) 0 (α - b 3) (β - b 3) k = (t : ℝ≥0∞) ∧
      s < t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨s, t, hs, ht, h3s, hst, _, _, _, _, _⟩ := cross_spec hb 3 hαβ 0
      have hs' : crossSigma (fun q => b' q) 0 (α - b 3) (β - b 3) 0 = ((s - 3 : ℝ≥0) : ℝ≥0∞) := by
        have h := hhit_shift 0 α
        simp only [add_zero, ENNReal.coe_zero, ENNReal.coe_ofNat] at h
        change hitRat (fun q => b' q) 0 (α - b 3) = _
        rw [h]
        have hs0 : hitRat (fun q => b q) 3 α = (s : ℝ≥0∞) := by simpa [crossSigma] using hs
        rw [hs0, ENNReal.toNNReal_coe]
      have ht' : crossTau (fun q => b' q) 0 (α - b 3) (β - b 3) 0 = ((t - 3 : ℝ≥0) : ℝ≥0∞) := by
        change hitRat (fun q => b' q) (crossSigma (fun q => b' q) 0 (α - b 3) (β - b 3) 0) (β - b 3) = _
        rw [hs', hhit_shift (s - 3) β, add_tsub_cancel_of_le h3s]
        have ht0 : hitRat (fun q => b q) (s : ℝ≥0∞) β = (t : ℝ≥0∞) := by
          have : crossTau (fun q => b q) (3 : ℝ≥0∞) α β 0 = (t : ℝ≥0∞) := by simpa using ht
          unfold crossTau at this; rwa [show crossSigma (fun q => b q) 3 α β 0 = (s : ℝ≥0∞) by simpa using hs] at this
        rw [ht0, ENNReal.toNNReal_coe]
      have hst' : s - 3 < t - 3 := by
        have h1 : (s : ℝ) - ((3 : ℝ≥0) : ℝ) < (t : ℝ) - ((3 : ℝ≥0) : ℝ) := by
          linarith [show (s : ℝ) < (t : ℝ) from hst]
        rw [← NNReal.coe_sub h3s, ← NNReal.coe_sub (h3s.trans hst.le)] at h1
        exact NNReal.coe_lt_coe.mp h1
      refine ⟨s - 3, t - 3, ?_, ?_, hs', ht', hst'⟩
      · rw [add_tsub_cancel_of_le h3s]; simpa using hs
      · rw [add_tsub_cancel_of_le (h3s.trans hst.le)]; simpa using ht
    | succ m ih =>
      obtain ⟨sm, tm, _, htm, _, htm', _⟩ := ih
      obtain ⟨s, t, hs, ht, h3s, hst, _, _, _, _, _⟩ := cross_spec hb 3 hαβ (m + 1)
      have hs' : crossSigma (fun q => b' q) 0 (α - b 3) (β - b 3) (m + 1) = ((s - 3 : ℝ≥0) : ℝ≥0∞) := by
        change hitRat (fun q => b' q) (crossTau (fun q => b' q) 0 (α - b 3) (β - b 3) m) (α - b 3) = _
        rw [htm', hhit_shift tm α]
        have hs1 : hitRat (fun q => b q) ((3 + tm : ℝ≥0) : ℝ≥0∞) α = (s : ℝ≥0∞) := by
          have : crossSigma (fun q => b q) 3 α β (m + 1) = (s : ℝ≥0∞) := by simpa using hs
          change hitRat (fun q => b q) (crossTau (fun q => b q) 3 α β m) α = (s : ℝ≥0∞) at this
          rwa [htm] at this
        rw [hs1, ENNReal.toNNReal_coe]
      have ht' : crossTau (fun q => b' q) 0 (α - b 3) (β - b 3) (m + 1) = ((t - 3 : ℝ≥0) : ℝ≥0∞) := by
        change hitRat (fun q => b' q) (crossSigma (fun q => b' q) 0 (α - b 3) (β - b 3) (m + 1)) (β - b 3) = _
        rw [hs', hhit_shift (s - 3) β, add_tsub_cancel_of_le h3s]
        have ht1 : hitRat (fun q => b q) (s : ℝ≥0∞) β = (t : ℝ≥0∞) := by
          have : crossTau (fun q => b q) 3 α β (m + 1) = (t : ℝ≥0∞) := by simpa using ht
          unfold crossTau at this
          rwa [show crossSigma (fun q => b q) 3 α β (m + 1) = (s : ℝ≥0∞) by simpa using hs] at this
        rw [ht1, ENNReal.toNNReal_coe]
      have hst' : s - 3 < t - 3 := by
        have h1 : (s : ℝ) - ((3 : ℝ≥0) : ℝ) < (t : ℝ) - ((3 : ℝ≥0) : ℝ) := by
          linarith [show (s : ℝ) < (t : ℝ) from hst]
        rw [← NNReal.coe_sub h3s, ← NNReal.coe_sub (h3s.trans hst.le)] at h1
        exact NNReal.coe_lt_coe.mp h1
      refine ⟨s - 3, t - 3, ?_, ?_, hs', ht', hst'⟩
      · rw [add_tsub_cancel_of_le h3s]; simpa using hs
      · rw [add_tsub_cancel_of_le (h3s.trans hst.le)]; simpa using ht
  -- Now compare crossMin on both sides via b (3 + u) - b 3
  have hmin_eq : ∀ k : ℕ, ∃ val : ℝ,
      crossMin (fun q => b q) (3 : ℝ≥0∞) α β k = (val : EReal) ∧
      crossMin (fun q => b' q) 0 (α - b 3) (β - b 3) k = ((val - b 3 : ℝ) : EReal) := by
    intro k
    obtain ⟨s, t, hs, ht, hs', ht', hst⟩ := hcross_eq k
    refine ⟨sInf (b '' Set.Icc (3 + s) (3 + t)), ?_, ?_⟩
    · obtain ⟨s0, t0, hs0, ht0, _, hmin0⟩ := crossMin_eq_sInf hb 3 hαβ k
      have hs0_eq : s0 = 3 + s := ENNReal.coe_injective (by simpa [hs] using hs0.symm)
      have ht0_eq : t0 = 3 + t := ENNReal.coe_injective (by simpa [ht] using ht0.symm)
      rw [hs0_eq, ht0_eq] at hmin0
      simpa using hmin0
    · -- crossMin b' on [s, t] = sInf (b '' Icc (3 + s) (3 + t)) - b 3
      have hmin_b : crossMin (fun q => b q) (3 : ℝ≥0∞) α β k =
          ⨅ u : ℚ≥0, if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞)
            then (b (3 + (u : ℝ≥0)) : EReal) else ⊤ := by
        unfold crossMin
        rw [hs, ht]
        apply le_antisymm
        · apply le_iInf; intro u
          split_ifs with hcond
          · have hcoe_le : ∀ (x : ℝ≥0) (q : ℚ≥0), x ≤ (q : ℝ≥0) → (x : ℝ≥0∞) ≤ (q : ℝ≥0∞) :=
              fun x q h => by exact_mod_cast h
            have hcoe_le' : ∀ (q : ℚ≥0) (x : ℝ≥0), (q : ℝ≥0) ≤ x → (q : ℝ≥0∞) ≤ (x : ℝ≥0∞) :=
              fun q x h => by exact_mod_cast h
            have hcond' : ((3 + s : ℝ≥0) : ℝ≥0∞) ≤ ((3 + u : ℚ≥0) : ℝ≥0∞) ∧
                ((3 + u : ℚ≥0) : ℝ≥0∞) ≤ ((3 + t : ℝ≥0) : ℝ≥0∞) := by
              have h1 : s ≤ (u : ℝ≥0) := by exact_mod_cast hcond.1
              have h2 : (u : ℝ≥0) ≤ t := by exact_mod_cast hcond.2
              have hcoe : ((3 + u : ℚ≥0) : ℝ≥0) = 3 + (u : ℝ≥0) := by push_cast; rfl
              have h1' : (3 : ℝ≥0) + s ≤ ((3 + u : ℚ≥0) : ℝ≥0) := by rw [hcoe]; gcongr
              have h2' : ((3 + u : ℚ≥0) : ℝ≥0) ≤ 3 + t := by rw [hcoe]; gcongr
              exact ⟨hcoe_le (3 + s) (3 + u) h1', hcoe_le' (3 + u) (3 + t) h2'⟩
            calc (⨅ v : ℚ≥0, if ((3 + s : ℝ≥0) : ℝ≥0∞) ≤ (v : ℝ≥0∞) ∧
                    (v : ℝ≥0∞) ≤ ((3 + t : ℝ≥0) : ℝ≥0∞) then (b v : EReal) else ⊤)
                ≤ if ((3 + s : ℝ≥0) : ℝ≥0∞) ≤ ((3 + u : ℚ≥0) : ℝ≥0∞) ∧
                  ((3 + u : ℚ≥0) : ℝ≥0∞) ≤ ((3 + t : ℝ≥0) : ℝ≥0∞) then (b (3 + u : ℚ≥0) : EReal) else ⊤ :=
                iInf_le _ (3 + u)
              _ = (b (3 + u : ℚ≥0) : EReal) := if_pos hcond'
              _ = (b (3 + (u : ℝ≥0)) : EReal) := by congr 2; push_cast; rfl
          · exact le_top
        · apply le_iInf; intro v
          split_ifs with hcond
          · have h3v : (3 : ℚ≥0) ≤ v := by
              have h1 : (3 : ℝ≥0) + s ≤ (v : ℝ≥0) := by exact_mod_cast hcond.1
              have h2 : ((3 : ℚ≥0) : ℝ≥0) ≤ (v : ℝ≥0) := by
                simpa using le_trans le_self_add h1
              exact NNRat.cast_le.mp h2
            have hcoe : ((v - 3 : ℚ≥0) : ℝ≥0) = (v : ℝ≥0) - 3 := by
              apply eq_tsub_of_add_eq
              have hadd : ((v - 3 : ℚ≥0) : ℝ≥0) + ((3 : ℚ≥0) : ℝ≥0) = (v : ℝ≥0) := by
                rw [← NNRat.cast_add, tsub_add_cancel_of_le h3v]
              simpa using hadd
            have hcond' : (s : ℝ≥0∞) ≤ ((v - 3 : ℚ≥0) : ℝ≥0∞) ∧
                ((v - 3 : ℚ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
              have h1 : 3 + s ≤ (v : ℝ≥0) := by exact_mod_cast hcond.1
              have h2 : (v : ℝ≥0) ≤ 3 + t := by exact_mod_cast hcond.2
              have h1' : s ≤ ((v - 3 : ℚ≥0) : ℝ≥0) := by rw [hcoe]; exact le_tsub_of_add_le_left h1
              have h2' : ((v - 3 : ℚ≥0) : ℝ≥0) ≤ t := by rw [hcoe]; exact tsub_le_iff_left.mpr h2
              exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
            calc (⨅ u : ℚ≥0, if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞)
                    then (b (3 + (u : ℝ≥0)) : EReal) else ⊤)
                ≤ if (s : ℝ≥0∞) ≤ ((v - 3 : ℚ≥0) : ℝ≥0∞) ∧
                  ((v - 3 : ℚ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞) then (b (3 + ((v - 3 : ℚ≥0) : ℝ≥0)) : EReal) else ⊤ :=
                iInf_le _ (v - 3)
              _ = (b (3 + ((v - 3 : ℚ≥0) : ℝ≥0)) : EReal) := if_pos hcond'
              _ = (b v : EReal) := by
                congr 2
                have h3v' : (3 : ℝ≥0) ≤ (v : ℝ≥0) := by
                  simpa using (NNRat.cast_le (K := ℝ≥0)).mpr h3v
                rw [hcoe, add_tsub_cancel_of_le h3v']
          · exact le_top
      have hmin_b_val : (⨅ u : ℚ≥0, if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧
            (u : ℝ≥0∞) ≤ (t : ℝ≥0∞) then (b (3 + (u : ℝ≥0)) : EReal) else ⊤) =
          ((sInf (b '' Set.Icc (3 + s) (3 + t)) : ℝ) : EReal) := by
        rw [← hmin_b]
        obtain ⟨s0, t0, hs0, ht0, _, hmin0⟩ := crossMin_eq_sInf hb 3 hαβ k
        have hs0_eq : s0 = 3 + s := ENNReal.coe_injective (by simpa [hs] using hs0.symm)
        have ht0_eq : t0 = 3 + t := ENNReal.coe_injective (by simpa [ht] using ht0.symm)
        rw [hs0_eq, ht0_eq] at hmin0
        simpa using hmin0
      unfold crossMin
      rw [hs', ht']
      -- Pull (- b 3) outside the iInf on EReal via order isomorphism (+ (-b 3))
      have hshift_inf : ∀ (f : ℚ≥0 → EReal) (c : ℝ),
          (⨅ u : ℚ≥0, f u + (c : EReal)) = (⨅ u : ℚ≥0, f u) + (c : EReal) := by
        intro f c
        apply le_antisymm
        · have hle_c : ∀ u, (⨅ v : ℚ≥0, f v + (c : EReal)) + ((-c : ℝ) : EReal) ≤ f u := by
            intro u
            calc (⨅ v : ℚ≥0, f v + (c : EReal)) + ((-c : ℝ) : EReal)
                ≤ (f u + (c : EReal)) + ((-c : ℝ) : EReal) := add_le_add_left (iInf_le _ u) _
              _ = f u + ((c : EReal) + ((-c : ℝ) : EReal)) := add_assoc _ _ _
              _ = f u := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
          have h1 : (⨅ v : ℚ≥0, f v + (c : EReal)) + ((-c : ℝ) : EReal) ≤ ⨅ u : ℚ≥0, f u :=
            le_iInf hle_c
          calc (⨅ v : ℚ≥0, f v + (c : EReal))
              = ((⨅ v : ℚ≥0, f v + (c : EReal)) + ((-c : ℝ) : EReal)) + (c : EReal) := by
                rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
            _ ≤ (⨅ u : ℚ≥0, f u) + (c : EReal) := add_le_add_left h1 _
        · apply le_iInf; intro u; exact add_le_add_left (iInf_le f u) _
      have hite_eq : ∀ u : ℚ≥0,
          (if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞)
            then (b' u : EReal) else ⊤) =
          (if (s : ℝ≥0∞) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) ≤ (t : ℝ≥0∞)
            then (b (3 + (u : ℝ≥0)) : EReal) else ⊤) + ((-b 3 : ℝ) : EReal) := by
        intro u
        split_ifs
        · rw [← EReal.coe_add]; congr 1
        · exact (EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)).symm
      simp_rw [hite_eq]
      rw [hshift_inf, hmin_b_val, ← EReal.coe_add]
      congr 1
  obtain ⟨vi, hvi1, hvi2⟩ := hmin_eq i
  obtain ⟨vj, hvj1, hvj2⟩ := hmin_eq j
  rw [hvi1, hvj1, hvi2, hvj2, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
  exact (sub_lt_sub_iff_right (b 3)).symm

/-- For fixed `d₁ : ℕ` and fixed bit sequence `z : ℕ → Bool`, the probability that the crossing
bits of `W` starting at `3` with random levels `(a₁, c₁)` match `z` is `0`. -/
lemma measure_random_levels_bits_eq_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownian P W)
    (d₁ : ℕ) (z : ℕ → Bool) :
    P {ω | PathGood (fun t => W t ω) ∧
      let a₁ := min (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3)
      let c₁ := max (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3)
      ∀ j : ℕ,
        decide (crossMin (fun q => W q ω) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                crossMin (fun q => W q ω) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) = z j} = 0 := by
  let B : ℝ≥0 → Ω → ℝ := fun t ω => W (3 + t) ω - W 3 ω
  have hB : IsBrownian P B := isBrownian_shift hW 3
  have hB0 : ∀ ω, B 0 ω = 0 := fun ω => by simp [B]
  let Y : Ω → ℝ × ℝ := fun ω =>
    (min (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3) - W 3 ω,
     max (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3) - W 3 ω)
  let B_rat : Ω → (ℚ≥0 → ℝ) := fun ω r => B r ω
  -- Y is a measurable function of past increments on [0, 3]
  let Φ₁ : ({q : ℚ≥0 // (q : ℝ≥0) ≤ 3} → ℝ) → ℝ := fun g =>
    sSup ((fun r : {q : ℚ≥0 // (q : ℝ≥0) ≤ 3} => g r) '' {r | (0 : ℚ≥0) ≤ r.1 ∧ r.1 ≤ 1})
  let Φ₂ : ({q : ℚ≥0 // (q : ℝ≥0) ≤ 3} → ℝ) → ℝ := fun g =>
    -sSup ((fun r : {q : ℚ≥0 // (q : ℝ≥0) ≤ 3} => -g r) '' {r | (2 : ℚ≥0) ≤ r.1 ∧ r.1 ≤ 3})
  let ΦY : ({q : ℚ≥0 // (q : ℝ≥0) ≤ 3} → ℝ) → ℝ × ℝ := fun g => (min (Φ₁ g) (Φ₂ g), max (Φ₁ g) (Φ₂ g))
  have hΦ₁m : Measurable Φ₁ := Measurable.sSup (Set.to_countable _) (fun r _ => measurable_pi_apply r)
  have hΦ₂m : Measurable Φ₂ := (Measurable.sSup (Set.to_countable _) (fun r _ => (measurable_pi_apply r).neg)).neg
  have hΦYm : Measurable ΦY := (hΦ₁m.min hΦ₂m).prodMk (hΦ₁m.max hΦ₂m)
  have hY_eq : Y = ΦY ∘ fun ω (q : {q : ℚ≥0 // (q : ℝ≥0) ≤ 3}) => W q.1 ω - W 3 ω := by
    have h1 : ∀ ω, Φ₁ (fun q => W q.1 ω - W 3 ω) = pathMax (fun t => W t ω) 0 1 - W 3 ω := by
      intro ω
      have hsub : pathMax (fun t => W t ω - W 3 ω) 0 1 = pathMax (fun t => W t ω) 0 1 - W 3 ω := by
        unfold pathMax
        have himg : (fun t => W t ω - W 3 ω) '' Set.Icc ((0 : ℚ≥0) : ℝ≥0) ((1 : ℚ≥0) : ℝ≥0) =
            (fun x => x + (-W 3 ω)) '' ((fun t => W t ω) '' Set.Icc ((0 : ℚ≥0) : ℝ≥0) ((1 : ℚ≥0) : ℝ≥0)) := by
          ext x; simp only [Set.mem_image, sub_eq_add_neg]
          exact ⟨fun ⟨t, ht, h⟩ => ⟨W t ω, ⟨t, ht, rfl⟩, h⟩, fun ⟨_, ⟨t, ht, rfl⟩, h⟩ => ⟨t, ht, h⟩⟩
        have hbdd : BddAbove ((fun t => W t ω) '' Set.Icc ((0 : ℚ≥0) : ℝ≥0) ((1 : ℚ≥0) : ℝ≥0)) :=
          (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove
        have hne : ((fun t => W t ω) '' Set.Icc ((0 : ℚ≥0) : ℝ≥0) ((1 : ℚ≥0) : ℝ≥0)).Nonempty :=
          ⟨W 0 ω, 0, ⟨by simp, by simp⟩, rfl⟩
        rw [himg, real_sSup_add_const hne hbdd, sub_eq_add_neg]
      rw [← hsub, pathMax_eq_rat_sSup (b := fun t => W t ω - W 3 ω) ((hW.2.2.1 ω).sub continuous_const) zero_lt_one]
      dsimp only [Φ₁]; congr 1; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, _⟩, hr, rfl⟩; exact ⟨r, hr, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        exact ⟨⟨r, le_trans (NNRat.cast_le.mpr hr2) (by norm_num)⟩, ⟨hr1, hr2⟩, rfl⟩
    have h2 : ∀ ω, Φ₂ (fun q => W q.1 ω - W 3 ω) = pathMin (fun t => W t ω) 2 3 - W 3 ω := by
      intro ω
      have hsub : pathMax (fun t => -(W t ω - W 3 ω)) 2 3 = -(pathMin (fun t => W t ω) 2 3 - W 3 ω) := by
        have h1' : (fun t => -(W t ω - W 3 ω)) = fun t => (-W t ω) + W 3 ω := by ext t; ring
        rw [h1']; unfold pathMax
        have himg : (fun t => (-W t ω) + W 3 ω) '' Set.Icc ((2 : ℚ≥0) : ℝ≥0) ((3 : ℚ≥0) : ℝ≥0) =
            (fun x => x + W 3 ω) '' ((fun t => -W t ω) '' Set.Icc ((2 : ℚ≥0) : ℝ≥0) ((3 : ℚ≥0) : ℝ≥0)) := by
          ext x; simp only [Set.mem_image]
          exact ⟨fun ⟨t, ht, h⟩ => ⟨-W t ω, ⟨t, ht, rfl⟩, h⟩, fun ⟨_, ⟨t, ht, rfl⟩, h⟩ => ⟨t, ht, h⟩⟩
        have hbdd : BddAbove ((fun t => -W t ω) '' Set.Icc ((2 : ℚ≥0) : ℝ≥0) ((3 : ℚ≥0) : ℝ≥0)) :=
          (isCompact_Icc.image (hW.2.2.1 ω).neg).bddAbove
        have hne : ((fun t => -W t ω) '' Set.Icc ((2 : ℚ≥0) : ℝ≥0) ((3 : ℚ≥0) : ℝ≥0)).Nonempty :=
          ⟨-W 2 ω, 2, ⟨by simp, by norm_num⟩, rfl⟩
        rw [himg, real_sSup_add_const hne hbdd]
        have hpm := pathMax_neg (fun t => W t ω) 2 3; unfold pathMax at hpm; rw [hpm]; ring
      have hrat := pathMax_eq_rat_sSup (b := fun t => -(W t ω - W 3 ω)) ((hW.2.2.1 ω).sub continuous_const).neg (by norm_num : (2 : ℚ≥0) < 3)
      rw [hsub] at hrat
      have hneg := congrArg Neg.neg hrat; rw [neg_neg] at hneg; rw [hneg]
      dsimp only [Φ₂]; congr 2; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, _⟩, hr, rfl⟩; exact ⟨r, hr, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        exact ⟨⟨r, by exact_mod_cast hr2⟩, ⟨hr1, hr2⟩, rfl⟩
    ext ω
    · simp only [Y, Function.comp, ΦY, h1 ω, h2 ω, min_sub_sub_right]
    · simp only [Y, Function.comp, ΦY, h1 ω, h2 ω, max_sub_sub_right]
  have hind : IndepFun Y B_rat P := by
    rw [hY_eq]
    exact (indep_past_future hW 3).comp hΦYm measurable_id
  have hYm : Measurable Y := by
    rw [hY_eq]
    exact hΦYm.comp (measurable_pi_lambda _ fun q => (hW.1 _).sub (hW.1 _))
  have hBm : Measurable B_rat := measurable_pi_lambda _ fun r => hB.1 r
  let Az : Set ((ℝ × ℝ) × (ℚ≥0 → ℝ)) :=
    {p | p.1.1 < p.1.2 ∧
      ∀ j : ℕ, decide (crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) <
                       crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)) = z j}
  have hAz_meas : MeasurableSet Az := by
    refine (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)).inter ?_
    have hi : {p : (ℝ × ℝ) × (ℚ≥0 → ℝ) | ∀ j : ℕ,
        decide (crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) <
                crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)) = z j} =
      ⋂ j : ℕ, {p : (ℝ × ℝ) × (ℚ≥0 → ℝ) |
        decide (crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) <
                crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)) = z j} := by
      ext p; simp
    change MeasurableSet {p : (ℝ × ℝ) × (ℚ≥0 → ℝ) | ∀ j : ℕ,
      decide (crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) <
              crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)) = z j}
    rw [hi]
    refine MeasurableSet.iInter fun j => ?_
    have hm1 := measurable_crossMin measurable_snd (measurable_const (a := (0 : ℝ≥0∞)))
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) (d₁ + 2 * j + 1)
    have hm0 := measurable_crossMin measurable_snd (measurable_const (a := (0 : ℝ≥0∞)))
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) (d₁ + 2 * j)
    cases z j
    · have : {p : (ℝ × ℝ) × (ℚ≥0 → ℝ) | decide (crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) <
          crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)) = false} =
          {p | crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) < crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)}ᶜ := by
        ext p; simp
      rw [this]; exact (measurableSet_lt hm1 hm0).compl
    · have : {p : (ℝ × ℝ) × (ℚ≥0 → ℝ) | decide (crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) <
          crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)) = true} =
          {p | crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j + 1) < crossMin p.2 0 p.1.1 p.1.2 (d₁ + 2 * j)} := by
        ext p; simp
      rw [this]; exact measurableSet_lt hm1 hm0
  have hsub : {ω | PathGood (fun t => W t ω) ∧
      let a₁ := min (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3)
      let c₁ := max (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3)
      ∀ j : ℕ,
        decide (crossMin (fun q => W q ω) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                crossMin (fun q => W q ω) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) = z j} ⊆
      (fun ω => (Y ω, B_rat ω)) ⁻¹' Az := by
    rintro ω ⟨hgood, hbits⟩
    have hne : pathMax (fun t => W t ω) 0 1 ≠ pathMin (fun t => W t ω) 2 3 :=
      (hgood.2.2.1 0 1 2 3 zero_lt_one (by norm_num) (by norm_num)).2.2.1
    have hac : min (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3) <
        max (pathMax (fun t => W t ω) 0 1) (pathMin (fun t => W t ω) 2 3) := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    refine ⟨sub_lt_sub_right hac (W 3 ω), fun j => ?_⟩
    have hiff := crossMin_shift3_lt_iff hgood hac (d₁ + 2 * j + 1) (d₁ + 2 * j)
    simpa [Y, B_rat, B, decide_eq_decide.mpr hiff] using hbits j
  refine le_antisymm ?_ zero_le
  calc P _ ≤ P ((fun ω => (Y ω, B_rat ω)) ⁻¹' Az) := measure_mono hsub
    _ = (P.map (fun ω => (Y ω, B_rat ω))) Az := (Measure.map_apply (hYm.prodMk hBm) hAz_meas).symm
    _ = ((P.map Y).prod (P.map B_rat)) Az := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hBm.aemeasurable).mp hind]
    _ = ∫⁻ p : ℝ × ℝ, (P.map B_rat) (Prod.mk p ⁻¹' Az) ∂(P.map Y) := Measure.prod_apply hAz_meas
    _ = 0 := by
        have hslice : ∀ p : ℝ × ℝ, (P.map B_rat) (Prod.mk p ⁻¹' Az) = 0 := by
          intro p
          by_cases hp : p.1 < p.2
          · have hms : MeasurableSet (Prod.mk p ⁻¹' Az) := hAz_meas.preimage measurable_prodMk_left
            rw [Measure.map_apply hBm hms]
            have hset : B_rat ⁻¹' (Prod.mk p ⁻¹' Az) =
                {ω | ∀ j : ℕ, decide (crossMin (fun q => B q ω) 0 p.1 p.2 (d₁ + 2 * j + 1) <
                  crossMin (fun q => B q ω) 0 p.1 p.2 (d₁ + 2 * j)) = z j} := by
              ext ω; simp [Az, hp, B_rat]
            rw [hset]
            exact measure_crossMin_bits_eq_zero hB hB0 hp d₁ z
          · have hemp : Prod.mk p ⁻¹' Az = ∅ := by ext g; simp [Az, hp]
            rw [hemp, measure_empty]
        simp only [hslice, lintegral_zero]

end MO344653

open MeasureTheory ProbabilityTheory MO344653
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_344653.main := by
  intro Ω _ P _ W hW
  -- Good set of paths (measurable superset complement has measure 0)
  have hgood_ae := ae_pathGood_and_interior hW
  -- For each countable index ι = (sgn, p₁, q₁, p₂, q₂, d₁, d₂) with p₁ < q₁ < p₂ < q₂,
  -- define the measurable bad event in Ω × Ω
  let Idx := Bool × ℚ≥0 × ℚ≥0 × ℚ≥0 × ℚ≥0 × ℕ × ℕ
  let Bad : Idx → Set (Ω × Ω) := fun ⟨sgn, p₁, q₁, p₂, q₂, d₁, d₂⟩ =>
    if p₁ < q₁ ∧ q₁ < p₂ ∧ p₂ < q₂ then
      {p : Ω × Ω |
        let a₁ := min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
        let c₁ := max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
        let b₂' : ℝ≥0 → ℝ := if sgn then fun t => W t p.2 else fun t => -W t p.2
        let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        a₁ < c₁ ∧
        ∀ j : ℕ,
          decide (crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                  crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
          decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                  crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j))}
    else ∅
  -- Measurability of each Bad ι
  have hBad_meas : ∀ ι : Idx, MeasurableSet (Bad ι) := by
    rintro ⟨sgn, p₁, q₁, p₂, q₂, d₁, d₂⟩
    dsimp only [Bad]
    by_cases hord : p₁ < q₁ ∧ q₁ < p₂ ∧ p₂ < q₂
    · rw [if_pos hord]
      rcases hord with ⟨h1, _, h3⟩
      have hM1 : Measurable (fun p : Ω × Ω => pathMax (fun t => W t p.1) 0 1) :=
        (measurable_pathMax hW.1 hW.2.2.1 zero_lt_one).comp measurable_fst
      have hm1 : Measurable (fun p : Ω × Ω => pathMin (fun t => W t p.1) 2 3) :=
        (measurable_pathMin hW.1 hW.2.2.1 (by norm_num : (2 : ℚ≥0) < 3)).comp measurable_fst
      have ha1 : Measurable (fun p : Ω × Ω => min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) :=
        hM1.min hm1
      have hc1 : Measurable (fun p : Ω × Ω => max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) :=
        hM1.max hm1
      have hg1 : Measurable (fun (p : Ω × Ω) (q : ℚ≥0) => W q p.1) :=
        measurable_pi_lambda _ fun q => (hW.1 q).comp measurable_fst
      have hW2m : ∀ t, Measurable (fun ω => if sgn then W t ω else -W t ω) := fun t => by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hW.1 t).neg
        · simp only [↓reduceIte]; exact hW.1 t
      have hW2c : ∀ ω, Continuous (fun t => if sgn then W t ω else -W t ω) := fun ω => by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hW.2.2.1 ω).neg
        · simp only [↓reduceIte]; exact hW.2.2.1 ω
      have hM2 : Measurable (fun p : Ω × Ω => pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁) := by
        have h := (measurable_pathMax hW2m hW2c h1).comp (measurable_snd : Measurable (Prod.snd : Ω × Ω → Ω))
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        · simp only [↓reduceIte] at h ⊢; exact h
      have hm2 : Measurable (fun p : Ω × Ω => pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂) := by
        have h := (measurable_pathMin hW2m hW2c h3).comp (measurable_snd : Measurable (Prod.snd : Ω × Ω → Ω))
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        · simp only [↓reduceIte] at h ⊢; exact h
      have ha2 := hM2.min hm2
      have hc2 := hM2.max hm2
      have hg2 : Measurable (fun (p : Ω × Ω) (q : ℚ≥0) => (if sgn then fun t => W t p.2 else fun t => -W t p.2) q) := by
        refine measurable_pi_lambda _ fun q => ?_
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ((hW.1 q).comp measurable_snd).neg
        · simp only [↓reduceIte]; exact (hW.1 q).comp measurable_snd
      refine (measurableSet_lt ha1 hc1).inter ?_
      have hi : {p : Ω × Ω |
          let a₁ := min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
          let c₁ := max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
          let b₂' : ℝ≥0 → ℝ := if sgn then fun t => W t p.2 else fun t => -W t p.2
          let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
          let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
          ∀ j : ℕ,
            decide (crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                    crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
            decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                    crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j))} =
          ⋂ j : ℕ, {p : Ω × Ω |
            let a₁ := min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
            let c₁ := max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
            let b₂' : ℝ≥0 → ℝ := if sgn then fun t => W t p.2 else fun t => -W t p.2
            let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
            let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
            decide (crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                    crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
            decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                    crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j))} := by
        ext p; simp
      change MeasurableSet {p : Ω × Ω |
        let a₁ := min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
        let c₁ := max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
        let b₂' : ℝ≥0 → ℝ := if sgn then fun t => W t p.2 else fun t => -W t p.2
        let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        ∀ j : ℕ,
          decide (crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                  crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
          decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                  crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j))}
      rw [hi]
      refine MeasurableSet.iInter fun j => ?_
      have hL1 := measurable_crossMin hg1 (measurable_const (a := (3 : ℝ≥0∞))) ha1 hc1 (d₁ + 2 * j + 1)
      have hL0 := measurable_crossMin hg1 (measurable_const (a := (3 : ℝ≥0∞))) ha1 hc1 (d₁ + 2 * j)
      have hR1 := measurable_crossMin hg2 (measurable_const (a := ((q₂ : ℝ≥0) : ℝ≥0∞))) ha2 hc2 (d₂ + 2 * j + 1)
      have hR0 := measurable_crossMin hg2 (measurable_const (a := ((q₂ : ℝ≥0) : ℝ≥0∞))) ha2 hc2 (d₂ + 2 * j)
      have hLm : MeasurableSet {p : Ω × Ω | crossMin (fun q => W q p.1) (3 : ℝ≥0∞)
          (min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3))
          (max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) (d₁ + 2 * j + 1) <
          crossMin (fun q => W q p.1) (3 : ℝ≥0∞)
          (min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3))
          (max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) (d₁ + 2 * j)} :=
        measurableSet_lt hL1 hL0
      have hRm : MeasurableSet {p : Ω × Ω |
          crossMin (fun q => (if sgn then fun t => W t p.2 else fun t => -W t p.2) q) ((q₂ : ℝ≥0) : ℝ≥0∞)
          (min (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
               (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂))
          (max (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
               (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂)) (d₂ + 2 * j + 1) <
          crossMin (fun q => (if sgn then fun t => W t p.2 else fun t => -W t p.2) q) ((q₂ : ℝ≥0) : ℝ≥0∞)
          (min (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
               (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂))
          (max (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
               (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂)) (d₂ + 2 * j)} :=
        measurableSet_lt hR1 hR0
      have heq_bool : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          (decide P = decide Q) ↔ ((P ∧ Q) ∨ (¬ P ∧ ¬ Q)) := by
        intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      have hsplit : {p : Ω × Ω |
          let a₁ := min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
          let c₁ := max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
          let b₂' : ℝ≥0 → ℝ := if sgn then fun t => W t p.2 else fun t => -W t p.2
          let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
          let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
          decide (crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                  crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
          decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                  crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j))} =
          ({p | crossMin (fun q => W q p.1) (3 : ℝ≥0∞)
              (min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3))
              (max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) (d₁ + 2 * j + 1) <
              crossMin (fun q => W q p.1) (3 : ℝ≥0∞)
              (min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3))
              (max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) (d₁ + 2 * j)} ∩
           {p | crossMin (fun q => (if sgn then fun t => W t p.2 else fun t => -W t p.2) q) ((q₂ : ℝ≥0) : ℝ≥0∞)
              (min (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂))
              (max (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂)) (d₂ + 2 * j + 1) <
              crossMin (fun q => (if sgn then fun t => W t p.2 else fun t => -W t p.2) q) ((q₂ : ℝ≥0) : ℝ≥0∞)
              (min (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂))
              (max (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂)) (d₂ + 2 * j)}) ∪
          ({p | crossMin (fun q => W q p.1) (3 : ℝ≥0∞)
              (min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3))
              (max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) (d₁ + 2 * j + 1) <
              crossMin (fun q => W q p.1) (3 : ℝ≥0∞)
              (min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3))
              (max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)) (d₁ + 2 * j)}ᶜ ∩
           {p | crossMin (fun q => (if sgn then fun t => W t p.2 else fun t => -W t p.2) q) ((q₂ : ℝ≥0) : ℝ≥0∞)
              (min (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂))
              (max (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂)) (d₂ + 2 * j + 1) <
              crossMin (fun q => (if sgn then fun t => W t p.2 else fun t => -W t p.2) q) ((q₂ : ℝ≥0) : ℝ≥0∞)
              (min (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂))
              (max (pathMax (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₁ q₁)
                   (pathMin (if sgn then fun t => W t p.2 else fun t => -W t p.2) p₂ q₂)) (d₂ + 2 * j)}ᶜ) := by
        ext p
        exact heq_bool _ _
      rw [hsplit]
      exact (hLm.inter hRm).union (hLm.compl.inter hRm.compl)
    · rw [if_neg hord]
      exact MeasurableSet.empty
  -- Each Bad ι has (P.prod P)-measure 0 by Fubini
  have hBad_zero : ∀ ι : Idx, (P.prod P) (Bad ι) = 0 := by
    intro ι
    rw [Measure.prod_apply_symm (hBad_meas ι)]
    have hslice : ∀ ω₂ : Ω, P ((fun ω₁ => (ω₁, ω₂)) ⁻¹' Bad ι) = 0 := by
      intro ω₂
      rcases ι with ⟨sgn, p₁, q₁, p₂, q₂, d₁, d₂⟩
      dsimp only [Bad]
      by_cases hord : p₁ < q₁ ∧ q₁ < p₂ ∧ p₂ < q₂
      · rw [if_pos hord]
        let b₂' : ℝ≥0 → ℝ := if sgn then fun t => W t ω₂ else fun t => -W t ω₂
        let a₂ := min (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        let c₂ := max (pathMax b₂' p₁ q₁) (pathMin b₂' p₂ q₂)
        let z : ℕ → Bool := fun j =>
          decide (crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j + 1) <
                  crossMin (fun q => b₂' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂ c₂ (d₂ + 2 * j))
        let GoodZ : Set Ω := {ω₁ | PathGood (fun t => W t ω₁) ∧
          let a₁ := min (pathMax (fun t => W t ω₁) 0 1) (pathMin (fun t => W t ω₁) 2 3)
          let c₁ := max (pathMax (fun t => W t ω₁) 0 1) (pathMin (fun t => W t ω₁) 2 3)
          ∀ j : ℕ,
            decide (crossMin (fun q => W q ω₁) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                    crossMin (fun q => W q ω₁) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) = z j}
        have hzero_good : P GoodZ = 0 := measure_random_levels_bits_eq_zero hW d₁ z
        have hnull_bad : P {ω₁ | ¬ PathGood (fun t => W t ω₁)} = 0 := by
          rw [← ae_iff]
          filter_upwards [hgood_ae] with ω₁ h; exact h.1
        have hsub : (fun ω₁ => (ω₁, ω₂)) ⁻¹'
            {p : Ω × Ω |
              let a₁ := min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
              let c₁ := max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3)
              let b₂'' : ℝ≥0 → ℝ := if sgn then fun t => W t p.2 else fun t => -W t p.2
              let a₂' := min (pathMax b₂'' p₁ q₁) (pathMin b₂'' p₂ q₂)
              let c₂' := max (pathMax b₂'' p₁ q₁) (pathMin b₂'' p₂ q₂)
              a₁ < c₁ ∧
              ∀ j : ℕ,
                decide (crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j + 1) <
                        crossMin (fun q => W q p.1) (3 : ℝ≥0∞) a₁ c₁ (d₁ + 2 * j)) =
                decide (crossMin (fun q => b₂'' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂' c₂' (d₂ + 2 * j + 1) <
                        crossMin (fun q => b₂'' q) ((q₂ : ℝ≥0) : ℝ≥0∞) a₂' c₂' (d₂ + 2 * j))} ⊆
            {ω₁ | ¬ PathGood (fun t => W t ω₁)} ∪ GoodZ := by
          intro ω₁ hω₁
          by_cases hg : PathGood (fun t => W t ω₁)
          · exact Or.inr ⟨hg, hω₁.2⟩
          · exact Or.inl hg
        refine le_antisymm ?_ zero_le
        calc P _ ≤ P ({ω₁ | ¬ PathGood (fun t => W t ω₁)} ∪ GoodZ) := measure_mono hsub
          _ ≤ P {ω₁ | ¬ PathGood (fun t => W t ω₁)} + P GoodZ := measure_union_le _ _
          _ = 0 := by rw [hnull_bad, hzero_good, add_zero]
      · rw [if_neg hord]; simp
    simp only [hslice, lintegral_zero]
  -- Combine good paths on both coordinates with ¬ ∃ ι, p ∈ Bad ι
  have hgood1 : ∀ᵐ p ∂(P.prod P), PathGood (fun t => W t p.1) ∧
      W 0 p.1 < pathMax (fun t => W t p.1) 0 1 ∧
      W 1 p.1 < pathMax (fun t => W t p.1) 0 1 ∧
      pathMin (fun t => W t p.1) 2 3 < W 2 p.1 ∧
      pathMin (fun t => W t p.1) 2 3 < W 3 p.1 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hgood_ae
  have hgood2 : ∀ᵐ p ∂(P.prod P), PathGood (fun t => W t p.2) := by
    have h2 : ∀ᵐ ω ∂P, PathGood (fun t => W t ω) := by
      filter_upwards [hgood_ae] with ω h; exact h.1
    exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h2
  have hno_bad : ∀ᵐ p ∂(P.prod P), ∀ ι : Idx, p ∉ Bad ι := by
    rw [ae_all_iff]
    intro ι
    rw [ae_iff]
    simpa using hBad_zero ι
  filter_upwards [hgood1, hgood2, hno_bad] with p ⟨hb1, h0, h1, h2, h3⟩ hb2 hnb hred
  obtain ⟨sgn, p₁, q₁, p₂, q₂, d₁, d₂, hp1q1, hq1p2, hp2q2, hbits⟩ :=
    deterministic_reduction hb1 hb2 h0 h1 h2 h3 hred
  apply hnb ⟨sgn, p₁, q₁, p₂, q₂, d₁, d₂⟩
  dsimp only [Bad]
  rw [if_pos ⟨hp1q1, hq1p2, hp2q2⟩]
  have hne : pathMax (fun t => W t p.1) 0 1 ≠ pathMin (fun t => W t p.1) 2 3 :=
    (hb1.2.2.1 0 1 2 3 zero_lt_one (by norm_num) (by norm_num)).2.2.1
  have hac : min (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3) <
      max (pathMax (fun t => W t p.1) 0 1) (pathMin (fun t => W t p.1) 2 3) := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  exact ⟨hac, hbits⟩



