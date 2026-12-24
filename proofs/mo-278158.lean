import OMAStatements.S_mo_278158
import Mathlib

-- Problem: Two semi stable limit cycles with disjoint interior
-- Upstream: formal-conjectures statements/mo-278158.lean:0 (declaration OMA.S_mo_278158.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Disproof. A quadratic planar field has no two semistable cycles with disjoint interiors.
-- The proof follows the Lienard plane method of A. Zegeling, Nests of limit cycles in quadratic systems (2024).

open Set Filter Topology

namespace SL

-- part 0
/-- a component of a quadratic field and its first derivatives -/
noncomputable def qf (c : Fin 6 → ℝ) (x y : ℝ) : ℝ :=
  c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * (x * y) + c 5 * y ^ 2
noncomputable def qx (c : Fin 6 → ℝ) (x y : ℝ) : ℝ := c 1 + 2 * c 3 * x + c 4 * y
noncomputable def qy (c : Fin 6 → ℝ) (x y : ℝ) : ℝ := c 2 + c 4 * x + 2 * c 5 * y

/-- a closed orbit in components -/
structure Cyc (c d : Fin 6 → ℝ) (x y : ℝ → ℝ) (T : ℝ) : Prop where
  hT : 0 < T
  dx : ∀ t, HasDerivAt x (qf c (x t) (y t)) t
  dy : ∀ t, HasDerivAt y (qf d (x t) (y t)) t
  ne : ∀ t, ¬ (qf c (x t) (y t) = 0 ∧ qf d (x t) (y t) = 0)
  px : ∀ t, x (t + T) = x t
  py : ∀ t, y (t + T) = y t
  inj : ∀ s t, s < t → t < s + T → x s = x t → y s = y t → False

lemma per_bound {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f) (hp : ∀ t, f (t + T) = f t) :
    ∃ K, 0 ≤ K ∧ ∀ t, |f t| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hf.continuousOn
  have hper : Function.Periodic f T := hp
  refine ⟨max K 0, le_max_right _ _, fun t => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT t
  rw [hxy]
  exact (hK y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)

lemma per_pos {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f) (hp : ∀ t, f (t + T) = f t)
    (h0 : ∀ t, 0 < f t) : ∃ m, 0 < m ∧ ∀ t, m ≤ f t := by
  obtain ⟨t0, -, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hf.continuousOn
  have hper : Function.Periodic f T := hp
  refine ⟨f t0, h0 t0, fun t => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT t
  rw [hxy]
  exact h ⟨hy.1, hy.2.le⟩

-- part 1
/-- continuous inverse of a strictly monotone function on an interval -/
lemma exists_inv {L : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β) (hc : ContinuousOn L (Icc α β))
    (hm : StrictMonoOn L (Icc α β)) : ∃ r : ℝ → ℝ, ContinuousOn r (Icc (L α) (L β)) ∧
      (∀ y ∈ Icc (L α) (L β), r y ∈ Icc α β ∧ L (r y) = y) ∧ (∀ t ∈ Icc α β, r (L t) = t) := by
  have hex : ∀ y : ℝ, ∃ t : ℝ, y ∈ Icc (L α) (L β) → t ∈ Icc α β ∧ L t = y := by
    intro y
    by_cases hy : y ∈ Icc (L α) (L β)
    · obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hab hc hy
      exact ⟨t, fun _ => ⟨ht, hty⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose r hr using hex
  have hmaps : ∀ t ∈ Icc α β, L t ∈ Icc (L α) (L β) := fun t ht =>
    ⟨hm.monotoneOn (left_mem_Icc.2 hab) ht ht.1, hm.monotoneOn ht (right_mem_Icc.2 hab) ht.2⟩
  have hinv : ∀ t ∈ Icc α β, r (L t) = t := fun t ht =>
    hm.injOn (hr _ (hmaps t ht)).1 ht (hr _ (hmaps t ht)).2
  refine ⟨r, ?_, fun y hy => hr y hy, hinv⟩
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨L '' (K ∩ Icc α β), ?_, ?_⟩
  · have hcomp : IsCompact (K ∩ Icc α β) := isCompact_Icc.inter_left hK
    exact (hcomp.image_of_continuousOn (hc.mono inter_subset_right)).isClosed
  · ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨r y, ⟨h1, (hr y h2).1⟩, (hr y h2).2⟩, h2⟩
    · rintro ⟨⟨t, ht, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      change r (L t) ∈ K
      rw [hinv t ht.2]
      exact ht.1

lemma strictMonoOn_of_hasDeriv {x u : ℝ → ℝ} {a b : ℝ} (hx : ∀ t, HasDerivAt x (u t) t)
    (h : ∀ t ∈ Ioo a b, 0 < u t) : StrictMonoOn x (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t _ => (hx t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(hx t).deriv]
  exact h t ht

/-- sign just after a zero -/
lemma pos_after {u : ℝ → ℝ} {t0 d : ℝ} (hu : HasDerivAt u d t0) (h0 : u t0 = 0) (hd : 0 < d) :
    ∃ η > 0, ∀ t ∈ Ioo t0 (t0 + η), 0 < u t := by
  have h1 : Tendsto (slope u t0) (𝓝[>] t0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.1 hu).mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  have h2 : ∀ᶠ t in 𝓝[>] t0, 0 < slope u t0 t := h1.eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨η, hη, h3⟩ := h2
  refine ⟨η, hη, fun t ht => ?_⟩
  have h4 := h3 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.1
  rw [slope_def_field, h0, sub_zero] at h4
  have h5 : 0 < t - t0 := by linarith [ht.1]
  exact (div_pos_iff_of_pos_right h5).1 h4

lemma neg_after {u : ℝ → ℝ} {t0 d : ℝ} (hu : HasDerivAt u d t0) (h0 : u t0 = 0) (hd : d < 0) :
    ∃ η > 0, ∀ t ∈ Ioo t0 (t0 + η), u t < 0 := by
  obtain ⟨η, hη, h⟩ := pos_after (u := fun t => - u t) (d := -d) hu.neg (by simp [h0]) (by linarith)
  exact ⟨η, hη, fun t ht => by have := h t ht; linarith⟩

lemma deriv_nonneg_of_pos_before {u : ℝ → ℝ} {t0 t1 d : ℝ} (h01 : t0 < t1) (hu : HasDerivAt u d t1)
    (h0 : u t1 = 0) (hp : ∀ t ∈ Ioo t0 t1, 0 < u t) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h1 : HasDerivAt (fun s => - u (-s)) d (-t1) := by
    have h2 : HasDerivAt u d (-(-t1)) := by rw [neg_neg]; exact hu
    have h3 := (h2.comp (-t1) (hasDerivAt_neg (-t1))).neg
    refine HasDerivAt.congr_deriv h3 (by ring)
  obtain ⟨η, hη, h⟩ := pos_after h1 (by simp [h0]) hd
  have hm : 0 < min η (t1 - t0) := lt_min hη (by linarith)
  have hm1 := min_le_left η (t1 - t0)
  have hm2 := min_le_right η (t1 - t0)
  have h4 := h (-t1 + min η (t1 - t0) / 2) ⟨by linarith, by linarith⟩
  have h5 := hp (t1 - min η (t1 - t0) / 2) ⟨by linarith, by linarith⟩
  have h6 : -(-t1 + min η (t1 - t0) / 2) = t1 - min η (t1 - t0) / 2 := by ring
  simp only [h6] at h4
  linarith

lemma arc_half {x u u' : ℝ → ℝ} {T t0 : ℝ} (hT : 0 < T) (hx : ∀ t, HasDerivAt x (u t) t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hz : ∀ t, u t = 0 → u' t ≠ 0)
    (px : ∀ t, x (t + T) = x t) (pu : ∀ t, u (t + T) = u t)
    (inj : ∀ s t, s < t → t < s + T → x s = x t → u s = u t → False)
    (hmin : ∀ t, x t0 ≤ x t) :
    ∃ t1, t0 < t1 ∧ t1 < t0 + T ∧ u t0 = 0 ∧ u t1 = 0 ∧ (∀ t ∈ Ioo t0 t1, 0 < u t) ∧
      ∀ t ∈ Icc t1 (t0 + T), x t ≤ x t1 := by
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have u0 : u t0 = 0 := by
    have h1 : IsLocalMin x t0 := Eventually.of_forall hmin
    exact h1.hasDerivAt_eq_zero (hx t0)
  have hd0 : 0 < u' t0 := by
    rcases lt_or_gt_of_ne (hz t0 u0) with h | h
    · exfalso
      obtain ⟨η, hη, h1⟩ := neg_after (hu t0) u0 h
      have h2 : StrictMonoOn (fun t => - x t) (Icc t0 (t0 + η)) :=
        strictMonoOn_of_hasDeriv (u := fun t => - u t) (fun t => (hx t).neg)
          (fun t ht => by have := h1 t ht; linarith)
      have h3 := h2 (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith : t0 < t0 + η)
      have h4 := hmin (t0 + η)
      simp only at h3
      linarith
    · exact h
  obtain ⟨η, hη, hη1⟩ := pos_after (hu t0) u0 hd0
  -- first zero
  let Z : Set ℝ := {t | u t = 0} ∩ Icc (t0 + min η T / 2) (t0 + T)
  have hm0 : 0 < min η T := lt_min hη hT
  have hm1 := min_le_left η T
  have hm2 := min_le_right η T
  have hZc : IsCompact Z := isCompact_Icc.inter_left (isClosed_eq cu continuous_const)
  have hZn : Z.Nonempty := ⟨t0 + T, by
    refine ⟨?_, by linarith, le_refl _⟩
    change u (t0 + T) = 0
    rw [pu, u0]⟩
  have ht1 : sInf Z ∈ Z := hZc.sInf_mem hZn
  set t1 := sInf Z with ht1d
  have ht1z : u t1 = 0 := ht1.1
  have ht1l : t0 + min η T / 2 ≤ t1 := ht1.2.1
  have ht1r : t1 ≤ t0 + T := ht1.2.2
  have hne : ∀ t ∈ Ioo t0 t1, u t ≠ 0 := by
    intro t ht h0
    rcases lt_or_ge t (t0 + min η T / 2) with h | h
    · have := hη1 t ⟨ht.1, by linarith⟩
      linarith
    · have : t1 ≤ t := csInf_le hZc.bddBelow ⟨h0, h, by linarith [ht.2]⟩
      linarith [ht.2]
  have hpos : ∀ t ∈ Ioo t0 t1, 0 < u t := by
    intro t ht
    by_contra hc
    have hc : u t < 0 := lt_of_le_of_ne (not_lt.1 hc) (hne t ht)
    have hs := hη1 (min (t0 + min η T / 4) t) ⟨lt_min (by linarith) ht.1, by
      have := min_le_left (t0 + min η T / 4) t; linarith⟩
    have hle : min (t0 + min η T / 4) t ≤ t := min_le_right _ _
    have hiv := intermediate_value_Icc' hle cu.continuousOn
    obtain ⟨s, hs1, hs2⟩ := hiv ⟨hc.le, hs.le⟩
    refine hne s ⟨lt_of_lt_of_le (lt_min (by linarith) ht.1) hs1.1, lt_of_le_of_lt hs1.2 ht.2⟩ hs2
  have h01 : t0 < t1 := by linarith
  have hxm : StrictMonoOn x (Icc t0 t1) := strictMonoOn_of_hasDeriv hx hpos
  have hxlt : x t0 < x t1 := hxm (left_mem_Icc.2 h01.le) (right_mem_Icc.2 h01.le) h01
  have h1T : t1 < t0 + T := by
    rcases ht1r.lt_or_eq with h | h
    · exact h
    · rw [h, px] at hxlt; exact absurd hxlt (lt_irrefl _)
  refine ⟨t1, h01, h1T, u0, ht1z, hpos, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨tb, htb, hxb⟩ := hcon
  have hd1 : u' t1 < 0 :=
    lt_of_le_of_ne (deriv_nonneg_of_pos_before h01 (hu t1) ht1z hpos) (hz t1 ht1z)
  obtain ⟨δ, hδ, hδ1⟩ := neg_after (hu t1) ht1z hd1
  have h1b : t1 < tb := by
    rcases htb.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hxb; exact absurd hxb (lt_irrefl _)
  have hdec : StrictMonoOn (fun t => - x t) (Icc t1 (t1 + δ)) :=
    strictMonoOn_of_hasDeriv (u := fun t => - u t) (fun t => (hx t).neg)
      (fun t ht => by have := hδ1 t ht; linarith)
  have hbel : ∀ t ∈ Ioc t1 (t1 + δ), x t < x t1 := by
    intro t ht
    have := hdec (left_mem_Icc.2 (by linarith)) ⟨ht.1.le, ht.2⟩ ht.1
    simp only at this
    linarith
  have hbδ : t1 + δ < tb := by
    by_contra h
    have := hbel tb ⟨h1b, not_lt.1 h⟩
    linarith
  let E : Set ℝ := {t | x t1 ≤ x t} ∩ Icc (t1 + δ / 2) tb
  have hEc : IsCompact E := isCompact_Icc.inter_left (isClosed_le continuous_const cx)
  have hEn : E.Nonempty := ⟨tb, hxb.le, by linarith, le_refl _⟩
  have hte : sInf E ∈ E := hEc.sInf_mem hEn
  set te := sInf E with hted
  have hte1 : x t1 ≤ x te := hte.1
  have hte2 : t1 + δ / 2 ≤ te := hte.2.1
  have hte3 : te ≤ tb := hte.2.2
  have hteT : te ≤ t0 + T := hte3.trans htb.2
  have hbelow : ∀ t ∈ Ioo t1 te, x t < x t1 := by
    intro t ht
    by_contra h
    have h := not_lt.1 h
    rcases le_or_gt t (t1 + δ) with h5 | h5
    · exact absurd (hbel t ⟨ht.1, h5⟩) (not_lt.2 h)
    · have : te ≤ t := csInf_le hEc.bddBelow ⟨h, by linarith, by linarith [ht.2]⟩
      linarith [ht.2]
  have h1e : t1 < te := by linarith
  have hteq : x te = x t1 := by
    apply le_antisymm _ hte1
    have hcl : te ∈ closure (Ioo t1 te) := by
      rw [closure_Ioo h1e.ne]; exact right_mem_Icc.2 h1e.le
    exact closure_minimal (fun t ht => (hbelow t ht).le) (isClosed_le cx continuous_const) hcl
  have hue : 0 < u te := by
    have h1 : 0 ≤ u te := by
      by_contra h
      have h : u te < 0 := not_le.1 h
      -- u < 0 near te gives x > x te before te
      have h2 : ∀ᶠ t in 𝓝 te, u t < 0 := cu.continuousAt.eventually (gt_mem_nhds h)
      obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h2
      have hρ0 : 0 < min ρ (te - t1) := lt_min hρ (by linarith)
      have hρ1 := min_le_left ρ (te - t1)
      have hρ2 := min_le_right ρ (te - t1)
      have h4 : StrictMonoOn (fun t => - x t) (Icc (te - min ρ (te - t1) / 2) te) :=
        strictMonoOn_of_hasDeriv (u := fun t => - u t) (fun t => (hx t).neg)
          (fun t ht => by
            have := h3 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
            linarith)
      have h5 := h4 (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith : te - min ρ (te - t1) / 2 < te)
      have h6 := hbelow (te - min ρ (te - t1) / 2) ⟨by linarith, by linarith⟩
      simp only at h5
      linarith
    rcases h1.lt_or_eq with h | h
    · exact h
    · exact (inj t1 te h1e (by linarith) hteq.symm (by rw [ht1z]; exact h)).elim
  obtain ⟨r, hrc, hr1, hr2⟩ := exists_inv h01.le cx.continuousOn hxm
  have hdc : ContinuousOn (fun t => u t - u (r (x t))) (Icc (t1 + δ / 2) te) := by
    apply cu.continuousOn.sub
    refine cu.comp_continuousOn (hrc.comp cx.continuousOn ?_)
    intro t ht
    refine ⟨hmin t, ?_⟩
    rcases ht.2.lt_or_eq with h | h
    · exact (hbelow t ⟨by linarith [ht.1], h⟩).le
    · rw [h, hteq]
  have hrm : ∀ t ∈ Icc (t1 + δ / 2) te, x t ∈ Icc (x t0) (x t1) := by
    intro t ht
    refine ⟨hmin t, ?_⟩
    rcases ht.2.lt_or_eq with h | h
    · exact (hbelow t ⟨by linarith [ht.1], h⟩).le
    · rw [h, hteq]
  have hnn : ∀ s ∈ Icc t0 t1, 0 ≤ u s := by
    intro s hs
    rcases hs.1.lt_or_eq with h | h
    · rcases hs.2.lt_or_eq with h' | h'
      · exact (hpos s ⟨h, h'⟩).le
      · rw [h', ht1z]
    · rw [← h, u0]
  have hA : u (t1 + δ / 2) - u (r (x (t1 + δ / 2))) ≤ 0 := by
    have h1 := hδ1 (t1 + δ / 2) ⟨by linarith, by linarith⟩
    have h2 := hnn _ (hr1 _ (hrm _ (left_mem_Icc.2 hte2))).1
    linarith
  have hB : 0 ≤ u te - u (r (x te)) := by
    rw [hteq, hr2 t1 (right_mem_Icc.2 h01.le), ht1z]; linarith
  obtain ⟨ts, hts, hts0⟩ := intermediate_value_Icc hte2 hdc ⟨hA, hB⟩
  have hmem := hr1 _ (hrm ts hts)
  have hts0 : u ts = u (r (x ts)) := by simp only at hts0; linarith
  rcases hmem.1.1.lt_or_eq with h | h
  · exact inj (r (x ts)) ts (by linarith [hmem.1.2, hts.1]) (by linarith [hts.2]) hmem.2 hts0.symm
  · -- r = t0, x ts = x t0
    have h7 : x ts = x t0 := by rw [← hmem.2, ← h]
    rcases (hts.2.trans hteT).lt_or_eq with h8 | h8
    · exact inj t0 ts (by linarith [hts.1]) h8 h7.symm (by rw [hts0, ← h])
    · have h9 : ts = te := le_antisymm hts.2 (by linarith)
      rw [h9, hteq] at h7
      linarith

/-- The curve consists of one upper and one lower arc. -/
theorem arc {x u u' : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hx : ∀ t, HasDerivAt x (u t) t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hz : ∀ t, u t = 0 → u' t ≠ 0)
    (px : ∀ t, x (t + T) = x t) (pu : ∀ t, u (t + T) = u t)
    (inj : ∀ s t, s < t → t < s + T → x s = x t → u s = u t → False) :
    ∃ t0 t1, t0 < t1 ∧ t1 < t0 + T ∧ u t0 = 0 ∧ u t1 = 0 ∧ (∀ t ∈ Ioo t0 t1, 0 < u t) ∧
      (∀ t ∈ Ioo t1 (t0 + T), u t < 0) := by
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hper : Function.Periodic x T := px
  obtain ⟨t0, -, h0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) cx.continuousOn
  have hmin : ∀ t, x t0 ≤ x t := by
    intro t
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hT t
    rw [hxy]
    exact h0 ⟨hy.1, hy.2.le⟩
  obtain ⟨t1, h01, h1T, u0, u1, hp, hle⟩ := arc_half hT hx hu hz px pu inj hmin
  have hxr : ∀ t, HasDerivAt (fun s => x (-s)) (- u (-t)) t := by
    intro t
    refine HasDerivAt.congr_deriv ((hx (-t)).comp t (hasDerivAt_neg t)) (by ring)
  have hur : ∀ t, HasDerivAt (fun s => - u (-s)) (u' (-t)) t := by
    intro t
    refine HasDerivAt.congr_deriv ((hu (-t)).comp t (hasDerivAt_neg t)).neg (by ring)
  obtain ⟨s1, hs1, hs2, hs3, hs4, hs5, hs6⟩ := arc_half (x := fun s => x (-s)) (u := fun s => - u (-s))
    (u' := fun s => u' (-s)) (t0 := -(t0 + T)) hT hxr hur
    (fun t ht => hz _ (by simpa using ht))
    (fun t => by
      have := px (-(t + T)); rw [← this]; congr 1; ring)
    (fun t => by
      have := pu (-(t + T)); rw [← this]; congr 2; ring)
    (fun s t h1 h2 h3 h4 => inj (-t) (-s) (by linarith) (by linarith) h3.symm (by simpa using h4.symm))
    (fun t => by
      have := hmin (-t); simp only [neg_neg]; rw [px]; exact this)
  have hs4 : u (-s1) = 0 := by simpa using hs4
  have hneg : ∀ t ∈ Ioo (-s1) (t0 + T), u t < 0 := by
    intro t ht
    have := hs5 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [neg_neg] at this
    linarith
  have h12 : t1 ≤ -s1 := by
    by_contra h
    have h := not_le.1 h
    have hq : max t0 (-s1) < t1 := max_lt h01 h
    have hq1 := le_max_left t0 (-s1)
    have hq2 := le_max_right t0 (-s1)
    have h1 := hp ((max t0 (-s1) + t1) / 2) ⟨by linarith, by linarith⟩
    have h2 := hneg ((max t0 (-s1) + t1) / 2) ⟨by linarith, by linarith⟩
    linarith
  have h2T : -s1 < t0 + T := by linarith
  have e1 : x (-s1) ≤ x t1 := hle (-s1) ⟨h12, h2T.le⟩
  have e2 : x t1 ≤ x (-s1) := by
    have := hs6 (-t1) ⟨by linarith, by linarith⟩
    simpa using this
  rcases h12.lt_or_eq with h | h
  · exact (inj t1 (-s1) h (by linarith) (le_antisymm e2 e1) (by rw [u1, hs4])).elim
  · refine ⟨t0, t1, h01, h1T, u0, u1, hp, ?_⟩
    rw [h]
    exact hneg

-- part 2
lemma mono_le {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      exact h x hx
  exact hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma mono_lt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  have hm : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x hx).deriv]
    exact h x hx
  exact hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- last point where `0 ≤ d` -/
lemma exists_last {d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn d (Icc a b))
    (ha : 0 ≤ d a) : ∃ c ∈ Icc a b, 0 ≤ d c ∧ ∀ x ∈ Ioc c b, d x < 0 := by
  have hcomp : IsCompact (Icc a b ∩ d ⁻¹' (Ici 0)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨c, hcm, hcu⟩ := hcomp.exists_isGreatest ⟨a, left_mem_Icc.2 hab, ha⟩
  refine ⟨c, hcm.1, hcm.2, fun x hx => ?_⟩
  by_contra hx0
  push Not at hx0
  exact absurd (hcu ⟨⟨hcm.1.1.trans hx.1.le, hx.2⟩, hx0⟩) (not_le.2 hx.1)

lemma nonneg_of_bound {d d' : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hc : ContinuousOn d (Icc a b))
    (ha : 0 ≤ d a) (hd : ∀ x ∈ Ioo a b, HasDerivAt d (d' x) x)
    (h : ∀ x ∈ Ioo a b, d x < 0 → L * d x ≤ d' x) : 0 ≤ d b := by
  by_contra hb
  push Not at hb
  obtain ⟨c, hcm, hc0, hcl⟩ := exists_last hab hc ha
  have hcb : c < b := lt_of_le_of_ne hcm.2 (fun e => by rw [e] at hc0; linarith)
  have key := mono_le (f := fun x => d x * Real.exp (-L * x))
    (f' := fun x => (d' x - L * d x) * Real.exp (-L * x)) hcb.le
    (ContinuousOn.mul (hc.mono (Icc_subset_Icc_left hcm.1)) (by fun_prop))
    (fun x hx => by
      have h1 := hd x ⟨hcm.1.trans_lt hx.1, hx.2⟩
      have h2 : HasDerivAt (fun x => Real.exp (-L * x)) (Real.exp (-L * x) * (-L)) x := by
        have h3 : HasDerivAt (fun x : ℝ => -L * x) (-L) x := by
          simpa using (hasDerivAt_id x).const_mul (-L)
        exact h3.exp
      have h4 := h1.mul h2
      refine HasDerivAt.congr_deriv h4 ?_
      ring)
    (fun x hx => mul_nonneg (by
      have := h x ⟨hcm.1.trans_lt hx.1, hx.2⟩ (hcl x ⟨hx.1, hx.2.le⟩)
      linarith) (Real.exp_pos _).le)
  have e1 : 0 ≤ d c * Real.exp (-L * c) := mul_nonneg hc0 (Real.exp_pos _).le
  have e2 : d b * Real.exp (-L * b) < 0 := mul_neg_of_neg_of_pos hb (Real.exp_pos _)
  linarith

/-- branch data -/
structure Br (k : ℝ → ℝ) (ε Fm Fe : ℝ) (w s : ℝ → ℝ) : Prop where
  lt : Fm < Fe
  cw : ContinuousOn w (Icc Fm Fe)
  cs : ContinuousOn s (Icc Fm Fe)
  pos : ∀ F ∈ Ico Fm Fe, 0 < w F
  dw : ∀ F ∈ Ioo Fm Fe, HasDerivAt w (k F / w F - ε) F
  ds : ∀ F ∈ Ioo Fm Fe, HasDerivAt s (1 / w F) F
  we : w Fe = 0
  sm : s Fm = 0

lemma Br.nonneg {k : ℝ → ℝ} {ε Fm Fe : ℝ} {w s : ℝ → ℝ} (h : Br k ε Fm Fe w s) :
    ∀ F ∈ Icc Fm Fe, 0 ≤ w F := by
  intro F hF
  rcases eq_or_lt_of_le hF.2 with h1 | h1
  · rw [h1, h.we]
  · exact (h.pos F ⟨hF.1, h1⟩).le

lemma inner_cmp {k1 k2 : ℝ → ℝ} {ε Fm F1 F2 : ℝ} {w1 s1 w2 s2 : ℝ → ℝ}
    (h1 : Br k1 ε Fm F1 w1 s1) (h2 : Br k2 ε Fm F2 w2 s2) (hε : |ε| ≤ 1) (h0 : w1 Fm = w2 Fm)
    {F0 : ℝ} (hF : Fm ≤ F0) (hF1 : F0 < F1) (hF2 : F0 < F2)
    (hk : ∀ F ∈ Ioo Fm F0, k2 F ≤ k1 F) : w2 F0 ≤ w1 F0 := by
  have hs1 : Icc Fm F0 ⊆ Icc Fm F1 := Icc_subset_Icc_right hF1.le
  have hs2 : Icc Fm F0 ⊆ Icc Fm F2 := Icc_subset_Icc_right hF2.le
  have hcs : ContinuousOn (fun F => w1 F + w2 F) (Icc Fm F0) :=
    (h1.cw.mono hs1).add (h2.cw.mono hs2)
  obtain ⟨c, hc, hcmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hF) hcs
  have p1 : ∀ F ∈ Icc Fm F0, 0 < w1 F := fun F hF' => h1.pos F ⟨hF'.1, hF'.2.trans_lt hF1⟩
  have p2 : ∀ F ∈ Icc Fm F0, 0 < w2 F := fun F hF' => h2.pos F ⟨hF'.1, hF'.2.trans_lt hF2⟩
  set m := w1 c + w2 c with hm
  have hm0 : 0 < m := add_pos (p1 c hc) (p2 c hc)
  have hmle : ∀ F ∈ Icc Fm F0, m ≤ w1 F + w2 F := fun F hF' => hcmin hF'
  have key := nonneg_of_bound (d := fun F => (w1 F ^ 2 - w2 F ^ 2) / 2)
    (d' := fun F => (k1 F - k2 F) - ε * (w1 F - w2 F)) (L := 2 / m) hF
    (by
      have a1 := h1.cw.mono hs1
      have a2 := h2.cw.mono hs2
      exact ((a1.pow 2).sub (a2.pow 2)).div_const 2)
    (by simp [h0])
    (fun x hx => by
      have hx' : x ∈ Icc Fm F0 := Ioo_subset_Icc_self hx
      have e1 := h1.dw x ⟨hx.1, hx.2.trans hF1⟩
      have e2 := h2.dw x ⟨hx.1, hx.2.trans hF2⟩
      have := ((e1.pow 2).sub (e2.pow 2)).div_const 2
      refine HasDerivAt.congr_deriv this ?_
      have := (p1 x hx').ne'
      have := (p2 x hx').ne'
      push_cast
      field_simp
      ring)
    (fun x hx hneg => by
      have hx' : x ∈ Icc Fm F0 := Ioo_subset_Icc_self hx
      have q1 := p1 x hx'
      have q2 := p2 x hx'
      have q3 := hmle x hx'
      have hdiff : w1 x - w2 x < 0 := by
        by_contra hcon
        push Not at hcon
        have : 0 ≤ (w1 x - w2 x) * (w1 x + w2 x) := mul_nonneg hcon (by linarith)
        nlinarith
      have e1 : 2 / m * ((w1 x ^ 2 - w2 x ^ 2) / 2) ≤ w1 x - w2 x := by
        have : 2 / m * ((w1 x ^ 2 - w2 x ^ 2) / 2) = (w1 x - w2 x) * ((w1 x + w2 x) / m) := by
          field_simp
          ring
        rw [this]
        have h3 : 1 ≤ (w1 x + w2 x) / m := by rw [le_div_iff₀ hm0]; linarith
        nlinarith
      have e2 : w1 x - w2 x ≤ - ε * (w1 x - w2 x) := by
        have := (abs_le.1 hε)
        nlinarith
      have e3 := hk x hx
      linarith)
  have q1 := p1 F0 (right_mem_Icc.2 hF)
  have q2 := p2 F0 (right_mem_Icc.2 hF)
  by_contra hcon
  push Not at hcon
  nlinarith

lemma outer_persist {k1 k2 : ℝ → ℝ} {ε a b : ℝ} {w1 w2 : ℝ → ℝ} (hab : a ≤ b)
    (c1 : ContinuousOn w1 (Icc a b)) (c2 : ContinuousOn w2 (Icc a b))
    (p1 : ∀ F ∈ Ioo a b, 0 < w1 F) (p2 : ∀ F ∈ Ioo a b, 0 < w2 F)
    (d1 : ∀ F ∈ Ioo a b, HasDerivAt w1 (k1 F / w1 F - ε) F)
    (d2 : ∀ F ∈ Ioo a b, HasDerivAt w2 (k2 F / w2 F - ε) F)
    (hk : ∀ F ∈ Ioo a b, k1 F ≤ k2 F) (hk2 : ∀ F ∈ Ioo a b, k2 F < 0)
    (h0 : w1 a < w2 a) : w1 b < w2 b := by
  have hc : ContinuousOn (fun F => w1 F - w2 F) (Icc a b) := c1.sub c2
  have main : ∀ x ∈ Icc a b, (∀ y ∈ Ico a x, w1 y - w2 y < 0) → w1 x - w2 x ≤ w1 a - w2 a := by
    intro x hx hy
    have := mono_le (f := fun F => -(w1 F - w2 F))
      (f' := fun F => -((k1 F / w1 F - ε) - (k2 F / w2 F - ε))) hx.1
      ((hc.mono (Icc_subset_Icc_right hx.2)).neg)
      (fun F hF => ((d1 F ⟨hF.1, hF.2.trans_le hx.2⟩).sub (d2 F ⟨hF.1, hF.2.trans_le hx.2⟩)).neg)
      (fun F hF => by
        have hF' : F ∈ Ioo a b := ⟨hF.1, hF.2.trans_le hx.2⟩
        have q1 := p1 F hF'
        have q2 := p2 F hF'
        have q3 := hy F ⟨hF.1.le, hF.2⟩
        have q4 := hk F hF'
        have q5 := hk2 F hF'
        have e1 : k1 F / w1 F ≤ k2 F / w1 F := div_le_div_of_nonneg_right q4 q1.le
        have e2 : k2 F / w1 F ≤ k2 F / w2 F := by
          rw [div_le_div_iff₀ q1 q2]
          nlinarith
        linarith)
    linarith
  by_contra hcon
  push Not at hcon
  have hcomp : IsCompact (Icc a b ∩ (fun F => w1 F - w2 F) ⁻¹' (Ici 0)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨c, hcm, hcl⟩ := hcomp.exists_isLeast ⟨b, right_mem_Icc.2 hab, by simpa using hcon⟩
  have h1 := main c hcm.1 (fun y hy => by
    by_contra hy0
    push Not at hy0
    exact absurd (hcl ⟨⟨hy.1, hy.2.le.trans hcm.1.2⟩, hy0⟩) (not_le.2 hy.2))
  have h2 : 0 ≤ w1 c - w2 c := hcm.2
  linarith

lemma exterior {k1 k2 : ℝ → ℝ} {ε Fm F1 F2 lam mu : ℝ} {w1 s1 w2 s2 : ℝ → ℝ}
    (h1 : Br k1 ε Fm F1 w1 s1) (h2 : Br k2 ε Fm F2 w2 s2) (hε : |ε| ≤ 1) (h0 : w1 Fm = w2 Fm)
    (hk2 : ∀ F ∈ Ioo Fm F2, k2 F < 0) (h12 : F1 < F2) (hlam : lam * F2 + mu = F1)
    (H1 : ∀ F0 ∈ Ioo Fm F1, k1 F0 < k2 F0 → ∀ F ∈ Ioo F0 F1, k1 F ≤ k2 F)
    (H2 : ∀ F0 ∈ Ioo Fm F1, k1 F0 < k2 F0 → 0 < lam ∧ ∀ F ∈ Ioo F0 F2, lam * F + mu < F ∧
      (F0 < lam * F + mu → k1 (lam * F + mu) ≤ lam * k2 F)) : s1 F1 < s2 F2 := by
  have hsub : Icc Fm F1 ⊆ Icc Fm F2 := Icc_subset_Icc_right h12.le
  have hG : ∀ F ∈ Ioo Fm F1, w1 F < w2 F → ∃ F0 ∈ Ioo Fm F, k1 F0 < k2 F0 := by
    intro F hF hw
    by_contra hcon
    push Not at hcon
    exact absurd (inner_cmp h1 h2 hε h0 hF.1.le hF.2 (hF.2.trans h12) hcon) (not_le.2 hw)
  obtain ⟨Fu, hFu, hFu0, hFul⟩ := exists_last (d := fun F => w1 F - w2 F) h1.lt.le
    (h1.cw.sub (h2.cw.mono hsub)) (by simp [h0])
  have hw2F1 : 0 < w2 F1 := h2.pos F1 ⟨h1.lt.le, h12⟩
  have hFuF1 : Fu < F1 := by
    refine lt_of_le_of_ne hFu.2 (fun e => ?_)
    rw [e, h1.we] at hFu0
    linarith
  have hG' : ∀ F, Fu < F → ∃ F0 ∈ Ioo Fm F1, F0 < F ∧ k1 F0 < k2 F0 := by
    intro F hF
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hF hFuF1)
    have hy3 := hFul y ⟨hy1, hy2.le.trans (min_le_right _ _)⟩
    obtain ⟨F0, hF0, hk⟩ := hG y ⟨hFu.1.trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩
      (by linarith)
    exact ⟨F0, ⟨hF0.1, hF0.2.trans (hy2.trans_le (min_le_right _ _))⟩,
      hF0.2.trans (hy2.trans_le (min_le_left _ _)), hk⟩
  -- on `[Fm, Fu]`
  have hin : ∀ F ∈ Icc Fm Fu, w2 F ≤ w1 F := by
    intro F hF
    by_contra hcon
    push Not at hcon
    have hFm : Fm < F := lt_of_le_of_ne hF.1 (fun e => by rw [← e, h0] at hcon; exact lt_irrefl _ hcon)
    obtain ⟨F0, hF0, hk⟩ := hG F ⟨hFm, hF.2.trans_lt hFuF1⟩ hcon
    have := outer_persist (k1 := k1) (k2 := k2) (ε := ε) (w1 := w1) (w2 := w2) hF.2
      (h1.cw.mono (Icc_subset_Icc hF.1 hFu.2)) (h2.cw.mono (Icc_subset_Icc hF.1 (hFu.2.trans h12.le)))
      (fun x hx => h1.pos x ⟨hF.1.trans hx.1.le, hx.2.trans hFuF1⟩)
      (fun x hx => h2.pos x ⟨hF.1.trans hx.1.le, hx.2.trans (hFuF1.trans h12)⟩)
      (fun x hx => h1.dw x ⟨hF.1.trans_lt hx.1, hx.2.trans hFuF1⟩)
      (fun x hx => h2.dw x ⟨hF.1.trans_lt hx.1, hx.2.trans (hFuF1.trans h12)⟩)
      (fun x hx => H1 F0 ⟨hF0.1, hF0.2.trans (hF.2.trans_lt hFuF1)⟩ hk x
        ⟨hF0.2.trans hx.1, hx.2.trans hFuF1⟩)
      (fun x hx => hk2 x ⟨hF.1.trans_lt hx.1, hx.2.trans (hFuF1.trans h12)⟩) hcon
    linarith
  have hs1 : s1 Fu ≤ s2 Fu := by
    have := mono_le (f := fun F => s2 F - s1 F) (f' := fun F => 1 / w2 F - 1 / w1 F) hFu.1
      ((h2.cs.mono (Icc_subset_Icc_right (hFuF1.trans h12).le)).sub
        (h1.cs.mono (Icc_subset_Icc_right hFuF1.le)))
      (fun F hF => (h2.ds F ⟨hF.1, hF.2.trans (hFuF1.trans h12)⟩).sub
        (h1.ds F ⟨hF.1, hF.2.trans hFuF1⟩))
      (fun F hF => by
        have a := hin F (Ioo_subset_Icc_self hF)
        have b := h2.pos F ⟨hF.1.le, hF.2.trans (hFuF1.trans h12)⟩
        have := one_div_le_one_div_of_le b a
        linarith)
    simp only [h1.sm, h2.sm] at this
    linarith
  obtain ⟨F00, hF00, _, hk00⟩ := hG' F1 hFuF1
  have hlam0 : 0 < lam := (H2 F00 hF00 hk00).1
  have hphi : ∀ F ∈ Ioo Fu F2, lam * F + mu < F := by
    intro F hF
    obtain ⟨F0, hF0, h3, hk⟩ := hG' F hF.1
    exact ((H2 F0 hF0 hk).2 F ⟨h3, hF.2⟩).1
  have hphiu : lam * Fu + mu ≤ Fu := by
    have h3 : ContinuousWithinAt (fun F : ℝ => F - (lam * F + mu)) (Ioi Fu) Fu := by
      fun_prop
    have h4 := ge_of_tendsto (b := (0 : ℝ)) h3 (by
      filter_upwards [Ioo_mem_nhdsGT (hFuF1.trans h12)] with F hF
      have := hphi F hF
      linarith)
    linarith
  set Fv := (Fu - mu) / lam with hFv
  have hFv1 : lam * Fv + mu = Fu := by rw [hFv]; field_simp; ring
  have hFuv : Fu ≤ Fv := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hFv2 : Fv < F2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hphiI : ∀ F ∈ Ioo Fv F2, lam * F + mu ∈ Ioo Fu F1 := by
    intro F hF
    constructor
    · nlinarith [hF.1]
    · nlinarith [hF.2]
  have hphiC : ∀ F ∈ Icc Fv F2, lam * F + mu ∈ Icc Fm F1 := by
    intro F hF
    constructor
    · nlinarith [hF.1, hFu.1]
    · nlinarith [hF.2]
  have hcphi : ContinuousOn (fun F : ℝ => lam * F + mu) (Icc Fv F2) := by fun_prop
  have hKle : ∀ F ∈ Ioo Fv F2, k1 (lam * F + mu) / lam ≤ k2 F := by
    intro F hF
    have h3 := hphiI F hF
    obtain ⟨F0, hF0, h4, hk⟩ := hG' (min F (lam * F + mu)) (lt_min (hFuv.trans_lt hF.1) h3.1)
    have h5 := ((H2 F0 hF0 hk).2 F ⟨h4.trans_le (min_le_left _ _), hF.2⟩).2
      (h4.trans_le (min_le_right _ _))
    rw [div_le_iff₀ hlam0]
    linarith
  have hdphi : ∀ F : ℝ, HasDerivAt (fun F : ℝ => lam * F + mu) lam F := fun F => by
    simpa using ((hasDerivAt_id F).const_mul lam).add_const mu
  have hq : ∀ F ∈ Icc Fv F2, w2 F ≤ w1 (lam * F + mu) / lam := by
    intro F hF
    by_contra hcon
    push Not at hcon
    have hsb : Icc F F2 ⊆ Icc Fv F2 := Icc_subset_Icc_left hF.1
    have := outer_persist (k1 := fun F => k1 (lam * F + mu) / lam) (k2 := k2) (ε := ε)
      (w1 := fun F => w1 (lam * F + mu) / lam) (w2 := w2) hF.2
      (((h1.cw.comp hcphi hphiC).mono hsb).div_const lam)
      (h2.cw.mono (Icc_subset_Icc_left (hFu.1.trans (hFuv.trans hF.1))))
      (fun x hx => div_pos (h1.pos _ ⟨hFu.1.trans (hphiI x ⟨hF.1.trans_lt hx.1, hx.2⟩).1.le,
        (hphiI x ⟨hF.1.trans_lt hx.1, hx.2⟩).2⟩) hlam0)
      (fun x hx => h2.pos x ⟨hFu.1.trans (hFuv.trans (hF.1.trans hx.1.le)), hx.2⟩)
      (fun x hx => by
        have hx' := hphiI x ⟨hF.1.trans_lt hx.1, hx.2⟩
        have e1 := h1.dw _ ⟨hFu.1.trans_lt hx'.1, hx'.2⟩
        have e2 := (HasDerivAt.comp x e1 (hdphi x)).div_const lam
        refine HasDerivAt.congr_deriv e2 ?_
        have : w1 (lam * x + mu) ≠ 0 := (h1.pos _ ⟨hFu.1.trans hx'.1.le, hx'.2⟩).ne'
        field_simp)
      (fun x hx => h2.dw x ⟨hFu.1.trans_lt (hFuv.trans_lt (hF.1.trans_lt hx.1)), hx.2⟩)
      (fun x hx => hKle x ⟨hF.1.trans_lt hx.1, hx.2⟩)
      (fun x hx => hk2 x ⟨hFu.1.trans_lt (hFuv.trans_lt (hF.1.trans_lt hx.1)), hx.2⟩)
      hcon
    simp only [hlam, h1.we, h2.we, zero_div] at this
    exact lt_irrefl _ this
  -- time comparison
  have hE : ∀ a b, Fv ≤ a → a ≤ b → b ≤ F2 →
      s2 a - s1 (lam * a + mu) ≤ s2 b - s1 (lam * b + mu) := by
    intro a b ha hab hb
    have hsb : Icc a b ⊆ Icc Fv F2 := Icc_subset_Icc ha hb
    refine mono_le (f := fun F => s2 F - s1 (lam * F + mu))
      (f' := fun F => 1 / w2 F - 1 / w1 (lam * F + mu) * lam) hab ?_ ?_ ?_
    · exact (h2.cs.mono (hsb.trans (Icc_subset_Icc_left (hFu.1.trans hFuv)))).sub
        ((h1.cs.comp hcphi hphiC).mono hsb)
    · intro x hx
      have hx0 : x ∈ Ioo Fv F2 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
      have hx' := hphiI x hx0
      exact (h2.ds x ⟨hFu.1.trans_lt (hFuv.trans_lt hx0.1), hx0.2⟩).sub
        (HasDerivAt.comp x (h1.ds _ ⟨hFu.1.trans_lt hx'.1, hx'.2⟩) (hdphi x))
    · intro x hx
      have hx0 : x ∈ Ioo Fv F2 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
      have hx' := hphiI x hx0
      have a1 := hq x (Ioo_subset_Icc_self hx0)
      have a2 := h2.pos x ⟨hFu.1.trans (hFuv.trans hx0.1.le), hx0.2⟩
      have a3 := h1.pos _ ⟨hFu.1.trans hx'.1.le, hx'.2⟩
      have a4 : 1 / w1 (lam * x + mu) * lam = 1 / (w1 (lam * x + mu) / lam) := by
        field_simp
      rw [a4]
      have := one_div_le_one_div_of_le a2 a1
      linarith
  have hE1 := hE Fv F2 le_rfl hFv2.le le_rfl
  rw [hlam, hFv1] at hE1
  rcases eq_or_lt_of_le hFuv with heq | hlt
  · -- `Fu = Fv`
    have hu1 : lam * Fu + mu = Fu := by rw [← heq] at hFv1; exact hFv1
    have hw1u : 0 < w1 Fu := h1.pos Fu ⟨hFu.1, hFuF1⟩
    have hwu : w1 Fu = w2 Fu := by
      apply le_antisymm _ (hin Fu ⟨hFu.1, le_rfl⟩)
      have hcw : ContinuousOn (fun F => w2 F - w1 F) (Icc Fm F1) := (h2.cw.mono hsub).sub h1.cw
      have h3 : ContinuousWithinAt (fun F => w2 F - w1 F) (Ioo Fu F1) Fu :=
        (hcw Fu hFu).mono (fun x hx => ⟨hFu.1.trans hx.1.le, hx.2.le⟩)
      have hne : (𝓝[Ioo Fu F1] Fu).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hFuF1]; infer_instance
      have h4 := ge_of_tendsto (b := (0 : ℝ)) h3 (by
        filter_upwards [self_mem_nhdsWithin] with F hF
        have := hFul F ⟨hF.1, hF.2.le⟩
        linarith)
      linarith
    have hlam1 : lam < 1 := by
      have h3 := hq Fu ⟨heq.symm.le, (hFuF1.trans h12).le⟩
      rw [hu1, ← hwu, le_div_iff₀ hlam0] at h3
      have h4 : lam ≤ 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      refine lt_of_le_of_ne h4 (fun e => ?_)
      rw [e] at hu1 hlam
      linarith
    have hqs : w2 Fu < w1 (lam * Fu + mu) / lam := by
      rw [hu1, ← hwu, lt_div_iff₀ hlam0]
      nlinarith
    have hcq : ContinuousOn (fun F => w1 (lam * F + mu) / lam - w2 F) (Icc Fv F2) :=
      ((h1.cw.comp hcphi hphiC).div_const lam).sub
        (h2.cw.mono (Icc_subset_Icc_left (hFu.1.trans hFuv)))
    have h3 : ContinuousWithinAt (fun F => w1 (lam * F + mu) / lam - w2 F) (Ioo Fv F2) Fv :=
      (hcq Fv ⟨le_rfl, hFv2.le⟩).mono Ioo_subset_Icc_self
    have h4 : ∀ᶠ F in 𝓝[>] Fv, 0 < w1 (lam * F + mu) / lam - w2 F := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hFv2]
      refine h3.eventually (lt_mem_nhds ?_)
      rw [← heq]
      linarith
    obtain ⟨y, hy, hy2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hFv2).1 h4
    have hy' : Fv < min y F2 := lt_min hy hFv2
    obtain ⟨z, hz1, hz2⟩ := exists_between hy'
    have hzF : z < F2 := hz2.trans_le (min_le_right _ _)
    have hstr : s2 Fv - s1 (lam * Fv + mu) < s2 z - s1 (lam * z + mu) := by
      have hsb : Icc Fv z ⊆ Icc Fv F2 := Icc_subset_Icc_right hzF.le
      refine mono_lt (f := fun F => s2 F - s1 (lam * F + mu))
        (f' := fun F => 1 / w2 F - 1 / w1 (lam * F + mu) * lam) hz1 ?_ ?_ ?_
      · exact (h2.cs.mono (hsb.trans (Icc_subset_Icc_left (hFu.1.trans hFuv)))).sub
          ((h1.cs.comp hcphi hphiC).mono hsb)
      · intro x hx
        have hx0 : x ∈ Ioo Fv F2 := ⟨hx.1, hx.2.trans hzF⟩
        have hx' := hphiI x hx0
        exact (h2.ds x ⟨hFu.1.trans_lt (hFuv.trans_lt hx0.1), hx0.2⟩).sub
          (HasDerivAt.comp x (h1.ds _ ⟨hFu.1.trans_lt hx'.1, hx'.2⟩) (hdphi x))
      · intro x hx
        have hx0 : x ∈ Ioo Fv F2 := ⟨hx.1, hx.2.trans hzF⟩
        have hx' := hphiI x hx0
        have a1 : 0 < w1 (lam * x + mu) / lam - w2 x :=
          hy2 ⟨hx.1, hx.2.trans (hz2.trans_le (min_le_left _ _))⟩
        have a2 := h2.pos x ⟨hFu.1.trans (hFuv.trans hx0.1.le), hx0.2⟩
        have a3 := h1.pos _ ⟨hFu.1.trans hx'.1.le, hx'.2⟩
        have a4 : 1 / w1 (lam * x + mu) * lam = 1 / (w1 (lam * x + mu) / lam) := by
          field_simp
        rw [a4]
        have := one_div_lt_one_div_of_lt a2 (by linarith : w2 x < w1 (lam * x + mu) / lam)
        linarith
    have h5 := hE z F2 hz1.le hzF.le le_rfl
    rw [hlam] at h5
    rw [hFv1, ← heq] at hstr
    linarith
  · have : s2 Fu < s2 Fv := by
      refine mono_lt (f := s2) (f' := fun F => 1 / w2 F) hlt
        (h2.cs.mono (Icc_subset_Icc hFu.1 hFv2.le))
        (fun x hx => h2.ds x ⟨hFu.1.trans_lt hx.1, hx.2.trans hFv2⟩)
        (fun x hx => one_div_pos.2 (h2.pos x ⟨hFu.1.trans hx.1.le, hx.2.trans hFv2⟩))
    linarith

lemma inner_all {k1 k2 : ℝ → ℝ} {ε Fm F1 F2 : ℝ} {w1 s1 w2 s2 : ℝ → ℝ}
    (h1 : Br k1 ε Fm F1 w1 s1) (h2 : Br k2 ε Fm F2 w2 s2) (hε : |ε| ≤ 1) (h0 : w1 Fm = w2 Fm)
    (hk2 : ∀ F ∈ Ioo Fm F2, k2 F < 0) (h21 : F2 ≤ F1)
    (H1 : ∀ F0 ∈ Ioo Fm F2, k1 F0 < k2 F0 → ∀ F ∈ Ioo F0 F2, k1 F ≤ k2 F) :
    ∀ F ∈ Icc Fm F2, w2 F ≤ w1 F := by
  intro F hF
  rcases eq_or_lt_of_le hF.2 with e | hF2
  · rw [e, h2.we]
    exact h1.nonneg F2 ⟨h2.lt.le, h21⟩
  by_contra hcon
  push Not at hcon
  have hFm : Fm < F := lt_of_le_of_ne hF.1 (fun e => by rw [← e, h0] at hcon; exact lt_irrefl _ hcon)
  have : ∃ F0 ∈ Ioo Fm F, k1 F0 < k2 F0 := by
    by_contra hcon'
    push Not at hcon'
    exact absurd (inner_cmp h1 h2 hε h0 hF.1 (hF2.trans_le h21) hF2 hcon') (not_le.2 hcon)
  obtain ⟨F0, hF0, hk⟩ := this
  have := outer_persist (k1 := k1) (k2 := k2) (ε := ε) (w1 := w1) (w2 := w2) hF.2
    (h1.cw.mono (Icc_subset_Icc hF.1 h21)) (h2.cw.mono (Icc_subset_Icc_left hF.1))
    (fun x hx => h1.pos x ⟨hF.1.trans hx.1.le, hx.2.trans_le h21⟩)
    (fun x hx => h2.pos x ⟨hF.1.trans hx.1.le, hx.2⟩)
    (fun x hx => h1.dw x ⟨hF.1.trans_lt hx.1, hx.2.trans_le h21⟩)
    (fun x hx => h2.dw x ⟨hF.1.trans_lt hx.1, hx.2⟩)
    (fun x hx => H1 F0 ⟨hF0.1, hF0.2.trans hF2⟩ hk x ⟨hF0.2.trans hx.1, hx.2⟩)
    (fun x hx => hk2 x ⟨hF.1.trans_lt hx.1, hx.2⟩) hcon
  rw [h2.we] at this
  exact absurd (h1.nonneg F2 ⟨h2.lt.le, h21⟩) (not_le.2 this)

theorem tstar {k1 k2 : ℝ → ℝ} {Fm F1 F2 lam mu : ℝ} {wt1 st1 wb1 sb1 wt2 st2 wb2 sb2 : ℝ → ℝ}
    (t1 : Br k1 1 Fm F1 wt1 st1) (b1 : Br k1 (-1) Fm F1 wb1 sb1)
    (t2 : Br k2 1 Fm F2 wt2 st2) (b2 : Br k2 (-1) Fm F2 wb2 sb2)
    (ht : wt1 Fm = wt2 Fm) (hb : wb1 Fm = wb2 Fm) (hs : st1 F1 + sb1 F1 = st2 F2 + sb2 F2)
    (hk2 : ∀ F ∈ Ioo Fm F2, k2 F < 0) (hlam : lam * F2 + mu = F1)
    (H1 : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 → ∀ F ∈ Ioo F0 F1, F < F2 → k1 F ≤ k2 F)
    (H2 : F1 < F2 → ∀ F0 ∈ Ioo Fm F1, k1 F0 < k2 F0 → 0 < lam ∧ ∀ F ∈ Ioo F0 F2, lam * F + mu < F ∧
      (F0 < lam * F + mu → k1 (lam * F + mu) ≤ lam * k2 F)) :
    F1 = F2 ∧ ∀ F ∈ Ioo Fm F1, k1 F = k2 F := by
  rcases lt_or_ge F1 F2 with h12 | h21
  · exfalso
    have a := exterior t1 t2 (by norm_num) ht hk2 h12 hlam
      (fun F0 hF0 hk F hF => H1 F0 hF0 (hF0.2.trans h12) hk F hF (hF.2.trans h12)) (H2 h12)
    have b := exterior b1 b2 (by norm_num) hb hk2 h12 hlam
      (fun F0 hF0 hk F hF => H1 F0 hF0 (hF0.2.trans h12) hk F hF (hF.2.trans h12)) (H2 h12)
    linarith
  · have H1' : ∀ F0 ∈ Ioo Fm F2, k1 F0 < k2 F0 → ∀ F ∈ Ioo F0 F2, k1 F ≤ k2 F :=
      fun F0 hF0 hk F hF => H1 F0 ⟨hF0.1, hF0.2.trans_le h21⟩ hF0.2 hk F
        ⟨hF.1, hF.2.trans_le h21⟩ hF.2
    have it := inner_all t1 t2 (by norm_num) ht hk2 h21 H1'
    have ib := inner_all b1 b2 (by norm_num) hb hk2 h21 H1'
    have hsub : Icc Fm F2 ⊆ Icc Fm F1 := Icc_subset_Icc_right h21
    have dsq : ∀ {k : ℝ → ℝ} {ε Fe : ℝ} {w s : ℝ → ℝ}, Br k ε Fm Fe w s → ∀ F ∈ Ioo Fm Fe,
        HasDerivAt (fun F => w F ^ 2 / 2) (k F - ε * w F) F := by
      intro k ε Fe w s h F hF
      have := ((h.dw F hF).pow 2).div_const 2
      refine HasDerivAt.congr_deriv this ?_
      have := (h.pos F ⟨hF.1.le, hF.2⟩).ne'
      push_cast
      field_simp
    have csq : ∀ {k : ℝ → ℝ} {ε Fe : ℝ} {w s : ℝ → ℝ}, Br k ε Fm Fe w s →
        ContinuousOn (fun F => w F ^ 2 / 2) (Icc Fm Fe) := by
      intro k ε Fe w s h
      exact (h.cw.pow 2).div_const 2
    -- P is antitone
    have hP : ∀ a b, Fm ≤ a → a ≤ b → b ≤ F2 →
        (wt1 b ^ 2 / 2 - wb1 b ^ 2 / 2) - (wt2 b ^ 2 / 2 - wb2 b ^ 2 / 2) ≤
        (wt1 a ^ 2 / 2 - wb1 a ^ 2 / 2) - (wt2 a ^ 2 / 2 - wb2 a ^ 2 / 2) := by
      intro a b ha hab hb'
      have hsb : Icc a b ⊆ Icc Fm F2 := Icc_subset_Icc ha hb'
      have := mono_le (f := fun F => -((wt1 F ^ 2 / 2 - wb1 F ^ 2 / 2) - (wt2 F ^ 2 / 2 - wb2 F ^ 2 / 2)))
        (f' := fun F => -(((k1 F - 1 * wt1 F) - (k1 F - (-1) * wb1 F)) -
          ((k2 F - 1 * wt2 F) - (k2 F - (-1) * wb2 F)))) hab
        ((((csq t1).mono (hsb.trans hsub)).sub ((csq b1).mono (hsb.trans hsub))).sub
          (((csq t2).mono hsb).sub ((csq b2).mono hsb))).neg
        (fun F hF => by
          have hF2 : F ∈ Ioo Fm F2 := ⟨ha.trans_lt hF.1, hF.2.trans_le hb'⟩
          have hF1 : F ∈ Ioo Fm F1 := ⟨hF2.1, hF2.2.trans_le h21⟩
          exact (((dsq t1 F hF1).sub (dsq b1 F hF1)).sub ((dsq t2 F hF2).sub (dsq b2 F hF2))).neg)
        (fun F hF => by
          have hF2 : F ∈ Icc Fm F2 := ⟨ha.trans hF.1.le, hF.2.le.trans hb'⟩
          have := it F hF2
          have := ib F hF2
          linarith)
      linarith
    have hQ : ∀ a b, F2 ≤ a → a ≤ b → b ≤ F1 → a < b →
        (wt1 b ^ 2 / 2 - wb1 b ^ 2 / 2) < (wt1 a ^ 2 / 2 - wb1 a ^ 2 / 2) := by
      intro a b ha _ hb' hab
      have ham : Fm ≤ a := t2.lt.le.trans ha
      have hsb : Icc a b ⊆ Icc Fm F1 := Icc_subset_Icc ham hb'
      have := mono_lt (f := fun F => -(wt1 F ^ 2 / 2 - wb1 F ^ 2 / 2))
        (f' := fun F => -((k1 F - 1 * wt1 F) - (k1 F - (-1) * wb1 F))) hab
        (((csq t1).mono hsb).sub ((csq b1).mono hsb)).neg
        (fun F hF => by
          have hF1 : F ∈ Ioo Fm F1 := ⟨ham.trans_lt hF.1, hF.2.trans_le hb'⟩
          exact ((dsq t1 F hF1).sub (dsq b1 F hF1)).neg)
        (fun F hF => by
          have hF1 : F ∈ Ico Fm F1 := ⟨ham.trans hF.1.le, hF.2.trans_le hb'⟩
          have := t1.pos F hF1
          have := b1.pos F hF1
          linarith)
      linarith
    have e0 : (wt1 Fm ^ 2 / 2 - wb1 Fm ^ 2 / 2) - (wt2 Fm ^ 2 / 2 - wb2 Fm ^ 2 / 2) = 0 := by
      rw [ht, hb]; ring
    have e1 : wt1 F1 = 0 := t1.we
    have e2 : wb1 F1 = 0 := b1.we
    have e3 : wt2 F2 = 0 := t2.we
    have e4 : wb2 F2 = 0 := b2.we
    have hF : F1 = F2 := by
      by_contra hne
      have hlt : F2 < F1 := lt_of_le_of_ne h21 (Ne.symm hne)
      have a := hQ F2 F1 le_rfl h21 le_rfl hlt
      have b := hP Fm F2 le_rfl t2.lt.le le_rfl
      rw [e0] at b
      simp only [e1, e2, e3, e4] at a b
      linarith
    refine ⟨hF, ?_⟩
    subst hF
    have hP0 : ∀ F ∈ Icc Fm F1,
        (wt1 F ^ 2 / 2 - wb1 F ^ 2 / 2) - (wt2 F ^ 2 / 2 - wb2 F ^ 2 / 2) = 0 := by
      intro F hF
      have a := hP Fm F le_rfl hF.1 hF.2
      have b := hP F F1 hF.1 hF.2 le_rfl
      rw [e0] at a
      simp only [e1, e2, e3, e4] at b
      linarith
    have hsum : ∀ F ∈ Ioo Fm F1, wt1 F = wt2 F ∧ wb1 F = wb2 F := by
      intro F hF
      have d1 := (((dsq t1 F hF).sub (dsq b1 F hF)).sub ((dsq t2 F hF).sub (dsq b2 F hF)))
      have d2 : HasDerivAt (fun F => (wt1 F ^ 2 / 2 - wb1 F ^ 2 / 2) - (wt2 F ^ 2 / 2 - wb2 F ^ 2 / 2))
          0 F := by
        refine (hasDerivAt_const F (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hF.1 hF.2] with x hx
        exact hP0 x (Ioo_subset_Icc_self hx)
      have := d1.unique d2
      have a := it F (Ioo_subset_Icc_self hF)
      have b := ib F (Ioo_subset_Icc_self hF)
      constructor <;> linarith
    intro F hF
    have a1 := t1.dw F hF
    have a2 := t2.dw F hF
    have a3 : HasDerivAt wt1 (k2 F / wt2 F - 1) F := by
      refine a2.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hF.1 hF.2] with x hx
      exact (hsum x hx).1
    have a4 := a1.unique a3
    rw [(hsum F hF).1] at a4
    have a5 : wt2 F ≠ 0 := (t2.pos F ⟨hF.1.le, hF.2⟩).ne'
    field_simp at a4
    linarith

-- part 3
/-- six weakly alternating values of a quartic -/
lemma six {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t5 : ℝ} (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (h34 : t3 < t4) (h45 : t4 < t5) {P : ℝ → ℝ}
    (hP : ∀ x, P x = a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4)
    (s0 : P t0 ≤ 0) (s1 : 0 ≤ P t1) (s2 : P t2 ≤ 0) (s3 : 0 ≤ P t3) (s4 : P t4 ≤ 0)
    (s5 : 0 ≤ P t5) : ∀ x, P x = 0 := by
  have le0 : ∀ {u v D : ℝ}, u < v → (v - u) * D ≤ 0 → D ≤ 0 := by
    intro u v D huv h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 huv) hc]
  have ge0 : ∀ {u v D : ℝ}, u < v → 0 ≤ (v - u) * D → 0 ≤ D := by
    intro u v D huv h
    by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 huv) hc]
  set D1 : ℝ → ℝ → ℝ := fun x y => a1 + a2 * (x + y) + a3 * (x ^ 2 + x * y + y ^ 2)
    + a4 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) with hD1
  set D2 : ℝ → ℝ → ℝ → ℝ := fun x y z => a2 + a3 * (x + y + z)
    + a4 * (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) with hD2
  set D3 : ℝ → ℝ → ℝ → ℝ → ℝ := fun x y z w => a3 + a4 * (x + y + z + w) with hD3
  have r1 : ∀ x y, (y - x) * D1 x y = P y - P x := fun x y => by simp only [hD1, hP]; ring
  have r2 : ∀ x y z, (z - x) * D2 x y z = D1 y z - D1 x y := fun x y z => by
    simp only [hD1, hD2]; ring
  have r3 : ∀ x y z w, (w - x) * D3 x y z w = D2 y z w - D2 x y z := fun x y z w => by
    simp only [hD3, hD2]; ring
  have r4 : ∀ x y z w v, (v - x) * a4 = D3 y z w v - D3 x y z w := fun x y z w v => by
    simp only [hD3]; ring
  have b0 : 0 ≤ D1 t0 t1 := ge0 h01 (by rw [r1]; linarith)
  have b1 : D1 t1 t2 ≤ 0 := le0 h12 (by rw [r1]; linarith)
  have b2 : 0 ≤ D1 t2 t3 := ge0 h23 (by rw [r1]; linarith)
  have b3 : D1 t3 t4 ≤ 0 := le0 h34 (by rw [r1]; linarith)
  have b4 : 0 ≤ D1 t4 t5 := ge0 h45 (by rw [r1]; linarith)
  have c0 : D2 t0 t1 t2 ≤ 0 := le0 (h01.trans h12) (by rw [r2]; linarith)
  have c1 : 0 ≤ D2 t1 t2 t3 := ge0 (h12.trans h23) (by rw [r2]; linarith)
  have c2 : D2 t2 t3 t4 ≤ 0 := le0 (h23.trans h34) (by rw [r2]; linarith)
  have c3 : 0 ≤ D2 t3 t4 t5 := ge0 (h34.trans h45) (by rw [r2]; linarith)
  have d0 : 0 ≤ D3 t0 t1 t2 t3 := ge0 (h01.trans (h12.trans h23)) (by rw [r3]; linarith)
  have d1 : D3 t1 t2 t3 t4 ≤ 0 := le0 (h12.trans (h23.trans h34)) (by rw [r3]; linarith)
  have d2 : 0 ≤ D3 t2 t3 t4 t5 := ge0 (h23.trans (h34.trans h45)) (by rw [r3]; linarith)
  have e0 : a4 ≤ 0 := le0 (h01.trans (h12.trans (h23.trans h34))) (by
    rw [r4 t0 t1 t2 t3 t4]; linarith)
  have e1 : 0 ≤ a4 := ge0 (h12.trans (h23.trans (h34.trans h45))) (by
    rw [r4 t1 t2 t3 t4 t5]; linarith)
  have z4 : a4 = 0 := le_antisymm e0 e1
  have z3 : a3 = 0 := by
    simp only [hD3, z4, zero_mul, add_zero] at d0 d1
    exact le_antisymm d1 d0
  have z2 : a2 = 0 := by
    simp only [hD2, z4, z3, zero_mul, add_zero] at c0 c1
    exact le_antisymm c0 c1
  have z1 : a1 = 0 := by
    simp only [hD1, z4, z3, z2, zero_mul, add_zero] at b0 b1
    exact le_antisymm b1 b0
  have z0 : a0 = 0 := by
    simp only [hP, z4, z3, z2, z1, zero_mul, add_zero] at s0 s1
    exact le_antisymm s0 s1
  intro x
  rw [hP, z0, z1, z2, z3, z4]; ring

lemma four {a0 a1 a2 t0 t1 t2 t3 : ℝ} (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3) {P : ℝ → ℝ}
    (hP : ∀ x, P x = a0 + a1 * x + a2 * x ^ 2)
    (s0 : P t0 ≤ 0) (s1 : 0 ≤ P t1) (s2 : P t2 ≤ 0) (s3 : 0 ≤ P t3) : ∀ x, P x = 0 := by
  -- divided difference of order three
  have key : -P t0 * ((t2 - t1) * (t3 - t1) * (t3 - t2)) + P t1 * ((t2 - t0) * (t3 - t0) * (t3 - t2))
      - P t2 * ((t1 - t0) * (t3 - t0) * (t3 - t1)) + P t3 * ((t1 - t0) * (t2 - t0) * (t2 - t1)) = 0 := by
    simp only [hP]; ring
  have d1 : 0 < t1 - t0 := by linarith
  have d2 : 0 < t2 - t1 := by linarith
  have d3 : 0 < t3 - t2 := by linarith
  have d4 : 0 < t2 - t0 := by linarith
  have d5 : 0 < t3 - t1 := by linarith
  have d6 : 0 < t3 - t0 := by linarith
  have w0 : 0 < (t2 - t1) * (t3 - t1) * (t3 - t2) := by positivity
  have w1 : 0 < (t2 - t0) * (t3 - t0) * (t3 - t2) := by positivity
  have w2 : 0 < (t1 - t0) * (t3 - t0) * (t3 - t1) := by positivity
  have w3 : 0 < (t1 - t0) * (t2 - t0) * (t2 - t1) := by positivity
  have p0 : 0 ≤ -P t0 * ((t2 - t1) * (t3 - t1) * (t3 - t2)) := mul_nonneg (by linarith) w0.le
  have p1 : 0 ≤ P t1 * ((t2 - t0) * (t3 - t0) * (t3 - t2)) := mul_nonneg s1 w1.le
  have p2 : 0 ≤ - P t2 * ((t1 - t0) * (t3 - t0) * (t3 - t1)) := mul_nonneg (by linarith) w2.le
  have p3 : 0 ≤ P t3 * ((t1 - t0) * (t2 - t0) * (t2 - t1)) := mul_nonneg s3 w3.le
  have z0 : P t0 = 0 := by
    have : -P t0 * ((t2 - t1) * (t3 - t1) * (t3 - t2)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h w0.ne'
  have z1 : P t1 = 0 := by
    have : P t1 * ((t2 - t0) * (t3 - t0) * (t3 - t2)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h w1.ne'
  have z2 : P t2 = 0 := by
    have : - P t2 * ((t1 - t0) * (t3 - t0) * (t3 - t1)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h w2.ne'
  intro x
  have k2 : P x * ((t1 - t0) * (t2 - t0) * (t2 - t1)) =
      P t0 * ((x - t1) * (x - t2) * (t2 - t1)) - P t1 * ((x - t0) * (x - t2) * (t2 - t0))
      + P t2 * ((x - t0) * (x - t1) * (t1 - t0)) := by
    simp only [hP]; ring
  rw [z0, z1, z2] at k2
  have : P x * ((t1 - t0) * (t2 - t0) * (t2 - t1)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h w3.ne'

/-- alternating chain of length `n` starting at or beyond `y`, first sign `e h ≤ 0` -/
def A2 (h : ℝ → ℝ) (y e : ℝ) : Prop := ∃ s1 s2, y ≤ s1 ∧ s1 < s2 ∧ e * h s1 ≤ 0 ∧ 0 ≤ e * h s2
def A3 (h : ℝ → ℝ) (y e : ℝ) : Prop := ∃ s1 s2 s3, y ≤ s1 ∧ s1 < s2 ∧ s2 < s3 ∧
  e * h s1 ≤ 0 ∧ 0 ≤ e * h s2 ∧ e * h s3 ≤ 0
def A4 (h : ℝ → ℝ) (y e : ℝ) : Prop := ∃ s1 s2 s3 s4, y ≤ s1 ∧ s1 < s2 ∧ s2 < s3 ∧ s3 < s4 ∧
  e * h s1 ≤ 0 ∧ 0 ≤ e * h s2 ∧ e * h s3 ≤ 0 ∧ 0 ≤ e * h s4

/-- the property of a side -/
structure PP (N W : ℝ → ℝ) (y c : ℝ) : Prop where
  hy : 0 < y
  hW : W y < 0
  ne : N y - c * W y ≠ 0
  p1 : ∀ e : ℝ, e * (N y - c * W y) ≤ 0 → A4 (fun x => N x - c * W x) y e
  p2 : ∀ c' e : ℝ, e * (N y - c' * W y) ≤ 0 → A2 (fun x => N x - c' * W x) y e
  p3 : ∀ c' e : ℝ, 0 < (N y / W y - c') * (c' - c) → e * (N y - c' * W y) ≤ 0 →
    A3 (fun x => N x - c' * W x) y e

lemma stepA {N W : ℝ → ℝ} {n0 n1 n2 n3 n4 w0 w1 w2 w3 w4 : ℝ}
    (hN : ∀ x, N x = n0 + n1 * x + n2 * x ^ 2 + n3 * x ^ 3 + n4 * x ^ 4)
    (hW : ∀ x, W x = w0 + w1 * x + w2 * x ^ 2 + w3 * x ^ 3 + w4 * x ^ 4)
    {y1 c1 y2 c2 : ℝ} (h1 : PP N W y1 c1) (h2 : PP (fun x => N (-x)) (fun x => W (-x)) y2 c2) :
    0 < (N y1 - c1 * W y1) * (N (-y2) - c1 * W (-y2)) ∧
    0 < (N 0 - c1 * W 0) * (N y1 - c1 * W y1) ∧
    ¬ (0 < (N (-y2) / W (-y2) - c1) * (c1 - c2)) ∧ c1 ≠ c2 := by
  have hy1 := h1.hy
  have hy2 := h2.hy
  set H : ℝ → ℝ := fun x => N x - c1 * W x with hH
  have hne : H y1 ≠ 0 := h1.ne
  have sx : ∀ e : ℝ, e ≠ 0 → ∀ {t0 t1 t2 t3 t4 t5 : ℝ}, t0 < t1 → t1 < t2 → t2 < t3 → t3 < t4 →
      t4 < t5 → e * H t0 ≤ 0 → 0 ≤ e * H t1 → e * H t2 ≤ 0 → 0 ≤ e * H t3 → e * H t4 ≤ 0 →
      0 ≤ e * H t5 → False := by
    intro e he t0 t1 t2 t3 t4 t5 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
    have := six (P := fun x => e * H x) (a0 := e * (n0 - c1 * w0)) (a1 := e * (n1 - c1 * w1))
      (a2 := e * (n2 - c1 * w2)) (a3 := e * (n3 - c1 * w3)) (a4 := e * (n4 - c1 * w4))
      a1 a2 a3 a4 a5 (fun x => by simp only [hH, hN, hW]; ring) b0 b1 b2 b3 b4 b5 y1
    rcases mul_eq_zero.1 this with h | h
    · exact he h
    · exact hne h
  have hsq : 0 < H y1 * H y1 := mul_self_pos.2 hne
  obtain ⟨s1, s2, s3, s4, q0, q1, q2, q3, r1, r2, r3, r4⟩ := h1.p1 (-H y1) (by
    change -H y1 * H y1 ≤ 0
    linarith)
  change -H y1 * H s1 ≤ 0 at r1
  change 0 ≤ -H y1 * H s2 at r2
  change -H y1 * H s3 ≤ 0 at r3
  change 0 ≤ -H y1 * H s4 at r4
  have he : -H y1 ≠ 0 := neg_ne_zero.2 hne
  have A1 : 0 < H y1 * H (-y2) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u1, u2, v0, v1, v2, v3⟩ := h2.p2 c1 (H y1) hcon
    change H y1 * H (-u1) ≤ 0 at v2
    change 0 ≤ H y1 * H (-u2) at v3
    exact sx _ he (by linarith : -u2 < -u1) (by linarith) q1 q2 q3 (by linarith) (by linarith)
      r1 r2 r3 r4
  refine ⟨A1, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    change H 0 * H y1 ≤ 0 at hcon
    exact sx _ he (by linarith : -y2 < 0) (by linarith : 0 < s1) q1 q2 q3 (by linarith)
      (by linarith) r1 r2 r3 r4
  · intro hb
    obtain ⟨u1, u2, u3, v0, v1, v2, v3, v4, v5⟩ := h2.p3 c1 (-H y1) hb (by
      change -H y1 * H (-y2) ≤ 0
      linarith)
    change 0 ≤ -H y1 * H (-u2) at v4
    change -H y1 * H (-u3) ≤ 0 at v5
    exact sx _ he (by linarith : -u3 < -u2) (by linarith) q1 q2 q3 v5 v4 r1 r2 r3 r4
  · intro hb
    subst hb
    obtain ⟨u1, u2, u3, u4, v0, v1, v2, v2', v3, v4, v5, v6⟩ := h2.p1 (-H y1) (by
      change -H y1 * H (-y2) ≤ 0
      linarith)
    change 0 ≤ -H y1 * H (-u2) at v4
    change -H y1 * H (-u3) ≤ 0 at v5
    exact sx _ he (by linarith : -u3 < -u2) (by linarith) q1 q2 q3 v5 v4 r1 r2 r3 r4

lemma stepB1 {N W : ℝ → ℝ} {q0 q1 q2 Z : ℝ}
    (hZ : ∀ x, N x - Z * W x = x ^ 2 * (q0 + q1 * x + q2 * x ^ 2))
    (hnz : ¬ ∀ x, N x - Z * W x = 0)
    {y1 c1 y2 c2 : ℝ} (h1 : PP N W y1 c1) (h2 : PP (fun x => N (-x)) (fun x => W (-x)) y2 c2) :
    0 < (N y1 - Z * W y1) * (N (-y2) - Z * W (-y2)) ∧
    ¬ (0 < (N y1 / W y1 - Z) * (Z - c1)) ∧ Z ≠ c1 := by
  have hy1 := h1.hy
  have hy2 := h2.hy
  set H : ℝ → ℝ := fun x => N x - Z * W x with hH
  set Q : ℝ → ℝ := fun x => q0 + q1 * x + q2 * x ^ 2 with hQ
  have hHQ : ∀ x, H x = x ^ 2 * Q x := hZ
  have sg : ∀ e x : ℝ, x ≠ 0 → (e * H x ≤ 0 → e * Q x ≤ 0) ∧ (0 ≤ e * H x → 0 ≤ e * Q x) := by
    intro e x hx
    have hx2 : 0 < x ^ 2 := by positivity
    rw [hHQ]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      nlinarith
    · intro h
      by_contra hc
      push Not at hc
      nlinarith
  have sx : ∀ e : ℝ, e ≠ 0 → ∀ {t0 t1 t2 t3 : ℝ}, t0 < t1 → t1 < t2 → t2 < t3 →
      t0 ≠ 0 → t1 ≠ 0 → t2 ≠ 0 → t3 ≠ 0 →
      e * H t0 ≤ 0 → 0 ≤ e * H t1 → e * H t2 ≤ 0 → 0 ≤ e * H t3 → False := by
    intro e he t0 t1 t2 t3 a1 a2 a3 n0 n1 n2 n3 b0 b1 b2 b3
    have := four (P := fun x => e * Q x) (a0 := e * q0) (a1 := e * q1) (a2 := e * q2)
      a1 a2 a3 (fun x => by simp only [hQ]; ring) ((sg e t0 n0).1 b0) ((sg e t1 n1).2 b1)
      ((sg e t2 n2).1 b2) ((sg e t3 n3).2 b3)
    apply hnz
    intro x
    rcases mul_eq_zero.1 (this x) with h | h
    · exact absurd h he
    · rw [show N x - Z * W x = H x from rfl, hHQ, h, mul_zero]
  have B1 : 0 < H y1 * H (-y2) := by
    by_contra hcon
    push Not at hcon
    have : ∃ e : ℝ, e ≠ 0 ∧ e * H y1 ≤ 0 ∧ -e * H (-y2) ≤ 0 := by
      rcases le_or_gt (H y1) 0 with h | h
      · rcases le_or_gt 0 (H (-y2)) with h' | h'
        · exact ⟨1, one_ne_zero, by linarith, by linarith⟩
        · have : H y1 = 0 := by
            by_contra h0
            have : H y1 < 0 := lt_of_le_of_ne h h0
            nlinarith
          exact ⟨-1, by norm_num, by linarith, by linarith⟩
      · have : H (-y2) ≤ 0 := by
          by_contra h0
          push Not at h0
          nlinarith
        exact ⟨-1, by norm_num, by linarith, by linarith⟩
    obtain ⟨e, he, e1, e2⟩ := this
    obtain ⟨s1, s2, a0, a1, a2, a3⟩ := h1.p2 Z e e1
    obtain ⟨u1, u2, v0, v1, v2, v3⟩ := h2.p2 Z (-e) e2
    change e * H s1 ≤ 0 at a2
    change 0 ≤ e * H s2 at a3
    change -e * H (-u1) ≤ 0 at v2
    change 0 ≤ -e * H (-u2) at v3
    exact sx e he (by linarith : -u2 < -u1) (by linarith : -u1 < s1) a1 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) a2 a3
  have hne : H y1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at B1
    exact lt_irrefl _ B1
  have hsq : 0 < H y1 * H y1 := mul_self_pos.2 hne
  obtain ⟨u1, u2, v0, v1, v2, v3⟩ := h2.p2 Z (-H y1) (by
    change -H y1 * H (-y2) ≤ 0
    linarith)
  change 0 ≤ -H y1 * H (-u2) at v3
  refine ⟨B1, ?_, ?_⟩
  · intro hb
    obtain ⟨s1, s2, s3, a0, a1, a2, a3, a4, a5⟩ := h1.p3 Z (-H y1) hb (by
      change -H y1 * H y1 ≤ 0
      linarith)
    change -H y1 * H s1 ≤ 0 at a3
    change 0 ≤ -H y1 * H s2 at a4
    change -H y1 * H s3 ≤ 0 at a5
    exact sx (H y1) hne (by linarith : -u2 < s1) a1 a2 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  · intro hb
    obtain ⟨s1, s2, s3, s4, a0, a1, a2, a2', a3, a4, a5, a6⟩ := h1.p1 (-H y1) (by
      rw [← hb]
      change -H y1 * H y1 ≤ 0
      linarith)
    rw [← hb] at a3 a4 a5
    change -H y1 * H s1 ≤ 0 at a3
    change 0 ≤ -H y1 * H s2 at a4
    change -H y1 * H s3 ≤ 0 at a5
    exact sx (H y1) hne (by linarith : -u2 < s1) a1 a2 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)

lemma order_contra {a b z c d w : ℝ} (h1 : 0 < (c - a) * (c - b)) (h2 : 0 < w * ((z - c) * (c - a)))
    (h3 : ¬ 0 < (b - c) * (c - d)) (h4 : c ≠ d)
    (k1 : 0 < (d - b) * (d - a)) (k2 : 0 < w * ((z - d) * (d - b)))
    (k3 : ¬ 0 < (a - d) * (d - c))
    (m1 : 0 < (z - a) * (z - b)) (m2 : ¬ 0 < (a - z) * (z - c)) (m3 : z ≠ c)
    (m4 : ¬ 0 < (b - z) * (z - d)) (m5 : z ≠ d) : False := by
  have sgn : ∀ {x y : ℝ}, 0 < x * y → (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := fun h => mul_pos_iff.1 h
  have nsgn : ∀ {x y : ℝ}, ¬ 0 < x * y → (x ≤ 0 ∨ y ≤ 0) ∧ (0 ≤ x ∨ 0 ≤ y) := by
    intro x y h
    constructor
    · by_contra hc
      push Not at hc
      exact h (mul_pos hc.1 hc.2)
    · by_contra hc
      push Not at hc
      exact h (mul_pos_of_neg_of_neg hc.1 hc.2)
  obtain ⟨h3a, h3b⟩ := nsgn h3
  obtain ⟨k3a, k3b⟩ := nsgn k3
  obtain ⟨m2a, m2b⟩ := nsgn m2
  obtain ⟨m4a, m4b⟩ := nsgn m4
  rcases lt_or_gt_of_ne h4 with h4 | h4 <;> rcases lt_or_gt_of_ne m3 with m3 | m3 <;>
  rcases lt_or_gt_of_ne m5 with m5 | m5 <;> rcases sgn h1 with ⟨i1, i2⟩ | ⟨i1, i2⟩ <;>
  rcases sgn k1 with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;> rcases sgn m1 with ⟨l1, l2⟩ | ⟨l1, l2⟩ <;>
  first
  | (exfalso; linarith)
  | (exfalso; rcases h3a with h3a | h3a <;> rcases h3b with h3b | h3b <;> linarith)
  | (exfalso; rcases k3a with h3a | h3a <;> rcases k3b with h3b | h3b <;> linarith)
  | (exfalso; rcases m2a with h3a | h3a <;> rcases m2b with h3b | h3b <;> linarith)
  | (exfalso; rcases m4a with h3a | h3a <;> rcases m4b with h3b | h3b <;> linarith)
  | (exfalso
     rcases sgn h2 with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases sgn k2 with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
     first
     | linarith
     | nlinarith)

theorem algC {N W : ℝ → ℝ} {n0 n1 n2 n3 n4 w0 w1 w2 w3 w4 Z : ℝ}
    (hN : ∀ x, N x = n0 + n1 * x + n2 * x ^ 2 + n3 * x ^ 3 + n4 * x ^ 4)
    (hW : ∀ x, W x = w0 + w1 * x + w2 * x ^ 2 + w3 * x ^ 3 + w4 * x ^ 4)
    (h0 : (n0 = 0 ∧ w0 = 0) ∨ (n0 = Z * w0 ∧ n1 = Z * w1))
    (hnz : ∀ c, ¬ ∀ x, N x - c * W x = 0)
    {y1 c1 y2 c2 : ℝ} (h1 : PP N W y1 c1) (h2 : PP (fun x => N (-x)) (fun x => W (-x)) y2 c2) :
    False := by
  obtain ⟨a1, a2, a3, a4⟩ := stepA hN hW h1 h2
  have h1' : PP (fun x => (fun x => N (-x)) (-x)) (fun x => (fun x => W (-x)) (-x)) y1 c1 := by
    simpa using h1
  obtain ⟨b1, b2, b3, b4⟩ := stepA (N := fun x => N (-x)) (W := fun x => W (-x))
    (n0 := n0) (n1 := -n1) (n2 := n2) (n3 := -n3) (n4 := n4)
    (w0 := w0) (w1 := -w1) (w2 := w2) (w3 := -w3) (w4 := w4)
    (fun x => by rw [hN]; ring) (fun x => by rw [hW]; ring) h2 h1'
  have N0 : N 0 = n0 := by rw [hN]; ring
  have W0 : W 0 = w0 := by rw [hW]; ring
  rcases h0 with ⟨u, v⟩ | ⟨u, v⟩
  · rw [N0, W0, u, v] at a2
    simp at a2
  have z1 : ∀ x, N x - Z * W x = x ^ 2 * ((n2 - Z * w2) + (n3 - Z * w3) * x + (n4 - Z * w4) * x ^ 2) := by
    intro x
    rw [hN, hW, u, v]; ring
  obtain ⟨d1, d2, d3⟩ := stepB1 z1 (hnz Z) h1 h2
  obtain ⟨f1, f2, f3⟩ := stepB1 (N := fun x => N (-x)) (W := fun x => W (-x))
    (q0 := n2 - Z * w2) (q1 := -(n3 - Z * w3)) (q2 := n4 - Z * w4) (Z := Z)
    (fun x => by rw [z1]; ring)
    (fun h => hnz Z (fun x => by simpa using h (-x))) h2 h1'
  simp only [neg_neg, neg_zero] at b1 b2 b3 f1 f2
  have W1 := h1.hW
  have W2 := h2.hW
  have W1n := W1.ne
  have W2n := W2.ne
  have e1 : ∀ c, N y1 - c * W y1 = (-W y1) * (c - N y1 / W y1) := fun c => by
    field_simp; ring
  have e2 : ∀ c, N (-y2) - c * W (-y2) = (-W (-y2)) * (c - N (-y2) / W (-y2)) := fun c => by
    field_simp; ring
  rw [N0, W0, u] at a2 b2
  simp only [e1, e2] at a1 a2 b1 b2 d1 f1
  set a := N y1 / W y1
  set b := N (-y2) / W (-y2)
  have p1 : 0 < -W y1 := by linarith
  have p2 : 0 < -W (-y2) := by linarith
  have can : ∀ {p r : ℝ}, 0 < p → 0 < p * r → 0 < r := fun hp h => (mul_pos_iff_of_pos_left hp).1 h
  exact order_contra (a := a) (b := b) (z := Z) (c := c1) (d := c2) (w := w0)
    (can (mul_pos p1 p2) (by linarith [a1, mul_mul_mul_comm (-W y1) (c1 - a) (-W (-y2)) (c1 - b)]))
    (can p1 (by nlinarith [a2])) a3 a4
    (can (mul_pos p1 p2) (by nlinarith [b1])) (can p2 (by nlinarith [b2])) b3
    (can (mul_pos p1 p2) (by nlinarith [d1])) d2 d3 f2 f3

lemma A2.ext {h : ℝ → ℝ} {y e e0 : ℝ} (he : e = e0 ∨ e = -e0) (hy : e * h y ≤ 0)
    (H : ∃ s1 s2, y < s1 ∧ s1 < s2 ∧ e0 * h s1 ≤ 0 ∧ 0 ≤ e0 * h s2) : A2 h y e := by
  obtain ⟨s1, s2, a, b, c, d⟩ := H
  rcases he with rfl | rfl
  · exact ⟨s1, s2, a.le, b, c, d⟩
  · exact ⟨y, s1, le_rfl, a, hy, by linarith⟩

lemma A3.ext {h : ℝ → ℝ} {y e e0 : ℝ} (he : e = e0 ∨ e = -e0) (hy : e * h y ≤ 0)
    (H : ∃ s1 s2 s3, y < s1 ∧ s1 < s2 ∧ s2 < s3 ∧ e0 * h s1 ≤ 0 ∧ 0 ≤ e0 * h s2 ∧ e0 * h s3 ≤ 0) :
    A3 h y e := by
  obtain ⟨s1, s2, s3, a, b, b', c, d, d'⟩ := H
  rcases he with rfl | rfl
  · exact ⟨s1, s2, s3, a.le, b, b', c, d, d'⟩
  · exact ⟨y, s1, s2, le_rfl, a, b, hy, by linarith, by linarith⟩

/-- scaling of the sign -/
lemma sgn_scale {e : ℝ} (he : e ≠ 0) : ∃ p e0 : ℝ, 0 < p ∧ e = p * e0 ∧ (e0 = 1 ∨ e0 = -1) := by
  rcases lt_or_gt_of_ne he with h | h
  · exact ⟨-e, -1, by linarith, by ring, Or.inr rfl⟩
  · exact ⟨e, 1, h, by ring, Or.inl rfl⟩

/-- A simpler way to establish `PP`. -/
lemma PP.of_chains {N W : ℝ → ℝ} {y c : ℝ} (hy : 0 < y) (hW : W y < 0) (ne : N y - c * W y ≠ 0)
    (p1 : ∃ e0 s1 s2 s3, (e0 = 1 ∨ e0 = -1) ∧ y < s1 ∧ s1 < s2 ∧ s2 < s3 ∧
      e0 * (N y - c * W y) ≤ 0 ∧
      0 ≤ e0 * (N s1 - c * W s1) ∧ e0 * (N s2 - c * W s2) ≤ 0 ∧ 0 ≤ e0 * (N s3 - c * W s3))
    (p2 : ∀ c', ∃ e0 s1 s2, (e0 = 1 ∨ e0 = -1) ∧ y < s1 ∧ s1 < s2 ∧
      e0 * (N s1 - c' * W s1) ≤ 0 ∧ 0 ≤ e0 * (N s2 - c' * W s2))
    (p3 : ∀ c', 0 < (N y / W y - c') * (c' - c) → (∃ e0 s1 s2 s3, (e0 = 1 ∨ e0 = -1) ∧
      y < s1 ∧ s1 < s2 ∧ s2 < s3 ∧
      e0 * (N s1 - c' * W s1) ≤ 0 ∧ 0 ≤ e0 * (N s2 - c' * W s2) ∧ e0 * (N s3 - c' * W s3) ≤ 0) ∨
      (∃ e0 s1 s2, (e0 = 1 ∨ e0 = -1) ∧ y < s1 ∧ s1 < s2 ∧
      e0 * (N y - c' * W y) ≤ 0 ∧ 0 ≤ e0 * (N s1 - c' * W s1) ∧ e0 * (N s2 - c' * W s2) ≤ 0)) :
    PP N W y c := by
  have pm : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → a = b ∨ a = -b := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  have sc1 : ∀ {p e0 v : ℝ}, 0 < p → (p * e0) * v ≤ 0 → e0 * v ≤ 0 := by
    intro p e0 v hp h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hp hc]
  have sc2 : ∀ {p e0 v : ℝ}, 0 < p → e0 * v ≤ 0 → (p * e0) * v ≤ 0 := by
    intro p e0 v hp h
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 h)]
  have sc3 : ∀ {p e0 v : ℝ}, 0 < p → 0 ≤ e0 * v → 0 ≤ (p * e0) * v := by
    intro p e0 v hp h
    nlinarith [mul_nonneg hp.le h]
  refine ⟨hy, hW, ne, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e0, s1, s2, s3, h0, a1, a2, a3, b0, b1, b2, b3⟩ := p1
    rcases eq_or_ne e 0 with rfl | hne
    · exact ⟨y, s1, s2, s3, le_rfl, a1, a2, a3, by simp, by simp, by simp, by simp⟩
    obtain ⟨p, e1, hp, rfl, h1⟩ := sgn_scale hne
    have : e1 = e0 := by
      rcases pm h1 h0 with h | h
      · exact h
      · exfalso
        subst h
        have := sc1 hp he
        have h3 : e0 * (N y - c * W y) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · rcases h0 with h0 | h0 <;> rw [h0] at h4 <;> norm_num at h4
        · exact ne h4
    subst this
    exact ⟨y, s1, s2, s3, le_rfl, a1, a2, a3, he, sc3 hp b1, sc2 hp b2, sc3 hp b3⟩
  · intro c' e he
    obtain ⟨e0, s1, s2, h0, a1, a2, b1, b2⟩ := p2 c'
    rcases eq_or_ne e 0 with rfl | hne
    · exact ⟨y, s1, le_rfl, a1, by simp, by simp⟩
    obtain ⟨p, e1, hp, rfl, h1⟩ := sgn_scale hne
    obtain ⟨u1, u2, v1, v2, v3, v4⟩ := A2.ext (h := fun x => N x - c' * W x) (pm h1 h0) (sc1 hp he)
      ⟨s1, s2, a1, a2, b1, b2⟩
    exact ⟨u1, u2, v1, v2, sc2 hp v3, sc3 hp v4⟩
  · intro c' e hb he
    rcases p3 c' hb with ⟨e0, s1, s2, s3, h0, a1, a2, a3, b1, b2, b3⟩ |
      ⟨e0, s1, s2, h0, a1, a2, b1, b2, b3⟩
    swap
    · rcases eq_or_ne e 0 with rfl | hne
      · exact ⟨y, s1, s2, le_rfl, a1, a2, by simp, by simp, by simp⟩
      obtain ⟨p, e1, hp, rfl, h1⟩ := sgn_scale hne
      have hn : N y - c' * W y ≠ 0 := by
        intro h4
        have h5 : N y / W y = c' := by
          rw [div_eq_iff hW.ne]; linarith
        rw [h5] at hb
        simp at hb
      have : e1 = e0 := by
        rcases pm h1 h0 with h | h
        · exact h
        · exfalso
          subst h
          have := sc1 hp he
          have h3 : e0 * (N y - c' * W y) = 0 := by linarith
          rcases mul_eq_zero.1 h3 with h4 | h4
          · rcases h0 with h0 | h0 <;> rw [h0] at h4 <;> norm_num at h4
          · exact hn h4
      subst this
      exact ⟨y, s1, s2, le_rfl, a1, a2, he, sc3 hp b2, sc2 hp b3⟩
    rcases eq_or_ne e 0 with rfl | hne
    · exact ⟨y, s1, s2, le_rfl, a1, a2, by simp, by simp, by simp⟩
    obtain ⟨p, e1, hp, rfl, h1⟩ := sgn_scale hne
    obtain ⟨u1, u2, u3, v1, v2, v3, v4, v5, v6⟩ := A3.ext (h := fun x => N x - c' * W x) (pm h1 h0)
      (sc1 hp he) ⟨s1, s2, s3, a1, a2, a3, b1, b2, b3⟩
    exact ⟨u1, u2, u3, v1, v2, v3, sc2 hp v4, sc3 hp v5, sc2 hp v6⟩

lemma PP.neg {N W : ℝ → ℝ} {y c : ℝ} (h : PP (fun x => -N x) W y c) : PP N W y (-c) := by
  have e1 : ∀ c' x, N x - c' * W x = -(-N x - (-c') * W x) := fun c' x => by ring
  refine ⟨h.hy, h.hW, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h.ne
    linarith
  · intro e he
    obtain ⟨s1, s2, s3, s4, a1, a2, a3, a4, b1, b2, b3, b4⟩ := h.p1 (-e) (by linarith)
    exact ⟨s1, s2, s3, s4, a1, a2, a3, a4, by simp only at b1 ⊢; linarith,
      by simp only at b2 ⊢; linarith, by simp only at b3 ⊢; linarith, by simp only at b4 ⊢; linarith⟩
  · intro c' e he
    obtain ⟨s1, s2, a1, a2, b1, b2⟩ := h.p2 (-c') (-e) (by linarith)
    exact ⟨s1, s2, a1, a2, by simp only at b1 ⊢; linarith, by simp only at b2 ⊢; linarith⟩
  · intro c' e hb he
    obtain ⟨s1, s2, s3, a1, a2, a3, b1, b2, b3⟩ := h.p3 (-c') (-e) (by
      have : (-N y / W y - -c') * (-c' - c) = (N y / W y - c') * (c' - -c) := by ring
      rw [this]; exact hb) (by linarith)
    exact ⟨s1, s2, s3, a1, a2, a3, by simp only at b1 ⊢; linarith,
      by simp only at b2 ⊢; linarith, by simp only at b3 ⊢; linarith⟩

/-- failure with branch 1 inside -/
lemma fail_alpha {N W : ℝ → ℝ} {p1 p2 p3 p4 p5 Z1 Z2 Z4 Z5 : ℝ} (h0 : 0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (W1 : W p1 < 0) (W2 : W p2 < 0) (W3 : 0 ≤ W p3)
    (W4 : 0 < W p4) (W5 : 0 < W p5) (N1 : N p1 = Z1 * W p1) (N2 : N p2 = Z2 * W p2) (N3 : N p3 = 0)
    (N4 : N p4 = Z4 * W p4) (N5 : N p5 = Z5 * W p5) (hZ2 : 0 < Z2) (hZ24 : Z2 < Z4) (hZ15 : Z5 < Z1) :
    ∃ c, PP N W p1 c := by
  have g1 : ∀ c, N p1 - c * W p1 = (-W p1) * (c - Z1) := fun c => by rw [N1]; ring
  have g2 : ∀ c, N p2 - c * W p2 = (-W p2) * (c - Z2) := fun c => by rw [N2]; ring
  have g3 : ∀ c, N p3 - c * W p3 = - c * W p3 := fun c => by rw [N3]; ring
  have g4 : ∀ c, N p4 - c * W p4 = W p4 * (Z4 - c) := fun c => by rw [N4]; ring
  have g5 : ∀ c, N p5 - c * W p5 = W p5 * (Z5 - c) := fun c => by rw [N5]; ring
  have W1' : 0 < - W p1 := by linarith
  have W2' : 0 < - W p2 := by linarith
  have hY : N p1 / W p1 = Z1 := by rw [N1, mul_div_assoc, div_self W1.ne, mul_one]
  have pos : ∀ {a b : ℝ}, 0 < a → 0 ≤ b → 0 ≤ a * b := fun ha hb => mul_nonneg ha.le hb
  have neg : ∀ {a b : ℝ}, 0 < a → b ≤ 0 → a * b ≤ 0 := fun ha hb =>
    mul_nonpos_of_nonneg_of_nonpos ha.le hb
  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, Z2 < c ∧ c < Z4 ∧ c ≠ Z1 := by
    obtain ⟨c, h1, h2⟩ := exists_between hZ24
    rcases eq_or_ne c Z1 with h | h
    · obtain ⟨d, h3, h4⟩ := exists_between h1
      exact ⟨d, h3, h4.trans h2, by rw [← h]; exact h4.ne⟩
    · exact ⟨c, h1, h2, h⟩
  have hc0 : 0 < c := hZ2.trans hc1
  refine ⟨c, PP.of_chains h0 W1 ?_ ?_ ?_ ?_⟩
  · rw [g1]
    exact mul_ne_zero W1'.ne' (sub_ne_zero.2 hc3)
  · rcases lt_or_gt_of_ne hc3 with h | h
    · refine ⟨1, p2, p3, p4, Or.inl rfl, h12, h23, h34, ?_, ?_, ?_, ?_⟩
      · rw [g1, one_mul]; exact neg W1' (by linarith)
      · rw [g2, one_mul]; exact pos W2' (by linarith)
      · rw [g3]; nlinarith
      · rw [g4, one_mul]; exact pos W4 (by linarith)
    · refine ⟨-1, p3, p4, p5, Or.inr rfl, h12.trans h23, h34, h45, ?_, ?_, ?_, ?_⟩
      · rw [g1]; linarith [pos W1' (by linarith : 0 ≤ c - Z1)]
      · rw [g3]; nlinarith
      · rw [g4]; linarith [pos W4 (by linarith : 0 ≤ Z4 - c)]
      · rw [g5]; linarith [pos W5 (by linarith : 0 ≤ c - Z5)]
  · intro c'
    rcases le_or_gt c' Z2 with h | h
    · refine ⟨1, p2, p4, Or.inl rfl, h12, h23.trans h34, ?_, ?_⟩
      · rw [g2, one_mul]; exact neg W2' (by linarith)
      · rw [g4, one_mul]; exact pos W4 (by linarith)
    · refine ⟨-1, p2, p3, Or.inr rfl, h12, h23, ?_, ?_⟩
      · rw [g2]; linarith [pos W2' (by linarith : 0 ≤ c' - Z2)]
      · rw [g3]; linarith [mul_nonneg (hZ2.trans h).le W3]
  · intro c' hb
    rw [hY] at hb
    rcases le_or_gt c' Z2 with h | h
    · have : Z1 < c' := by
        by_contra hcon
        push Not at hcon
        nlinarith
      refine Or.inl ⟨1, p2, p4, p5, Or.inl rfl, h12, h23.trans h34, h45, ?_, ?_, ?_⟩
      · rw [g2, one_mul]; exact neg W2' (by linarith)
      · rw [g4, one_mul]; exact pos W4 (by linarith)
      · rw [g5, one_mul]; exact neg W5 (by linarith)
    · rcases lt_or_ge c' Z4 with h' | h'
      · refine Or.inl ⟨-1, p2, p3, p4, Or.inr rfl, h12, h23, h34, ?_, ?_, ?_⟩
        · rw [g2]; linarith [pos W2' (by linarith : 0 ≤ c' - Z2)]
        · rw [g3]; linarith [mul_nonneg (hZ2.trans h).le W3]
        · rw [g4]; linarith [pos W4 (by linarith : 0 ≤ Z4 - c')]
      · have : c' < Z1 := by
          by_contra hcon
          push Not at hcon
          nlinarith
        refine Or.inr ⟨1, p2, p4, Or.inl rfl, h12, h23.trans h34, ?_, ?_, ?_⟩
        · rw [g1, one_mul]; exact neg W1' (by linarith)
        · rw [g2, one_mul]; exact pos W2' (by linarith)
        · rw [g4, one_mul]; exact neg W4 (by linarith)

/-- failure with branch 1 outside -/
lemma fail_beta {N W : ℝ → ℝ} {p1 p2 p3 p4 p5 Z1 Z2 Z4 Z5 : ℝ} (h0 : 0 < p1) (h12 : p1 < p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (W1 : W p1 < 0) (W2 : W p2 < 0) (W3 : W p3 ≤ 0)
    (W4 : 0 < W p4) (W5 : 0 < W p5) (N1 : N p1 = Z1 * W p1) (N2 : N p2 = Z2 * W p2) (N3 : N p3 = 0)
    (N4 : N p4 = Z4 * W p4) (N5 : N p5 = Z5 * W p5) (hZ4 : 0 < Z4) (hZ42 : Z4 < Z2) (hZ15 : Z1 < Z5) :
    ∃ c, PP N W p1 c := by
  have g1 : ∀ c, N p1 - c * W p1 = (-W p1) * (c - Z1) := fun c => by rw [N1]; ring
  have g2 : ∀ c, N p2 - c * W p2 = (-W p2) * (c - Z2) := fun c => by rw [N2]; ring
  have g3 : ∀ c, N p3 - c * W p3 = c * (- W p3) := fun c => by rw [N3]; ring
  have g4 : ∀ c, N p4 - c * W p4 = W p4 * (Z4 - c) := fun c => by rw [N4]; ring
  have g5 : ∀ c, N p5 - c * W p5 = W p5 * (Z5 - c) := fun c => by rw [N5]; ring
  have W1' : 0 < - W p1 := by linarith
  have W2' : 0 < - W p2 := by linarith
  have W3' : 0 ≤ - W p3 := by linarith
  have hY : N p1 / W p1 = Z1 := by rw [N1, mul_div_assoc, div_self W1.ne, mul_one]
  have pos : ∀ {a b : ℝ}, 0 < a → 0 ≤ b → 0 ≤ a * b := fun ha hb => mul_nonneg ha.le hb
  have neg : ∀ {a b : ℝ}, 0 < a → b ≤ 0 → a * b ≤ 0 := fun ha hb =>
    mul_nonpos_of_nonneg_of_nonpos ha.le hb
  obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, Z4 < c ∧ c < Z2 ∧ c ≠ Z1 := by
    obtain ⟨c, h1, h2⟩ := exists_between hZ42
    rcases eq_or_ne c Z1 with h | h
    · obtain ⟨d, h3, h4⟩ := exists_between h1
      exact ⟨d, h3, h4.trans h2, by rw [← h]; exact h4.ne⟩
    · exact ⟨c, h1, h2, h⟩
  have hc0 : 0 < c := hZ4.trans hc1
  refine ⟨c, PP.of_chains h0 W1 ?_ ?_ ?_ ?_⟩
  · rw [g1]
    exact mul_ne_zero W1'.ne' (sub_ne_zero.2 hc3)
  · rcases lt_or_gt_of_ne hc3 with h | h
    · refine ⟨1, p3, p4, p5, Or.inl rfl, h12.trans h23, h34, h45, ?_, ?_, ?_, ?_⟩
      · rw [g1, one_mul]; exact neg W1' (by linarith)
      · rw [g3, one_mul]; exact pos hc0 W3'
      · rw [g4, one_mul]; exact neg W4 (by linarith)
      · rw [g5, one_mul]; exact pos W5 (by linarith)
    · refine ⟨-1, p2, p3, p4, Or.inr rfl, h12, h23, h34, ?_, ?_, ?_, ?_⟩
      · rw [g1]; linarith [pos W1' (by linarith : 0 ≤ c - Z1)]
      · rw [g2]; linarith [pos W2' (by linarith : 0 ≤ Z2 - c)]
      · rw [g3]; linarith [pos hc0 W3']
      · rw [g4]; linarith [pos W4 (by linarith : 0 ≤ c - Z4)]
  · intro c'
    rcases le_or_gt Z2 c' with h | h
    · refine ⟨-1, p2, p4, Or.inr rfl, h12, h23.trans h34, ?_, ?_⟩
      · rw [g2]; linarith [pos W2' (by linarith : 0 ≤ c' - Z2)]
      · rw [g4]; linarith [pos W4 (by linarith : 0 ≤ c' - Z4)]
    · rcases le_or_gt 0 c' with h' | h'
      · refine ⟨1, p2, p3, Or.inl rfl, h12, h23, ?_, ?_⟩
        · rw [g2, one_mul]; exact neg W2' (by linarith)
        · rw [g3, one_mul]; exact mul_nonneg h' W3'
      · refine ⟨1, p2, p4, Or.inl rfl, h12, h23.trans h34, ?_, ?_⟩
        · rw [g2, one_mul]; exact neg W2' (by linarith)
        · rw [g4, one_mul]; exact pos W4 (by linarith)
  · intro c' hb
    rw [hY] at hb
    rcases le_or_gt Z2 c' with h | h
    · have : c' < Z1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      refine Or.inl ⟨-1, p2, p4, p5, Or.inr rfl, h12, h23.trans h34, h45, ?_, ?_, ?_⟩
      · rw [g2]; linarith [pos W2' (by linarith : 0 ≤ c' - Z2)]
      · rw [g4]; linarith [pos W4 (by linarith : 0 ≤ c' - Z4)]
      · rw [g5]; linarith [pos W5 (by linarith : 0 ≤ Z5 - c')]
    · rcases lt_or_ge Z4 c' with h' | h'
      · refine Or.inl ⟨1, p2, p3, p4, Or.inl rfl, h12, h23, h34, ?_, ?_, ?_⟩
        · rw [g2, one_mul]; exact neg W2' (by linarith)
        · rw [g3, one_mul]; exact mul_nonneg (hZ4.trans h').le W3'
        · rw [g4, one_mul]; exact neg W4 (by linarith)
      · have : Z1 < c' := by
          by_contra hcon
          push Not at hcon
          nlinarith
        refine Or.inr ⟨-1, p2, p4, Or.inr rfl, h12, h23.trans h34, ?_, ?_, ?_⟩
        · rw [g1]; linarith [pos W1' (by linarith : 0 ≤ c' - Z1)]
        · rw [g2]; linarith [pos W2' (by linarith : 0 ≤ Z2 - c')]
        · rw [g4]; linarith [pos W4 (by linarith : 0 ≤ Z4 - c')]

/-- the center case with nonconstant quotient -/
lemma center_PP {N W : ℝ → ℝ} {y y0 r : ℝ} (hy : 0 < y) (hyy : y < y0) (hyr : y0 < r)
    (cN : Continuous N) (cW : Continuous W) (hW : ∀ x ∈ Icc y y0, W x < 0)
    (Nr : N r = 0) (Wr : W r = 0)
    (hz : ∀ x ∈ Icc y y0, ∃ z, r < z ∧ N z = N x / W x * W z)
    (hne : N y / W y ≠ N y0 / W y0) : ∃ c, PP N W y c := by
  have W1 := hW y ⟨le_rfl, hyy.le⟩
  have W0 := hW y0 ⟨hyy.le, le_rfl⟩
  have val : ∀ x ∈ Icc y y0, N x - N x / W x * W x = 0 := by
    intro x hx
    rw [div_mul_cancel₀ _ (hW x hx).ne, sub_self]
  have sg : ∀ c, ∃ e0 : ℝ, (e0 = 1 ∨ e0 = -1) ∧ e0 * (N y - c * W y) ≤ 0 := by
    intro c
    rcases le_total (N y - c * W y) 0 with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨z0, hz0, hz0'⟩ := hz y0 ⟨hyy.le, le_rfl⟩
  refine ⟨N y0 / W y0, PP.of_chains hy W1 ?_ ?_ ?_ ?_⟩
  · intro h
    apply hne
    rw [div_eq_iff W1.ne]; linarith
  · obtain ⟨e0, he, h⟩ := sg (N y0 / W y0)
    refine ⟨e0, y0, r, z0, he, hyy, hyr, hz0, h, ?_, ?_, ?_⟩
    · rw [val y0 ⟨hyy.le, le_rfl⟩, mul_zero]
    · rw [Nr, Wr]; simp
    · rw [hz0']; simp
  · intro c'
    rcases le_total (N (r + 1) - c' * W (r + 1)) 0 with h | h
    · exact ⟨-1, r, r + 1, Or.inr rfl, hyy.trans hyr, by linarith, by rw [Nr, Wr]; simp, by linarith⟩
    · exact ⟨1, r, r + 1, Or.inl rfl, hyy.trans hyr, by linarith, by rw [Nr, Wr]; simp, by linarith⟩
  · intro c' hb
    have hcont : ContinuousOn (fun x => N x / W x) (Icc y y0) :=
      cN.continuousOn.div cW.continuousOn (fun x hx => (hW x hx).ne)
    have hx : ∃ x ∈ Ioo y y0, N x / W x = c' := by
      rcases mul_pos_iff.1 hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := intermediate_value_Ioo' hyy.le hcont
        obtain ⟨x, hx, hx'⟩ := this ⟨by linarith, by linarith⟩
        exact ⟨x, hx, hx'⟩
      · have := intermediate_value_Ioo hyy.le hcont
        obtain ⟨x, hx, hx'⟩ := this ⟨by linarith, by linarith⟩
        exact ⟨x, hx, hx'⟩
    obtain ⟨x, hx, hx'⟩ := hx
    have hxI : x ∈ Icc y y0 := Ioo_subset_Icc_self hx
    obtain ⟨z, hz1, hz2⟩ := hz x hxI
    refine Or.inl ⟨1, x, r, z, Or.inl rfl, hx.1, hx.2.trans hyr, hz1, ?_, ?_, ?_⟩
    · rw [← hx', val x hxI]; simp
    · rw [Nr, Wr]; simp
    · rw [hz2, hx']; simp

-- part 4
/-- monotonicity of a minimum over a periodic parameter -/
lemma env {e : ℝ → ℝ → ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hc : Continuous fun p : ℝ × ℝ => e p.1 p.2) (hp : ∀ s t, e (s + T) t = e s t)
    (h : ∀ t ∈ Ico 0 L, ∀ s, (∀ s', e s t ≤ e s' t) →
      ∃ D ≤ 0, HasDerivAt (fun z => e (s + (z - t)) z) D t) :
    ∃ s, ∀ s', e s L ≤ e s' 0 := by
  let U : ℝ → ℝ := fun t => sInf ((fun s => e s t) '' Icc 0 T)
  have hcs : ∀ t, Continuous fun s => e s t := fun t =>
    hc.comp (Continuous.prodMk continuous_id continuous_const)
  have hU1 : ∀ t, ∃ s, e s t = U t := by
    intro t
    have h1 : IsCompact ((fun s => e s t) '' Icc 0 T) := isCompact_Icc.image (hcs t)
    have h2 := h1.sInf_mem ((nonempty_Icc.2 hT.le).image _)
    obtain ⟨s, -, hs⟩ := h2
    exact ⟨s, hs⟩
  have hU2 : ∀ t s, U t ≤ e s t := by
    intro t s
    have h1 : IsCompact ((fun s => e s t) '' Icc 0 T) := isCompact_Icc.image (hcs t)
    have h2 : Function.Periodic (fun s => e s t) T := fun s => hp s t
    obtain ⟨y, hy, hxy⟩ := h2.exists_mem_Ico₀ hT s
    have hxy : e s t = e y t := hxy
    rw [hxy]
    exact csInf_le h1.bddBelow ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩
  have hUc : Continuous U := by
    apply IsCompact.continuous_sInf isCompact_Icc
    exact hc.comp (Continuous.prodMk continuous_snd continuous_fst)
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := U) (a := 0) (b := L)
    hUc.continuousOn (B := fun _ => U 0) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht r hr
      obtain ⟨s, hs⟩ := hU1 t
      obtain ⟨D, hD, hd⟩ := h t ht s (fun s' => by rw [hs]; exact hU2 t s')
      have h1 : Tendsto (slope (fun z => e (s + (z - t)) z) t) (𝓝[>] t) (𝓝 D) :=
        (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
      have h2 := h1.eventually (gt_mem_nhds (lt_of_le_of_lt hD hr))
      apply Eventually.frequently
      filter_upwards [h2, self_mem_nhdsWithin] with z hz1 hz2
      refine lt_of_le_of_lt ?_ hz1
      rw [slope_def_field, slope_def_field]
      have hz3 : 0 < z - t := sub_pos.2 hz2
      apply div_le_div_of_nonneg_right _ hz3.le
      have h4 := hU2 z (s + (z - t))
      have h5 : e (s + (t - t)) t = U t := by rw [sub_self, add_zero, hs]
      rw [h5]
      linarith)
  obtain ⟨s, hs⟩ := hU1 L
  refine ⟨s, fun s' => ?_⟩
  rw [hs]
  exact (key (right_mem_Icc.2 hL)).trans (hU2 0 s')

set_option maxHeartbeats 1000000 in
/-- pointwise estimate for the Lyapunov function -/
lemma ptw {M m μ : ℝ} (hM : 1 ≤ M) (hm : 0 < m) (hμ : 0 < μ) :
    ∃ ρ > 0, ∀ a b px py qx qy ω u v ξ η r : ℝ, |a| ≤ M → |b| ≤ M → |px| ≤ M → |py| ≤ M → |qx| ≤ M →
      |qy| ≤ M → m ≤ ω → ω ≤ M → m ≤ a ^ 2 + b ^ 2 → 0 ≤ r → r ^ 2 = ξ ^ 2 + η ^ 2 → r ≤ ρ →
      |u| ≤ M * r ^ 2 → |v| ≤ M * r ^ 2 →
      (-2 * ω * (px + qy + μ)) * (a * η - b * ξ) ^ 2 + 2 * ω * (a * η - b * ξ) *
        ((px * a + py * b) * η - (qx * a + qy * b) * ξ) + 2 * (a * ξ + b * η) *
        ((px * a + py * b) * ξ + (qx * a + qy * b) * η - (a ^ 2 + b ^ 2)) = 0 →
      -2 * μ * ω * (a * η - b * ξ) ^ 2 + 2 * ω * (a * η - b * ξ) * (a * v - b * u) +
        2 * (a * ξ + b * η) * ((px * a + py * b) * ξ + (qx * a + qy * b) * η + a * (px * ξ + py * η)
          + b * (qx * ξ + qy * η) + a * u + b * v) ≤ 0 := by
  have hM0 : 0 < M := by linarith
  set K1 := 8 * M ^ 3 + 2 * M ^ 2 * μ with hK1
  have hK1p : 0 < K1 := by positivity
  set K2 := 2 * K1 / m with hK2
  have hK2p : 0 < K2 := by positivity
  set K3 := (4 * M ^ 3 + 20 * K2 * M ^ 2) * (4 * M / m) with hK3
  have hK3p : 0 < K3 := by positivity
  refine ⟨min (min 1 (m / (8 * M ^ 2))) (min (1 / K2) (2 * μ * m / K3)), by positivity, ?_⟩
  intro a b px py qx qy ω u v ξ η r ha hb hpx hpy hqx hqy hω1 hω2 hab hr0 hr hrρ hu hv hs
  have r1 : r ≤ 1 := hrρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : r ≤ m / (8 * M ^ 2) := hrρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : r ≤ 1 / K2 := hrρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r ≤ 2 * μ * m / K3 := hrρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at r2 r3 r4
  have hω0 : 0 < ω := by linarith
  have hξ : |ξ| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg η]) hr0
  have hη : |η| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ξ]) hr0
  have two : ∀ {A B X Y k l : ℝ}, |A| ≤ k → |B| ≤ k → |X| ≤ l → |Y| ≤ l → |A * X + B * Y| ≤ 2 * k * l := by
    intro A B X Y k l h1 h2 h3 h4
    have h5 : |A * X| ≤ k * l := by
      rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have h6 : |B * Y| ≤ k * l := by
      rw [abs_mul]; exact mul_le_mul h2 h4 (abs_nonneg _) ((abs_nonneg _).trans h2)
    calc |A * X + B * Y| ≤ |A * X| + |B * Y| := abs_add_le _ _
      _ ≤ 2 * k * l := by linarith
  have two' : ∀ {A B X Y k l : ℝ}, |A| ≤ k → |B| ≤ k → |X| ≤ l → |Y| ≤ l → |A * X - B * Y| ≤ 2 * k * l := by
    intro A B X Y k l h1 h2 h3 h4
    have := two h1 (by rwa [abs_neg] : |(-B)| ≤ k) h3 h4
    rwa [neg_mul, ← sub_eq_add_neg] at this
  set g := px * a + py * b with hg
  set h := qx * a + qy * b with hh
  set c := a * η - b * ξ with hcd
  set d := a * ξ + b * η with hdd
  have hgb : |g| ≤ 2 * M * M := two hpx hpy ha hb
  have hhb : |h| ≤ 2 * M * M := two hqx hqy ha hb
  have hcb : |c| ≤ 2 * M * r := two' ha hb hη hξ
  have e1 : |g * η - h * ξ| ≤ 2 * (2 * M * M) * r := two' hgb hhb hη hξ
  have e2 : |g * ξ + h * η| ≤ 2 * (2 * M * M) * r := two hgb hhb hξ hη
  have hcd2 : c ^ 2 + d ^ 2 = (a ^ 2 + b ^ 2) * r ^ 2 := by rw [hr, hcd, hdd]; ring
  have hdiv : |px + qy + μ| ≤ 2 * M + μ := by
    calc |px + qy + μ| ≤ |px + qy| + |μ| := abs_add_le _ _
      _ ≤ |px| + |qy| + |μ| := by linarith [abs_add_le px qy]
      _ ≤ 2 * M + μ := by rw [abs_of_pos hμ]; linarith
  -- bound for d
  have hd1 : |d| * (m / 2) ≤ |c| * r * K1 := by
    have h1 : d * ((a ^ 2 + b ^ 2) - (g * ξ + h * η)) =
        c * (-(ω * (px + qy + μ)) * c + ω * (g * η - h * ξ)) := by linarith
    have h2 : |-(ω * (px + qy + μ)) * c + ω * (g * η - h * ξ)| ≤ r * K1 := by
      calc _ ≤ |-(ω * (px + qy + μ)) * c| + |ω * (g * η - h * ξ)| := abs_add_le _ _
        _ = ω * |px + qy + μ| * |c| + ω * |g * η - h * ξ| := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hω0]
        _ ≤ M * (2 * M + μ) * (2 * M * r) + M * (2 * (2 * M * M) * r) := by
          gcongr
        _ = r * K1 := by rw [hK1]; ring
    have h3 : m / 2 ≤ (a ^ 2 + b ^ 2) - (g * ξ + h * η) := by
      have h31 := (abs_le.1 e2).2
      have h32 : 2 * (2 * M * M) * r = r * (8 * M ^ 2) / 2 := by ring
      linarith
    calc |d| * (m / 2) ≤ |d| * ((a ^ 2 + b ^ 2) - (g * ξ + h * η)) := by gcongr
      _ = |d * ((a ^ 2 + b ^ 2) - (g * ξ + h * η))| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < (a ^ 2 + b ^ 2) - (g * ξ + h * η))]
      _ = |c| * |-(ω * (px + qy + μ)) * c + ω * (g * η - h * ξ)| := by rw [h1, abs_mul]
      _ ≤ |c| * (r * K1) := by gcongr
      _ = |c| * r * K1 := by ring
  have hd2 : |d| ≤ K2 * |c| * r := by
    have : K2 * |c| * r = |c| * r * K1 / (m / 2) := by rw [hK2]; field_simp
    rw [this, le_div_iff₀ (by positivity)]
    exact hd1
  have hd3 : |d| ≤ |c| := by
    have : K2 * |c| * r = |c| * (r * K2) := by ring
    rw [this] at hd2
    exact hd2.trans (mul_le_of_le_one_right (abs_nonneg _) r3)
  have hrc : m * r ^ 2 ≤ 2 * c ^ 2 := by
    have h1 : d ^ 2 ≤ c ^ 2 := sq_le_sq.2 hd3
    nlinarith [sq_nonneg r]
  have t1 : |a * v - b * u| ≤ 2 * M * (M * r ^ 2) := two' ha hb hv hu
  have t2 : |g * ξ + h * η + a * (px * ξ + py * η) + b * (qx * ξ + qy * η) + a * u + b * v| ≤
      10 * M ^ 2 * r := by
    have s1 : |a * (px * ξ + py * η) + b * (qx * ξ + qy * η)| ≤ 2 * M * (2 * M * r) :=
      two ha hb (two hpx hpy hξ hη) (two hqx hqy hξ hη)
    have s2 : |a * u + b * v| ≤ 2 * M * (M * r ^ 2) := two ha hb hu hv
    have s3 : r ^ 2 ≤ r := by nlinarith
    have s4 : 2 * M * (M * r ^ 2) ≤ 2 * M * (M * r) := by gcongr
    have e : g * ξ + h * η + a * (px * ξ + py * η) + b * (qx * ξ + qy * η) + a * u + b * v =
      (g * ξ + h * η) + (a * (px * ξ + py * η) + b * (qx * ξ + qy * η)) + (a * u + b * v) := by ring
    rw [e]
    calc _ ≤ |g * ξ + h * η| + |a * (px * ξ + py * η) + b * (qx * ξ + qy * η)| + |a * u + b * v| :=
          abs_add_three _ _ _
      _ ≤ 10 * M ^ 2 * r := by linarith
  have u1 : 2 * ω * c * (a * v - b * u) ≤ |c| * r ^ 2 * (4 * M ^ 3) := by
    calc 2 * ω * c * (a * v - b * u) ≤ |2 * ω * c * (a * v - b * u)| := le_abs_self _
      _ = 2 * ω * |c| * |a * v - b * u| := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * ω)]
      _ ≤ 2 * M * |c| * (2 * M * (M * r ^ 2)) := by gcongr
      _ = |c| * r ^ 2 * (4 * M ^ 3) := by ring
  have u2 : 2 * d * (g * ξ + h * η + a * (px * ξ + py * η) + b * (qx * ξ + qy * η) + a * u + b * v) ≤
      |c| * r ^ 2 * (20 * K2 * M ^ 2) := by
    calc _ ≤ |2 * d * (g * ξ + h * η + a * (px * ξ + py * η) + b * (qx * ξ + qy * η) + a * u + b * v)| :=
          le_abs_self _
      _ = 2 * |d| * |g * ξ + h * η + a * (px * ξ + py * η) + b * (qx * ξ + qy * η) + a * u + b * v| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ 2 * (K2 * |c| * r) * (10 * M ^ 2 * r) := by gcongr
      _ = |c| * r ^ 2 * (20 * K2 * M ^ 2) := by ring
  have u3 : |c| * r ^ 2 ≤ r * (4 * M / m) * c ^ 2 := by
    have h1 : r ^ 2 ≤ 2 / m * c ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
    calc |c| * r ^ 2 ≤ (2 * M * r) * (2 / m * c ^ 2) := by gcongr
      _ = r * (4 * M / m) * c ^ 2 := by ring
  have u4 : |c| * r ^ 2 * (4 * M ^ 3 + 20 * K2 * M ^ 2) ≤ 2 * μ * m * c ^ 2 := by
    calc _ ≤ r * (4 * M / m) * c ^ 2 * (4 * M ^ 3 + 20 * K2 * M ^ 2) := by gcongr
      _ = r * K3 * c ^ 2 := by rw [hK3]; ring
      _ ≤ 2 * μ * m * c ^ 2 := by gcongr
  have u5 : 2 * μ * m * c ^ 2 ≤ 2 * μ * ω * c ^ 2 := by gcongr
  linarith

lemma dE {A B X Y W P Q : ℝ → ℝ} {A' B' X' Y' W' P' Q' t : ℝ} (hA : HasDerivAt A A' t)
    (hB : HasDerivAt B B' t) (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) (hW : HasDerivAt W W' t)
    (hP : HasDerivAt P P' t) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun z => W z * (A z * (Q z - Y z) - B z * (P z - X z)) ^ 2 +
      (A z * (P z - X z) + B z * (Q z - Y z)) ^ 2)
      (W' * (A t * (Q t - Y t) - B t * (P t - X t)) ^ 2 +
        2 * W t * (A t * (Q t - Y t) - B t * (P t - X t)) *
          (A' * (Q t - Y t) + A t * (Q' - Y') - B' * (P t - X t) - B t * (P' - X')) +
        2 * (A t * (P t - X t) + B t * (Q t - Y t)) *
          (A' * (P t - X t) + A t * (P' - X') + B' * (Q t - Y t) + B t * (Q' - Y'))) t := by
  refine HasDerivAt.congr_deriv ((hW.mul (((hA.mul (hQ.sub hY)).sub (hB.mul (hP.sub hX))).pow 2)).add
    (((hA.mul (hP.sub hX)).add (hB.mul (hQ.sub hY))).pow 2)) ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]
  ring

lemma quad_bound {M : ℝ} (c : Fin 6 → ℝ) (ξ η : ℝ) (hc : |c 3| + |c 4| + |c 5| ≤ M) :
    |c 3 * ξ ^ 2 + c 4 * (ξ * η) + c 5 * η ^ 2| ≤ M * (ξ ^ 2 + η ^ 2) := by
  have i1 : |ξ * η| ≤ ξ ^ 2 + η ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ξ + η), sq_nonneg (ξ - η)]
  have i2 : |ξ ^ 2| ≤ ξ ^ 2 + η ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg η]
  have i3 : |η ^ 2| ≤ ξ ^ 2 + η ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg ξ]
  have i4 : 0 ≤ ξ ^ 2 + η ^ 2 := by positivity
  calc _ ≤ |c 3 * ξ ^ 2| + |c 4 * (ξ * η)| + |c 5 * η ^ 2| := abs_add_three _ _ _
    _ = |c 3| * |ξ ^ 2| + |c 4| * |ξ * η| + |c 5| * |η ^ 2| := by simp only [abs_mul]
    _ ≤ |c 3| * (ξ ^ 2 + η ^ 2) + |c 4| * (ξ ^ 2 + η ^ 2) + |c 5| * (ξ ^ 2 + η ^ 2) := by gcongr
    _ = (|c 3| + |c 4| + |c 5|) * (ξ ^ 2 + η ^ 2) := by ring
    _ ≤ M * (ξ ^ 2 + η ^ 2) := by gcongr

lemma qf_along {x y : ℝ → ℝ} {x' y' s : ℝ} (e : Fin 6 → ℝ) (hx : HasDerivAt x x' s)
    (hy : HasDerivAt y y' s) : HasDerivAt (fun s => qf e (x s) (y s))
      (qx e (x s) (y s) * x' + qy e (x s) (y s) * y') s := by
  unfold qf
  refine HasDerivAt.congr_deriv (((((((hx.const_mul (e 1)).const_add (e 0)).add
    (hy.const_mul (e 2))).add ((hx.pow 2).const_mul (e 3))).add
    ((hx.mul hy).const_mul (e 4))).add ((hy.pow 2).const_mul (e 5)))) ?_
  unfold qx qy; push_cast; ring

lemma qf_taylor (c : Fin 6 → ℝ) (X Y x y : ℝ) : qf c X Y = qf c x y + qx c x y * (X - x) +
    qy c x y * (Y - y) + (c 3 * (X - x) ^ 2 + c 4 * ((X - x) * (Y - y)) + c 5 * (Y - y) ^ 2) := by
  unfold qf qx qy; ring

lemma shift_deriv {f : ℝ → ℝ} {f' s t : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun z => f (s + (z - t))) f' t := by
  have e1 : HasDerivAt f f' (s + (t - t)) := by rw [sub_self, add_zero]; exact hf
  have e2 : HasDerivAt (fun z => s + (z - t)) 1 t := ((hasDerivAt_id t).sub_const t).const_add s
  refine HasDerivAt.congr_deriv (e1.comp t e2) (mul_one _)

lemma rev_deriv {φ : ℝ → ℝ} {φ' L t : ℝ} (ht : t < L) (hφ : HasDerivWithinAt φ (-φ') (Ici 0) (L - t)) :
    HasDerivAt (fun z => φ (max (L - z) 0)) φ' t := by
  have ht0 : 0 < L - t := by linarith
  have e1 : HasDerivAt φ (-φ') (L - t) := hφ.hasDerivAt (Ici_mem_nhds ht0)
  have e2 : HasDerivAt (fun z => L - z) (-1) t := (hasDerivAt_id t).const_sub L
  have e3 : HasDerivAt (fun z => φ (L - z)) φ' t :=
    HasDerivAt.congr_deriv (e1.comp t e2) (by ring)
  apply e3.congr_of_eventuallyEq
  have e4 : ∀ᶠ z in 𝓝 t, z < L := gt_mem_nhds ht
  filter_upwards [e4] with z hz
  rw [max_eq_left (by linarith)]

lemma eps_bound {M m ρ : ℝ} (hM1 : 1 ≤ M) : 8 * M ^ 3 * (ρ * m / (3 * M ^ 2)) ^ 2 ≤ m ^ 2 * ρ ^ 2 := by
  have hM0 : 0 < M := by linarith
  calc 8 * M ^ 3 * (ρ * m / (3 * M ^ 2)) ^ 2 ≤ 9 * M ^ 4 * (ρ * m / (3 * M ^ 2)) ^ 2 := by
        have : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
        have h9 : 8 * M ^ 3 ≤ 9 * M ^ 4 := by
          have : 0 ≤ M ^ 4 := by positivity
          linarith
        gcongr
    _ = m ^ 2 * ρ ^ 2 := by field_simp; ring
set_option maxHeartbeats 1000000 in
/-- orbits of the reversed field cannot converge to a cycle with negative divergence integral -/
theorem lyap {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T : ℝ} (h : Cyc c d x y T) {D : ℝ → ℝ}
    (hD : ∀ t, HasDerivAt D (qx c (x t) (y t) + qy d (x t) (y t)) t) (hneg : D T < D 0) :
    ∃ ε > 0, ∀ φ1 φ2 : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt φ1 (-(qf c (φ1 t) (φ2 t))) (Ici 0) t) →
      (∀ t, 0 ≤ t → HasDerivWithinAt φ2 (-(qf d (φ1 t) (φ2 t))) (Ici 0) t) →
      (∀ t, 0 ≤ t → ∃ s, |φ1 t - x s| < ε ∧ |φ2 t - y s| < ε) →
      (∀ ε' > 0, ∃ t, 0 ≤ t ∧ ∃ s, |φ1 t - x s| < ε' ∧ |φ2 t - y s| < ε') →
      ∃ s, φ1 0 = x s ∧ φ2 0 = y s := by
  have hT := h.hT
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (h.dx t).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.2 fun t => (h.dy t).continuousAt
  have cD : Continuous D := continuous_iff_continuousAt.2 fun t => (hD t).continuousAt
  have cqf : ∀ c : Fin 6 → ℝ, Continuous fun t => qf c (x t) (y t) := fun c => by
    unfold qf; fun_prop
  have cqx : ∀ c : Fin 6 → ℝ, Continuous fun t => qx c (x t) (y t) := fun c => by
    unfold qx; fun_prop
  have cqy : ∀ c : Fin 6 → ℝ, Continuous fun t => qy c (x t) (y t) := fun c => by
    unfold qy; fun_prop
  have pqf : ∀ c : Fin 6 → ℝ, ∀ t, qf c (x (t + T)) (y (t + T)) = qf c (x t) (y t) := fun c t => by
    rw [h.px, h.py]
  have pqx : ∀ c : Fin 6 → ℝ, ∀ t, qx c (x (t + T)) (y (t + T)) = qx c (x t) (y t) := fun c t => by
    rw [h.px, h.py]
  have pqy : ∀ c : Fin 6 → ℝ, ∀ t, qy c (x (t + T)) (y (t + T)) = qy c (x t) (y t) := fun c t => by
    rw [h.px, h.py]
  set μ := (D 0 - D T) / T with hμd
  have hμ : 0 < μ := div_pos (by linarith) hT
  have hDT : ∀ s, D (s + T) = D s + (D T - D 0) := by
    intro s
    have h1 : ∀ t, HasDerivAt (fun s => D (s + T) - D s) 0 t := by
      intro t
      refine HasDerivAt.congr_deriv (((hD (t + T)).comp_add_const t T).sub (hD t)) ?_
      rw [pqx, pqy, sub_self]
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) s 0
    simp only [zero_add] at h2
    linarith
  set ω : ℝ → ℝ := fun s => Real.exp (-2 * (D s + μ * s)) with hω
  have hωp : ∀ s, ω (s + T) = ω s := by
    intro s
    simp only [hω, hDT]
    congr 1
    rw [hμd]; field_simp; ring
  have hωd : ∀ s, HasDerivAt ω (-2 * ω s * (qx c (x s) (y s) + qy d (x s) (y s) + μ)) s := by
    intro s
    have h1 : HasDerivAt (fun s => -2 * (D s + μ * s))
        (-2 * (qx c (x s) (y s) + qy d (x s) (y s) + μ * 1)) s :=
      ((hD s).add ((hasDerivAt_id s).const_mul μ)).const_mul (-2)
    refine HasDerivAt.congr_deriv h1.exp ?_
    simp only [hω]; ring
  have cω : Continuous ω := continuous_iff_continuousAt.2 fun t => (hωd t).continuousAt
  have hω0 : ∀ s, 0 < ω s := fun s => Real.exp_pos _
  -- constants
  obtain ⟨K1, k1, hK1⟩ := per_bound hT (cqf c) (pqf c)
  obtain ⟨K2, k2, hK2⟩ := per_bound hT (cqf d) (pqf d)
  obtain ⟨K3, k3, hK3⟩ := per_bound hT (cqx c) (pqx c)
  obtain ⟨K4, k4, hK4⟩ := per_bound hT (cqy c) (pqy c)
  obtain ⟨K5, k5, hK5⟩ := per_bound hT (cqx d) (pqx d)
  obtain ⟨K6, k6, hK6⟩ := per_bound hT (cqy d) (pqy d)
  obtain ⟨K7, k7, hK7⟩ := per_bound hT cω hωp
  obtain ⟨m1, hm1, hm1'⟩ := per_pos hT cω hωp hω0
  obtain ⟨m2, hm2, hm2'⟩ := per_pos hT (f := fun t => qf c (x t) (y t) ^ 2 + qf d (x t) (y t) ^ 2)
    (((cqf c).pow 2).add ((cqf d).pow 2)) (fun t => by rw [pqf, pqf]) (fun t => by
      by_contra hc
      have h1 := sq_nonneg (qf c (x t) (y t))
      have h2 := sq_nonneg (qf d (x t) (y t))
      exact h.ne t ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith),
        pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)⟩)
  set M := 1 + K1 + K2 + K3 + K4 + K5 + K6 + K7 + (|c 3| + |c 4| + |c 5|) + (|d 3| + |d 4| + |d 5|) with hM
  have p1 : 0 ≤ |c 3| + |c 4| + |c 5| := by positivity
  have p2 : 0 ≤ |d 3| + |d 4| + |d 5| := by positivity
  have hM1 : 1 ≤ M := by linarith
  have b1 : ∀ s, |qf c (x s) (y s)| ≤ M := fun s => (hK1 s).trans (by linarith)
  have b2 : ∀ s, |qf d (x s) (y s)| ≤ M := fun s => (hK2 s).trans (by linarith)
  have b3 : ∀ s, |qx c (x s) (y s)| ≤ M := fun s => (hK3 s).trans (by linarith)
  have b4 : ∀ s, |qy c (x s) (y s)| ≤ M := fun s => (hK4 s).trans (by linarith)
  have b5 : ∀ s, |qx d (x s) (y s)| ≤ M := fun s => (hK5 s).trans (by linarith)
  have b6 : ∀ s, |qy d (x s) (y s)| ≤ M := fun s => (hK6 s).trans (by linarith)
  have b7 : ∀ s, ω s ≤ M := fun s => (le_abs_self _).trans ((hK7 s).trans (by linarith))
  have b8 : |c 3| + |c 4| + |c 5| ≤ M := by linarith
  have b9 : |d 3| + |d 4| + |d 5| ≤ M := by linarith
  clear_value M
  set m := min 1 (min m1 m2) with hm
  have hm0 : 0 < m := by positivity
  have hmle : m ≤ 1 := min_le_left _ _
  have hmle1 : m ≤ m1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmle2 : m ≤ m2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ, hpt⟩ := ptw (μ := μ) hM1 hm0 hμ
  let E : ℝ → ℝ → ℝ → ℝ := fun s q1 q2 =>
    ω s * (qf c (x s) (y s) * (q2 - y s) - qf d (x s) (y s) * (q1 - x s)) ^ 2 +
      (qf c (x s) (y s) * (q1 - x s) + qf d (x s) (y s) * (q2 - y s)) ^ 2
  -- upper and lower bounds
  have two : ∀ {A B X Y k l : ℝ}, |A| ≤ k → |B| ≤ k → |X| ≤ l → |Y| ≤ l → (A * X + B * Y) ^ 2 ≤ (2 * k * l) ^ 2 := by
    intro A B X Y k l h1 h2 h3 h4
    have h5 : |A * X| ≤ k * l := by
      rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have h6 : |B * Y| ≤ k * l := by
      rw [abs_mul]; exact mul_le_mul h2 h4 (abs_nonneg _) ((abs_nonneg _).trans h2)
    have h7 : |A * X + B * Y| ≤ 2 * k * l := by
      calc |A * X + B * Y| ≤ |A * X| + |B * Y| := abs_add_le _ _
        _ ≤ 2 * k * l := by linarith
    have h8 := abs_nonneg (A * X + B * Y)
    rw [← sq_abs]
    exact pow_le_pow_left₀ h8 h7 2
  have hup : ∀ s q1 q2 δ, |q1 - x s| < δ → |q2 - y s| < δ → E s q1 q2 ≤ 8 * M ^ 3 * δ ^ 2 := by
    intro s q1 q2 δ h1 h2
    have ha : |qf c (x s) (y s)| ≤ M := b1 s
    have hb : |qf d (x s) (y s)| ≤ M := b2 s
    have e1 : (qf c (x s) (y s) * (q2 - y s) - qf d (x s) (y s) * (q1 - x s)) ^ 2 ≤ (2 * M * δ) ^ 2 := by
      have := two ha (by rwa [abs_neg] : |-(qf d (x s) (y s))| ≤ M) h2.le h1.le
      rwa [neg_mul, ← sub_eq_add_neg] at this
    have e2 := two ha hb h1.le h2.le
    have e3 : ω s ≤ M := b7 s
    have e4 := (hω0 s).le
    calc E s q1 q2 ≤ M * (2 * M * δ) ^ 2 + (2 * M * δ) ^ 2 := by
          have : ω s * (qf c (x s) (y s) * (q2 - y s) - qf d (x s) (y s) * (q1 - x s)) ^ 2 ≤
            M * (2 * M * δ) ^ 2 := by gcongr
          exact add_le_add this e2
      _ = (M + 1) * (4 * M ^ 2 * δ ^ 2) := by ring
      _ ≤ (2 * M) * (4 * M ^ 2 * δ ^ 2) := by gcongr; linarith
      _ = 8 * M ^ 3 * δ ^ 2 := by ring
  have hlo : ∀ s q1 q2, m ^ 2 * ((q1 - x s) ^ 2 + (q2 - y s) ^ 2) ≤ E s q1 q2 := by
    intro s q1 q2
    have e1 : m ≤ ω s := hmle1.trans (hm1' s)
    have e2 : m ≤ qf c (x s) (y s) ^ 2 + qf d (x s) (y s) ^ 2 := hmle2.trans (hm2' s)
    calc m ^ 2 * ((q1 - x s) ^ 2 + (q2 - y s) ^ 2)
        = m * (m * ((q1 - x s) ^ 2 + (q2 - y s) ^ 2)) := by ring
      _ ≤ m * ((qf c (x s) (y s) ^ 2 + qf d (x s) (y s) ^ 2) * ((q1 - x s) ^ 2 + (q2 - y s) ^ 2)) := by
        gcongr
      _ = m * (qf c (x s) (y s) * (q2 - y s) - qf d (x s) (y s) * (q1 - x s)) ^ 2 +
          m * (qf c (x s) (y s) * (q1 - x s) + qf d (x s) (y s) * (q2 - y s)) ^ 2 := by ring
      _ ≤ E s q1 q2 := by
        apply add_le_add
        · gcongr
        · exact mul_le_of_le_one_left (sq_nonneg _) hmle
  set ε := ρ * m / (3 * M ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0, ?_⟩
  intro φ1 φ2 hφ1 hφ2 hnear hconv
  have cφ1 : Continuous fun t => φ1 (max t 0) :=
    ContinuousOn.comp_continuous (s := Ici (0:ℝ)) (fun t ht => (hφ1 t ht).continuousWithinAt)
      (continuous_id.max continuous_const) (fun t => mem_Ici.2 (le_max_right _ _))
  have cφ2 : Continuous fun t => φ2 (max t 0) :=
    ContinuousOn.comp_continuous (s := Ici (0:ℝ)) (fun t ht => (hφ2 t ht).continuousWithinAt)
      (continuous_id.max continuous_const) (fun t => mem_Ici.2 (le_max_right _ _))
  have key : ∀ L, 0 ≤ L → ∃ s, ∀ s', E s (φ1 0) (φ2 0) ≤ E s' (φ1 L) (φ2 L) := by
    intro L hL
    have := env (e := fun s z => E s (φ1 (max (L - z) 0)) (φ2 (max (L - z) 0))) hT hL ?_ ?_ ?_
    · obtain ⟨s, hs⟩ := this
      refine ⟨s, fun s' => ?_⟩
      have := hs s'
      simpa [hL] using this
    · have g1 : Continuous fun p : ℝ × ℝ => φ1 (max (L - p.2) 0) :=
        cφ1.comp (continuous_const.sub continuous_snd)
      have g2 : Continuous fun p : ℝ × ℝ => φ2 (max (L - p.2) 0) :=
        cφ2.comp (continuous_const.sub continuous_snd)
      have g3 : Continuous fun p : ℝ × ℝ => x p.1 := cx.comp continuous_fst
      have g4 : Continuous fun p : ℝ × ℝ => y p.1 := cy.comp continuous_fst
      have g5 : Continuous fun p : ℝ × ℝ => ω p.1 := cω.comp continuous_fst
      have g6 : Continuous fun p : ℝ × ℝ => qf c (x p.1) (y p.1) := (cqf c).comp continuous_fst
      have g7 : Continuous fun p : ℝ × ℝ => qf d (x p.1) (y p.1) := (cqf d).comp continuous_fst
      exact (g5.mul (((g6.mul (g2.sub g4)).sub (g7.mul (g1.sub g3))).pow 2)).add
        (((g6.mul (g1.sub g3)).add (g7.mul (g2.sub g4))).pow 2)
    · intro s t
      simp only [E, h.px, h.py, hωp]
    · intro t ht s hs
      have ht0 : 0 < L - t := by linarith [ht.2]
      have hmax : max (L - t) 0 = L - t := max_eq_left ht0.le
      simp only [hmax] at hs
      set q1 := φ1 (L - t) with hq1
      set q2 := φ2 (L - t) with hq2
      -- derivative in s
      have daa := qf_along c (h.dx s) (h.dy s)
      have dbb := qf_along d (h.dx s) (h.dy s)
      have z1 := dE daa dbb (h.dx s) (h.dy s) (hωd s) (hasDerivAt_const s q1) (hasDerivAt_const s q2)
      have z2 : IsLocalMin (fun s => E s q1 q2) s := Eventually.of_forall hs
      have z3 := z2.hasDerivAt_eq_zero z1
      -- total derivative
      have z4 := dE (shift_deriv (t := t) daa) (shift_deriv dbb) (shift_deriv (h.dx s)) (shift_deriv (h.dy s))
        (shift_deriv (hωd s)) (rev_deriv ht.2 (hφ1 (L - t) ht0.le)) (rev_deriv ht.2 (hφ2 (L - t) ht0.le))
      refine ⟨_, ?_, z4⟩
      simp only [sub_self, add_zero, hmax, ← hq1, ← hq2]
      -- smallness of r
      set ξ := q1 - x s with hξ
      set η := q2 - y s with hη
      have hr2 : √(ξ ^ 2 + η ^ 2) ^ 2 = ξ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
      have hrρ : √(ξ ^ 2 + η ^ 2) ≤ ρ := by
        obtain ⟨s', hs1, hs2⟩ := hnear (L - t) ht0.le
        have e1 := (hlo s q1 q2).trans ((hs s').trans (hup s' q1 q2 ε hs1 hs2))
        have e2 : 8 * M ^ 3 * ε ^ 2 ≤ m ^ 2 * ρ ^ 2 := eps_bound hM1
        have e3 : ξ ^ 2 + η ^ 2 ≤ ρ ^ 2 := le_of_mul_le_mul_left (e1.trans e2) (by positivity)
        exact Real.sqrt_le_iff.2 ⟨hρ.le, e3⟩
      have fin := hpt (qf c (x s) (y s)) (qf d (x s) (y s)) (qx c (x s) (y s)) (qy c (x s) (y s))
        (qx d (x s) (y s)) (qy d (x s) (y s)) (ω s)
        (c 3 * ξ ^ 2 + c 4 * (ξ * η) + c 5 * η ^ 2) (d 3 * ξ ^ 2 + d 4 * (ξ * η) + d 5 * η ^ 2) ξ η
        (√(ξ ^ 2 + η ^ 2)) (b1 s) (b2 s) (b3 s) (b4 s) (b5 s) (b6 s) (hmle1.trans (hm1' s)) (b7 s)
        (hmle2.trans (hm2' s)) (Real.sqrt_nonneg _) hr2 hrρ (by rw [hr2]; exact quad_bound c ξ η b8)
        (by rw [hr2]; exact quad_bound d ξ η b9)
        (by rw [← z3]; ring)
      rw [qf_taylor c q1 q2 (x s) (y s), qf_taylor d q1 q2 (x s) (y s), ← hξ, ← hη]
      refine le_trans (le_of_eq ?_) fin
      ring
  obtain ⟨s0, hs0⟩ := key 0 le_rfl
  have hle : ∀ δ > 0, E s0 (φ1 0) (φ2 0) ≤ 8 * M ^ 3 * δ ^ 2 := by
    intro δ hδ
    obtain ⟨L, hL, s', h1, h2⟩ := hconv δ hδ
    obtain ⟨s, hs⟩ := key L hL
    exact (hs0 s).trans ((hs s').trans (hup s' _ _ δ h1 h2))
  have hz : E s0 (φ1 0) (φ2 0) ≤ 0 := by
    by_contra hc
    have hc := not_le.1 hc
    have h1 := hle (√(E s0 (φ1 0) (φ2 0) / (16 * M ^ 3))) (Real.sqrt_pos.2 (by positivity))
    rw [Real.sq_sqrt (by positivity)] at h1
    have h2 : 8 * M ^ 3 * (E s0 (φ1 0) (φ2 0) / (16 * M ^ 3)) = E s0 (φ1 0) (φ2 0) / 2 := by
      field_simp; ring
    linarith
  have h1 := (hlo s0 (φ1 0) (φ2 0)).trans hz
  have h2 : (φ1 0 - x s0) ^ 2 + (φ2 0 - y s0) ^ 2 ≤ 0 := by
    by_contra hc
    have hc := not_le.1 hc
    have : 0 < m ^ 2 * ((φ1 0 - x s0) ^ 2 + (φ2 0 - y s0) ^ 2) := by positivity
    linarith
  have i1 := sq_nonneg (φ1 0 - x s0)
  have i2 := sq_nonneg (φ2 0 - y s0)
  exact ⟨s0, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩

-- part 5
lemma mkBr {L w Sg A k : ℝ → ℝ} {ε b : ℝ} (hb : 0 < b) (cL : ContinuousOn L (Icc 0 b))
    (cw : ContinuousOn w (Icc 0 b)) (cS : ContinuousOn Sg (Icc 0 b))
    (hA : ∀ s ∈ Ioo 0 b, 0 < A s) (hw : ∀ s ∈ Ioo 0 b, 0 < w s)
    (dL : ∀ s ∈ Ioo 0 b, HasDerivAt L (A s * w s) s)
    (dw : ∀ s ∈ Ioo 0 b, HasDerivAt w (A s * (k (L s) - ε * w s)) s)
    (dS : ∀ s ∈ Ioo 0 b, HasDerivAt Sg (A s) s) (w0 : 0 < w 0) (wb : w b = 0) (S0 : Sg 0 = 0) :
    ∃ w' s', Br k ε (L 0) (L b) w' s' ∧ w' (L 0) = w 0 ∧ s' (L b) = Sg b := by
  have hm : StrictMonoOn L (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 b) cL
    intro t ht
    rw [interior_Icc] at ht
    rw [(dL t ht).deriv]
    exact mul_pos (hA t ht) (hw t ht)
  obtain ⟨r, hrc, hr1, hr2⟩ := exists_inv hb.le cL hm
  have l0 : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.2 hb.le
  have lb : b ∈ Icc 0 b := right_mem_Icc.2 hb.le
  have r0 : r (L 0) = 0 := hr2 0 l0
  have rb : r (L b) = b := hr2 b lb
  have hmaps : MapsTo r (Icc (L 0) (L b)) (Icc 0 b) := fun F hF => (hr1 F hF).1
  have hint : ∀ F ∈ Ioo (L 0) (L b), r F ∈ Ioo 0 b := by
    intro F hF
    obtain ⟨h1, h2⟩ := hr1 F ⟨hF.1.le, hF.2.le⟩
    refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
    · intro h; rw [← h] at h2; linarith [hF.1]
    · intro h; rw [h] at h2; linarith [hF.2]
  have dr : ∀ F ∈ Ioo (L 0) (L b), HasDerivAt r (A (r F) * w (r F))⁻¹ F := by
    intro F hF
    have h1 := hint F hF
    have hn : Icc (L 0) (L b) ∈ 𝓝 F := Icc_mem_nhds hF.1 hF.2
    refine HasDerivAt.of_local_left_inverse (hrc.continuousAt hn) (dL _ h1)
      (mul_pos (hA _ h1) (hw _ h1)).ne' ?_
    filter_upwards [hn] with y hy
    exact (hr1 y hy).2
  refine ⟨fun F => w (r F), fun F => Sg (r F), ⟨hm l0 lb hb, cw.comp hrc hmaps, cS.comp hrc hmaps,
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro F hF
    rcases hF.1.lt_or_eq with h | h
    · exact hw _ (hint F ⟨h, hF.2⟩)
    · rw [← h]; simp only [r0]; exact w0
  · intro F hF
    have h1 := hint F hF
    have h2 := (hA _ h1).ne'
    have h3 := (hw _ h1).ne'
    refine HasDerivAt.congr_deriv ((dw _ h1).comp F (dr F hF)) ?_
    rw [(hr1 F ⟨hF.1.le, hF.2.le⟩).2]
    field_simp
  · intro F hF
    have h1 := hint F hF
    have h2 := (hA _ h1).ne'
    have h3 := (hw _ h1).ne'
    refine HasDerivAt.congr_deriv ((dS _ h1).comp F (dr F hF)) ?_
    field_simp
  · simp only [rb, wb]
  · simp only [r0, S0]
  · simp only [r0]
  · simp only [rb]

/-- data of a cycle of a Lienard system -/
structure Lien (x v S ω f g F : ℝ → ℝ) (xf xg t0 t1 T : ℝ) : Prop where
  h01 : t0 < t1
  h1T : t1 < t0 + T
  xpos : ∀ t, 0 < x t
  dx : ∀ t, HasDerivAt x (ω (x t) * v t) t
  dv : ∀ t, HasDerivAt v (ω (x t) * (-g (x t) - f (x t) * v t)) t
  dS : ∀ t, HasDerivAt S (ω (x t) * f (x t)) t
  pS : S (t0 + T) = S t0
  px : x (t0 + T) = x t0
  v0 : v t0 = 0
  v1 : v t1 = 0
  vT : v (t0 + T) = 0
  vpos : ∀ t ∈ Ioo t0 t1, 0 < v t
  vneg : ∀ t ∈ Ioo t1 (t0 + T), v t < 0
  ωpos : ∀ y, 0 < y → 0 < ω y
  dF : ∀ y, 0 < y → HasDerivAt F (f y) y
  cf : ∀ y, 0 < y → ContinuousAt f y
  cg : ∀ y, 0 < y → ContinuousAt g y
  mf : x t0 < xf
  fM : xf < x t1
  fneg : ∀ y, 0 < y → y < xf → f y < 0
  fpos : ∀ y, xf < y → 0 < f y
  mg : x t0 < xg
  gM : xg < x t1
  gneg : ∀ y, x t0 ≤ y → y < xg → g y < 0
  gpos : ∀ y, xg < y → y ≤ x t1 → 0 < g y
  g0 : g xg = 0

lemma quarter {x v S ω f g F k : ℝ → ℝ} {φ τ tf b : ℝ} (hφ : φ = 1 ∨ φ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hb : 0 < b) (xpos : ∀ t, 0 < x t)
    (dx : ∀ t, HasDerivAt x (ω (x t) * v t) t)
    (dv : ∀ t, HasDerivAt v (ω (x t) * (-g (x t) - f (x t) * v t)) t)
    (dS : ∀ t, HasDerivAt S (ω (x t) * f (x t)) t)
    (ωpos : ∀ y, 0 < y → 0 < ω y) (dF : ∀ y, 0 < y → HasDerivAt F (f y) y)
    (hf : ∀ s ∈ Ioo 0 b, 0 < φ * f (x (tf + φ * τ * s)))
    (hv : ∀ s ∈ Ico 0 b, 0 < τ * v (tf + φ * τ * s)) (hvb : v (tf + φ * τ * b) = 0)
    (hk : ∀ s ∈ Ioo 0 b, k (F (x (tf + φ * τ * s))) =
      -g (x (tf + φ * τ * s)) / f (x (tf + φ * τ * s))) :
    ∃ w' s', Br k τ (F (x tf)) (F (x (tf + φ * τ * b))) w' s' ∧ w' (F (x tf)) = τ * v tf ∧
      s' (F (x (tf + φ * τ * b))) = τ * (S (tf + φ * τ * b) - S tf) := by
  have hφ2 : φ * φ = 1 := by rcases hφ with h | h <;> rw [h] <;> norm_num
  have hτ2 : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have sh : ∀ s, HasDerivAt (fun s => tf + φ * τ * s) (φ * τ) s := by
    intro s
    refine HasDerivAt.congr_deriv (((hasDerivAt_id s).const_mul (φ * τ)).const_add tf) (mul_one _)
  have dx' : ∀ s, HasDerivAt (fun s => x (tf + φ * τ * s))
      (ω (x (tf + φ * τ * s)) * v (tf + φ * τ * s) * (φ * τ)) s := fun s =>
    (dx (tf + φ * τ * s)).comp s (sh s)
  have d1 : ∀ s, HasDerivAt (fun s => F (x (tf + φ * τ * s)))
      (φ * (ω (x (tf + φ * τ * s)) * f (x (tf + φ * τ * s))) * (τ * v (tf + φ * τ * s))) s := by
    intro s
    refine HasDerivAt.congr_deriv ((dF _ (xpos (tf + φ * τ * s))).comp s (dx' s)) ?_
    ring
  have d2 : ∀ s, HasDerivAt (fun s => τ * v (tf + φ * τ * s))
      (φ * (ω (x (tf + φ * τ * s)) * (-g (x (tf + φ * τ * s)) - f (x (tf + φ * τ * s)) * v (tf + φ * τ * s)))) s := by
    intro s
    refine HasDerivAt.congr_deriv (((dv (tf + φ * τ * s)).comp s (sh s)).const_mul τ) ?_
    linear_combination (φ * (ω (x (tf + φ * τ * s)) * (-g (x (tf + φ * τ * s)) - f (x (tf + φ * τ * s)) * v (tf + φ * τ * s)))) * hτ2
  have d3 : ∀ s, HasDerivAt (fun s => τ * (S (tf + φ * τ * s) - S tf))
      (φ * (ω (x (tf + φ * τ * s)) * f (x (tf + φ * τ * s)))) s := by
    intro s
    refine HasDerivAt.congr_deriv ((((dS (tf + φ * τ * s)).comp s (sh s)).sub_const (S tf)).const_mul τ) ?_
    linear_combination (φ * (ω (x (tf + φ * τ * s)) * f (x (tf + φ * τ * s)))) * hτ2
  have hA : ∀ s ∈ Ioo 0 b, 0 < φ * (ω (x (tf + φ * τ * s)) * f (x (tf + φ * τ * s))) := by
    intro s hs
    have := mul_pos (ωpos _ (xpos (tf + φ * τ * s))) (hf s hs)
    linarith
  have key := mkBr (k := k) (ε := τ) hb (fun s _ => (d1 s).continuousAt.continuousWithinAt)
    (fun s _ => (d2 s).continuousAt.continuousWithinAt)
    (fun s _ => (d3 s).continuousAt.continuousWithinAt) hA (fun s hs => hv s ⟨hs.1.le, hs.2⟩)
    (fun s _ => d1 s) (fun s hs => by
      refine HasDerivAt.congr_deriv (d2 s) ?_
      simp only [hk s hs]
      have hf0 : f (x (tf + φ * τ * s)) ≠ 0 := by
        intro h0; have := hf s hs; rw [h0, mul_zero] at this; exact lt_irrefl _ this
      field_simp
      linear_combination (φ * (ω (x (tf + φ * τ * s)) * f (x (tf + φ * τ * s))) * v (tf + φ * τ * s)) * hτ2)
    (fun s _ => d3 s) (hv 0 ⟨le_rfl, hb⟩) (by simp only [hvb, mul_zero]) (by simp)
  simpa using key

-- part 6
/-- the two branches of a cycle seen as graphs over the level of `F` -/
structure Bran (f g F xL xR : ℝ → ℝ) (m M xf : ℝ) : Prop where
  Fl : F xf < F m
  Fr : F xf < F M
  cL : ContinuousOn xL (Icc (F xf) (F m))
  cR : ContinuousOn xR (Icc (F xf) (F M))
  L1 : ∀ y ∈ Icc (F xf) (F m), xL y ∈ Icc m xf ∧ F (xL y) = y
  R1 : ∀ y ∈ Icc (F xf) (F M), xR y ∈ Icc xf M ∧ F (xR y) = y
  L2 : ∀ z ∈ Icc m xf, xL (F z) = z
  R2 : ∀ z ∈ Icc xf M, xR (F z) = z
  mL : StrictAntiOn F (Icc m xf)
  mR : StrictMonoOn F (Icc xf M)

theorem Lien.branches {x v S ω f g F : ℝ → ℝ} {xf xg t0 t1 T : ℝ} (h : Lien x v S ω f g F xf xg t0 t1 T) :
    ∃ xL xR : ℝ → ℝ, Bran f g F xL xR (x t0) (x t1) xf ∧
    ∃ wtL stL wbL sbL wtR stR wbR sbR : ℝ → ℝ,
      Br (fun y => -g (xL y) / f (xL y)) 1 (F xf) (F (x t0)) wtL stL ∧
      Br (fun y => -g (xL y) / f (xL y)) (-1) (F xf) (F (x t0)) wbL sbL ∧
      Br (fun y => -g (xR y) / f (xR y)) 1 (F xf) (F (x t1)) wtR stR ∧
      Br (fun y => -g (xR y) / f (xR y)) (-1) (F xf) (F (x t1)) wbR sbR ∧
      wtL (F xf) = wtR (F xf) ∧ wbL (F xf) = wbR (F xf) ∧
      stL (F (x t0)) + sbL (F (x t0)) = stR (F (x t1)) + sbR (F (x t1)) := by
  have m0 : 0 < x t0 := h.xpos _
  have xf0 : 0 < xf := m0.trans h.mf
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (h.dx t).continuousAt
  have mL : StrictAntiOn F (Icc (x t0) xf) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y hy => (h.dF y (m0.trans_le hy.1)).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    rw [(h.dF y (m0.trans hy.1)).deriv]
    exact h.fneg y (m0.trans hy.1) hy.2
  have mR : StrictMonoOn F (Icc xf (x t1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y hy => (h.dF y (xf0.trans_le hy.1)).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    rw [(h.dF y (xf0.trans hy.1)).deriv]
    exact h.fpos y hy.1
  have x1 : StrictMonoOn x (Icc t0 t1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cx.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(h.dx t).deriv]
    exact mul_pos (h.ωpos _ (h.xpos t)) (h.vpos t ht)
  have x2 : StrictAntiOn x (Icc t1 (t0 + T)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cx.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(h.dx t).deriv]
    exact mul_neg_of_pos_of_neg (h.ωpos _ (h.xpos t)) (h.vneg t ht)
  obtain ⟨tt, htt, xtt⟩ := intermediate_value_Icc h.h01.le cx.continuousOn ⟨h.mf.le, h.fM.le⟩
  obtain ⟨tb, htb, xtb⟩ := intermediate_value_Icc' h.h1T.le cx.continuousOn
    (show xf ∈ Icc (x (t0 + T)) (x t1) from ⟨by rw [h.px]; exact h.mf.le, h.fM.le⟩)
  have htt0 : t0 < tt := lt_of_le_of_ne htt.1 (by rintro rfl; exact absurd h.mf (by rw [xtt]; exact lt_irrefl _))
  have htt1 : tt < t1 := lt_of_le_of_ne htt.2 (by rintro rfl; exact absurd h.fM (by rw [xtt]; exact lt_irrefl _))
  have htb0 : t1 < tb := lt_of_le_of_ne htb.1 (by rintro rfl; exact absurd h.fM (by rw [xtb]; exact lt_irrefl _))
  have htb1 : tb < t0 + T := lt_of_le_of_ne htb.2 (by
    intro h1; rw [h1, h.px] at xtb; exact absurd h.mf (by rw [xtb]; exact lt_irrefl _))
  -- inverses
  obtain ⟨r, r1, r2, r3⟩ := exists_inv (L := fun y => - F y) h.mf.le
    (fun y hy => (h.dF y (m0.trans_le hy.1)).continuousAt.neg.continuousWithinAt)
    (fun a ha b hb hab => neg_lt_neg (mL ha hb hab))
  obtain ⟨xR, q1, q2, q3⟩ := exists_inv (L := F) h.fM.le
    (fun y hy => (h.dF y (xf0.trans_le hy.1)).continuousAt.continuousWithinAt) mR
  have hB : Bran f g F (fun y => r (-y)) xR (x t0) (x t1) xf := by
    refine ⟨mL (left_mem_Icc.2 h.mf.le) (right_mem_Icc.2 h.mf.le) h.mf,
      mR (left_mem_Icc.2 h.fM.le) (right_mem_Icc.2 h.fM.le) h.fM, ?_, q1, ?_, q2, ?_, q3, mL, mR⟩
    · apply r1.comp continuous_neg.continuousOn
      intro y hy
      exact ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
    · intro y hy
      obtain ⟨a1, a2⟩ := r2 (-y) ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
      exact ⟨a1, neg_injective a2⟩
    · intro z hz
      exact r3 z hz
  refine ⟨_, _, hB, ?_⟩
  -- four arcs
  have e1 : tt + (-1) * 1 * (tt - t0) = t0 := by ring
  have e2 : tb + (-1) * (-1) * (t0 + T - tb) = t0 + T := by ring
  have e3 : tt + 1 * 1 * (t1 - tt) = t1 := by ring
  have e4 : tb + 1 * (-1) * (tb - t1) = t1 := by ring
  have w1 : ∀ s ∈ Ioo 0 (tt - t0), x (tt + (-1) * 1 * s) ∈ Ioo (x t0) xf := by
    intro s hs
    have i1 : tt + (-1) * 1 * s ∈ Icc t0 t1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨x1 (left_mem_Icc.2 h.h01.le) i1 (by linarith [hs.2]), ?_⟩
    rw [← xtt]; exact x1 i1 htt (by linarith [hs.1])
  have w2 : ∀ s ∈ Ioo 0 (t0 + T - tb), x (tb + (-1) * (-1) * s) ∈ Ioo (x t0) xf := by
    intro s hs
    have i1 : tb + (-1) * (-1) * s ∈ Icc t1 (t0 + T) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨by rw [← h.px]; exact x2 i1 (right_mem_Icc.2 h.h1T.le) (by linarith [hs.2]), ?_⟩
    rw [← xtb]; exact x2 htb i1 (by linarith [hs.1])
  have w3 : ∀ s ∈ Ioo 0 (t1 - tt), x (tt + 1 * 1 * s) ∈ Ioo xf (x t1) := by
    intro s hs
    have i1 : tt + 1 * 1 * s ∈ Icc t0 t1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨?_, x1 i1 (right_mem_Icc.2 h.h01.le) (by linarith [hs.2])⟩
    rw [← xtt]; exact x1 htt i1 (by linarith [hs.1])
  have w4 : ∀ s ∈ Ioo 0 (tb - t1), x (tb + 1 * (-1) * s) ∈ Ioo xf (x t1) := by
    intro s hs
    have i1 : tb + 1 * (-1) * s ∈ Icc t1 (t0 + T) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨?_, x2 (left_mem_Icc.2 h.h1T.le) i1 (by linarith [hs.2])⟩
    rw [← xtb]; exact x2 i1 htb (by linarith [hs.1])
  obtain ⟨wtL, stL, b1, c1, d1⟩ := quarter (k := fun y => -g (r (-y)) / f (r (-y))) (φ := -1) (τ := 1)
    (tf := tt) (b := tt - t0) (Or.inr rfl) (Or.inl rfl) (by linarith) h.xpos h.dx h.dv h.dS h.ωpos h.dF
    (fun s hs => by have := h.fneg _ (h.xpos _) (w1 s hs).2; linarith)
    (fun s hs => by
      have := h.vpos (tt + (-1) * 1 * s) ⟨by linarith [hs.2], by linarith [hs.1]⟩; linarith)
    (by rw [e1]; exact h.v0)
    (fun s hs => by
      have := hB.L2 _ ⟨(w1 s hs).1.le, (w1 s hs).2.le⟩
      rw [this])
  obtain ⟨wbL, sbL, b2, c2, d2⟩ := quarter (k := fun y => -g (r (-y)) / f (r (-y))) (φ := -1) (τ := -1)
    (tf := tb) (b := t0 + T - tb) (Or.inr rfl) (Or.inr rfl) (by linarith) h.xpos h.dx h.dv h.dS h.ωpos h.dF
    (fun s hs => by have := h.fneg _ (h.xpos _) (w2 s hs).2; linarith)
    (fun s hs => by
      have := h.vneg (tb + (-1) * (-1) * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith)
    (by rw [e2]; exact h.vT)
    (fun s hs => by
      have := hB.L2 _ ⟨(w2 s hs).1.le, (w2 s hs).2.le⟩
      rw [this])
  obtain ⟨wtR, stR, b3, c3, d3⟩ := quarter (k := fun y => -g (xR y) / f (xR y)) (φ := 1) (τ := 1)
    (tf := tt) (b := t1 - tt) (Or.inl rfl) (Or.inl rfl) (by linarith) h.xpos h.dx h.dv h.dS h.ωpos h.dF
    (fun s hs => by have := h.fpos _ (w3 s hs).1; linarith)
    (fun s hs => by
      have := h.vpos (tt + 1 * 1 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith)
    (by rw [e3]; exact h.v1)
    (fun s hs => by
      have := hB.R2 _ ⟨(w3 s hs).1.le, (w3 s hs).2.le⟩
      rw [this])
  obtain ⟨wbR, sbR, b4, c4, d4⟩ := quarter (k := fun y => -g (xR y) / f (xR y)) (φ := 1) (τ := -1)
    (tf := tb) (b := tb - t1) (Or.inl rfl) (Or.inr rfl) (by linarith) h.xpos h.dx h.dv h.dS h.ωpos h.dF
    (fun s hs => by have := h.fpos _ (w4 s hs).1; linarith)
    (fun s hs => by
      have := h.vneg (tb + 1 * (-1) * s) ⟨by linarith [hs.2], by linarith [hs.1]⟩; linarith)
    (by rw [e4]; exact h.v1)
    (fun s hs => by
      have := hB.R2 _ ⟨(w4 s hs).1.le, (w4 s hs).2.le⟩
      rw [this])
  rw [e1, xtt] at b1 
  rw [e2, xtb, h.px] at b2
  rw [e3, xtt] at b3
  rw [e4, xtb] at b4
  rw [e1] at d1; rw [e2, h.px, h.pS] at d2; rw [e3] at d3; rw [e4] at d4
  rw [xtt] at c1 c3
  rw [xtb] at c2 c4
  refine ⟨wtL, stL, wbL, sbL, wtR, stR, wbR, sbR, b1, b2, b3, b4, by rw [c1, c3], by rw [c2, c4], ?_⟩
  rw [d1, d2, d3, d4]; ring

-- part 7
/-- comparison when the invariant is proportional to the level -/
theorem cmp_lin {k1 k2 : ℝ → ℝ} {Fm F1 F2 : ℝ} {wt1 st1 wb1 sb1 wt2 st2 wb2 sb2 : ℝ → ℝ}
    (t1 : Br k1 1 Fm F1 wt1 st1) (b1 : Br k1 (-1) Fm F1 wb1 sb1)
    (t2 : Br k2 1 Fm F2 wt2 st2) (b2 : Br k2 (-1) Fm F2 wb2 sb2)
    (ht : wt1 Fm = wt2 Fm) (hb : wb1 Fm = wb2 Fm) (hs : st1 F1 + sb1 F1 = st2 F2 + sb2 F2)
    (n2 : ∀ F ∈ Ioc Fm F2, k2 F < 0)
    (n1 : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 → ∀ F ∈ Ioc F0 F1, k1 F < 0)
    (hc : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → ContinuousAt k1 F0 ∧ ContinuousAt k2 F0)
    (star : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 → ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → 0 < ς * F0 →
      ∀ F' ∈ Ioc F0 F1, ∀ F'' ∈ Ioc F0 F2, ς * F'' * k1 F' ≤ ς * F' * k2 F'') :
    F1 = F2 ∧ ∀ F ∈ Ioo Fm F1, k1 F = k2 F := by
  have near : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 → ∀ U, F0 < U →
      ∃ G, F0 < G ∧ G < U ∧ G < F1 ∧ G < F2 ∧ k1 G < k2 G := by
    intro F0 h0 h02 hk U hU
    obtain ⟨c1, c2⟩ := hc F0 h0 h02
    have h1 : ∀ᶠ y in 𝓝 F0, k1 y < k2 y := c1.eventually_lt c2 hk
    have h2 : ∀ᶠ y in 𝓝[>] F0, k1 y < k2 y := nhdsWithin_le_nhds h1
    have h3 : ∀ᶠ y in 𝓝[>] F0, y ∈ Ioo F0 (min U (min F1 F2)) :=
      Ioo_mem_nhdsGT (lt_min hU (lt_min h0.2 h02))
    obtain ⟨G, hG1, hG2⟩ := (h2.and h3).exists
    exact ⟨G, hG2.1, hG2.2.trans_le (min_le_left _ _),
      hG2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hG2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)), hG1⟩
  have posS : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 → 0 ≤ F0 →
      ∀ F' ∈ Ioc F0 F1, ∀ F'' ∈ Ioc F0 F2, F'' * k1 F' ≤ F' * k2 F'' := by
    intro F0 h0 h02 hk hF0 F' hF' F'' hF''
    obtain ⟨G, g1, g2, g3, g4, g5⟩ := near F0 h0 h02 hk (min F' F'') (lt_min hF'.1 hF''.1)
    have := star G ⟨h0.1.trans g1, g3⟩ g4 g5 1 (Or.inl rfl) (by linarith) F'
      ⟨g2.trans_le (min_le_left _ _), hF'.2⟩ F'' ⟨g2.trans_le (min_le_right _ _), hF''.2⟩
    linarith
  have negS : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 → F0 < 0 →
      ∀ F' ∈ Ioc F0 F1, ∀ F'' ∈ Ioc F0 F2, F' * k2 F'' ≤ F'' * k1 F' := by
    intro F0 h0 h02 hk hF0 F' hF' F'' hF''
    have := star F0 h0 h02 hk (-1) (Or.inr rfl) (by linarith) F' hF' F'' hF''
    linarith
  have negF2 : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 → F0 < 0 → F2 < 0 := by
    intro F0 h0 h02 hk hF0
    obtain ⟨F', a1, a2⟩ := exists_between (lt_min h0.2 hF0)
    have a3 := a2.trans_le (min_le_left _ _)
    have a4 := a2.trans_le (min_le_right _ _)
    have b1 := negS F0 h0 h02 hk hF0 F' ⟨a1, a3.le⟩ F2 ⟨h02, le_rfl⟩
    have b2 := n2 F2 ⟨h0.1.trans h02, le_rfl⟩
    have b3 := n1 F0 h0 h02 hk F' ⟨a1, a3.le⟩
    have b4 : 0 < F' * k2 F2 := mul_pos_of_neg_of_neg a4 b2
    by_contra hc
    have : F2 * k1 F' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) b3.le
    linarith
  by_cases hF2 : F2 = 0
  · -- the scaling is not available, but then no crossing at negative levels
    refine tstar (lam := 1) (mu := F1 - F2) t1 b1 t2 b2 ht hb hs (fun F hF => n2 F ⟨hF.1, hF.2.le⟩)
      (by ring) ?_ ?_
    · intro F0 h0 h02 hk
      exact absurd (negF2 F0 h0 h02 hk (by linarith)) (by linarith)
    · intro h12 F0 h0 hk
      exact absurd (negF2 F0 h0 (h0.2.trans h12) hk (by linarith [h0.2])) (by linarith)
  refine tstar (lam := F1 / F2) (mu := 0) t1 b1 t2 b2 ht hb hs (fun F hF => n2 F ⟨hF.1, hF.2.le⟩)
      (by field_simp; ring) ?_ ?_
  · intro F0 h0 h02 hk F hF hF2'
    rcases lt_or_ge F0 0 with h | h
    · have h3 := negF2 F0 h0 h02 hk h
      have h4 := negS F0 h0 h02 hk h F ⟨hF.1, hF.2.le⟩ F ⟨hF.1, hF2'.le⟩
      have h5 : F < 0 := hF2'.trans h3
      exact (mul_le_mul_left_of_neg h5).1 h4
    · have h4 := posS F0 h0 h02 hk h F ⟨hF.1, hF.2.le⟩ F ⟨hF.1, hF2'.le⟩
      have h5 : 0 < F := h.trans_lt hF.1
      exact le_of_mul_le_mul_left h4 h5
  · intro h12 F0 h0 hk
    have h02 := h0.2.trans h12
    rcases lt_or_ge F0 0 with h | h
    · have h3 := negF2 F0 h0 h02 hk h
      have hl : 0 < F1 / F2 := div_pos_of_neg_of_neg (by linarith) h3
      have hl1 : 1 < F1 / F2 := by rw [one_lt_div_of_neg h3]; exact h12
      refine ⟨hl, fun F hF => ?_⟩
      have h5 : F < 0 := hF.2.trans h3
      refine ⟨by nlinarith, fun h6 => ?_⟩
      have h7 : F1 / F2 * F + 0 < F1 := by
        have : F1 / F2 * F < F1 / F2 * F2 := mul_lt_mul_of_pos_left hF.2 hl
        rw [div_mul_cancel₀ _ hF2] at this; linarith
      have h4 := negS F0 h0 h02 hk h _ ⟨h6, h7.le⟩ F ⟨hF.1, hF.2.le⟩
      have h8 : F * (F1 / F2 * k2 F) ≤ F * k1 (F1 / F2 * F + 0) := by
        calc F * (F1 / F2 * k2 F) = (F1 / F2 * F + 0) * k2 F := by ring
          _ ≤ _ := h4
      exact (mul_le_mul_left_of_neg h5).1 h8
    · have h3 : 0 < F1 := h.trans_lt h0.2
      have h3' : 0 < F2 := h3.trans h12
      have hl : 0 < F1 / F2 := div_pos h3 h3'
      have hl1 : F1 / F2 < 1 := by rw [div_lt_one h3']; exact h12
      refine ⟨hl, fun F hF => ?_⟩
      have h5 : 0 < F := h.trans_lt hF.1
      refine ⟨by nlinarith, fun h6 => ?_⟩
      have h7 : F1 / F2 * F + 0 < F1 := by
        have : F1 / F2 * F < F1 / F2 * F2 := mul_lt_mul_of_pos_left hF.2 hl
        rw [div_mul_cancel₀ _ hF2] at this; linarith
      have h4 := posS F0 h0 h02 hk h _ ⟨h6, h7.le⟩ F ⟨hF.1, hF.2.le⟩
      have h8 : F * k1 (F1 / F2 * F + 0) ≤ F * (F1 / F2 * k2 F) := by
        calc _ ≤ (F1 / F2 * F + 0) * k2 F := h4
          _ = _ := by ring
      exact le_of_mul_le_mul_left h8 h5

/-- comparison when the invariant is just the slope -/
theorem cmp_const {k1 k2 : ℝ → ℝ} {Fm F1 F2 : ℝ} {wt1 st1 wb1 sb1 wt2 st2 wb2 sb2 : ℝ → ℝ}
    (t1 : Br k1 1 Fm F1 wt1 st1) (b1 : Br k1 (-1) Fm F1 wb1 sb1)
    (t2 : Br k2 1 Fm F2 wt2 st2) (b2 : Br k2 (-1) Fm F2 wb2 sb2)
    (ht : wt1 Fm = wt2 Fm) (hb : wb1 Fm = wb2 Fm) (hs : st1 F1 + sb1 F1 = st2 F2 + sb2 F2)
    (n2 : ∀ F ∈ Ioc Fm F2, k2 F < 0)
    (star : ∀ F0 ∈ Ioo Fm F1, F0 < F2 → k1 F0 < k2 F0 →
      ∀ F' ∈ Ioc F0 F1, ∀ F'' ∈ Ioc F0 F2, k1 F' ≤ k2 F'') :
    F1 = F2 ∧ ∀ F ∈ Ioo Fm F1, k1 F = k2 F := by
  refine tstar (lam := 1) (mu := F1 - F2) t1 b1 t2 b2 ht hb hs (fun F hF => n2 F ⟨hF.1, hF.2.le⟩)
      (by ring) ?_ ?_
  · intro F0 h0 h02 hk F hF hF2
    exact star F0 h0 h02 hk F ⟨hF.1, hF.2.le⟩ F ⟨hF.1, hF2.le⟩
  · intro h12 F0 h0 hk
    refine ⟨one_pos, fun F hF => ⟨by linarith, fun h6 => ?_⟩⟩
    rw [one_mul (k2 F)]
    exact star F0 h0 (h0.2.trans h12) hk _ ⟨h6, by linarith [hF.2]⟩ F ⟨hF.1, hF.2.le⟩

/-- data for the geometric part -/
structure Geo (f g F xL xR ρ N W J : ℝ → ℝ) (m M xf xg : ℝ) : Prop where
  B : Bran f g F xL xR m M xf
  m0 : 0 < m
  mf : m < xf
  fM : xf < M
  hρ : ∀ y, 0 < y → 0 < ρ y
  hN : ∀ y, 0 < y → N y = ρ y * J (F y) * f y
  hW : ∀ y, 0 < y → W y = ρ y * g y
  fneg : ∀ y, 0 < y → y < xf → f y < 0
  fpos : ∀ y, xf < y → 0 < f y
  f0 : f xf = 0
  mg : m < xg
  gM : xg < M
  gneg : ∀ y, m ≤ y → y < xg → g y < 0
  gpos : ∀ y, xg < y → y ≤ M → 0 < g y
  g0 : g xg = 0

section
variable {f g F xL xR ρ N W J : ℝ → ℝ} {m M xf xg : ℝ}

lemma Geo.xLm (G : Geo f g F xL xR ρ N W J m M xf xg) {y : ℝ} (hy : y ∈ Ioc (F xf) (F m)) :
    m ≤ xL y ∧ xL y < xf ∧ F (xL y) = y := by
  obtain ⟨h1, h2⟩ := G.B.L1 y ⟨hy.1.le, hy.2⟩
  refine ⟨h1.1, lt_of_le_of_ne h1.2 ?_, h2⟩
  intro h; rw [h] at h2; linarith [hy.1]

lemma Geo.xRm (G : Geo f g F xL xR ρ N W J m M xf xg) {y : ℝ} (hy : y ∈ Ioc (F xf) (F M)) :
    xf < xR y ∧ xR y ≤ M ∧ F (xR y) = y := by
  obtain ⟨h1, h2⟩ := G.B.R1 y ⟨hy.1.le, hy.2⟩
  refine ⟨lt_of_le_of_ne h1.1 ?_, h1.2, h2⟩
  intro h; rw [← h] at h2; linarith [hy.1]

lemma Geo.xLlt (G : Geo f g F xL xR ρ N W J m M xf xg) {a b : ℝ} (ha : a ∈ Ioc (F xf) (F m))
    (hb : b ∈ Ioc (F xf) (F m)) (hab : a < b) : xL b < xL a := by
  obtain ⟨a1, a2, a3⟩ := G.xLm ha
  obtain ⟨b1, b2, b3⟩ := G.xLm hb
  by_contra h
  have := G.B.mL.antitoneOn ⟨a1, a2.le⟩ ⟨b1, b2.le⟩ (not_lt.1 h)
  rw [a3, b3] at this; linarith

lemma Geo.xRlt (G : Geo f g F xL xR ρ N W J m M xf xg) {a b : ℝ} (ha : a ∈ Ioc (F xf) (F M))
    (hb : b ∈ Ioc (F xf) (F M)) (hab : a < b) : xR a < xR b := by
  obtain ⟨a1, a2, a3⟩ := G.xRm ha
  obtain ⟨b1, b2, b3⟩ := G.xRm hb
  by_contra h
  have := G.B.mR.monotoneOn ⟨b1.le, b2⟩ ⟨a1.le, a2⟩ (not_lt.1 h)
  rw [a3, b3] at this; linarith

lemma Geo.Nk (G : Geo f g F xL xR ρ N W J m M xf xg) {ς p : ℝ} (hp : 0 < p) (hf : f p ≠ 0) (hg : g p ≠ 0) :
    ς * N p = (ς * J (F p) / (-(-g p / f p))) * W p := by
  rw [G.hN p hp, G.hW p hp]
  field_simp

lemma div_neg_lt {a b k l : ℝ} (hk : k < 0) (hl : l < 0) (h : a * l < b * k) : b / (-l) < a / (-k) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

lemma Geo.alpha (G : Geo f g F xL xR ρ N W J m M xf xg) (hgf : xg ≤ xf) {F0 F' F'' ς : ℝ}
    (h0 : F0 ∈ Ioo (F xf) (F m)) (h0' : F0 < F M) (hς : 0 < ς * J F0)
    (hk : -g (xL F0) / f (xL F0) < -g (xR F0) / f (xR F0)) (h' : F' ∈ Ioc F0 (F m)) (h'' : F'' ∈ Ioc F0 (F M)) :
    (∃ c, PP (fun x => ς * N x) W (xL F') c) ∨
      ς * J F'' * (-g (xL F') / f (xL F')) ≤ ς * J F' * (-g (xR F'') / f (xR F'')) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hno, hlt⟩ := hcon
  have i0 : F0 ∈ Ioc (F xf) (F m) := ⟨h0.1, h0.2.le⟩
  have i0' : F0 ∈ Ioc (F xf) (F M) := ⟨h0.1, h0'.le⟩
  have i1 : F' ∈ Ioc (F xf) (F m) := ⟨h0.1.trans h'.1, h'.2⟩
  have i2 : F'' ∈ Ioc (F xf) (F M) := ⟨h0.1.trans h''.1, h''.2⟩
  obtain ⟨a1, a2, a3⟩ := G.xLm i0
  obtain ⟨b1, b2, b3⟩ := G.xRm i0'
  obtain ⟨c1, c2, c3⟩ := G.xLm i1
  obtain ⟨d1, d2, d3⟩ := G.xRm i2
  have p12 := G.xLlt i0 i1 h'.1
  have p45 := G.xRlt i0' i2 h''.1
  have m0 := G.m0
  have f1 := G.fneg _ (m0.trans_le c1) c2
  have f2 := G.fneg _ (m0.trans_le a1) a2
  have f4 := G.fpos _ b1
  have f5 := G.fpos _ d1
  have g4 := G.gpos _ (hgf.trans_lt b1) b2
  have g5 := G.gpos _ (hgf.trans_lt d1) d2
  have kR0 : -g (xR F0) / f (xR F0) < 0 := div_neg_of_neg_of_pos (by linarith) f4
  have kR2 : -g (xR F'') / f (xR F'') < 0 := div_neg_of_neg_of_pos (by linarith) f5
  have kL0 := hk.trans kR0
  have g2 : g (xL F0) < 0 := by
    by_contra h
    have : 0 ≤ -g (xL F0) / f (xL F0) := div_nonneg_of_nonpos (by linarith [not_lt.1 h]) f2.le
    linarith
  have l2 : xL F0 < xg := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h1 | h1
    · linarith [G.gpos _ h1 (a2.le.trans G.fM.le)]
    · rw [← h1, G.g0] at g2; exact lt_irrefl _ g2
  have g1 : g (xL F') < 0 := G.gneg _ c1 (p12.trans l2)
  have kL1 : -g (xL F') / f (xL F') < 0 := div_neg_of_pos_of_neg (by linarith) f1
  have w3 : 0 ≤ W xf := by
    rw [G.hW _ (m0.trans G.mf)]
    apply mul_nonneg (G.hρ _ (m0.trans G.mf)).le
    rcases hgf.lt_or_eq with h1 | h1
    · exact (G.gpos _ h1 G.fM.le).le
    · rw [← h1, G.g0]
  have wn : ∀ p, 0 < p → g p < 0 → W p < 0 := fun p hp hg => by
    rw [G.hW p hp]; exact mul_neg_of_pos_of_neg (G.hρ p hp) hg
  have wp : ∀ p, 0 < p → 0 < g p → 0 < W p := fun p hp hg => by
    rw [G.hW p hp]; exact mul_pos (G.hρ p hp) hg
  have xf0 := m0.trans G.mf
  refine (fun ⟨c, hc⟩ => hno c hc) (fail_alpha (N := fun x => ς * N x) (m0.trans_le c1) p12 a2 b1 p45
    (wn _ (m0.trans_le c1) g1) (wn _ (m0.trans_le a1) g2) w3 (wp _ (xf0.trans b1) g4)
    (wp _ (xf0.trans d1) g5) (G.Nk (m0.trans_le c1) f1.ne g1.ne) (G.Nk (m0.trans_le a1) f2.ne g2.ne)
    (by simp only [G.hN _ xf0, G.f0, mul_zero]) (G.Nk (xf0.trans b1) f4.ne' g4.ne')
    (G.Nk (xf0.trans d1) f5.ne' g5.ne') ?_ ?_ ?_)
  · rw [a3]; exact div_pos hς (by linarith)
  · rw [a3, b3]
    exact div_neg_lt kR0 kL0 (mul_lt_mul_of_pos_left hk hς)
  · rw [c3, d3]
    exact div_neg_lt kL1 kR2 hlt

lemma Geo.beta (G : Geo f g F xL xR ρ N W J m M xf xg) (hgf : xf ≤ xg) {F0 F' F'' ς : ℝ}
    (h0 : F0 ∈ Ioo (F xf) (F M)) (h0' : F0 < F m) (hς : 0 < ς * J F0)
    (hk : -g (xR F0) / f (xR F0) < -g (xL F0) / f (xL F0)) (h' : F' ∈ Ioc F0 (F M)) (h'' : F'' ∈ Ioc F0 (F m)) :
    (∃ c, PP (fun x => ς * N x) W (xL F'') c) ∨
      ς * J F'' * (-g (xR F') / f (xR F')) ≤ ς * J F' * (-g (xL F'') / f (xL F'')) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hno, hlt⟩ := hcon
  have i0 : F0 ∈ Ioc (F xf) (F m) := ⟨h0.1, h0'.le⟩
  have i0' : F0 ∈ Ioc (F xf) (F M) := ⟨h0.1, h0.2.le⟩
  have i1 : F'' ∈ Ioc (F xf) (F m) := ⟨h0.1.trans h''.1, h''.2⟩
  have i2 : F' ∈ Ioc (F xf) (F M) := ⟨h0.1.trans h'.1, h'.2⟩
  obtain ⟨a1, a2, a3⟩ := G.xLm i0
  obtain ⟨b1, b2, b3⟩ := G.xRm i0'
  obtain ⟨c1, c2, c3⟩ := G.xLm i1
  obtain ⟨d1, d2, d3⟩ := G.xRm i2
  have p12 := G.xLlt i0 i1 h''.1
  have p45 := G.xRlt i0' i2 h'.1
  have m0 := G.m0
  have xf0 := m0.trans G.mf
  have f1 := G.fneg _ (m0.trans_le c1) c2
  have f2 := G.fneg _ (m0.trans_le a1) a2
  have f4 := G.fpos _ b1
  have f5 := G.fpos _ d1
  have g1 := G.gneg _ c1 (c2.trans_le hgf)
  have g2 := G.gneg _ a1 (a2.trans_le hgf)
  have kL0 : -g (xL F0) / f (xL F0) < 0 := div_neg_of_pos_of_neg (by linarith) f2
  have kL2 : -g (xL F'') / f (xL F'') < 0 := div_neg_of_pos_of_neg (by linarith) f1
  have kR0 := hk.trans kL0
  have g4 : 0 < g (xR F0) := by
    by_contra h
    have : 0 ≤ -g (xR F0) / f (xR F0) := div_nonneg (by linarith [not_lt.1 h]) f4.le
    linarith
  have l2 : xg < xR F0 := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h1 | h1
    · linarith [G.gneg _ (G.mf.le.trans b1.le) h1]
    · rw [h1, G.g0] at g4; exact lt_irrefl _ g4
  have g5 : 0 < g (xR F') := G.gpos _ (l2.trans p45) d2
  have kR1 : -g (xR F') / f (xR F') < 0 := div_neg_of_neg_of_pos (by linarith) f5
  have w3 : W xf ≤ 0 := by
    rw [G.hW _ xf0]
    apply mul_nonpos_of_nonneg_of_nonpos (G.hρ _ xf0).le
    rcases hgf.lt_or_eq with h1 | h1
    · exact (G.gneg _ G.mf.le h1).le
    · rw [h1, G.g0]
  have wn : ∀ p, 0 < p → g p < 0 → W p < 0 := fun p hp hg => by
    rw [G.hW p hp]; exact mul_neg_of_pos_of_neg (G.hρ p hp) hg
  have wp : ∀ p, 0 < p → 0 < g p → 0 < W p := fun p hp hg => by
    rw [G.hW p hp]; exact mul_pos (G.hρ p hp) hg
  refine (fun ⟨c, hc⟩ => hno c hc) (fail_beta (N := fun x => ς * N x) (m0.trans_le c1) p12 a2 b1 p45
    (wn _ (m0.trans_le c1) g1) (wn _ (m0.trans_le a1) g2) w3 (wp _ (xf0.trans b1) g4)
    (wp _ (xf0.trans d1) g5) (G.Nk (m0.trans_le c1) f1.ne g1.ne) (G.Nk (m0.trans_le a1) f2.ne g2.ne)
    (by simp only [G.hN _ xf0, G.f0, mul_zero]) (G.Nk (xf0.trans b1) f4.ne' g4.ne')
    (G.Nk (xf0.trans d1) f5.ne' g5.ne') ?_ ?_ ?_)
  · rw [b3]; exact div_pos hς (by linarith)
  · rw [a3, b3]
    exact div_neg_lt kL0 kR0 (mul_lt_mul_of_pos_left hk hς)
  · rw [c3, d3]
    exact div_neg_lt kR1 kL2 hlt
end

-- part 8
section
variable {f g F xL xR ρ N W J : ℝ → ℝ} {m M xf xg : ℝ}

lemma Geo.kRneg (G : Geo f g F xL xR ρ N W J m M xf xg) (hgf : xg ≤ xf) {y : ℝ}
    (hy : y ∈ Ioc (F xf) (F M)) : -g (xR y) / f (xR y) < 0 := by
  obtain ⟨b1, b2, b3⟩ := G.xRm hy
  have := G.gpos _ (hgf.trans_lt b1) b2
  exact div_neg_of_neg_of_pos (by linarith) (G.fpos _ b1)

lemma Geo.kLneg (G : Geo f g F xL xR ρ N W J m M xf xg) (hgf : xf ≤ xg) {y : ℝ}
    (hy : y ∈ Ioc (F xf) (F m)) : -g (xL y) / f (xL y) < 0 := by
  obtain ⟨b1, b2, b3⟩ := G.xLm hy
  have := G.gneg _ b1 (b2.trans_le hgf)
  exact div_neg_of_pos_of_neg (by linarith) (G.fneg _ (G.m0.trans_le b1) b2)

lemma Geo.beyL (G : Geo f g F xL xR ρ N W J m M xf xg) {F0 F' : ℝ} (h0 : F0 ∈ Ioo (F xf) (F m))
    (hk : -g (xL F0) / f (xL F0) < 0) (h' : F' ∈ Ioc F0 (F m)) : -g (xL F') / f (xL F') < 0 := by
  have i0 : F0 ∈ Ioc (F xf) (F m) := ⟨h0.1, h0.2.le⟩
  have i1 : F' ∈ Ioc (F xf) (F m) := ⟨h0.1.trans h'.1, h'.2⟩
  obtain ⟨a1, a2, a3⟩ := G.xLm i0
  obtain ⟨c1, c2, c3⟩ := G.xLm i1
  have p12 := G.xLlt i0 i1 h'.1
  have f1 := G.fneg _ (G.m0.trans_le c1) c2
  have f2 := G.fneg _ (G.m0.trans_le a1) a2
  have g2 : g (xL F0) < 0 := by
    by_contra h
    have : 0 ≤ -g (xL F0) / f (xL F0) := div_nonneg_of_nonpos (by linarith [not_lt.1 h]) f2.le
    linarith
  have l2 : xL F0 < xg := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h1 | h1
    · linarith [G.gpos _ h1 (a2.le.trans G.fM.le)]
    · rw [← h1, G.g0] at g2; exact lt_irrefl _ g2
  have g1 : g (xL F') < 0 := G.gneg _ c1 (p12.trans l2)
  exact div_neg_of_pos_of_neg (by linarith) f1

lemma Geo.beyR (G : Geo f g F xL xR ρ N W J m M xf xg) {F0 F' : ℝ} (h0 : F0 ∈ Ioo (F xf) (F M))
    (hk : -g (xR F0) / f (xR F0) < 0) (h' : F' ∈ Ioc F0 (F M)) : -g (xR F') / f (xR F') < 0 := by
  have i0' : F0 ∈ Ioc (F xf) (F M) := ⟨h0.1, h0.2.le⟩
  have i2 : F' ∈ Ioc (F xf) (F M) := ⟨h0.1.trans h'.1, h'.2⟩
  obtain ⟨b1, b2, b3⟩ := G.xRm i0'
  obtain ⟨d1, d2, d3⟩ := G.xRm i2
  have p45 := G.xRlt i0' i2 h'.1
  have f4 := G.fpos _ b1
  have f5 := G.fpos _ d1
  have g4 : 0 < g (xR F0) := by
    by_contra h
    have : 0 ≤ -g (xR F0) / f (xR F0) := div_nonneg (by linarith [not_lt.1 h]) f4.le
    linarith
  have l2 : xg < xR F0 := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h1 | h1
    · linarith [G.gneg _ (G.mf.le.trans b1.le) h1]
    · rw [h1, G.g0] at g4; exact lt_irrefl _ g4
  have g5 : 0 < g (xR F') := G.gpos _ (l2.trans p45) d2
  exact div_neg_of_neg_of_pos (by linarith) f5

lemma Geo.ctL (G : Geo f g F xL xR ρ N W J m M xf xg) (cf : ∀ y, 0 < y → ContinuousAt f y)
    (cg : ∀ y, 0 < y → ContinuousAt g y) {F0 : ℝ} (h0 : F0 ∈ Ioo (F xf) (F m)) :
    ContinuousAt (fun y => -g (xL y) / f (xL y)) F0 := by
  obtain ⟨a1, a2, a3⟩ := G.xLm ⟨h0.1, h0.2.le⟩
  have p := G.m0.trans_le a1
  have c := G.B.cL.continuousAt (Icc_mem_nhds h0.1 h0.2)
  exact ((ContinuousAt.comp (g := g) (cg _ p) c).neg).div (ContinuousAt.comp (g := f) (cf _ p) c) (G.fneg _ p a2).ne

lemma Geo.ctR (G : Geo f g F xL xR ρ N W J m M xf xg) (cf : ∀ y, 0 < y → ContinuousAt f y)
    (cg : ∀ y, 0 < y → ContinuousAt g y) {F0 : ℝ} (h0 : F0 ∈ Ioo (F xf) (F M)) :
    ContinuousAt (fun y => -g (xR y) / f (xR y)) F0 := by
  obtain ⟨a1, a2, a3⟩ := G.xRm ⟨h0.1, h0.2.le⟩
  have p := (G.m0.trans G.mf).trans a1
  have c := G.B.cR.continuousAt (Icc_mem_nhds h0.1 h0.2)
  exact ((ContinuousAt.comp (g := g) (cg _ p) c).neg).div (ContinuousAt.comp (g := f) (cf _ p) c) (G.fpos _ a1).ne'

/-- the center case -/
lemma Geo.center (G : Geo f g F xL xR ρ N W J m M xf xg) (cN : Continuous N) (cW : Continuous W)
    (hgf : xg = xf) (hF : F m = F M)
    (hk : ∀ y ∈ Ioo (F xf) (F m), -g (xL y) / f (xL y) = -g (xR y) / f (xR y)) :
    (∃ y c, PP N W y c) ∨ ∃ c0, ∀ x ∈ Ioo m xf, N x = c0 * W x := by
  have m0 := G.m0
  have xf0 := m0.trans G.mf
  have Wn : ∀ x ∈ Ioo m xf, W x < 0 := fun x hx => by
    rw [G.hW x (m0.trans hx.1)]
    exact mul_neg_of_pos_of_neg (G.hρ x (m0.trans hx.1)) (G.gneg x hx.1.le (by rw [hgf]; exact hx.2))
  by_cases hc : ∀ a ∈ Ioo m xf, ∀ b ∈ Ioo m xf, a < b → N a / W a = N b / W b
  · right
    have hmid : (m + xf) / 2 ∈ Ioo m xf := ⟨by linarith [G.mf], by linarith [G.mf]⟩
    refine ⟨N ((m + xf) / 2) / W ((m + xf) / 2), fun x hx => ?_⟩
    have : N x / W x = N ((m + xf) / 2) / W ((m + xf) / 2) := by
      rcases lt_trichotomy x ((m + xf) / 2) with h | h | h
      · exact hc x hx _ hmid h
      · rw [← h]
      · exact (hc _ hmid x hx h).symm
    rw [← this, div_mul_cancel₀ _ (Wn x hx).ne]
  · left
    push Not at hc
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hc
    refine ⟨a, center_PP (m0.trans ha.1) hab hb.2 cN cW
      (fun x hx => Wn x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩)
      (by rw [G.hN _ xf0, G.f0, mul_zero]) (by rw [G.hW _ xf0, ← hgf, G.g0, mul_zero]) ?_ hne⟩
    intro x hx
    have hx' : x ∈ Ioo m xf := ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    have x0 := m0.trans hx'.1
    have hFx : F x ∈ Ioo (F xf) (F m) :=
      ⟨G.B.mL ⟨hx'.1.le, hx'.2.le⟩ ⟨G.mf.le, le_rfl⟩ hx'.2, G.B.mL ⟨le_rfl, G.mf.le⟩ ⟨hx'.1.le, hx'.2.le⟩ hx'.1⟩
    obtain ⟨b1, b2, b3⟩ := G.xRm (y := F x) ⟨hFx.1, by rw [← hF]; exact hFx.2.le⟩
    refine ⟨xR (F x), b1, ?_⟩
    have fx := G.fneg x x0 hx'.2
    have gx := G.gneg x hx'.1.le (by rw [hgf]; exact hx'.2)
    have fz := G.fpos _ b1
    have gz := G.gpos _ (by rw [hgf]; exact b1) b2
    have e1 := G.Nk (ς := 1) x0 fx.ne gx.ne
    have e2 := G.Nk (ς := 1) (xf0.trans b1) fz.ne' gz.ne'
    have e3 := hk (F x) hFx
    rw [G.B.L2 x ⟨hx'.1.le, hx'.2.le⟩] at e3
    rw [b3, ← e3] at e2
    rw [one_mul] at e1 e2
    rw [e2, e1, mul_div_cancel_right₀ _ (Wn x hx').ne]

end

/-- one side of the line `x = 0` -/
theorem side {x v S ω f g F ρ N W J : ℝ → ℝ} {xf xg t0 t1 T : ℝ} (h : Lien x v S ω f g F xf xg t0 t1 T)
    (cN : Continuous N) (cW : Continuous W) (hJ : (∀ y, J y = y) ∨ (∀ y, J y = 1))
    (hρ : ∀ y, 0 < y → 0 < ρ y) (hN : ∀ y, 0 < y → N y = ρ y * J (F y) * f y)
    (hW : ∀ y, 0 < y → W y = ρ y * g y) (f0 : f xf = 0) :
    (∃ y c, PP N W y c) ∨ ∃ c0, ∀ y ∈ Ioo (x t0) xf, N y = c0 * W y := by
  obtain ⟨xL, xR, B, wtL, stL, wbL, sbL, wtR, stR, wbR, sbR, b1, b2, b3, b4, ht, hb, hs⟩ := h.branches
  have G : Geo f g F xL xR ρ N W J (x t0) (x t1) xf xg :=
    ⟨B, h.xpos _, h.mf, h.fM, hρ, hN, hW, h.fneg, h.fpos, f0, h.mg, h.gM, h.gneg, h.gpos, h.g0⟩
  by_cases hP : ∃ y c, PP N W y c
  · exact Or.inl hP
  have noP : ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → ∀ y, ¬ ∃ c, PP (fun x => ς * N x) W y c := by
    rintro ς (rfl | rfl) y ⟨c, hc⟩
    · simp only [one_mul] at hc; exact hP ⟨y, c, hc⟩
    · simp only [neg_mul, one_mul] at hc; exact hP ⟨y, -c, hc.neg⟩
  rcases le_total xg xf with hgf | hgf
  · have res : F (x t0) = F (x t1) ∧ ∀ y ∈ Ioo (F xf) (F (x t0)),
        -g (xL y) / f (xL y) = -g (xR y) / f (xR y) := by
      rcases hJ with hJ | hJ
      · refine cmp_lin b1 b2 b3 b4 ht hb hs (fun y hy => G.kRneg hgf hy) ?_ ?_ ?_
        · intro F0 h0 h02 hk F' hF'
          exact G.beyL h0 (hk.trans (G.kRneg hgf ⟨h0.1, h02.le⟩)) hF'
        · intro F0 h0 h02
          exact ⟨G.ctL h.cf h.cg h0, G.ctR h.cf h.cg ⟨h0.1, h02⟩⟩
        · intro F0 h0 h02 hk ς hς hς0 F' hF' F'' hF''
          rcases G.alpha hgf h0 h02 (by rw [hJ]; exact hς0) hk hF' hF'' with h1 | h1
          · exact absurd h1 (noP ς hς _)
          · rwa [hJ, hJ] at h1
      · refine cmp_const b1 b2 b3 b4 ht hb hs (fun y hy => G.kRneg hgf hy) ?_
        intro F0 h0 h02 hk F' hF' F'' hF''
        rcases G.alpha (ς := 1) hgf h0 h02 (by rw [hJ]; norm_num) hk hF' hF'' with h1 | h1
        · exact absurd h1 (noP 1 (Or.inl rfl) _)
        · rw [hJ, hJ] at h1; linarith
    rcases hgf.lt_or_eq with h1 | h1
    · exfalso
      obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h1 h.mf)
      have hy3 := (le_max_left _ _).trans_lt hy1
      have hy4 := (le_max_right _ _).trans_lt hy1
      have hFy : F y ∈ Ioo (F xf) (F (x t0)) :=
        ⟨B.mL ⟨hy4.le, hy2.le⟩ ⟨h.mf.le, le_rfl⟩ hy2, B.mL ⟨le_rfl, h.mf.le⟩ ⟨hy4.le, hy2.le⟩ hy4⟩
      have e1 := res.2 _ hFy
      have e2 := G.kRneg hgf (y := F y) ⟨hFy.1, by rw [← res.1]; exact hFy.2.le⟩
      rw [← e1, B.L2 y ⟨hy4.le, hy2.le⟩] at e2
      have e3 := h.gpos y hy3 (hy2.le.trans h.fM.le)
      have e4 := h.fneg y ((h.xpos _).trans hy4) hy2
      have e5 : 0 < -g y / f y := div_pos_of_neg_of_neg (by linarith) e4
      linarith
    · exact G.center cN cW h1 res.1 res.2
  · have res : F (x t1) = F (x t0) ∧ ∀ y ∈ Ioo (F xf) (F (x t1)),
        -g (xR y) / f (xR y) = -g (xL y) / f (xL y) := by
      rcases hJ with hJ | hJ
      · refine cmp_lin b3 b4 b1 b2 ht.symm hb.symm hs.symm (fun y hy => G.kLneg hgf hy) ?_ ?_ ?_
        · intro F0 h0 h02 hk F' hF'
          exact G.beyR h0 (hk.trans (G.kLneg hgf ⟨h0.1, h02.le⟩)) hF'
        · intro F0 h0 h02
          exact ⟨G.ctR h.cf h.cg h0, G.ctL h.cf h.cg ⟨h0.1, h02⟩⟩
        · intro F0 h0 h02 hk ς hς hς0 F' hF' F'' hF''
          rcases G.beta hgf h0 h02 (by rw [hJ]; exact hς0) hk hF' hF'' with h1 | h1
          · exact absurd h1 (noP ς hς _)
          · rwa [hJ, hJ] at h1
      · refine cmp_const b3 b4 b1 b2 ht.symm hb.symm hs.symm (fun y hy => G.kLneg hgf hy) ?_
        intro F0 h0 h02 hk F' hF' F'' hF''
        rcases G.beta (ς := 1) hgf h0 h02 (by rw [hJ]; norm_num) hk hF' hF'' with h1 | h1
        · exact absurd h1 (noP 1 (Or.inl rfl) _)
        · rw [hJ, hJ] at h1; linarith
    rcases hgf.lt_or_eq with h1 | h1
    · exfalso
      obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min h1 h.fM)
      have hy3 := hy2.trans_le (min_le_left _ _)
      have hy4 := hy2.trans_le (min_le_right _ _)
      have hFy : F y ∈ Ioo (F xf) (F (x t1)) :=
        ⟨B.mR ⟨le_rfl, h.fM.le⟩ ⟨hy1.le, hy4.le⟩ hy1, B.mR ⟨hy1.le, hy4.le⟩ ⟨h.fM.le, le_rfl⟩ hy4⟩
      have e1 := res.2 _ hFy
      have e2 := G.kLneg hgf (y := F y) ⟨hFy.1, by rw [← res.1]; exact hFy.2.le⟩
      rw [← e1, B.R2 y ⟨hy1.le, hy4.le⟩] at e2
      have e3 := h.gneg y (h.mf.le.trans hy1.le) hy3
      have e4 := h.fpos y hy1
      have e5 : 0 < -g y / f y := div_pos (by linarith) e4
      linarith
    · exact G.center cN cW h1.symm res.1.symm (fun y hy => (res.2 y (by rw [res.1]; exact hy)).symm)

-- part 9
/-- a linear homogeneous equation: a zero forces the zero solution -/
lemma lin_zero {l h : ℝ → ℝ} (hh : Continuous h) (hl : ∀ t, HasDerivAt l (l t * h t) t) {a : ℝ}
    (ha : l a = 0) : ∀ t, l t = 0 := by
  let Hh : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, h s
  have dH : ∀ t, HasDerivAt Hh (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  have d : ∀ t, HasDerivAt (fun t => l t * Real.exp (-Hh t)) 0 t := by
    intro t
    refine HasDerivAt.congr_deriv ((hl t).mul (dH t).neg.exp) ?_
    simp only [Pi.neg_apply]
    ring
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv)
  intro t
  have h1 : l t * Real.exp (-Hh t) = l a * Real.exp (-Hh a) := c t a
  rw [ha, zero_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne'

/-- upward crossing, starting on or below the zero level -/
lemma crossA {l p h : ℝ → ℝ} {κ a b : ℝ} (hab : a < b) (hh : Continuous h)
    (hl : ∀ t, HasDerivAt l (κ * p t + l t * h t) t) (ha : l a ≤ 0) (hb : 0 < l b)
    (hp : ∀ t ∈ Ico a b, 0 < p t) : 0 < κ := by
  have cl : Continuous l := continuous_iff_continuousAt.2 fun t => (hl t).continuousAt
  let Z : Set ℝ := {t | l t ≤ 0} ∩ Icc a b
  have hZc : IsCompact Z := isCompact_Icc.inter_left (isClosed_le cl continuous_const)
  have hZn : Z.Nonempty := ⟨a, ha, le_rfl, hab.le⟩
  have hs := hZc.sSup_mem hZn
  set s := sSup Z with hsd
  have hs1 : l s ≤ 0 := hs.1
  have hsb : s < b := lt_of_le_of_ne hs.2.2 (by intro h; rw [h] at hs1; linarith)
  have haft : ∀ t ∈ Ioc s b, 0 < l t := by
    intro t ht
    by_contra hc
    have : t ≤ s := le_csSup hZc.bddAbove ⟨not_lt.1 hc, hs.2.1.trans ht.1.le, ht.2⟩
    linarith [ht.1]
  have hs0 : l s = 0 := by
    apply le_antisymm hs1
    have hcl : s ∈ closure (Ioo s b) := by rw [closure_Ioo hsb.ne]; exact left_mem_Icc.2 hsb.le
    exact closure_minimal (fun t ht => (haft t ⟨ht.1, ht.2.le⟩).le) (isClosed_le continuous_const cl) hcl
  have hd := hl s
  rw [hs0, zero_mul, add_zero] at hd
  have hps := hp s ⟨hs.2.1, hsb⟩
  have h0 : 0 ≤ κ * p s := by
    by_contra hc
    obtain ⟨η, hη, h1⟩ := neg_after hd hs0 (not_le.1 hc)
    have hm : 0 < min η (b - s) := lt_min hη (by linarith)
    have hm1 := min_le_left η (b - s)
    have hm2 := min_le_right η (b - s)
    have h2 := h1 (s + min η (b - s) / 2) ⟨by linarith, by linarith⟩
    have h3 := haft (s + min η (b - s) / 2) ⟨by linarith, by linarith⟩
    linarith
  have h1 : 0 ≤ κ := le_of_mul_le_mul_right (by rw [zero_mul]; exact h0) hps
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    have := lin_zero hh (fun t => HasDerivAt.congr_deriv (hl t) (by rw [← h]; ring)) hs0 b
    linarith

/-- upward crossing, ending on or above the zero level -/
lemma crossB {l p h : ℝ → ℝ} {κ a b : ℝ} (hab : a < b) (hh : Continuous h)
    (hl : ∀ t, HasDerivAt l (κ * p t + l t * h t) t) (ha : l a < 0) (hb : 0 ≤ l b)
    (hp : ∀ t ∈ Ioc a b, 0 < p t) : 0 < κ := by
  have := crossA (l := fun t => -l (-t)) (p := fun t => p (-t)) (h := fun t => -h (-t)) (κ := κ)
    (a := -b) (b := -a) (by linarith) (hh.comp continuous_neg).neg (fun t => by
      refine HasDerivAt.congr_deriv ((hl (-t)).comp t (hasDerivAt_neg t)).neg ?_
      ring) (by simp only [neg_neg]; linarith) (by simp only [neg_neg]; linarith)
    (fun t ht => hp (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  exact this

/-- two equilibria on a chord -/
theorem chord {x1 u1 l1 h1 θ1 x2 u2 l2 h2 θ2 : ℝ → ℝ} {κ qq r1 r3 a0 a1 aT b0 b1 bT : ℝ}
    (hr : r1 < r3) (cx1 : Continuous x1) (cx2 : Continuous x2) (ch1 : Continuous h1) (ch2 : Continuous h2)
    (e1 : ∀ t, u1 t = θ1 t * l1 t + qq * ((x1 t - r1) * (x1 t - r3)))
    (e2 : ∀ t, u2 t = θ2 t * l2 t + qq * ((x2 t - r1) * (x2 t - r3)))
    (p1 : ∀ t, 0 < θ1 t) (p2 : ∀ t, 0 < θ2 t)
    (d1 : ∀ t, HasDerivAt l1 (κ * ((x1 t - r1) * (x1 t - r3)) + l1 t * h1 t) t)
    (d2 : ∀ t, HasDerivAt l2 (κ * ((x2 t - r1) * (x2 t - r3)) + l2 t * h2 t) t)
    (a01 : a0 < a1) (a1T : a1 < aT) (b01 : b0 < b1) (b1T : b1 < bT)
    (m1 : StrictMonoOn x1 (Icc a0 a1)) (n1 : StrictAntiOn x1 (Icc a1 aT))
    (m2 : StrictMonoOn x2 (Icc b0 b1)) (n2 : StrictAntiOn x2 (Icc b1 bT))
    (u10 : u1 a0 = 0) (u1T : u1 aT = 0) (u21 : u2 b1 = 0)
    (up1 : ∀ t ∈ Ioo a0 a1, 0 < u1 t) (un1 : ∀ t ∈ Ioo a1 aT, u1 t < 0)
    (up2 : ∀ t ∈ Ioo b0 b1, 0 < u2 t) (un2 : ∀ t ∈ Ioo b1 bT, u2 t < 0)
    (hper : x1 aT = x1 a0) (hper2 : x2 bT = x2 b0)
    (r1m : x1 a0 < r1) (r1M : r1 < x1 a1) (r3m : x2 b0 < r3) (r3M : r3 < x2 b1) : False := by
  have dn : ∀ t, HasDerivAt (fun t => - l2 t) ((-κ) * ((x2 t - r1) * (x2 t - r3)) + (- l2 t) * h2 t) t :=
    fun t => HasDerivAt.congr_deriv (d2 t).neg (by ring)
  have sgn : ∀ {θ l : ℝ}, 0 < θ → 0 < θ * l → 0 < l := fun h h' => (mul_pos_iff_of_pos_left h).1 h'
  have sgn' : ∀ {θ l : ℝ}, 0 < θ → θ * l ≤ 0 → l ≤ 0 := fun h h' => by
    by_contra hc; have := mul_pos h (not_le.1 hc); linarith
  rcases le_total 0 qq with hq | hq
  · obtain ⟨s, hs, xs⟩ := intermediate_value_Icc a01.le cx1.continuousOn ⟨r1m.le, r1M.le⟩
    obtain ⟨r, hr', xr⟩ := intermediate_value_Icc b01.le cx2.continuousOn ⟨r3m.le, r3M.le⟩
    have s0 : a0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
    have s1 : s < a1 := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
    have r0 : b0 < r := lt_of_le_of_ne hr'.1 (by rintro rfl; linarith)
    have r1' : r < b1 := lt_of_le_of_ne hr'.2 (by rintro rfl; linarith)
    have k1 : 0 < κ := by
      refine crossA (a := a0) (b := s) s0 ch1 d1 ?_ ?_ ?_
      · have := e1 a0
        rw [u10] at this
        have h3 : 0 ≤ qq * ((x1 a0 - r1) * (x1 a0 - r3)) :=
          mul_nonneg hq (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le
        exact sgn' (p1 a0) (by linarith)
      · have := e1 s
        rw [xs, sub_self, zero_mul, mul_zero, add_zero] at this
        exact sgn (p1 s) (by rw [← this]; exact up1 s ⟨s0, s1⟩)
      · intro t ht
        have : x1 t < r1 := by rw [← xs]; exact m1 ⟨ht.1, ht.2.le.trans s1.le⟩ hs ht.2
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have k2 : 0 < -κ := by
      refine crossB (a := r) (b := b1) r1' ch2 dn ?_ ?_ ?_
      · have := e2 r
        rw [xr, sub_self, mul_zero, mul_zero, add_zero] at this
        have := sgn (p2 r) (by rw [← this]; exact up2 r ⟨r0, r1'⟩)
        linarith
      · have := e2 b1
        rw [u21] at this
        have h3 : 0 ≤ qq * ((x2 b1 - r1) * (x2 b1 - r3)) :=
          mul_nonneg hq (mul_pos (by linarith) (by linarith)).le
        have := sgn' (p2 b1) (by linarith : θ2 b1 * l2 b1 ≤ 0)
        linarith
      · intro t ht
        have : r3 < x2 t := by rw [← xr]; exact m2 hr' ⟨r0.le.trans ht.1.le, ht.2⟩ ht.1
        exact mul_pos (by linarith) (by linarith)
    linarith
  · obtain ⟨s, hs, xs⟩ := intermediate_value_Icc' a1T.le cx1.continuousOn (show r1 ∈ Icc (x1 aT) (x1 a1) from ⟨by linarith, r1M.le⟩)
    obtain ⟨r, hr', xr⟩ := intermediate_value_Icc' b1T.le cx2.continuousOn (show r3 ∈ Icc (x2 bT) (x2 b1) from ⟨by linarith, r3M.le⟩)
    have s0 : a1 < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
    have s1 : s < aT := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
    have r0 : b1 < r := lt_of_le_of_ne hr'.1 (by rintro rfl; linarith)
    have r1' : r < bT := lt_of_le_of_ne hr'.2 (by rintro rfl; linarith)
    have k1 : 0 < κ := by
      refine crossB (a := s) (b := aT) s1 ch1 d1 ?_ ?_ ?_
      · have := e1 s
        rw [xs, sub_self, zero_mul, mul_zero, add_zero] at this
        have h4 := sgn (θ := θ1 s) (l := - l1 s) (p1 s) (by linarith [un1 s ⟨s0, s1⟩])
        linarith
      · have := e1 aT
        rw [u1T] at this
        have h3 : qq * ((x1 aT - r1) * (x1 aT - r3)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hq (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le
        have := sgn' (l := - l1 aT) (p1 aT) (by linarith)
        linarith
      · intro t ht
        have : x1 t < r1 := by rw [← xs]; exact n1 hs ⟨s0.le.trans ht.1.le, ht.2⟩ ht.1
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have k2 : 0 < -κ := by
      refine crossA (a := b1) (b := r) r0 ch2 dn ?_ ?_ ?_
      · have := e2 b1
        rw [u21] at this
        have h3 : qq * ((x2 b1 - r1) * (x2 b1 - r3)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hq (mul_pos (by linarith) (by linarith)).le
        have := sgn' (l := - l2 b1) (p2 b1) (by linarith)
        exact this
      · have := e2 r
        rw [xr, sub_self, mul_zero, mul_zero, add_zero] at this
        exact sgn (θ := θ2 r) (l := - l2 r) (p2 r) (by linarith [un2 r ⟨r0, r1'⟩])
      · intro t ht
        have : r3 < x2 t := by rw [← xr]; exact n2 ⟨ht.1, ht.2.le.trans r1'.le⟩ hr' ht.2
        exact mul_pos (by linarith) (by linarith)
    linarith

-- part 10
def Enc (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

def Att (V : ℝ × ℝ → ℝ × ℝ) (C side : Set (ℝ × ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ side, Metric.infDist x C < δ →
      ∃ solution : ℝ → ℝ × ℝ, solution 0 = x ∧
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt solution (V (solution t)) (Ici 0) t ∧
          Metric.infDist (solution t) C < ε) ∧
        Tendsto (fun t => Metric.infDist (solution t) C) atTop (𝓝 0)

def SemiOf (V : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  (Att V C (Enc C) ∧ Att (fun x => -V x) C (C ∪ Enc C)ᶜ) ∨
    (Att V C (C ∪ Enc C)ᶜ ∧ Att (fun x => -V x) C (Enc C))

noncomputable def fld (c d : Fin 6 → ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (qf c p.1 p.2, qf d p.1 p.2)

def crv (x y : ℝ → ℝ) : Set (ℝ × ℝ) := range fun t => (x t, y t)

/-- a semistable cycle in components -/
structure SC (c d : Fin 6 → ℝ) (x y : ℝ → ℝ) (T : ℝ) : Prop where
  cyc : Cyc c d x y T
  sm : SemiOf (fld c d) (crv x y)

structure Arcs (x u : ℝ → ℝ) (T t0 t1 : ℝ) : Prop where
  h01 : t0 < t1
  h1T : t1 < t0 + T
  u0 : u t0 = 0
  u1 : u t1 = 0
  up : ∀ t ∈ Ioo t0 t1, 0 < u t
  un : ∀ t ∈ Ioo t1 (t0 + T), u t < 0
  hx : ∀ t, HasDerivAt x (u t) t
  px : ∀ t, x (t + T) = x t
  pu : ∀ t, u (t + T) = u t

lemma Arcs.m1 {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) : StrictMonoOn x (Icc t0 t1) :=
  strictMonoOn_of_hasDeriv h.hx h.up

lemma Arcs.m2 {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) : StrictAntiOn x (Icc t1 (t0 + T)) := by
  have := strictMonoOn_of_hasDeriv (x := fun t => - x t) (u := fun t => - u t) (fun t => (h.hx t).neg)
    (fun t ht => by have := h.un t ht; linarith : ∀ t ∈ Ioo t1 (t0 + T), 0 < - u t)
  intro a ha b hb hab
  have := this ha hb hab
  simp only at this
  linarith

lemma Arcs.xT {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) : x (t0 + T) = x t0 := h.px t0

lemma Arcs.uT {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) : u (t0 + T) = 0 := by rw [h.pu, h.u0]

lemma Arcs.mM {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) : x t0 < x t1 :=
  h.m1 (left_mem_Icc.2 h.h01.le) (right_mem_Icc.2 h.h01.le) h.h01

lemma Arcs.red {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) (t : ℝ) :
    ∃ s ∈ Icc t0 (t0 + T), ∃ n : ℤ, t = s + n * T := by
  have hT : 0 < T := by linarith [h.h01, h.h1T]
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hT t t0
  refine ⟨t + n • T, ⟨hn.1, hn.2.le⟩, -n, ?_⟩
  push_cast [zsmul_eq_mul]; ring

lemma per_int {f : ℝ → ℝ} {T : ℝ} (hf : ∀ t, f (t + T) = f t) (s : ℝ) (n : ℤ) : f (s + n * T) = f s := by
  have h : Function.Periodic f T := hf
  have := h.int_mul n s
  exact this

lemma Arcs.rng {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) (t : ℝ) : x t ∈ Icc (x t0) (x t1) := by
  obtain ⟨s, hs, n, rfl⟩ := h.red t
  rw [per_int h.px]
  rcases le_total s t1 with h1 | h1
  · exact ⟨h.m1.monotoneOn (left_mem_Icc.2 h.h01.le) ⟨hs.1, h1⟩ hs.1,
      h.m1.monotoneOn ⟨hs.1, h1⟩ (right_mem_Icc.2 h.h01.le) h1⟩
  · refine ⟨?_, h.m2.antitoneOn (left_mem_Icc.2 h.h1T.le) ⟨h1, hs.2⟩ h1⟩
    rw [← h.xT]
    exact h.m2.antitoneOn ⟨h1, hs.2⟩ (right_mem_Icc.2 h.h1T.le) hs.2

lemma Cyc.arcs {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T : ℝ} (h : Cyc c d x y T) (c5 : c 5 = 0)
    (hβ : ∀ t, 0 < c 2 + c 4 * x t) :
    ∃ t0 t1, Arcs x (fun t => qf c (x t) (y t)) T t0 t1 ∧ 0 < qf d (x t0) (y t0) ∧
      qf d (x t1) (y t1) < 0 := by
  have hu := fun t => qf_along c (h.dx t) (h.dy t)
  have hqy : ∀ t, qy c (x t) (y t) = c 2 + c 4 * x t := fun t => by unfold qy; rw [c5]; ring
  have key : ∀ t, qf c (x t) (y t) = 0 → qf d (x t) (y t) ≠ 0 := fun t h1 h2 => h.ne t ⟨h1, h2⟩
  obtain ⟨t0, t1, h01, h1T, u0, u1, up, un⟩ := arc h.hT h.dx hu (fun t ht => by
      rw [ht, mul_zero, zero_add, hqy]
      exact mul_ne_zero (hβ t).ne' (key t ht)) h.px (fun t => by rw [h.px, h.py]) (by
      intro s t h1 h2 h3 h4
      refine h.inj s t h1 h2 h3 ?_
      have h5 : (c 2 + c 4 * x t) * (y s - y t) = 0 := by
        unfold qf at h4
        rw [h3, c5] at h4
        linear_combination h4
      have := (mul_eq_zero.1 h5).resolve_left (hβ t).ne'
      linarith)
  have A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1 :=
    ⟨h01, h1T, u0, u1, up, un, h.dx, h.px, fun t => by rw [h.px, h.py]⟩
  refine ⟨t0, t1, A, ?_, ?_⟩
  · have h1 := deriv_nonneg_of_pos_before (u := fun t => - qf c (x t) (y t)) (t0 := t1 - T) (t1 := t0)
      (by linarith) (hu t0).neg (by simp [u0]) (fun t ht => by
        have h2 := un (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [h.px, h.py] at h2; linarith)
    rw [u0, mul_zero, zero_add, hqy] at h1
    refine lt_of_le_of_ne ?_ (key t0 u0).symm
    by_contra h2
    have := mul_neg_of_pos_of_neg (hβ t0) (not_le.1 h2)
    linarith
  · have h1 := deriv_nonneg_of_pos_before h01 (hu t1) u1 up
    rw [u1, mul_zero, zero_add, hqy] at h1
    refine lt_of_le_of_ne ?_ (key t1 u1)
    by_contra h2
    have := mul_pos (hβ t1) (not_le.1 h2)
    linarith

/-- the point of the zero isocline over an interior abscissa is enclosed -/
theorem enclosed {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ} (h : Cyc c d x y T) (c5 : c 5 = 0)
    (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1) {x0 y0 : ℝ} (hx0 : x0 ∈ Ioo (x t0) (x t1))
    (hβ : 0 < c 2 + c 4 * x0) (h0 : qf c x0 y0 = 0) : (x0, y0) ∈ Enc (crv x y) := by
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (h.dx t).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.2 fun t => (h.dy t).continuousAt
  obtain ⟨r1, r1c, r1a, r1b⟩ := exists_inv A.h01.le cx.continuousOn A.m1
  obtain ⟨q, qc, qa, qb⟩ := exists_inv (L := fun t => - x t) A.h1T.le cx.neg.continuousOn
    (fun a ha b hb hab => neg_lt_neg (A.m2 ha hb hab))
  simp only [A.xT] at qc qa
  let cl : ℝ → ℝ := fun z => max (x t0) (min z (x t1))
  have clc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have clm : ∀ z, cl z ∈ Icc (x t0) (x t1) := fun z =>
    ⟨le_max_left _ _, max_le A.mM.le (min_le_right _ _)⟩
  have cle : ∀ z ∈ Icc (x t0) (x t1), cl z = z := fun z hz => by
    simp only [cl]; rw [min_eq_left hz.2, max_eq_right hz.1]
  let yt : ℝ → ℝ := fun z => y (r1 (cl z))
  let yb : ℝ → ℝ := fun z => y (q (- cl z))
  have ytc : Continuous yt := cy.comp (r1c.comp_continuous clc clm)
  have ybc : Continuous yb := cy.comp (qc.comp_continuous clc.neg
    (fun z => ⟨neg_le_neg (clm z).2, neg_le_neg (clm z).1⟩))
  have onT : ∀ z ∈ Icc (x t0) (x t1), (z, yt z) ∈ crv x y := fun z hz => by
    refine ⟨r1 z, ?_⟩
    simp only [yt, cle z hz, (r1a z hz).2]
  have onB : ∀ z ∈ Icc (x t0) (x t1), (z, yb z) ∈ crv x y := fun z hz => by
    refine ⟨q (-z), ?_⟩
    have := (qa (-z) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩).2
    simp only [yb, cle z hz]
    rw [neg_injective this]
  have hm : x t0 ∈ Icc (x t0) (x t1) := left_mem_Icc.2 A.mM.le
  have hM : x t1 ∈ Icc (x t0) (x t1) := right_mem_Icc.2 A.mM.le
  have em : yt (x t0) = yb (x t0) := by
    simp only [yt, yb, cle _ hm]
    rw [r1b t0 (left_mem_Icc.2 A.h01.le)]
    have := qb (t0 + T) (right_mem_Icc.2 A.h1T.le)
    rw [A.xT] at this
    rw [this, h.py]
  have eM : yt (x t1) = yb (x t1) := by
    simp only [yt, yb, cle _ hM]
    rw [r1b t1 (right_mem_Icc.2 A.h01.le), qb t1 (left_mem_Icc.2 A.h1T.le)]
  let Ω : Set (ℝ × ℝ) := {p | x t0 < p.1 ∧ p.1 < x t1 ∧ yb p.1 < p.2 ∧ p.2 < yt p.1}
  have Ωo : IsOpen Ω := by
    refine (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (ybc.comp continuous_fst) continuous_snd).inter (isOpen_lt continuous_snd (ytc.comp continuous_fst))))
  let K : Set (ℝ × ℝ) := {p | x t0 ≤ p.1 ∧ p.1 ≤ x t1 ∧ yb p.1 ≤ p.2 ∧ p.2 ≤ yt p.1}
  have Kc : IsClosed K := by
    refine (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (ybc.comp continuous_fst) continuous_snd).inter (isClosed_le continuous_snd (ytc.comp continuous_fst))))
  have ΩK : closure Ω ⊆ K := closure_minimal (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) Kc
  have Kin : ∀ p ∈ K, p ∉ crv x y → p ∈ Ω := by
    rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩ hn
    simp only at h1 h2 h3 h4
    have ha : a ∈ Icc (x t0) (x t1) := ⟨h1, h2⟩
    have n1 : b ≠ yt a := by rintro rfl; exact hn (onT a ha)
    have n2 : b ≠ yb a := by rintro rfl; exact hn (onB a ha)
    refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, lt_of_le_of_ne h3 n2.symm, lt_of_le_of_ne h4 n1⟩
    · rintro rfl; rw [em] at h4; exact n2 (le_antisymm h4 h3)
    · rintro rfl; rw [eM] at h4; exact n2 (le_antisymm h4 h3)
  have hxI : x0 ∈ Icc (x t0) (x t1) := ⟨hx0.1.le, hx0.2.le⟩
  have ord : ∀ y1, qf c x0 y1 = (c 2 + c 4 * x0) * (y1 - y0) := by
    intro y1
    unfold qf at h0 ⊢
    rw [c5] at h0 ⊢
    linear_combination h0
  have pΩ : (x0, y0) ∈ Ω := by
    refine ⟨hx0.1, hx0.2, ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := qa (-x0) ⟨neg_le_neg hxI.2, neg_le_neg hxI.1⟩
      have a2 := neg_injective a2
      have b1 : t1 < q (-x0) := lt_of_le_of_ne a1.1 (by intro e; rw [← e] at a2; linarith [hx0.2])
      have b2 : q (-x0) < t0 + T := lt_of_le_of_ne a1.2 (by
        intro e; rw [e, A.xT] at a2; linarith [hx0.1])
      have b3 := A.un _ ⟨b1, b2⟩
      simp only [a2, ord] at b3
      simp only [yb, cle x0 hxI]
      by_contra hc
      have := mul_nonneg hβ.le (sub_nonneg.2 (not_lt.1 hc))
      linarith
    · obtain ⟨a1, a2⟩ := r1a x0 hxI
      have b1 : t0 < r1 x0 := lt_of_le_of_ne a1.1 (by intro e; rw [← e] at a2; linarith [hx0.1])
      have b2 : r1 x0 < t1 := lt_of_le_of_ne a1.2 (by intro e; rw [e] at a2; linarith [hx0.2])
      have b3 := A.up _ ⟨b1, b2⟩
      simp only [a2, ord] at b3
      simp only [yt, cle x0 hxI]
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos hβ.le (sub_nonpos.2 (not_lt.1 hc))
      linarith
  have pC : (x0, y0) ∉ crv x y := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, n, rfl⟩ := A.red t
    simp only [per_int h.px, per_int h.py, Prod.mk.injEq] at ht
    rw [← ht.1, ← ht.2] at h0
    rcases hs.1.lt_or_eq with e1 | e1
    · rcases lt_trichotomy s t1 with e2 | e2 | e2
      · exact absurd h0 (A.up s ⟨e1, e2⟩).ne'
      · rw [e2] at ht; linarith [hx0.2, ht.1]
      · rcases hs.2.lt_or_eq with e3 | e3
        · exact absurd h0 (A.un s ⟨e2, e3⟩).ne
        · rw [e3, A.xT] at ht; linarith [hx0.1, ht.1]
    · rw [← e1] at ht; linarith [hx0.1, ht.1]
  refine ⟨pC, ?_⟩
  have sub : connectedComponentIn (crv x y)ᶜ (x0, y0) ⊆ Ω := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset Ωo
    · exact ⟨_, mem_connectedComponentIn pC, pΩ⟩
    · rintro p ⟨p1, p2⟩
      exact Kin p (ΩK p1) (connectedComponentIn_subset _ _ p2)
  obtain ⟨k, -, hk⟩ := per_bound h.hT cy h.py
  refine Bornology.IsBounded.subset (Metric.isBounded_Icc (x t0, -k) (x t1, k)) (sub.trans ?_)
  rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  refine ⟨⟨h1.le, ?_⟩, ⟨h2.le, ?_⟩⟩
  · have := (abs_le.1 (hk (q (- cl a)))).1
    simp only [yb] at h3 ⊢; linarith
  · have := (abs_le.1 (hk (r1 (cl a)))).2
    simp only [yt] at h4 ⊢; linarith

-- part 11
lemma qf_neg (c : Fin 6 → ℝ) (x y : ℝ) : qf (-c) x y = - qf c x y := by
  unfold qf; simp only [Pi.neg_apply]; ring
lemma qx_neg (c : Fin 6 → ℝ) (x y : ℝ) : qx (-c) x y = - qx c x y := by
  unfold qx; simp only [Pi.neg_apply]; ring
lemma qy_neg (c : Fin 6 → ℝ) (x y : ℝ) : qy (-c) x y = - qy c x y := by
  unfold qy; simp only [Pi.neg_apply]; ring

lemma fld_neg (c d : Fin 6 → ℝ) : (fun x => - fld c d x) = fld (-c) (-d) := by
  funext p
  simp only [fld, qf_neg, Prod.neg_mk]

lemma Cyc.cx {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T : ℝ} (h : Cyc c d x y T) : Continuous x :=
  continuous_iff_continuousAt.2 fun t => (h.dx t).continuousAt
lemma Cyc.cy {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T : ℝ} (h : Cyc c d x y T) : Continuous y :=
  continuous_iff_continuousAt.2 fun t => (h.dy t).continuousAt

lemma Cyc.rev {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T : ℝ} (h : Cyc c d x y T) :
    Cyc (-c) (-d) (fun t => x (-t)) (fun t => y (-t)) T where
  hT := h.hT
  dx t := HasDerivAt.congr_deriv ((h.dx (-t)).comp t (hasDerivAt_neg t)) (by rw [qf_neg]; ring)
  dy t := HasDerivAt.congr_deriv ((h.dy (-t)).comp t (hasDerivAt_neg t)) (by rw [qf_neg]; ring)
  ne t := by
    rw [qf_neg, qf_neg, neg_eq_zero, neg_eq_zero]; exact h.ne (-t)
  px t := by have := h.px (-(t + T)); rw [← this]; congr 1; ring
  py t := by have := h.py (-(t + T)); rw [← this]; congr 1; ring
  inj s t h1 h2 h3 h4 := h.inj (-t) (-s) (by linarith) (by linarith) h3.symm h4.symm

lemma crv_rev (x y : ℝ → ℝ) : crv (fun t => x (-t)) (fun t => y (-t)) = crv x y := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨-t, by simp⟩

structure SolNear (c d : Fin 6 → ℝ) (x y : ℝ → ℝ) (ε : ℝ) (φ1 φ2 : ℝ → ℝ) : Prop where
  d1 : ∀ t, 0 ≤ t → HasDerivWithinAt φ1 (qf c (φ1 t) (φ2 t)) (Ici 0) t
  d2 : ∀ t, 0 ≤ t → HasDerivWithinAt φ2 (qf d (φ1 t) (φ2 t)) (Ici 0) t
  nr : ∀ t, 0 ≤ t → ∃ s, |φ1 t - x s| < ε ∧ |φ2 t - y s| < ε
  cv : ∀ ε' > 0, ∃ t, 0 ≤ t ∧ ∃ s, |φ1 t - x s| < ε' ∧ |φ2 t - y s| < ε'

lemma infDist_crv {x y : ℝ → ℝ} {p : ℝ × ℝ} {ε : ℝ} (h : Metric.infDist p (crv x y) < ε) :
    ∃ s, |p.1 - x s| < ε ∧ |p.2 - y s| < ε := by
  obtain ⟨q, ⟨s, rfl⟩, hq⟩ := (Metric.infDist_lt_iff (range_nonempty _)).1 h
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
  exact ⟨s, hq⟩

lemma infDist_crv' {x y : ℝ → ℝ} {p : ℝ × ℝ} {ε s : ℝ} (h1 : |p.1 - x s| < ε) (h2 : |p.2 - y s| < ε) :
    Metric.infDist p (crv x y) < ε := by
  refine (Metric.infDist_lt_iff (range_nonempty _)).2 ⟨_, ⟨s, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨h1, h2⟩

lemma Att.sol {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {side : Set (ℝ × ℝ)} (h : Att (fld c d) (crv x y) side) :
    ∀ ε > 0, ∃ δ > 0, ∀ q ∈ side, Metric.infDist q (crv x y) < δ →
      ∃ φ1 φ2, φ1 0 = q.1 ∧ φ2 0 = q.2 ∧ SolNear c d x y ε φ1 φ2 := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  refine ⟨δ, hδ, fun q hq hd => ?_⟩
  obtain ⟨φ, h0, h2, h3⟩ := h1 q hq hd
  refine ⟨fun t => (φ t).1, fun t => (φ t).2, by simp only [h0], by simp only [h0], ?_, ?_, ?_, ?_⟩
  · intro t ht
    have := (h2 t ht).1.hasFDerivWithinAt.fst.hasDerivWithinAt
    simpa [fld] using this
  · intro t ht
    have := (h2 t ht).1.hasFDerivWithinAt.snd.hasDerivWithinAt
    simpa [fld] using this
  · intro t ht
    exact infDist_crv (h2 t ht).2
  · intro ε' hε'
    obtain ⟨t, h4, h5⟩ := ((h3.eventually (gt_mem_nhds hε')).and (eventually_ge_atTop 0)).exists
    exact ⟨t, h5, infDist_crv h4⟩

/-- there are outer points close to the curve -/
lemma outer_pt {x y : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (cx : Continuous x) (px : ∀ t, x (t + T) = x t) :
    ∀ δ > 0, ∃ q ∈ (crv x y ∪ Enc (crv x y))ᶜ, Metric.infDist q (crv x y) < δ := by
  intro δ hδ
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) cx.continuousOn
  have hper : Function.Periodic x T := px
  have hmax : ∀ t, x t ≤ x s := by
    intro t
    obtain ⟨z, hz, hxz⟩ := hper.exists_mem_Ico₀ hT t
    rw [hxz]
    exact hs ⟨hz.1, hz.2.le⟩
  let H : Set (ℝ × ℝ) := {p | x s < p.1}
  have Hc : Convex ℝ H := by
    have : H = (LinearMap.fst ℝ ℝ ℝ) ⁻¹' (Ioi (x s)) := rfl
    rw [this]; exact (convex_Ioi _).linear_preimage _
  have HC : H ⊆ (crv x y)ᶜ := by
    rintro p hp ⟨t, rfl⟩
    exact absurd (hmax t) (not_le.2 hp)
  have qH : (x s + δ / 2, y s) ∈ H := by change x s < x s + δ / 2; linarith
  refine ⟨(x s + δ / 2, y s), ?_, ?_⟩
  · rintro (h1 | h1)
    · exact HC qH h1
    · have h2 := h1.2.subset (Hc.isPreconnected.subset_connectedComponentIn qH HC)
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h2
      have h3 := hR (x s + |x s| + |R| + 1 + |x s|, 0) (by
        change x s < _
        have := abs_nonneg (x s); have := abs_nonneg R; simp only; linarith)
      have h4 := (norm_fst_le (x s + |x s| + |R| + 1 + |x s|, (0:ℝ))).trans h3
      simp only [Real.norm_eq_abs] at h4
      have h5 := (le_abs_self _).trans h4
      have := neg_abs_le (x s); have := abs_nonneg (x s); have := le_abs_self R
      linarith
  · refine infDist_crv' (s := s) ?_ ?_
    · simp only [add_sub_cancel_left]; rw [abs_of_pos (by linarith)]; linarith
    · simp only [sub_self, abs_zero]; exact hδ

/-- there are enclosed points close to the curve, on the zero isocline near the left end -/
lemma inner_pt {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ} (h : Cyc c d x y T) (c5 : c 5 = 0)
    (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1) (hβ : ∀ t, 0 < c 2 + c 4 * x t) :
    ∀ δ > 0, ∃ η > 0, ∀ z ∈ Ioo (x t0) (x t0 + η), z < x t1 ∧
      (z, -(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z)) ∈ Enc (crv x y) ∧
      Metric.infDist (z, -(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z)) (crv x y) < δ := by
  intro δ hδ
  have hb0 := hβ t0
  have e0 : -(c 0 + c 1 * x t0 + c 3 * x t0 ^ 2) / (c 2 + c 4 * x t0) = y t0 := by
    have := A.u0
    unfold qf at this
    rw [c5] at this
    rw [div_eq_iff hb0.ne']; linear_combination - this
  have ct : ContinuousAt (fun z => -(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z)) (x t0) := by
    exact ContinuousAt.div (f := fun z => -(c 0 + c 1 * z + c 3 * z ^ 2)) (g := fun z => c 2 + c 4 * z)
      (by fun_prop) (by fun_prop) hb0.ne'
  have cb : ContinuousAt (fun z => c 2 + c 4 * z) (x t0) := by fun_prop
  have e1 : ∀ᶠ z in 𝓝 (x t0), 0 < c 2 + c 4 * z := cb.eventually (lt_mem_nhds hb0)
  have e2 := Metric.continuousAt_iff.1 ct δ hδ
  obtain ⟨η1, hη1, f1⟩ := e2
  obtain ⟨η2, hη2, f2⟩ := Metric.eventually_nhds_iff.1 e1
  have hmM := A.mM
  refine ⟨min (min η1 δ) (min η2 (x t1 - x t0)),
    lt_min (lt_min hη1 hδ) (lt_min hη2 (by linarith)), fun z hz => ?_⟩
  have g1 : z - x t0 < η1 := by
    have := hz.2; have := (min_le_left (min η1 δ) (min η2 (x t1 - x t0))).trans (min_le_left _ _); linarith
  have g2 : z - x t0 < δ := by
    have := hz.2; have := (min_le_left (min η1 δ) (min η2 (x t1 - x t0))).trans (min_le_right _ _); linarith
  have g3 : z - x t0 < η2 := by
    have := hz.2; have := (min_le_right (min η1 δ) (min η2 (x t1 - x t0))).trans (min_le_left _ _); linarith
  have g4 : z < x t1 := by
    have := hz.2; have := (min_le_right (min η1 δ) (min η2 (x t1 - x t0))).trans (min_le_right _ _); linarith
  have g0 : 0 < z - x t0 := by linarith [hz.1]
  have hbz : 0 < c 2 + c 4 * z := f2 (by rw [Real.dist_eq, abs_of_pos g0]; exact g3)
  refine ⟨g4, enclosed h c5 A ⟨hz.1, g4⟩ hbz ?_, infDist_crv' (s := t0) ?_ ?_⟩
  · have e5 : (c 2 + c 4 * z) * (-(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z)) =
        -(c 0 + c 1 * z + c 3 * z ^ 2) := mul_div_cancel₀ _ hbz.ne'
    unfold qf; rw [c5]; linear_combination e5
  · simp only; rw [abs_of_pos g0]; exact g2
  · have := f1 (x := z) (by rw [Real.dist_eq, abs_of_pos g0]; exact g1)
    rw [e0, Real.dist_eq] at this
    exact this

/-- one sided attraction gives nontrivial solutions for both time directions -/
lemma SC.both {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ} (h : SC c d x y T) (c5 : c 5 = 0)
    (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1) (hβ : ∀ t, 0 < c 2 + c 4 * x t) :
    ∀ ε > 0, (∃ φ1 φ2, (φ1 0, φ2 0) ∉ crv x y ∧ SolNear c d x y ε φ1 φ2) ∧
      ∃ φ1 φ2, (φ1 0, φ2 0) ∉ crv x y ∧ SolNear (-c) (-d) x y ε φ1 φ2 := by
  intro ε hε
  have inn : ∀ {c' d'}, Att (fld c' d') (crv x y) (Enc (crv x y)) →
      ∃ φ1 φ2, (φ1 0, φ2 0) ∉ crv x y ∧ SolNear c' d' x y ε φ1 φ2 := by
    intro c' d' ha
    obtain ⟨δ, hδ, h1⟩ := ha.sol ε hε
    obtain ⟨η, hη, h2⟩ := inner_pt h.cyc c5 A hβ δ hδ
    obtain ⟨-, h3, h4⟩ := h2 (x t0 + η / 2) ⟨by linarith, by linarith⟩
    obtain ⟨φ1, φ2, e1, e2, h5⟩ := h1 _ h3 h4
    exact ⟨φ1, φ2, by rw [e1, e2]; exact h3.1, h5⟩
  have out : ∀ {c' d'}, Att (fld c' d') (crv x y) (crv x y ∪ Enc (crv x y))ᶜ →
      ∃ φ1 φ2, (φ1 0, φ2 0) ∉ crv x y ∧ SolNear c' d' x y ε φ1 φ2 := by
    intro c' d' ha
    obtain ⟨δ, hδ, h1⟩ := ha.sol ε hε
    obtain ⟨q, h3, h4⟩ := outer_pt (y := y) h.cyc.hT h.cyc.cx h.cyc.px δ hδ
    obtain ⟨φ1, φ2, e1, e2, h5⟩ := h1 _ h3 h4
    exact ⟨φ1, φ2, by rw [e1, e2]; exact fun hh => h3 (Or.inl hh), h5⟩
  have sm := h.sm
  unfold SemiOf at sm
  rw [fld_neg] at sm
  rcases sm with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨inn a, out b⟩
  · exact ⟨out a, inn b⟩

/-- the divergence integral of a semistable cycle vanishes -/
theorem SC.div_zero {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ} (h : SC c d x y T) (c5 : c 5 = 0)
    (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1) (hβ : ∀ t, 0 < c 2 + c 4 * x t)
    {D : ℝ → ℝ} (hD : ∀ t, HasDerivAt D (qx c (x t) (y t) + qy d (x t) (y t)) t) (s : ℝ) :
    D (s + T) = D s := by
  have hDT : ∀ s, D (s + T) = D s + (D T - D 0) := by
    intro s
    have h1 : ∀ t, HasDerivAt (fun s => D (s + T) - D s) 0 t := by
      intro t
      refine HasDerivAt.congr_deriv (((hD (t + T)).comp_add_const t T).sub (hD t)) ?_
      rw [h.cyc.px, h.cyc.py, sub_self]
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) s 0
    simp only [zero_add] at h2
    linarith
  rcases lt_trichotomy (D T) (D 0) with h1 | h1 | h1
  · exfalso
    obtain ⟨ε, hε, h2⟩ := lyap h.cyc hD h1
    obtain ⟨-, φ1, φ2, h3, h4⟩ := h.both c5 A hβ ε hε
    obtain ⟨s, e1, e2⟩ := h2 φ1 φ2 (fun t ht => by have := h4.d1 t ht; rwa [qf_neg] at this)
      (fun t ht => by have := h4.d2 t ht; rwa [qf_neg] at this) h4.nr h4.cv
    exact h3 ⟨s, by rw [e1, e2]⟩
  · rw [hDT, h1, sub_self, add_zero]
  · exfalso
    have hD' : ∀ t, HasDerivAt (fun t => D (-t)) (qx (-c) (x (-t)) (y (-t)) + qy (-d) (x (-t)) (y (-t))) t := by
      intro t
      refine HasDerivAt.congr_deriv ((hD (-t)).comp t (hasDerivAt_neg t)) ?_
      rw [qx_neg, qy_neg]; ring
    obtain ⟨ε, hε, h2⟩ := lyap h.cyc.rev hD' (by
      have := hDT (-T); simp only [neg_add_cancel] at this; simp only [neg_zero]; linarith)
    obtain ⟨⟨φ1, φ2, h3, h4⟩, -⟩ := h.both c5 A hβ ε hε
    obtain ⟨s, e1, e2⟩ := h2 φ1 φ2
      (fun t ht => by have := h4.d1 t ht; rw [qf_neg, neg_neg]; exact this)
      (fun t ht => by have := h4.d2 t ht; rw [qf_neg, neg_neg]; exact this)
      (fun t ht => by obtain ⟨s, hs⟩ := h4.nr t ht; exact ⟨-s, by simpa using hs⟩)
      (fun ε' hε' => by
        obtain ⟨t, ht, s, hs⟩ := h4.cv ε' hε'; exact ⟨t, ht, -s, by simpa using hs⟩)
    exact h3 ⟨-s, by simp only [e1, e2]⟩

/-- a first integral is constant near a semistable cycle -/
theorem SC.integral {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ} (h : SC c d x y T) (c5 : c 5 = 0)
    (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1) (hβ : ∀ t, 0 < c 2 + c 4 * x t)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hCU : crv x y ⊆ U) {H : ℝ × ℝ → ℝ} (cH : ContinuousOn H U)
    (hH : ∀ (φ1 φ2 : ℝ → ℝ) (s : Set ℝ) (t σ : ℝ), (φ1 t, φ2 t) ∈ U →
      HasDerivWithinAt φ1 (σ * qf c (φ1 t) (φ2 t)) s t →
      HasDerivWithinAt φ2 (σ * qf d (φ1 t) (φ2 t)) s t →
      HasDerivWithinAt (fun t => H (φ1 t, φ2 t)) 0 s t) :
    ∃ η > 0, ∀ z ∈ Ioo (x t0) (x t0 + η), z < x t1 ∧
      H (z, -(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z)) = H (x t0, y t0) := by
  have hcomp : IsCompact (crv x y) := by
    have hp : Function.Periodic (fun t => (x t, y t)) T := fun t => by simp only [h.cyc.px, h.cyc.py]
    have : crv x y = (fun t => (x t, y t)) '' Icc 0 T := by
      apply Subset.antisymm
      · rintro p ⟨t, rfl⟩
        obtain ⟨z, hz, e⟩ := hp.exists_mem_Ico₀ h.cyc.hT t
        exact ⟨z, ⟨hz.1, hz.2.le⟩, e.symm⟩
      · rintro p ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
    rw [this]
    exact isCompact_Icc.image (h.cyc.cx.prodMk h.cyc.cy)
  have cst : ∀ t, H (x t, y t) = H (x t0, y t0) := by
    intro t
    have h1 : ∀ t, HasDerivAt (fun t => H (x t, y t)) 0 t := fun t => by
      rw [← hasDerivWithinAt_univ]
      refine hH x y univ t 1 (hCU ⟨t, rfl⟩) ?_ ?_
      · rw [one_mul]; exact (h.cyc.dx t).hasDerivWithinAt
      · rw [one_mul]; exact (h.cyc.dy t).hasDerivWithinAt
    exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t t0
  -- tubes
  have tube : ∀ W : Set (ℝ × ℝ), IsOpen W → crv x y ⊆ W → ∃ ε > 0, ∀ p : ℝ × ℝ, ∀ s,
      |p.1 - x s| < ε → |p.2 - y s| < ε → p ∈ W := by
    intro W hW hCW
    obtain ⟨ε, hε, h1⟩ := hcomp.exists_thickening_subset_open hW hCW
    refine ⟨ε, hε, fun p s h2 h3 => h1 ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨_, ⟨s, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨h2, h3⟩
  obtain ⟨ε, hε, hεU⟩ := tube U hU hCU
  have main : ∀ {σ : ℝ} {c' d' : Fin 6 → ℝ}, (∀ a b, qf c' a b = σ * qf c a b) →
      (∀ a b, qf d' a b = σ * qf d a b) → Att (fld c' d') (crv x y) (Enc (crv x y)) →
      ∃ δ > 0, ∀ q ∈ Enc (crv x y), Metric.infDist q (crv x y) < δ → H q = H (x t0, y t0) := by
    intro σ c' d' hc' hd' ha
    obtain ⟨δ, hδ, h1⟩ := ha.sol ε hε
    refine ⟨δ, hδ, fun q hq hqd => ?_⟩
    obtain ⟨φ1, φ2, e1, e2, S⟩ := h1 q hq hqd
    have inU : ∀ t, 0 ≤ t → (φ1 t, φ2 t) ∈ U := fun t ht => by
      obtain ⟨s, h2, h3⟩ := S.nr t ht
      exact hεU _ s h2 h3
    have dd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => H (φ1 t, φ2 t)) 0 (Ici 0) t := fun t ht =>
      hH φ1 φ2 _ t σ (inU t ht) (by rw [← hc']; exact S.d1 t ht) (by rw [← hd']; exact S.d2 t ht)
    have cs : ∀ t, 0 ≤ t → H (φ1 t, φ2 t) = H q := by
      intro t ht
      have := (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun t => H (φ1 t, φ2 t)) (fun s hs => (dd s hs).differentiableWithinAt)
        (fun s hs => by
          have hu : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) s := (uniqueDiffOn_Ici 0) s hs
          rw [(dd s hs).hasFDerivWithinAt.fderivWithin hu]; ext; simp) (x := t) (y := 0) ht (mem_Ici.2 le_rfl)
      rw [this, e1, e2]
    by_contra hne
    have hpos : 0 < |H q - H (x t0, y t0)| := abs_pos.2 (sub_ne_zero.2 hne)
    let W : Set (ℝ × ℝ) := U ∩ H ⁻¹' (Metric.ball (H (x t0, y t0)) |H q - H (x t0, y t0)|)
    have hW : IsOpen W := cH.isOpen_inter_preimage hU Metric.isOpen_ball
    obtain ⟨ε', hε', h2⟩ := tube W hW (by
      rintro p ⟨t, rfl⟩
      refine ⟨hCU ⟨t, rfl⟩, ?_⟩
      change H (x t, y t) ∈ Metric.ball (H (x t0, y t0)) |H q - H (x t0, y t0)|
      rw [cst t]; exact Metric.mem_ball_self hpos)
    obtain ⟨t, ht, s, h3, h4⟩ := S.cv ε' hε'
    have h5 := (h2 (φ1 t, φ2 t) s h3 h4).2
    change H (φ1 t, φ2 t) ∈ Metric.ball (H (x t0, y t0)) |H q - H (x t0, y t0)| at h5
    rw [cs t ht, Metric.mem_ball, Real.dist_eq] at h5
    exact lt_irrefl _ h5
  have sm := h.sm
  unfold SemiOf at sm
  rw [fld_neg] at sm
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ q ∈ Enc (crv x y), Metric.infDist q (crv x y) < δ →
      H q = H (x t0, y t0) := by
    rcases sm with ⟨a, -⟩ | ⟨-, b⟩
    · exact main (σ := 1) (fun _ _ => (one_mul _).symm) (fun _ _ => (one_mul _).symm) a
    · exact main (σ := -1) (fun _ _ => by rw [qf_neg]; ring) (fun _ _ => by rw [qf_neg]; ring) b
  obtain ⟨η, hη, h2⟩ := inner_pt h.cyc c5 A hβ δ hδ
  exact ⟨η, hη, fun z hz => ⟨(h2 z hz).1, h1 _ (h2 z hz).2.1 (h2 z hz).2.2⟩⟩

-- part 12
lemma quad_two {A0 A1 A2 r1 r3 : ℝ} (h : r1 < r3) (h1 : A0 + A1 * r1 + A2 * r1 ^ 2 = 0)
    (h3 : A0 + A1 * r3 + A2 * r3 ^ 2 = 0) (x : ℝ) :
    A0 + A1 * x + A2 * x ^ 2 = A2 * ((x - r1) * (x - r3)) := by
  have e : (r3 - r1) * (A1 + A2 * (r1 + r3)) = 0 := by linear_combination h3 - h1
  have e1 := (mul_eq_zero.1 e).resolve_left (by linarith)
  have e2 : A1 = -A2 * (r1 + r3) := by linarith
  subst e2
  linear_combination h1

lemma qf_line (c : Fin 6 → ℝ) (s0 s1 x l : ℝ) : qf c x (s0 + s1 * x + l) =
    ((c 0 + c 2 * s0 + c 5 * s0 ^ 2) + (c 1 + c 2 * s1 + c 4 * s0 + 2 * c 5 * s0 * s1) * x +
      (c 3 + c 4 * s1 + c 5 * s1 ^ 2) * x ^ 2) +
      l * (c 2 + c 4 * x + c 5 * (2 * (s0 + s1 * x) + l)) := by
  unfold qf; ring

lemma Arcs.surj {x u : ℝ → ℝ} {T t0 t1 : ℝ} (h : Arcs x u T t0 t1) {z : ℝ} (hz : z ∈ Icc (x t0) (x t1)) :
    ∃ t, x t = z := by
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (h.hx t).continuousAt
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc h.h01.le cx.continuousOn hz
  exact ⟨t, ht⟩

/-- two equilibria under the shadows of closed orbits are impossible -/
theorem chord_gen {c d : Fin 6 → ℝ} {x y x' y' : ℝ → ℝ} {T t0 t1 T' s0 s1 : ℝ} (h : Cyc c d x y T)
    (h' : Cyc c d x' y' T') (c5 : c 5 = 0) (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1)
    (A' : Arcs x' (fun t => qf c (x' t) (y' t)) T' s0 s1)
    (hβ : ∀ t, 0 < c 2 + c 4 * x t) (hβ' : ∀ t, 0 < c 2 + c 4 * x' t) {r1 r3 z1 z3 : ℝ} (hr : r1 < r3)
    (h1 : r1 ∈ Ioo (x t0) (x t1)) (h3 : r3 ∈ Ioo (x' s0) (x' s1))
    (c1 : qf c r1 z1 = 0) (d1 : qf d r1 z1 = 0) (c3 : qf c r3 z3 = 0) (d3 : qf d r3 z3 = 0) : False := by
  have hr0 : r3 - r1 ≠ 0 := by linarith
  set σ1 := (z3 - z1) / (r3 - r1) with hσ1
  set σ0 := z1 - σ1 * r1 with hσ0
  have p1 : z1 = σ0 + σ1 * r1 + 0 := by rw [hσ0]; ring
  have p3 : z3 = σ0 + σ1 * r3 + 0 := by
    have : σ1 * (r3 - r1) = z3 - z1 := div_mul_cancel₀ _ hr0
    rw [hσ0]; linear_combination - this
  rw [p1, qf_line, zero_mul, add_zero] at c1 d1
  rw [p3, qf_line, zero_mul, add_zero] at c3 d3
  have qc := quad_two hr c1 c3
  have qd := quad_two hr d1 d3
  set cc := c 3 + c 4 * σ1 + c 5 * σ1 ^ 2 with hcc
  set dd := d 3 + d 4 * σ1 + d 5 * σ1 ^ 2 with hdd
  have lin : ∀ {x y : ℝ → ℝ} {T : ℝ}, Cyc c d x y T →
      (∀ t, qf c (x t) (y t) = (c 2 + c 4 * x t) * (y t - (σ0 + σ1 * x t)) + cc * ((x t - r1) * (x t - r3))) ∧
      (∀ t, HasDerivAt (fun t => y t - (σ0 + σ1 * x t)) ((dd - σ1 * cc) * ((x t - r1) * (x t - r3)) +
        (y t - (σ0 + σ1 * x t)) * ((d 2 + d 4 * x t + d 5 * (2 * (σ0 + σ1 * x t) + (y t - (σ0 + σ1 * x t)))) -
          σ1 * (c 2 + c 4 * x t))) t) := by
    intro x y T h
    have e : ∀ t, y t = σ0 + σ1 * x t + (y t - (σ0 + σ1 * x t)) := fun t => by ring
    have e1 : ∀ t, qf c (x t) (y t) = (c 2 + c 4 * x t) * (y t - (σ0 + σ1 * x t)) + cc * ((x t - r1) * (x t - r3)) := by
      intro t
      have h0 := qf_line c σ0 σ1 (x t) (y t - (σ0 + σ1 * x t))
      rw [← e t, qc, c5] at h0
      rw [h0]; ring
    refine ⟨e1, fun t => ?_⟩
    refine HasDerivAt.congr_deriv ((h.dy t).sub (((h.dx t).const_mul σ1).const_add σ0)) ?_
    have h0 := qf_line d σ0 σ1 (x t) (y t - (σ0 + σ1 * x t))
    rw [← e t, qd] at h0
    rw [h0, e1]; ring
  obtain ⟨a1, a2⟩ := lin h
  obtain ⟨b1, b2⟩ := lin h'
  have cx := h.cx
  have cy := h.cy
  have cx' := h'.cx
  have cy' := h'.cy
  exact chord hr cx cx' (by fun_prop) (by fun_prop) a1 b1 hβ hβ' a2 b2 A.h01 A.h1T A'.h01 A'.h1T
    A.m1 A.m2 A'.m1 A'.m2 A.u0 A.uT A'.u1 A.up A.un A'.up A'.un A.xT A'.xT h1.1 h1.2 h3.1 h3.2

lemma beta_pos {c : Fin 6 → ℝ} {x u : ℝ → ℝ} {T t0 t1 : ℝ} (A : Arcs x u T t0 t1)
    (hβ : ∀ t, 0 < c 2 + c 4 * x t) {z : ℝ} (hz : z ∈ Icc (x t0) (x t1)) : 0 < c 2 + c 4 * z := by
  obtain ⟨t, rfl⟩ := A.surj hz
  exact hβ t

lemma iso_y {c : Fin 6 → ℝ} (c5 : c 5 = 0) {z y : ℝ} (hb : 0 < c 2 + c 4 * z) :
    qf c z y = 0 ↔ y = -(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z) := by
  rw [eq_div_iff hb.ne']
  unfold qf
  rw [c5]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

lemma equil {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ} (_h : Cyc c d x y T) (c5 : c 5 = 0)
    (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1) (hβ : ∀ t, 0 < c 2 + c 4 * x t)
    (s0 : 0 < qf d (x t0) (y t0)) (s1 : qf d (x t1) (y t1) < 0) :
    ∃ r ∈ Ioo (x t0) (x t1), ∃ z, qf c r z = 0 ∧ qf d r z = 0 := by
  let G : ℝ → ℝ := fun z => qf d z (-(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z))
  have cG : ContinuousOn G (Icc (x t0) (x t1)) := by
    have : ContinuousOn (fun z => -(c 0 + c 1 * z + c 3 * z ^ 2) / (c 2 + c 4 * z)) (Icc (x t0) (x t1)) :=
      ContinuousOn.div (f := fun z => -(c 0 + c 1 * z + c 3 * z ^ 2)) (g := fun z => c 2 + c 4 * z)
        (by fun_prop) (by fun_prop) (fun z hz => (beta_pos A hβ hz).ne')
    simp only [G]; unfold qf; fun_prop
  have e0 := (iso_y c5 (hβ t0)).1 A.u0
  have e1 := (iso_y c5 (hβ t1)).1 A.u1
  have g0 : 0 < G (x t0) := by simp only [G]; rw [← e0]; exact s0
  have g1 : G (x t1) < 0 := by simp only [G]; rw [← e1]; exact s1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' A.mM.le cG ⟨g1.le, g0.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, _,
    (iso_y c5 (beta_pos A hβ hr)).2 rfl, hr0⟩
  · intro e; rw [e] at g0; linarith
  · intro e; rw [← e] at g1; linarith

lemma equil_unique {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ} (h : Cyc c d x y T) (c5 : c 5 = 0)
    (A : Arcs x (fun t => qf c (x t) (y t)) T t0 t1) (hβ : ∀ t, 0 < c 2 + c 4 * x t)
    {r r' z z' : ℝ} (hr : r ∈ Ioo (x t0) (x t1)) (hr' : r' ∈ Ioo (x t0) (x t1))
    (h1 : qf c r z = 0) (h2 : qf d r z = 0) (h3 : qf c r' z' = 0) (h4 : qf d r' z' = 0) : r = r' := by
  rcases lt_trichotomy r r' with e | e | e
  · exact (chord_gen h h c5 A A hβ hβ e hr hr' h1 h2 h3 h4).elim
  · exact e
  · exact (chord_gen h h c5 A A hβ hβ e hr' hr h3 h4 h1 h2).elim

/-- two disjoint cycles on the same side are impossible -/
theorem two_same {c d : Fin 6 → ℝ} {x y x' y' : ℝ → ℝ} {T T' : ℝ} (h : Cyc c d x y T)
    (h' : Cyc c d x' y' T') (c5 : c 5 = 0) (hβ : ∀ t, 0 < c 2 + c 4 * x t)
    (hβ' : ∀ t, 0 < c 2 + c 4 * x' t) (hd : Disjoint (Enc (crv x y)) (Enc (crv x' y'))) : False := by
  obtain ⟨t0, t1, A, a0, a1⟩ := h.arcs c5 hβ
  obtain ⟨s0, s1, A', b0, b1⟩ := h'.arcs c5 hβ'
  obtain ⟨r, hr, z, e1, e2⟩ := equil h c5 A hβ a0 a1
  obtain ⟨r', hr', z', e3, e4⟩ := equil h' c5 A' hβ' b0 b1
  by_cases hov : max (x t0) (x' s0) < min (x t1) (x' s1)
  · obtain ⟨w, w1, w2⟩ := exists_between hov
    have k1 : w ∈ Ioo (x t0) (x t1) := ⟨(le_max_left _ _).trans_lt w1, w2.trans_le (min_le_left _ _)⟩
    have k2 : w ∈ Ioo (x' s0) (x' s1) := ⟨(le_max_right _ _).trans_lt w1, w2.trans_le (min_le_right _ _)⟩
    have hb := beta_pos A hβ ⟨k1.1.le, k1.2.le⟩
    have e := (iso_y c5 hb).2 rfl
    exact Set.disjoint_left.1 hd (enclosed h c5 A k1 hb e) (enclosed h' c5 A' k2 hb e)
  · have hov := not_lt.1 hov
    have hlt : r ≠ r' → False := by
      intro hne
      rcases lt_or_gt_of_ne hne with e | e
      · exact chord_gen h h' c5 A A' hβ hβ' e hr hr' e1 e2 e3 e4
      · exact chord_gen h' h c5 A' A hβ' hβ e hr' hr e3 e4 e1 e2
    apply hlt
    rintro rfl
    exact absurd ((max_lt hr.1 hr'.1).trans (lt_min hr.2 hr'.2)) (not_lt.2 hov)

-- part 13
def fc (δ : ℝ) : Fin 6 → ℝ := ![δ, 0, 0, 0, 1, 0]
def fd (a0 a1 a2 B C k : ℝ) : Fin 6 → ℝ := ![a0, a1, B, a2, C, k]

lemma qf_fc (δ x y : ℝ) : qf (fc δ) x y = δ + x * y := by simp [qf, fc]
lemma qf_fd (a0 a1 a2 B C k x y : ℝ) : qf (fd a0 a1 a2 B C k) x y =
    a0 + a1 * x + B * y + a2 * x ^ 2 + C * (x * y) + k * y ^ 2 := by simp [qf, fd]

def W2 (δ B C k x : ℝ) : ℝ := δ * (1 + 2 * k) - B * x - C * x ^ 2
def W4 (δ a0 a1 a2 B C k x : ℝ) : ℝ :=
  -k * δ ^ 2 + δ * B * x + (δ * C - a0) * x ^ 2 - a1 * x ^ 3 - a2 * x ^ 4

lemma W2_cont (δ B C k : ℝ) : Continuous (W2 δ B C k) := by unfold W2; fun_prop
lemma W4_cont (δ a0 a1 a2 B C k : ℝ) : Continuous (W4 δ a0 a1 a2 B C k) := by unfold W4; fun_prop

lemma antider {f : ℝ → ℝ} (hf : Continuous f) : ∃ F : ℝ → ℝ, ∀ t, HasDerivAt F (f t) t :=
  ⟨fun t => ∫ s in (0:ℝ)..t, f s, fun _ => intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt⟩

lemma antider_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ∃ F : ℝ → ℝ, ∀ t, 0 < t → HasDerivAt F (f t) t := by
  refine ⟨fun t => ∫ s in (1:ℝ)..t, f s, fun t ht => ?_⟩
  have hsub : uIcc 1 t ⊆ Ioi (0:ℝ) := by
    intro z hz
    exact (lt_min one_pos ht).trans_le hz.1
  exact intervalIntegral.integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hf.continuousAt (Ioi_mem_nhds ht))

/-- data of a semistable cycle of the main normal form in the right half plane -/
structure PD (δ a0 a1 a2 B C k : ℝ) (x y : ℝ → ℝ) (T t0 t1 : ℝ) : Prop where
  sc : SC (fc δ) (fd a0 a1 a2 B C k) x y T
  pos : ∀ t, 0 < x t
  A : Arcs x (fun t => qf (fc δ) (x t) (y t)) T t0 t1
  w0 : W4 δ a0 a1 a2 B C k (x t0) < 0
  w1 : 0 < W4 δ a0 a1 a2 B C k (x t1)

section
variable {δ a0 a1 a2 B C k : ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ}

lemma fc5 : fc δ 5 = 0 := by simp [fc]
lemma fcb (z : ℝ) : fc δ 2 + fc δ 4 * z = z := by simp [fc]

lemma W4_iso {z w : ℝ} (hz : z ≠ 0) (h : δ + z * w = 0) :
    qf (fd a0 a1 a2 B C k) z w = - W4 δ a0 a1 a2 B C k z / z ^ 2 := by
  have : w = -δ / z := by field_simp; linarith
  subst this
  rw [qf_fd]; unfold W4; field_simp; ring

lemma mkPD (h : SC (fc δ) (fd a0 a1 a2 B C k) x y T) (hx : ∀ t, 0 < x t) :
    ∃ t0 t1, PD δ a0 a1 a2 B C k x y T t0 t1 := by
  obtain ⟨t0, t1, A, s0, s1⟩ := h.cyc.arcs fc5 (fun t => by rw [fcb]; exact hx t)
  refine ⟨t0, t1, h, hx, A, ?_, ?_⟩
  · have h1 := A.u0
    rw [qf_fc] at h1
    rw [W4_iso (hx t0).ne' h1, neg_div, neg_pos, div_neg_iff] at s0
    have := pow_pos (hx t0) 2
    rcases s0 with ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith
    · exact h2
  · have h1 := A.u1
    rw [qf_fc] at h1
    rw [W4_iso (hx t1).ne' h1, neg_div, neg_neg_iff_pos] at s1
    exact (div_pos_iff_of_pos_right (pow_pos (hx t1) 2)).1 s1

lemma PD.xg (h : PD δ a0 a1 a2 B C k x y T t0 t1) : ∃ xg, x t0 < xg ∧ xg < x t1 ∧
    W4 δ a0 a1 a2 B C k xg = 0 ∧ (∀ z, x t0 ≤ z → z < xg → W4 δ a0 a1 a2 B C k z < 0) ∧
    (∀ z, xg < z → z ≤ x t1 → 0 < W4 δ a0 a1 a2 B C k z) := by
  have cW := W4_cont δ a0 a1 a2 B C k
  obtain ⟨r, hr, r0⟩ := intermediate_value_Icc h.A.mM.le cW.continuousOn ⟨h.w0.le, h.w1.le⟩
  have hr1 : x t0 < r := lt_of_le_of_ne hr.1 (by intro e; have := h.w0; rw [e, r0] at this; exact lt_irrefl _ this)
  have hr2 : r < x t1 := lt_of_le_of_ne hr.2 (by intro e; have := h.w1; rw [← e, r0] at this; exact lt_irrefl _ this)
  have uniq : ∀ r', x t0 < r' → r' < x t1 → W4 δ a0 a1 a2 B C k r' = 0 → r' = r := by
    intro r' h1 h2 h3
    have key : ∀ z, x t0 < z → W4 δ a0 a1 a2 B C k z = 0 →
        qf (fc δ) z (-δ / z) = 0 ∧ qf (fd a0 a1 a2 B C k) z (-δ / z) = 0 := by
      intro z hz h0
      have hz0 := ((h.pos t0).trans hz).ne'
      have e : δ + z * (-δ / z) = 0 := by field_simp; ring
      refine ⟨by rw [qf_fc, e], ?_⟩
      rw [W4_iso hz0 e, h0]; simp
    exact equil_unique h.sc.cyc fc5 h.A (fun t => by rw [fcb]; exact h.pos t) ⟨h1, h2⟩ ⟨hr1, hr2⟩
      (key r' h1 h3).1 (key r' h1 h3).2 (key r hr1 r0).1 (key r hr1 r0).2
  refine ⟨r, hr1, hr2, r0, fun z hz1 hz2 => ?_, fun z hz1 hz2 => ?_⟩
  · by_contra hc
    obtain ⟨s, hs, s0⟩ := intermediate_value_Icc hz1 cW.continuousOn ⟨h.w0.le, not_lt.1 hc⟩
    have h1 : x t0 < s := lt_of_le_of_ne hs.1 (by intro e; have := h.w0; rw [e, s0] at this; exact lt_irrefl _ this)
    have := uniq s h1 (by linarith [hs.2]) s0
    linarith [hs.2]
  · by_contra hc
    obtain ⟨s, hs, s0⟩ := intermediate_value_Icc hz2 cW.continuousOn ⟨not_lt.1 hc, h.w1.le⟩
    have h1 : s < x t1 := lt_of_le_of_ne hs.2 (by intro e; have := h.w1; rw [← e, s0] at this; exact lt_irrefl _ this)
    have := uniq s (by linarith [hs.1]) h1 s0
    linarith [hs.1]

lemma PD.dx (h : PD δ a0 a1 a2 B C k x y T t0 t1) (t : ℝ) : HasDerivAt x (δ + x t * y t) t := by
  have := h.sc.cyc.dx t; rwa [qf_fc] at this
lemma PD.dy (h : PD δ a0 a1 a2 B C k x y T t0 t1) (t : ℝ) : HasDerivAt y
    (a0 + a1 * x t + B * y t + a2 * x t ^ 2 + C * (x t * y t) + k * y t ^ 2) t := by
  have := h.sc.cyc.dy t; rwa [qf_fd] at this

lemma PD.exS (h : PD δ a0 a1 a2 B C k x y T t0 t1) :
    ∃ S : ℝ → ℝ, (∀ t, HasDerivAt S (W2 δ B C k (x t) / x t) t) ∧ ∀ t, S (t + T) = S t := by
  have cx := h.sc.cyc.cx
  obtain ⟨S, hS⟩ := antider (f := fun t => W2 δ B C k (x t) / x t)
    (((W2_cont δ B C k).comp cx).div cx (fun t => (h.pos t).ne'))
  refine ⟨S, hS, fun t => ?_⟩
  have hD : ∀ t, HasDerivAt (fun t => (1 + 2 * k) * Real.log (x t) - S t)
      (qx (fc δ) (x t) (y t) + qy (fd a0 a1 a2 B C k) (x t) (y t)) t := by
    intro t
    have hx := (h.pos t).ne'
    refine HasDerivAt.congr_deriv ((((h.dx t).log hx).const_mul (1 + 2 * k)).sub (hS t)) ?_
    simp only [qx, qy, fc, fd, W2]
    simp
    field_simp
    ring
  have := h.sc.div_zero fc5 h.A (fun t => by rw [fcb]; exact h.pos t) hD t
  rw [h.A.px] at this
  linarith

lemma PD.xf (h : PD δ a0 a1 a2 B C k x y T t0 t1) : ∃ r ∈ Ioo (x t0) (x t1), W2 δ B C k r = 0 := by
  obtain ⟨S, hS, pS⟩ := h.exS
  by_contra hc
  push Not at hc
  have cS : Continuous S := continuous_iff_continuousAt.2 fun t => (hS t).continuousAt
  have cW := W2_cont δ B C k
  have in1 : ∀ t ∈ Ioo t0 t1, x t ∈ Ioo (x t0) (x t1) := fun t ht =>
    ⟨h.A.m1 (left_mem_Icc.2 h.A.h01.le) ⟨ht.1.le, ht.2.le⟩ ht.1,
      h.A.m1 ⟨ht.1.le, ht.2.le⟩ (right_mem_Icc.2 h.A.h01.le) ht.2⟩
  have in2 : ∀ t ∈ Ioo t1 (t0 + T), x t ∈ Ioo (x t0) (x t1) := fun t ht =>
    ⟨by rw [← h.A.xT]; exact h.A.m2 ⟨ht.1.le, ht.2.le⟩ (right_mem_Icc.2 h.A.h1T.le) ht.2,
      h.A.m2 (left_mem_Icc.2 h.A.h1T.le) ⟨ht.1.le, ht.2.le⟩ ht.1⟩
  have key : ∀ e : ℝ, (∀ z ∈ Ioo (x t0) (x t1), 0 < e * W2 δ B C k z) → False := by
    intro e he
    have hm : ∀ a b, a < b → (∀ t ∈ Ioo a b, x t ∈ Ioo (x t0) (x t1)) → e * S a < e * S b := by
      intro a b hab hin
      have : StrictMonoOn (fun t => e * S t) (Icc a b) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_const.mul cS).continuousOn
        intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun t => e * S t) (e * (W2 δ B C k (x t) / x t)) t := (hS t).const_mul e
        have hd' := hd.deriv
        rw [show (fun t => e * S t) = ((fun _ => e) * S) from rfl] at hd'
        rw [hd', ← mul_div_assoc]
        exact div_pos (he _ (hin t ht)) (h.pos t)
      exact this (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    have h1 := hm t0 t1 h.A.h01 in1
    have h2 := hm t1 (t0 + T) h.A.h1T in2
    rw [pS] at h2
    linarith
  have hmid : (x t0 + x t1) / 2 ∈ Ioo (x t0) (x t1) := ⟨by linarith [h.A.mM], by linarith [h.A.mM]⟩
  have same : ∀ z ∈ Ioo (x t0) (x t1), 0 < W2 δ B C k ((x t0 + x t1) / 2) * W2 δ B C k z := by
    intro z hz
    by_contra hneg
    have hneg := not_lt.1 hneg
    have hpc : IsPreconnected (W2 δ B C k '' Ioo (x t0) (x t1)) := isPreconnected_Ioo.image _ cW.continuousOn
    have : (0:ℝ) ∈ W2 δ B C k '' Ioo (x t0) (x t1) := by
      rcases le_total 0 (W2 δ B C k z) with h1 | h1
      · have h2 : W2 δ B C k ((x t0 + x t1) / 2) ≤ 0 := by
          by_contra h3
          have := mul_pos (not_le.1 h3) (lt_of_le_of_ne h1 (hc z hz).symm)
          linarith
        exact hpc.Icc_subset ⟨_, hmid, rfl⟩ ⟨_, hz, rfl⟩ ⟨h2, h1⟩
      · have h2 : 0 ≤ W2 δ B C k ((x t0 + x t1) / 2) := by
          by_contra h3
          have := mul_pos_of_neg_of_neg (not_le.1 h3) (lt_of_le_of_ne h1 (hc z hz))
          linarith
        exact hpc.Icc_subset ⟨_, hz, rfl⟩ ⟨_, hmid, rfl⟩ ⟨h1, h2⟩
    obtain ⟨s, hs, s0⟩ := this
    exact hc s hs s0
  exact key _ same

end

lemma dP {k z : ℝ} (hz : 0 < z) : HasDerivAt (fun z : ℝ => z ^ k) (k * z ^ k / z) z := by
  refine HasDerivAt.congr_deriv (Real.hasDerivAt_rpow_const (Or.inl hz.ne')) ?_
  rw [Real.rpow_sub_one hz.ne']; ring

section
variable {a0 a1 a2 B C k : ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ}

lemma PD.dv {δ : ℝ} (h : PD δ a0 a1 a2 B C k x y T t0 t1) (t : ℝ) :
    HasDerivAt (fun t => (δ + x t * y t) / (x t ^ k * x t))
      ((-W4 δ a0 a1 a2 B C k (x t) - W2 δ B C k (x t) * (δ + x t * y t)) / (x t ^ k * x t ^ 2)) t := by
  have hx := (h.pos t).ne'
  have hP : 0 < x t ^ k := Real.rpow_pos_of_pos (h.pos t) k
  have h1 : HasDerivAt (fun t => x t ^ k) (k * x t ^ k / x t * (δ + x t * y t)) t :=
    (dP (k := k) (h.pos t)).comp t (h.dx t)
  refine HasDerivAt.congr_deriv ((((h.dx t).mul (h.dy t)).const_add δ).div (h1.mul (h.dx t))
    (mul_pos hP (h.pos t)).ne') ?_
  simp only [Pi.mul_apply, W4, W2]
  field_simp
  ring

/-- the Lienard data for a suitable direction of time -/
lemma PD.lien (h : PD 1 a0 a1 a2 B C k x y T t0 t1) {e p : ℝ} (he : e = 1 ∨ e = -1) (hp0 : 0 < p)
    (hn : ∀ z, 0 < z → z < p → e * W2 1 B C k z < 0) (hp : ∀ z, p < z → 0 < e * W2 1 B C k z)
    {F : ℝ → ℝ} (dF : ∀ z, 0 < z → HasDerivAt F (e * W2 1 B C k z / (z ^ k * z ^ 2)) z) :
    x t0 < p ∧ p < x t1 ∧ ∃ x' v' S' xg s0 s1, x' s0 = x t0 ∧ Lien x' v' S' (fun z => z ^ k * z)
      (fun z => e * W2 1 B C k z / (z ^ k * z ^ 2)) (fun z => W4 1 a0 a1 a2 B C k z / ((z ^ k) ^ 2 * z ^ 3))
      F p xg s0 s1 T := by
  obtain ⟨xg, g1, g2, g3, g4, g5⟩ := h.xg
  obtain ⟨r, ⟨r1, r2⟩, r0⟩ := h.xf
  obtain ⟨S, hS, pS⟩ := h.exS
  have hrp : r = p := by
    rcases lt_trichotomy r p with e1 | e1 | e1
    · have := hn r ((h.pos t0).trans r1) e1; rw [r0, mul_zero] at this; exact (lt_irrefl _ this).elim
    · exact e1
    · have := hp r e1; rw [r0, mul_zero] at this; exact (lt_irrefl _ this).elim
  subst hrp
  refine ⟨r1, r2, ?_⟩
  have P : ∀ z : ℝ, 0 < z → 0 < z ^ k := fun z hz => Real.rpow_pos_of_pos hz k
  have cP : ∀ z : ℝ, 0 < z → ContinuousAt (fun z : ℝ => z ^ k) z := fun z hz => (dP hz).continuousAt
  have cf : ∀ z, 0 < z → ContinuousAt (fun z => e * W2 1 B C k z / (z ^ k * z ^ 2)) z := fun z hz =>
    ContinuousAt.div (f := fun z => e * W2 1 B C k z) (g := fun z => z ^ k * z ^ 2)
      (continuous_const.mul (W2_cont 1 B C k)).continuousAt ((cP z hz).mul (by fun_prop))
      (mul_pos (P z hz) (pow_pos hz 2)).ne'
  have cg : ∀ z, 0 < z → ContinuousAt (fun z => W4 1 a0 a1 a2 B C k z / ((z ^ k) ^ 2 * z ^ 3)) z := fun z hz =>
    ContinuousAt.div (f := fun z => W4 1 a0 a1 a2 B C k z) (g := fun z => (z ^ k) ^ 2 * z ^ 3)
      (W4_cont 1 a0 a1 a2 B C k).continuousAt (((cP z hz).pow 2).mul (by fun_prop))
      (mul_pos (pow_pos (P z hz) 2) (pow_pos hz 3)).ne'
  have m0 := h.pos t0
  have sfn : ∀ z, 0 < z → z < r → e * W2 1 B C k z / (z ^ k * z ^ 2) < 0 := fun z hz hz' =>
    div_neg_of_neg_of_pos (hn z hz hz') (mul_pos (P z hz) (pow_pos hz 2))
  have sfp : ∀ z, r < z → 0 < e * W2 1 B C k z / (z ^ k * z ^ 2) := fun z hz =>
    div_pos (hp z hz) (mul_pos (P z (hp0.trans hz)) (pow_pos (hp0.trans hz) 2))
  have sgn : ∀ z, x t0 ≤ z → z < xg → W4 1 a0 a1 a2 B C k z / ((z ^ k) ^ 2 * z ^ 3) < 0 := fun z hz hz' =>
    div_neg_of_neg_of_pos (g4 z hz hz') (mul_pos (pow_pos (P z (m0.trans_le hz)) 2) (pow_pos (m0.trans_le hz) 3))
  have sgp : ∀ z, xg < z → z ≤ x t1 → 0 < W4 1 a0 a1 a2 B C k z / ((z ^ k) ^ 2 * z ^ 3) := fun z hz hz' =>
    div_pos (g5 z hz hz') (mul_pos (pow_pos (P z (m0.trans (g1.trans hz))) 2) (pow_pos (m0.trans (g1.trans hz)) 3))
  have ω0 : ∀ z : ℝ, 0 < z → 0 < z ^ k * z := fun z hz => mul_pos (P z hz) hz
  have g0 : W4 1 a0 a1 a2 B C k xg / ((xg ^ k) ^ 2 * xg ^ 3) = 0 := by rw [g3, zero_div]
  have px : ∀ t, x t ^ k ≠ 0 := fun t => (P _ (h.pos t)).ne'
  have hx0 : ∀ t, x t ≠ 0 := fun t => (h.pos t).ne'
  have up := h.A.up
  have un := h.A.un
  have u0 := h.A.u0
  have u1 := h.A.u1
  have uT := h.A.uT
  simp only [qf_fc] at up un u0 u1 uT
  have vp : ∀ t ∈ Ioo t0 t1, 0 < (1 + x t * y t) / (x t ^ k * x t) := fun t ht =>
    div_pos (up t ht) (ω0 _ (h.pos t))
  have vn : ∀ t ∈ Ioo t1 (t0 + T), (1 + x t * y t) / (x t ^ k * x t) < 0 := fun t ht =>
    div_neg_of_neg_of_pos (un t ht) (ω0 _ (h.pos t))
  rcases he with rfl | rfl
  · refine ⟨x, fun t => (1 + x t * y t) / (x t ^ k * x t), S, xg, t0, t1, rfl, ?_⟩
    exact
    { h01 := h.A.h01, h1T := h.A.h1T, xpos := h.pos
      dx := fun t => HasDerivAt.congr_deriv (h.dx t) (by have := px t; have := hx0 t; field_simp)
      dv := fun t => HasDerivAt.congr_deriv (h.dv t) (by have := px t; have := hx0 t; field_simp)
      dS := fun t => HasDerivAt.congr_deriv (hS t) (by have := px t; have := hx0 t; field_simp)
      pS := pS t0, px := h.A.xT, v0 := by simp only [u0, zero_div], v1 := by simp only [u1, zero_div]
      vT := by simp only [uT, zero_div], vpos := vp, vneg := vn, ωpos := ω0, dF := dF, cf := cf, cg := cg
      mf := r1, fM := r2, fneg := sfn, fpos := sfp, mg := g1, gM := g2, gneg := sgn, gpos := sgp, g0 := g0 }
  · refine ⟨fun t => x (-t), fun t => -((1 + x (-t) * y (-t)) / (x (-t) ^ k * x (-t))), fun t => S (-t), xg,
      -(t0 + T), -t1, by simp only [neg_neg]; exact h.A.xT, ?_⟩
    have e0 : -(-(t0 + T) + T) = t0 := by ring
    exact
    { h01 := by linarith [h.A.h1T], h1T := by linarith [h.A.h01], xpos := fun t => h.pos _
      dx := fun t => HasDerivAt.congr_deriv ((h.dx (-t)).comp t (hasDerivAt_neg t))
        (by have := px (-t); have := hx0 (-t); field_simp)
      dv := fun t => HasDerivAt.congr_deriv ((h.dv (-t)).comp t (hasDerivAt_neg t)).neg
        (by have := px (-t); have := hx0 (-t); field_simp)
      dS := fun t => HasDerivAt.congr_deriv ((hS (-t)).comp t (hasDerivAt_neg t))
        (by have := px (-t); have := hx0 (-t); field_simp)
      pS := by simp only [e0, neg_neg, pS], px := by simp only [e0, neg_neg, h.A.px]
      v0 := by simp only [neg_neg, uT, zero_div, neg_zero], v1 := by simp only [neg_neg, u1, zero_div, neg_zero]
      vT := by simp only [e0, u0, zero_div, neg_zero]
      vpos := fun t ht => neg_pos.2 (vn (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      vneg := fun t ht => neg_neg_iff_pos.2 (vp (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      ωpos := ω0, dF := dF, cf := cf, cg := cg
      mf := by simp only [neg_neg, h.A.xT]; exact r1, fM := by simp only [neg_neg]; exact r2
      fneg := sfn, fpos := sfp, mg := by simp only [neg_neg, h.A.xT]; exact g1
      gM := by simp only [neg_neg]; exact g2
      gneg := by simp only [neg_neg, h.A.xT]; exact sgn, gpos := by simp only [neg_neg]; exact sgp, g0 := g0 }

/-- the coefficient function of the primitive -/
noncomputable def R2 (B C k x : ℝ) : ℝ := -(1 + 2 * k) / (1 + k) + B / k * x + C / (k - 1) * x ^ 2

lemma R2_cont (B C k : ℝ) : Continuous (R2 B C k) := by unfold R2; fun_prop

lemma dF0 (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ -1) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => R2 B C k z / (z ^ k * z)) (W2 1 B C k z / (z ^ k * z ^ 2)) z := by
  have hP : 0 < z ^ k := Real.rpow_pos_of_pos hz k
  have h1' : k - 1 ≠ 0 := sub_ne_zero.2 h1
  have h2' : 1 + k ≠ 0 := by intro h; apply h2; linarith
  have d1 : HasDerivAt (R2 B C k) (B / k + C / (k - 1) * (2 * z)) z := by
    unfold R2
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id z).const_mul (B / k)).const_add _).add
      (((hasDerivAt_id z).pow 2).const_mul (C / (k - 1)))) ?_
    simp
  refine HasDerivAt.congr_deriv (d1.div ((dP (k := k) hz).mul (hasDerivAt_id z)) (mul_pos hP hz).ne') ?_
  simp only [R2, W2]
  field_simp
  ring

/-- one side, generic exponent -/
lemma PD.side_gen (h : PD 1 a0 a1 a2 B C k x y T t0 t1) {e p : ℝ} (he : e = 1 ∨ e = -1) (hp0 : 0 < p)
    (hn : ∀ z, 0 < z → z < p → e * W2 1 B C k z < 0) (hp : ∀ z, p < z → 0 < e * W2 1 B C k z)
    (hz : W2 1 B C k p = 0) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ -1) :
    (∃ y c, PP (fun x => W2 1 B C k x * R2 B C k x) (W4 1 a0 a1 a2 B C k) y c) ∨
      ∃ c0, ∀ z ∈ Ioo (x t0) p, W2 1 B C k z * R2 B C k z = c0 * W4 1 a0 a1 a2 B C k z := by
  have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨-, -, x', v', S', xg, s0, s1, e0, L⟩ := h.lien he hp0 hn hp
    (F := fun z => e * (R2 B C k z / (z ^ k * z)))
    (fun z hz => HasDerivAt.congr_deriv ((dF0 h0 h1 h2 hz).const_mul e) (by ring))
  have := side L (N := fun x => W2 1 B C k x * R2 B C k x) (W := W4 1 a0 a1 a2 B C k)
    (ρ := fun z => (z ^ k) ^ 2 * z ^ 3) (J := fun z => z)
    ((W2_cont 1 B C k).mul (R2_cont B C k)) (W4_cont 1 a0 a1 a2 B C k) (Or.inl fun _ => rfl)
    (fun z hz => mul_pos (pow_pos (Real.rpow_pos_of_pos hz k) 2) (pow_pos hz 3))
    (fun z hz => by
      have hP := (Real.rpow_pos_of_pos hz k).ne'
      have := hz.ne'
      field_simp
      linear_combination (- W2 1 B C k z * R2 B C k z) * ee)
    (fun z hz => by
      have hP := (Real.rpow_pos_of_pos hz k).ne'
      have := hz.ne'
      field_simp) (by simp only [hz]; simp)
  rwa [e0] at this

/-- one side, exceptional exponents -/
lemma PD.side_deg (h : PD 1 a0 a1 a2 B C k x y T t0 t1) {e p : ℝ} (he : e = 1 ∨ e = -1) (hp0 : 0 < p)
    (hn : ∀ z, 0 < z → z < p → e * W2 1 B C k z < 0) (hp : ∀ z, p < z → 0 < e * W2 1 B C k z)
    (hz : W2 1 B C k p = 0) {N : ℝ → ℝ} (cN : Continuous N) (hN : ∀ z, 0 < z → N z = z ^ k * z * W2 1 B C k z) :
    (∃ y c, PP N (W4 1 a0 a1 a2 B C k) y c) ∨
      ∃ c0, ∀ z ∈ Ioo (x t0) p, N z = c0 * W4 1 a0 a1 a2 B C k z := by
  have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨F, hF⟩ := antider_pos (f := fun z => e * W2 1 B C k z / (z ^ k * z ^ 2)) (by
    intro z hz
    have hz : 0 < z := hz
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.div (f := fun z => e * W2 1 B C k z) (g := fun z => z ^ k * z ^ 2)
      (continuous_const.mul (W2_cont 1 B C k)).continuousAt ((dP (k := k) hz).continuousAt.mul (by fun_prop))
      (mul_pos (Real.rpow_pos_of_pos hz k) (pow_pos hz 2)).ne')
  obtain ⟨-, -, x', v', S', xg, s0, s1, e0, L⟩ := h.lien he hp0 hn hp hF
  have := side L (N := fun x => e * N x) (W := W4 1 a0 a1 a2 B C k)
    (ρ := fun z => (z ^ k) ^ 2 * z ^ 3) (J := fun _ => 1)
    (continuous_const.mul cN) (W4_cont 1 a0 a1 a2 B C k) (Or.inr fun _ => rfl)
    (fun z hz => mul_pos (pow_pos (Real.rpow_pos_of_pos hz k) 2) (pow_pos hz 3))
    (fun z hz => by
      have hP := (Real.rpow_pos_of_pos hz k).ne'
      have := hz.ne'
      simp only [hN z hz]
      field_simp)
    (fun z hz => by
      have hP := (Real.rpow_pos_of_pos hz k).ne'
      have := hz.ne'
      field_simp) (by simp only [hz]; simp)
  rw [e0] at this
  rcases this with ⟨y, c, hP⟩ | ⟨c0, h3⟩
  · left
    rcases he with rfl | rfl
    · simp only [one_mul] at hP; exact ⟨y, c, hP⟩
    · simp only [neg_mul, one_mul] at hP; exact ⟨y, -c, hP.neg⟩
  · right
    refine ⟨e * c0, fun z hz => ?_⟩
    have := h3 z hz
    linear_combination e * this - N z * ee
end

-- part 14
lemma SC.rev {c d : Fin 6 → ℝ} {x y : ℝ → ℝ} {T : ℝ} (h : SC c d x y T) :
    SC (-c) (-d) (fun t => x (-t)) (fun t => y (-t)) T where
  cyc := h.cyc.rev
  sm := by
    rw [crv_rev, ← fld_neg]
    have h2 := h.sm
    unfold SemiOf at h2 ⊢
    simp only [neg_neg]
    rcases h2 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inr ⟨q, p⟩
    · exact Or.inl ⟨q, p⟩

structure Aff (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (K : ℝ) : Prop where
  hK : 0 < K
  l1 : ∀ p q, dist (Φ p) (Φ q) ≤ K * dist p q
  l2 : ∀ p q, dist p q ≤ K * dist (Φ p) (Φ q)
  d : ∀ p, HasFDerivAt Φ L p

lemma Aff.i1 {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ} (h : Aff Φ L K)
    {C : Set (ℝ × ℝ)} (hC : C.Nonempty) (p : ℝ × ℝ) :
    Metric.infDist (Φ p) (Φ '' C) ≤ K * Metric.infDist p C := by
  have hK := h.hK
  rw [← div_le_iff₀' hK]
  refine (Metric.le_infDist hC).2 fun q hq => ?_
  rw [div_le_iff₀' hK]
  exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem Φ hq)).trans (h.l1 p q)

lemma Aff.i2 {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ} (h : Aff Φ L K)
    {C : Set (ℝ × ℝ)} (hC : C.Nonempty) (p : ℝ × ℝ) :
    Metric.infDist p C ≤ K * Metric.infDist (Φ p) (Φ '' C) := by
  have hK := h.hK
  rw [← div_le_iff₀' hK]
  refine (Metric.le_infDist (hC.image Φ)).2 ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [div_le_iff₀' hK]
  exact (Metric.infDist_le_dist_of_mem hq).trans (h.l2 p q)

lemma Aff.att {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ} (h : Aff Φ L K)
    {C side : Set (ℝ × ℝ)} (hC : C.Nonempty) {V V' : ℝ × ℝ → ℝ × ℝ} (hV : ∀ p, V' (Φ p) = L (V p))
    (ha : Att V C side) : Att V' (Φ '' C) (Φ '' side) := by
  have hK := h.hK
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := ha (ε / K) (by positivity)
  refine ⟨δ / K, by positivity, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hd
  obtain ⟨s, s0, s1, s2⟩ := h1 p hp (by
    refine (h.i2 hC p).trans_lt ?_
    rwa [lt_div_iff₀' hK] at hd)
  refine ⟨fun t => Φ (s t), by simp only [s0], fun t ht => ⟨?_, ?_⟩, ?_⟩
  · rw [hV]
    exact (h.d (s t)).comp_hasDerivWithinAt t (s1 t ht).1
  · refine (h.i1 hC (s t)).trans_lt ?_
    have := (s1 t ht).2
    rwa [lt_div_iff₀' hK] at this
  · refine squeeze_zero (fun t => Metric.infDist_nonneg) (fun t => h.i1 hC (s t)) ?_
    simpa using s2.const_mul K

lemma Aff.bdd {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ} (h : Aff Φ L K)
    (S : Set (ℝ × ℝ)) : Bornology.IsBounded (Φ '' S) ↔ Bornology.IsBounded S := by
  constructor
  · intro hb
    obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hb
    refine Metric.isBounded_iff.2 ⟨K * R, fun p hp q hq => (h.l2 p q).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hR (mem_image_of_mem Φ hp) (mem_image_of_mem Φ hq)) h.hK.le
  · intro hb
    obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hb
    refine Metric.isBounded_iff.2 ⟨K * R, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact (h.l1 p q).trans (mul_le_mul_of_nonneg_left (hR hp hq) h.hK.le)

lemma Aff.enc {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ} (h : Aff Φ L K)
    (C : Set (ℝ × ℝ)) : Enc (Φ '' C) = Φ '' (Enc C) := by
  have key : ∀ p, Φ p ∈ Enc (Φ '' C) ↔ p ∈ Enc C := by
    intro p
    have e1 : Φ p ∈ Φ '' C ↔ p ∈ C := Φ.injective.mem_set_image
    unfold Enc
    simp only [mem_setOf_eq, e1]
    refine and_congr_right fun hp => ?_
    have e2 : (Φ '' C)ᶜ = Φ '' Cᶜ := (image_compl_eq Φ.bijective).symm
    rw [e2, ← Homeomorph.image_connectedComponentIn Φ hp, h.bdd]
  ext q
  constructor
  · intro hq
    refine ⟨Φ.symm q, (key _).1 ?_, Φ.apply_symm_apply q⟩
    rwa [Φ.apply_symm_apply]
  · rintro ⟨p, hp, rfl⟩
    exact (key p).2 hp

lemma Aff.semi {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {K : ℝ} (h : Aff Φ L K)
    {C : Set (ℝ × ℝ)} (hC : C.Nonempty) {V V' : ℝ × ℝ → ℝ × ℝ} (hV : ∀ p, V' (Φ p) = L (V p))
    (hs : SemiOf V C) : SemiOf V' (Φ '' C) := by
  have hV' : ∀ p, (fun x => - V' x) (Φ p) = L ((fun x => - V x) p) := fun p => by
    simp only [hV, map_neg]
  have e2 : (Φ '' C ∪ Φ '' (Enc C))ᶜ = Φ '' (C ∪ Enc C)ᶜ := by
    rw [← image_union, image_compl_eq Φ.bijective]
  unfold SemiOf
  rw [h.enc, e2]
  rcases hs with ⟨p, q⟩ | ⟨p, q⟩
  · exact Or.inl ⟨h.att hC hV p, h.att hC hV' q⟩
  · exact Or.inr ⟨h.att hC hV p, h.att hC hV' q⟩

lemma affine_ex (a b g e e1 e2 : ℝ) (hdet : a * e - b * g ≠ 0) :
    ∃ (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (K : ℝ), Aff Φ L K ∧
      (∀ p, Φ p = (a * p.1 + b * p.2 + e1, g * p.1 + e * p.2 + e2)) ∧
      (∀ p, L p = (a * p.1 + b * p.2, g * p.1 + e * p.2)) := by
  let D := a * e - b * g
  have hD : D ≠ 0 := hdet
  let Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => (a * p.1 + b * p.2 + e1, g * p.1 + e * p.2 + e2)
      invFun := fun p => ((e * (p.1 - e1) - b * (p.2 - e2)) / D, (a * (p.2 - e2) - g * (p.1 - e1)) / D)
      left_inv := fun p => by
        ext
        · change (e * (a * p.1 + b * p.2 + e1 - e1) - b * (g * p.1 + e * p.2 + e2 - e2)) / D = p.1
          rw [div_eq_iff hD]; ring
        · change (a * (g * p.1 + e * p.2 + e2 - e2) - g * (a * p.1 + b * p.2 + e1 - e1)) / D = p.2
          rw [div_eq_iff hD]; ring
      right_inv := fun p => by
        ext
        · change a * ((e * (p.1 - e1) - b * (p.2 - e2)) / D) + b * ((a * (p.2 - e2) - g * (p.1 - e1)) / D) + e1 = p.1
          field_simp; ring
        · change g * ((e * (p.1 - e1) - b * (p.2 - e2)) / D) + e * ((a * (p.2 - e2) - g * (p.1 - e1)) / D) + e2 = p.2
          field_simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (g • ContinuousLinearMap.fst ℝ ℝ ℝ + e • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ p, L p = (a * p.1 + b * p.2, g * p.1 + e * p.2) := fun p => by simp [L]
  have hΦ : ∀ p, Φ p = (a * p.1 + b * p.2 + e1, g * p.1 + e * p.2 + e2) := fun p => rfl
  have bd : ∀ r s u v m : ℝ, |u| ≤ m → |v| ≤ m → |r * u + s * v| ≤ (|r| + |s|) * m := by
    intro r s u v m hu hv
    calc |r * u + s * v| ≤ |r * u| + |s * v| := abs_add_le _ _
      _ = |r| * |u| + |s| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ |r| * m + |s| * m := add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
      _ = _ := by ring
  let K0 := |a| + |b| + |g| + |e|
  let K1 := |e / D| + |-b / D| + |a / D| + |-g / D|
  have p0 : 0 ≤ K0 := by positivity
  have p1 : 0 ≤ K1 := by positivity
  refine ⟨Φ, L, 1 + K0 + K1, ⟨by linarith, ?_, ?_, ?_⟩, hΦ, hL⟩
  · intro p q
    have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have h0 : 0 ≤ dist p q := dist_nonneg
    rw [hΦ, hΦ, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only
    refine max_le ?_ ?_
    · have := bd a b _ _ _ h1 h2
      have e3 : a * p.1 + b * p.2 + e1 - (a * q.1 + b * q.2 + e1) = a * (p.1 - q.1) + b * (p.2 - q.2) := by ring
      rw [e3]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ h0)
      have := abs_nonneg g; have := abs_nonneg e
      simp only [K0]; linarith
    · have := bd g e _ _ _ h1 h2
      have e3 : g * p.1 + e * p.2 + e2 - (g * q.1 + e * q.2 + e2) = g * (p.1 - q.1) + e * (p.2 - q.2) := by ring
      rw [e3]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ h0)
      have := abs_nonneg a; have := abs_nonneg b
      simp only [K0]; linarith
  · intro p q
    have h1 : |(Φ p).1 - (Φ q).1| ≤ dist (Φ p) (Φ q) := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |(Φ p).2 - (Φ q).2| ≤ dist (Φ p) (Φ q) := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have h0 : 0 ≤ dist (Φ p) (Φ q) := dist_nonneg
    rw [Prod.dist_eq (x := p), Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · have := bd (e / D) (-b / D) _ _ _ h1 h2
      have e3 : p.1 - q.1 = (e / D) * ((Φ p).1 - (Φ q).1) + (-b / D) * ((Φ p).2 - (Φ q).2) := by
        rw [hΦ, hΦ]; field_simp; simp only [D]; ring
      rw [e3]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ h0)
      have := abs_nonneg (a / D); have := abs_nonneg (-g / D)
      simp only [K1]; linarith
    · have := bd (-g / D) (a / D) _ _ _ h1 h2
      have e3 : p.2 - q.2 = (-g / D) * ((Φ p).1 - (Φ q).1) + (a / D) * ((Φ p).2 - (Φ q).2) := by
        rw [hΦ, hΦ]; field_simp; simp only [D]; ring
      rw [e3]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ h0)
      have := abs_nonneg (e / D); have := abs_nonneg (-b / D)
      simp only [K1]; linarith
  · intro p
    have h1 : (Φ : ℝ × ℝ → ℝ × ℝ) = fun p => L p + (e1, e2) := by
      funext p; rw [hΦ, hL]; rfl
    rw [h1]
    exact L.hasFDerivAt.add_const _

/-- transfer of a semistable cycle by an affine map; the disjointness is transferred too -/
theorem SC.map {c d c' d' : Fin 6 → ℝ} (a b g e e1 e2 : ℝ) (hdet : a * e - b * g ≠ 0)
    (hc : ∀ u v, qf c' (a * u + b * v + e1) (g * u + e * v + e2) = a * qf c u v + b * qf d u v)
    (hd : ∀ u v, qf d' (a * u + b * v + e1) (g * u + e * v + e2) = g * qf c u v + e * qf d u v) :
    (∀ x y T, SC c d x y T →
      SC c' d' (fun t => a * x t + b * y t + e1) (fun t => g * x t + e * y t + e2) T) ∧
    ∀ x y x' y' : ℝ → ℝ, Disjoint (Enc (crv x y)) (Enc (crv x' y')) →
      Disjoint (Enc (crv (fun t => a * x t + b * y t + e1) (fun t => g * x t + e * y t + e2)))
        (Enc (crv (fun t => a * x' t + b * y' t + e1) (fun t => g * x' t + e * y' t + e2))) := by
  obtain ⟨Φ, L, K, hA, hΦ, hL⟩ := affine_ex a b g e e1 e2 hdet
  have cr : ∀ x y : ℝ → ℝ, crv (fun t => a * x t + b * y t + e1) (fun t => g * x t + e * y t + e2)
      = Φ '' (crv x y) := by
    intro x y
    unfold crv
    rw [← range_comp]
    congr 1
    funext t
    simp only [Function.comp, hΦ]
  constructor
  · intro x y T h
    refine ⟨⟨h.cyc.hT, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro t
      rw [hc]
      exact (((h.cyc.dx t).const_mul a).add ((h.cyc.dy t).const_mul b)).add_const e1
    · intro t
      rw [hd]
      exact (((h.cyc.dx t).const_mul g).add ((h.cyc.dy t).const_mul e)).add_const e2
    · intro t ⟨h1, h2⟩
      rw [hc] at h1; rw [hd] at h2
      refine h.cyc.ne t ⟨?_, ?_⟩
      · refine (mul_eq_zero.1 (?_ : (a * e - b * g) * _ = 0)).resolve_left hdet
        linear_combination e * h1 - b * h2
      · refine (mul_eq_zero.1 (?_ : (a * e - b * g) * _ = 0)).resolve_left hdet
        linear_combination a * h2 - g * h1
    · intro t; rw [h.cyc.px, h.cyc.py]
    · intro t; rw [h.cyc.px, h.cyc.py]
    · intro s t h1 h2 h3 h4
      refine h.cyc.inj s t h1 h2 ?_ ?_
      · refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (a * e - b * g) * _ = 0)).resolve_left hdet)
        linear_combination e * h3 - b * h4
      · refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (a * e - b * g) * _ = 0)).resolve_left hdet)
        linear_combination a * h4 - g * h3
    · rw [cr]
      refine hA.semi (range_nonempty _) (fun p => ?_) h.sm
      rw [hΦ, hL]
      simp only [fld, hc, hd]
  · intro x y x' y' h
    rw [cr, cr, hA.enc, hA.enc]
    exact (disjoint_image_iff Φ.injective).2 h

-- part 15
section
variable {δ a0 a1 a2 B C k : ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ}

lemma du_gen {φ1 φ2 : ℝ → ℝ} {s : Set ℝ} {t σ : ℝ}
    (h1 : HasDerivWithinAt φ1 (σ * qf (fc δ) (φ1 t) (φ2 t)) s t)
    (h2 : HasDerivWithinAt φ2 (σ * qf (fd a0 a1 a2 B C k) (φ1 t) (φ2 t)) s t) (hx : 0 < φ1 t) :
    HasDerivWithinAt (fun t => δ + φ1 t * φ2 t)
      (σ * ((-W4 δ a0 a1 a2 B C k (φ1 t) - W2 δ B C k (φ1 t) * (δ + φ1 t * φ2 t) +
        (k + 1) * (δ + φ1 t * φ2 t) ^ 2) / φ1 t)) s t := by
  refine HasDerivWithinAt.congr_deriv ((h1.mul h2).const_add δ) ?_
  have := hx.ne'
  rw [qf_fc, qf_fd]
  simp only [W4, W2]
  field_simp
  ring

/-- a first integral which only depends on the abscissa on the zero isocline -/
lemma PD.first (h : PD δ a0 a1 a2 B C k x y T t0 t1) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hCU : crv x y ⊆ U) {H : ℝ × ℝ → ℝ} (cH : ContinuousOn H U)
    (hH : ∀ (φ1 φ2 : ℝ → ℝ) (s : Set ℝ) (t σ : ℝ), (φ1 t, φ2 t) ∈ U →
      HasDerivWithinAt φ1 (σ * qf (fc δ) (φ1 t) (φ2 t)) s t →
      HasDerivWithinAt φ2 (σ * qf (fd a0 a1 a2 B C k) (φ1 t) (φ2 t)) s t →
      HasDerivWithinAt (fun t => H (φ1 t, φ2 t)) 0 s t) {Q q : ℝ → ℝ}
    (hQ : ∀ z ∈ Ioo (x t0) (x t1), H (z, -δ / z) = Q z)
    (dQ : ∀ z ∈ Ioo (x t0) (x t1), HasDerivAt Q (q z) z) :
    ∃ η > 0, ∀ z ∈ Ioo (x t0) (x t0 + η), z < x t1 ∧ q z = 0 := by
  obtain ⟨η, hη, h1⟩ := h.sc.integral fc5 h.A (fun t => by rw [fcb]; exact h.pos t) hU hCU cH hH
  refine ⟨η, hη, fun z hz => ⟨(h1 z hz).1, ?_⟩⟩
  have e1 : ∀ z ∈ Ioo (x t0) (x t0 + η), Q z = H (x t0, y t0) := by
    intro z hz
    obtain ⟨h2, h3⟩ := h1 z hz
    rw [← h3, ← hQ z ⟨hz.1, h2⟩, fcb]
    simp [fc]
  have e2 : HasDerivAt Q 0 z := by
    refine (hasDerivAt_const z (H (x t0, y t0))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    exact e1 w hw
  exact (dQ z ⟨hz.1, (h1 z hz).1⟩).unique e2

/-- the divergence multiplier cannot vanish identically -/
theorem PD.noW2 (h : PD δ a0 a1 a2 0 0 k x y T t0 t1) (hk : δ * (1 + 2 * k) = 0) : False := by
  have cg : ContinuousOn (fun z : ℝ => W4 δ a0 a1 a2 0 0 k z / ((z ^ k) ^ 2 * z ^ 3)) (Ioi 0) := by
    intro z hz
    have hz : 0 < z := hz
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.div (f := fun z => W4 δ a0 a1 a2 0 0 k z) (g := fun z => (z ^ k) ^ 2 * z ^ 3)
      (W4_cont δ a0 a1 a2 0 0 k).continuousAt (((dP hz).continuousAt.pow 2).mul (by fun_prop))
      (mul_pos (pow_pos (Real.rpow_pos_of_pos hz k) 2) (pow_pos hz 3)).ne'
  obtain ⟨G, hG⟩ := antider_pos cg
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hW2 : ∀ z, W2 δ 0 0 k z = 0 := fun z => by unfold W2; linarith
  obtain ⟨η, hη, h1⟩ := h.first (U := {p : ℝ × ℝ | 0 < p.1}) hU (by rintro _ ⟨t, rfl⟩; exact h.pos t)
    (H := fun p => ((δ + p.1 * p.2) / (p.1 ^ k * p.1)) ^ 2 / 2 + G p.1) (by
      intro p hp
      have hp : 0 < p.1 := hp
      apply ContinuousAt.continuousWithinAt
      have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ k) p :=
        (dP (k := k) hp).continuousAt.comp (f := fun p : ℝ × ℝ => p.1) continuous_fst.continuousAt
      have c2 : ContinuousAt (fun p : ℝ × ℝ => G p.1) p :=
        (hG _ hp).continuousAt.comp (f := fun p : ℝ × ℝ => p.1) continuous_fst.continuousAt
      have c3 : ContinuousAt (fun p : ℝ × ℝ => (δ + p.1 * p.2) / (p.1 ^ k * p.1)) p :=
        ContinuousAt.div (f := fun p : ℝ × ℝ => δ + p.1 * p.2) (g := fun p : ℝ × ℝ => p.1 ^ k * p.1)
          (by fun_prop) (c1.mul continuous_fst.continuousAt)
          (mul_pos (Real.rpow_pos_of_pos hp k) hp).ne'
      exact ((c3.pow 2).div_const 2).add c2)
    (by
      intro φ1 φ2 s t σ hp d1 d2
      have hp : 0 < φ1 t := hp
      have hP := (Real.rpow_pos_of_pos hp k)
      have hP' := hP.ne'
      have hp' := hp.ne'
      have e1 := du_gen d1 d2 hp
      have e2 : HasDerivWithinAt (fun t => φ1 t ^ k) (k * φ1 t ^ k / φ1 t * (σ * qf (fc δ) (φ1 t) (φ2 t))) s t :=
        (dP (k := k) hp).comp_hasDerivWithinAt t d1
      have e3 : HasDerivWithinAt (fun t => G (φ1 t)) (W4 δ a0 a1 a2 0 0 k (φ1 t) / ((φ1 t ^ k) ^ 2 * φ1 t ^ 3) *
          (σ * qf (fc δ) (φ1 t) (φ2 t))) s t := (hG _ hp).comp_hasDerivWithinAt t d1
      have e4 : HasDerivWithinAt (fun t => (δ + φ1 t * φ2 t) / (φ1 t ^ k * φ1 t))
          (-(σ * W4 δ a0 a1 a2 0 0 k (φ1 t) / (φ1 t ^ k * φ1 t ^ 2))) s t := by
        refine HasDerivWithinAt.congr_deriv (e1.div (e2.mul d1) (mul_pos hP hp).ne') ?_
        simp only [hW2, qf_fc, Pi.mul_apply]
        field_simp
        ring
      refine HasDerivWithinAt.congr_deriv (((e4.pow 2).div_const 2).add e3) ?_
      simp only [qf_fc]
      norm_num
      field_simp
      ring)
    (Q := G) (q := fun z => W4 δ a0 a1 a2 0 0 k z / ((z ^ k) ^ 2 * z ^ 3)) (by
      intro z hz
      have hz0 := ((h.pos t0).trans hz.1).ne'
      have : δ + z * (-δ / z) = 0 := by field_simp; ring
      simp [this])
    (fun z hz => hG z ((h.pos t0).trans hz.1))
  obtain ⟨xg, g1, g2, g3, g4, g5⟩ := h.xg
  let z := x t0 + min η (xg - x t0) / 2
  have m0 : 0 < min η (xg - x t0) := lt_min hη (by linarith)
  have m1 := min_le_left η (xg - x t0)
  have m2 := min_le_right η (xg - x t0)
  have hz1 : x t0 < z := by simp only [z]; linarith
  obtain ⟨-, h2⟩ := h1 z ⟨hz1, by simp only [z]; linarith⟩
  have h3 := g4 z hz1.le (by simp only [z]; linarith)
  have hz0 : 0 < z := (h.pos t0).trans hz1
  exact (div_neg_of_neg_of_pos h3 (mul_pos (pow_pos (Real.rpow_pos_of_pos hz0 k) 2) (pow_pos hz0 3))).ne h2

lemma R2_d (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ -1) (z : ℝ) :
    ∃ r, HasDerivAt (R2 B C k) r z ∧ z * r - (k + 1) * R2 B C k z = W2 1 B C k z := by
  have h1' : k - 1 ≠ 0 := sub_ne_zero.2 h1
  have h2' : 1 + k ≠ 0 := by intro h; apply h2; linarith
  refine ⟨B / k + C / (k - 1) * (2 * z), ?_, ?_⟩
  · unfold R2
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id z).const_mul (B / k)).const_add _).add
      (((hasDerivAt_id z).pow 2).const_mul (C / (k - 1)))) ?_
    simp
  · simp only [R2, W2]
    field_simp
    ring

/-- proportional case -/
theorem PD.prop (h : PD 1 a0 a1 a2 B C k x y T t0 t1) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ -1) {c0 : ℝ}
    (hc : c0 ≠ 0) (hN : ∀ z, W2 1 B C k z * R2 B C k z = c0 * W4 1 a0 a1 a2 B C k z)
    (hR : ∀ z ∈ Icc (x t0) (x t1), R2 B C k z ≠ 0) :
    ∃ η > 0, ∀ z ∈ Ioo (x t0) (x t0 + η), z < x t1 ∧ W2 1 B C k z = 0 := by
  have hq : ∀ (φ1 φ2 : ℝ → ℝ) (s : Set ℝ) (t σ : ℝ), 0 < φ1 t → R2 B C k (φ1 t) ≠ 0 →
      HasDerivWithinAt φ1 (σ * qf (fc 1) (φ1 t) (φ2 t)) s t →
      HasDerivWithinAt φ2 (σ * qf (fd a0 a1 a2 B C k) (φ1 t) (φ2 t)) s t →
      HasDerivWithinAt (fun t => (1 + φ1 t * φ2 t) / R2 B C k (φ1 t))
        (-(σ * (W2 1 B C k (φ1 t) / φ1 t)) * (1 / c0 + (1 + φ1 t * φ2 t) / R2 B C k (φ1 t) +
          ((1 + φ1 t * φ2 t) / R2 B C k (φ1 t)) ^ 2)) s t := by
    intro φ1 φ2 s t σ hp hr d1 d2
    obtain ⟨r, dr, er⟩ := R2_d (B := B) (C := C) h0 h1 h2 (φ1 t)
    have e1 := du_gen d1 d2 hp
    have e2 : HasDerivWithinAt (fun t => R2 B C k (φ1 t)) (r * (σ * qf (fc 1) (φ1 t) (φ2 t))) s t :=
      dr.comp_hasDerivWithinAt t d1
    refine HasDerivWithinAt.congr_deriv (e1.div e2 hr) ?_
    have hp' := hp.ne'
    have e4 : W4 1 a0 a1 a2 B C k (φ1 t) = W2 1 B C k (φ1 t) * R2 B C k (φ1 t) / c0 := by
      rw [hN]; field_simp
    have e5 : r = (W2 1 B C k (φ1 t) + (k + 1) * R2 B C k (φ1 t)) / φ1 t := by
      rw [eq_div_iff hp']; linarith
    rw [e4, e5, qf_fc]
    field_simp
    ring
  have Rn : ∀ t, R2 B C k (x t) ≠ 0 := fun t => hR _ (h.A.rng t)
  have cR := R2_cont B C k
  have cx := h.sc.cyc.cx
  have cy := h.sc.cyc.cy
  let ζ : ℝ → ℝ := fun t => (1 + x t * y t) / R2 B C k (x t)
  have cζ : Continuous ζ := (by fun_prop : Continuous fun t => 1 + x t * y t).div (cR.comp cx) Rn
  have dζ : ∀ t, HasDerivAt ζ (-(W2 1 B C k (x t) / x t) * (1 / c0 + ζ t + ζ t ^ 2)) t := by
    intro t
    have := hq x y univ t 1 (h.pos t) (Rn t) (by rw [one_mul]; exact (h.sc.cyc.dx t).hasDerivWithinAt)
      (by rw [one_mul]; exact (h.sc.cyc.dy t).hasDerivWithinAt)
    rw [one_mul, hasDerivWithinAt_univ] at this
    exact this
  have ζ0 : ζ t0 = 0 := by
    have := h.A.u0
    rw [qf_fc] at this
    simp only [ζ, this, zero_div]
  have qne : ∀ t, 1 / c0 + ζ t + ζ t ^ 2 ≠ 0 := by
    intro t ht
    have := lin_zero (l := fun t => 1 / c0 + ζ t + ζ t ^ 2)
      (h := fun t => -(W2 1 B C k (x t) / x t) * (1 + 2 * ζ t))
      ((((W2_cont 1 B C k).comp cx).div cx (fun t => (h.pos t).ne')).neg.mul (by fun_prop))
      (fun t => by
        refine HasDerivAt.congr_deriv (((dζ t).const_add (1 / c0)).add ((dζ t).pow 2)) ?_
        push_cast; ring) ht t0
    simp only [ζ0] at this
    have h3 : 1 / c0 ≠ 0 := one_div_ne_zero hc
    apply h3; linarith
  have qpos : ∀ t, 0 < c0 * (1 / c0 + ζ t + ζ t ^ 2) := by
    intro t
    by_contra hneg
    have hneg := not_lt.1 hneg
    have cc : Continuous fun t => c0 * (1 / c0 + ζ t + ζ t ^ 2) := by fun_prop
    have e0 : c0 * (1 / c0 + ζ t0 + ζ t0 ^ 2) = 1 := by rw [ζ0]; field_simp; ring
    have := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ t0) cc.continuousOn
      ⟨hneg, by rw [e0]; exact zero_le_one⟩
    obtain ⟨s, -, hs⟩ := this
    exact (mul_ne_zero hc (qne s)) hs
  obtain ⟨m0, hm0, hm⟩ := per_pos (f := fun t => c0 * (1 / c0 + ζ t + ζ t ^ 2)) h.sc.cyc.hT (by fun_prop)
    (fun t => by simp only [ζ, h.sc.cyc.px, h.sc.cyc.py]) qpos
  have cj : Continuous fun s : ℝ => c0 * s / max (c0 * (1 / c0 + s + s ^ 2)) (m0 / 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun s =>
      ((by linarith : 0 < m0 / 2).trans_le (le_max_right _ _)).ne')
  obtain ⟨J, hJ⟩ := antider cj
  have cJ : Continuous J := continuous_iff_continuousAt.2 fun t => (hJ t).continuousAt
  let V : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ R2 B C k p.1 ≠ 0}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_ne_fun (cR.comp continuous_fst) continuous_const)
  have cz : ContinuousOn (fun p : ℝ × ℝ => (1 + p.1 * p.2) / R2 B C k p.1) V :=
    ContinuousOn.div (by fun_prop) (cR.comp continuous_fst).continuousOn (fun p hp => hp.2)
  let U : Set (ℝ × ℝ) := V ∩ (fun p : ℝ × ℝ => (1 + p.1 * p.2) / R2 B C k p.1) ⁻¹'
    {s | m0 / 2 < c0 * (1 / c0 + s + s ^ 2)}
  have hU : IsOpen U := cz.isOpen_inter_preimage hV (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨η, hη, h3⟩ := h.first (U := U) hU (by
      rintro _ ⟨t, rfl⟩
      refine ⟨⟨h.pos t, Rn t⟩, ?_⟩
      change m0 / 2 < c0 * (1 / c0 + ζ t + ζ t ^ 2)
      have := hm t
      linarith)
    (H := fun p => Real.log (R2 B C k p.1) - (k + 1) * Real.log p.1 + J ((1 + p.1 * p.2) / R2 B C k p.1)) (by
      have c1 : ContinuousOn (fun p : ℝ × ℝ => Real.log (R2 B C k p.1)) U :=
        ContinuousOn.log (cR.comp continuous_fst).continuousOn (fun p hp => hp.1.2)
      have c2 : ContinuousOn (fun p : ℝ × ℝ => Real.log p.1) U :=
        ContinuousOn.log continuous_fst.continuousOn (fun p hp => hp.1.1.ne')
      have c3 : ContinuousOn (fun p : ℝ × ℝ => J ((1 + p.1 * p.2) / R2 B C k p.1)) U :=
        cJ.comp_continuousOn (cz.mono inter_subset_left)
      exact (c1.sub (continuousOn_const.mul c2)).add c3)
    (by
      intro φ1 φ2 s t σ hp d1 d2
      have hp1 : 0 < φ1 t := hp.1.1
      have hr : R2 B C k (φ1 t) ≠ 0 := hp.1.2
      have hu : m0 / 2 < c0 * (1 / c0 + (1 + φ1 t * φ2 t) / R2 B C k (φ1 t) +
        ((1 + φ1 t * φ2 t) / R2 B C k (φ1 t)) ^ 2) := hp.2
      obtain ⟨r, dr, er⟩ := R2_d (B := B) (C := C) h0 h1 h2 (φ1 t)
      have e1 := hq φ1 φ2 s t σ hp1 hr d1 d2
      have e2 : HasDerivWithinAt (fun t => R2 B C k (φ1 t)) (r * (σ * qf (fc 1) (φ1 t) (φ2 t))) s t :=
        dr.comp_hasDerivWithinAt t d1
      have e3 := (hJ ((1 + φ1 t * φ2 t) / R2 B C k (φ1 t))).comp_hasDerivWithinAt t e1
      refine HasDerivWithinAt.congr_deriv (((e2.log hr).sub ((d1.log hp1.ne').const_mul (k + 1))).add e3) ?_
      rw [max_eq_left hu.le]
      have hp' := hp1.ne'
      have e5 : r = (W2 1 B C k (φ1 t) + (k + 1) * R2 B C k (φ1 t)) / φ1 t := by
        rw [eq_div_iff hp']; linarith
      have e6 : (1 / c0 + (1 + φ1 t * φ2 t) / R2 B C k (φ1 t) +
        ((1 + φ1 t * φ2 t) / R2 B C k (φ1 t)) ^ 2) ≠ 0 := by
        intro h; rw [h, mul_zero] at hu; linarith
      have e7 : ∀ K : ℝ, K ≠ 0 → ∀ a b : ℝ, c0 * a / (c0 * K) * (-b * K) = - (a * b) := by
        intro K hK a b; field_simp
      rw [e7 _ e6, e5, qf_fc]
      field_simp
      ring)
    (Q := fun z => Real.log (R2 B C k z) - (k + 1) * Real.log z + J 0)
    (q := fun z => W2 1 B C k z / (z * R2 B C k z)) (by
      intro z hz
      have hz0 := ((h.pos t0).trans hz.1).ne'
      have : 1 + z * (-1 / z) = 0 := by field_simp; ring
      simp [this])
    (by
      intro z hz
      have hz0 := ((h.pos t0).trans hz.1).ne'
      have hr := hR z ⟨hz.1.le, hz.2.le⟩
      obtain ⟨r, dr, er⟩ := R2_d (B := B) (C := C) h0 h1 h2 z
      refine HasDerivAt.congr_deriv (((dr.log hr).sub ((Real.hasDerivAt_log hz0).const_mul (k + 1))).add_const (J 0)) ?_
      rw [← er]
      field_simp)
  refine ⟨η, hη, fun z hz => ?_⟩
  obtain ⟨h4, h5⟩ := h3 z hz
  refine ⟨h4, ?_⟩
  have hz0 := ((h.pos t0).trans hz.1).ne'
  rcases div_eq_zero_iff.1 h5 with h6 | h6
  · exact h6
  · exact absurd h6 (mul_ne_zero hz0 (hR z ⟨hz.1.le, h4.le⟩))

end

-- part 16
lemma poly4 {n0 n1 n2 n3 n4 a b : ℝ} (hab : a < b)
    (h : ∀ z ∈ Ioo a b, n0 + n1 * z + n2 * z ^ 2 + n3 * z ^ 3 + n4 * z ^ 4 = 0) :
    ∀ z, n0 + n1 * z + n2 * z ^ 2 + n3 * z ^ 3 + n4 * z ^ 4 = 0 := by
  let P : Polynomial ℝ := Polynomial.C n0 + Polynomial.C n1 * Polynomial.X + Polynomial.C n2 * Polynomial.X ^ 2 +
    Polynomial.C n3 * Polynomial.X ^ 3 + Polynomial.C n4 * Polynomial.X ^ 4
  have hP : ∀ z, P.eval z = n0 + n1 * z + n2 * z ^ 2 + n3 * z ^ 3 + n4 * z ^ 4 := fun z => by simp [P]
  have h0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ((Ioo_infinite hab).mono fun z hz => ?_)
    change P.eval z = 0
    rw [hP]; exact h z hz
  intro z
  rw [← hP, h0, Polynomial.eval_zero]

lemma W2_refl (δ B C k z : ℝ) : W2 δ (-B) C k z = W2 δ B C k (-z) := by unfold W2; ring
lemma W4_refl (δ a0 a1 a2 B C k z : ℝ) : W4 δ a0 (-a1) a2 (-B) C k z = W4 δ a0 a1 a2 B C k (-z) := by
  unfold W4; ring
lemma R2_refl (B C k z : ℝ) : R2 (-B) C k z = R2 B C k (-z) := by unfold R2; ring

section
variable {δ a0 a1 a2 B C k : ℝ} {x y : ℝ → ℝ} {T t0 t1 : ℝ}

lemma PD.root_in (h : PD δ a0 a1 a2 B C k x y T t0 t1) {p : ℝ}
    (hn : ∀ z, 0 < z → z ≠ p → W2 δ B C k z ≠ 0) : x t0 < p ∧ p < x t1 := by
  obtain ⟨r, ⟨r1, r2⟩, r0⟩ := h.xf
  have : r = p := by
    by_contra hne
    exact hn r ((h.pos t0).trans r1) hne r0
  subst this
  exact ⟨r1, r2⟩

lemma PD.prop_false (h : PD 1 a0 a1 a2 B C k x y T t0 t1) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ -1) {c0 p : ℝ}
    (hc : c0 ≠ 0) (hN : ∀ z, W2 1 B C k z * R2 B C k z = c0 * W4 1 a0 a1 a2 B C k z)
    (hn : ∀ z, 0 < z → z ≠ p → W2 1 B C k z ≠ 0) (hz : W2 1 B C k p = 0) (hR : R2 B C k p ≠ 0) : False := by
  obtain ⟨p1, p2⟩ := h.root_in hn
  obtain ⟨xg, g1, g2, g3, g4, g5⟩ := h.xg
  have uq : ∀ z, x t0 ≤ z → z ≤ x t1 → W4 1 a0 a1 a2 B C k z = 0 → z = xg := by
    intro z hz1 hz2 hz3
    rcases lt_trichotomy z xg with e | e | e
    · exact absurd hz3 (g4 z hz1 e).ne
    · exact e
    · exact absurd hz3 (g5 z e hz2).ne'
  have ep : p = xg := uq p p1.le p2.le (by
    have := hN p
    rw [hz, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hc)
  obtain ⟨η, hη, h3⟩ := h.prop h0 h1 h2 hc hN (by
    intro z hz1 hz2
    have e1 := hN z
    rw [hz2, mul_zero] at e1
    have e2 := uq z hz1.1 hz1.2 ((mul_eq_zero.1 e1.symm).resolve_left hc)
    rw [e2, ← ep] at hz2
    exact hR hz2)
  have m0 : 0 < min η (p - x t0) := lt_min hη (by linarith)
  have m1 := min_le_left η (p - x t0)
  have m2 := min_le_right η (p - x t0)
  obtain ⟨-, h4⟩ := h3 (x t0 + min η (p - x t0) / 2) ⟨by linarith, by linarith⟩
  exact hn _ (by have := h.pos t0; linarith) (by intro h; linarith) h4

end

/-- cycles on both sides of the axis are impossible -/
theorem opp {δ a0 a1 a2 B C k : ℝ} {x y x' y' : ℝ → ℝ} {T T' t0 t1 t0' t1' : ℝ} (hδ : δ = 0 ∨ δ = 1)
    (h : PD δ a0 a1 a2 B C k x y T t0 t1) (h' : PD δ a0 (-a1) a2 (-B) C k x' y' T' t0' t1') : False := by
  obtain ⟨p, hp, p0⟩ := h.xf
  obtain ⟨q, hq, q0⟩ := h'.xf
  have hp0 : 0 < p := (h.pos t0).trans hp.1
  have hq0 : 0 < q := (h'.pos t0').trans hq.1
  have pq : p + q ≠ 0 := by positivity
  have eB : B = C * (q - p) := by
    have h1 : (p + q) * (B - C * (q - p)) = 0 := by unfold W2 at p0 q0; linear_combination q0 - p0
    have := (mul_eq_zero.1 h1).resolve_left pq
    linarith
  have eD : δ * (1 + 2 * k) = C * p * q := by unfold W2 at p0; rw [eB] at p0; linear_combination p0
  have fW : ∀ z, W2 δ B C k z = - C * (z - p) * (z + q) := fun z => by unfold W2; rw [eD, eB]; ring
  by_cases hC : C = 0
  · subst hC
    have hB : B = 0 := by rw [eB]; ring
    subst hB
    exact h.noW2 (by rw [eD]; ring)
  have hδ1 : δ = 1 := by
    rcases hδ with rfl | rfl
    · exfalso
      rw [zero_mul] at eD
      exact mul_ne_zero (mul_ne_zero hC hp0.ne') hq0.ne' eD.symm
    · rfl
  subst hδ1
  rw [one_mul] at eD
  have fW' : ∀ z, W2 1 (-B) C k z = - C * (z - q) * (z + p) := fun z => by rw [W2_refl, fW]; ring
  obtain ⟨e, he, heC⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * C < 0 := by
    rcases lt_or_gt_of_ne hC with h1 | h1
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hn : ∀ z, 0 < z → z < p → e * W2 1 B C k z < 0 := fun z hz hz' => by
    rw [fW, show e * (-C * (z - p) * (z + q)) = (e * C) * ((p - z) * (z + q)) by ring]
    exact mul_neg_of_neg_of_pos heC (mul_pos (by linarith) (by linarith))
  have hp : ∀ z, p < z → 0 < e * W2 1 B C k z := fun z hz => by
    rw [fW, show e * (-C * (z - p) * (z + q)) = -(e * C) * ((z - p) * (z + q)) by ring]
    exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hn' : ∀ z, 0 < z → z < q → e * W2 1 (-B) C k z < 0 := fun z hz hz' => by
    rw [fW', show e * (-C * (z - q) * (z + p)) = (e * C) * ((q - z) * (z + p)) by ring]
    exact mul_neg_of_neg_of_pos heC (mul_pos (by linarith) (by linarith))
  have hp' : ∀ z, q < z → 0 < e * W2 1 (-B) C k z := fun z hz => by
    rw [fW', show e * (-C * (z - q) * (z + p)) = -(e * C) * ((z - q) * (z + p)) by ring]
    exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have nz : ∀ z, 0 < z → z ≠ p → W2 1 B C k z ≠ 0 := fun z hz hne => by
    rw [fW]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hC) (sub_ne_zero.2 hne)) (by linarith)
  have nz' : ∀ z, 0 < z → z ≠ q → W2 1 (-B) C k z ≠ 0 := fun z hz hne => by
    rw [fW']; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hC) (sub_ne_zero.2 hne)) (by linarith)
  obtain ⟨m1, m2⟩ := h.root_in nz
  obtain ⟨m1', m2'⟩ := h'.root_in nz'
  have mm := h.pos t0
  have mm' := h'.pos t0'
  have wm := h.w0
  have wm' := h'.w0
  rw [W4_refl] at wm'
  have sm := hn _ mm m1
  have sm' := hn' _ mm' m1'
  rw [W2_refl] at sm'
  -- the common algebraic conclusion
  have fin : ∀ (N : ℝ → ℝ) (n0 n1 n2 n3 n4 Z : ℝ),
      (∀ z, N z = n0 + n1 * z + n2 * z ^ 2 + n3 * z ^ 3 + n4 * z ^ 4) →
      ((n0 = 0 ∧ -k = 0) ∨ (n0 = Z * (-k) ∧ n1 = Z * B)) →
      ((∃ y c, PP N (W4 1 a0 a1 a2 B C k) y c) ∨ ∃ c0, ∀ z ∈ Ioo (x t0) p, N z = c0 * W4 1 a0 a1 a2 B C k z) →
      ((∃ y c, PP (fun z => N (-z)) (fun z => W4 1 a0 a1 a2 B C k (-z)) y c) ∨
        ∃ c0, ∀ z ∈ Ioo (x' t0') q, N (-z) = c0 * W4 1 a0 a1 a2 B C k (-z)) →
      ∃ c0, ∀ z, N z = c0 * W4 1 a0 a1 a2 B C k z := by
    intro N n0 n1 n2 n3 n4 Z hN h0 s1 s2
    have hW : ∀ z, W4 1 a0 a1 a2 B C k z = -k + B * z + (C - a0) * z ^ 2 + (-a1) * z ^ 3 + (-a2) * z ^ 4 := by
      intro z; unfold W4; ring
    rcases s1 with ⟨y1, c1, P1⟩ | ⟨c0, s1⟩
    · rcases s2 with ⟨y2, c2, P2⟩ | ⟨c0, s2⟩
      · by_contra hne
        push Not at hne
        refine algC hN hW h0 (fun c hc => ?_) P1 P2
        obtain ⟨z, hz⟩ := hne c
        exact hz (by linarith [hc z])
      · refine ⟨c0, fun z => ?_⟩
        have := poly4 (n0 := n0 - c0 * (-k)) (n1 := -(n1 - c0 * B)) (n2 := n2 - c0 * (C - a0))
          (n3 := -(n3 - c0 * (-a1))) (n4 := n4 - c0 * (-a2)) m1' (fun w hw => by
            have := s2 w hw
            rw [hN, hW] at this
            linear_combination this) (-z)
        rw [hN, hW]
        linear_combination this
    · refine ⟨c0, fun z => ?_⟩
      have := poly4 (n0 := n0 - c0 * (-k)) (n1 := n1 - c0 * B) (n2 := n2 - c0 * (C - a0))
          (n3 := n3 - c0 * (-a1)) (n4 := n4 - c0 * (-a2)) m1 (fun w hw => by
            have := s1 w hw
            rw [hN, hW] at this
            linear_combination this) z
      rw [hN, hW]
      linear_combination this
  by_cases k0 : k = 0
  · subst k0
    have s1 := h.side_deg he hp0 hn hp p0 (N := fun z => z * W2 1 B C 0 z)
      (continuous_id.mul (W2_cont 1 B C 0)) (fun z hz => by simp)
    have s2 := h'.side_deg he hq0 hn' hp' q0 (N := fun z => z * W2 1 (-B) C 0 z)
      (continuous_id.mul (W2_cont 1 (-B) C 0)) (fun z hz => by simp)
    simp only [W2_refl, W4_refl] at s2
    have e1 : (W4 1 a0 (-a1) a2 (-B) C 0) = fun z => W4 1 a0 a1 a2 B C 0 (-z) := by
      funext z; exact W4_refl _ _ _ _ _ _ _ _
    rw [e1] at s2
    obtain ⟨c0, hc⟩ := fin (fun z => z * W2 1 B C 0 z) 0 1 (-B) (-C) 0 0 (fun z => by unfold W2; ring)
      (Or.inl ⟨rfl, by norm_num⟩) s1 (by
        rcases s2 with ⟨y, c, hP⟩ | ⟨c0, h3⟩
        · left
          refine ⟨y, -c, PP.neg ?_⟩
          have : (fun z => -(-z * W2 1 B C 0 (-z))) = fun z => z * W2 1 B C 0 (-z) := by funext z; ring
          simp only [this]; exact hP
        · right
          refine ⟨-c0, fun z hz => ?_⟩
          have := h3 z hz
          linear_combination - this)
    have f1 := hc (x t0)
    have f2 := hc (-x' t0')
    have g1 : 0 < (e * c0) := by
      have : (e * c0) * W4 1 a0 a1 a2 B C 0 (x t0) < 0 := by
        rw [show e * c0 * W4 1 a0 a1 a2 B C 0 (x t0) = x t0 * (e * W2 1 B C 0 (x t0)) by linear_combination - e * f1]
        exact mul_neg_of_pos_of_neg mm sm
      by_contra hh
      have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hh) wm.le
      linarith
    have g2 : 0 < (e * c0) * W4 1 a0 a1 a2 B C 0 (-x' t0') := by
      rw [show e * c0 * W4 1 a0 a1 a2 B C 0 (-x' t0') = - (x' t0' * (e * W2 1 B C 0 (-x' t0'))) by
        linear_combination - e * f2]
      exact neg_pos.2 (mul_neg_of_pos_of_neg mm' sm')
    have := mul_neg_of_pos_of_neg g1 wm'
    linarith
  by_cases k1 : k = 1
  · subst k1
    have s1 := h.side_deg he hp0 hn hp p0 (N := fun z => z ^ 2 * W2 1 B C 1 z)
      ((continuous_pow 2).mul (W2_cont 1 B C 1)) (fun z hz => by rw [Real.rpow_one]; ring)
    have s2 := h'.side_deg he hq0 hn' hp' q0 (N := fun z => z ^ 2 * W2 1 (-B) C 1 z)
      ((continuous_pow 2).mul (W2_cont 1 (-B) C 1)) (fun z hz => by rw [Real.rpow_one]; ring)
    simp only [W2_refl, W4_refl] at s2
    have e1 : (W4 1 a0 (-a1) a2 (-B) C 1) = fun z => W4 1 a0 a1 a2 B C 1 (-z) := by
      funext z; exact W4_refl _ _ _ _ _ _ _ _
    rw [e1] at s2
    obtain ⟨c0, hc⟩ := fin (fun z => z ^ 2 * W2 1 B C 1 z) 0 0 3 (-B) (-C) 0 (fun z => by unfold W2; ring)
      (Or.inr ⟨by norm_num, by norm_num⟩) s1 (by simpa only [neg_sq] using s2)
    have f0 := hc 0
    have : c0 = 0 := by unfold W4 at f0; simp at f0; linarith
    have f1 := hc (x t0)
    rw [this, zero_mul] at f1
    exact nz _ mm m1.ne ((mul_eq_zero.1 f1).resolve_left (pow_pos mm 2).ne')
  by_cases k2 : k = -1
  · subst k2
    have s1 := h.side_deg he hp0 hn hp p0 (N := fun z => W2 1 B C (-1) z)
      (W2_cont 1 B C (-1)) (fun z hz => by rw [Real.rpow_neg_one, inv_mul_cancel₀ hz.ne', one_mul])
    have s2 := h'.side_deg he hq0 hn' hp' q0 (N := fun z => W2 1 (-B) C (-1) z)
      (W2_cont 1 (-B) C (-1)) (fun z hz => by rw [Real.rpow_neg_one, inv_mul_cancel₀ hz.ne', one_mul])
    simp only [W2_refl, W4_refl] at s2
    have e1 : (W4 1 a0 (-a1) a2 (-B) C (-1)) = fun z => W4 1 a0 a1 a2 B C (-1) (-z) := by
      funext z; exact W4_refl _ _ _ _ _ _ _ _
    rw [e1] at s2
    obtain ⟨c0, hc⟩ := fin (fun z => W2 1 B C (-1) z) (-1) (-B) (-C) 0 0 (-1) (fun z => by unfold W2; ring)
      (Or.inr ⟨by norm_num, by ring⟩) s1 s2
    have f0 := hc 0
    have c1 : c0 = -1 := by unfold W4 W2 at f0; simp at f0; linarith
    have f1 := hc (x t0)
    rw [c1] at f1
    have hCn : C < 0 := by
      by_contra hh
      have := mul_nonneg (mul_nonneg (not_lt.1 hh) hp0.le) hq0.le
      linarith
    have := fW (x t0)
    have h3 : 0 < -C * (p - x t0) * (x t0 + q) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  -- the generic exponent
  have k1' : k - 1 ≠ 0 := sub_ne_zero.2 k1
  have k2' : 1 + k ≠ 0 := by intro h; apply k2; linarith
  have s1 := h.side_gen he hp0 hn hp p0 k0 k1 k2
  have s2 := h'.side_gen he hq0 hn' hp' q0 k0 k1 k2
  have e1 : (W4 1 a0 (-a1) a2 (-B) C k) = fun z => W4 1 a0 a1 a2 B C k (-z) := by
    funext z; exact W4_refl _ _ _ _ _ _ _ _
  simp only [W2_refl, W4_refl, R2_refl] at s2
  rw [e1] at s2
  obtain ⟨c0, hc⟩ := fin (fun z => W2 1 B C k z * R2 B C k z) ((1 + 2 * k) * (-(1 + 2 * k) / (1 + k)))
    ((1 + 2 * k) * (B / k) - B * (-(1 + 2 * k) / (1 + k)))
    ((1 + 2 * k) * (C / (k - 1)) - B * (B / k) - C * (-(1 + 2 * k) / (1 + k)))
    (-B * (C / (k - 1)) - C * (B / k)) (-C * (C / (k - 1))) ((1 + 2 * k) ^ 2 / (k * (k + 1)))
    (fun z => by unfold W2 R2; ring)
    (Or.inr ⟨by have : k + 1 ≠ 0 := by rwa [add_comm]
                field_simp
                ring, by have : k + 1 ≠ 0 := by rwa [add_comm]
                         field_simp
                         ring⟩) s1 s2
  have c1 : c0 ≠ 0 := by
    rintro rfl
    have f1 := hc 0
    have f2 := hc 1
    have f3 := hc (-1)
    have f4 := hc 2
    have f5 := hc (-2)
    have : C * (C / (k - 1)) = 0 := by
      unfold W2 R2 at f1 f2 f3 f4 f5
      linear_combination -(f4 - 4 * f2 + 6 * f1 - 4 * f3 + f5) / 24
    exact mul_ne_zero hC (div_ne_zero hC k1') this
  by_cases hR : R2 B C k p = 0
  · by_cases hR' : R2 (-B) C k q = 0
    · unfold R2 at hR hR'
      have hK : C * p * q ≠ 0 := mul_ne_zero (mul_ne_zero hC hp0.ne') hq0.ne'
      have h3 : q * R2 B C k p + p * R2 (-B) C k q = 0 := by unfold R2; rw [hR, hR']; ring
      have h4 : (p + q) * (-(1 + 2 * k) / (1 + k) + (C * p * q) / (k - 1)) = 0 := by
        unfold R2 at h3; linear_combination h3
      have h5 := (mul_eq_zero.1 h4).resolve_left pq
      rw [← eD] at h5 hK
      field_simp at h5
      have h6 : (1 + 2 * k) * 2 = 0 := by linear_combination h5
      exact hK (by linarith)
    · refine h'.prop_false k0 k1 k2 c1 (fun z => ?_) nz' q0 hR'
      rw [W2_refl, R2_refl, W4_refl]; exact hc (-z)
  · exact h.prop_false k0 k1 k2 c1 hc nz p0 hR

-- part 17
/-- a periodic solution of a scalar autonomous equation has a stationary time -/
lemma stat {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hd : ∀ t, HasDerivAt f (f' t) t) (hp : ∀ t, f (t + T) = f t) :
    ∃ s, f' s = 0 := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) cf.continuousOn
  have hper : Function.Periodic f T := hp
  have hmax : ∀ t, f t ≤ f s := by
    intro t
    obtain ⟨z, hz, hxz⟩ := hper.exists_mem_Ico₀ hT t
    rw [hxz]
    exact hs ⟨hz.1, hz.2.le⟩
  exact ⟨s, (IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) (hd s))⟩

section
variable {δ a0 a1 a2 B C k : ℝ} {x y x' y' : ℝ → ℝ} {T T' : ℝ}

lemma sgn_x (hδ : δ = 0 ∨ δ = 1) (h : Cyc (fc δ) (fd a0 a1 a2 B C k) x y T) :
    (∀ t, 0 < x t) ∨ ∀ t, x t < 0 := by
  have cx := h.cx
  have cy := h.cy
  have dx : ∀ t, HasDerivAt x (δ + x t * y t) t := fun t => by have := h.dx t; rwa [qf_fc] at this
  have nz : ∀ a, x a ≠ 0 := by
    intro a ha
    rcases hδ with rfl | rfl
    · have hx := lin_zero cy (fun t => HasDerivAt.congr_deriv (dx t) (by ring)) ha
      obtain ⟨s, hs⟩ := stat h.hT h.dy h.py
      exact h.ne s ⟨by rw [qf_fc, hx s]; ring, hs⟩
    · obtain ⟨Y, hY⟩ := antider cy
      have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (hY t).continuousAt
      have hm : StrictMono fun t => x t * Real.exp (-Y t) := by
        apply strictMono_of_hasDerivAt_pos (f' := fun t => Real.exp (-Y t))
        · intro t
          exact HasDerivAt.congr_deriv ((dx t).mul (hY t).neg.exp) (by rw [Pi.neg_apply]; ring)
        · intro t; exact Real.exp_pos _
      have := hm (by linarith [h.hT] : a < a + T)
      simp only [h.px, ha, zero_mul] at this
      exact lt_irrefl _ this
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
  obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b) cx.continuousOn ⟨ha, hb⟩
  exact nz s hs

lemma refl_SC (h : SC (fc δ) (fd a0 a1 a2 B C k) x y T) :
    SC (fc δ) (fd a0 (-a1) a2 (-B) C k) (fun t => -x (-t)) (fun t => -y (-t)) T := by
  have := (SC.map (c := -fc δ) (d := -fd a0 a1 a2 B C k) (c' := fc δ) (d' := fd a0 (-a1) a2 (-B) C k)
    (-1) 0 0 (-1) 0 0 (by norm_num) (fun u v => by rw [qf_neg, qf_neg, qf_fc, qf_fc]; ring)
    (fun u v => by rw [qf_neg, qf_neg, qf_fd, qf_fd]; ring)).1 _ _ _ h.rev
  simpa using this

lemma refl_dis (h : Disjoint (Enc (crv x y)) (Enc (crv x' y'))) :
    Disjoint (Enc (crv (fun t => -x (-t)) (fun t => -y (-t))))
      (Enc (crv (fun t => -x' (-t)) (fun t => -y' (-t)))) := by
  rw [← crv_rev x y, ← crv_rev x' y'] at h
  have := (SC.map (c := 0) (d := 0) (c' := 0) (d' := 0)
    (-1) 0 0 (-1) 0 0 (by norm_num) (fun u v => by simp [qf]) (fun u v => by simp [qf])).2 _ _ _ _ h
  simpa using this

theorem form1 (hδ : δ = 0 ∨ δ = 1) (h : SC (fc δ) (fd a0 a1 a2 B C k) x y T)
    (h' : SC (fc δ) (fd a0 a1 a2 B C k) x' y' T') (hd : Disjoint (Enc (crv x y)) (Enc (crv x' y'))) :
    False := by
  rcases sgn_x hδ h.cyc with s | s <;> rcases sgn_x hδ h'.cyc with s' | s'
  · exact two_same h.cyc h'.cyc fc5 (fun t => by rw [fcb]; exact s t) (fun t => by rw [fcb]; exact s' t) hd
  · obtain ⟨t0, t1, P⟩ := mkPD h s
    obtain ⟨t0', t1', P'⟩ := mkPD (refl_SC h') (fun t => neg_pos.2 (s' _))
    exact opp hδ P P'
  · obtain ⟨t0, t1, P⟩ := mkPD h' s'
    obtain ⟨t0', t1', P'⟩ := mkPD (refl_SC h) (fun t => neg_pos.2 (s _))
    exact opp hδ P P'
  · exact two_same (refl_SC h).cyc (refl_SC h').cyc fc5 (fun t => by rw [fcb]; exact neg_pos.2 (s _))
      (fun t => by rw [fcb]; exact neg_pos.2 (s' _)) (refl_dis hd)

end

def Two (c d : Fin 6 → ℝ) : Prop := ∃ x y T x' y' T', SC c d x y T ∧ SC c d x' y' T' ∧
  Disjoint (Enc (crv x y)) (Enc (crv x' y'))

lemma qf_comp (c : Fin 6 → ℝ) (α β γ δ e f : ℝ) :
    ∃ c' : Fin 6 → ℝ, ∀ X Y, qf c' X Y = qf c (α * X + β * Y + e) (γ * X + δ * Y + f) := by
  refine ⟨![c 0 + c 1 * e + c 2 * f + c 3 * e ^ 2 + c 4 * (e * f) + c 5 * f ^ 2,
    c 1 * α + c 2 * γ + 2 * c 3 * α * e + c 4 * (α * f + γ * e) + 2 * c 5 * γ * f,
    c 1 * β + c 2 * δ + 2 * c 3 * β * e + c 4 * (β * f + δ * e) + 2 * c 5 * δ * f,
    c 3 * α ^ 2 + c 4 * (α * γ) + c 5 * γ ^ 2,
    2 * c 3 * α * β + c 4 * (α * δ + β * γ) + 2 * c 5 * γ * δ,
    c 3 * β ^ 2 + c 4 * (β * δ) + c 5 * δ ^ 2], fun X Y => ?_⟩
  simp only [qf]
  simp
  ring

lemma qf_lin (c d : Fin 6 → ℝ) (a b X Y : ℝ) :
    qf (fun i => a * c i + b * d i) X Y = a * qf c X Y + b * qf d X Y := by
  simp only [qf]; ring

lemma Two.map {c d c' d' : Fin 6 → ℝ} (h : Two c d) (a b g e e1 e2 : ℝ) (hdet : a * e - b * g ≠ 0)
    (hc : ∀ u v, qf c' (a * u + b * v + e1) (g * u + e * v + e2) = a * qf c u v + b * qf d u v)
    (hd : ∀ u v, qf d' (a * u + b * v + e1) (g * u + e * v + e2) = g * qf c u v + e * qf d u v) :
    Two c' d' := by
  obtain ⟨x, y, T, x', y', T', h1, h2, h3⟩ := h
  have M := SC.map a b g e e1 e2 hdet hc hd
  exact ⟨_, _, _, _, _, _, M.1 _ _ _ h1, M.1 _ _ _ h2, M.2 _ _ _ _ h3⟩

/-- coefficients after an affine change -/
lemma coef_ex (c d : Fin 6 → ℝ) (a b g e e1 e2 r s : ℝ) (hdet : a * e - b * g ≠ 0) :
    ∃ c' : Fin 6 → ℝ, ∀ u v, qf c' (a * u + b * v + e1) (g * u + e * v + e2) = r * qf c u v + s * qf d u v := by
  let D := a * e - b * g
  have hD : D ≠ 0 := hdet
  obtain ⟨c', hc'⟩ := qf_comp (fun i => r * c i + s * d i) (e / D) (-b / D) (-g / D) (a / D)
    ((b * e2 - e * e1) / D) ((g * e1 - a * e2) / D)
  refine ⟨c', fun u v => ?_⟩
  rw [hc', qf_lin]
  have h1 : e / D * (a * u + b * v + e1) + -b / D * (g * u + e * v + e2) + (b * e2 - e * e1) / D = u := by
    field_simp; simp only [D]; ring
  have h2 : -g / D * (a * u + b * v + e1) + a / D * (g * u + e * v + e2) + (g * e1 - a * e2) / D = v := by
    field_simp; simp only [D]; ring
  rw [h1, h2]

lemma fd_all (d : Fin 6 → ℝ) : fd (d 0) (d 1) (d 3) (d 2) (d 4) (d 5) = d := by
  funext i; fin_cases i <;> simp [fd]

/-- no coefficient of the square of the second variable in the first component -/
theorem no_two5 {c d : Fin 6 → ℝ} (h : Two c d) (c5 : c 5 = 0) : False := by
  by_cases c4 : c 4 = 0
  · by_cases c2 : c 2 = 0
    · obtain ⟨x, y, T, -, -, -, h1, -, -⟩ := h
      have h1 := h1.cyc
      have hx : ∀ t, qf c (x t) (y t) = c 0 + c 1 * x t + c 3 * x t ^ 2 := fun t => by
        unfold qf; rw [c5, c4, c2]; ring
      obtain ⟨s, hs⟩ := stat h1.hT h1.dx h1.px
      have h2 := lin_zero (l := fun t => x t - x s) (h := fun t => c 1 + c 3 * (x t + x s)) (a := s)
        (by have := h1.cx; fun_prop) (fun t => by
          refine HasDerivAt.congr_deriv ((h1.dx t).sub_const (x s)) ?_
          rw [hx] at hs ⊢
          linear_combination hs) (sub_self _)
      obtain ⟨r, hr⟩ := stat h1.hT h1.dy h1.py
      refine h1.ne r ⟨?_, hr⟩
      have h3 : x r = x s := sub_eq_zero.1 (h2 r)
      rw [hx, h3, ← hx]; exact hs
    · have pos : ∀ {c d : Fin 6 → ℝ}, Two c d → c 5 = 0 → c 4 = 0 → 0 < c 2 → False := by
        intro c d h c5 c4 c2
        obtain ⟨x, y, T, x', y', T', h1, h2, h3⟩ := h
        exact two_same h1.cyc h2.cyc c5 (fun t => by rw [c4]; linarith) (fun t => by rw [c4]; linarith) h3
      rcases lt_or_gt_of_ne c2 with h2 | h2
      · obtain ⟨c', hc'⟩ := coef_ex c d 1 0 0 (-1) 0 0 1 0 (by norm_num)
        obtain ⟨d', hd'⟩ := coef_ex c d 1 0 0 (-1) 0 0 0 (-1) (by norm_num)
        have key : ∀ u v, qf c' u v = qf c u (-v) := fun u v => by
          have := hc' u (-v)
          simp only [one_mul, zero_mul, add_zero, zero_add, neg_mul, neg_neg] at this
          exact this
        have k0 := key 0 0
        have k1 := key 0 1
        have k2 := key 0 (-1)
        have k3 := key 1 0
        have k4 := key 1 1
        unfold qf at k0 k1 k2 k3 k4
        simp only [c5, c4] at k0 k1 k2 k3 k4
        exact pos (h.map 1 0 0 (-1) 0 0 (by norm_num) hc' hd') (by linarith) (by linarith) (by linarith)
      · exact pos h c5 c4 h2
  · let e' := c 1 - c 2 * c 3 / c 4
    let δ' := c 0 - c 2 * e' / c 4
    have main : ∀ s δ : ℝ, s ≠ 0 → (δ = 0 ∨ δ = 1) → s * δ' = δ → False := by
      intro s δ hs hδ hsδ
      have hdet : s * c 4 - 0 * c 3 ≠ 0 := by rw [zero_mul, sub_zero]; exact mul_ne_zero hs c4
      obtain ⟨d', hd'⟩ := coef_ex c d s 0 (c 3) (c 4) (s * (c 2 / c 4)) e' (c 3) (c 4) hdet
      have h1 : Two (fc δ) d' := h.map s 0 (c 3) (c 4) (s * (c 2 / c 4)) e' hdet (fun u v => by
        rw [qf_fc, ← hsδ]
        simp only [δ', e', qf]
        rw [c5]
        field_simp
        ring) hd'
      rw [← fd_all d'] at h1
      obtain ⟨x, y, T, x', y', T', h1, h2, h3⟩ := h1
      exact form1 hδ h1 h2 h3
    by_cases hδ : δ' = 0
    · exact main 1 0 one_ne_zero (Or.inl rfl) (by rw [hδ, mul_zero])
    · exact main (1 / δ') 1 (one_div_ne_zero hδ) (Or.inr rfl) (by field_simp)

/-- a direction at infinity -/
lemma dir_ex (c d : Fin 6 → ℝ) : ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧
    p * (d 3 * p ^ 2 + d 4 * (p * q) + d 5 * q ^ 2) - q * (c 3 * p ^ 2 + c 4 * (p * q) + c 5 * q ^ 2) = 0 := by
  let ψ : ℝ → ℝ := fun θ => Real.cos θ * (d 3 * Real.cos θ ^ 2 + d 4 * (Real.cos θ * Real.sin θ) + d 5 * Real.sin θ ^ 2)
    - Real.sin θ * (c 3 * Real.cos θ ^ 2 + c 4 * (Real.cos θ * Real.sin θ) + c 5 * Real.sin θ ^ 2)
  have cψ : Continuous ψ := by
    have := Real.continuous_cos; have := Real.continuous_sin
    fun_prop
  have e : ψ Real.pi = - ψ 0 := by simp [ψ]
  obtain ⟨θ, hθ⟩ : ∃ θ, ψ θ = 0 := by
    rcases le_total (ψ 0) 0 with h | h
    · obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ Real.pi) cψ.continuousOn
        ⟨h, by rw [e]; linarith⟩
      exact ⟨s, hs⟩
    · obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ Real.pi) (mem_univ 0) cψ.continuousOn
        ⟨by rw [e]; linarith, h⟩
      exact ⟨s, hs⟩
  exact ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ, hθ⟩

theorem no_two {c d : Fin 6 → ℝ} (h : Two c d) : False := by
  obtain ⟨p, q, h1, h2⟩ := dir_ex c d
  have hdet : -q * q - p * p ≠ 0 := by
    have : -q * q - p * p = -1 := by linear_combination -h1
    rw [this]; norm_num
  obtain ⟨c', hc'⟩ := coef_ex c d (-q) p p q 0 0 (-q) p hdet
  obtain ⟨d', hd'⟩ := coef_ex c d (-q) p p q 0 0 p q hdet
  refine no_two5 (h.map (-q) p p q 0 0 hdet hc' hd') ?_
  have k1 := hc' p q
  have k2 := hc' (-p) (-q)
  have k0 := hc' 0 0
  have e1 : p * p + q * q = 1 := by linear_combination h1
  have e2 : p * -p + q * -q = -1 := by linear_combination -h1
  have e3 : -q * p + p * q = 0 := by ring
  have e4 : -q * -p + p * -q = 0 := by ring
  simp only [e1, e2, e3, e4, mul_zero, add_zero] at k0 k1 k2
  unfold qf at k0 k1 k2
  linear_combination (k1 + k2) / 2 - k0 + h2

lemma mkSC {V : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {a : Fin 6 → ℝ × ℝ}
    (hV : ∀ x : ℝ × ℝ, V x = a 0 + x.1 • a 1 + x.2 • a 2 + x.1 ^ 2 • a 3 + (x.1 * x.2) • a 4 + x.2 ^ 2 • a 5)
    (h : (∃ period : ℝ, 0 < period ∧ Function.Periodic γ period ∧ InjOn γ (Ico 0 period)) ∧
      (∀ t, HasDerivAt γ (V (γ t)) t ∧ V (γ t) ≠ 0) ∧ SemiOf V (range γ)) :
    ∃ T, SC (fun i => (a i).1) (fun i => (a i).2) (fun t => (γ t).1) (fun t => (γ t).2) T := by
  obtain ⟨⟨T, hT, hp, hi⟩, hd, hs⟩ := h
  have hV' : V = fld (fun i => (a i).1) (fun i => (a i).2) := by
    funext p
    rw [hV]
    ext
    · simp only [fld, qf, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [fld, qf, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  refine ⟨T, ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    have := (hd t).1.hasFDerivAt.fst.hasDerivAt
    rw [hV'] at this
    simpa [fld] using this
  · intro t
    have := (hd t).1.hasFDerivAt.snd.hasDerivAt
    rw [hV'] at this
    simpa [fld] using this
  · intro t ⟨h1, h2⟩
    apply (hd t).2
    rw [hV']
    exact Prod.ext h1 h2
  · intro t; simp only [hp t]
  · intro t; simp only [hp t]
  · intro s t h1 h2 h3 h4
    have e1 : γ s = γ t := Prod.ext h3 h4
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hT s 0
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
    rw [zero_add] at hn hm
    have e2 : γ (s + n • T) = γ (t + m • T) := by rw [hp.zsmul n s, hp.zsmul m t, e1]
    have e3 := hi hn hm e2
    simp only [zsmul_eq_mul] at e3
    have e4 : t - s = ((n - m : ℤ) : ℝ) * T := by push_cast; linarith
    have e5 : 0 < ((n - m : ℤ) : ℝ) * T := by linarith
    have e6 : ((n - m : ℤ) : ℝ) * T < 1 * T := by linarith
    have e7 : (0:ℝ) < ((n - m : ℤ) : ℝ) := pos_of_mul_pos_left e5 hT.le
    have e8 : ((n - m : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_right e6 hT.le
    have e9 : 0 < n - m := by exact_mod_cast e7
    have e10 : n - m < 1 := by exact_mod_cast e8
    omega
  · rw [hV'] at hs
    exact hs

theorem final {V : ℝ × ℝ → ℝ × ℝ} {γ γ' : ℝ → ℝ × ℝ} {a : Fin 6 → ℝ × ℝ}
    (hV : ∀ x : ℝ × ℝ, V x = a 0 + x.1 • a 1 + x.2 • a 2 + x.1 ^ 2 • a 3 + (x.1 * x.2) • a 4 + x.2 ^ 2 • a 5)
    (h : (∃ period : ℝ, 0 < period ∧ Function.Periodic γ period ∧ InjOn γ (Ico 0 period)) ∧
      (∀ t, HasDerivAt γ (V (γ t)) t ∧ V (γ t) ≠ 0) ∧ SemiOf V (range γ))
    (h' : (∃ period : ℝ, 0 < period ∧ Function.Periodic γ' period ∧ InjOn γ' (Ico 0 period)) ∧
      (∀ t, HasDerivAt γ' (V (γ' t)) t ∧ V (γ' t) ≠ 0) ∧ SemiOf V (range γ'))
    (hd : Disjoint (Enc (range γ)) (Enc (range γ'))) : False := by
  obtain ⟨T, h1⟩ := mkSC hV h
  obtain ⟨T', h2⟩ := mkSC hV h'
  exact no_two ⟨_, _, _, _, _, _, h1, h2, hd⟩

end SL

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278158.main) := by
  rintro ⟨a, γ₁, γ₂, -, h1, h2, -, h3⟩
  exact SL.final (a := a) (fun _ => rfl) h1 h2 h3
