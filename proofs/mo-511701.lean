import OMAStatements.S_mo_511701
import Mathlib
open OMA.S_mo_511701

namespace OMA.Aux_mo511701

abbrev E := PiLp 1 (fun _ : Fin 3 => ℝ)

def S : Set E := {v | ∃ i : Fin 3, 0 ≤ v i ∧ ∀ k, k ≠ i → v k = 0}

lemma S_closed : IsClosed S := by
  have h : S = ⋃ i : Fin 3, ({v : E | 0 ≤ v i} ∩ ⋂ k : Fin 3, ⋂ _ : k ≠ i, {v : E | v k = 0}) := by
    ext v; simp [S]
  rw [h]
  refine isClosed_iUnion_of_finite fun i => ?_
  refine (isClosed_le continuous_const (PiLp.continuous_apply 1 _ i)).inter ?_
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_eq (PiLp.continuous_apply 1 _ k) continuous_const

abbrev X := ↥S

instance : LocallyCompactSpace X := S_closed.locallyCompactSpace

def pt (i : Fin 3) (r : ℝ) : X :=
  ⟨PiLp.single 1 i (max r 0), ⟨i, by simp [PiLp.single_eq_same], fun k hk => by simp [PiLp.single_apply, hk]⟩⟩

lemma dist_pt (i j : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (pt i r) (pt j s) = if i = j then |r - s| else r + s := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
  simp only [pt, PiLp.single_apply, Real.dist_eq, max_eq_left hr, max_eq_left hs]
  fin_cases i <;> fin_cases j <;> (simp [abs_of_nonneg, hr, hs]; try ring)

lemma decomp (x : X) : ∃ i r, 0 ≤ r ∧ x = pt i r := by
  obtain ⟨v, i, hi, hk⟩ := x
  refine ⟨i, v i, hi, ?_⟩
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  funext k
  by_cases h : k = i
  · subst h; simp [pt, max_eq_left hi]
  · simp [pt, hk k h, PiLp.single_apply, h]

lemma pt_zero (i j : Fin 3) : pt i 0 = pt j 0 := by
  have := dist_pt i j (le_refl (0:ℝ)) (le_refl (0:ℝ))
  by_cases h : i = j
  · rw [h]
  · rw [if_neg h] at this; simpa using this


lemma exists_delta (κ : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℝ, 0 < s → s < δ → (0 < κ → Real.sqrt κ * s < Real.pi) := by
  by_cases hκ : 0 < κ
  · have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    refine ⟨Real.pi / Real.sqrt κ, by positivity, fun s _ hs _ => ?_⟩
    have := (lt_div_iff₀ hq).mp hs
    linarith
  · exact ⟨1, one_pos, fun s _ _ h => absurd h hκ⟩

lemma ca_sub (κ s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : 0 < κ → Real.sqrt κ * s < Real.pi ∧ Real.sqrt κ * t < Real.pi) :
    compAngle κ s t |s - t| = 0 := by
  unfold compAngle
  split_ifs with h0 h1
  · have hne : 2 * s * t ≠ 0 := by positivity
    have : (s ^ 2 + t ^ 2 - |s - t| ^ 2) / (2 * s * t) = 1 := by
      rw [div_eq_one_iff_eq hne, sq_abs]; ring
    rw [this, Real.arccos_one]
  · obtain ⟨h1s, h1t⟩ := h h1
    have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr h1
    have hsin1 : 0 < Real.sin (Real.sqrt κ * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hq hs) h1s
    have hsin2 : 0 < Real.sin (Real.sqrt κ * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hq ht) h1t
    have hne := (mul_pos hsin1 hsin2).ne'
    have e : Real.sqrt κ * |s - t| = |Real.sqrt κ * (s - t)| := by
      rw [abs_mul, abs_of_nonneg hq.le]
    rw [e, Real.cos_abs, mul_sub, Real.cos_sub]
    have : (Real.cos (Real.sqrt κ * s) * Real.cos (Real.sqrt κ * t) +
        Real.sin (Real.sqrt κ * s) * Real.sin (Real.sqrt κ * t) -
        Real.cos (Real.sqrt κ * s) * Real.cos (Real.sqrt κ * t)) /
        (Real.sin (Real.sqrt κ * s) * Real.sin (Real.sqrt κ * t)) = 1 := by
      rw [div_eq_one_iff_eq hne]; ring
    rw [this, Real.arccos_one]
  · have hk : κ < 0 := lt_of_le_of_ne (not_lt.mp h1) h0
    have hq : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr (by linarith)
    have hsin1 : 0 < Real.sinh (Real.sqrt (-κ) * s) := Real.sinh_pos_iff.mpr (mul_pos hq hs)
    have hsin2 : 0 < Real.sinh (Real.sqrt (-κ) * t) := Real.sinh_pos_iff.mpr (mul_pos hq ht)
    have hne := (mul_pos hsin1 hsin2).ne'
    have e : Real.sqrt (-κ) * |s - t| = |Real.sqrt (-κ) * (s - t)| := by
      rw [abs_mul, abs_of_nonneg hq.le]
    rw [e, Real.cosh_abs, mul_sub, Real.cosh_sub]
    have : (Real.cosh (Real.sqrt (-κ) * s) * Real.cosh (Real.sqrt (-κ) * t) -
        (Real.cosh (Real.sqrt (-κ) * s) * Real.cosh (Real.sqrt (-κ) * t) -
        Real.sinh (Real.sqrt (-κ) * s) * Real.sinh (Real.sqrt (-κ) * t))) /
        (Real.sinh (Real.sqrt (-κ) * s) * Real.sinh (Real.sqrt (-κ) * t)) = 1 := by
      rw [div_eq_one_iff_eq hne]; ring
    rw [this, Real.arccos_one]

lemma ca_add (κ s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : 0 < κ → Real.sqrt κ * s < Real.pi ∧ Real.sqrt κ * t < Real.pi) :
    compAngle κ s t (s + t) = Real.pi := by
  unfold compAngle
  split_ifs with h0 h1
  · have hne : 2 * s * t ≠ 0 := by positivity
    have : (s ^ 2 + t ^ 2 - (s + t) ^ 2) / (2 * s * t) = -1 := by
      rw [div_eq_iff hne]; ring
    rw [this, Real.arccos_neg_one]
  · obtain ⟨h1s, h1t⟩ := h h1
    have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr h1
    have hsin1 : 0 < Real.sin (Real.sqrt κ * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hq hs) h1s
    have hsin2 : 0 < Real.sin (Real.sqrt κ * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hq ht) h1t
    have hne := (mul_pos hsin1 hsin2).ne'
    rw [mul_add, Real.cos_add]
    have : (Real.cos (Real.sqrt κ * s) * Real.cos (Real.sqrt κ * t) -
        Real.sin (Real.sqrt κ * s) * Real.sin (Real.sqrt κ * t) -
        Real.cos (Real.sqrt κ * s) * Real.cos (Real.sqrt κ * t)) /
        (Real.sin (Real.sqrt κ * s) * Real.sin (Real.sqrt κ * t)) = -1 := by
      rw [div_eq_iff hne]; ring
    rw [this, Real.arccos_neg_one]
  · have hk : κ < 0 := lt_of_le_of_ne (not_lt.mp h1) h0
    have hq : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr (by linarith)
    have hsin1 : 0 < Real.sinh (Real.sqrt (-κ) * s) := Real.sinh_pos_iff.mpr (mul_pos hq hs)
    have hsin2 : 0 < Real.sinh (Real.sqrt (-κ) * t) := Real.sinh_pos_iff.mpr (mul_pos hq ht)
    have hne := (mul_pos hsin1 hsin2).ne'
    rw [mul_add, Real.cosh_add]
    have : (Real.cosh (Real.sqrt (-κ) * s) * Real.cosh (Real.sqrt (-κ) * t) -
        (Real.cosh (Real.sqrt (-κ) * s) * Real.cosh (Real.sqrt (-κ) * t) +
        Real.sinh (Real.sqrt (-κ) * s) * Real.sinh (Real.sqrt (-κ) * t))) /
        (Real.sinh (Real.sqrt (-κ) * s) * Real.sinh (Real.sqrt (-κ) * t)) = -1 := by
      rw [div_eq_iff hne]; ring
    rw [this, Real.arccos_neg_one]

lemma ca_pos (κ s c : ℝ) (hs : 0 < s) (hc : 0 < c) (hcs : c ≤ s)
    (h : 0 < κ → Real.sqrt κ * s < Real.pi) : 0 < compAngle κ s s c := by
  unfold compAngle
  split_ifs with h0 h1
  · apply Real.arccos_pos.mpr
    rw [div_lt_one (by positivity)]
    nlinarith [mul_pos hc hc]
  · have h1s := h h1
    have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr h1
    have hsin : 0 < Real.sin (Real.sqrt κ * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hq hs) h1s
    have hcos : Real.cos (Real.sqrt κ * c) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) (y := Real.sqrt κ * c)
        (le_trans (mul_le_mul_of_nonneg_left hcs hq.le) h1s.le) (mul_pos hq hc)
      rwa [Real.cos_zero] at this
    apply Real.arccos_pos.mpr
    rw [div_lt_one (mul_pos hsin hsin)]
    nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt κ * s)]
  · have hk : κ < 0 := lt_of_le_of_ne (not_lt.mp h1) h0
    have hq : 0 < Real.sqrt (-κ) := Real.sqrt_pos.mpr (by linarith)
    have hsin : 0 < Real.sinh (Real.sqrt (-κ) * s) := Real.sinh_pos_iff.mpr (mul_pos hq hs)
    have hcosh : 1 < Real.cosh (Real.sqrt (-κ) * c) :=
      Real.one_lt_cosh.mpr (mul_pos hq hc).ne'
    apply Real.arccos_pos.mpr
    rw [div_lt_one (mul_pos hsin hsin)]
    nlinarith [Real.cosh_sq (Real.sqrt (-κ) * s)]

lemma hinge_of_const {Y : Type} [MetricSpace Y] (κ : ℝ) (γ₁ γ₂ : ℝ → Y) (θ ε : ℝ) (hε : 0 < ε)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) ε, ∀ t ∈ Set.Ioo (0:ℝ) ε,
      compAngle κ s t (dist (γ₁ s) (γ₂ t)) = θ) : HasHingeAngle κ γ₁ γ₂ θ := by
  unfold HasHingeAngle
  refine tendsto_const_nhds.congr' ?_
  have hm : Set.Ioo (0:ℝ) ε ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hε
  filter_upwards [Filter.prod_mem_prod hm hm] with q hq
  exact (h q.1 hq.1 q.2 hq.2).symm

noncomputable def geo (i j : Fin 3) (a : ℝ) (s : ℝ) : X := if s ≤ a then pt i (a - s) else pt j (s - a)

lemma geo_dist {i j : Fin 3} (hij : i ≠ j) {a : ℝ} (ha : 0 ≤ a) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : dist (geo i j a s) (geo i j a t) = |s - t| := by
  unfold geo
  by_cases h1 : s ≤ a <;> by_cases h2 : t ≤ a
  · rw [if_pos h1, if_pos h2, dist_pt _ _ (by linarith) (by linarith), if_pos rfl,
      show a - s - (a - t) = -(s - t) by ring, abs_neg]
  · push Not at h2
    rw [if_pos h1, if_neg (not_le.mpr h2), dist_pt _ _ (by linarith) (by linarith), if_neg hij]
    have : |s - t| = t - s := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [this]; ring
  · push Not at h1
    rw [if_neg (not_le.mpr h1), if_pos h2, dist_pt _ _ (by linarith) (by linarith), if_neg hij.symm]
    have : |s - t| = s - t := abs_of_nonneg (by linarith)
    rw [this]; ring
  · push Not at h1 h2
    rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), dist_pt _ _ (by linarith) (by linarith),
      if_pos rfl, show s - a - (t - a) = s - t by ring]

lemma geo_isGeodesic {i j : Fin 3} (hij : i ≠ j) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) :
    IsGeodesicFrom (pt i a) (geo i j a) L := by
  refine ⟨hL, ?_, fun s hs t ht => geo_dist hij ha hs.1 ht.1⟩
  simp [geo, ha]

lemma geodesicSpace : IsGeodesicSpace X := by
  intro x y hxy
  obtain ⟨i, a, ha, rfl⟩ := decomp x
  obtain ⟨j, b, hb, rfl⟩ := decomp y
  have hL : 0 < dist (pt i a) (pt j b) := dist_pos.mpr hxy
  by_cases hij : i = j
  · subst hij
    rw [dist_pt _ _ ha hb, if_pos rfl] at hL ⊢
    by_cases hab : a ≤ b
    · refine ⟨fun s => pt i (a + s), ⟨hL, by simp, fun s hs t ht => ?_⟩, ?_⟩
      · rw [dist_pt _ _ (by linarith [hs.1]) (by linarith [ht.1]), if_pos rfl]
        congr 1; ring
      · show pt i (a + |a - b|) = pt i b
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]; congr 1; ring
    · push Not at hab
      have hL' : |a - b| = a - b := abs_of_nonneg (by linarith)
      rw [hL'] at hL ⊢
      refine ⟨fun s => pt i (a - s), ⟨hL, by simp, fun s hs t ht => ?_⟩, ?_⟩
      · rw [dist_pt _ _ (by linarith [hs.2]) (by linarith [ht.2]), if_pos rfl,
          show a - s - (a - t) = -(s - t) by ring, abs_neg]
      · show pt i (a - (a - b)) = pt i b
        congr 1; ring
  · rw [dist_pt _ _ ha hb, if_neg hij] at hL ⊢
    refine ⟨geo i j a, geo_isGeodesic hij ha hL, ?_⟩
    unfold geo
    split_ifs with h
    · have : b = 0 := by linarith
      subst this
      rw [show a - (a + 0) = 0 by ring]
      exact pt_zero i j
    · rw [show a + b - a = b by ring]

lemma geoA {i : Fin 3} {a : ℝ} (ha : 0 < a) {γ : ℝ → X} {L : ℝ}
    (hg : IsGeodesicFrom (pt i a) γ L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ L ∧ ε ≤ a ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Set.Ioo 0 ε, γ s = pt i (a + σ * s) := by
  obtain ⟨hL, h0, hd⟩ := hg
  refine ⟨min a L, lt_min ha hL, min_le_right _ _, min_le_left _ _, ?_⟩
  have key : ∀ s ∈ Set.Ioo 0 (min a L), γ s = pt i (a + s) ∨ γ s = pt i (a - s) := by
    intro s hs
    have hsa : s < a := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hsL : s < L := lt_of_lt_of_le hs.2 (min_le_right _ _)
    obtain ⟨j, ρ, hρ, hγ⟩ := decomp (γ s)
    have hd1 := hd s ⟨hs.1.le, hsL.le⟩ 0 ⟨le_refl _, hL.le⟩
    rw [h0, hγ, dist_pt _ _ hρ ha.le] at hd1
    simp only [sub_zero, abs_of_pos hs.1] at hd1
    by_cases hji : j = i
    · rw [if_pos hji] at hd1
      rw [hji] at hγ
      rcases (abs_eq hs.1.le).mp hd1 with h | h
      · left; rw [hγ]; congr 1; linarith
      · right; rw [hγ]; congr 1; linarith
    · rw [if_neg hji] at hd1; linarith
  by_cases hex : ∃ s ∈ Set.Ioo 0 (min a L), γ s = pt i (a + s)
  · obtain ⟨s, hs, hsγ⟩ := hex
    refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
    rcases key t ht with h | h
    · rw [h]; congr 1; ring
    · exfalso
      have hsa : s < a := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hta : t < a := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have := hd s ⟨hs.1.le, (lt_of_lt_of_le hs.2 (min_le_right _ _)).le⟩ t
        ⟨ht.1.le, (lt_of_lt_of_le ht.2 (min_le_right _ _)).le⟩
      rw [hsγ, h, dist_pt _ _ (by linarith [hs.1]) (by linarith), if_pos rfl,
        show a + s - (a - t) = s + t by ring] at this
      rw [abs_of_pos (by linarith [hs.1, ht.1])] at this
      rcases abs_cases (s - t) with h' | h' <;> linarith [hs.1, ht.1]
  · push Not at hex
    refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
    rcases key t ht with h | h
    · exact absurd h (hex t ht)
    · rw [h]; congr 1; ring

lemma geoB {i : Fin 3} {γ : ℝ → X} {L : ℝ} (hg : IsGeodesicFrom (pt i 0) γ L) :
    ∃ j : Fin 3, ∀ s ∈ Set.Ioo 0 L, γ s = pt j s := by
  obtain ⟨hL, h0, hd⟩ := hg
  have h1 : ∀ s ∈ Set.Ioo 0 L, ∃ j, γ s = pt j s := by
    intro s hs
    obtain ⟨j, ρ, hρ, hγ⟩ := decomp (γ s)
    have hd1 := hd s ⟨hs.1.le, hs.2.le⟩ 0 ⟨le_refl _, hL.le⟩
    rw [h0, hγ, dist_pt _ _ hρ (le_refl _)] at hd1
    simp only [sub_zero, add_zero, abs_of_pos hs.1, abs_of_nonneg hρ, ite_self] at hd1
    exact ⟨j, by rw [hγ, hd1]⟩
  choose! j hj using h1
  have hconst : ∀ s ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 L, j s = j t := by
    intro s hs t ht
    by_contra hne
    have := hd s ⟨hs.1.le, hs.2.le⟩ t ⟨ht.1.le, ht.2.le⟩
    rw [hj s hs, hj t ht, dist_pt _ _ hs.1.le ht.1.le, if_neg hne] at this
    rcases abs_cases (s - t) with h' | h' <;> linarith [hs.1, ht.1]
  refine ⟨j (L/2), fun s hs => ?_⟩
  rw [hj s hs, hconst s hs (L/2) ⟨by linarith [hL], by linarith [hL]⟩]

lemma dich {p : X} {γ₁ γ₂ : ℝ → X} {L₁ L₂ : ℝ} (h1 : IsGeodesicFrom p γ₁ L₁)
    (h2 : IsGeodesicFrom p γ₂ L₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ L₁ ∧ ε ≤ L₂ ∧
      ((∀ s ∈ Set.Ioo 0 ε, ∀ t ∈ Set.Ioo 0 ε, dist (γ₁ s) (γ₂ t) = |s - t|) ∨
       (∀ s ∈ Set.Ioo 0 ε, ∀ t ∈ Set.Ioo 0 ε, dist (γ₁ s) (γ₂ t) = s + t)) := by
  obtain ⟨i, a, ha, rfl⟩ := decomp p
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    obtain ⟨j₁, hj₁⟩ := geoB h1
    obtain ⟨j₂, hj₂⟩ := geoB h2
    refine ⟨min L₁ L₂, lt_min h1.1 h2.1, min_le_left _ _, min_le_right _ _, ?_⟩
    have m1 : ∀ s ∈ Set.Ioo 0 (min L₁ L₂), s ∈ Set.Ioo 0 L₁ :=
      fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have m2 : ∀ s ∈ Set.Ioo 0 (min L₁ L₂), s ∈ Set.Ioo 0 L₂ :=
      fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    by_cases hj : j₁ = j₂
    · left; intro s hs t ht
      rw [hj₁ s (m1 s hs), hj₂ t (m2 t ht), dist_pt _ _ hs.1.le ht.1.le, if_pos hj]
    · right; intro s hs t ht
      rw [hj₁ s (m1 s hs), hj₂ t (m2 t ht), dist_pt _ _ hs.1.le ht.1.le, if_neg hj]
  · obtain ⟨ε₁, he1, hL1, ha1, σ₁, hσ₁, hs1⟩ := geoA hpos h1
    obtain ⟨ε₂, he2, hL2, ha2, σ₂, hσ₂, hs2⟩ := geoA hpos h2
    refine ⟨min ε₁ ε₂, lt_min he1 he2, (min_le_left _ _).trans hL1,
      (min_le_right _ _).trans hL2, ?_⟩
    have key : ∀ s ∈ Set.Ioo 0 (min ε₁ ε₂), ∀ t ∈ Set.Ioo 0 (min ε₁ ε₂),
        dist (γ₁ s) (γ₂ t) = |σ₁ * s - σ₂ * t| := by
      intro s hs t ht
      have hs' : s ∈ Set.Ioo 0 ε₁ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have ht' : t ∈ Set.Ioo 0 ε₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      have sa : s < a := lt_of_lt_of_le hs'.2 ha1
      have ta : t < a := lt_of_lt_of_le ht'.2 ha2
      have n1 : 0 ≤ a + σ₁ * s := by rcases hσ₁ with h | h <;> rw [h] <;> linarith [hs.1]
      have n2 : 0 ≤ a + σ₂ * t := by rcases hσ₂ with h | h <;> rw [h] <;> linarith [ht.1]
      rw [hs1 s hs', hs2 t ht', dist_pt _ _ n1 n2, if_pos rfl]
      congr 1; ring
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
    · left; intro s hs t ht
      rw [key s hs t ht]; congr 1; ring
    · right; intro s hs t ht
      rw [key s hs t ht, abs_of_nonneg (by linarith [hs.1, ht.1])]; ring
    · right; intro s hs t ht
      rw [key s hs t ht, abs_of_nonpos (by linarith [hs.1, ht.1])]; ring
    · left; intro s hs t ht
      rw [key s hs t ht, show -1 * s - -1 * t = -(s - t) by ring, abs_neg]

lemma pointwise (κ : ℝ) : PointwiseHingeComparison κ X := by
  intro p γ₁ γ₂ L₁ L₂ h1 h2
  obtain ⟨ε, hε, hL1, hL2, hd⟩ := dich h1 h2
  obtain ⟨δ, hδ, hδs⟩ := exists_delta κ
  have hm : 0 < min ε δ := lt_min hε hδ
  have mono : ∀ s ∈ Set.Ioo (0:ℝ) (min ε δ), s ∈ Set.Ioo (0:ℝ) ε :=
    fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have cond : ∀ s ∈ Set.Ioo (0:ℝ) (min ε δ), (0 < κ → Real.sqrt κ * s < Real.pi) :=
    fun s hs => hδs s hs.1 (lt_of_lt_of_le hs.2 (min_le_right _ _))
  rcases hd with hd | hd
  · have hc : ∀ s ∈ Set.Ioo (0:ℝ) (min ε δ), ∀ t ∈ Set.Ioo (0:ℝ) (min ε δ),
        compAngle κ s t (dist (γ₁ s) (γ₂ t)) = 0 := by
      intro s hs t ht
      rw [hd s (mono s hs) t (mono t ht)]
      exact ca_sub κ s t hs.1 ht.1 (fun hk => ⟨cond s hs hk, cond t ht hk⟩)
    exact ⟨0, hinge_of_const κ γ₁ γ₂ 0 _ hm hc, min ε δ, hm, (min_le_left _ _).trans hL1,
      (min_le_left _ _).trans hL2, fun s hs t ht => (hc s hs t ht).le⟩
  · have hc : ∀ s ∈ Set.Ioo (0:ℝ) (min ε δ), ∀ t ∈ Set.Ioo (0:ℝ) (min ε δ),
        compAngle κ s t (dist (γ₁ s) (γ₂ t)) = Real.pi := by
      intro s hs t ht
      rw [hd s (mono s hs) t (mono t ht)]
      exact ca_add κ s t hs.1 ht.1 (fun hk => ⟨cond s hs hk, cond t ht hk⟩)
    exact ⟨Real.pi, hinge_of_const κ γ₁ γ₂ _ _ hm hc, min ε δ, hm, (min_le_left _ _).trans hL1,
      (min_le_left _ _).trans hL2, fun s hs t ht => (hc s hs t ht).le⟩


theorem final : ∀ κ : ℝ, ¬ (∀ (Y : Type) [MetricSpace Y] [LocallyCompactSpace Y],
      IsGeodesicSpace Y → PointwiseHingeComparison κ Y → UniformLocalHingeComparison κ Y) := by
  intro κ hall
  have hU0 := hall X geodesicSpace (pointwise κ)
  obtain ⟨U, hUo, hp0, ε, hε, hU⟩ := hU0 (pt 0 0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo _ hp0
  obtain ⟨δ, hδ, hδs⟩ := exists_delta κ
  have ha : 0 < min (min (ε / 2) (r / 2)) (δ / 2) := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  generalize hadef : min (min (ε / 2) (r / 2)) (δ / 2) = a at ha
  have ha1 : a ≤ ε / 2 := by rw [← hadef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : a ≤ r / 2 := by rw [← hadef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have ha3 : a ≤ δ / 2 := by rw [← hadef]; exact min_le_right _ _
  have hpU : pt 0 a ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_pt _ _ ha.le le_rfl, if_pos rfl, sub_zero, abs_of_pos ha]
    linarith
  have hin : ∀ j : Fin 3, j ≠ 0 → ∀ s ∈ Set.Icc (0:ℝ) (2 * a), geo 0 j a s ∈ U := by
    intro j hj s hs
    apply hball
    rw [Metric.mem_ball]
    unfold geo
    split_ifs with h
    · rw [dist_pt _ _ (by linarith) le_rfl, if_pos rfl, sub_zero, abs_of_nonneg (by linarith)]
      linarith [hs.1]
    · push Not at h
      rw [dist_pt _ _ (by linarith) le_rfl, if_neg hj]
      linarith [hs.2]
  have hg1 := geo_isGeodesic (i := 0) (j := 1) (by decide) (a := a) (L := 2 * a) ha.le (by linarith)
  have hg2 := geo_isGeodesic (i := 0) (j := 2) (by decide) (a := a) (L := 2 * a) ha.le (by linarith)
  have hθ : HasHingeAngle κ (geo 0 1 a) (geo 0 2 a) 0 := by
    apply hinge_of_const κ _ _ 0 a ha
    intro s hs t ht
    have e1 : geo 0 1 a s = pt 0 (a - s) := by simp [geo, hs.2.le]
    have e2 : geo 0 2 a t = pt 0 (a - t) := by simp [geo, ht.2.le]
    rw [e1, e2, dist_pt _ _ (by linarith [hs.2]) (by linarith [ht.2]), if_pos rfl,
      show a - s - (a - t) = -(s - t) by ring, abs_neg]
    exact ca_sub κ s t hs.1 ht.1
      (fun hk => ⟨hδs s hs.1 (by linarith [hs.2]) hk, hδs t ht.1 (by linarith [ht.2]) hk⟩)
  have hs : (3 * a / 2) ∈ Set.Ioo (0:ℝ) (min ε (2 * a)) :=
    ⟨by linarith, lt_min (by linarith) (by linarith)⟩
  have hmain := hU (pt 0 a) hpU (geo 0 1 a) (geo 0 2 a) (2 * a) (2 * a) 0 hg1 hg2
    (hin 1 (by decide)) (hin 2 (by decide)) hθ (3 * a / 2) hs (3 * a / 2) hs
  have e1 : geo 0 1 a (3 * a / 2) = pt 1 (3 * a / 2 - a) := by
    simp only [geo]; rw [if_neg (by linarith)]
  have e2 : geo 0 2 a (3 * a / 2) = pt 2 (3 * a / 2 - a) := by
    simp only [geo]; rw [if_neg (by linarith)]
  rw [e1, e2, dist_pt _ _ (by linarith) (by linarith), if_neg (by decide),
    show 3 * a / 2 - a + (3 * a / 2 - a) = a by ring] at hmain
  have := ca_pos κ (3 * a / 2) a (by linarith) ha (by linarith)
    (fun hk => hδs _ (by linarith) (by linarith) hk)
  linarith

end OMA.Aux_mo511701

theorem OMA.solution : type_of% @OMA.S_mo_511701.main := OMA.Aux_mo511701.final
