import OMAStatements.S_mo_454541
import Mathlib

/-!
The Gaussian first-chaos estimate gives a position with controlled primal and
polar gauges. An eighth-moment estimate and the mean support bound from
Brunn–Minkowski control the volume of the polar truncation.
-/

namespace Mo454541Proof

open OMA.S_mo_454541 MeasureTheory Set Metric Filter
open scoped Pointwise Topology RealInnerProductSpace

variable {d : ℕ} {K L : Set (Euclidean d)}

/-
The Brunn–Minkowski and Prékopa–Leindler proofs in the following namespace
are adapted from Jonathan Ho, https://github.com/hojonathanho/isoperimetric,
under the Apache License, Version 2.0. The adaptations update Mathlib calls.
-/
namespace VolumeInequality

lemma biSup_add_biSup
    {ι κ : Sort*}
    {p : ι → Prop} {q : κ → Prop} (hp : ∃ i, p i) (hq : ∃ j, q j)
    {f : ι → ENNReal} {g : κ → ENNReal} :
    (⨆ i, ⨆ _ : p i, f i) + (⨆ j, ⨆ _ : q j, g j) =
    (⨆ i, ⨆ j, ⨆ _ : p i, ⨆ _ : q j, f i + g j) := by
  apply le_antisymm
  · calc
      (⨆ x, ⨆ _ : p x, f x) + (⨆ y, ⨆ _ : q y, g y)
          = ⨆ x, ⨆ _ : p x, (f x + (⨆ y, ⨆ _ : q y, g y)) := by apply ENNReal.biSup_add' hp
      _ ≤ (⨆ x, ⨆ y, ⨆ _ : p x, ⨆ _ : q y, f x + g y) := by
        apply iSup₂_le
        intro x hx
        calc
          f x + (⨆ y, ⨆ _ : q y, g y) = ⨆ y, ⨆ _ : q y, (f x + g y) := by
            apply ENNReal.add_biSup' hq
          _ ≤ ⨆ x, ⨆ _ : p x, (⨆ y, ⨆ _ : q y, (f x + g y)) := by
            apply le_iSup₂ x hx
          _ = ⨆ x, ⨆ y, ⨆ _ : p x, ⨆ _ : q y, (f x + g y) := by
            apply iSup_congr; intro; exact iSup_comm
  simp only [iSup_le_iff]
  intro i j hi hj
  calc
    f i + g j ≤ (⨆ i, ⨆ (_ : p i), f i) + g j := by gcongr; apply le_iSup₂ i hi
    _ ≤ (⨆ i, ⨆ (_ : p i), f i) + ⨆ j, ⨆ (_ : q j), g j := by gcongr; apply le_iSup₂ j hj

lemma iSup_nonzero_of_nonzero {f : ℝ → ENNReal} (hf_nonzero : f ≠ 0) : iSup f ≠ 0 := by
  intro h
  apply hf_nonzero
  ext x
  simpa using le_iSup f x |>.trans_eq h

lemma iSup_min_nat (a : ENNReal) : ⨆ (n : ℕ), min a n = a := by
  apply iSup_eq_of_forall_le_of_forall_lt_exists_gt (by simp)
  intro w hw
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hw.trans_le le_top).ne
  exact ⟨n, by simp_all⟩

lemma iSup_min_nat_ne_top {ι : Sort*} (n : ℕ) (f : ι → ENNReal) :
    iSup (fun x ↦ min (f x) n) ≠ ⊤ := by
  apply ne_of_lt
  rw [iSup_lt_iff]
  use n
  exact ⟨ENNReal.natCast_lt_top n, fun x ↦ min_le_right (f x) ↑n⟩

lemma iSup_rpow_of_pos {ι : Sort*} {r : ℝ} (hr : r > 0) (f : ι → ENNReal) :
    (⨆ (i : ι), f i) ^ r = ⨆ (i : ι), f i ^ r :=
  (ENNReal.orderIsoRpow r hr).map_iSup f



open MeasureTheory Set
open scoped Pointwise

lemma brunn_minkowski_1d_compact
    {A B C : Set ℝ}
    (h : A + B ⊆ C)
    (hA_nonempty : A.Nonempty) (hA_compact : IsCompact A)
    (hB_nonempty : B.Nonempty) (hB_compact : IsCompact B)
    : volume A + volume B ≤ volume C := by
  let A' := A + {-sSup A}
  let B' := B + {-sInf B}
  have h_inter_zero : A' ∩ B' = {0} := by
    ext x
    simp only [add_singleton, image_add_right, neg_neg, mem_inter_iff, mem_preimage,
      mem_singleton_iff, A', B']
    constructor
    · intro ⟨ha, hb⟩
      exact le_antisymm
        (nonpos_of_add_le_left (le_csSup hA_compact.bddAbove ha))
        (nonneg_of_le_add_left (csInf_le hB_compact.bddBelow hb))
    · intro hx
      simp only [hx, zero_add]
      exact ⟨hA_compact.sSup_mem hA_nonempty, hB_compact.sInf_mem hB_nonempty⟩
  calc
    volume C ≥ volume (A + B) := measure_mono h
    _ = volume (A + B + {-sSup A} + {-sInf B}) := by simp
    _ = volume (A' + B') := by
      congr 1; nth_rw 2 [add_assoc]; nth_rw 3 [add_comm]; rw [← add_assoc]; rw [add_assoc]
    _ ≥ volume (A' ∪ B') := by
      apply measure_mono
      rw [union_subset_iff]
      have h_zero_in_inter : 0 ∈ A' ∩ B' := by simp [h_inter_zero]
      exact ⟨subset_add_left A' h_zero_in_inter.2, subset_add_right B' h_zero_in_inter.1⟩
    _ = volume (A' ∪ B') + volume (A' ∩ B') := by simp [h_inter_zero]
    _ = volume A' + volume B' := by
      rw [measure_union_add_inter]
      exact (hB_compact.add isCompact_singleton).measurableSet
    _ = volume A + volume B := by simp [A', B']

lemma brunn_minkowski_1d_infinite
    {A B C : Set ℝ} (ha : volume A = ⊤) (hb : B.Nonempty) (hc : A + B ⊆ C) :
    volume A + volume B ≤ volume C := calc
  volume A + volume B = volume (A + {hb.some}) := by simp [ha]  -- since both sides = ⊤
  _ ≤ volume (A + B) := measure_mono (add_subset_add_left (singleton_subset_iff.mpr hb.some_mem))
  _ ≤ volume C := measure_mono hc

lemma brunn_minkowski_1d
    {A B C : Set ℝ}
    (h : A + B ⊆ C)
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    : volume A + volume B ≤ volume C := by

  by_cases hvolAfinite : volume A = ⊤
  · exact brunn_minkowski_1d_infinite hvolAfinite hB_nonempty h
  by_cases hvolBfinite : volume B = ⊤
  · rw [add_comm] at ⊢ h
    exact brunn_minkowski_1d_infinite hvolBfinite hA_nonempty h

  rw [hA_measurable.measure_eq_iSup_isCompact_of_ne_top hvolAfinite,
    hB_measurable.measure_eq_iSup_isCompact_of_ne_top hvolBfinite]

  have combine_sup_conditions {A : Set ℝ} :
      (⨆ K, ⨆ (_ : K ⊆ A), ⨆ (_ : IsCompact K), volume K) =
      (⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K), volume K) := by
    simp only [iSup_and]
  simp only [combine_sup_conditions]

  have sup_vol_eq_sup_nonempty_vol {A : Set ℝ} :
      ⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K), volume K =
      ⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty), volume K := by
    apply le_antisymm
    · apply iSup_le; intro K
      apply iSup_le; intro hK
      by_cases h : K.Nonempty
      · apply le_iSup₂_of_le K (by simp [hK, h])
        exact le_refl (volume K)
      rw [not_nonempty_iff_eq_empty] at h
      simp [h]
    apply iSup_le; intro K
    apply iSup_le; intro hK
    apply le_iSup₂_of_le K
    · exact le_refl (volume K)
    simp [hK]
  simp only [sup_vol_eq_sup_nonempty_vol]

  have combine_sups :
      (⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty), volume K)
      + (⨆ L, ⨆ (_ : L ⊆ B ∧ IsCompact L ∧ L.Nonempty), volume L)
      = ⨆ K, ⨆ L,
        ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty),
        ⨆ (_ : L ⊆ B ∧ IsCompact L ∧ L.Nonempty),
        volume K + volume L :=
    biSup_add_biSup
      (by use {hA_nonempty.some}; simp [hA_nonempty.some_mem])
      (by use {hB_nonempty.some}; simp [hB_nonempty.some_mem])
  rw [combine_sups]

  apply iSup_le; intro K; apply iSup_le; intro L
  apply iSup_le; intro ⟨hKsubA, hKcompact, hKnonempty⟩
  apply iSup_le; intro ⟨hLsubA, hLcompact, hLnonempty⟩
  have hKplusLsubC : K + L ⊆ C := calc
    K + L ⊆ A + L := add_subset_add_right hKsubA
    _ ⊆ A + B := add_subset_add_left hLsubA
    _ ⊆ C := h
  exact brunn_minkowski_1d_compact hKplusLsubC hKnonempty hKcompact hLnonempty hLcompact

lemma vol_superlevelset_measurable (f : ℝ → ENNReal)
    : Measurable (fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}) := by
  apply Antitone.measurable
  intro a b hab
  apply measure_mono
  simp only [ofPred_subset_ofPred]
  intro z hz
  calc
    ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hab
    _ ≤ f z := hz

lemma layercake {f : ℝ → ENNReal} (hf_measurable : Measurable f) :
    ∫⁻ (x : ℝ), f x = ∫⁻ (t : ℝ) in Ioi 0, volume {x : ℝ | ENNReal.ofReal t ≤ f x} := by
  let ind (x t : ℝ) : ENNReal := if ENNReal.ofReal t ≤ f x then 1 else 0
  calc
    ∫⁻ (x : ℝ), f x = ∫⁻ (x : ℝ), ∫⁻ (t : ℝ) in Ioi 0, ind x t := by
      congr; ext x; symm
      calc
        ∫⁻ (t : ℝ) in Ioi 0, ind x t
            = ∫⁻ (t : ℝ) in Ioi 0, {t : ℝ | ENNReal.ofReal t ≤ f x}.indicator 1 t := by
          simp [ind, indicator]
        _ = ∫⁻ (t : ℝ) in {t : ℝ | ENNReal.ofReal t ≤ f x} ∩ (Ioi 0), 1 := by
          apply setLIntegral_indicator
          exact measurableSet_le ENNReal.measurable_ofReal measurable_const
        _ = volume {t : ℝ | ENNReal.ofReal t ≤ f x ∧ 0 < t} := by apply setLIntegral_one
        _ = f x := by
          by_cases hinf : f x = ⊤
          · simp only [hinf, le_top, true_and]; exact Real.volume_Ioi
          calc
            volume {t | ENNReal.ofReal t ≤ f x ∧ 0 < t}
                = volume {t | t ≤ (f x).toReal ∧ 0 < t} := by
              congr; ext t; simp only [and_congr_left_iff]; intro
              exact ENNReal.ofReal_le_iff_le_toReal hinf
            _ = volume (Ioc 0 (f x).toReal) := by congr; aesop
            _ = ENNReal.ofReal (f x).toReal := by simp
            _ = f x := ENNReal.ofReal_toReal_eq_iff.mpr hinf
    _ = ∫⁻ (t : ℝ) in Ioi 0, ∫⁻ (x : ℝ), ind x t := by
      apply lintegral_lintegral_swap
      exact Measurable.aemeasurable <|
        Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
    _ = ∫⁻ (t : ℝ) in Ioi 0, volume {x : ℝ | ENNReal.ofReal t ≤ f x} := by
      congr; ext t
      calc
        ∫⁻ (x : ℝ), ind x t = ∫⁻ (x : ℝ), {x : ℝ | ENNReal.ofReal t ≤ f x}.indicator 1 x := by
          simp [ind, indicator]
        _ = ∫⁻ (x : ℝ) in {x : ℝ | ENNReal.ofReal t ≤ f x}, 1 := by
          apply lintegral_indicator
          exact measurableSet_le measurable_const hf_measurable
        _ = volume {x | ENNReal.ofReal t ≤ f x} := by apply setLIntegral_one

lemma lintegral_eq_vol_superlevelset_lintegral_01
    {f : ℝ → ENNReal} (hf_bound : f ≤ 1) (hf_measurable : Measurable f)
    : ∫⁻ x, f x = ∫⁻ t in Ioo 0 1, (fun t ↦ volume {x | ENNReal.ofReal t ≤ f x}) t := by
  let vf := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}
  calc
    ∫⁻ x, f x = ∫⁻ t in Ioi 0, vf t := layercake hf_measurable
    _ = ∫⁻ t in (Ioo 0 1 ∪ Ici 1), vf t := by simp
    _ = (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ici 1, vf t) :=
      lintegral_union measurableSet_Ici (by simp [disjoint_left])
    _ = ∫⁻ t in Ioo 0 1, vf t := by
      suffices ∫⁻ t in Ici 1, vf t = 0 by simp [this]
      rw [setLIntegral_eq_zero_iff measurableSet_Ici (vol_superlevelset_measurable f)]
      suffices ∀ x : ℝ, x ∈ Ioi 1 → volume {x_1 | ENNReal.ofReal x ≤ f x_1} = 0 by
        apply ae_of_mem_of_ae_of_mem_inter_Ioo; intros; filter_upwards; intro c _
        simp_all only [mem_Ioi, mem_Ici, mem_inter_iff, mem_Ioo]
        exact this c (by linarith)
      intro a ha
      suffices {x | ENNReal.ofReal a ≤ f x} = ∅ by rw [this]; exact measure_empty
      apply eq_empty_of_forall_notMem
      intro x hx
      have : 1 < f x := calc
        1 < ENNReal.ofReal a := ENNReal.one_lt_ofReal.mpr ha
        _ ≤ f x := hx
      exact absurd this (not_lt.mpr (hf_bound x))

lemma weighted_amgm {θ a b : ℝ} (hθ : 0 < θ ∧ θ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    : ((1-θ)^(1-θ) * θ^θ)⁻¹ * a^(1-θ) * b^θ ≤ a + b := calc
  ((1-θ)^(1-θ) * θ^θ)⁻¹ * a^(1-θ) * b^θ = ((1-θ)^(1-θ))⁻¹ * a^(1-θ) * (θ^θ)⁻¹ * b^θ := by grind
  _ = ((1-θ)⁻¹)^(1-θ) * a^(1-θ) * (θ⁻¹)^θ * b^θ := by
    rw [Real.inv_rpow (by linarith), Real.inv_rpow (by linarith)]
  _ = ((1-θ)⁻¹*a)^(1-θ) * (θ⁻¹*b)^θ := by
    rw [Real.mul_rpow (by simp only [inv_nonneg, sub_nonneg]; linarith) ha,
      Real.mul_rpow (by simp only [inv_nonneg]; linarith) hb]
    ring
  _ ≤ (1-θ)*((1-θ)⁻¹*a) + θ*(θ⁻¹*b) :=
    Real.geom_mean_le_arith_mean2_weighted
      (by linarith) (by linarith) (by simp [hθ.2, ha]) (by simp [hθ.1, hb]) (by ring)
  _ = a + b := by grind

lemma prekopa_leindler_1d_normalized
    {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f) (hf_sup1 : iSup f = 1)
    (hg_measurable : Measurable g) (hg_sup1 : iSup g = 1)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ (∫⁻ x, h x) := by

  have h_superlevelset_incl : ∀ t : ℝ, 0 < t →
      {x | ENNReal.ofReal t ≤ f x} + {x | ENNReal.ofReal t ≤ g x}
      ⊆ {x | ENNReal.ofReal t ≤ h x} := by
    intro t ht
    rw [add_subset_iff]
    intro x hx y hy
    simp only [mem_ofPred_eq] at hx hy ⊢
    calc
      ENNReal.ofReal t = (ENNReal.ofReal t) ^ (1 - θ) * (ENNReal.ofReal t) ^ θ := by
        rw [← ENNReal.rpow_add (1-θ) θ (ne_of_gt (ENNReal.ofReal_pos.mpr ht)) ENNReal.ofReal_ne_top]
        simp
      _ ≤ f x ^ (1 - θ) * g y ^ θ := by
        gcongr
        · linarith
        linarith
      _ ≤ h (x + y) := hfgh x y

  let vf : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}
  let vg : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ g x}
  let vh : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ h x}

  have h_vol_ineq : ∀ t : ℝ, 0 < t ∧ t < 1 → vf t + vg t ≤ vh t := by
    intro t ht
    have superlevelset_nonempty {f : ℝ → ENNReal} (hf_sup1 : iSup f = 1)
        : {x | ENNReal.ofReal t ≤ f x}.Nonempty := by
      apply nonempty_def.mpr
      suffices ∃ x, x ∈ {x | ENNReal.ofReal t < f x} by
        simp only [mem_ofPred_eq] at this ⊢
        rcases this with ⟨x, hx⟩
        use x
        exact le_of_lt hx
      simp only [mem_ofPred_eq]
      apply exists_lt_of_lt_ciSup
      simp only [hf_sup1, ENNReal.ofReal_lt_one, ht.2]
    exact brunn_minkowski_1d
      (h_superlevelset_incl t ht.1)
      (superlevelset_nonempty hf_sup1) (measurableSet_le measurable_const hf_measurable)
      (superlevelset_nonempty hg_sup1) (measurableSet_le measurable_const hg_measurable)

  have h_vol_ineq_integral :
      (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ioo 0 1, vg t) ≤ ∫⁻ t in Ioi 0, vh t := calc
    (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ioo 0 1, vg t)
        = ∫⁻ t in Ioo 0 1, (vf t + vg t) := by
      rw [lintegral_add_left (vol_superlevelset_measurable f)]
    _ ≤ ∫⁻ t in Ioo 0 1, vh t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact h_vol_ineq t ht
    _ ≤ ∫⁻ t in Ioi 0, vh t := by apply lintegral_mono_set; grind

  let fint : ENNReal := ∫⁻ x, f x
  let gint : ENNReal := ∫⁻ x, g x
  let hint : ENNReal := ∫⁻ x, h x
  have hfint : fint = ∫⁻ t in Ioo 0 1, vf t :=
    have hf_bound : f ≤ 1 := by
      intro x; simp only [Pi.one_apply]; rw [← hf_sup1]; exact le_iSup_iff.mpr fun _ a ↦ a x
    lintegral_eq_vol_superlevelset_lintegral_01 hf_bound hf_measurable
  have hgint : gint = ∫⁻ t in Ioo 0 1, vg t :=
    have hg_bound : g ≤ 1 := by
      intro x; simp only [Pi.one_apply]; rw [← hg_sup1]; exact le_iSup_iff.mpr fun _ a ↦ a x
    lintegral_eq_vol_superlevelset_lintegral_01 hg_bound hg_measurable
  have hhint : hint = ∫⁻ t in Ioi 0, vh t := layercake hh_measurable

  have h_ineq_integral : fint + gint ≤ hint := by
    rw [← hhint, ← hfint, ← hgint] at h_vol_ineq_integral
    exact h_vol_ineq_integral

  by_cases h_fint_eq_top : fint = ⊤
  · simp only [h_fint_eq_top, top_add, top_le_iff] at h_ineq_integral
    unfold fint at h_fint_eq_top; unfold hint at h_ineq_integral
    simp [h_fint_eq_top, h_ineq_integral]
  by_cases h_gint_eq_top : gint = ⊤
  · simp only [h_gint_eq_top, add_top, top_le_iff] at h_ineq_integral
    unfold gint at h_gint_eq_top; unfold hint at h_ineq_integral
    simp [h_gint_eq_top, h_ineq_integral]

  have weighted_amgm_factor_nonneg : 0 ≤ ((1-θ)^(1-θ) * θ^θ)⁻¹ := by
    rw [inv_nonneg]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) (1 - θ)) (Real.rpow_nonneg (by linarith) θ)

  calc
    ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * fint^(1-θ) * gint^θ =
        ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * ENNReal.ofReal ((fint^(1-θ)).toReal) * gint^θ := by
      congr; rw [ENNReal.ofReal_toReal]
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) h_fint_eq_top
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * ENNReal.ofReal (fint.toReal^(1-θ)) * gint^θ := by
      rw [← ENNReal.toReal_rpow]
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ)) * gint^θ := by
      rw [← ENNReal.ofReal_mul]; exact weighted_amgm_factor_nonneg
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ))
        * ENNReal.ofReal ((gint^θ).toReal) := by
      congr; rw [ENNReal.ofReal_toReal]
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) h_gint_eq_top
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ))
        * ENNReal.ofReal (gint.toReal^θ) := by
      rw [← ENNReal.toReal_rpow]
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ) * gint.toReal^θ) := by
      rw [← ENNReal.ofReal_mul]
      exact mul_nonneg weighted_amgm_factor_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg (1-θ))
    _ ≤ ENNReal.ofReal (fint.toReal + gint.toReal) :=
      ENNReal.ofReal_le_ofReal (weighted_amgm hθ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = ENNReal.ofReal (fint.toReal) + ENNReal.ofReal (gint.toReal) :=
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = fint + gint := by simp [h_fint_eq_top, h_gint_eq_top]
    _ ≤ hint := by exact h_ineq_integral


lemma prekopa_leindler_1d_bounded {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f) (hf_bounded : iSup f ≠ ⊤)
    (hg_measurable : Measurable g) (hg_bounded : iSup g ≠ ⊤)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by

  by_cases hf_zero : f = 0
  · aesop
  by_cases hg_zero : g = 0
  · aesop

  let f' := fun x ↦ (f x) * (iSup f)⁻¹
  let g' := fun x ↦ (g x) * (iSup g)⁻¹
  let h' := fun x ↦ (h x) * ((iSup f)⁻¹)^(1-θ) * ((iSup g)⁻¹)^θ
  let fint := ∫⁻ x, f x
  let gint := ∫⁻ x, g x
  let hint := ∫⁻ x, h x
  let f'int := ∫⁻ x, f' x
  let g'int := ∫⁻ x, g' x
  let h'int := ∫⁻ x, h' x
  let factor : ENNReal := ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹

  have iSupf_ne_zero : iSup f ≠ 0 := iSup_nonzero_of_nonzero hf_zero
  have iSupg_ne_zero : iSup g ≠ 0 := iSup_nonzero_of_nonzero hg_zero
  have iSupf_pos : 0 < iSup f := pos_of_ne_zero iSupf_ne_zero
  have iSupg_pos : 0 < iSup g := pos_of_ne_zero iSupg_ne_zero
  have iSupf_pow_ne_zero : (iSup f)^(1-θ) ≠ 0 :=
    (ne_of_lt (ENNReal.rpow_pos_of_nonneg iSupf_pos (by linarith))).symm
  have iSupg_pow_ne_zero : (iSup g)^θ ≠ 0 :=
    (ne_of_lt (ENNReal.rpow_pos_of_nonneg iSupg_pos (by linarith))).symm
  have iSupf_pow_ne_top : (iSup f)^(1-θ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' iSupf_pos hf_bounded
  have iSupg_pow_ne_top : (iSup g)^θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' iSupg_pos hg_bounded

  have normalized_result : factor * f'int^(1-θ) * g'int^θ ≤ h'int :=
    have f'_isup1 : iSup f' = 1 := by
      rw [← ENNReal.iSup_mul, ENNReal.mul_inv_cancel iSupf_ne_zero hf_bounded]
    have g'_isup1 : iSup g' = 1 := by
      rw [← ENNReal.iSup_mul, ENNReal.mul_inv_cancel iSupg_ne_zero hg_bounded]
    have hf'g'h' : ∀ x y, (f' x)^(1-θ) * (g' y)^θ ≤ h' (x + y) := by
      unfold f' g' h'
      intro x y
      calc
        (f x * (iSup f)⁻¹) ^ (1 - θ) * (g y * (iSup g)⁻¹) ^ θ
            = (f x)^(1 - θ) * ((iSup f)⁻¹) ^ (1 - θ) * (g y) ^ θ * ((iSup g)⁻¹)^θ := by
          rw [ENNReal.mul_rpow_of_nonneg, ENNReal.mul_rpow_of_nonneg]
          · ring
          · linarith
          linarith
        _ = (f x)^(1 - θ) * (g y) ^ θ * ((iSup f)⁻¹) ^ (1 - θ) * ((iSup g)⁻¹)^θ := by ring
        _ ≤ h' (x + y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hfgh x y) (by apply zero_le)) (by apply zero_le)
    prekopa_leindler_1d_normalized
      hθ
      (by fun_prop) f'_isup1
      (by fun_prop) g'_isup1
      (by fun_prop)
      hf'g'h'

  have f'int_to_fint : f'int = fint * (iSup f)⁻¹ := lintegral_mul_const (iSup f)⁻¹ hf_measurable
  have g'int_to_gint : g'int = gint * (iSup g)⁻¹ := lintegral_mul_const (iSup g)⁻¹ hg_measurable
  have h'int_to_hint : h'int = hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ := calc
    h'int = ∫⁻ x, ((h x) * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) := by rfl
    _ = ∫⁻ x, ((h x) * ((iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ)) := by congr; ext x; ring
    _ = hint * ((iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) := by rw [lintegral_mul_const]; exact hh_measurable
    _ = hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ := by ring

  change factor * fint^(1-θ) * gint^θ ≤ hint
  calc
    factor * fint^(1-θ) * gint^θ = factor * (f'int * iSup f)^(1-θ) * (g'int * iSup g)^θ := by
      rw [f'int_to_fint, g'int_to_gint]
      congr
      · exact (ENNReal.inv_mul_cancel_right iSupf_ne_zero hf_bounded).symm
      exact (ENNReal.inv_mul_cancel_right iSupg_ne_zero hg_bounded).symm
    _ = (factor * f'int^(1-θ) * g'int^θ) * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [ENNReal.mul_rpow_of_nonneg, ENNReal.mul_rpow_of_nonneg]
      · ring
      · linarith
      linarith
    _ ≤ h'int * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [ENNReal.mul_le_mul_iff_left]
      · exact normalized_result
      · rw [← pos_iff_ne_zero]; exact ENNReal.mul_pos iSupf_pow_ne_zero iSupg_pow_ne_zero
      · exact ENNReal.mul_ne_top iSupf_pow_ne_top iSupg_pow_ne_top
    _ = (hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [h'int_to_hint]
    _ = hint * ((iSup f)⁻¹^(1-θ) * (iSup f)^(1-θ)) * ((iSup g)⁻¹^θ * (iSup g)^θ) := by ring
    _ = hint * (((iSup f)^(1-θ))⁻¹ * (iSup f)^(1-θ)) * (((iSup g)^θ)⁻¹ * (iSup g)^θ) := by
      congr
      · rw [ENNReal.inv_rpow]
      rw [ENNReal.inv_rpow]
    _ = hint * 1 * 1 := by
      congr
      · exact ENNReal.inv_mul_cancel iSupf_pow_ne_zero iSupf_pow_ne_top
      exact ENNReal.inv_mul_cancel iSupg_pow_ne_zero iSupg_pow_ne_top
    _ = hint := by ring

lemma prekopa_leindler_1d {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f)
    (hg_measurable : Measurable g)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹ * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  let c : ENNReal := ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹
  let f_bounded (n : ℕ) : ℝ → ENNReal := fun x ↦ min (f x) n
  let g_bounded (n : ℕ) : ℝ → ENNReal := fun x ↦ min (g x) n

  have f_bounded_mono : Monotone f_bounded := by
    intro _ _ hab; rw [Pi.le_def]; intro x; exact min_le_min_left (f x) (by simp [hab])
  have g_bounded_mono : Monotone g_bounded := by
    intro _ _ hab; rw [Pi.le_def]; intro x; exact min_le_min_left (g x) (by simp [hab])

  have f_as_sup : ∫⁻ x, f x = ⨆ n, ∫⁻ x, f_bounded n x := calc
    _ = ∫⁻ x, ⨆ n, f_bounded n x := by congr; ext; symm; apply iSup_min_nat
    _ = _ := lintegral_iSup (by fun_prop) f_bounded_mono
  have g_as_sup : ∫⁻ x, g x = ⨆ n, ∫⁻ x, g_bounded n x := calc
    _ = ∫⁻ x, ⨆ n, g_bounded n x := by congr; ext; symm; apply iSup_min_nat
    _ = _ := lintegral_iSup (by fun_prop) g_bounded_mono

  have result_for_bounded : ∀ n m,
      c * (∫⁻ x, f_bounded n x)^(1-θ) * (∫⁻ x, g_bounded m x)^θ ≤ ∫⁻ x, h x := by
    intro n m
    apply prekopa_leindler_1d_bounded hθ (by fun_prop) (iSup_min_nat_ne_top n _)
      (by fun_prop) (iSup_min_nat_ne_top m _) hh_measurable
    intro x y
    calc
      (f_bounded n x)^(1-θ) * (g_bounded m y)^θ ≤ (f x)^(1-θ) * (g y)^θ := by
        gcongr
        · linarith
        · aesop
        · linarith
        aesop
      _ ≤ h (x + y) := hfgh x y

  calc
    c * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ
        = c * (⨆ n, ∫⁻ x, f_bounded n x)^(1-θ) * (⨆ m, ∫⁻ x, g_bounded m x)^θ := by
      rw [f_as_sup, g_as_sup]
    _ = ⨆ n, c * (∫⁻ x, f_bounded n x)^(1-θ) * (⨆ m, ∫⁻ x, g_bounded m x)^θ := by
      rw [← ENNReal.iSup_mul, ← ENNReal.mul_iSup, iSup_rpow_of_pos (by linarith)]
    _ = ⨆ n, ⨆ m, c * (∫⁻ x, f_bounded n x)^(1-θ) * (∫⁻ x, g_bounded m x)^θ := by
      congr; ext; rw [← ENNReal.mul_iSup, iSup_rpow_of_pos hθ.1]
    _ ≤ ∫⁻ x, h x := by apply iSup₂_le; exact result_for_bounded

lemma lintegral_fin1 (F : (Fin 1 → ℝ) → ENNReal) :
    ∫⁻ v : (Fin 1 → ℝ), F v = ∫⁻ x : ℝ, F (fun _ ↦ x) := by
  exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding F).symm


def append {d : ℕ} (x : Fin d → ℝ) (t : Fin 1 → ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦ if h : i.val < d then x ⟨i.val, h⟩ else t default

lemma append_measurable {d : ℕ} (x : Fin d → ℝ) : Measurable (append x) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop

lemma append_measurable' {d : ℕ} (t : Fin 1 → ℝ) : Measurable (fun x : Fin d → ℝ ↦ append x t) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop

lemma append_linear {d : ℕ} (x1 y1 : Fin (d + 1) → ℝ) (x y : Fin 1 → ℝ)
    : append x1 x + append y1 y = append (x1 + y1) (x + y) := by
  unfold append
  aesop

def fix {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) : (Fin 1 → ℝ) → ENNReal :=
  F ∘ (append x)

lemma fix_measurable {d : ℕ} {F : (Fin (d + 1) → ℝ) → ENNReal} (hF : Measurable F) (x : Fin d → ℝ)
    : Measurable (fix F x) :=
  hF.comp (append_measurable x)

lemma fix_apply {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) (y : Fin 1 → ℝ)
    : fix F x y = F (append x y) := by
  rfl

lemma lintegral_fix_eq_lmarginal {d : ℕ}
    (F : (Fin (d + 2) → ℝ) → ENNReal) (x1 : Fin (d + 1) → ℝ)
    : ∫⁻ y : Fin 1 → ℝ, (fix F x1) y = (∫⋯∫⁻_{⟨d+1, by simp⟩}, F) (append x1 default) := by
  have h_lmarginal_singleton := lmarginal_singleton F ⟨d+1, by simp⟩ (μ := fun _ ↦ volume)
  suffices ∫⁻ (y : ℝ), F (Function.update (append x1 default) ⟨d + 1, by simp⟩ y)
      = ∫⁻ (y : Fin 1 → ℝ), fix F x1 y by
    rw [congrFun h_lmarginal_singleton (append x1 default), this]
  rw [lintegral_fin1]
  unfold fix append Function.update
  simp_all only [Pi.default_def, eq_rec_constant, Fin.default_eq_zero, Fin.isValue, dite_eq_ite,
    Function.comp_apply]
  congr; ext; congr; ext i; split
  case e_f.isTrue => simp_all
  case e_f.isFalse h => simp [Fin.val_lt_last h]

lemma lintegral_fix_lintegral_eq_lintegral
    {d : ℕ} {f : (Fin (d + 2) → ℝ) → ENNReal} (hf_measurable : Measurable f) :
    ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : Fin 1 → ℝ), (fix f x) t
    = ∫⁻ (x : Fin (d + 2) → ℝ), f x := by

  have : ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : Fin 1 → ℝ), (fix f x) t
      = ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : ℝ), f (append x (fun _ ↦ t)) := by
    congr; ext; rw [lintegral_fin1]; rfl
  rw [this]

  let equiv : (Fin (d + 2) → ℝ) ≃ᵐ ℝ × (Fin (d + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1))
  let g : ℝ × (Fin (d + 1) → ℝ) → (Fin (d + 2) → ℝ) := fun tx ↦ (append tx.2 fun _ ↦ tx.1)
  have hg_eq_equiv_invFun : g = equiv.invFun := by aesop
  have hg_measurable : Measurable g := by rw [hg_eq_equiv_invFun]; exact equiv.measurable_invFun
  let f' : (ℝ × (Fin (d + 1) → ℝ)) → ENNReal := fun tx ↦ f (append tx.2 fun x ↦ tx.1)
  have hf'_measurable : Measurable f' := by
    apply Measurable.comp hf_measurable; unfold g at hg_measurable; exact hg_measurable
  rw [← MeasureTheory.lintegral_prod_symm' f' hf'_measurable]

  have : ∫⁻ (z : ℝ × (Fin (d + 1) → ℝ)), f' z ∂volume.prod volume
    = ∫⁻ (z : ℝ × (Fin (d + 1) → ℝ)), f' z := by rfl
  rw [this]

  rw [← MeasureTheory.lintegral_map hf_measurable hg_measurable]
  congr
  rw [hg_eq_equiv_invFun]
  exact (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1))).symm.map_eq

def PLConditions (n : ℕ) (θ : ℝ) (f g h : (Fin n → ℝ) → ENNReal) : Prop :=
  0 < θ ∧ θ < 1 ∧
  Measurable f ∧ Measurable g ∧ Measurable h ∧
  (∀ x y, (f x)^(1-θ) * (g y)^θ ≤ h (x + y))

lemma prekopa_leindler_1d_fin1
    {θ : ℝ} {f g h : (Fin 1 → ℝ) → ENNReal} (hθfgh : PLConditions 1 θ f g h)
    : ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹ * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  let ⟨hθ0, hθ1, hf_measurable, hg_measurable, hh_measurable, hfgh⟩ := hθfgh
  rw [lintegral_fin1 f, lintegral_fin1 g, lintegral_fin1 h]
  exact prekopa_leindler_1d
    ⟨hθ0, hθ1⟩
    (by fun_prop)
    (by fun_prop)
    (by fun_prop)
    (fun x y ↦ hfgh (fun _ ↦ x) (fun _ ↦ y))

theorem prekopa_leindler
    {d : ℕ} {θ : ℝ} {f g h : (Fin (d + 1) → ℝ) → ENNReal} (hθfgh : PLConditions (d + 1) θ f g h)
    : ENNReal.ofReal ((1 - θ) ^ ((d + 1) * (1 - θ)) * θ ^ ((d + 1) * θ))⁻¹
      * (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ x, g x) ^ θ ≤ ∫⁻ x, h x := by

  induction d using Nat.case_strong_induction_on with
  | hz => simpa using (prekopa_leindler_1d_fin1 hθfgh)
  | hi d hd =>

  let ⟨hθ0, hθ1, hf_measurable, hg_measurable, hh_measurable, hfgh⟩ := hθfgh

  have hyp_0 : ∀ {f g h : (Fin 1 → ℝ) → ENNReal}, PLConditions 1 θ f g h →
      ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹
      * (∫⁻ (x : Fin 1 → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin 1 → ℝ), g x)^θ
      ≤ ∫⁻ (x : Fin 1 → ℝ), h x := by
    have := hd 0
    simp_all
  have hyp_d : ∀ {f g h : (Fin (d + 1) → ℝ) → ENNReal}, PLConditions (d + 1) θ f g h →
      ENNReal.ofReal ((1-θ)^((d+1)*(1-θ)) * θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 1) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 1) → ℝ), g x)^θ
      ≤ ∫⁻ (x : Fin (d + 1) → ℝ), h x := by
    have := hd d
    simp_all

  let F : (Fin (d + 1) → ℝ) → ENNReal := fun x1 ↦ ∫⁻ x, (fix f x1) x
  let G : (Fin (d + 1) → ℝ) → ENNReal := fun x1 ↦ ∫⁻ x, (fix g x1) x
  let H : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ) * ∫⁻ x, (fix h x1) x
  let F' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ (∫⋯∫⁻_{⟨d + 1, by simp⟩}, f ∂fun _ ↦ volume) (append x1 default)
  let G' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ (∫⋯∫⁻_{⟨d + 1, by simp⟩}, g ∂fun _ ↦ volume) (append x1 default)
  let H' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)
      * (∫⋯∫⁻_{⟨d + 1, by simp⟩}, h ∂fun _ ↦ volume) (append x1 default)
  have h_F_eq_F' : F = F' := by unfold F F'; ext; rw [lintegral_fix_eq_lmarginal]
  have h_G_eq_G' : G = G' := by unfold G G'; ext; rw [lintegral_fix_eq_lmarginal]
  have h_H_eq_H' : H = H' := by unfold H H'; ext; rw [lintegral_fix_eq_lmarginal]
  have hF_measurable : Measurable F := by
    rw [h_F_eq_F']; unfold F'
    apply Measurable.fun_comp
    · apply Measurable.lmarginal; exact hf_measurable
    exact append_measurable' default
  have hG_measurable : Measurable G := by
    rw [h_G_eq_G']; unfold G'
    apply Measurable.fun_comp
    · apply Measurable.lmarginal; exact hg_measurable
    exact append_measurable' default
  have hH_measurable : Measurable H := by
    rw [h_H_eq_H']; unfold H'
    apply Measurable.fun_comp
    · fun_prop
    apply Measurable.fun_comp
    · apply Measurable.lmarginal; exact hh_measurable
    exact append_measurable' default
  have factor_pos : 0 < (1-θ)^(1-θ)*θ^θ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) (1-θ)) (Real.rpow_pos_of_pos (by linarith) θ)
  have fix_plconditions : ∀ x1 y1 : Fin (d + 1) → ℝ,
      PLConditions 1 θ (fix f x1) (fix g y1) (fix h (x1 + y1)) := by
    intro x1 y1
    exact ⟨
      hθ0, hθ1, fix_measurable hf_measurable x1, fix_measurable hg_measurable y1,
      fix_measurable hh_measurable (x1 + y1), by
        intro x y
        rw [fix_apply, fix_apply, fix_apply]
        have h_result : f (append x1 x)^(1-θ) * g (append y1 y)^θ ≤ h (append x1 x + append y1 y) :=
          hfgh (append x1 x) (append y1 y)
        rw [append_linear x1 y1 x y] at h_result
        exact h_result
    ⟩
  have marginal_pl_condition : ∀ x1 y1 : Fin (d + 1) → ℝ,
      (F x1)^(1-θ) * (G y1)^θ ≤ H (x1 + y1) := by
    intro x1 y1
    calc
      (F x1)^(1-θ) * (G y1)^θ = 1 * (F x1)^(1-θ) * (G y1)^θ := by ring
      _ = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹)
          * (F x1)^(1-θ) * (G y1)^θ := by
        congr
        symm
        exact ENNReal.mul_inv_cancel
          (ENNReal.ofReal_ne_zero_iff.mpr factor_pos) (Ne.symm ENNReal.top_ne_ofReal)
      _ = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ENNReal.ofReal ((1 - θ)^(1-θ)*θ^θ)⁻¹)
          * (F x1)^(1-θ) * (G y1)^θ := by
        congr
        rw [ENNReal.ofReal_inv_of_pos (by linarith)]
      _ = ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)
          * (ENNReal.ofReal ((1 - θ)^(1-θ)*θ^θ)⁻¹ * (F x1)^(1-θ) * (G y1)^θ) := by
        ring
      _ ≤ H (x1 + y1) := by
        rw [ENNReal.mul_le_mul_iff_right
          (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
          (by simp only [ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true])]
        exact hyp_0 (fix_plconditions x1 y1)
  have result_d : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 1) → ℝ), F x)^(1-θ)
      * (∫⁻ (x : Fin (d + 1) → ℝ), G x)^θ
      ≤ ∫⁻ (x : Fin (d + 1) → ℝ), H x :=
    hyp_d ⟨hθ0, hθ1, hF_measurable, hG_measurable, hH_measurable, marginal_pl_condition⟩

  have result_d_2 : (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ *
      (ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) *
      (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ) ≤ ∫⁻ (x : Fin (d + 2) → ℝ), h x := by
    unfold F G H at result_d
    have extract_constant :
        ∫⁻ (x : Fin (d + 1) → ℝ), ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ∫⁻ t, (fix h x) t
        = ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ t, (fix h x) t := by
      rw [lintegral_const_mul']
      exact Ne.symm ENNReal.top_ne_ofReal
    rw [lintegral_fix_lintegral_eq_lintegral hf_measurable,
      lintegral_fix_lintegral_eq_lintegral hg_measurable,
      extract_constant,
      lintegral_fix_lintegral_eq_lintegral hh_measurable,
      ← ENNReal.inv_mul_le_iff
        (ENNReal.ofReal_ne_zero_iff.mpr factor_pos) (Ne.symm ENNReal.top_ne_ofReal)] at result_d
    exact result_d
  have rewrite_lhs_of_result_d_2 :
      (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ * (ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ)
      = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ := by ring
  have combine_consts_of_result_d_2 : (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹
      * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹ =
      ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ := calc
    _ = ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ)⁻¹
        * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹ := by
      congr; exact Eq.symm (ENNReal.ofReal_inv_of_pos factor_pos)
    _ = ENNReal.ofReal (((1-θ)^(1-θ)*θ^θ)⁻¹ * ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹) :=
      Eq.symm (ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt factor_pos)))
    _ = ENNReal.ofReal (((1-θ)^(1-θ)*(1-θ)^((d+1)*(1-θ))) * (θ^θ * θ^((d+1)*θ)))⁻¹ := by grind
    _ = ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ := by
      congr
      · exact Eq.symm <| Real.rpow_of_add_eq
          (by linarith) (ne_of_gt <| mul_pos (by linarith) (by linarith)) (by grind)
      exact Eq.symm <| Real.rpow_of_add_eq
        (by linarith) (ne_of_gt <| mul_pos (by linarith) (by linarith)) (by grind)
  have result_d_3 : ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x) ^ (1 - θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x) ^ θ ≤
      ∫⁻ (x : Fin (d + 2) → ℝ), h x := by
    rw [rewrite_lhs_of_result_d_2, combine_consts_of_result_d_2] at result_d_2
    exact result_d_2
  have rewrite_const_of_result_d_3 :
      ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ =
      ENNReal.ofReal ((1-θ)^((↑(d+1)+1)*(1-θ))*θ^((↑(d+1)+1)*θ))⁻¹ := by
    congr 5
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  change ENNReal.ofReal ((1-θ)^((↑(d+1)+1)*(1-θ))*θ^((↑(d+1)+1)*θ))⁻¹
    * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ
    ≤ ∫⁻ (x : Fin (d + 2) → ℝ), h x
  rw [rewrite_const_of_result_d_3] at result_d_3
  exact result_d_3


open MeasureTheory Set
open scoped Pointwise

lemma brunn_minkowski_infinite
    {d : ℕ} {A B C : Set (Fin (d + 1) → ℝ)}
    (hA : volume A = ⊤) (hB : B.Nonempty) (hABC : A + B ⊆ C)
    : (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by
  have h_top_pow : (⊤ : ENNReal) ^ ((d : ℝ) + 1)⁻¹ = ⊤ :=
    ENNReal.top_rpow_of_pos Nat.inv_pos_of_nat
  calc
    (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ =
        (volume (A + {hB.some}))^((d:ℝ)+1)⁻¹ := by
      simp [hA, h_top_pow]
    _ ≤ (volume (A + B))^((d:ℝ)+1)⁻¹ := by gcongr; exact singleton_subset_iff.mpr hB.some_mem
    _ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by gcongr

lemma brunn_minkowski_zero
    {d : ℕ} {A B C : Set (Fin (d + 1) → ℝ)}
    (hA_zero : volume A = 0) (hA_nonempty : A.Nonempty) (hABC : A + B ⊆ C)
    : (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by
  have h_zero_pow : (0 : ENNReal) ^ ((d : ℝ) + 1)⁻¹ = 0 :=
    ENNReal.zero_rpow_of_pos Nat.inv_pos_of_nat
  simp [hA_zero, h_zero_pow]
  gcongr 1
  calc
    volume B = volume ({hA_nonempty.some} + B) := by simp
    _ ≤ volume (A + B) := by gcongr; exact singleton_subset_iff.mpr hA_nonempty.some_mem
    _ ≤ volume C := by gcongr

lemma prekopa_leindler_indicator
    {d : ℕ} {θ : ℝ} {A B : Set (Fin (d + 1) → ℝ)}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hA_measurable : MeasurableSet A) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B))
    : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * volume A^(1-θ) * volume B^θ ≤ volume (A + B) := by
  have : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ x, (A.indicator fun _ ↦ (1 : ENNReal)) x)^(1-θ)
      * (∫⁻ x, (B.indicator fun _ ↦ (1 : ENNReal)) x)^θ
      ≤ ∫⁻ x, ((A + B).indicator fun _ ↦ (1 : ENNReal)) x := prekopa_leindler ⟨
    hθ0, hθ1, by measurability, by measurability, by measurability, by
    show ∀ (x y : Fin (d + 1) → ℝ),
      ((A.indicator fun _ ↦ (1 : ENNReal)) x) ^ (1 - θ)
      * ((B.indicator fun _ ↦ (1 : ENNReal)) y) ^ θ
      ≤ ((A + B).indicator fun _ ↦ (1 : ENNReal)) (x + y)
    intro x y
    unfold indicator
    simp_all only [ite_pow, ENNReal.one_rpow, sub_pos, ENNReal.zero_rpow_of_pos, mul_ite, mul_one,
      mul_zero]
    split
    · split
      · split
        · rfl
        · expose_names; exact False.elim (h_2 (add_mem_add h_1 h))
      · simp only [zero_le]
    simp only [zero_le]⟩
  simp_all  -- Rewrite the integrals of indicators as volumes

theorem brunn_minkowski
    {d : ℕ} {A B : Set (Fin (d + 1) → ℝ)}
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B))
    : volume A ^ ((d:ℝ)+1)⁻¹ + volume B ^ ((d:ℝ)+1)⁻¹ ≤ volume (A + B) ^ ((d:ℝ)+1)⁻¹ := by
  have hAB : A + B ⊆ A + B := by rfl
  by_cases hvolAinf : volume A = ⊤
  · exact brunn_minkowski_infinite hvolAinf hB_nonempty hAB
  by_cases hvolAzero : volume A = 0
  · exact brunn_minkowski_zero hvolAzero hA_nonempty hAB
  by_cases hvolBinf : volume B = ⊤
  · rw [add_comm]; nth_rw 1 [add_comm A B] at hAB
    exact brunn_minkowski_infinite hvolBinf hA_nonempty hAB
  by_cases hvolBzero : volume B = 0
  · rw [add_comm]; nth_rw 1 [add_comm A B] at hAB
    exact brunn_minkowski_zero hvolBzero hB_nonempty hAB

  let f : (Fin (d + 1) → ℝ) → ENNReal := A.indicator fun _ ↦ 1
  let g : (Fin (d + 1) → ℝ) → ENNReal := B.indicator fun _ ↦ 1
  let h : (Fin (d + 1) → ℝ) → ENNReal := (A + B).indicator fun _ ↦ 1
  let D : ℝ := d + 1
  let va : ℝ := (volume A).toReal^D⁻¹
  let vb : ℝ := (volume B).toReal^D⁻¹
  let θ : ℝ := vb * (va + vb)⁻¹
  have h_va_pos : 0 < va := by
    apply Real.rpow_pos_of_pos; exact ENNReal.toReal_pos hvolAzero hvolAinf
  have h_vb_pos : 0 < vb := by
    apply Real.rpow_pos_of_pos; exact ENNReal.toReal_pos hvolBzero hvolBinf
  have h_va_plus_vb_pos : 0 < va + vb := by linarith
  have hθ0 : 0 < θ := div_pos h_vb_pos (add_pos' h_va_pos h_vb_pos)
  have hθ1 : θ < 1 := (mul_inv_lt_iff₀ h_va_plus_vb_pos).mpr (by linarith)
  have h_result : ENNReal.ofReal ((1-θ)^(D*(1-θ))*θ^(D*θ))⁻¹
      * volume A^(1-θ) * volume B^θ ≤ volume (A + B) :=
    prekopa_leindler_indicator hθ0 hθ1 hA_measurable hB_measurable hAB_measurable

  have h_result_simp : ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ)⁻¹
      * (volume A^(1-θ))^D⁻¹ * (volume B^θ)^D⁻¹ ≤ volume (A + B)^D⁻¹ := by
    have h_D_θ_expr_pos : 0 < (1-θ)^(D*(1-θ))*θ^(D*θ) := by
      apply mul_pos
      · apply Real.rpow_pos_of_pos; linarith
      apply Real.rpow_pos_of_pos hθ0
    have h_Dinv_pos : 0 < D⁻¹ := Nat.inv_pos_of_nat
    have h_Dinv_nonneg : 0 ≤ D⁻¹ := le_of_lt h_Dinv_pos
    rw [← ENNReal.rpow_le_rpow_iff h_Dinv_pos,
      ENNReal.mul_rpow_of_nonneg _ _ h_Dinv_nonneg,
      ENNReal.mul_rpow_of_nonneg _ _ h_Dinv_nonneg,
      ENNReal.ofReal_rpow_of_pos (by rw [inv_pos]; exact h_D_θ_expr_pos)] at h_result
    have : ((1-θ)^(D*(1-θ))*θ^(D*θ))⁻¹^D⁻¹ = ((1-θ)^(1-θ)*θ^θ)⁻¹ := by
      rw [Real.inv_rpow (le_of_lt h_D_θ_expr_pos),
        Real.mul_rpow
          (Real.rpow_nonneg (by linarith) (D * (1 - θ))) (Real.rpow_nonneg (le_of_lt hθ0) (D * θ)),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (le_of_lt hθ0)]
      congr 3
      · grind
      grind
    rw [this] at h_result
    exact h_result

  have h_result_simp_2 : ENNReal.ofReal (va + vb) ≤ volume (A + B) ^ D⁻¹ := by
    have h_cancel_D : D⁻¹ * D = 1 := by unfold D; field_simp
    have hva : volume A = (ENNReal.ofReal va)^D := by
      rw [ENNReal.ofReal_rpow_of_pos h_va_pos, ← Real.rpow_mul ENNReal.toReal_nonneg]
      simp [h_cancel_D, hvolAinf]
    have hvb : volume B = (ENNReal.ofReal vb)^D := by
      rw [ENNReal.ofReal_rpow_of_pos h_vb_pos, ← Real.rpow_mul ENNReal.toReal_nonneg]
      simp [h_cancel_D, hvolBinf]
    have h_va_vb : 1 - vb * (va + vb)⁻¹ = va * (va + vb)⁻¹ := by grind
    have h_vapvb_inv_pos: 0 < (va + vb)⁻¹ := inv_pos.mpr h_va_plus_vb_pos
    have h_expr_nonneg : 0 ≤
        ((va*(va + vb)⁻¹)^(va*(va + vb)⁻¹) * (vb*(va + vb)⁻¹)^(vb*(va + vb)⁻¹))⁻¹ := by
      rw [inv_nonneg]
      exact mul_nonneg
        (Real.rpow_nonneg
          (mul_nonneg (le_of_lt h_va_pos) (le_of_lt h_vapvb_inv_pos)) (va * (va + vb)⁻¹))
        (Real.rpow_nonneg
          (mul_nonneg (le_of_lt h_vb_pos) (le_of_lt h_vapvb_inv_pos)) (vb * (va + vb)⁻¹))
    have h_expr_2_nonneg : 0 ≤
        ((va*(va + vb)⁻¹)^(va*(va + vb)⁻¹) * (vb*(va + vb)⁻¹)^(vb*(va + vb)⁻¹))⁻¹
        * ((va^D)^(va*(va + vb)⁻¹))^D⁻¹ := by
      apply mul_nonneg h_expr_nonneg
      apply Real.rpow_nonneg; apply Real.rpow_nonneg; apply Real.rpow_nonneg (le_of_lt h_va_pos)
    rw [hva, hvb, h_va_vb,
      ENNReal.ofReal_rpow_of_pos h_va_pos,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h_va_pos D),
      ENNReal.ofReal_rpow_of_pos
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos h_va_pos D) (va * (va + vb)⁻¹)),
      ENNReal.ofReal_rpow_of_pos h_vb_pos,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h_vb_pos D),
      ENNReal.ofReal_rpow_of_pos
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos h_vb_pos D) (vb * (va + vb)⁻¹)),
      ← ENNReal.ofReal_mul h_expr_nonneg, ← ENNReal.ofReal_mul h_expr_2_nonneg,
      mul_inv] at h_result_simp
    have : ((va^D)^(va*(va + vb)⁻¹))^D⁻¹ = va^(va*(va + vb)⁻¹) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg (le_of_lt h_va_pos) D),
        ← Real.rpow_mul (le_of_lt h_va_pos)]
      grind
    rw [this] at h_result_simp
    have : ((vb^D)^(vb*(va + vb)⁻¹))^D⁻¹ = vb^(vb*(va + vb)⁻¹) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg (le_of_lt h_vb_pos) D),
        ← Real.rpow_mul (le_of_lt h_vb_pos)]
      congr 1; unfold D; field_simp
    rw [this] at h_result_simp
    have : ((va*(va+vb)⁻¹) ^ (va*(va+vb)⁻¹))⁻¹
        = (va^(va*(va+vb)⁻¹))⁻¹ * (va+vb)^(va*(va+vb)⁻¹) := by
      rw [← Real.inv_rpow ((le_mul_inv_iff₀ h_va_plus_vb_pos).mpr (by linarith)),
        mul_inv, inv_inv,
        Real.mul_rpow (inv_nonneg.mpr (le_of_lt h_va_pos)) (le_of_lt h_va_plus_vb_pos)]
      congr
      rw [Real.inv_rpow (le_of_lt h_va_pos)]
    rw [this] at h_result_simp
    have : ((vb*(va+vb)⁻¹) ^ (vb*(va+vb)⁻¹))⁻¹
        = (vb^(vb*(va+vb)⁻¹))⁻¹ * (va+vb)^(vb*(va+vb)⁻¹) := by
      rw [← Real.inv_rpow ((le_mul_inv_iff₀ h_va_plus_vb_pos).mpr (by linarith)),
        mul_inv, inv_inv,
        Real.mul_rpow (inv_nonneg.mpr (le_of_lt h_vb_pos)) (le_of_lt h_va_plus_vb_pos)]
      congr
      rw [Real.inv_rpow (le_of_lt h_vb_pos)]
    rw [this] at h_result_simp
    have : (va^(va*(va + vb)⁻¹))⁻¹ * (va + vb)^(va*(va + vb)⁻¹)
        * ((vb^(vb*(va + vb)⁻¹))⁻¹ * (va + vb)^(vb*(va + vb)⁻¹))
        * va^(va*(va + vb)⁻¹) * vb^(vb*(va + vb)⁻¹) = va + vb := calc
      _ = ((va^(va*(va + vb)⁻¹))⁻¹ * va^(va*(va + vb)⁻¹))
          * ((vb^(vb*(va + vb)⁻¹))⁻¹ * vb^(vb*(va + vb)⁻¹))
          * ((va + vb)^(va*(va + vb)⁻¹) * (va + vb)^(vb*(va + vb)⁻¹)) := by ring
      _ = ((va + vb)^(va*(va + vb)⁻¹) * (va + vb)^(vb*(va + vb)⁻¹)) := by
        field_simp
      _ = (va + vb)^(va*(va + vb)⁻¹ + vb*(va + vb)⁻¹) := by rw [Real.rpow_add h_va_plus_vb_pos]
      _ = va + vb := by field_simp; apply Real.rpow_one
    rw [this] at h_result_simp
    exact h_result_simp

  have h_result_simp_3 : volume A^D⁻¹ + volume B^D⁻¹ ≤ volume (A + B)^D⁻¹ := by
    rw [ENNReal.ofReal_add (le_of_lt h_va_pos) (le_of_lt h_vb_pos),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hvolAzero hvolAinf),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hvolBzero hvolBinf),
      ENNReal.ofReal_toReal hvolAinf, ENNReal.ofReal_toReal hvolBinf] at h_result_simp_2
    exact h_result_simp_2

  exact h_result_simp_3

theorem brunn_minkowski_euclideanSpace
    {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B))
    : volume A ^ ((d:ℝ)+1)⁻¹ + volume B ^ ((d:ℝ)+1)⁻¹ ≤ volume (A + B) ^ ((d:ℝ)+1)⁻¹ := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  have h_add : e '' A + e '' B = e '' (A + B) := by
    ext
    simp only [mem_image, Set.mem_add, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a + b, add_mem_add ha hb, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  have h_vol : ∀ S, MeasurableSet S → volume (e '' S) = volume S := by
    intro S hS
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm.map_eq,
      Measure.map_apply (by fun_prop) hS]
    congr
    aesop
  let h_bm : volume (e '' A) ^ ((d:ℝ)+1)⁻¹ + volume (e '' B) ^ ((d:ℝ)+1)⁻¹
      ≤ volume (e '' A + e '' B) ^ ((d:ℝ)+1)⁻¹ :=
    brunn_minkowski
      (hA_nonempty.image ⇑e) (e.measurableSet_image.mpr hA_measurable)
      (hB_nonempty.image ⇑e) (e.measurableSet_image.mpr hB_measurable)
      (by rw [h_add]; exact e.measurableSet_image.mpr hAB_measurable)
  rw [h_vol _ hA_measurable, h_vol _ hB_measurable, h_add, h_vol _ hAB_measurable] at h_bm
  exact h_bm
end VolumeInequality

abbrev unitBall (d : ℕ) := closedBall (0 : Euclidean d) 1

lemma origin_interior (h : IsSymmetricBody K) : 0 ∈ interior K := by
  obtain ⟨x, hx⟩ := h.2.2.1
  have he : Neg.neg ⁻¹' K = K := by
    ext y
    exact ⟨fun hy => by simpa using h.2.2.2 (-y) hy, h.2.2.2 y⟩
  have hn : -x ∈ Neg.neg ⁻¹' interior K := by simpa
  have hn' := preimage_interior_subset_interior_preimage continuous_neg hn
  rw [he] at hn'
  simpa using h.2.1.interior.midpoint_mem hx hn'

lemma body_smul (h : IsSymmetricBody K) {r : ℝ} (hr : 0 < r) :
    IsSymmetricBody (r • K) := by
  refine ⟨h.1.smul r, h.2.1.smul r, ?_, ?_⟩
  · rw [interior_smul₀ hr.ne']
    exact h.2.2.1.image _
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, h.2.2.2 x hx, smul_neg _ _⟩

lemma body_inter (h : IsSymmetricBody K) (h' : IsSymmetricBody L) :
    IsSymmetricBody (K ∩ L) := by
  refine ⟨h.1.inter_right h'.1.isClosed, h.2.1.inter h'.2.1, ⟨0, ?_⟩,
    fun x hx => ⟨h.2.2.2 x hx.1, h'.2.2.2 x hx.2⟩⟩
  rw [interior_inter]
  exact ⟨origin_interior h, origin_interior h'⟩

lemma smul_subset (h : IsSymmetricBody K) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (hle : r ≤ R) : r • K ⊆ R • K := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(r / R) • x, h.2.1.smul_mem_of_zero_mem (interior_subset (origin_interior h)) hx
    ⟨div_nonneg hr hR.le, (div_le_one hR).2 hle⟩, ?_⟩
  change R • ((r / R) • x) = r • x
  rw [smul_smul, show R * (r / R) = r by field_simp]

lemma auerbach_basis (h : IsSymmetricBody K) :
    ∃ b : Module.Basis (Fin d) ℝ (Euclidean d),
      (∀ i, b i ∈ K) ∧ ∀ x ∈ K, ∀ i, |b.repr x i| ≤ 1 := by
  classical
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let S := Set.univ.pi (fun _ : Fin d => K)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp (origin_interior h))
  have hs : (fun i => r • e i) ∈ S := by
    intro i _
    apply hball
    simp [mem_closedBall, norm_smul, abs_of_pos hr, e]
  have hc : Continuous (fun v => |e.det v|) := by
    apply Continuous.abs
    change Continuous (fun v => (e.toMatrix v).det)
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  obtain ⟨v, hv, hmax⟩ := (isCompact_univ_pi fun _ : Fin d => h.1).exists_isMaxOn
    ⟨_, hs⟩ hc.continuousOn
  have hpos : 0 < |e.det v| := by
    apply lt_of_lt_of_le _ (hmax hs)
    change 0 < |e.det (fun i => r • e i)|
    rw [e.det.map_smul_univ (fun _ => r) e]
    simp [hr.ne', e.det_ne_zero]
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let b := Module.Basis.mk hli hsp.ge
  refine ⟨b, fun i => by simpa [b, Module.Basis.coe_mk] using hv i (mem_univ i), fun x hx i => ?_⟩
  have hu : Function.update v i x ∈ S := by
    intro j _
    by_cases hij : j = i
    · simpa [hij] using hx
    · simpa [Function.update_of_ne hij] using hv j (mem_univ j)
  have heq : e.det v * b.repr x i = e.det (Function.update v i x) :=
    DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) x
  have hm := hmax hu
  change |e.det (Function.update v i x)| ≤ |e.det v| at hm
  rw [← heq, abs_mul] at hm
  exact (mul_le_mul_iff_right₀ hpos).mp (by simpa using hm)

lemma gauge_mem_smul_iff (h : IsSymmetricBody K) {r : ℝ} (hr : 0 < r)
    (x : Euclidean d) : x ∈ r • K ↔ gauge K x ≤ r := by
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have hn := mem_interior_iff_mem_nhds.mp (origin_interior h)
  rw [← h.1.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure h.2.1 hn,
    gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul, inv_mul_le_iff₀ hr, mul_one]
  rw [h.1.isClosed.closure_eq]

lemma auerbach_gauge (h : IsSymmetricBody K) :
    ∃ T : Euclidean d ≃ₗ[ℝ] Euclidean d, ∀ x : Euclidean d,
      ‖x‖ ≤ Real.sqrt d * gauge K (T x) ∧ gauge K (T x) ≤ Real.sqrt d * ‖x‖ := by
  obtain ⟨b, hbmem, hbcoord⟩ := auerbach_basis h
  let T := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.trans b.equivFun.symm
  have hrepr (x : Euclidean d) (i : Fin d) : b.repr (T x) i = x i :=
    congrFun (b.equivFun.apply_symm_apply ((EuclideanSpace.equiv (Fin d) ℝ) x)) i
  have habs := absorbent_nhds_zero (𝕜 := ℝ) (mem_interior_iff_mem_nhds.mp (origin_interior h))
  have hbal : Balanced ℝ K := (balanced_iff_neg_mem h.2.1).mpr h.2.2.2
  refine ⟨T, fun x => ⟨?_, ?_⟩⟩
  · have hc (i : Fin d) : |x i| ≤ gauge K (T x) := by
      refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
      have ht₀ := (gauge_nonneg (s := K) (T x)).trans_lt ht
      obtain ⟨y, hy, he⟩ := (gauge_mem_smul_iff h ht₀ (T x)).mpr ht.le
      rw [← hrepr, ← he]
      change |b.repr (t • y) i| ≤ t
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht₀]
      exact (mul_le_mul_of_nonneg_left (hbcoord y hy i) ht₀.le).trans_eq (mul_one t)
    have hsum : ∑ i, (x i) ^ 2 ≤ ∑ _ : Fin d, (gauge K (T x)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    rw [← EuclideanSpace.real_norm_sq_eq] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (gauge_nonneg _))).mp
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; exact hsum)
  · have he : T x = ∑ i, x i • b i := b.equivFun_symm_apply _
    rw [he]
    calc
      _ ≤ ∑ i, gauge K (x i • b i) := gauge_sum_le h.2.1 habs _ _
      _ ≤ ∑ i, |x i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [gauge_smul hbal, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_left (gauge_le_one_of_mem (hbmem i)) (abs_nonneg (x i))
      _ ≤ _ := by
        simpa [EuclideanSpace.norm_eq] using
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin d => 1) (fun i => |x i|)

open ProbabilityTheory

noncomputable abbrev gaussian (d : ℕ) := stdGaussian (Euclidean d)

noncomputable def mix (t : ℝ) (p : Euclidean d × Euclidean d) : Euclidean d :=
  t • p.1 + Real.sqrt (1 - t ^ 2) • p.2

lemma mix_measurePreserving {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    MeasurePreserving (mix (d := d) t) ((gaussian d).prod (gaussian d)) (gaussian d) := by
  let rot := ContinuousLinearMap.rotation (E := Euclidean d) (Real.arccos t)
  have hr : MeasurePreserving rot ((gaussian d).prod (gaussian d))
      ((gaussian d).prod (gaussian d)) :=
    ⟨rot.continuous.measurable, IsGaussian.map_rotation_eq_self integral_id_stdGaussian _⟩
  have he : mix (d := d) t = Prod.fst ∘ rot := by
    funext p
    simp [mix, rot, ContinuousLinearMap.rotation_apply, Real.cos_arccos ht.1 ht.2, Real.sin_arccos]
  rw [he]
  exact measurePreserving_fst.comp hr

lemma mehler_contraction {t : ℝ} (ht : t ∈ Icc (-1) 1)
    (hK : IsSymmetricBody K) {f : Euclidean d → Euclidean d}
    (hf : Integrable f (gaussian d))
    (hf₂ : Integrable (fun x => gauge K (f x) ^ 2) (gaussian d)) :
    ∫ x, gauge K (∫ y, f (mix t (x, y)) ∂gaussian d) ^ 2 ∂gaussian d ≤
      ∫ x, gauge K (f x) ^ 2 ∂gaussian d := by
  let F := f ∘ mix t
  let G := fun x => gauge K x ^ 2
  have hn := mem_interior_iff_mem_nhds.mp (origin_interior hK)
  have hbal : Balanced ℝ K := (balanced_iff_neg_mem hK.2.1).mpr hK.2.2.2
  have hc : ConvexOn ℝ univ (gauge K) :=
    (gaugeSeminorm hbal hK.2.1 (absorbent_nhds_zero hn)).convexOn
  have hc₂ : ConvexOn ℝ univ G := hc.pow (fun x _ => gauge_nonneg x) 2
  have hpres := mix_measurePreserving (d := d) ht
  have hF : Integrable F ((gaussian d).prod (gaussian d)) := hpres.integrable_comp_of_integrable hf
  have hG : Integrable (G ∘ F) ((gaussian d).prod (gaussian d)) :=
    hpres.integrable_comp_of_integrable hf₂
  calc
    _ ≤ ∫ x, ∫ y, G (F (x, y)) ∂gaussian d ∂gaussian d := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hG.integral_prod_left
      filter_upwards [hF.prod_right_ae, hG.prod_right_ae] with x hx hx'
      exact hc₂.map_integral_le ((continuous_gauge hK.2.1 hn).pow 2).continuousOn
        isClosed_univ (ae_of_all _ fun _ => mem_univ _) hx hx'
    _ = ∫ p, G (F p) ∂(gaussian d).prod (gaussian d) := (integral_prod _ hG).symm
    _ = _ := by
      conv_rhs => rw [← hpres.map_eq]
      exact (integral_map hpres.measurable.aemeasurable (hpres.map_eq ▸ hf₂.aestronglyMeasurable)).symm

noncomputable def wick (u x : Euclidean d) : ℝ := Real.exp (⟪u, x⟫ - ‖u‖ ^ 2 / 2)

lemma gaussian_laplace (u : Euclidean d) (t : ℝ) :
    ∫ x, Real.exp (t * ⟪u, x⟫) ∂gaussian d = Real.exp (‖u‖ ^ 2 * t ^ 2 / 2) := by
  let L := InnerProductSpace.toDual ℝ (Euclidean d) u
  change mgf L (gaussian d) t = _
  rw [mgf_gaussianReal (IsGaussian.map_eq_gaussianReal L), integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  simp [L, Real.coe_toNNReal _ (sq_nonneg _)]

lemma wick_integral (u : Euclidean d) : ∫ x, wick u x ∂gaussian d = 1 := by
  simp only [wick, sub_eq_add_neg, Real.exp_add, integral_mul_const]
  have h := gaussian_laplace u 1
  simp only [one_mul, one_pow, mul_one] at h
  rw [h, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma wick_product (u v : Euclidean d) :
    ∫ x, wick u x * wick v x ∂gaussian d = Real.exp ⟪u, v⟫ := by
  have he x : wick u x * wick v x = Real.exp ⟪u, v⟫ * wick (u + v) x := by
    simp only [wick, ← Real.exp_add, inner_add_left, norm_add_sq_real]
    congr 1
    ring
  simp_rw [he, integral_const_mul, wick_integral, mul_one]

lemma mehler_wick {t : ℝ} (ht : t ∈ Icc (-1) 1) (u x : Euclidean d) :
    ∫ y, wick u (mix t (x, y)) ∂gaussian d = wick (t • u) x := by
  let s := Real.sqrt (1 - t ^ 2)
  have he y : wick u (mix t (x, y)) =
      Real.exp (t * ⟪u, x⟫ - ‖u‖ ^ 2 / 2) * Real.exp (s * ⟪u, y⟫) := by
    simp only [wick, mix, inner_add_right, real_inner_smul_right, ← Real.exp_add, s]
    congr 1
    ring
  have hs : s ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht)))
  simp_rw [he]
  rw [integral_const_mul, gaussian_laplace, ← Real.exp_add, wick, real_inner_smul_left,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs]
  congr 1
  ring

lemma gaussian_wick_linear (u v : Euclidean d) :
    ∫ x, wick u x * ⟪v, x⟫ ∂gaussian d = ⟪u, v⟫ := by
  let η := (gaussian d).tilted (fun x => ⟪u, x⟫)
  let X := fun x => ⟪v, x⟫
  have hn : ∫ x, Real.exp ⟪u, x⟫ ∂gaussian d = Real.exp (‖u‖ ^ 2 / 2) := by
    simpa using gaussian_laplace u 1
  have hm (t : ℝ) : mgf X η t = Real.exp (t * ⟪u, v⟫ + ‖v‖ ^ 2 * t ^ 2 / 2) := by
    rw [mgf, MeasureTheory.integral_exp_tilted, hn]
    have he x : ((fun y => ⟪u, y⟫) + fun y => t * X y) x = ⟪u + t • v, x⟫ := by
      simp [X, inner_add_left, real_inner_smul_left]
    simp_rw [he]
    have h := gaussian_laplace (u + t • v) 1
    simp only [one_mul, one_pow, mul_one] at h
    rw [h, ← Real.exp_sub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
    congr 1
    rw [mul_pow, sq_abs]
    ring
  have hset : integrableExpSet X η = univ := by
    apply eq_univ_of_forall
    intro t
    exact Integrable.of_integral_ne_zero ((hm t).trans_ne (Real.exp_pos _).ne')
  have he := deriv_mgf_zero (X := X) (μ := η) (by simp [hset])
  rw [funext hm] at he
  have hd : HasDerivAt (fun t : ℝ => Real.exp (t * ⟪u, v⟫ + ‖v‖ ^ 2 * t ^ 2 / 2)) ⟪u, v⟫ 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).mul_const ⟪u, v⟫).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v‖ ^ 2)).div_const 2)).exp using 1
    simp
  rw [hd.deriv] at he
  rw [show (∫ x, X x ∂η) = ∫ x, wick u x * ⟪v, x⟫ ∂gaussian d by
    rw [MeasureTheory.integral_tilted, hn]
    simp [wick, X, Real.exp_sub]] at he
  exact he.symm

lemma gram_power_nonneg {ι : Type*} [Fintype ι] (u : ι → Euclidean d) (c : ι → ℝ) (k : ℕ) :
    0 ≤ ∑ i, ∑ j, c i * c j * ⟪u i, u j⟫ ^ k := by
  have hp (n : ℕ) : (Matrix.of fun i j => ⟪u i, u j⟫ ^ n).PosSemidef := by
    induction n with
    | zero =>
      simpa [Matrix.gram] using Matrix.posSemidef_gram ℝ (fun _ : ι => (1 : ℝ))
    | succ n ih =>
      simpa [Matrix.hadamard, Matrix.gram, pow_succ] using ih.hadamard (Matrix.posSemidef_gram ℝ u)
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using
    (hp k).dotProduct_mulVec_nonneg c

lemma wick_memLp (u : Euclidean d) : MemLp (wick u) 2 (gaussian d) := by
  have hc : Continuous (wick u) := by unfold wick; fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  simpa only [sq] using (wick_product u u).trans_ne (Real.exp_pos _).ne'

noncomputable def chaosEnergy {ι : Type*} [Fintype ι] (u : ι → Euclidean d)
    (c : ι → ℝ) (k : ℕ) : ℝ := (∑ i, ∑ j, c i * c j * ⟪u i, u j⟫ ^ k) / k.factorial

lemma chaosEnergy_nonneg {ι : Type*} [Fintype ι] (u : ι → Euclidean d) (c : ι → ℝ) (k : ℕ) :
    0 ≤ chaosEnergy u c k := div_nonneg (gram_power_nonneg u c k) (by positivity)

lemma chaosEnergy_sum {ι : Type*} [Fintype ι] (u : ι → Euclidean d) (c : ι → ℝ) (s : ℝ) :
    HasSum (fun k => s ^ k * chaosEnergy u c k)
      (∑ i, ∑ j, c i * c j * Real.exp (s * ⟪u i, u j⟫)) := by
  have h (i j : ι) := (NormedSpace.expSeries_div_hasSum_exp (s * ⟪u i, u j⟫)).mul_left (c i * c j)
  rw [Real.exp_eq_exp_ℝ]
  have he (k : ℕ) : s ^ k * chaosEnergy u c k =
      ∑ i, ∑ j, c i * c j * ((s * ⟪u i, u j⟫) ^ k / k.factorial) := by
    simp only [chaosEnergy, Finset.sum_div, Finset.mul_sum, mul_pow]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => h i j

lemma odd_tail_bound {ι : Type*} [Fintype ι] (u : ι → Euclidean d) (c : ι → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∑' k : ℕ, (if Odd k ∧ 3 ≤ k then t ^ (2 * (k - 1)) else 0) * chaosEnergy u c k) ≤
      t ^ 4 * (∑ i, ∑ j, c i * c j * Real.exp ⟪u i, u j⟫) := by
  have ht₀ := ht.1
  have hcoeff (k : ℕ) :
      (if Odd k ∧ 3 ≤ k then t ^ (2 * (k - 1)) else 0) ≤ t ^ 4 := by
    split_ifs with h
    · exact pow_le_pow_of_le_one ht₀ ht.2 (by omega)
    · positivity
  have htotal : HasSum (chaosEnergy u c) (∑ i, ∑ j, c i * c j * Real.exp ⟪u i, u j⟫) := by
    simpa using chaosEnergy_sum u c 1
  have hdom (k : ℕ) := mul_le_mul_of_nonneg_right (hcoeff k) (chaosEnergy_nonneg u c k)
  have hsum := htotal.mul_left (t ^ 4)
  refine (Summable.of_nonneg_of_le (fun k => ?_) hdom hsum.summable).tsum_le_tsum hdom
    hsum.summable |>.trans_eq hsum.tsum_eq
  exact mul_nonneg (by split_ifs <;> positivity) (chaosEnergy_nonneg u c k)

noncomputable abbrev GaussL2 (d : ℕ) := Lp ℝ 2 (gaussian d)

noncomputable def wickL2 (u : Euclidean d) : GaussL2 d := (wick_memLp u).toLp (wick u)

lemma linear_memLp (u : Euclidean d) : MemLp (fun x => ⟪u, x⟫) 2 (gaussian d) :=
  IsGaussian.memLp_dual (gaussian d) (InnerProductSpace.toDual ℝ _ u) 2 (by simp)

noncomputable def linearL2 (u : Euclidean d) : GaussL2 d :=
  (linear_memLp u).toLp (fun x => ⟪u, x⟫)

lemma inner_toLp {f g : Euclidean d → ℝ} (hf : MemLp f 2 (gaussian d)) (hg : MemLp g 2 (gaussian d)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂gaussian d := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

lemma inner_wick (u v : Euclidean d) : ⟪wickL2 u, wickL2 v⟫ = Real.exp ⟪u, v⟫ :=
  (inner_toLp ..).trans (wick_product u v)

lemma inner_wick_linear (u v : Euclidean d) : ⟪wickL2 u, linearL2 v⟫ = ⟪u, v⟫ :=
  (inner_toLp ..).trans (gaussian_wick_linear u v)

lemma inner_linear (u v : Euclidean d) : ⟪linearL2 u, linearL2 v⟫ = ⟪u, v⟫ := by
  rw [linearL2, linearL2, inner_toLp]
  have h := covarianceBilin_apply (μ := gaussian d) IsGaussian.memLp_two_id u v
  rw [covarianceBilin_stdGaussian] at h
  change ⟪u, v⟫ = _ at h
  simpa [integral_id_stdGaussian] using h.symm

private lemma measure_eq_of_wick_integrals {μ ν : Measure (Euclidean d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : ∀ u : Euclidean d, Integrable (wick u) μ)
    (he : ∀ u : Euclidean d, ∫ x, wick u x ∂μ = ∫ x, wick u x ∂ν) : μ = ν := by
  have hm : μ.real univ = ν.real univ := by simpa [wick] using he 0
  have hz : μ = 0 ↔ ν = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, hm]
  apply Measure.ext_of_charFun
  funext u
  let X := fun x => ⟪x, u⟫
  have hX (t : ℝ) (x : Euclidean d) :
      Real.exp (t * X x) = Real.exp (‖t • u‖ ^ 2 / 2) * wick (t • u) x := by
    rw [wick, ← Real.exp_add, real_inner_smul_left]
    congr 1
    dsimp [X]
    rw [real_inner_comm u x]
    ring
  have hmgf : mgf X μ = mgf X ν := by
    funext t
    simp_rw [mgf, hX, integral_const_mul, he]
  have hset : integrableExpSet X μ = univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun x => Real.exp (t * X x)) μ
    simp_rw [hX]
    exact (hi _).const_mul _
  have hid := eqOn_complexMGF_of_mgf' hmgf hz (x := Complex.I)
    (by simp [hset] : Complex.I ∈ {z : ℂ | z.re ∈ interior (integrableExpSet X μ)})
  simpa only [complexMGF, charFun_apply, X, mul_comm Complex.I] using hid

lemma wick_span_dense :
    (Submodule.span ℝ (range (wickL2 (d := d)))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff]
  apply eq_bot_iff.mpr
  intro f hf
  have ho (u : Euclidean d) : ∫ x, wick u x * f x ∂gaussian d = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hf (wickL2 u) (Submodule.subset_span (mem_range_self u))
    rw [MeasureTheory.L2.inner_def] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards [(wick_memLp u).coeFn_toLp] with x hx
    change wick u x * f x = inner ℝ (((wick_memLp u).toLp (wick u)) x) (f x)
    simp [hx, mul_comm]
  let p := fun x => max (f x) 0
  let n := fun x => max (-f x) 0
  have hp := (Lp.memLp f).pos_part
  have hn := (Lp.memLp f).neg_part
  let μ := (gaussian d).withDensity (fun x => ENNReal.ofReal (p x))
  let ν := (gaussian d).withDensity (fun x => ENNReal.ofReal (n x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (hp.integrable (by norm_num)).2
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (hn.integrable (by norm_num)).2
  have hpm := hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hnm := hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfin (g : Euclidean d → ℝ) : ∀ᵐ x ∂gaussian d, ENNReal.ofReal (g x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hpn x : p x - n x = f x := by dsimp [p, n]; grind
  have he : μ = ν := by
    apply measure_eq_of_wick_integrals
    · intro u
      rw [integrable_withDensity_iff_integrable_smul₀' hpm (hfin p)]
      simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
      exact hp.integrable_mul (wick_memLp u)
    · intro u
      rw [integral_withDensity_eq_integral_toReal_smul₀ hpm (hfin p),
        integral_withDensity_eq_integral_toReal_smul₀ hnm (hfin n)]
      simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
      apply sub_eq_zero.mp
      have hip : Integrable (fun x => p x * wick u x) (gaussian d) := hp.integrable_mul (wick_memLp u)
      have hin : Integrable (fun x => n x * wick u x) (gaussian d) := hn.integrable_mul (wick_memLp u)
      rw [← integral_sub hip hin]
      convert ho u using 1
      apply integral_congr_ae
      exact ae_of_all _ fun x => by change p x * _ - n x * _ = _; rw [← sub_mul, hpn, mul_comm]
  have heq := (withDensity_eq_iff_of_sigmaFinite hpm hnm).mp he
  apply Lp.ext
  filter_upwards [heq, Lp.coeFn_zero ℝ 2 (gaussian d)] with x hx hx₀
  rw [hx₀]
  have h := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal (le_max_right _ _)] at h
  change p x = n x at h
  simpa [h] using (hpn x).symm

section FiniteSums

variable {ι : Type*} [Fintype ι] (u : ι → Euclidean d) (c : ι → ℝ)

private noncomputable def kernelSum (t : ℝ) :=
  ∑ i, ∑ j, c i * c j * Real.exp (t * ⟪u i, u j⟫)

noncomputable def wickSum (s : ℝ) : GaussL2 d := ∑ i, c i • wickL2 (s • u i)

noncomputable def linearSum : GaussL2 d := ∑ i, c i • linearL2 (u i)

private lemma inner_wickSum (s t : ℝ) :
    ⟪wickSum u c s, wickSum u c t⟫ = kernelSum u c (s * t) := by
  simp only [wickSum, kernelSum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_wick, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (u j) (u i), mul_comm t s]

private lemma inner_wickSum_linearSum (s : ℝ) :
    ⟪wickSum u c s, linearSum u c⟫ = s * chaosEnergy u c 1 := by
  simp only [wickSum, linearSum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_wick_linear, chaosEnergy, pow_one, Nat.factorial_one, Nat.cast_one, div_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (u j) (u i)]
  ring

private lemma inner_linearSum : ⟪linearSum u c, linearSum u c⟫ = chaosEnergy u c 1 := by
  simp only [linearSum, chaosEnergy, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_linear, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (u i) (u j)]

private lemma kernel_tail {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    (kernelSum u c (t ^ 2) - kernelSum u c (-(t ^ 2))) / (2 * t ^ 2) - chaosEnergy u c 1 ≤
      t ^ 4 * kernelSum u c 1 := by
  have H := (((chaosEnergy_sum u c (t ^ 2)).sub (chaosEnergy_sum u c (-(t ^ 2)))).div_const
    (2 * t ^ 2)).sub (hasSum_ite_eq 1 (chaosEnergy u c 1))
  have he (k : ℕ) :
      (((t ^ 2) ^ k * chaosEnergy u c k - (-(t ^ 2)) ^ k * chaosEnergy u c k) / (2 * t ^ 2) -
        (if k = 1 then chaosEnergy u c 1 else 0)) =
      (if Odd k ∧ 3 ≤ k then t ^ (2 * (k - 1)) else 0) * chaosEnergy u c k := by
    rcases Nat.even_or_odd k with hev | hod
    · have h₁ : k ≠ 1 := fun e => by simp [e] at hev
      simp [hev.neg_pow, (Nat.not_odd_iff_even.mpr hev), h₁]
    · by_cases h₁ : k = 1
      · subst k
        simp
        field_simp
        ring
      · have hk : 3 ≤ k := by obtain ⟨j, hj⟩ := hod; omega
        have hpow : (t ^ 2) ^ k = t ^ (2 * (k - 1)) * t ^ 2 := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        simp only [hod.neg_pow, h₁, if_false, sub_zero, if_pos (show Odd k ∧ 3 ≤ k from ⟨hod, hk⟩), hpow]
        field_simp
        ring
  change HasSum (fun k : ℕ => _ - (if k = 1 then chaosEnergy u c 1 else 0)) _ at H
  simp_rw [he] at H
  simpa [kernelSum] using H.tsum_eq.symm.le.trans (odd_tail_bound u c ⟨ht.le, ht₁⟩)

lemma finite_wick_error {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ‖(2 * t)⁻¹ • (wickSum u c t - wickSum u c (-t)) - linearSum u c‖ ^ 2 ≤
      t ^ 4 * ‖wickSum u c 1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hl (s : ℝ) : ⟪linearSum u c, wickSum u c s⟫ = s * chaosEnergy u c 1 := by
    rw [real_inner_comm, inner_wickSum_linearSum]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_wickSum, inner_wickSum_linearSum, inner_linearSum,
    hl, neg_mul, mul_neg, ← sq, one_pow]
  convert kernel_tail u c ht ht₁ using 1
  field_simp
  ring

end FiniteSums

noncomputable def linearEmbedding (d : ℕ) : Euclidean d →ₗᵢ[ℝ] GaussL2 d where
  toFun := linearL2
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(linear_memLp (u + v)).coeFn_toLp, (linear_memLp u).coeFn_toLp,
      (linear_memLp v).coeFn_toLp, Lp.coeFn_add (linearL2 u) (linearL2 v)] with x hs hu hv hx
    change linearL2 (u + v) x = _ at hs
    change linearL2 u x = _ at hu
    change linearL2 v x = _ at hv
    change linearL2 (u + v) x = (linearL2 u + linearL2 v) x
    rw [hs, hx, Pi.add_apply, hu, hv, inner_add_left]
  map_smul' t u := by
    apply Lp.ext
    filter_upwards [(linear_memLp (t • u)).coeFn_toLp, (linear_memLp u).coeFn_toLp,
      Lp.coeFn_smul t (linearL2 u)] with x hs hu hx
    change linearL2 (t • u) x = _ at hs
    change linearL2 u x = _ at hu
    simp [hs, hu, hx, real_inner_smul_left]
  norm_map' u := by
    change ‖linearL2 u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using inner_linear u u

noncomputable def firstChaos (d : ℕ) : GaussL2 d →L[ℝ] GaussL2 d :=
  let J := (linearEmbedding d).toContinuousLinearMap
  J.comp J.adjoint

lemma firstChaos_wick (u : Euclidean d) : firstChaos d (wickL2 u) = linearL2 u := by
  let J := (linearEmbedding d).toContinuousLinearMap
  have he : J.adjoint (wickL2 u) = u := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact inner_wick_linear _ _
  change J (J.adjoint (wickL2 u)) = _
  rw [he]
  rfl

noncomputable def mehler {t : ℝ} (ht : t ∈ Icc (-1) 1) : GaussL2 d →L[ℝ] GaussL2 d :=
  let μ := gaussian d
  let I := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ Prod.fst (measurePreserving_fst (μ := μ) (ν := μ))
  let J := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ (mix t) (mix_measurePreserving (d := d) ht)
  I.toContinuousLinearMap.adjoint.comp J.toContinuousLinearMap

lemma mehler_pairing {t : ℝ} (ht : t ∈ Icc (-1) 1) (f g : GaussL2 d) :
    ⟪mehler ht f, g⟫ = ∫ x, (∫ y, f (mix t (x, y)) ∂gaussian d) * g x ∂gaussian d := by
  let μ := gaussian d
  have hfst : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hmix := mix_measurePreserving (d := d) ht
  rw [mehler, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    MeasureTheory.L2.inner_def]
  have hi := ((Lp.memLp f).comp_measurePreserving hmix).integrable_mul
    ((Lp.memLp g).comp_measurePreserving hfst)
  calc
    _ = ∫ p, f (mix t p) * g p.1 ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving f hmix, Lp.coeFn_compMeasurePreserving g hfst]
        with p hf hg
      change inner ℝ (Lp.compMeasurePreserving _ _ f p) (Lp.compMeasurePreserving _ _ g p) = _
      rw [hf, hg]
      simp [mul_comm]
    _ = _ := by
      change Integrable (fun p => f (mix t p) * g p.1) (μ.prod μ) at hi
      rw [integral_prod _ hi]
      simp [integral_mul_const, μ]

lemma mehler_on_wick {t : ℝ} (ht : t ∈ Icc (-1) 1) (u : Euclidean d) :
    mehler ht (wickL2 u) = wickL2 (t • u) := by
  apply ext_inner_right ℝ
  intro g
  rw [mehler_pairing, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have h := (mix_measurePreserving (d := d) ht).quasiMeasurePreserving.ae_eq_comp
    (wick_memLp u).coeFn_toLp
  filter_upwards [Measure.ae_ae_of_ae_prod h, (wick_memLp (t • u)).coeFn_toLp] with x hx hx'
  change wickL2 (t • u) x = _ at hx'
  change (fun y => wickL2 u (mix t (x, y))) =ᵐ[gaussian d] (fun y => wick u (mix t (x, y))) at hx
  rw [hx', ← mehler_wick ht u x, integral_congr_ae hx]
  simp [mul_comm]

lemma scalar_mehler_error {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (f : GaussL2 d) :
    let hp : t ∈ Icc (-1) 1 := ⟨by linarith, ht₁⟩
    let hn : -t ∈ Icc (-1) 1 := ⟨by linarith, by linarith⟩
    ‖(2 * t)⁻¹ • (mehler hp f - mehler hn f) - firstChaos d f‖ ^ 2 ≤ t ^ 4 * ‖f‖ ^ 2 := by
  intro hp hn
  let V := Submodule.span ℝ (range (wickL2 (d := d)))
  have hclosed : IsClosed {g : GaussL2 d |
      ‖(2 * t)⁻¹ • (mehler hp g - mehler hn g) - firstChaos d g‖ ^ 2 ≤ t ^ 4 * ‖g‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have he : f ∈ closure (V : Set (GaussL2 d)) := by
    rw [← Submodule.topologicalClosure_coe, wick_span_dense]
    trivial
  refine hclosed.closure_subset (closure_mono ?_ he)
  intro g hg
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let u := fun i : c.support => (i : Euclidean d)
  let a := fun i : c.support => c i
  have hg' : wickSum u a 1 = g := by
    simp only [wickSum, u, a, one_smul]
    exact (Finset.sum_coe_sort c.support (fun x => c x • wickL2 x)).trans hc
  change ‖_‖ ^ 2 ≤ _ * ‖g‖ ^ 2
  rw [← hg']
  convert finite_wick_error u a ht ht₁ using 2
  simp [wickSum, linearSum, map_sum, mehler_on_wick, firstChaos_wick]

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

lemma trace_bound_of_det_growth (B : Square d) {b : ℝ}
    (h : ∀ s : ℝ, 0 < s → (1 + s • B).det ≤ (1 + s * b) ^ d) :
    B.trace ≤ d * b := by
  let p := (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C).det.divX.divX
  have hd : HasDerivAt (fun s : ℝ => (1 + s • B).det) B.trace 0 := by
    rw [show (fun s : ℝ => (1 + s • B).det) = (fun s => 1 + B.trace * s + p.eval s * s ^ 2)
      from funext (fun s => Matrix.det_one_add_smul s B)]
    simpa [Pi.add_def, Pi.mul_def] using!
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id 0).const_mul B.trace)).add
        ((p.hasDerivAt 0).mul ((hasDerivAt_id 0).pow 2)))
  have hb : HasDerivAt (fun s : ℝ => (1 + s * b) ^ d) (d * b) 0 := by
    simpa using! (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id 0).mul_const b)).pow d)
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp hb).2
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs₀ : (0 : ℝ) < s := hs
  simpa [slope_def_field] using div_le_div_of_nonneg_right (sub_le_sub_right (h s hs₀) 1) hs₀.le

lemma determinant_position (N : Seminorm ℝ (Square d))
    (hcompact : IsCompact {A | N A ≤ 1}) :
    ∃ A : Square d, A.det ≠ 0 ∧ N A ≤ 1 ∧ ∀ B : Square d, |B.trace| ≤ d * N (A * B) := by
  let a := (N 1 + 1)⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith [apply_nonneg N (1 : Square d)])
  have hfeas : N (a • (1 : Square d)) ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg ha.le]
    exact (inv_mul_le_iff₀ (by linarith [apply_nonneg N (1 : Square d)])).mpr (by simp)
  obtain ⟨A, hA, hmax⟩ := hcompact.exists_isMaxOn ⟨_, hfeas⟩
    ((continuous_id.matrix_det.abs).continuousOn)
  have hdet : 0 < |A.det| := by
    refine lt_of_lt_of_le ?_ (hmax hfeas)
    change 0 < |(a • (1 : Square d)).det|
    simp [ha.ne']
  change N A ≤ 1 at hA
  refine ⟨A, abs_pos.mp hdet, hA, ?_⟩
  have htrace (B : Square d) : B.trace ≤ d * N (A * B) := by
    apply trace_bound_of_det_growth
    intro s hs
    let k := 1 + s * N (A * B)
    have hk : 0 < k := by dsimp [k]; linarith [mul_nonneg hs.le (apply_nonneg N (A * B))]
    have hbound : N (A * (1 + s • B)) ≤ k := by
      rw [mul_add, mul_one, mul_smul_comm]
      refine (map_add_le_add N _ _).trans ?_
      rw [map_smul_eq_mul, Real.norm_of_nonneg hs.le]
      exact add_le_add_left hA _
    have htrial : N (k⁻¹ • (A * (1 + s • B))) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_le_iff₀ hk, mul_one]
      exact hbound
    have hm := hmax htrial
    change |(k⁻¹ • (A * (1 + s • B))).det| ≤ |A.det| at hm
    rw [Matrix.det_smul, Matrix.det_mul, abs_mul, abs_mul, Fintype.card_fin, inv_pow,
      abs_of_pos (inv_pos.mpr (pow_pos hk d)), inv_mul_le_iff₀ (pow_pos hk d), mul_comm (k ^ d)] at hm
    exact (le_abs_self _).trans ((mul_le_mul_iff_right₀ hdet).mp hm)
  intro B
  exact abs_le.mpr ⟨by simpa using (neg_le_neg (htrace (-B))), htrace B⟩

noncomputable abbrev VectorL2 (d : ℕ) := Lp (Euclidean d) 2 (gaussian d)

private noncomputable def gaugeRV (hK : IsSymmetricBody K) (f : VectorL2 d) : GaussL2 d :=
  let hc := hK.2.1.lipschitz_gauge (mem_interior_iff_mem_nhds.mp (origin_interior hK))
  hc.choose_spec.compLp gauge_zero f

private lemma gaugeRV_ae (hK : IsSymmetricBody K) (f : VectorL2 d) :
    gaugeRV hK f =ᵐ[gaussian d] (fun x => gauge K (f x)) :=
  (hK.2.1.lipschitz_gauge (mem_interior_iff_mem_nhds.mp (origin_interior hK))).choose_spec.coeFn_compLp gauge_zero f

noncomputable def gaussianGauge (hK : IsSymmetricBody K) : Seminorm ℝ (VectorL2 d) := by
  let G := gaugeRV hK
  have hn := mem_interior_iff_mem_nhds.mp (origin_interior hK)
  have hb : Balanced ℝ K := (balanced_iff_neg_mem hK.2.1).mpr hK.2.2.2
  refine Seminorm.of (fun f => ‖G f‖) (fun f g => ?_) (fun t f => ?_)
  · refine (Lp.norm_le_norm_of_ae_le (g := G f + G g) ?_).trans (norm_add_le _ _)
    filter_upwards [gaugeRV_ae hK (f + g), gaugeRV_ae hK f, gaugeRV_ae hK g,
      Lp.coeFn_add f g, Lp.coeFn_add (G f) (G g)] with x hs hf hg hfg hG
    change ‖gaugeRV hK (f + g) x‖ ≤ ‖(G f + G g) x‖
    rw [hs, hG, Pi.add_apply]
    change G f x = _ at hf
    change G g x = _ at hg
    rw [hf, hg, hfg, Pi.add_apply, Real.norm_of_nonneg (gauge_nonneg _),
      Real.norm_of_nonneg (add_nonneg (gauge_nonneg _) (gauge_nonneg _))]
    exact gauge_add_le hK.2.1 (absorbent_nhds_zero hn) _ _
  · have he : G (t • f) = ‖t‖ • G f := by
      apply Lp.ext
      filter_upwards [gaugeRV_ae hK (t • f), gaugeRV_ae hK f, Lp.coeFn_smul t f,
        Lp.coeFn_smul ‖t‖ (G f)] with x hs hf htf hG
      change G (t • f) x = _ at hs
      change G f x = _ at hf
      rw [hs, hG, Pi.smul_apply, hf, htf, Pi.smul_apply, gauge_smul hb, smul_eq_mul]
    rw [he, norm_smul, norm_norm]

lemma gaussianGauge_continuous (hK : IsSymmetricBody K) : Continuous (gaussianGauge hK) := by
  let hc := hK.2.1.lipschitz_gauge (mem_interior_iff_mem_nhds.mp (origin_interior hK))
  change Continuous (fun f : VectorL2 d => ‖hc.choose_spec.compLp gauge_zero f‖)
  exact (hc.choose_spec.continuous_compLp gauge_zero).norm

lemma gaussianGauge_eq_zero (hK : IsSymmetricBody K) (f : VectorL2 d) :
    gaussianGauge hK f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ map_zero _⟩
  have hg : gaugeRV hK f = 0 := norm_eq_zero.mp h
  apply Lp.ext
  filter_upwards [gaugeRV_ae hK f, (Lp.eq_zero_iff_ae_eq_zero.mp hg),
    Lp.coeFn_zero (Euclidean d) 2 (gaussian d)] with x hx hzero h₀
  rw [h₀]
  apply (gauge_eq_zero (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (origin_interior hK)))
    (hK.1.isVonNBounded ℝ)).mp
  exact hx.symm.trans hzero

noncomputable def matrixRV (d : ℕ) : Square d →ₗ[ℝ] VectorL2 d :=
  let X := (IsGaussian.memLp_two_id (μ := gaussian d)).toLp id
  let I := ContinuousLinearMap.id ℝ (Euclidean d →L[ℝ] Euclidean d)
  ((I.compLpₗ₂ 2 (gaussian d)).flip X).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearMap

lemma matrixRV_ae (A : Square d) :
    matrixRV d A =ᵐ[gaussian d] fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) A x := by
  let X := (IsGaussian.memLp_two_id (μ := gaussian d)).toLp id
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) A).compLp X =ᵐ[gaussian d] _
  filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLp X,
    (IsGaussian.memLp_two_id (μ := gaussian d)).coeFn_toLp] with x hx hX
  exact hx.trans (congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) A) hX)

lemma matrixRV_injective : Function.Injective (matrixRV d) := by
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro A hA
  change matrixRV d A = 0 at hA
  have hz := (matrixRV_ae A).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hA)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hL (v : Euclidean d) : L.adjoint v = 0 := by
    apply (linearEmbedding d).injective
    rw [map_zero]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [(linear_memLp (L.adjoint v)).coeFn_toLp, hz] with x hx hzero
    change linearL2 (L.adjoint v) x = 0
    rw [show linearL2 (L.adjoint v) x = ⟪L.adjoint v, x⟫ from hx,
      L.adjoint_inner_left, show L x = 0 from hzero, inner_zero_right]
  have hL' : L.adjoint = 0 := ContinuousLinearMap.ext hL
  change A = 0
  apply Matrix.toEuclideanCLM.injective
  change L = _
  rw [← ContinuousLinearMap.adjoint_adjoint L, hL', map_zero, map_zero]

private lemma compact_seminorm_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (N : Seminorm ℝ E) (hc : Continuous N)
    (hz : ∀ x, N x = 0 → x = 0) : IsCompact {x | N x ≤ 1} := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact (Set.toFinite _).isCompact
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hv₁ := mem_sphere_zero_iff_norm.mp hv
  have hpos : 0 < N v := lt_of_le_of_ne (apply_nonneg N v) fun he => by
    simp [hz v he.symm] at hv₁
  apply isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const)
  apply (isBounded_closedBall (x := (0 : E)) (r := (N v)⁻¹)).subset
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_cases hx₀ : x = 0
  · simp [hx₀, hpos.le]
  have hxpos := norm_pos_iff.mpr hx₀
  have hh := hmin (a := ‖x‖⁻¹ • x) (by simp [norm_smul, hx₀])
  change N v ≤ N (‖x‖⁻¹ • x) at hh
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_eq_div] at hh
  rw [← one_div, le_div_iff₀ hpos, mul_comm]
  exact ((le_div_iff₀ hxpos).mp hh).trans hx

noncomputable def ell (hK : IsSymmetricBody K) : Seminorm ℝ (Square d) :=
  (gaussianGauge hK).comp (matrixRV d)

open scoped Matrix.Norms.Elementwise in
lemma ell_position (hK : IsSymmetricBody K) :
    ∃ A : Square d, A.det ≠ 0 ∧ ell hK A ≤ 1 ∧ ∀ B : Square d,
      |B.trace| ≤ d * ell hK (A * B) := by
  apply determinant_position
  apply compact_seminorm_ball (ell hK)
  · exact (gaussianGauge_continuous hK).comp (matrixRV d).continuous_of_finiteDimensional
  · intro A h
    apply matrixRV_injective
    rw [map_zero]
    exact (gaussianGauge_eq_zero hK _).mp h

noncomputable def coordRV (i : Fin d) : VectorL2 d →L[ℝ] GaussL2 d :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) i).compLpL 2 (gaussian d)

lemma coordRV_ae (i : Fin d) (f : VectorL2 d) :
    coordRV i f =ᵐ[gaussian d] (fun x => f x i) :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) i : Euclidean d →L[ℝ] ℝ).coeFn_compLpL f

noncomputable def liftRV (U : GaussL2 d →L[ℝ] GaussL2 d) (f : VectorL2 d) : VectorL2 d :=
  let v := fun x => WithLp.toLp 2 (fun i => U (coordRV i f) x)
  (show MemLp v 2 (gaussian d) from MemLp.of_eval_piLp fun i => Lp.memLp (U (coordRV i f))).toLp v

lemma liftRV_ae (U : GaussL2 d →L[ℝ] GaussL2 d) (f : VectorL2 d) :
    liftRV U f =ᵐ[gaussian d] (fun x => WithLp.toLp 2 (fun i => U (coordRV i f) x)) :=
  (MemLp.of_eval_piLp fun i => Lp.memLp (U (coordRV i f))).coeFn_toLp

lemma coordRV_lift (U : GaussL2 d →L[ℝ] GaussL2 d) (f : VectorL2 d) (i : Fin d) :
    coordRV i (liftRV U f) = U (coordRV i f) := by
  apply Lp.ext
  filter_upwards [coordRV_ae i (liftRV U f), liftRV_ae U f] with x hx hv
  rw [hx, hv]

lemma vector_norm_sq (f : VectorL2 d) : ‖f‖ ^ 2 = ∑ i, ‖coordRV i f‖ ^ 2 := by
  have he (g : GaussL2 d) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂gaussian d := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp [sq]
  simp_rw [he]
  rw [← integral_finsetSum]
  · rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i => coordRV_ae i f)] with x hx
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (hx i).symm
  · intro i _
    exact (Lp.memLp (coordRV i f)).integrable_sq

lemma liftRV_norm_le (U : GaussL2 d →L[ℝ] GaussL2 d) {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ g, ‖U g‖ ≤ c * ‖g‖) (f : VectorL2 d) : ‖liftRV U f‖ ≤ c * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [vector_norm_sq, mul_pow, vector_norm_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [coordRV_lift, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hU _) _

lemma gauge_transfer (hK : IsSymmetricBody K) (U : VectorL2 d → VectorL2 d)
    {c : ℝ} (hc : 0 ≤ c) (hU : ∀ f, ‖U f‖ ≤ c * ‖f‖)
    (hcomm : ∀ (T : Euclidean d ≃L[ℝ] Euclidean d) f,
      T.toContinuousLinearMap.compLp (U f) = U (T.toContinuousLinearMap.compLp f))
    (f : VectorL2 d) : gaussianGauge hK (U f) ≤ (d * c) * gaussianGauge hK f := by
  obtain ⟨A, hA⟩ := auerbach_gauge hK
  let T := A.toContinuousLinearEquiv.symm
  let S := T.toContinuousLinearMap
  have hnorm (g : VectorL2 d) : ‖S.compLp g‖ ≤ Real.sqrt d * gaussianGauge hK g := by
    change ‖S.compLp g‖ ≤ Real.sqrt d * ‖gaugeRV hK g‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [S.coeFn_compLp g, gaugeRV_ae hK g] with x hs hg
    rw [hs, hg, Real.norm_of_nonneg (gauge_nonneg _)]
    simpa [S, T] using (hA (T (g x))).1
  have hg (g : VectorL2 d) : gaussianGauge hK g ≤ Real.sqrt d * ‖S.compLp g‖ := by
    change ‖gaugeRV hK g‖ ≤ Real.sqrt d * ‖S.compLp g‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [S.coeFn_compLp g, gaugeRV_ae hK g] with x hs hg
    rw [hs, hg, Real.norm_of_nonneg (gauge_nonneg _)]
    simpa [S, T] using (hA (T (g x))).2
  calc
    _ ≤ Real.sqrt d * ‖S.compLp (U f)‖ := hg _
    _ = Real.sqrt d * ‖U (S.compLp f)‖ := by rw [hcomm T f]
    _ ≤ Real.sqrt d * (c * (Real.sqrt d * gaussianGauge hK f)) :=
      mul_le_mul_of_nonneg_left ((hU _).trans (mul_le_mul_of_nonneg_left (hnorm f) hc))
        (Real.sqrt_nonneg _)
    _ = _ := by rw [show Real.sqrt d * (c * (Real.sqrt d * gaussianGauge hK f)) = (Real.sqrt d ^ 2 * c) * gaussianGauge hK f by ring, Real.sq_sqrt (Nat.cast_nonneg d)]

lemma coordRV_ext {f g : VectorL2 d} (h : ∀ i, coordRV i f = coordRV i g) : f = g := by
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => (coordRV_ae i f).symm.trans ((h i) ▸ coordRV_ae i g))] with x hx
  exact PiLp.ext hx

private lemma functionalRV (L : Euclidean d →L[ℝ] ℝ) (f : VectorL2 d) :
    L.compLp f = ∑ i, L (EuclideanSpace.basisFun (Fin d) ℝ i) • coordRV i f := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let a := fun i => L (b i)
  apply Lp.ext
  filter_upwards [L.coeFn_compLp f, Lp.coeFn_finsetSum Finset.univ (fun i => a i • coordRV i f),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (a i) (coordRV i f)),
    ae_all_iff.mpr (fun i => coordRV_ae i f)] with x hL hs ha hf
  rw [hL, hs, Finset.sum_apply]
  calc
    _ = L (∑ i, f x i • b i) := congrArg L (b.sum_repr (f x)).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, ha i, Pi.smul_apply, hf i, smul_eq_mul, smul_eq_mul, mul_comm]

lemma liftRV_comm (U : GaussL2 d →L[ℝ] GaussL2 d) (T : Euclidean d ≃L[ℝ] Euclidean d)
    (f : VectorL2 d) : T.toContinuousLinearMap.compLp (liftRV U f) = liftRV U (T.toContinuousLinearMap.compLp f) := by
  let S := T.toContinuousLinearMap
  have he (i : Fin d) (g : VectorL2 d) :
      coordRV i (S.compLp g) = ((PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp S).compLp g := by
    let L := (PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp S
    apply Lp.ext
    filter_upwards [coordRV_ae i (S.compLp g), S.coeFn_compLp g, L.coeFn_compLp g] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  apply coordRV_ext
  intro i
  rw [coordRV_lift, he, he, functionalRV, functionalRV, map_sum]
  simp only [map_smul, coordRV_lift]

lemma mehler_ae {t : ℝ} (ht : t ∈ Icc (-1) 1) (f : GaussL2 d) :
    mehler ht f =ᵐ[gaussian d] (fun x => ∫ y, f (mix t (x,y)) ∂gaussian d) := by
  let μ := gaussian d
  let F := fun p => f (mix t p)
  let v := fun x => ∫ y, F (x,y) ∂μ
  have hF : MemLp F 2 (μ.prod μ) := (Lp.memLp f).comp_measurePreserving (mix_measurePreserving ht)
  have hi := hF.integrable (by norm_num)
  have hv : MemLp v 2 μ := by
    have hm : AEStronglyMeasurable v μ := hF.aestronglyMeasurable.integral_prod_right'
    apply (memLp_two_iff_integrable_sq hm).mpr
    apply hF.integrable_sq.integral_prod_left.mono' (hm.pow 2)
    filter_upwards [hi.prod_right_ae, hF.integrable_sq.prod_right_ae] with x hx hx'
    change ‖v x ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (by fun_prop) isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hx hx'
  have he : mehler ht f = hv.toLp v := by
    apply ext_inner_right ℝ
    intro g
    rw [mehler_pairing, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply, mul_comm]
  exact he ▸ hv.coeFn_toLp

lemma liftRV_mehler_ae {t : ℝ} (ht : t ∈ Icc (-1) 1) (f : VectorL2 d) :
    liftRV (mehler ht) f =ᵐ[gaussian d] (fun x => ∫ y, f (mix t (x,y)) ∂gaussian d) := by
  let μ := gaussian d
  have hpres := mix_measurePreserving (d := d) ht
  have hi := hpres.integrable_comp_of_integrable ((Lp.memLp f).integrable (by norm_num))
  have hc (i : Fin d) := Measure.ae_ae_of_ae_prod (hpres.quasiMeasurePreserving.ae_eq_comp (coordRV_ae i f))
  filter_upwards [liftRV_ae (mehler ht) f, ae_all_iff.mpr (fun i => mehler_ae ht (coordRV i f)),
    ae_all_iff.mpr hc, hi.prod_right_ae] with x hv hm hc' hx
  rw [hv]
  apply PiLp.ext
  intro i
  change mehler ht (coordRV i f) x = _
  rw [hm i]
  calc
    _ = ∫ y, f (mix t (x,y)) i ∂μ := integral_congr_ae (hc' i)
    _ = _ := (PiLp.proj 2 (fun _ : Fin d => ℝ) i : Euclidean d →L[ℝ] ℝ).integral_comp_comm hx

lemma gaussianGauge_sq (hK : IsSymmetricBody K) (f : VectorL2 d) :
    gaussianGauge hK f ^ 2 = ∫ x, gauge K (f x) ^ 2 ∂gaussian d := by
  change ‖gaugeRV hK f‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaugeRV_ae hK f] with x hx
  simp [hx, sq]

lemma liftRV_mehler_contraction {t : ℝ} (ht : t ∈ Icc (-1) 1) (hK : IsSymmetricBody K)
    (f : VectorL2 d) : gaussianGauge hK (liftRV (mehler ht) f) ≤ gaussianGauge hK f := by
  apply (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
  rw [gaussianGauge_sq, gaussianGauge_sq]
  have hi := (Lp.memLp (gaugeRV hK f)).integrable_sq
  have hi' : Integrable (fun x => gauge K (f x) ^ 2) (gaussian d) :=
    hi.congr ((gaugeRV_ae hK f).fun_comp (· ^ 2))
  refine le_trans (le_of_eq (integral_congr_ae ((liftRV_mehler_ae ht f).fun_comp (fun y => gauge K y ^ 2)))) ?_
  exact mehler_contraction ht hK ((Lp.memLp f).integrable (by norm_num)) hi'

lemma firstChaos_gauge_bound (hK : IsSymmetricBody K) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (f : VectorL2 d) : gaussianGauge hK (liftRV (firstChaos d) f) ≤
      (t⁻¹ + d * t ^ 2) * gaussianGauge hK f := by
  let hp : t ∈ Icc (-1) 1 := ⟨by linarith, ht₁⟩
  let hn : -t ∈ Icc (-1) 1 := ⟨by linarith, by linarith⟩
  let s := (2*t)⁻¹
  let D : GaussL2 d →L[ℝ] GaussL2 d := s • (mehler hp - mehler hn)
  let U := D - firstChaos d
  let N := gaussianGauge hK
  have herr : ∀ g, ‖U g‖ ≤ t ^ 2 * ‖g‖ := by
    intro g
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg t) (norm_nonneg g))).mp
    rw [mul_pow, ← pow_mul]
    exact scalar_mehler_error ht ht₁ g
  have hU := gauge_transfer hK (liftRV U) (sq_nonneg t) (liftRV_norm_le U (sq_nonneg t) herr) (liftRV_comm U) f
  have hP : liftRV (firstChaos d) f = liftRV D f - liftRV U f := by
    apply coordRV_ext
    intro i
    simp [map_sub, coordRV_lift, U]
  have hD : liftRV D f = s • (liftRV (mehler hp) f - liftRV (mehler hn) f) := by
    apply coordRV_ext
    intro i
    simp [map_smul, map_sub, coordRV_lift, D]
  have h₁ := liftRV_mehler_contraction hp hK f
  have h₂ := liftRV_mehler_contraction hn hK f
  have hs : 0 ≤ s := inv_nonneg.mpr (by positivity)
  have he : s * (N f + N f) = t⁻¹ * N f := by dsimp [s]; field_simp; ring
  have hb : N (liftRV D f) ≤ t⁻¹ * N f := by
    rw [hD, map_smul_eq_mul, Real.norm_of_nonneg hs, ← he]
    apply mul_le_mul_of_nonneg_left _ hs
    exact (map_sub_le_add N _ _).trans (add_le_add h₁ h₂)
  rw [hP, add_mul]
  exact (map_sub_le_add N _ _).trans (add_le_add hb hU)

lemma firstChaos_gauge (hK : IsSymmetricBody K) (hd : 1 ≤ d) (f : VectorL2 d) :
    gaussianGauge hK (liftRV (firstChaos d) f) ≤
      (2 * (d : ℝ) ^ (1 / 3 : ℝ)) * gaussianGauge hK f := by
  let m := (d : ℝ) ^ (1 / 3 : ℝ)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : 1 ≤ m := Real.one_le_rpow hd' (by norm_num)
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hc : m ^ 3 = d := by
    dsimp [m]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    norm_num
  have he : (m⁻¹)⁻¹ + (d : ℝ) * (m⁻¹)^2 = 2 * m := by rw [← hc]; field_simp; norm_num
  rw [← he]
  exact firstChaos_gauge_bound hK (inv_pos.mpr hp) ((inv_le_one₀ hp).mpr hm) f

lemma gauge_tail (h : IsSymmetricBody K) {r : ℝ} (hr : 0 < r) :
    r * volume.real (unitBall d \ (r • K)) ≤ ∫ x in unitBall d, gauge K x := by
  have hc := continuous_gauge h.2.1 (mem_interior_iff_mem_nhds.mp (origin_interior h))
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 1)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => gauge_nonneg (s := K) x)) hi r
  rw [measureReal_restrict_apply' measurableSet_closedBall] at hm
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ ?_) hr.le) hm
  · intro x hx
    exact ⟨(lt_of_not_ge <| mt (gauge_mem_smul_iff h hr x).mpr hx.2).le, hx.1⟩
  · exact measure_ne_top_of_subset inter_subset_right (isCompact_closedBall _ _).measure_lt_top.ne

lemma dimension_threshold (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d ≥ D, C * (d : ℝ) ^ (1 / 3 : ℝ) ≤ η * Real.sqrt d := by
  have ht := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (C / η)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  refine ⟨max N 2, le_max_right _ _, fun d hd => ?_⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : C ≤ η * (d : ℝ) ^ (1 / 6 : ℝ) :=
    (div_le_iff₀ hη).mp (hN d (le_trans (le_max_left _ _) hd)) |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ η * (d : ℝ) ^ (1 / 6 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hdpos, Real.sqrt_eq_rpow]
      norm_num

def polar (K : Set (Euclidean d)) : Set (Euclidean d) :=
  (InnerProductSpace.toDual ℝ (Euclidean d)) ⁻¹' StrongDual.polar ℝ K

lemma polar_antitone (h : K ⊆ L) : polar L ⊆ polar K :=
  fun _ hy x hx => hy x (h hx)

lemma polar_closedBall {r : ℝ} (hr : 0 < r) :
    polar (closedBall (0 : Euclidean d) r) = closedBall 0 r⁻¹ := by
  ext x
  simp [polar, NormedSpace.polar_closedBall hr]

lemma polar_body (h : IsSymmetricBody K) : IsSymmetricBody (polar K) := by
  obtain ⟨r, hr, hin⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp (origin_interior h))
  obtain ⟨R, hR, hout⟩ := h.1.isBounded.subset_closedBall_lt 0 0
  have hp := polar_antitone hin
  rw [polar_closedBall hr] at hp
  have hq := polar_antitone hout
  rw [polar_closedBall hR] at hq
  have hc : IsClosed (polar K) := (NormedSpace.isClosed_polar ℝ K).preimage
    (InnerProductSpace.toDual ℝ (Euclidean d)).continuous
  refine ⟨isCompact_of_isClosed_isBounded hc (isBounded_closedBall.subset hp), ?_,
    ⟨0, mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds 0 (inv_pos.mpr hR)) hq)⟩,
    ?_⟩
  · exact ((LinearMap.polar_AbsConvex (B := (topDualPairing ℝ (Euclidean d)).flip) K).2).linear_preimage
      (InnerProductSpace.toDual ℝ (Euclidean d)).toLinearEquiv.toLinearMap
  · intro y hy x hx
    change ‖⟪-y, x⟫‖ ≤ 1
    simpa using (show ‖⟪y, x⟫‖ ≤ 1 from hy x hx)

lemma gauge_polar_le_of_inner_le (hK : IsSymmetricBody K) {x : Euclidean d} {b : ℝ}
    (hb : ∀ y ∈ K, ⟪x,y⟫ ≤ b) : gauge (polar K) x ≤ b := by
  have hb₀ : 0 ≤ b := by simpa using hb 0 (interior_subset (origin_interior hK))
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have ht₀ := hb₀.trans_lt ht
  apply gauge_le_of_mem ht₀.le
  rw [mem_smul_set_iff_inv_smul_mem₀ ht₀.ne']
  intro y hy
  change ‖⟪t⁻¹ • x,y⟫‖ ≤ 1
  rw [real_inner_smul_left, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le),
    inv_mul_le_iff₀ ht₀, mul_one, Real.norm_eq_abs]
  exact (abs_le.mpr ⟨by have hh := hb (-y) (hK.2.2.2 y hy); simpa using (neg_le_neg hh), hb y hy⟩).trans ht.le

lemma polar_norming_selection (hK : IsSymmetricBody K) {c : ℝ} (hc : c < 1) :
    ∃ u : Euclidean d → Euclidean d, Measurable u ∧ ∀ x, u x ∈ K ∧
      c * gauge (polar K) x ≤ ⟪x, u x⟫ := by
  classical
  let hP := polar_body hK
  have hn := mem_interior_iff_mem_nhds.mp (origin_interior hP)
  have hcG := continuous_gauge hP.2.1 hn
  have hz (x : Euclidean d) (hx : gauge (polar K) x = 0) : x = 0 :=
    (gauge_eq_zero (absorbent_nhds_zero hn) (hP.1.isVonNBounded ℝ)).mp hx
  have : Nonempty K := ⟨0, interior_subset (origin_interior hK)⟩
  let v := TopologicalSpace.denseSeq K
  let P := fun (x : Euclidean d) (n : ℕ) =>
    gauge (polar K) x = 0 ∨ c * gauge (polar K) x < ⟪x, (v n : Euclidean d)⟫
  have hex (x : Euclidean d) : ∃ n, P x n := by
    by_cases h : gauge (polar K) x = 0
    · exact ⟨0, Or.inl h⟩
    have hg : 0 < gauge (polar K) x := lt_of_le_of_ne (gauge_nonneg _) (Ne.symm h)
    have hlt : c * gauge (polar K) x < gauge (polar K) x := (mul_lt_iff_lt_one_left hg).mpr hc
    have hne : {y : K | c * gauge (polar K) x < ⟪x,(y : Euclidean d)⟫}.Nonempty := by
      by_contra hh
      exact hlt.not_ge (gauge_polar_le_of_inner_le hK (fun y hy => le_of_not_gt (fun h => hh ⟨⟨y,hy⟩,h⟩)))
    obtain ⟨n, hn'⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_mem_open
      (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)) hne
    exact ⟨n, Or.inr hn'⟩
  let j := fun x => Nat.find (hex x)
  have hj : Measurable j := measurable_find hex fun n =>
    (measurableSet_eq_fun hcG.measurable measurable_const).union
      (measurableSet_lt (measurable_const.mul hcG.measurable) (measurable_id.inner measurable_const))
  refine ⟨fun x => v (j x), (measurable_of_countable (f := fun n => (v n : Euclidean d))).comp hj, fun x => ⟨(v _).property, ?_⟩⟩
  rcases Nat.find_spec (hex x) with h | h
  · simp [hz x h]
  · exact h.le

lemma gaussianGauge_polar_le (hK : IsSymmetricBody K) (g : VectorL2 d) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ f : VectorL2 d, ⟪g,f⟫ ≤ b * gaussianGauge hK f) :
    gaussianGauge (polar_body hK) g ≤ b := by
  let P := polar K
  let hP := polar_body hK
  let v := gaugeRV hP g
  let a := gaussianGauge hP g
  have ha : 0 ≤ a := apply_nonneg _ _
  rcases ha.eq_or_lt with he | hp
  · exact he.ge.trans hb
  by_contra! hbad
  have hbad' : b < a := hbad
  obtain ⟨c, hc, hc'⟩ := exists_between ((div_lt_one hp).mpr hbad')
  obtain ⟨u, hu, hmem⟩ := polar_norming_selection hK hc'
  obtain ⟨R, hR, hKR⟩ := hK.1.isBounded.subset_closedBall_lt 0 0
  let w := fun x => gauge P (g x)
  have hw : MemLp w 2 (gaussian d) := (memLp_congr_ae (gaugeRV_ae hP g)).mp (Lp.memLp v)
  let F := fun x => w x • u (g x)
  have hF : MemLp F 2 (gaussian d) := by
    apply (hw.const_mul R).mono' (hw.aestronglyMeasurable.smul (hu.comp_aemeasurable (Lp.aestronglyMeasurable g).aemeasurable).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖w x • u (g x)‖ ≤ R * w x
      rw [norm_smul, Real.norm_of_nonneg (gauge_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hKR (hmem _).1)) (gauge_nonneg _)
  let f := hF.toLp F
  have hf : gaussianGauge hK f ≤ a := by
    apply Lp.norm_le_norm_of_ae_le (f := gaugeRV hK f) (g := v)
    filter_upwards [gaugeRV_ae hK f, gaugeRV_ae hP g, hF.coeFn_toLp] with x hf hv hFx
    change gaugeRV hK f x = _ at hf
    change f x = _ at hFx
    change v x = _ at hv
    rw [hf,hv,hFx, Real.norm_of_nonneg (gauge_nonneg _), Real.norm_of_nonneg (gauge_nonneg _)]
    change gauge K (w x • u (g x)) ≤ w x
    rw [gauge_smul_of_nonneg (gauge_nonneg _), smul_eq_mul]
    exact mul_le_of_le_one_right (gauge_nonneg _) (gauge_le_one_of_mem (hmem _).1)
  have hlow : c * a ^ 2 ≤ ⟪g,f⟫ := by
    change c * (gaussianGauge hP g) ^ 2 ≤ _
    rw [gaussianGauge_sq, ← integral_const_mul, MeasureTheory.L2.inner_def]
    apply integral_mono_ae (hw.integrable_sq.const_mul c) (MeasureTheory.L2.integrable_inner g f)
    filter_upwards [hF.coeFn_toLp] with x hx
    change f x = _ at hx
    rw [hx, show F x = w x • u (g x) from rfl, real_inner_smul_right]
    change c * w x ^ 2 ≤ w x * ⟪g x, u (g x)⟫
    calc
      _ = w x * (c * w x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmem _).2 (gauge_nonneg _)
  have hh := hlow.trans ((h f).trans (mul_le_mul_of_nonneg_left hf hb))
  exact ((div_lt_iff₀ hp).mp hc).not_ge ((le_of_mul_le_mul_right (a := a) (by nlinarith only [hh]) hp))

lemma vector_inner_coords (f g : VectorL2 d) : ⟪f,g⟫ = ∑ i, ⟪coordRV i f, coordRV i g⟫ := by
  have he := vector_norm_sq (f+g)
  simp only [map_add, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  linarith [vector_norm_sq f, vector_norm_sq g]

noncomputable def projectionMatrix (f : VectorL2 d) : Square d :=
  fun i j => ((linearEmbedding d).toContinuousLinearMap.adjoint (coordRV i f)) j

lemma firstChaos_matrixRV (f : VectorL2 d) :
    liftRV (firstChaos d) f = matrixRV d (projectionMatrix f) := by
  apply coordRV_ext
  intro i
  rw [coordRV_lift]
  let u := (linearEmbedding d).toContinuousLinearMap.adjoint (coordRV i f)
  apply Lp.ext
  filter_upwards [(linear_memLp u).coeFn_toLp, coordRV_ae i (matrixRV d (projectionMatrix f)),
    matrixRV_ae (projectionMatrix f)] with x hu hc hm
  change linearL2 u x = _ at hu
  change linearL2 u x = _
  rw [hu, hc, hm]
  change ⟪u,x⟫ = (projectionMatrix f).mulVec x.ofLp i
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, projectionMatrix, u, mul_comm]

lemma identity_pairing (f : VectorL2 d) : ⟪matrixRV d 1,f⟫ = (projectionMatrix f).trace := by
  let J := (linearEmbedding d).toContinuousLinearMap
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [vector_inner_coords, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  have he : coordRV i (matrixRV d 1) = J (e i) := by
    apply Lp.ext
    filter_upwards [coordRV_ae i (matrixRV d 1), matrixRV_ae (1 : Square d),
      (linear_memLp (e i)).coeFn_toLp] with x hc hm he
    change linearL2 (e i) x = _ at he
    change coordRV i (matrixRV d 1) x = linearL2 (e i) x
    rw [hc, hm, he, map_one, EuclideanSpace.basisFun_inner]
    rfl
  rw [he, ← J.adjoint_inner_right, EuclideanSpace.basisFun_inner]
  rfl

lemma body_preimage (hK : IsSymmetricBody K) (A : Euclidean d ≃L[ℝ] Euclidean d) :
    IsSymmetricBody (A ⁻¹' K) := by
  refine ⟨A.toHomeomorph.isCompact_preimage.mpr hK.1, hK.2.1.linear_preimage A.toLinearMap,
    ⟨0, ?_⟩, fun x hx => ?_⟩
  · change 0 ∈ interior (A.toHomeomorph ⁻¹' K)
    rw [← A.toHomeomorph.preimage_interior]
    change A 0 ∈ interior K
    simpa using origin_interior hK
  · change A (-x) ∈ K
    rw [map_neg]
    exact hK.2.2.2 _ hx

lemma gauge_preimage_equiv (A : Euclidean d ≃L[ℝ] Euclidean d) (x : Euclidean d) :
    gauge (A ⁻¹' K) x = gauge K (A x) := by
  simp [gauge_def', mem_preimage]

lemma ell_preimage_equiv (hK : IsSymmetricBody K) (A : Euclidean d ≃L[ℝ] Euclidean d)
    (M : Square d) (hA : ∀ x, A x = Matrix.toEuclideanCLM (𝕜 := ℝ) M x) (B : Square d) :
    ell (body_preimage hK A) B = ell hK (M*B) := by
  apply (sq_eq_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
  change gaussianGauge _ _ ^ 2 = gaussianGauge _ _ ^ 2
  rw [gaussianGauge_sq, gaussianGauge_sq]
  apply integral_congr_ae
  filter_upwards [matrixRV_ae B, matrixRV_ae (M*B)] with x hb hm
  rw [hb, hm, gauge_preimage_equiv, hA, map_mul]
  rfl

lemma gaussian_position (hK : IsSymmetricBody K) (hd : 1 ≤ d) :
    ∃ (L : Set (Euclidean d)) (A : Euclidean d ≃ₗ[ℝ] Euclidean d) (hL : IsSymmetricBody L),
      A '' L = K ∧ ell hL 1 ≤ Real.sqrt d ∧ ell (polar_body hL) 1 ≤ Real.sqrt d * (2 * (d : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨M, hdet, hN, htr⟩ := ell_position hK
  let a := Real.sqrt d
  have ha : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have ha₂ : a ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  let M' := a • M
  let S := Matrix.toEuclideanCLM (𝕜 := ℝ) M'
  have hu : IsUnit M' := (Matrix.isUnit_iff_isUnit_det M').mpr (isUnit_iff_ne_zero.mpr (by simp [M', ha.ne', hdet]))
  have hbij : Function.Bijective S := ContinuousLinearMap.isUnit_iff_bijective.mp
    (hu.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toMonoidHom)
  let A := (LinearEquiv.ofBijective S.toLinearMap hbij).toContinuousLinearEquiv
  let L := A ⁻¹' K
  let hL := body_preimage hK A
  have he := ell_preimage_equiv hK A M' (fun _ => rfl)
  refine ⟨L, A.toLinearEquiv, hL, A.surjective.image_preimage K, ?_, ?_⟩
  · rw [he, mul_one, show M' = a • M from rfl, map_smul_eq_mul, Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le hN
  apply gaussianGauge_polar_le hL _ (by positivity)
  intro f
  rw [identity_pairing]
  let B := projectionMatrix f
  calc
    B.trace ≤ |B.trace| := le_abs_self _
    _ ≤ d * ell hK (M * B) := htr B
    _ = a * gaussianGauge hL (liftRV (firstChaos d) f) := by
      rw [firstChaos_matrixRV]
      change _ = a * ell hL B
      rw [he, show M' * B = a • (M * B) from smul_mul_assoc _ _ _, map_smul_eq_mul, Real.norm_of_nonneg ha.le, ← ha₂]
      ring
    _ ≤ a * ((2 * (d : ℝ) ^ (1 / 3 : ℝ)) * gaussianGauge hL f) :=
      mul_le_mul_of_nonneg_left (firstChaos_gauge hL hd f) ha.le
    _ = _ := by ring

private noncomputable def radialWeight (r : ℝ) := Real.exp (-(1/2 : ℝ) * r ^ 2)

private lemma gaussian_volume_integral (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Euclidean d → ℝ,
      (∫ x, radialWeight ‖x‖ * f x) = C * ∫ x, f x ∂gaussian d := by
  let W := fun x : Euclidean d => radialWeight ‖x‖
  let C := ∫ x, W x
  have hc : 0 < C := by
    change 0 < ∫ x : Euclidean d, Real.exp (-(1/2 : ℝ) * ‖x‖ ^ 2)
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2)]
    positivity
  have hm : Measurable W := by dsimp [W, radialWeight]; fun_prop
  have hw (x : Euclidean d) : 0 ≤ W x := (Real.exp_pos _).le
  let μ := volume.withDensity (fun x => ENNReal.ofReal (W x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (Integrable.of_integral_ne_zero hc.ne').2
  let c : NNReal := ⟨C,hc.le⟩
  have HI (u : Euclidean d) : ∫ x, wick u x ∂μ = C := by
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
    have he (x : Euclidean d) : W x * wick u x = W (x-u) := by
      dsimp [W, radialWeight, wick]
      rw [← Real.exp_add]
      change Real.exp _ = Real.exp (-(1/2 : ℝ) * ‖x-u‖ ^ 2)
      congr 1
      rw [norm_sub_sq_real, real_inner_comm x u]
      ring
    simp_rw [he, integral_sub_right_eq_self W u]
    rfl
  have hμ : μ = c • gaussian d := by
    apply measure_eq_of_wick_integrals
    · exact fun u => Integrable.of_integral_ne_zero ((HI u).trans_ne hc.ne')
    · intro u
      rw [HI, integral_smul_nnreal_measure, wick_integral]
      change C = C * 1
      rw [mul_one]
  refine ⟨C, hc, fun f => ?_⟩
  have he := integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f (μ := volume)
  change (∫ x, f x ∂μ) = _ at he
  rw [hμ, integral_smul_nnreal_measure] at he
  change C * (∫ x, f x ∂gaussian d) = _ at he
  simpa only [ENNReal.toReal_ofReal (hw _), smul_eq_mul] using he.symm

private lemma integral_direction_mul (hd : 0 < d) (F : Euclidean d → ℝ) (W : ℝ → ℝ) :
    (∫ x : Euclidean d, F (‖x‖⁻¹ • x) * W ‖x‖) =
      (∫ θ : sphere (0 : Euclidean d) 1, F θ ∂volume.toSphere) *
      ∫ r : Ioi (0 : ℝ), W r ∂Measure.volumeIoiPow (Module.finrank ℝ (Euclidean d) - 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let E := Euclidean d
  let J := homeomorphUnitSphereProd E
  let H := fun x : E => F (‖x‖⁻¹ • x) * W ‖x‖
  let P := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => F p.1 * W p.2
  calc
    (∫ x, H x) = ∫ x : ({(0 : E)}ᶜ : Set E), H x ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl H, restrict_compl_singleton]
    _ = ∫ p, P p ∂volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      simpa only [P, H, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe] using (volume.measurePreserving_homeomorphUnitSphereProd (E := E)).integral_comp J.measurableEmbedding P
    _ = _ := integral_prod_mul (fun θ : sphere (0 : E) 1 => F θ) (fun r : Ioi (0 : ℝ) => W r)

private lemma radial_comparison (hd : 0 < d) (K : Set (Euclidean d)) :
    (∫ x in unitBall d, gauge K x ^ 2) * (∫ x, ‖x‖ ^ 2 ∂gaussian d) =
      (∫ x, gauge K x ^ 2 ∂gaussian d) * ∫ x in unitBall d, ‖x‖ ^ 2 := by
  obtain ⟨C,hC,hWeight⟩ := gaussian_volume_integral d
  let F := fun x : Euclidean d => gauge K x ^ 2
  let U := fun r : ℝ => if r ≤ 1 then r ^ 2 else 0
  let W := fun r : ℝ => radialWeight r * r ^ 2
  have hdir (x : Euclidean d) : F (‖x‖⁻¹ • x) * ‖x‖ ^ 2 = F x := by
    by_cases hz : x = 0
    · simp [hz,F]
    dsimp [F]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), smul_eq_mul]
    field_simp
  have he (w : ℝ → ℝ) :
      (∫ x : Euclidean d, F (‖x‖⁻¹ • x) * w ‖x‖) =
        (∫ θ : sphere (0 : Euclidean d) 1, F θ ∂volume.toSphere) *
        ∫ r : Ioi (0 : ℝ), w r ∂Measure.volumeIoiPow (Module.finrank ℝ (Euclidean d)-1) :=
    integral_direction_mul hd F w
  have h1 (w : ℝ → ℝ) := integral_direction_mul hd (fun _ : Euclidean d => (1 : ℝ)) w
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h1
  have hU (x : Euclidean d) : F (‖x‖⁻¹ • x) * U ‖x‖ = (unitBall d).indicator F x := by
    by_cases h : ‖x‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h)]
      simpa [U,h] using hdir x
    · rw [indicator_of_notMem (fun hx => h (mem_closedBall_zero_iff.mp hx))]
      simp [U,h]
  have hU₀ (x : Euclidean d) : U ‖x‖ = (unitBall d).indicator (fun z => ‖z‖^2) x := by
    by_cases h : ‖x‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h)]
      simp [U,h]
    · rw [indicator_of_notMem (fun hx => h (mem_closedBall_zero_iff.mp hx))]
      simp [U,h]
  have hW (x : Euclidean d) : F (‖x‖⁻¹ • x) * W ‖x‖ = radialWeight ‖x‖ * F x := by
    dsimp [W]
    rw [mul_left_comm, hdir]
  have hu := he U
  have hu₀ := h1 U
  have hw := he W
  have hw₀ := h1 W
  simp_rw [hU, integral_indicator measurableSet_closedBall] at hu
  simp_rw [hU₀, integral_indicator measurableSet_closedBall] at hu₀
  simp_rw [hW, hWeight] at hw
  change (∫ x : Euclidean d, radialWeight ‖x‖ * ‖x‖^2) = _ at hw₀
  rw [hWeight] at hw₀
  change (∫ x in unitBall d, F x) * _ = (∫ x, F x ∂gaussian d) * _
  apply (mul_left_cancel₀ hC.ne')
  calc
    _ = (∫ x in unitBall d, F x) * (C * ∫ x, ‖x‖ ^ 2 ∂gaussian d) := by ring
    _ = (C * ∫ x, F x ∂gaussian d) * (∫ x in unitBall d, ‖x‖ ^ 2) := by rw [hu, hw₀, hw, hu₀]; ring
    _ = _ := by ring

lemma gaussian_norm_moment (d : ℕ) : ∫ x : Euclidean d, ‖x‖^2 ∂gaussian d = d := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have he (i : Fin d) : ∫ x : Euclidean d, (x i)^2 ∂gaussian d = 1 := by
    have H := inner_linear (e i) (e i)
    rw [real_inner_self_eq_norm_sq (e i)] at H
    rw [← show ‖e i‖ ^ 2 = 1 by simp [e], ← H, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(linear_memLp (e i)).coeFn_toLp] with x hx
    change linearL2 (e i) x = _ at hx
    rw [hx, EuclideanSpace.basisFun_inner, Real.inner_apply, sq]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum]
  · simp [he]
  · intro i _
    exact ((IsGaussian.memLp_two_id (μ := gaussian d)).eval_piLp i).integrable_sq

lemma mean_bound_of_ell (hd : 0 < d) (hK : IsSymmetricBody K) {c : ℝ} (hc : 0 < c)
    (h : ell hK 1 ≤ c * Real.sqrt d) :
    (∫ x in unitBall d, gauge K x) ≤ c * volume.real (unitBall d) := by
  let B := unitBall d
  let μ := (volume : Measure (Euclidean d)).restrict B
  have hB := isCompact_closedBall (0 : Euclidean d) 1
  have hG := continuous_gauge hK.2.1 (mem_interior_iff_mem_nhds.mp (origin_interior hK))
  have hi : Integrable (gauge K) μ := hG.continuousOn.integrableOn_compact hB
  have hi₂ : Integrable (fun x => gauge K x ^ 2) μ := (hG.pow 2).continuousOn.integrableOn_compact hB
  have hv : μ.real univ = volume.real B := measureReal_restrict_apply_univ _
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have he : ell hK 1 ^ 2 = ∫ x, gauge K x ^ 2 ∂gaussian d := by
    change gaussianGauge _ _ ^ 2 = _
    rw [gaussianGauge_sq]
    apply integral_congr_ae
    filter_upwards [matrixRV_ae (1 : Square d)] with x hx
    rw [hx, map_one]
    rfl
  have hr := radial_comparison hd K
  rw [gaussian_norm_moment, ← he] at hr
  have hnorm : (∫ x in B, ‖x‖ ^ 2) ≤ volume.real B := by
    have hb : ∀ᵐ x ∂μ, ‖x‖^2 ≤ 1 := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := B) measurableSet_closedBall] with x hx
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)
    simpa [hv] using integral_mono_ae
      (μ := μ) ((continuous_norm.pow 2).continuousOn.integrableOn_compact hB) (integrable_const 1) hb
  have hh : ∫ x, gauge K x ^ 2 ∂μ ≤ c^2 * volume.real B := by
    apply (le_of_mul_le_mul_right (a := (d : ℝ)) _ (Nat.cast_pos.mpr hd))
    calc
      _ = ell hK 1 ^ 2 * ∫ x in B, ‖x‖ ^ 2 := hr
      _ ≤ (c * Real.sqrt d) ^ 2 * volume.real B := mul_le_mul
        (pow_le_pow_left₀ (apply_nonneg _ _) h 2) hnorm (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have H := integral_mono_ae ((hi.const_mul (2*c))) (hi₂.add (integrable_const (c^2)))
    (ae_of_all μ fun x => (show (2*c) * gauge K x ≤ gauge K x^2 + c^2 by nlinarith [sq_nonneg (gauge K x - c)]))
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add hi₂ (integrable_const _), integral_const, smul_eq_mul, hv] at H
  change (∫ x, gauge K x ∂μ) ≤ c * volume.real B
  apply le_of_mul_le_mul_left (a := 2*c) _ (by positivity)
  nlinarith only [H, hh]

lemma unitBall_body (d : ℕ) : IsSymmetricBody (unitBall d) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _,
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ one_pos)⟩, ?_⟩
  simp [unitBall]

lemma polar_truncation {r : ℝ} (hr : 0 < r) :
    r • K ⊆ polar (unitBall d ∩ (r⁻¹ • polar K)) := by
  rintro _ ⟨x, hx, rfl⟩ y ⟨_, z, hz, rfl⟩
  change ‖⟪r • x, r⁻¹ • z⟫‖ ≤ 1
  simpa [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hr.ne', real_inner_comm x z]
    using (show ‖⟪z, x⟫‖ ≤ 1 from hz x hx)

lemma unitBall_subset_polar_truncation {L : Set (Euclidean d)} :
    unitBall d ⊆ polar (unitBall d ∩ L) := by
  have h := polar_antitone (inter_subset_left : unitBall d ∩ L ⊆ unitBall d)
  simpa [unitBall, polar_closedBall one_pos] using h

lemma sandwich_image {K' : Set (Euclidean d)} (h : IsSymmetricBody K)
    (A : Euclidean d ≃ₗ[ℝ] Euclidean d) {r R q : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hq : 0 < q) (hb : R / r ≤ q)
    (hin : r • K ⊆ K') (hout : K' ⊆ R • K) :
    ∃ T : Euclidean d ≃ₗ[ℝ] Euclidean d,
      A '' K ⊆ T '' K' ∧ T '' K' ⊆ q • (A '' K) := by
  let T := (LinearEquiv.smulOfNeZero ℝ (Euclidean d) r⁻¹ (inv_ne_zero hr.ne')).trans A
  refine ⟨T, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨r • x, hin ⟨x, hx, rfl⟩, ?_⟩
    change A (r⁻¹ • r • x) = A x
    rw [inv_smul_smul₀ hr.ne']
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hout hy
    obtain ⟨z, hz, he⟩ := smul_subset h (div_nonneg hR hr.le) hq hb
      (show (R / r) • x ∈ (R / r) • K from ⟨x, hx, rfl⟩)
    refine ⟨A z, ⟨z, hz, rfl⟩, ?_⟩
    change q • A z = A (r⁻¹ • R • x)
    change q • z = (R / r) • x at he
    rw [← A.map_smul, he, smul_smul, div_eq_inv_mul]

abbrev Directions (d : ℕ) := sphere (0 : Euclidean d) 1

noncomputable abbrev sphereMeasure (d : ℕ) : Measure (Directions d) := volume.toSphere

lemma sphere_mass (hd : 0 < d) : (sphereMeasure d).real univ = d * volume.real (ball (0 : Euclidean d) 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  simp [sphereMeasure, Measure.toSphere_real_apply_univ]

lemma radial_volume_upper (hd : 0 < d) (F : Directions d → ℝ)
    (hF : Continuous F) (hp : ∀ θ, 0 < F θ) (S : Set (Euclidean d))
    (hs : ∀ x : ({(0 : Euclidean d)}ᶜ : Set (Euclidean d)), x.val ∈ S →
      ‖x.val‖ < F ((homeomorphUnitSphereProd (Euclidean d) x).1)) :
    volume.real S ≤ (∫ θ, (F θ)^d ∂sphereMeasure d) / d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let V := Euclidean d
  let σ := sphereMeasure d
  let ρ := Measure.volumeIoiPow (d-1)
  let J := homeomorphUnitSphereProd V
  let A := {p : Directions d × Ioi (0 : ℝ) | (p.2 : ℝ) < F p.1}
  have hm : MeasurableSet A := measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
    (hF.measurable.comp measurable_fst)
  have he : σ.prod ρ A = ENNReal.ofReal ((∫ θ, F θ ^ d ∂σ)/d) := by
    rw [Measure.prod_apply hm]
    have hsec θ : ρ (Prod.mk θ ⁻¹' A) = ENNReal.ofReal (F θ ^ d / d) := by
      change ρ (Iio (⟨F θ, hp θ⟩ : Ioi (0 : ℝ))) = _
      rw [Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hd]
      norm_cast
      rw [Nat.sub_add_cancel hd]
    simp_rw [hsec]
    rw [← ofReal_integral_eq_lintegral_ofReal, integral_div]
    · exact integrableOn_univ.mp (((hF.pow d).div_const _).continuousOn.integrableOn_compact isCompact_univ)
    · exact ae_of_all _ fun θ => div_nonneg (pow_nonneg (hp θ).le _) (Nat.cast_nonneg _)
  have hpres : MeasurePreserving J (volume.comap Subtype.val) (σ.prod ρ) := by
    simpa only [V, finrank_euclideanSpace_fin] using
      (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  have hbound : volume S ≤ σ.prod ρ A := by
    rw [← hpres.measure_preimage hm.nullMeasurableSet]
    let B := (Subtype.val : ({(0 : V)}ᶜ : Set V) → V) ⁻¹' S
    calc
      _ = volume.comap Subtype.val B := by
        rw [comap_subtype_coe_apply (measurableSet_singleton _).compl, image_preimage_eq_inter_range, Subtype.range_coe]
        exact (measure_sdiff_null (measure_singleton (0 : V))).symm
      _ ≤ volume.comap Subtype.val (J ⁻¹' A) := by
        apply measure_mono
        intro x hx
        simpa only [J,A,mem_preimage,mem_ofPred_eq,homeomorphUnitSphereProd_apply_snd_coe] using hs x hx
  rw [he] at hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun θ => pow_nonneg (hp θ).le _)) (Nat.cast_nonneg _)))

lemma support_radial_upper (hd : 0 < d) (C : Set (Euclidean d)) (h : Directions d → ℝ)
    (hc : Continuous h) (hn : ∀ θ, 0 ≤ h θ) (hu : ∀ θ : Directions d, ∀ x ∈ C, ⟪(θ : Euclidean d),x⟫ ≤ h θ)
    {t : ℝ} (ht : 0 < t) :
    volume.real (ball (0 : Euclidean d) 1 + t • C) ≤
      (∫ θ, (1+t*h θ)^d ∂sphereMeasure d)/d := by
  apply radial_volume_upper hd (fun θ => 1+t*h θ) (by fun_prop)
    (fun θ => by linarith [mul_nonneg ht.le (hn θ)])
  rintro x ⟨b,hb,_,⟨y,hy,rfl⟩,he⟩
  let θ := (homeomorphUnitSphereProd (Euclidean d) x).1
  have hnθ : ‖(θ : Euclidean d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hx : ⟪(θ : Euclidean d),x.val⟫ = ‖x.val‖ := by
    dsimp only [θ]
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀]
    exact norm_ne_zero_iff.mpr (show x.val ≠ 0 from x.property)
  change ‖x.val‖ < 1+t*h θ
  rw [← hx, ← he, inner_add_right, real_inner_smul_right]
  exact add_lt_add_of_lt_of_le ((real_inner_le_norm _ _).trans_lt (by simpa [hnθ] using mem_ball_zero_iff.mp hb))
    (mul_le_mul_of_nonneg_left (hu θ y hy) ht.le)

lemma volume_radius_lower (hd : 0 < d) {C : Set (Euclidean d)} (hC : IsCompact C) (hne : C.Nonempty)
    {t : ℝ} (ht : 0 < t) :
    let B := ball (0 : Euclidean d) 1
    let V := volume.real B
    let v := (volume.real C / V) ^ (d : ℝ)⁻¹
    V * (1+t*v)^d ≤ volume.real (B + t • C) := by
  intro B V v
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let S := B + t • C
  have hB : IsOpen B := isOpen_ball
  have hS : IsOpen S := hB.add_right
  have hf : volume S ≠ ⊤ := (isBounded_ball.add (hC.smul t).isBounded).measure_lt_top.ne
  have hBM : volume B ^ (d : ℝ)⁻¹ + volume (t • C) ^ (d : ℝ)⁻¹ ≤ volume S ^ (d : ℝ)⁻¹ := by
    cases d with
    | zero => omega
    | succ n =>
      simpa only [B, S, Nat.cast_succ] using! VolumeInequality.brunn_minkowski_euclideanSpace
        (nonempty_ball.mpr one_pos) hB.measurableSet (hne.image _) (hC.smul t).measurableSet hS.measurableSet
  have hf' : volume S ^ (d : ℝ)⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hf
  have hbm := ENNReal.toReal_mono hf' hBM
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hC.smul t).measure_lt_top.ne),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    volume.addHaar_smul_of_nonneg ht.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _), Real.mul_rpow (pow_nonneg ht.le _) ENNReal.toReal_nonneg,
    Real.pow_rpow_inv_natCast ht.le hd.ne'] at hbm
  have he : V ^ (d : ℝ)⁻¹ * (1+t*v) = V ^ (d : ℝ)⁻¹ + t * (volume.real C) ^ (d : ℝ)⁻¹ := by
    dsimp only [v]
    rw [Real.div_rpow measureReal_nonneg hv.le]
    field_simp
  have hpos : 0 ≤ V ^ (d : ℝ)⁻¹ * (1+t*v) := by dsimp [v]; positivity
  have HH := pow_le_pow_left₀ hpos (he.trans_le hbm) d
  rwa [mul_pow, Real.rpow_inv_natCast_pow hv.le hd.ne', Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hd.ne'] at HH

private lemma one_add_pow_upper {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (d : ℕ) :
    (1+a)^d ≤ 1 + d * a * (1+b)^d := by
  have he := geom_sum_mul_add a d
  rw [add_comm a 1] at he
  rw [← he]
  have hsum : ∑ i ∈ Finset.range d, (1+a)^i ≤ ∑ _i ∈ Finset.range d, (1+b)^d := by
    apply Finset.sum_le_sum
    intro i hi
    exact (pow_le_pow_left₀ (by linarith) (by linarith : 1+a ≤ 1+b) i).trans
      (pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hi).le)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  nlinarith only [mul_le_mul_of_nonneg_right hsum ha]

lemma mean_support_bound (hd : 0 < d) {C : Set (Euclidean d)} (hC : IsCompact C) (hne : C.Nonempty)
    (h : Directions d → ℝ) (hc : Continuous h) (hn : ∀ θ, 0 ≤ h θ)
    (hu : ∀ θ : Directions d, ∀ x ∈ C, ⟪(θ : Euclidean d),x⟫ ≤ h θ) :
    (volume.real C / volume.real (ball (0 : Euclidean d) 1)) ^ (d : ℝ)⁻¹ *
      (sphereMeasure d).real univ ≤ ∫ θ, h θ ∂sphereMeasure d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let σ := sphereMeasure d
  let V := volume.real (ball (0 : Euclidean d) 1)
  let v := (volume.real C / V) ^ (d : ℝ)⁻¹
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv : 0 ≤ v := Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _
  have hmass : σ.real univ = d*V := sphere_mass hd
  have hV : 0 ≤ V := measureReal_nonneg
  have hi {g : Directions d → ℝ} (hg : Continuous g) : Integrable g σ :=
    integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
  obtain ⟨M,hM⟩ := isCompact_range hc |>.bddAbove
  have hbound (t : ℝ) (ht : 0 < t) : v * σ.real univ ≤ (1+t*M)^d * ∫ θ, h θ ∂σ := by
    have H := (volume_radius_lower hd hC hne ht).trans (support_radial_upper hd C h hc hn hu ht)
    have H' := (le_div_iff₀ hd').mp H
    have hl := one_add_mul_le_pow (show -2 ≤ t*v by linarith [mul_nonneg ht.le hv]) d
    have hr : (∫ θ, (1+t*h θ)^d ∂σ) ≤ σ.real univ + ((d : ℝ)*t*(1+t*M)^d)*(∫ θ, h θ ∂σ) := by
      have hR : Integrable (fun θ => ((d : ℝ)*t*(1+t*M)^d) * h θ) σ := (hi hc).const_mul _
      have hh := integral_mono (hi (g := fun θ => (1+t*h θ)^d) (by fun_prop))
        (show Integrable (fun θ => 1 + ((d : ℝ)*t*(1+t*M)^d) * h θ) σ from (integrable_const _).add hR)
        (fun θ => (one_add_pow_upper (mul_nonneg ht.le (hn θ))
          (mul_le_mul_of_nonneg_left (hM (mem_range_self θ)) ht.le) d).trans_eq (by ring))
      simpa only [Pi.add_apply, integral_add (integrable_const (1 : ℝ)) ((hi hc).const_mul _),
        integral_const, smul_eq_mul, mul_one, integral_const_mul] using hh
    change V * (1+t*v)^d * d ≤ _ at H'
    have hlow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hV) hd'.le
    rw [hmass] at hr ⊢
    apply le_of_mul_le_mul_left (a := (d : ℝ)*t) _ (mul_pos hd' ht)
    nlinarith only [hlow.trans (H'.trans hr)]
  have he : Tendsto (fun t : ℝ => (1+t*M)^d * ∫ θ, h θ ∂σ) (𝓝[>] 0) (𝓝 (∫ θ, h θ ∂σ)) := by
    simpa only [zero_mul, add_zero, one_pow, one_mul] using ((show Continuous (fun t : ℝ => (1+t*M)^d * ∫ θ, h θ ∂σ) by fun_prop).continuousAt
      (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds he
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbound t ht

lemma gauge_moment_integrable (hK : IsSymmetricBody K) (k : ℕ) :
    Integrable (fun x => gauge K x ^ k) (gaussian d) := by
  obtain ⟨c,hc⟩ := hK.2.1.lipschitz_gauge (mem_interior_iff_mem_nhds.mp (origin_interior hK))
  have hi := (hc.comp_memLp gauge_zero (IsGaussian.memLp_id (gaussian d) k (by simp))).integrable_norm_pow'
  simpa [Function.comp_def, Real.norm_of_nonneg (gauge_nonneg _)] using hi

private lemma moment_pair {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : a ≤ b + 2*x) (h₂ : a ≤ b + 2*y) (k : ℕ) :
    a ^ (2*k) ≤ 2^k * (a^k * b^k) + 4^(2*k) * (x^k * y^k) := by
  rw [two_mul, pow_add, pow_add]
  by_cases hab : a ≤ 2*b
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab k) (pow_nonneg ha k)
    rw [mul_pow] at H
    exact H.trans (by nlinarith only [show 0 ≤ 4^k * 4^k * (x^k*y^k) by positivity])
  · have H := mul_le_mul (pow_le_pow_left₀ ha (show a ≤ 4*x by linarith) k)
      (pow_le_pow_left₀ ha (show a ≤ 4*y by linarith) k) (pow_nonneg ha _) (by positivity)
    rw [mul_pow, mul_pow] at H
    exact H.trans (by nlinarith only [show 0 ≤ 2^k * (a^k*b^k) by positivity])

lemma gauge_moment_double (hK : IsSymmetricBody K) (k : ℕ) :
    (∫ x, gauge K x ^ (2*k) ∂gaussian d) ≤
      (2^k + 4^(2*k)) * (∫ x, gauge K x ^ k ∂gaussian d)^2 := by
  let μ := gaussian d
  let ν := μ.prod μ
  let R := ContinuousLinearMap.rotation (E := Euclidean d) (Real.pi / 4)
  have hr : MeasurePreserving R ν ν :=
    ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self integral_id_stdGaussian _⟩
  let G := fun p : Euclidean d × Euclidean d => gauge K p.1 ^ k * gauge K p.2 ^ k
  let H := fun p : Euclidean d × Euclidean d => gauge K p.1 ^ (2*k)
  have hi := gauge_moment_integrable hK k
  have hj := gauge_moment_integrable hK (2*k)
  have hG : Integrable G ν := hi.mul_prod hi
  have hH : Integrable H ν := hj.comp_fst μ
  have hrot (F : Euclidean d × Euclidean d → ℝ) (hf : Integrable F ν) :
      ∫ p, F (R p) ∂ν = ∫ p, F p ∂ν := by
    have hfm : AEStronglyMeasurable F (ν.map R) := hr.map_eq.symm ▸ hf.aestronglyMeasurable
    exact (integral_map hr.measurable.aemeasurable hfm).symm.trans (congrArg (fun m => ∫ p, F p ∂m) hr.map_eq)
  have hf (p : Euclidean d × Euclidean d) :
      H (R p) ≤ 2 ^ k * G (R p) + 4 ^ (2*k) * G p := by
    let s := Real.sqrt 2 / 2
    have hs : 0 ≤ s := by positivity
    have hs₂ : s ≤ 1 := by dsimp [s]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    let X := s • p.1
    let Y := s • p.2
    have hrp : R p = (X+Y,-X+Y) := by simp [R, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four, X,Y,s]
    let N := gaugeSeminorm ((balanced_iff_neg_mem hK.2.1).mpr hK.2.2.2) hK.2.1
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (origin_interior hK)))
    change gauge K (R p).1 ^ _ ≤ _ * (gauge K (R p).1 ^ _ * gauge K (R p).2 ^ _) + _
    rw [hrp]
    apply moment_pair (gauge_nonneg _) (gauge_nonneg _) (gauge_nonneg _) (gauge_nonneg _)
    · have h := map_add_le_add N (-X+Y) (X+X)
      rw [show -X+Y+(X+X) = X+Y by abel] at h
      have hh := map_add_le_add N X X
      have hX : N X ≤ gauge K p.1 := by
        change gauge K (s • p.1) ≤ gauge K p.1
        rw [gauge_smul_of_nonneg hs, smul_eq_mul]
        exact mul_le_of_le_one_left (gauge_nonneg _) hs₂
      change N (X+Y) ≤ N (-X+Y) + 2 * gauge K p.1
      linarith
    · have h := map_add_le_add N (-(-X+Y)) (Y+Y)
      rw [show -(-X+Y)+(Y+Y) = X+Y by abel, map_neg_eq_map] at h
      have hh := map_add_le_add N Y Y
      have hY : N Y ≤ gauge K p.2 := by
        change gauge K (s • p.2) ≤ gauge K p.2
        rw [gauge_smul_of_nonneg hs, smul_eq_mul]
        exact mul_le_of_le_one_left (gauge_nonneg _) hs₂
      change N (X+Y) ≤ N (-X+Y) + 2 * gauge K p.2
      linarith
  have HH := integral_mono (hr.integrable_comp_of_integrable hH)
    (((hr.integrable_comp_of_integrable hG).const_mul (2^k)).add (hG.const_mul (4^(2*k)))) hf
  change (∫ p, H (R p) ∂ν) ≤ ∫ p, 2^k * G (R p) + 4^(2*k) * G p ∂ν at HH
  have hGi : Integrable (fun p => G (R p)) ν := hr.integrable_comp_of_integrable hG
  rw [integral_add (hGi.const_mul _) (hG.const_mul _),
    integral_const_mul, integral_const_mul, hrot H hH, hrot G hG] at HH
  have hG' : (∫ p, G p ∂ν) = (∫ x, gauge K x ^ k ∂μ)^2 := by
    rw [sq]; exact integral_prod_mul (fun x => gauge K x ^ k) (fun x => gauge K x ^ k)
  have hH' : (∫ p, H p ∂ν) = ∫ x, gauge K x ^ (2*k) ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := μ) (fun x => gauge K x ^ (2*k))
  rw [hG',hH', ← add_mul] at HH
  exact HH

lemma sphere_moment_eight (hd : 0 < d) (hK : IsSymmetricBody K) {m : ℝ} (_hm : 0 ≤ m)
    (h : ell hK 1 ≤ m * Real.sqrt d) :
    (∫ θ : Directions d, (gauge K θ)^8 ∂sphereMeasure d) ≤
      ((2^4+4^8) * (2^2+4^4)^2 * m^8) * (sphereMeasure d).real univ := by
  let G := fun x => gauge K x
  let σ := sphereMeasure d
  let M := fun (k : ℕ) => ∫ x, G x ^ k ∂gaussian d
  let N := ∫ x : Euclidean d, ‖x‖^8 ∂gaussian d
  have he : ell hK 1 ^ 2 = M 2 := by
    change gaussianGauge _ _ ^ 2 = _
    rw [gaussianGauge_sq]
    apply integral_congr_ae
    filter_upwards [matrixRV_ae (1 : Square d)] with x hx
    rw [hx, map_one]
    rfl
  have hh : M 2 ≤ m^2 * d := by
    rw [← he, ← Real.sq_sqrt (Nat.cast_nonneg d), ← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) h 2
  have h4 : M 4 ≤ (2^2+4^4) * (M 2)^2 := gauge_moment_double hK 2
  have h8 : M 8 ≤ (2^4+4^8) * (M 4)^2 := gauge_moment_double hK 4
  have hm₀ (k : ℕ) : 0 ≤ M k := integral_nonneg fun x => pow_nonneg (gauge_nonneg x) _
  have hub : M 8 ≤ ((2^4+4^8) * (2^2+4^4)^2 * m^8) * (d : ℝ)^4 := by
    refine h8.trans ?_
    calc
      _ ≤ (2^4+4^8) * ((2^2+4^4)*(m^2 * (d : ℝ))^2)^2 := by
        gcongr
        exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm₀ 2) hh 2) (by norm_num))
      _ = _ := by ring
  have hnorm (n : ℕ) : Integrable (fun x : Euclidean d => ‖x‖ ^ n) (gaussian d) :=
    (IsGaussian.memLp_id (gaussian d) n (by simp)).integrable_norm_pow'
  have hlow : (d : ℝ)^4 ≤ N := by
    rw [← gaussian_norm_moment d]
    have hi : Integrable (fun x : Euclidean d => (‖x‖^2)^4) (gaussian d) := by simpa [← pow_mul] using hnorm 8
    simpa only [← pow_mul] using ((show Even 4 by decide).convexOn_pow (𝕜 := ℝ)).map_integral_le (by fun_prop)
      isClosed_univ (ae_of_all (gaussian d) fun _ => mem_univ _) (hnorm 2) hi
  obtain ⟨C,hC,hW⟩ := gaussian_volume_integral d
  let w := fun r => radialWeight r * r^8
  let T := ∫ r : Ioi (0 : ℝ), w r ∂Measure.volumeIoiPow (Module.finrank ℝ (Euclidean d)-1)
  have heG : C * M 8 = (∫ θ : Directions d, G θ ^ 8 ∂σ) * T := by
    rw [← hW (fun x => G x ^ 8)]
    refine Eq.trans ?_ (integral_direction_mul hd (fun x => G x ^ 8) w)
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hz : x = 0
    · simp [G,w,hz]
    · dsimp [w,G]
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), smul_eq_mul]
      field_simp
  have heN : C * N = σ.real univ * T := by
    rw [← hW (fun x : Euclidean d => ‖x‖^8)]
    simpa [w, σ, sphereMeasure, T] using integral_direction_mul hd (fun _ : Euclidean d => (1 : ℝ)) w
  have heq : N * (∫ θ : Directions d, G θ ^ 8 ∂σ) = M 8 * σ.real univ := by
    apply mul_left_cancel₀ hC.ne'
    calc
      _ = (C*N) * (∫ θ : Directions d, G θ ^ 8 ∂σ) := by ring
      _ = (C*M 8)*σ.real univ := by rw [heG,heN]; ring
      _ = _ := by ring
  apply le_of_mul_le_mul_left (a := (d : ℝ)^4) _ (pow_pos (Nat.cast_pos.mpr hd) _)
  calc
    _ ≤ N * (∫ θ : Directions d, G θ ^ 8 ∂σ) := mul_le_mul_of_nonneg_right hlow (integral_nonneg (fun _ => by positivity))
    _ = _ := heq
    _ ≤ _ := (mul_le_mul_of_nonneg_right hub measureReal_nonneg).trans_eq (by ring)

lemma volume_truncation_bound (hd : 0 < d) (hK : IsSymmetricBody K) {r m δ : ℝ} (hr : 0 < r)
    (hm : 0 ≤ m) (hδ : 0 < δ) (hD : ell (polar_body hK) 1 ≤ m * Real.sqrt d)
    (he : d * (r^8 * ((2^4+4^8) * (2^2+4^4)^2 * m^8)) ≤ Real.log (1+δ/2)) :
    volume.real (polar (unitBall d ∩ (r⁻¹ • polar K))) ≤ (1+δ/2) * volume.real (unitBall d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let L := polar K
  let P := unitBall d ∩ (r⁻¹ • L)
  let C := polar P
  let σ := sphereMeasure d
  let G := fun θ : Directions d => gauge L (θ : Euclidean d)
  let H := fun θ : Directions d => max 1 (r * G θ)
  let k := r ^ 8 * ((2^4+4^8) * (2^2+4^4)^2 * m^8)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hL := polar_body hK
  have hP := body_inter (unitBall_body d) (body_smul hL (inv_pos.mpr hr))
  have hC := polar_body hP
  have hG : Continuous G := (continuous_gauge hL.2.1 (mem_interior_iff_mem_nhds.mp (origin_interior hL))).comp continuous_subtype_val
  have hH : Continuous H := continuous_const.max (continuous_const.mul hG)
  have hb (θ : Directions d) : 1 ≤ H θ := le_max_left _ _
  have hp (θ : Directions d) : 0 < H θ := zero_lt_one.trans_le (hb θ)
  have hsup (θ : Directions d) (x : Euclidean d) (hx : x ∈ C) : ⟪(θ : Euclidean d),x⟫ ≤ H θ := by
    have hh := hp θ
    have hy : (H θ)⁻¹ • (θ : Euclidean d) ∈ P := by
      constructor
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
          mem_sphere_zero_iff_norm.mp θ.property, mul_one]
        exact (inv_le_one₀ hh).mpr (hb θ)
      · rw [gauge_mem_smul_iff hL (inv_pos.mpr hr), gauge_smul_of_nonneg (inv_nonneg.mpr hh.le),
          smul_eq_mul, inv_mul_le_iff₀ hh]
        exact (le_mul_inv_iff₀ hr).mpr (by rw [mul_comm]; exact le_max_right _ _)
    have hh' : ‖⟪x,(H θ)⁻¹ • (θ : Euclidean d)⟫‖ ≤ 1 := hx _ hy
    rw [real_inner_smul_right, real_inner_comm (θ : Euclidean d) x, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
      inv_mul_le_iff₀ hh, mul_one] at hh'
    exact (le_abs_self _).trans hh'
  have hmax := mean_support_bound hd hC.1 (nonempty_of_mem (interior_subset (origin_interior hC))) H hH
    (fun θ => (hp θ).le) hsup
  have hmass : 0 < σ.real univ := by
    rw [sphere_mass hd]
    exact mul_pos (Nat.cast_pos.mpr hd) (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)
  have hi {g : Directions d → ℝ} (hg : Continuous g) : Integrable g σ :=
    integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
  have hmajor (θ : Directions d) : H θ ≤ 1 + r^8 * G θ^8 := by
    have hu : 0 ≤ r*G θ := mul_nonneg hr.le (gauge_nonneg _)
    rw [← mul_pow]
    apply max_le (by linarith [pow_nonneg hu 8])
    by_cases hz : 1 ≤ r*G θ
    · have h := pow_le_pow_right₀ hz (by norm_num : 1 ≤ 8)
      simp only [pow_one] at h
      linarith
    · linarith [pow_nonneg hu 8]
  have hiH := integral_mono (hi hH)
    (show Integrable (fun θ => 1 + r^8 * G θ^8) σ from (integrable_const _).add ((hi (hG.pow 8)).const_mul _)) hmajor
  have hGi : Integrable (fun θ => G θ ^ 8) σ := hi (hG.pow 8)
  rw [integral_add (integrable_const (1 : ℝ)) (hGi.const_mul (r^8)),
    integral_const, smul_eq_mul, mul_one, integral_const_mul] at hiH
  have h8 := sphere_moment_eight hd hL hm hD
  let V := volume.real (ball (0 : Euclidean d) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvr : (volume.real C / V) ^ (d : ℝ)⁻¹ ≤ 1+k := by
    apply (le_of_mul_le_mul_right (a := σ.real univ) _ hmass)
    have hmul := mul_le_mul_of_nonneg_left h8 (pow_nonneg hr.le 8)
    exact (hmax.trans hiH).trans ((add_le_add_right hmul _).trans_eq (by dsimp [k]; ring))
  have hpwr := pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg measureReal_nonneg hV.le) _) hvr d
  rw [Real.rpow_inv_natCast_pow (div_nonneg measureReal_nonneg hV.le) hd.ne'] at hpwr
  have hpow : (1+k)^d ≤ 1+δ/2 := by
    calc
      _ ≤ (Real.exp k)^d := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp k]) _
      _ = Real.exp (d*k) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by linarith))
  rw [show volume.real (unitBall d) = V from volume.addHaar_real_closedBall_eq_addHaar_real_ball 0 1]
  exact (div_le_iff₀ hV).mp (hpwr.trans hpow)

lemma approximation_of_outer_volume (hK : IsSymmetricBody K) {δ R S q : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hS : 0 < S) (hle : S⁻¹ ≤ R) (hq : 0 < q)
    (hfactor : R * S ≤ q)
    (hmean : (∫ x in unitBall d, gauge K x) ≤ R * (δ / 2 * volume.real (unitBall d)))
    (hvol : volume.real (polar (unitBall d ∩ (S • polar K))) ≤ (1+δ/2) * volume.real (unitBall d))
    (A : Euclidean d ≃ₗ[ℝ] Euclidean d) :
    ∃ (K' : Set (Euclidean d)) (T : Euclidean d ≃ₗ[ℝ] Euclidean d),
      IsSymmetricBody K' ∧ CloseInVolume δ K' ∧
        A '' K ⊆ T '' K' ∧ T '' K' ⊆ q • (A '' K) := by
  let B := unitBall d
  let P := B ∩ (S • polar K)
  let C := polar P
  let K' := C ∩ (R • K)
  have hP : IsSymmetricBody P := body_inter (unitBall_body d) (body_smul (polar_body hK) hS)
  have hC : IsSymmetricBody C := polar_body hP
  have hK' : IsSymmetricBody K' := body_inter hC (body_smul hK hR)
  have hBC : B ⊆ C := unitBall_subset_polar_truncation
  have hPC : S⁻¹ • K ⊆ C := by
    simpa [C, P] using (polar_truncation (K := K) (inv_pos.mpr hS))
  have hin : S⁻¹ • K ⊆ K' := subset_inter hPC (smul_subset hK (inv_nonneg.mpr hS.le) hR hle)
  obtain ⟨T, hT₁, hT₂⟩ := sandwich_image hK A (inv_pos.mpr hS) hR.le hq
    (by simpa using hfactor : R / S⁻¹ ≤ q) hin inter_subset_right
  refine ⟨K', T, hK', ?_, hT₁, hT₂⟩
  have hBfin : volume B ≠ ⊤ := (unitBall_body d).1.measure_lt_top.ne
  have hmiss : volume.real (B \ K') ≤ δ / 2 * volume.real B := by
    have he : B \ K' = B \ (R • K) := by
      ext x
      change (x ∈ B ∧ ¬(x ∈ C ∧ x ∈ R • K)) ↔ x ∈ B ∧ x ∉ R • K
      exact ⟨fun h => ⟨h.1, fun hx => h.2 ⟨hBC h.1, hx⟩⟩, fun h => ⟨h.1, fun hx => h.2 hx.2⟩⟩
    rw [he]
    exact (mul_le_mul_iff_right₀ hR).mp ((gauge_tail hK hR).trans hmean)
  have hextra : volume.real (K' \ B) ≤ δ / 2 * volume.real B := by
    calc
      _ ≤ volume.real (C \ B) := measureReal_mono (sdiff_subset_sdiff_left inter_subset_left)
        (measure_ne_top_of_subset sdiff_subset hC.1.measure_lt_top.ne)
      _ = volume.real C - volume.real B :=
        measureReal_sdiff hBC measurableSet_closedBall hC.1.measure_lt_top.ne
      _ ≤ _ := by linarith
  have hu := (measureReal_union_le (μ := volume) (K' \ B) (B \ K')).trans
    (add_le_add hextra hmiss)
  have hufin : volume ((K' \ B) ∪ (B \ K')) ≠ ⊤ :=
    (measure_union_lt_top (measure_ne_top_of_subset sdiff_subset hK'.1.measure_lt_top.ne).lt_top
      (measure_ne_top_of_subset sdiff_subset hBfin).lt_top).ne
  change volume ((K' \ B) ∪ (B \ K')) ≤ ENNReal.ofReal δ * volume B
  rw [← ofReal_measureReal hufin, ← ofReal_measureReal hBfin, ← ENNReal.ofReal_mul hδ.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Mo454541Proof

open Mo454541Proof MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_454541.main := by
  intro ε hε η hη
  let R := 2/ε
  let a := η / R
  let b := Real.log (1+ε/2)
  let c : ℝ := (2^4+4^8) * (2^2+4^4)^2
  have hR : 0 < R := div_pos (by norm_num) hε
  have ha : 0 < a := div_pos hη hR
  have hb : 0 < b := Real.log_pos (by linarith)
  have ht := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (c*(2/a)^8/b)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  obtain ⟨D,hD,hq⟩ := dimension_threshold 1 hη
  refine ⟨max N D, by omega, fun d hd K hK => ?_⟩
  have hdpos : 0 < d := by omega
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  let m := (d : ℝ) ^ (1 / 3 : ℝ)
  let s := Real.sqrt d
  let S := a*s
  have hs : 0 < s := Real.sqrt_pos.mpr hd'
  have hS : 0 < S := mul_pos ha hs
  have h1 : 1 ≤ m := Real.one_le_rpow (by exact_mod_cast hdpos) (by norm_num)
  have hm := zero_lt_one.trans_le h1
  have hcub : m^3 = d := by
    dsimp [m]; rw [← Real.rpow_mul_natCast hd'.le]; norm_num
  have hsq : s^2 = d := Real.sq_sqrt hd'.le
  have hq' : 1 ≤ η*s := by
    exact h1.trans (by simpa only [one_mul] using hq d (by omega))
  have hfac : R*S = η*s := by dsimp [S,a]; field_simp
  have hmoment : (d : ℝ) * ((S⁻¹)^8 * (c*(2*m)^8)) ≤ b := by
    have H := (div_le_iff₀ hb).mp (hN d (by omega))
    change c*(2/a)^8 ≤ m*b at H
    calc
      _ = c*(2/a)^8 / m := by
        dsimp only [S]
        field_simp
        rw [show s^8 = (m^3)^4 from calc
          s^8 = (s^2)^4 := by ring
          _ = (m^3)^4 := by rw [hsq,hcub]]
        rw [← hcub]
        ring
      _ ≤ b := (div_le_iff₀ hm).mpr (H.trans_eq (mul_comm m b))
  obtain ⟨L,A,hL,rfl,hpr,hdu⟩ := gaussian_position hK hdpos
  have hvol := volume_truncation_bound hdpos hL (inv_pos.mpr hS) (m := 2*m) (by positivity)
    hε (by exact hdu.trans_eq (mul_comm _ _)) hmoment
  rw [inv_inv] at hvol
  have hmean := mean_bound_of_ell hdpos hL one_pos (by simpa using hpr)
  rw [one_mul] at hmean
  apply approximation_of_outer_volume hL hε hR hS _ (mul_pos hη hs) hfac.le _ hvol A
  · exact (inv_le_iff_one_le_mul₀' hS).mpr (by rwa [mul_comm, hfac])
  · exact hmean.trans_eq (by dsimp [R]; field_simp)

