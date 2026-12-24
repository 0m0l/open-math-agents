import OMAReductions.R_erdos_620_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from Mira Leung's Apache-2.0 licensed proof of Erdős Problem 620
-- (github.com/miraleung/formal-conjectures-proofs, erdos-620/Erdos620/AEKS*.lean,
-- Copyright 2026 The Formal Conjectures Authors, Apache License Version 2.0,
-- https://www.apache.org/licenses/LICENSE-2.0; formalizing the AEKS independence bound
-- from github.com/openai/math).
-- Credit: @chenran818


private lemma ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h


private lemma dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : c) :
    (if h' : c then a h' else b h') = a h := dif_pos h

private lemma dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : ¬c) :
    (if h' : c then a h' else b h') = b h := dif_neg h

private lemma ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

namespace Erdos620.AEKS
def wSum {V : Type*} (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v
noncomputable def edgeMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0
noncomputable def triMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ u : V, ∑ v : V, ∑ z : V,
    if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0
def crossMass {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (S D : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ D, if G.Adj u v then w u * w v else 0
def nbhdWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if G.Adj u v then w v else 0
def commonWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u v : V) : ℝ :=
  ∑ z : V, if G.Adj u z ∧ G.Adj v z then w z else 0
def nbhdTriSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, if G.Adj u v then w v * commonWeight G w u v else 0
noncomputable def potF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : ℝ :=
  ∑ v : V, w v * (1 - Real.log (w v)) - edgeMass G w
noncomputable def gx (x s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s * (x + max 0 (Real.log (1 / s)))
def CrossMassBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∀ S D : Finset V,
    wSum w S ≤ Real.exp x → wSum w D ≤ Real.exp x →
    crossMass G w S D ≤ C * gx x (wSum w S)
def IsMaxPotF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ q : V → ℝ, (∀ v, 0 ≤ q v) → potF G q ≤ potF G w
lemma gx_nonneg {x s : ℝ} (hx : 0 ≤ x) : 0 ≤ gx x s := by
  unfold gx
  split_ifs with hs
  · exact le_rfl
  · push Not at hs
    have h1 : 0 ≤ x + max 0 (Real.log (1 / s)) := add_nonneg hx (le_max_left _ _)
    exact mul_nonneg hs.le h1
private lemma gx_mono_of_le_one {x s₁ s₂ : ℝ} (hx : 1 ≤ x)
    (hs₁ : 0 < s₁) (h : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) : gx x s₁ ≤ gx x s₂ := by
  have hs₂pos : 0 < s₂ := lt_of_lt_of_le hs₁ h
  have hlog₁ : 0 ≤ Real.log (1 / s₁) := Real.log_nonneg ((one_le_div hs₁).mpr (h.trans hs₂))
  have hlog₂ : 0 ≤ Real.log (1 / s₂) := Real.log_nonneg ((one_le_div hs₂pos).mpr hs₂)
  unfold gx
  rw [ite_eq_right (not_le.mpr hs₁), ite_eq_right (not_le.mpr hs₂pos),
    max_eq_right hlog₁, max_eq_right hlog₂,
    one_div, Real.log_inv, one_div, Real.log_inv]
  have hlog_step : s₁ * (Real.log s₂ - Real.log s₁) ≤ s₂ - s₁ := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hs₂pos hs₁)
    rw [Real.log_div hs₂pos.ne' hs₁.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hs₁.le
    have hs1ne : s₁ ≠ 0 := hs₁.ne'
    calc s₁ * (Real.log s₂ - Real.log s₁)
        ≤ s₁ * (s₂ / s₁ - 1) := hmul
      _ = s₂ - s₁ := by field_simp
  have hlog₂_le : Real.log s₂ ≤ 0 := Real.log_nonpos hs₂pos.le hs₂
  have hcoeff : 1 ≤ x - Real.log s₂ := by linarith
  have hdiff : s₂ - s₁ ≤ (s₂ - s₁) * (x - Real.log s₂) := by
    nlinarith
  linarith
private lemma gx_mono_of_one_le {x s₁ s₂ : ℝ} (hx : 0 ≤ x)
    (hs₁ : 1 ≤ s₁) (h : s₁ ≤ s₂) : gx x s₁ ≤ gx x s₂ := by
  have hs₁pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁
  have hs₂pos : 0 < s₂ := lt_of_lt_of_le hs₁pos h
  have hlog₁ : Real.log (1 / s₁) ≤ 0 :=
    Real.log_nonpos (div_nonneg zero_le_one hs₁pos.le) ((div_le_one hs₁pos).mpr hs₁)
  have hlog₂ : Real.log (1 / s₂) ≤ 0 :=
    Real.log_nonpos (div_nonneg zero_le_one hs₂pos.le) ((div_le_one hs₂pos).mpr (hs₁.trans h))
  unfold gx
  rw [ite_eq_right (not_le.mpr hs₁pos), ite_eq_right (not_le.mpr hs₂pos),
    max_eq_left hlog₁, max_eq_left hlog₂]
  nlinarith
lemma gx_mono {x s₁ s₂ : ℝ} (hx : 1 ≤ x) (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    gx x s₁ ≤ gx x s₂ := by
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁pos
  · simp only [gx, le_rfl, ↓reduceIte]
    exact gx_nonneg (by linarith)
  · by_cases h1 : 1 ≤ s₁
    · exact gx_mono_of_one_le (by linarith) h1 h
    · push Not at h1
      by_cases h2 : s₂ ≤ 1
      · exact gx_mono_of_le_one hx hs₁pos h h2
      · push Not at h2
        exact (gx_mono_of_le_one hx hs₁pos h1.le le_rfl).trans
          (gx_mono_of_one_le (by linarith) le_rfl h2.le)
lemma gx_le_two_mul_x_mul_max {x b : ℝ} (hb : 0 ≤ b) (hx : 1 ≤ x) :
    gx x b ≤ 2 * x * max b (Real.exp (-x)) := by
  set m := max b (Real.exp (-x))
  have hbm : b ≤ m := le_max_left _ _
  have hm_ge : Real.exp (-x) ≤ m := le_max_right _ _
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos (-x)) hm_ge
  have hstep : gx x b ≤ gx x m := gx_mono hx hb hbm
  have hdiv : 1 / m ≤ Real.exp x := by
    rw [div_le_iff₀ hm_pos]
    calc (1 : ℝ) = Real.exp x * Real.exp (-x) := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp x * m := mul_le_mul_of_nonneg_left hm_ge (Real.exp_pos x).le
  have hlog : Real.log (1 / m) ≤ x := by
    calc Real.log (1 / m) ≤ Real.log (Real.exp x) :=
          Real.log_le_log (one_div_pos.mpr hm_pos) hdiv
      _ = x := Real.log_exp x
  have hmax : max 0 (Real.log (1 / m)) ≤ x := max_le (by linarith) hlog
  have hgx_m : gx x m ≤ 2 * x * m := by
    unfold gx
    rw [ite_eq_right (not_le.mpr hm_pos)]
    nlinarith
  exact hstep.trans hgx_m
private lemma edgeMass_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ edgeMass G w := by
  unfold edgeMass
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs
  · exact mul_nonneg (hw u) (hw v)
  · exact le_rfl
private lemma nbhdWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u : V) : 0 ≤ nbhdWeight G w u := by
  unfold nbhdWeight
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact hw v
  · exact le_rfl
private lemma mul_one_sub_log_le_one {t : ℝ} (ht : 0 ≤ t) : t * (1 - Real.log t) ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h htpos.le
    have htne : t ≠ 0 := htpos.ne'
    have hrhs : t * (t⁻¹ - 1) = 1 - t := by field_simp
    linarith
private lemma continuous_potF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (potF G) := by
  unfold potF edgeMass
  refine Continuous.sub ?_ ?_
  · refine continuous_finsetSum _ fun v _ => ?_
    have hEq : (fun w : V → ℝ => w v * (1 - Real.log (w v))) =
        (fun w : V → ℝ => w v - w v * Real.log (w v)) := by
      funext w; ring
    rw [hEq]
    exact (continuous_apply v).sub (Real.continuous_mul_log.comp (continuous_apply v))
  · refine continuous_const.mul (continuous_finsetSum _ fun u _ =>
      continuous_finsetSum _ fun v _ => ?_)
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact (continuous_apply u).mul (continuous_apply v)
    · simp only [hadj, ↓reduceIte]
      exact continuous_const
private lemma potF_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    potF G (fun _ => 0) = 0 := by
  unfold potF edgeMass
  simp
theorem exists_isMaxPotF {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ w : V → ℝ, IsMaxPotF G w := by
  classical
  set B : ℝ := Real.exp ((Fintype.card V : ℝ) + 2)
  have hB_pos : 0 < B := Real.exp_pos _
  set box : Set (V → ℝ) := Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) B)
  have hcomp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hzero_mem : (fun _ : V => (0 : ℝ)) ∈ box := fun _ _ => ⟨le_rfl, hB_pos.le⟩
  obtain ⟨w, hw_mem, hw_max⟩ := hcomp.exists_isMaxOn ⟨_, hzero_mem⟩ (continuous_potF G).continuousOn
  refine ⟨w, fun v => (hw_mem v (Set.mem_univ v)).1, fun q hq => ?_⟩
  by_cases hq_box : q ∈ box
  · exact hw_max hq_box
  · have hzero_le : 0 ≤ potF G w := by
      rw [← potF_zero G]
      exact hw_max hzero_mem
    have hex : ∃ v₀ : V, B < q v₀ := by
      by_contra hall
      push Not at hall
      exact hq_box fun v _ => ⟨hq v, hall v⟩
    obtain ⟨v₀, hv₀⟩ := hex
    have hB_gt_one : 1 < B := Real.one_lt_exp_iff.mpr (by positivity)
    have hqv₀_gt_one : 1 < q v₀ := hB_gt_one.trans hv₀
    have hlog_gt : (Fintype.card V : ℝ) + 2 < Real.log (q v₀) := by
      calc (Fintype.card V : ℝ) + 2 = Real.log B := (Real.log_exp _).symm
        _ < Real.log (q v₀) := Real.log_lt_log hB_pos hv₀
    have hv₀_term : q v₀ * (1 - Real.log (q v₀)) < -((Fintype.card V : ℝ) + 1) := by
      have hneg : 1 - Real.log (q v₀) < -((Fintype.card V : ℝ) + 1) := by linarith
      have hneg0 : 1 - Real.log (q v₀) < 0 := by
        have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
        linarith
      nlinarith
    have hrest : ∑ v ∈ Finset.univ.erase v₀, q v * (1 - Real.log (q v)) ≤ (Fintype.card V : ℝ) := by
      calc ∑ v ∈ Finset.univ.erase v₀, q v * (1 - Real.log (q v))
          ≤ ∑ _v ∈ Finset.univ.erase v₀, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => mul_one_sub_log_le_one (hq v)
        _ = ((Finset.univ.erase v₀).card : ℝ) := by simp
        _ ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.erase_subset v₀ Finset.univ)).trans_eq
              Finset.card_univ
    have hsum : ∑ v : V, q v * (1 - Real.log (q v)) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      linarith
    have hq_lt : potF G q < 0 := by
      unfold potF
      have hem : 0 ≤ edgeMass G q := edgeMass_nonneg G hq
      linarith
    linarith
private lemma edgeMass_update_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) (t : ℝ) :
    edgeMass G (Function.update w v t) - edgeMass G w = (t - w v) * nbhdWeight G w v := by
  unfold edgeMass nbhdWeight
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hinner :
      ∑ u : V, ((∑ z : V, if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
        (∑ z : V, if G.Adj u z then w u * w z else 0)) =
      2 * ((t - w v) * ∑ z : V, if G.Adj v z then w z else 0) := by
    have h1 : ∀ u : V,
        (∑ z : V, if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
        (∑ z : V, if G.Adj u z then w u * w z else 0) =
        if u = v then (t - w v) * ∑ z : V, if G.Adj v z then w z else 0
        else if G.Adj u v then (t - w v) * w u else 0 := by
      intro u
      rw [← Finset.sum_sub_distrib]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hadj : G.Adj u z
        · have hzu : z ≠ u := (G.ne_of_adj hadj).symm
          simp [hadj, Function.update_of_ne hzu]
          ring
        · simp [hadj]
      · rw [ite_eq_right huv]
        have hterm : ∀ z : V,
            (if G.Adj u z then Function.update w v t u * Function.update w v t z else 0) -
            (if G.Adj u z then w u * w z else 0) =
            if z = v then (if G.Adj u v then (t - w v) * w u else 0) else 0 := by
          intro z
          by_cases hzv : z = v
          · subst hzv
            by_cases hadj : G.Adj u z
            · simp [hadj, Function.update_of_ne huv]
              ring
            · simp [hadj]
          · simp [Function.update_of_ne huv, hzv]
        simp_rw [hterm]
        simp
    simp_rw [h1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    have hrest :
        ∑ u ∈ Finset.univ.erase v,
          (if u = v then (t - w v) * ∑ z : V, if G.Adj v z then w z else 0
           else if G.Adj u v then (t - w v) * w u else 0) =
        (t - w v) * ∑ z : V, if G.Adj v z then w z else 0 := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      simp only [G.loopless.irrefl v, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rw [ite_eq_right huv]
      by_cases hadj : G.Adj u v
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm), mul_zero]
    rw [hrest]
    ring
  rw [hinner]
  ring
private lemma potF_update_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) (t : ℝ) :
    potF G (Function.update w v t) - potF G w =
      (t * (1 - Real.log t) - t * nbhdWeight G w v) -
      (w v * (1 - Real.log (w v)) - w v * nbhdWeight G w v) := by
  unfold potF
  have hsum :
      (∑ u : V, Function.update w v t u * (1 - Real.log (Function.update w v t u))) -
      (∑ u : V, w u * (1 - Real.log (w u))) =
      t * (1 - Real.log t) - w v * (1 - Real.log (w v)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hzero : ∑ u ∈ Finset.univ.erase v,
        (Function.update w v t u * (1 - Real.log (Function.update w v t u)) -
          w u * (1 - Real.log (w u))) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hu).1, sub_self]
    simp [hzero]
  have hedge := edgeMass_update_sub G w v t
  linarith
theorem isMaxPotF_pos_and_stationarity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) (v : V) :
    0 < w v ∧ w v ≤ 1 ∧ Real.log (1 / w v) = nbhdWeight G w v := by
  set s : ℝ := nbhdWeight G w v
  set t₀ : ℝ := Real.exp (-s)
  have ht₀_pos : 0 < t₀ := Real.exp_pos (-s)
  have hmax : potF G (Function.update w v t₀) ≤ potF G w := by
    refine hw.2 _ fun u => ?_
    by_cases huv : u = v
    · subst huv; simp [ht₀_pos.le]
    · simp [Function.update_of_ne huv, hw.1 u]
  have hsub := potF_update_sub G w v t₀
  have hφ_t₀ : t₀ * (1 - Real.log t₀) - t₀ * s = t₀ := by
    have : Real.log t₀ = -s := Real.log_exp (-s)
    rw [this]; ring
  have hineq : t₀ ≤ w v * (1 - Real.log (w v)) - w v * s := by
    change potF G (Function.update w v t₀) - potF G w =
      (t₀ * (1 - Real.log t₀) - t₀ * s) - (w v * (1 - Real.log (w v)) - w v * s) at hsub
    linarith
  have hwv_pos : 0 < w v := by
    rcases eq_or_lt_of_le (hw.1 v) with h0 | hpos
    · exfalso
      rw [← h0] at hineq
      simp at hineq
      linarith
    · exact hpos
  have hwv_eq : w v = t₀ := by
    by_contra hne
    have hratio_ne : t₀ / w v ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hwv_pos.ne').mp h1).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos ht₀_pos hwv_pos) hratio_ne
    rw [Real.log_div ht₀_pos.ne' hwv_pos.ne', Real.log_exp] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hwv_pos
    have hwvne : w v ≠ 0 := hwv_pos.ne'
    have hsimp : w v * (t₀ / w v - 1) = t₀ - w v := by field_simp
    linarith
  have hs_nonneg : 0 ≤ s := nbhdWeight_nonneg G hw.1 v
  refine ⟨hwv_pos, ?_, ?_⟩
  · rw [hwv_eq]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [hwv_eq, one_div, Real.log_inv, Real.log_exp, neg_neg]
private lemma edgeMass_sub_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w q : V → ℝ) :
    edgeMass G q - edgeMass G w =
      edgeMass G (fun v => q v - w v) + ∑ v : V, (q v - w v) * nbhdWeight G w v := by
  unfold edgeMass nbhdWeight
  have h1 :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (q u - w u) * (q v - w v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * q v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * q v else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hsymm :
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * q v else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj v u
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]; ring
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
  have hlin :
      ∑ u : V, (q u - w u) * (∑ v : V, if G.Adj u v then w v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then q u * w v else 0) -
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [h1, hsymm, hlin]
  ring
theorem potF_sub_eq_of_isMaxPotF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w q : V → ℝ}
    (hw : IsMaxPotF G w) (hq : ∀ v, 0 ≤ q v) :
    0 ≤ potF G w - potF G q ∧
      potF G w - potF G q =
        (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) +
        edgeMass G (fun v => q v - w v) := by
  refine ⟨sub_nonneg.mpr (hw.2 q hq), ?_⟩
  have hedge := edgeMass_sub_eq G w q
  have hstat : ∀ v : V, nbhdWeight G w v = -Real.log (w v) := fun v => by
    have h := (isMaxPotF_pos_and_stationarity G hw v).2.2
    rw [one_div, Real.log_inv] at h
    exact h.symm
  have hpot : potF G w - potF G q =
      (∑ v : V, (w v * (1 - Real.log (w v)) - q v * (1 - Real.log (q v)) +
        (q v - w v) * nbhdWeight G w v)) + edgeMass G (fun v => q v - w v) := by
    unfold potF
    have hsum :
        (∑ v : V, w v * (1 - Real.log (w v))) - (∑ v : V, q v * (1 - Real.log (q v))) +
        (∑ v : V, (q v - w v) * nbhdWeight G w v) =
        ∑ v : V, (w v * (1 - Real.log (w v)) - q v * (1 - Real.log (q v)) +
          (q v - w v) * nbhdWeight G w v) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  rw [hpot]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hstat v]
  have hwv_pos : 0 < w v := (isMaxPotF_pos_and_stationarity G hw v).1
  rcases eq_or_lt_of_le (hq v) with hq0 | hqpos
  · rw [← hq0]
    simp
    ring
  · rw [Real.log_div hqpos.ne' hwv_pos.ne']
    ring
private lemma cliqueFree_induce_of_common_nbr {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hcf : G.CliqueFree (r + 1))
    (S : Finset V) (u : V) (hu : ∀ v ∈ S, G.Adj u v) :
    (G.induce (S : Set V)).CliqueFree r := by
  intro T hT
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let T' : Finset V := T.map f
  have hu_not_mem : u ∉ T' := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, -, hx⟩
    have hxu : x.1 = u := hx
    have := hu x.1 x.2
    rw [hxu] at this
    exact G.loopless.irrefl u this
  have hcl : G.IsNClique (r + 1) (insert u T') := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · rcases Finset.mem_map.mp hy' with ⟨b, -, rfl⟩
          exact hu b.1 b.2
      · rcases Finset.mem_map.mp hx' with ⟨a, haT, rfl⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hu a.1 a.2).symm
        · rcases Finset.mem_map.mp hy' with ⟨b, hbT, rfl⟩
          have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
          exact hT.1 haT hbT hab
    · rw [Finset.card_insert_of_notMem hu_not_mem, Finset.card_map, hT.2]
  exact hcf (insert u T') hcl
private lemma no_adj_of_cliqueFree_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 2) (u v : V) : ¬ G.Adj u v := by
  intro hadj
  have hne : u ≠ v := G.ne_of_adj hadj
  have hcl : G.IsNClique 2 ({u, v} : Finset V) := by
    refine ⟨?_, Finset.card_pair hne⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hxy rfl).elim
  exact hcf {u, v} hcl
private lemma peel_heavy_nbhds {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (thresh : ℝ) (hth : 0 ≤ thresh) :
    ∀ (A : Finset V),
      ∃ (Vs : List (Finset V)) (R : Finset V),
        R ⊆ A ∧
        (∀ S ∈ Vs, S ⊆ A) ∧
        Vs.Pairwise Disjoint ∧
        (∀ S ∈ Vs, Disjoint S R) ∧
        (∀ v ∈ A, v ∈ R ∨ ∃ S ∈ Vs, v ∈ S) ∧
        (∀ S ∈ Vs, thresh < wSum w S ∧ ∃ u : V, ∀ v ∈ S, G.Adj u v) ∧
        (∀ u ∈ R, (∑ v ∈ R, if G.Adj u v then w v else 0) ≤ thresh) := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hex : ∃ u ∈ A, thresh < ∑ v ∈ A, if G.Adj u v then w v else 0
    · obtain ⟨u, huA, hu_heavy⟩ := hex
      let S : Finset V := A.filter (fun v => G.Adj u v)
      have hSA : S ⊆ A := Finset.filter_subset _ _
      have hSw : wSum w S = ∑ v ∈ A, if G.Adj u v then w v else 0 := by
        unfold wSum
        rw [Finset.sum_filter]
      have hS_heavy : thresh < wSum w S := by rw [hSw]; exact hu_heavy
      have hS_nonempty : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hS_heavy
        unfold wSum at hS_heavy
        simp at hS_heavy
        linarith
      have hlt : (A \ S).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hSA hS_nonempty)
      obtain ⟨Vs', R', hR'sub, hVs'sub, hpair', hdisjR', hcov', hheavy', hrem'⟩ :=
        ih (A \ S).card hlt (A \ S) rfl
      refine ⟨S :: Vs', R', hR'sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, hrem'⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact hSA
        · exact (hVs'sub T hT').trans Finset.sdiff_subset
      · rw [List.pairwise_cons]
        refine ⟨fun T hT => ?_, hpair'⟩
        exact Finset.disjoint_left.mpr fun v hvS hvT =>
          (Finset.mem_sdiff.mp (hVs'sub T hT hvT)).2 hvS
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact Finset.disjoint_left.mpr fun v hvS hvR =>
            (Finset.mem_sdiff.mp (hR'sub hvR)).2 hvS
        · exact hdisjR' T hT'
      · intro v hvA
        by_cases hvS : v ∈ S
        · exact Or.inr ⟨S, List.mem_cons_self, hvS⟩
        · rcases hcov' v (Finset.mem_sdiff.mpr ⟨hvA, hvS⟩) with hvR | ⟨T, hT, hvT⟩
          · exact Or.inl hvR
          · exact Or.inr ⟨T, List.mem_cons_of_mem S hT, hvT⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact ⟨hS_heavy, u, fun v hv => (Finset.mem_filter.mp hv).2⟩
        · exact hheavy' T hT'
    · push Not at hex
      refine ⟨[], A, Finset.Subset.refl _, ?_, List.Pairwise.nil, ?_, fun v hv => Or.inl hv, ?_, hex⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
private lemma list_sum_wSum_le_univ {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (Vs : List (Finset V)) (hpair : Vs.Pairwise Disjoint) :
    (Vs.map (wSum w)).sum ≤ wSum w Finset.univ := by
  have hbi : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
      (L.map (wSum w)).sum = ∑ v ∈ L.foldr (· ∪ ·) ∅, w v := by
    intro L hL
    induction L with
    | nil => simp
    | cons S rest ih =>
      rw [List.pairwise_cons] at hL
      have hdisj : Disjoint S (rest.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro v hvS hvU
        have : ∃ T ∈ rest, v ∈ T := by
          clear hL ih hvS
          induction rest with
          | nil => simp at hvU
          | cons T ts ih2 =>
            simp only [List.foldr_cons, Finset.mem_union] at hvU
            rcases hvU with hvT | hvts
            · exact ⟨T, List.mem_cons_self, hvT⟩
            · rcases ih2 hvts with ⟨T', hT', hvT'⟩
              exact ⟨T', List.mem_cons_of_mem T hT', hvT'⟩
        rcases this with ⟨T, hT, hvT⟩
        exact Finset.disjoint_left.mp (hL.1 T hT) hvS hvT
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, wSum]
      rw [Finset.sum_union hdisj, ih hL.2]
  rw [hbi Vs hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hw v
private lemma edgeMass_restrict_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V → ℝ)
    (hf : ∀ v, v ∉ S → f v = 0) :
    edgeMass G f = edgeMass (G.induce (S : Set V)) (fun x => f x.1) := by
  unfold edgeMass
  congr 1
  have h1 :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f u * f v else 0) =
      ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then f u * f v else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hvS
      simp [hf v hvS]
    · intro u _ huS
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hf u huS]
  rw [h1]
  have h2 :
      (∑ u : S, ∑ v : S, if (G.induce (S : Set V)).Adj u v then f u.1 * f v.1 else 0) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then f u * f v else 0 := by
    change (∑ u : S, ∑ v : S, if G.Adj u.1 v.1 then f u.1 * f v.1 else 0) = _
    rw [Finset.sum_coe_sort S (fun u => ∑ v : S, if G.Adj u v.1 then f u * f v.1 else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.sum_coe_sort S (fun v => if G.Adj u v then f u * f v else 0)
  exact h2.symm
private lemma list_flatMap_sum_eq {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
private lemma list_sum_map_mul_left {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring
private lemma list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
private lemma list_sum_eq_zero_of_all_zero {α : Type*} (L : List α) (f : α → ℝ)
    (h : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]
private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private lemma list_sum_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a - g a)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private lemma list_sum_finset {α ι : Type*} (L : List α) (I : Finset ι) (f : α → ι → ℝ) :
    (L.map (fun a => ∑ i ∈ I, f a i)).sum = ∑ i ∈ I, (L.map (fun a => f a i)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
private lemma list_sum_eq_single_of_pairwise {α : Type*} (L : List α) (f : α → ℝ)
    (a₀ : α) (ha₀ : a₀ ∈ L) (huniq : ∀ b ∈ L, f b ≠ 0 → b = a₀)
    (hnodup : L.Nodup) : (L.map f).sum = f a₀ := by
  induction L with
  | nil => simp at ha₀
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha₀ with rfl | ha₀'
    · have hrest : (rest.map f).sum = 0 := by
        refine list_sum_eq_zero_of_all_zero rest f fun b hb => ?_
        by_contra hne
        have hba := huniq b (List.mem_cons_of_mem a₀ hb) hne
        exact hnodup.1 (hba ▸ hb)
      rw [hrest, add_zero]
    · have hfa : f a = 0 := by
        by_contra hne
        have haa₀ := huniq a List.mem_cons_self hne
        exact hnodup.1 (haa₀ ▸ ha₀')
      rw [hfa, zero_add]
      exact ih ha₀' (fun b hb => huniq b (List.mem_cons_of_mem a hb)) hnodup.2
private lemma br_step_eq (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) =
      (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
  have hεne : ε ≠ 0 := hε.ne'
  have h4 : (ε / 4) ^ (-((r - 2 : ℕ) : ℤ)) =
      ε ^ (-((r - 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (2 * (r - 2)) := by
    rw [div_eq_mul_inv, mul_zpow]
    have h2 : ((4 : ℝ)⁻¹) ^ (-((r - 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (2 * (r - 2)) := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4eq, inv_zpow, zpow_neg, inv_inv, zpow_natCast, ← pow_mul]
    rw [h2]
  rw [h4]
  have hpow2 : (8 : ℝ) * (2 : ℝ) ^ (r * (r - 2)) * (2 : ℝ) ^ (2 * (r - 2)) =
      (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, ← pow_add, ← pow_add]
    congr 1
    have hsub1 : r + 1 - 2 = r - 1 := by omega
    rw [hsub1]
    have hk : r = (r - 2) + 2 := by omega
    have h1 : r - 1 = (r - 2) + 1 := by omega
    rw [h1]
    set k := r - 2
    have hrk : r = k + 2 := hk
    rw [hrk]
    ring
  have hpowε : ε⁻¹ * ε ^ (-((r - 2 : ℕ) : ℤ)) = ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hεne]
    congr 1
    omega
  calc (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε ^ (-((r - 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (2 * (r - 2))))
      = ((8 : ℝ) * (2 : ℝ) ^ (r * (r - 2)) * (2 : ℝ) ^ (2 * (r - 2))) *
          (ε⁻¹ * ε ^ (-((r - 2 : ℕ) : ℤ))) := by ring
    _ = (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
        rw [hpow2, hpowε]
private lemma one_le_br (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r * (r - 2)) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ε ^ (-((r - 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ ((one_le_inv₀ hε).mpr (by linarith))
  exact one_le_mul_of_one_le_of_one_le h1 h2
private lemma two_le_br_succ (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    2 ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
  have hexp : 1 ≤ (r + 1) * (r + 1 - 2) := by
    have : 1 ≤ r + 1 - 2 := by omega
    nlinarith
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) := pow_le_pow_right₀ (by norm_num) hexp
  have h2 : (1 : ℝ) ≤ ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ ((one_le_inv₀ hε).mpr (by linarith))
  nlinarith
theorem exists_random_multipliers {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    ∃ L : List (ℝ × (V → ℝ)),
      (∀ p ∈ L, 0 ≤ p.1) ∧
      (L.map Prod.fst).sum = 1 ∧
      (∀ p ∈ L, ∀ v, 0 ≤ p.2 v ∧
        p.2 v ≤ (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ))) ∧
      (∀ v, (L.map (fun p => p.1 * p.2 v)).sum = 1) ∧
      (L.map (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum ≤
        ε * (wSum w Finset.univ) ^ 2 := by
  induction r, hr using Nat.le_induction generalizing V ε with
  | base =>
    refine ⟨[(1, fun _ => 1)], ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro p hp v
      simp only [List.mem_singleton] at hp
      subst hp
      simp
    · intro v; simp
    · have hem : edgeMass G (fun v => w v * 1) = 0 := by
        unfold edgeMass
        simp [no_adj_of_cliqueFree_two hcf]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, hem]
      positivity
  | succ r hr ih =>
    set s : ℝ := wSum w Finset.univ
    set η : ℝ := ε / 4
    have hη_pos : 0 < η := by positivity
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun v _ => (hw v).le
    have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
    obtain ⟨Vs, R, -, -, hpair, hdisjR, hcov, hheavy, hrem⟩ :=
      peel_heavy_nbhds G w (η * s) (mul_nonneg hη_pos.le hs_nonneg) Finset.univ
    have hR_edge : (1 / 2 : ℝ) * ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) ≤
        (1 / 2 : ℝ) * η * s ^ 2 := by
      have h1 : ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) ≤
          ∑ u ∈ R, w u * (η * s) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hpull : (∑ v ∈ R, if G.Adj u v then w u * w v else 0) =
            w u * ∑ v ∈ R, if G.Adj u v then w v else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (hrem u hu) (hw_nn u)
      have h2 : ∑ u ∈ R, w u * (η * s) = wSum w R * (η * s) := by
        unfold wSum; rw [Finset.sum_mul]
      have hRw : wSum w R ≤ s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun v _ _ => hw_nn v
      have hηs : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
      have h3 : wSum w R * (η * s) ≤ η * s ^ 2 := by nlinarith
      linarith
    by_cases hVs_nil : Vs = []
    · have hRuniv : R = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        rcases hcov v (Finset.mem_univ v) with hvR | ⟨S, hS, _⟩
        · exact hvR
        · rw [hVs_nil] at hS; simp at hS
      refine ⟨[(1, fun _ => 1)], ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro p hp v
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨zero_le_one, one_le_br (r + 1) hε hε_le⟩
      · intro v; simp
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
          mul_one]
        have hem : edgeMass G w ≤ (1 / 2 : ℝ) * η * s ^ 2 := by
          unfold edgeMass
          rw [← hRuniv]
          exact hR_edge
        have hη_le : (1 / 2 : ℝ) * η * s ^ 2 ≤ ε * s ^ 2 := by
          have : 0 ≤ s ^ 2 := sq_nonneg s
          change (1 / 2 : ℝ) * (ε / 4) * s ^ 2 ≤ ε * s ^ 2
          nlinarith
        exact hem.trans hη_le
    · obtain ⟨S₀, rest, hVs⟩ := List.exists_cons_of_ne_nil hVs_nil
      have hVs_nonempty : ∀ S ∈ Vs, S.Nonempty := fun S hS => by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hh := (hheavy S hS).1
        rw [hempty] at hh
        unfold wSum at hh
        simp at hh
        have : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
        linarith
      have hVs_nodup : Vs.Nodup := by
        refine List.Pairwise.imp_of_mem ?_ hpair
        intro S T hS _ hdisj hEq
        subst hEq
        obtain ⟨v, hv⟩ := hVs_nonempty S hS
        exact Finset.disjoint_left.mp hdisj hv hv
      set b : ℝ := (Vs.map (wSum w)).sum
      have hb_le_s : b ≤ s := list_sum_wSum_le_univ w hw_nn Vs hpair
      have hS_pos : ∀ S ∈ Vs, 0 < wSum w S := fun S hS => by
        have := (hheavy S hS).1
        have : 0 ≤ η * s := mul_nonneg hη_pos.le hs_nonneg
        linarith
      have hb_pos : 0 < b := by
        have hmem : S₀ ∈ Vs := by rw [hVs]; exact List.mem_cons_self
        have h0 : 0 < wSum w S₀ := hS_pos S₀ hmem
        have hle : wSum w S₀ ≤ b := by
          rw [show b = (Vs.map (wSum w)).sum from rfl, hVs]
          simp only [List.map_cons, List.sum_cons]
          have hrest_nn : 0 ≤ (rest.map (wSum w)).sum := by
            refine List.sum_nonneg ?_
            intro x hx
            rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
            exact (hS_pos T (by rw [hVs]; exact List.mem_cons_of_mem S₀ hT)).le
          linarith
        linarith
      let pOf : Finset V → ℝ := fun S => wSum w S / (2 * b)
      have hpOf_pos : ∀ S ∈ Vs, 0 < pOf S := fun S hS =>
        div_pos (hS_pos S hS) (by positivity)
      have hpOf_gt : ∀ S ∈ Vs, ε / 8 < pOf S := fun S hS => by
        have hh : η * s < wSum w S := (hheavy S hS).1
        have h1 : (ε / 8) * (2 * b) = η * b := by
          change (ε / 8) * (2 * b) = (ε / 4) * b; ring
        have h2 : η * b ≤ η * s := mul_le_mul_of_nonneg_left hb_le_s hη_pos.le
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hε'_pos : 0 < ε / 4 := by positivity
      have hε'_le : ε / 4 ≤ 1 / 2 := by linarith
      have hrec : ∀ S : Finset V, S ∈ Vs →
          ∃ L : List (ℝ × (S → ℝ)),
            (∀ p ∈ L, 0 ≤ p.1) ∧
            (L.map Prod.fst).sum = 1 ∧
            (∀ p ∈ L, ∀ x : S, 0 ≤ p.2 x ∧
              p.2 x ≤ (2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) ∧
            (∀ x : S, (L.map (fun p => p.1 * p.2 x)).sum = 1) ∧
            (L.map (fun p => p.1 * edgeMass (G.induce (S : Set V))
              (fun x => w x.1 * p.2 x))).sum ≤ (ε / 4) * (wSum w S) ^ 2 := by
        intro S hS
        obtain ⟨u, hu⟩ := (hheavy S hS).2
        have hcfS : (G.induce (S : Set V)).CliqueFree r :=
          cliqueFree_induce_of_common_nbr hcf S u hu
        obtain ⟨LS, hLS1, hLS2, hLS3, hLS4, hLS5⟩ :=
          ih (G.induce (S : Set V)) hcfS (fun x => w x.1) (fun x => hw x.1) hε'_pos hε'_le
        have hwSum_eq : wSum (fun x : (S : Set V) => w x.1) Finset.univ = wSum w S := by
          unfold wSum
          convert Finset.sum_coe_sort S w
        rw [hwSum_eq] at hLS5
        exact ⟨LS, hLS1, hLS2, hLS3, hLS4, hLS5⟩
      classical
      choose recL hrec1 hrec2 hrec3 hrec4 hrec5 using hrec
      let liftS : ∀ S : Finset V, List (ℝ × (V → ℝ)) := fun S =>
        if hS : S ∈ Vs then
          (recL S hS).map (fun pm =>
            (pOf S * pm.1, fun v => if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0))
        else []
      let mR : V → ℝ := fun v => if v ∈ R then 2 else 0
      let L : List (ℝ × (V → ℝ)) := ((1 / 2 : ℝ), mR) :: Vs.flatMap liftS
      refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
      · 
        intro pm hpm
        rcases List.mem_cons.mp hpm with rfl | hpm'
        · norm_num
        · rcases List.mem_flatMap.mp hpm' with ⟨S, hS, hmem⟩
          simp only [liftS, dite_eq_left hS, List.mem_map] at hmem
          rcases hmem with ⟨q, hq, rfl⟩
          exact mul_nonneg (hpOf_pos S hS).le (hrec1 S hS q hq)
      · 
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hpart : (Vs.map (fun S => ((liftS S).map Prod.fst).sum)).sum = 1 / 2 := by
          have hcongr : Vs.map (fun S => ((liftS S).map Prod.fst).sum) = Vs.map pOf := by
            refine List.map_congr_left fun S hS => ?_
            simp only [liftS, dite_eq_left hS, List.map_map]
            change ((recL S hS).map (fun q => pOf S * q.1)).sum = pOf S
            rw [list_sum_map_mul_left, hrec2 S hS, mul_one]
          rw [hcongr]
          have hdiv : (Vs.map pOf).sum = (1 / (2 * b)) * (Vs.map (wSum w)).sum := by
            rw [← list_sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun S _ => ?_
            simp only [pOf]; ring
          rw [hdiv]
          change (1 / (2 * b)) * b = 1 / 2
          field_simp [hb_pos.ne']
        rw [hpart]
        norm_num
      · 
        intro pm hpm v
        rcases List.mem_cons.mp hpm with rfl | hpm'
        · refine ⟨by simp only [mR]; split_ifs <;> norm_num, ?_⟩
          have hmR_le : mR v ≤ 2 := by simp only [mR]; split_ifs <;> norm_num
          exact hmR_le.trans (two_le_br_succ r hr hε hε_le)
        · rcases List.mem_flatMap.mp hpm' with ⟨S, hS, hmem⟩
          simp only [liftS, dite_eq_left hS, List.mem_map] at hmem
          rcases hmem with ⟨q, hq, rfl⟩
          dsimp only
          by_cases hv : v ∈ S
          · rw [dite_eq_left hv]
            have hqb := hrec3 S hS q hq ⟨v, hv⟩
            have hp_pos := hpOf_pos S hS
            refine ⟨div_nonneg hqb.1 hp_pos.le, ?_⟩
            have hinv : (pOf S)⁻¹ ≤ 8 / ε := by
              have hp_gt := hpOf_gt S hS
              rw [inv_le_iff_one_le_mul₀ hp_pos]
              have : (8 / ε) * (ε / 8) = 1 := by field_simp [hε.ne']
              nlinarith [mul_le_mul_of_nonneg_left hp_gt.le (show (0 : ℝ) ≤ 8 / ε by positivity)]
            calc q.2 ⟨v, hv⟩ / pOf S
                = (pOf S)⁻¹ * q.2 ⟨v, hv⟩ := by ring
              _ ≤ (8 / ε) * ((2 : ℝ) ^ (r * (r - 2)) * (ε / 4) ^ (-((r - 2 : ℕ) : ℤ))) :=
                  mul_le_mul hinv hqb.2 hqb.1 (by positivity)
              _ = (2 : ℝ) ^ ((r + 1) * (r + 1 - 2)) * ε ^ (-((r + 1 - 2 : ℕ) : ℤ)) :=
                  br_step_eq r hr hε
          · rw [dite_eq_right hv]
            exact ⟨le_rfl, (one_le_br (r + 1) hε hε_le).trans' zero_le_one⟩
      · 
        intro v
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hS_contrib : ∀ S ∈ Vs,
            ((liftS S).map (fun p => p.1 * p.2 v)).sum = if v ∈ S then 1 else 0 := by
          intro S hS
          simp only [liftS, dite_eq_left hS, List.map_map]
          by_cases hv : v ∈ S
          · rw [ite_eq_left hv]
            have hpne : pOf S ≠ 0 := (hpOf_pos S hS).ne'
            have hmap_eq : (recL S hS).map ((fun p : ℝ × (V → ℝ) => p.1 * p.2 v) ∘
                fun pm => (pOf S * pm.1, fun u => if hu : u ∈ S then pm.2 ⟨u, hu⟩ / pOf S else 0)) =
                (recL S hS).map (fun pm => pm.1 * pm.2 ⟨v, hv⟩) := by
              refine List.map_congr_left fun pm _ => ?_
              simp only [Function.comp_apply, dite_eq_left hv]
              field_simp [hpne]
            rw [hmap_eq]
            exact hrec4 S hS ⟨v, hv⟩
          · rw [ite_eq_right hv]
            refine list_sum_eq_zero_of_all_zero _ _ fun pm _ => ?_
            simp [hv]
        have hsum_eq : (Vs.map (fun S => ((liftS S).map (fun p => p.1 * p.2 v)).sum)).sum =
            (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum := by
          congr 1
          exact List.map_congr_left hS_contrib
        rw [hsum_eq]
        rcases hcov v (Finset.mem_univ v) with hvR | ⟨S₁, hS₁, hvS₁⟩
        · have hv_not_Vs : ∀ S ∈ Vs, v ∉ S := fun S hS hvS =>
            Finset.disjoint_left.mp (hdisjR S hS) hvS hvR
          have hzero : (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum = 0 :=
            list_sum_eq_zero_of_all_zero _ _ fun S hS => ite_eq_right (hv_not_Vs S hS)
          simp [mR, hvR, hzero]
        · have hv_not_R : v ∉ R := fun hvR =>
            Finset.disjoint_left.mp (hdisjR S₁ hS₁) hvS₁ hvR
          have huniq : ∀ T ∈ Vs, (if v ∈ T then (1 : ℝ) else 0) ≠ 0 → T = S₁ := by
            intro T hT hne
            have hvT : v ∈ T := by by_contra h; exact hne (ite_eq_right h)
            by_contra hneT
            have hdisj : Disjoint T S₁ := by
              rcases List.pairwise_iff_getElem.mp hpair with hp
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS₁
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hp i j hi hj hij
              · exact (hneT rfl).elim
              · exact (hp j i hj hi hji).symm
            exact Finset.disjoint_left.mp hdisj hvT hvS₁
          have hone : (Vs.map (fun S => if v ∈ S then (1 : ℝ) else 0)).sum = 1 := by
            rw [list_sum_eq_single_of_pairwise Vs (fun S => if v ∈ S then (1 : ℝ) else 0)
              S₁ hS₁ huniq hVs_nodup, ite_eq_left hvS₁]
          simp [mR, hv_not_R, hone]
      · 
        simp only [L, List.map_cons, List.sum_cons, list_flatMap_sum_eq]
        have hR_term : (1 / 2 : ℝ) * edgeMass G (fun v => w v * mR v) ≤ η * s ^ 2 := by
          have hemR : edgeMass G (fun v => w v * mR v) =
              4 * ((1 / 2 : ℝ) * ∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then w u * w v else 0) := by
            unfold edgeMass
            have h1 :
                ∑ u : V, ∑ v : V, (if G.Adj u v then w u * mR u * (w v * mR v) else 0) =
                ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then 4 * (w u * w v) else 0) := by
              rw [← Finset.sum_subset (Finset.subset_univ R)]
              · refine Finset.sum_congr rfl fun u hu => ?_
                rw [← Finset.sum_subset (Finset.subset_univ R)]
                · refine Finset.sum_congr rfl fun v hv => ?_
                  simp only [mR, ite_eq_left hu, ite_eq_left hv]
                  split_ifs <;> ring
                · intro v _ hv
                  simp [mR, hv]
              · intro u _ hu
                refine Finset.sum_eq_zero fun v _ => ?_
                simp [mR, hu]
            rw [h1]
            have h2 : ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then 4 * (w u * w v) else 0) =
                4 * ∑ u ∈ R, ∑ v ∈ R, (if G.Adj u v then w u * w v else 0) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              split_ifs <;> ring
            rw [h2]
            ring
          rw [hemR]
          linarith
        have hVs_term :
            (Vs.map (fun S => ((liftS S).map
              (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum)).sum ≤
            (ε / 2) * b ^ 2 := by
          have hstep : ∀ S ∈ Vs,
              ((liftS S).map (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum ≤
              (ε / 2) * b * wSum w S := by
            intro S hS
            simp only [liftS, dite_eq_left hS, List.map_map]
            have hp_pos := hpOf_pos S hS
            have hpne := hp_pos.ne'
            have hmap_eq :
                (recL S hS).map ((fun p : ℝ × (V → ℝ) => p.1 * edgeMass G (fun v => w v * p.2 v)) ∘
                  fun pm => (pOf S * pm.1,
                    fun v => if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0)) =
                (recL S hS).map (fun pm =>
                  (pOf S)⁻¹ * (pm.1 * edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x))) := by
              refine List.map_congr_left fun pm _ => ?_
              simp only [Function.comp_apply]
              have hrestr := edgeMass_restrict_eq_induce G S
                (fun v => w v * (if hv : v ∈ S then pm.2 ⟨v, hv⟩ / pOf S else 0))
                (fun v hv => by simp [hv])
              rw [hrestr]
              have hscale :
                  edgeMass (G.induce (S : Set V))
                    (fun x => w x.1 * (if hv : x.1 ∈ S then pm.2 ⟨x.1, hv⟩ / pOf S else 0)) =
                  (pOf S)⁻¹ ^ 2 *
                    edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x) := by
                unfold edgeMass
                dsimp only
                rw [← mul_assoc, mul_comm ((pOf S)⁻¹ ^ 2) (1 / 2 : ℝ), mul_assoc]
                congr 1
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                have hu : (if hv : u.1 ∈ S then pm.2 ⟨u.1, hv⟩ / pOf S else 0) = pm.2 u / pOf S :=
                  dite_eq_left (Finset.mem_coe.mp u.2)
                have hv : (if hv : v.1 ∈ S then pm.2 ⟨v.1, hv⟩ / pOf S else 0) = pm.2 v / pOf S :=
                  dite_eq_left (Finset.mem_coe.mp v.2)
                rw [hu, hv]
                split_ifs <;> ring
              rw [hscale]
              field_simp [hpne]
            rw [hmap_eq, list_sum_map_mul_left]
            calc (pOf S)⁻¹ * ((recL S hS).map (fun pm =>
                    pm.1 * edgeMass (G.induce (S : Set V)) (fun x => w x.1 * pm.2 x))).sum
                ≤ (pOf S)⁻¹ * ((ε / 4) * (wSum w S) ^ 2) :=
                  mul_le_mul_of_nonneg_left (hrec5 S hS) (inv_nonneg.mpr hp_pos.le)
              _ = (ε / 2) * b * wSum w S := by
                  simp only [pOf]
                  have hSwne : wSum w S ≠ 0 := (hS_pos S hS).ne'
                  field_simp [hSwne, hb_pos.ne']
                  ring
          calc (Vs.map (fun S => ((liftS S).map
                (fun p => p.1 * edgeMass G (fun v => w v * p.2 v))).sum)).sum
              ≤ (Vs.map (fun S => (ε / 2) * b * wSum w S)).sum :=
                list_sum_le_sum Vs _ _ hstep
            _ = (ε / 2) * b * (Vs.map (wSum w)).sum := list_sum_map_mul_left Vs _ _
            _ = (ε / 2) * b ^ 2 := by change (ε / 2) * b * b = (ε / 2) * b ^ 2; ring
        have hb2_le : b ^ 2 ≤ s ^ 2 := by nlinarith
        have hfin : η * s ^ 2 + (ε / 2) * b ^ 2 ≤ ε * s ^ 2 := by
          change (ε / 4) * s ^ 2 + (ε / 2) * b ^ 2 ≤ ε * s ^ 2
          nlinarith
        linarith
private lemma cliqueFree_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hcf : G.CliqueFree r) (S : Finset V) :
    (G.induce (S : Set V)).CliqueFree r := by
  intro T hT
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine hcf (T.map f) ⟨?_, by rw [Finset.card_map, hT.2]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hT.1 ha hb fun h => hxy (congrArg Subtype.val h)
private lemma crossMass_disjoint_pointwise
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x k br Ar : ℝ} (hk_pos : 0 < k)
    (hlog_br : Real.log (1 + k * br) ≤ Ar * x)
    {S D : Finset V} (hdisj : Disjoint S D)
    {m : S → ℝ} (hm : ∀ u : S, 0 ≤ m u ∧ m u ≤ br) :
    0 ≤ (k * Ar * x * (∑ u : S, w u.1 * m u) + wSum w D) +
      (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) +
        (1 / 2 : ℝ) * (wSum w D) ^ 2 -
        k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0) := by
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  set t : ℝ := wSum w D
  let q : V → ℝ := fun v =>
    if h : v ∈ S then (1 + k * m ⟨v, h⟩) * w v
    else if v ∈ D then 0
    else w v
  have hq_nn : ∀ v : V, 0 ≤ q v := fun v => by
    simp only [q]
    split_ifs with hvS hvD
    · have hm0 := (hm ⟨v, hvS⟩).1
      exact mul_nonneg (by positivity) (hw_pos v).le
    · exact le_rfl
    · exact (hw_pos v).le
  have hvar := potF_sub_eq_of_isMaxPotF G hw hq_nn
  have hvtx : (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) ≤
      k * Ar * x * (∑ u : S, w u.1 * m u) + t := by
    have hsplit : (∑ v : V, (q v * Real.log (q v / w v) - q v + w v)) =
        (∑ v ∈ S, (q v * Real.log (q v / w v) - q v + w v)) +
        (∑ v ∈ D, (q v * Real.log (q v / w v) - q v + w v)) := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvSD => ?_
      rw [Finset.mem_union, not_or] at hvSD
      simp [q, hvSD.1, hvSD.2, div_self (hw_pos v).ne']
    rw [hsplit]
    have hDsum : ∑ v ∈ D, (q v * Real.log (q v / w v) - q v + w v) = t := by
      unfold t wSum
      refine Finset.sum_congr rfl fun v hvD => ?_
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hvD
      simp [q, hvS, hvD]
    have hSsum : ∑ v ∈ S, (q v * Real.log (q v / w v) - q v + w v) ≤
        k * Ar * x * (∑ u : S, w u.1 * m u) := by
      rw [← Finset.sum_coe_sort S (fun v => q v * Real.log (q v / w v) - q v + w v),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      set y : ℝ := k * m u
      have hmu := hm u
      have hy_nn : 0 ≤ y := mul_nonneg hk_pos.le hmu.1
      have hy_le : y ≤ k * br := mul_le_mul_of_nonneg_left hmu.2 hk_pos.le
      have hlog_y : Real.log (1 + y) ≤ Ar * x :=
        (Real.log_le_log (by linarith) (by linarith)).trans hlog_br
      have hlog_le_y : Real.log (1 + y) ≤ y := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)
        linarith
      have hstep : (1 + y) * Real.log (1 + y) - y ≤ y * (Ar * x) := by
        have h1 : (1 + y) * Real.log (1 + y) - y ≤ y * Real.log (1 + y) := by linarith
        have h2 : y * Real.log (1 + y) ≤ y * (Ar * x) := mul_le_mul_of_nonneg_left hlog_y hy_nn
        linarith
      have hq_u : q u.1 = (1 + y) * w u.1 := by simp [q, u.2, y]
      have hdiv : q u.1 / w u.1 = 1 + y := by
        rw [hq_u, mul_div_cancel_right₀ _ (hw_pos u.1).ne']
      have hrewrite : q u.1 * Real.log (q u.1 / w u.1) - q u.1 + w u.1 =
          w u.1 * ((1 + y) * Real.log (1 + y) - y) := by
        rw [hdiv, hq_u]; ring
      rw [hrewrite]
      have hmul := mul_le_mul_of_nonneg_left hstep (hw_pos u.1).le
      calc w u.1 * ((1 + y) * Real.log (1 + y) - y)
          ≤ w u.1 * (y * (Ar * x)) := hmul
        _ = k * Ar * x * (w u.1 * m u) := by simp only [y]; ring
    rw [hDsum]
    linarith
  have hedge : edgeMass G (fun v => q v - w v) ≤
      k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) +
      (1 / 2 : ℝ) * t ^ 2 -
      k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0 := by
    let d : V → ℝ := fun v => q v - w v
    have hd_zero : ∀ v, v ∉ S ∪ D → d v = 0 := fun v hv => by
      rw [Finset.mem_union, not_or] at hv
      simp [d, q, hv.1, hv.2]
    have hd_S : ∀ v (hv : v ∈ S), d v = k * (w v * m ⟨v, hv⟩) := fun v hv => by
      simp only [d, q, dite_eq_left hv]; ring
    have hd_D : ∀ v, v ∈ D → d v = -w v := fun v hv => by
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hv
      simp only [d, q, dite_eq_right hvS, ite_eq_left hv]; ring
    have hdecomp :
        ∑ u : V, ∑ v : V, (if G.Adj u v then d u * d v else 0) =
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ S, ∑ v ∈ D, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ D, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) +
        (∑ u ∈ D, ∑ v ∈ D, if G.Adj u v then d u * d v else 0) := by
      have h1 :
          ∑ u : V, ∑ v : V, (if G.Adj u v then d u * d v else 0) =
          ∑ u ∈ S ∪ D, ∑ v ∈ S ∪ D, (if G.Adj u v then d u * d v else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ (S ∪ D))]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (S ∪ D))]
          intro v _ hv; simp [hd_zero v hv]
        · intro u _ hu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [hd_zero u hu]
      rw [h1, Finset.sum_union hdisj]
      simp only [Finset.sum_union hdisj, Finset.sum_add_distrib]
      ring
    have hSS : (1 / 2 : ℝ) * (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then d u * d v else 0) =
        k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * m u) := by
      unfold edgeMass
      dsimp only
      rw [← mul_assoc, mul_comm (k ^ 2) (1 / 2 : ℝ), mul_assoc]
      congr 1
      rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ S, if G.Adj u v then d u * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr (by ext x; simp) fun u _ => ?_
      rw [← Finset.sum_coe_sort S (fun v => if G.Adj u.1 v then d u.1 * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr (by ext x; simp) fun v _ => ?_
      change (if G.Adj u.1 v.1 then d u.1 * d v.1 else 0) =
        k ^ 2 * (if G.Adj u.1 v.1 then (w u.1 * m u) * (w v.1 * m v) else 0)
      have hdu : d u.1 = k * (w u.1 * m u) := hd_S u.1 u.2
      have hdv : d v.1 = k * (w v.1 * m v) := hd_S v.1 v.2
      rw [hdu, hdv]
      split_ifs <;> ring
    have hDD : ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) ≤ t ^ 2 := by
      calc ∑ u ∈ D, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0)
          ≤ ∑ u ∈ D, ∑ v ∈ D, w u * w v := by
            refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
            rw [hd_D u hu, hd_D v hv]
            split_ifs
            · linarith
            · exact mul_nonneg (hw_pos u).le (hw_pos v).le
        _ = t ^ 2 := by
            unfold t wSum
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    have hSD : ∑ u ∈ S, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) =
        -k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * m u * w v else 0 := by
      rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ D, if G.Adj u v then d u * d v else 0),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hdu : d u.1 = k * (w u.1 * m u) := hd_S u.1 u.2
      rw [hdu, hd_D v hv]
      split_ifs <;> ring
    have hDS : ∑ u ∈ D, ∑ v ∈ S, (if G.Adj u v then d u * d v else 0) =
        ∑ u ∈ S, ∑ v ∈ D, (if G.Adj u v then d u * d v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj v u
      · rw [ite_eq_left hadj, ite_eq_left hadj.symm]; ring
      · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
    have hem_eq : edgeMass G d = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then d u * d v else 0 := rfl
    rw [hem_eq, hdecomp, hDS]
    linarith
  linarith [hvar.1, hvar.2]
private lemma crossMass_disjoint_error_bound {r : ℕ} {x s t cm : ℝ}
    (hx : 1 ≤ x) (hS_lo : Real.exp (-x) ≤ s) (hS_hi : s ≤ Real.exp x)
    (ht_nn : 0 ≤ t) (hD_hi : t ≤ Real.exp x)
    (hmain : Real.exp (4 * x) * cm ≤
      Real.exp (4 * x) * (4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2) *
        x * s + t + s ^ 2 + (1 / 2 : ℝ) * t ^ 2) :
    cm ≤ (4 * (r : ℝ) ^ 2) * x * s := by
  set k : ℝ := Real.exp (4 * x)
  set Ar : ℝ := 4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
  have hk_pos : 0 < k := Real.exp_pos _
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos (-x)) hS_lo
  have hx_nn : 0 ≤ x := by linarith
  have hexp_le1 : Real.exp x ≤ k := Real.exp_le_exp.mpr (by linarith)
  have herr1 : s ^ 2 ≤ k * (x * s) := by
    have h1 : s ≤ k * x := calc
      s ≤ Real.exp x := hS_hi
      _ ≤ k := hexp_le1
      _ = k * 1 := (mul_one k).symm
      _ ≤ k * x := mul_le_mul_of_nonneg_left hx hk_pos.le
    calc s ^ 2 = s * s := sq s
      _ ≤ (k * x) * s := mul_le_mul_of_nonneg_right h1 hs_pos.le
      _ = k * (x * s) := by ring
  have herr2 : t ≤ k * (x * s) := by
    have h1 : Real.exp x ≤ k * Real.exp (-x) := by
      simp only [k, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : t ≤ k * s := hD_hi.trans (h1.trans (mul_le_mul_of_nonneg_left hS_lo hk_pos.le))
    calc t ≤ k * s := h2
      _ = (k * s) * 1 := (mul_one _).symm
      _ ≤ (k * s) * x := mul_le_mul_of_nonneg_left hx (mul_nonneg hk_pos.le hs_pos.le)
      _ = k * (x * s) := by ring
  have herr3 : (1 / 2 : ℝ) * t ^ 2 ≤ k * (x * s) := by
    have ht2 : t ^ 2 ≤ Real.exp (2 * x) := by
      have hsq : Real.exp (2 * x) = Real.exp x ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq, sq, sq]
      exact mul_le_mul hD_hi hD_hi ht_nn (Real.exp_pos x).le
    have h1 : Real.exp (2 * x) ≤ k * Real.exp (-x) := by
      simp only [k, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 : t ^ 2 ≤ k * s := ht2.trans (h1.trans (mul_le_mul_of_nonneg_left hS_lo hk_pos.le))
    have h3 : (1 / 2 : ℝ) * t ^ 2 ≤ k * s := by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    calc (1 / 2 : ℝ) * t ^ 2 ≤ k * s := h3
      _ = (k * s) * 1 := (mul_one _).symm
      _ ≤ (k * s) * x := mul_le_mul_of_nonneg_left hx (mul_nonneg hk_pos.le hs_pos.le)
      _ = k * (x * s) := by ring
  have hAr_le : Ar + 3 ≤ 4 * (r : ℝ) ^ 2 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hsq : 0 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
      have : 1 + (r : ℝ) * ((r : ℝ) - 2) = ((r : ℝ) - 1) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have h1 : (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
      calc (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
          ≤ (1 + (r : ℝ) * ((r : ℝ) - 2)) * 1 := mul_le_mul_of_nonneg_left hlog2_le hsq
        _ = 1 + (r : ℝ) * ((r : ℝ) - 2) := mul_one _
    have h2 : 0 ≤ 3 * ((r : ℝ) - 1) ^ 2 + 5 := by positivity
    simp only [Ar]
    linarith [h1, h2]
  have hbound : k * cm ≤ k * ((4 * (r : ℝ) ^ 2) * x * s) := by
    have h1 : k * cm ≤ k * ((Ar + 3) * x * s) := by linarith
    have h2 : (Ar + 3) * x * s ≤ (4 * (r : ℝ) ^ 2) * x * s := by
      have hxs : 0 ≤ x * s := mul_nonneg hx_nn hs_pos.le
      calc (Ar + 3) * x * s = (Ar + 3) * (x * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * (x * s) := mul_le_mul_of_nonneg_right hAr_le hxs
        _ = (4 * (r : ℝ) ^ 2) * x * s := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk_pos.le)
  exact le_of_mul_le_mul_left hbound hk_pos
private lemma crossMass_disjoint_middle {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x : ℝ} (hx : 1 ≤ x) {S D : Finset V} (hdisj : Disjoint S D)
    (hS_lo : Real.exp (-x) ≤ wSum w S) (hS_hi : wSum w S ≤ Real.exp x)
    (hD_hi : wSum w D ≤ Real.exp x) :
    crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x * wSum w S := by
  set s : ℝ := wSum w S
  set t : ℝ := wSum w D
  set ε : ℝ := Real.exp (-8 * x)
  set k : ℝ := Real.exp (4 * x)
  set Ar : ℝ := 4 + 8 * ((r : ℝ) - 2) + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2
  have hε_pos : 0 < ε := Real.exp_pos _
  have hk_pos : 0 < k := Real.exp_pos _
  have hε_le : ε ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (8 * x) := by
      have h := Real.add_one_le_exp (8 * x)
      linarith
    have h2 : ε = (Real.exp (8 * x))⁻¹ := by
      simp only [ε, ← Real.exp_neg]; ring_nf
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  obtain ⟨L, hL1, hL2, hL3, hL4, hL5⟩ :=
    exists_random_multipliers hr (G.induce (S : Set V)) (cliqueFree_induce hcf S)
      (fun u : S => w u.1) (fun u : S => hw_pos u.1) hε_pos hε_le
  have hwSumS : wSum (fun u : S => w u.1) Finset.univ = s := by
    unfold wSum s
    exact Finset.sum_coe_sort S w
  rw [hwSumS] at hL5
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun v _ => (hw_pos v).le
  set br : ℝ := (2 : ℝ) ^ (r * (r - 2)) * ε ^ (-((r - 2 : ℕ) : ℤ))
  have hbr_ge_one : 1 ≤ br := one_le_br r hε_pos hε_le
  have hk_ge_one : 1 ≤ k := Real.one_le_exp (by linarith)
  have hlog_br : Real.log (1 + k * br) ≤ Ar * x := by
    have h1_le : 1 ≤ k * br := one_le_mul_of_one_le_of_one_le hk_ge_one hbr_ge_one
    have h2 : 1 + k * br ≤ 2 * k * br := by linarith
    have hlog1 : Real.log (1 + k * br) ≤ Real.log (2 * k * br) :=
      Real.log_le_log (by linarith) h2
    have hlog2 : Real.log (2 * k * br) =
        (4 + 8 * ((r : ℝ) - 2)) * x + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := by
      have hεpow : ε ^ (-((r - 2 : ℕ) : ℤ)) = Real.exp (8 * ((r : ℝ) - 2) * x) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        have hεinv : ε⁻¹ = Real.exp (8 * x) := by
          simp only [ε, ← Real.exp_neg]; ring_nf
        rw [hεinv, ← Real.exp_nat_mul]
        congr 1
        have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
          rw [Nat.cast_sub hr, Nat.cast_ofNat]
        rw [hcast]
        ring
      have h2kbr : 2 * k * br =
          (2 : ℝ) ^ (1 + r * (r - 2)) * Real.exp ((4 + 8 * ((r : ℝ) - 2)) * x) := by
        calc 2 * k * br
            = (2 * (2 : ℝ) ^ (r * (r - 2))) *
                (Real.exp (4 * x) * Real.exp (8 * ((r : ℝ) - 2) * x)) := by
                simp only [br, hεpow, k]; ring
          _ = (2 : ℝ) ^ (1 + r * (r - 2)) * Real.exp ((4 + 8 * ((r : ℝ) - 2)) * x) := by
                rw [pow_add, pow_one, ← Real.exp_add]
                congr 2
                ring
      rw [h2kbr, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
      have hcast : ((1 + r * (r - 2) : ℕ) : ℝ) = 1 + (r : ℝ) * ((r : ℝ) - 2) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_ofNat]
      rw [hcast]
      ring
    have hlog2_nn : 0 ≤ (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := by
      have hsq : 0 ≤ 1 + (r : ℝ) * ((r : ℝ) - 2) := by
        have : 1 + (r : ℝ) * ((r : ℝ) - 2) = ((r : ℝ) - 1) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      exact mul_nonneg hsq (Real.log_nonneg (by norm_num))
    calc Real.log (1 + k * br) ≤ Real.log (2 * k * br) := hlog1
      _ = (4 + 8 * ((r : ℝ) - 2)) * x + (1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2 := hlog2
      _ ≤ (4 + 8 * ((r : ℝ) - 2)) * x + ((1 + (r : ℝ) * ((r : ℝ) - 2)) * Real.log 2) * x := by
          have := mul_le_mul_of_nonneg_left hx hlog2_nn
          linarith
      _ = Ar * x := by simp only [Ar]; ring
  have havg : 0 ≤ (L.map (fun pm => pm.1 * (
      (k * Ar * x * (∑ u : S, w u.1 * pm.2 u) + t) +
      (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u) +
        (1 / 2 : ℝ) * t ^ 2 -
        k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0)))).sum := by
    refine List.sum_nonneg fun z hz => ?_
    rcases List.mem_map.mp hz with ⟨pm, hpm, rfl⟩
    exact mul_nonneg (hL1 pm hpm)
      (crossMass_disjoint_pointwise G hw hk_pos hlog_br hdisj (hL3 pm hpm))
  have hterm1 : (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum =
      k * Ar * x * s := by
    have h1 : (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum =
        k * Ar * x * (L.map (fun pm => ∑ u : S, w u.1 * (pm.1 * pm.2 u))).sum := by
      rw [← list_sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun pm _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, list_sum_finset L Finset.univ]
    have h2 : ∑ u : S, (L.map (fun pm => w u.1 * (pm.1 * pm.2 u))).sum = s := by
      have : ∀ u : S, (L.map (fun pm => w u.1 * (pm.1 * pm.2 u))).sum = w u.1 := fun u => by
        rw [list_sum_map_mul_left, hL4 u, mul_one]
      simp_rw [this]
      exact Finset.sum_coe_sort S w
    rw [h2]
  have hterm2 : (L.map (fun pm => pm.1 * t)).sum = t := by
    have : (L.map (fun pm => pm.1 * t)).sum = t * (L.map Prod.fst).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [this, hL2, mul_one]
  have hterm3 : (L.map (fun pm => pm.1 * (k ^ 2 *
      edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum ≤ s ^ 2 := by
    have h1 : (L.map (fun pm => pm.1 * (k ^ 2 *
        edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum =
        k ^ 2 * (L.map (fun pm =>
          pm.1 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u))).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [h1]
    have hk2ε : k ^ 2 * ε = 1 := by
      simp only [k, ε, sq, ← Real.exp_add]
      have : 4 * x + 4 * x + -8 * x = 0 := by ring
      rw [this, Real.exp_zero]
    calc k ^ 2 * (L.map (fun pm =>
            pm.1 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u))).sum
        ≤ k ^ 2 * (ε * s ^ 2) := mul_le_mul_of_nonneg_left hL5 (sq_nonneg k)
      _ = (k ^ 2 * ε) * s ^ 2 := by ring
      _ = s ^ 2 := by rw [hk2ε, one_mul]
  have hterm4 : (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum = (1 / 2 : ℝ) * t ^ 2 := by
    have : (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum =
        ((1 / 2 : ℝ) * t ^ 2) * (L.map Prod.fst).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => by ring
    rw [this, hL2, mul_one]
  have hterm5 : (L.map (fun pm => pm.1 * (k *
      ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum =
      k * crossMass G w S D := by
    have h1 : (L.map (fun pm => pm.1 * (k *
        ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum =
        k * (L.map (fun pm => ∑ u : S, ∑ v ∈ D,
          if G.Adj u.1 v then (w u.1 * w v) * (pm.1 * pm.2 u) else 0)).sum := by
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun pm _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [h1, list_sum_finset L Finset.univ]
    congr 1
    unfold crossMass
    rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ D, if G.Adj u v then w u * w v else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [list_sum_finset L D]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u.1 v
    · simp only [ite_eq_left hadj]
      rw [list_sum_map_mul_left, hL4 u, mul_one]
    · simp only [ite_eq_right hadj]
      exact list_sum_eq_zero_of_all_zero L _ fun _ _ => rfl
  have hexpand :
      (L.map (fun pm => pm.1 * (
        (k * Ar * x * (∑ u : S, w u.1 * pm.2 u) + t) +
        (k ^ 2 * edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u) +
          (1 / 2 : ℝ) * t ^ 2 -
          k * ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0)))).sum =
      (L.map (fun pm => pm.1 * (k * Ar * x * ∑ u : S, w u.1 * pm.2 u))).sum +
      (L.map (fun pm => pm.1 * t)).sum +
      (L.map (fun pm => pm.1 * (k ^ 2 *
        edgeMass (G.induce (S : Set V)) (fun u => w u.1 * pm.2 u)))).sum +
      (L.map (fun pm => pm.1 * ((1 / 2 : ℝ) * t ^ 2))).sum -
      (L.map (fun pm => pm.1 * (k *
        ∑ u : S, ∑ v ∈ D, if G.Adj u.1 v then w u.1 * pm.2 u * w v else 0))).sum := by
    rw [← list_sum_add, ← list_sum_add, ← list_sum_add, ← list_sum_sub]
    congr 1
    refine List.map_congr_left fun pm _ => by ring
  rw [hexpand, hterm1, hterm2, hterm4, hterm5] at havg
  have hmain : k * crossMass G w S D ≤ k * Ar * x * s + t + s ^ 2 + (1 / 2 : ℝ) * t ^ 2 := by
    linarith [hterm3]
  exact crossMass_disjoint_error_bound hx hS_lo hS_hi ht_nn hD_hi hmain
private lemma crossMass_disjoint {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w)
    {x : ℝ} (hx : 1 ≤ x) {S D : Finset V} (hdisj : Disjoint S D)
    (hS_hi : wSum w S ≤ Real.exp x) (hD_hi : wSum w D ≤ Real.exp x) :
    crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) := by
  set s : ℝ := wSum w S
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun v _ => (hw_pos v).le
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have : w v ≤ s := Finset.single_le_sum (fun u _ => (hw_pos u).le) hv
      linarith [hw_pos v]
    simp [hS_empty, crossMass, s, ← hs0, gx]
  · by_cases hlo : Real.exp (-x) ≤ s
    · have hmid := crossMass_disjoint_middle hr G hcf hw hx hdisj hlo hS_hi hD_hi
      have hxs_le : x * s ≤ gx x s := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hs_pos)]
        have : 0 ≤ max 0 (Real.log (1 / s)) := le_max_left _ _
        nlinarith
      calc crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x * s := hmid
        _ = (4 * (r : ℝ) ^ 2) * (x * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * gx x s :=
            mul_le_mul_of_nonneg_left hxs_le (by positivity)
    · push Not at hlo
      set x' : ℝ := Real.log (1 / s)
      have hx'_gt : x < x' := by
        have h1 : Real.exp x < 1 / s := by
          rw [lt_div_iff₀ hs_pos]
          calc Real.exp x * s < Real.exp x * Real.exp (-x) :=
                mul_lt_mul_of_pos_left hlo (Real.exp_pos x)
            _ = 1 := by rw [← Real.exp_add]; simp
        calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
          _ < Real.log (1 / s) := Real.log_lt_log (Real.exp_pos x) h1
      have hx'1 : 1 ≤ x' := by linarith
      have hlo' : Real.exp (-x') ≤ s := by
        have : Real.exp (-x') = s := by
          simp only [x', one_div, Real.log_inv, neg_neg, Real.exp_log hs_pos]
        exact this.le
      have hS_hi' : s ≤ Real.exp x' := hS_hi.trans (Real.exp_le_exp.mpr hx'_gt.le)
      have hD_hi' : wSum w D ≤ Real.exp x' := hD_hi.trans (Real.exp_le_exp.mpr hx'_gt.le)
      have hmid := crossMass_disjoint_middle hr G hcf hw hx'1 hdisj hlo' hS_hi' hD_hi'
      have hx's_le : x' * s ≤ gx x s := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hs_pos)]
        have hmax : x' ≤ max 0 (Real.log (1 / s)) := le_max_right _ _
        nlinarith
      calc crossMass G w S D ≤ (4 * (r : ℝ) ^ 2) * x' * s := hmid
        _ = (4 * (r : ℝ) ^ 2) * (x' * s) := by ring
        _ ≤ (4 * (r : ℝ) ^ 2) * gx x s :=
            mul_le_mul_of_nonneg_left hx's_le (by positivity)
private lemma card_bool_pair_filter {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    4 * (Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card =
      Fintype.card (V → Bool) := by
  let fiber (a b : Bool) : Finset (V → Bool) :=
    Finset.univ.filter (fun c : V → Bool => c u = a ∧ c v = b)
  have hcard_eq : ∀ a b : Bool, (fiber a b).card = (fiber true false).card := by
    intro a b
    refine Finset.card_bij (fun c _ => Function.update (Function.update c u true) v false)
      ?_ ?_ ?_
    · intro c _
      simp [fiber, Function.update_of_ne huv]
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      funext z
      by_cases hzu : z = u
      · subst hzu; rw [h1.1, h2.1]
      · by_cases hzv : z = v
        · subst hzv; rw [h1.2, h2.2]
        · have hz := congrFun heq z
          simpa [Function.update_of_ne hzu, Function.update_of_ne hzv] using hz
    · intro c hc
      refine ⟨Function.update (Function.update c u a) v b, ?_, ?_⟩
      · simp [fiber, Function.update_of_ne huv]
      · have hc' := (Finset.mem_filter.mp hc).2
        funext z
        by_cases hzv : z = v
        · subst hzv; simp [hc'.2]
        · by_cases hzu : z = u
          · subst hzu; simp [Function.update_of_ne huv, hc'.1]
          · simp [Function.update_of_ne hzv, Function.update_of_ne hzu]
  have hpart : (Finset.univ : Finset (V → Bool)) =
      (fiber true false ∪ fiber true true) ∪ (fiber false false ∪ fiber false true) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, fiber, true_iff]
    cases c u <;> cases c v <;> simp
  have hd1 : Disjoint (fiber true false) (fiber true true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    rw [a] at b; exact Bool.false_ne_true b
  have hd2 : Disjoint (fiber false false) (fiber false true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    rw [a] at b; exact Bool.false_ne_true b
  have hd3 : Disjoint (fiber true false ∪ fiber true true) (fiber false false ∪ fiber false true) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have hu1 : c u = true := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have hu2 : c u = false := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    rw [hu1] at hu2; exact Bool.false_ne_true hu2.symm
  have htot : Fintype.card (V → Bool) =
      (fiber true false).card + (fiber true true).card +
      (fiber false false).card + (fiber false true).card := by
    rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    omega
  change 4 * (fiber true false).card = Fintype.card (V → Bool)
  rw [htot, hcard_eq true true, hcard_eq false false, hcard_eq false true]
  omega
theorem crossMassBound_of_isMaxPotF {r : ℕ} (hr : 2 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree r)
    {w : V → ℝ} (hw : IsMaxPotF G w) :
    CrossMassBound G w (16 * (r : ℝ) ^ 2) := by
  intro x hx S D hS hD
  have hw_nn : ∀ v : V, 0 ≤ w v := hw.1
  let S' (c : V → Bool) : Finset V := S.filter (fun v => c v = true)
  let D' (c : V → Bool) : Finset V := D.filter (fun v => c v = false)
  have hstep : ∀ c : V → Bool,
      crossMass G w (S' c) (D' c) ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) := by
    intro c
    have hdisj : Disjoint (S' c) (D' c) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have a := (Finset.mem_filter.mp hv1).2
      have b := (Finset.mem_filter.mp hv2).2
      rw [a] at b; exact Bool.false_ne_true b.symm
    have hS'le : wSum w (S' c) ≤ wSum w S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hw_nn v
    have hD'le : wSum w (D' c) ≤ wSum w D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hw_nn v
    have hS'nn : 0 ≤ wSum w (S' c) := Finset.sum_nonneg fun v _ => hw_nn v
    calc crossMass G w (S' c) (D' c)
        ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w (S' c)) :=
          crossMass_disjoint hr G hcf hw hx hdisj (hS'le.trans hS) (hD'le.trans hD)
      _ ≤ (4 * (r : ℝ) ^ 2) * gx x (wSum w S) :=
          mul_le_mul_of_nonneg_left (gx_mono hx hS'nn hS'le) (by positivity)
  have hsum_le :
      ∑ c : V → Bool, crossMass G w (S' c) (D' c) ≤
      (Fintype.card (V → Bool) : ℝ) * ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by
    calc ∑ c : V → Bool, crossMass G w (S' c) (D' c)
        ≤ ∑ _c : V → Bool, ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) :=
          Finset.sum_le_sum fun c _ => hstep c
      _ = (Fintype.card (V → Bool) : ℝ) * ((4 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by simp
  have hsum_eq :
      4 * ∑ c : V → Bool, crossMass G w (S' c) (D' c) =
      (Fintype.card (V → Bool) : ℝ) * crossMass G w S D := by
    unfold crossMass
    have hrewrite : ∀ c : V → Bool,
        ∑ u ∈ S' c, ∑ v ∈ D' c, (if G.Adj u v then w u * w v else 0) =
        ∑ u ∈ S, ∑ v ∈ D,
          if c u = true ∧ c v = false then (if G.Adj u v then w u * w v else 0) else 0 := by
      intro c
      simp only [S', D', Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : c u = true
      · simp only [hu, ↓reduceIte, true_and]
      · simp [hu]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := D)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · simp only [ite_eq_left hadj]
      have hcard : (∑ c : V → Bool, if c u = true ∧ c v = false then w u * w v else 0) =
          ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) *
          (w u * w v) := by
        rw [← Finset.sum_filter]
        simp
      rw [hcard]
      have h4 := card_bool_pair_filter (G.ne_of_adj hadj)
      have h4r : (4 : ℝ) *
          ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) =
          (Fintype.card (V → Bool) : ℝ) := by exact_mod_cast h4
      calc 4 * (((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ) *
              (w u * w v))
          = ((4 : ℝ) * ((Finset.univ.filter (fun c : V → Bool => c u = true ∧ c v = false)).card : ℝ)) *
              (w u * w v) := by ring
        _ = (Fintype.card (V → Bool) : ℝ) * (w u * w v) := by rw [h4r]
    · simp [hadj]
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hmul :
      (Fintype.card (V → Bool) : ℝ) * crossMass G w S D ≤
      (Fintype.card (V → Bool) : ℝ) * ((16 * (r : ℝ) ^ 2) * gx x (wSum w S)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hcard_pos
private lemma wSum_image_le {V V' : Type*} [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V) (A : Finset V') :
    wSum w (A.image π) ≤ wSum (fun a => w (π a)) A := by
  unfold wSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := A.image π)
    (fun a ha => Finset.mem_image_of_mem π ha)]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.single_le_sum (fun b _ => hw (π b)) (Finset.mem_filter.mpr ⟨haA, rfl⟩)
theorem crossMass_le_of_dirEdgeInj {V V' : Type*} [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (A B : Finset V') :
    crossMass H (fun a => w (π a)) A B ≤ crossMass G w (A.image π) (B.image π) := by
  unfold crossMass
  have hLHS : (∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then w (π a) * w (π b) else 0) =
      ∑ p ∈ (A ×ˢ B).filter (fun p => H.Adj p.1 p.2), w (π p.1) * w (π p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  have hRHS : (∑ u ∈ A.image π, ∑ v ∈ B.image π, if G.Adj u v then w u * w v else 0) =
      ∑ q ∈ ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2), w q.1 * w q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hLHS, hRHS]
  let f : V' × V' → V × V := fun p => (π p.1, π p.2)
  have hf_inj : Set.InjOn f (((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)) : Set (V' × V')) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hadj₁ := (Finset.mem_filter.mp hp₁).2
    have hadj₂ := (Finset.mem_filter.mp hp₂).2
    have hpair := Prod.mk.inj heq
    have := hinj p₁.1 p₁.2 p₂.1 p₂.2 hadj₁ hadj₂ hpair.1 hpair.2
    exact Prod.ext this.1 this.2
  have hf_sub : ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).image f ⊆
      ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hadj⟩
    rcases Finset.mem_product.mp hpAB with ⟨ha, hb⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem π ha, Finset.mem_image_of_mem π hb⟩,
        hmap p.1 p.2 hadj⟩
  calc ∑ p ∈ (A ×ˢ B).filter (fun p => H.Adj p.1 p.2), w (π p.1) * w (π p.2)
      = ∑ q ∈ ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).image f, w q.1 * w q.2 := by
        rw [Finset.sum_image hf_inj]
    _ ≤ ∑ q ∈ ((A.image π) ×ˢ (B.image π)).filter (fun q => G.Adj q.1 q.2), w q.1 * w q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun q _ _ => mul_nonneg (hw q.1) (hw q.2)
theorem crossMassBound_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    {C : ℝ} (hCB : CrossMassBound G w C) :
    CrossMassBound H (fun a => w (π a)) C := by
  intro x hx A B hA hB
  let w' : V' → ℝ := fun a => w (π a)
  have hw'_nn : ∀ a : V', 0 ≤ w' a := fun a => hw (π a)
  have hA0_le : wSum w (A.image π) ≤ wSum w' A := wSum_image_le w hw π A
  have hB0_le : wSum w (B.image π) ≤ wSum w' B := wSum_image_le w hw π B
  have hA0_nn : 0 ≤ wSum w (A.image π) := Finset.sum_nonneg fun v _ => hw v
  have hA_nn : 0 ≤ wSum w' A := Finset.sum_nonneg fun a _ => hw'_nn a
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hzero : ∀ a ∈ A, w' a = 0 := fun a ha => by
      have hle : w' a ≤ wSum w' A := Finset.single_le_sum (fun b _ => hw'_nn b) ha
      linarith [hw'_nn a]
    have hcm0 : crossMass H w' A B = 0 := by
      unfold crossMass
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
      simp [hzero a ha]
    rw [hcm0, ← hA0]
    simp [gx]
  · have hA0_pos : 0 < wSum w (A.image π) := by
      have hex : ∃ a ∈ A, 0 < w (π a) := by
        by_contra hall
        push Not at hall
        have : wSum w' A ≤ 0 := Finset.sum_nonpos fun a ha => hall a ha
        linarith
      obtain ⟨a, haA, hwa⟩ := hex
      have hle : w (π a) ≤ wSum w (A.image π) :=
        Finset.single_le_sum (fun v _ => hw v) (Finset.mem_image_of_mem π haA)
      linarith
    have hC_nn : 0 ≤ C := by
      have h0 : crossMass G w (A.image π) ∅ ≤ C * gx x (wSum w (A.image π)) :=
        hCB x hx (A.image π) ∅ (hA0_le.trans hA) (by simp [wSum, (Real.exp_pos x).le])
      have hcm0 : crossMass G w (A.image π) ∅ = 0 := by simp [crossMass]
      have hgx_pos : 0 < gx x (wSum w (A.image π)) := by
        unfold gx
        rw [ite_eq_right (not_le.mpr hA0_pos)]
        exact mul_pos hA0_pos (by linarith [le_max_left (0 : ℝ) (Real.log (1 / wSum w (A.image π)))])
      rw [hcm0] at h0
      exact nonneg_of_mul_nonneg_left h0 hgx_pos
    calc crossMass H w' A B
        ≤ crossMass G w (A.image π) (B.image π) :=
          crossMass_le_of_dirEdgeInj G H w hw π hmap hinj A B
      _ ≤ C * gx x (wSum w (A.image π)) :=
          hCB x hx (A.image π) (B.image π) (hA0_le.trans hA) (hB0_le.trans hB)
      _ ≤ C * gx x (wSum w' A) :=
          mul_le_mul_of_nonneg_left (gx_mono hx hA0_nn hA0_le) hC_nn
theorem edgeMass_le_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    edgeMass H (fun a => w (π a)) ≤ edgeMass G w := by
  have h1 := crossMass_le_of_dirEdgeInj G H w hw π hmap hinj Finset.univ Finset.univ
  have h2 : crossMass G w (Finset.univ.image π) (Finset.univ.image π) ≤
      crossMass G w Finset.univ Finset.univ := by
    unfold crossMass
    calc ∑ u ∈ Finset.univ.image π, ∑ v ∈ Finset.univ.image π, (if G.Adj u v then w u * w v else 0)
        ≤ ∑ u ∈ Finset.univ.image π, ∑ v : V, (if G.Adj u v then w u * w v else 0) :=
          Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => by
              split_ifs
              · exact mul_nonneg (hw u) (hw v)
              · exact le_rfl
      _ ≤ ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
            Finset.sum_nonneg fun v _ => by
              split_ifs
              · exact mul_nonneg (hw u) (hw v)
              · exact le_rfl
  unfold edgeMass
  have hH : (∑ a : V', ∑ b : V', if H.Adj a b then w (π a) * w (π b) else 0) =
      crossMass H (fun a => w (π a)) Finset.univ Finset.univ := rfl
  have hG : (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) =
      crossMass G w Finset.univ Finset.univ := rfl
  rw [hH, hG]
  linarith
theorem triMass_le_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    triMass H (fun a => w (π a)) ≤ triMass G w := by
  unfold triMass
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let TH : Finset (V' × V' × V') :=
    Finset.univ.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2 ∧ H.Adj t.1 t.2.2)
  let TG : Finset (V × V × V) :=
    Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)
  have hLHS :
      (∑ a : V', ∑ b : V', ∑ c : V',
        if H.Adj a b ∧ H.Adj b c ∧ H.Adj a c then w (π a) * w (π b) * w (π c) else 0) =
      ∑ t ∈ TH, w (π t.1) * w (π t.2.1) * w (π t.2.2) := by
    simp only [TH, Finset.sum_filter, Fintype.sum_prod_type]
  have hRHS :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) =
      ∑ t ∈ TG, w t.1 * w t.2.1 * w t.2.2 := by
    simp only [TG, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hLHS, hRHS]
  let f : V' × V' × V' → V × V × V := fun t => (π t.1, π t.2.1, π t.2.2)
  have hf_inj : Set.InjOn f (TH : Set (V' × V' × V')) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h₁ := (Finset.mem_filter.mp ht₁).2
    have h₂ := (Finset.mem_filter.mp ht₂).2
    have hp1 : π t₁.1 = π t₂.1 := congrArg Prod.fst heq
    have hp2 : π t₁.2.1 = π t₂.2.1 := congrArg (fun x => x.2.1) heq
    have hp3 : π t₁.2.2 = π t₂.2.2 := congrArg (fun x => x.2.2) heq
    have hab := hinj t₁.1 t₁.2.1 t₂.1 t₂.2.1 h₁.1 h₂.1 hp1 hp2
    have hbc := hinj t₁.2.1 t₁.2.2 t₂.2.1 t₂.2.2 h₁.2.1 h₂.2.1 hp2 hp3
    exact Prod.ext hab.1 (Prod.ext hab.2 hbc.2)
  have hf_sub : TH.image f ⊆ TG := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    have h := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap _ _ h.1, hmap _ _ h.2.1, hmap _ _ h.2.2⟩
  calc ∑ t ∈ TH, w (π t.1) * w (π t.2.1) * w (π t.2.2)
      = ∑ q ∈ TH.image f, w q.1 * w q.2.1 * w q.2.2 := by rw [Finset.sum_image hf_inj]
    _ ≤ ∑ q ∈ TG, w q.1 * w q.2.1 * w q.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun q _ _ =>
          mul_nonneg (mul_nonneg (hw q.1) (hw q.2.1)) (hw q.2.2)
theorem nbhdWeight_le_of_dirEdgeInj {V V' : Type*} [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) (H : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (π : V' → V)
    (hmap : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (hinj : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (a : V') :
    nbhdWeight H (fun x => w (π x)) a ≤ nbhdWeight G w (π a) := by
  unfold nbhdWeight
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hf_inj : Set.InjOn π ((Finset.univ.filter (fun b => H.Adj a b)) : Set V') := by
    intro b₁ hb₁ b₂ hb₂ heq
    exact (hinj a b₁ a b₂ (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2 rfl heq).2
  have hf_sub : (Finset.univ.filter (fun b => H.Adj a b)).image π ⊆
      Finset.univ.filter (fun v => G.Adj (π a) v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap a b (Finset.mem_filter.mp hb).2⟩
  calc ∑ b ∈ Finset.univ.filter (fun b => H.Adj a b), w (π b)
      = ∑ v ∈ (Finset.univ.filter (fun b => H.Adj a b)).image π, w v := by
        rw [Finset.sum_image hf_inj]
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v => G.Adj (π a) v), w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun v _ _ => hw v
theorem sum_edge_commonWeight_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (if G.Adj u v then w u * w v * commonWeight G w u v else 0) =
    3 * triMass G w := by
  unfold commonWeight triMass
  have hsum :
      ∑ u : V, ∑ v : V,
        (if G.Adj u v then w u * w v * (∑ z : V, if G.Adj u z ∧ G.Adj v z then w z else 0) else 0) =
      ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [ite_eq_left huv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huv, huz, hvz]
    · simp [huv]
  rw [hsum]
  ring
theorem sum_nbhdTriSum_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ u : V, w u * nbhdTriSum G w u = 6 * triMass G w := by
  have h1 : ∑ u : V, w u * nbhdTriSum G w u =
      ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) := by
    unfold nbhdTriSum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have h2 := sum_edge_commonWeight_eq G w
  linarith
theorem triMass_le_of_nbhdWeight_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {L : ℝ} (hL : ∀ u : V, nbhdWeight G w u ≤ L) :
    triMass G w ≤ (L / 3) * edgeMass G w := by
  have hcomm_le : ∀ u v : V, commonWeight G w u v ≤ L := fun u v => by
    have h1 : commonWeight G w u v ≤ nbhdWeight G w u := by
      unfold commonWeight nbhdWeight
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz, hw z]
    exact h1.trans (hL u)
  have h3 : 3 * triMass G w ≤ L * edgeMass G w := by
    rw [← sum_edge_commonWeight_eq G w]
    unfold edgeMass
    have hsum :
        ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) ≤
        L * ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v else 0) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · calc w u * w v * commonWeight G w u v
            ≤ w u * w v * L := mul_le_mul_of_nonneg_left (hcomm_le u v) (mul_nonneg (hw u) (hw v))
          _ = L * (w u * w v) := by ring
      · simp
    linarith
  linarith
private def deleteEdge {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, fun ⟨hu, hv⟩ => h2 ⟨hv, hu⟩, fun ⟨hu, hv⟩ => h1 ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun v ⟨h, _, _⟩ => G.loopless.irrefl v h⟩
private instance deleteEdge_decidableRel {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    DecidableRel (deleteEdge G a b).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)))
private lemma edgeMass_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : G.Adj a b) :
    edgeMass G w - edgeMass (deleteEdge G a b) w = w a * w b := by
  unfold edgeMass
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hsum :
      ∑ u : V, ((∑ v : V, if G.Adj u v then w u * w v else 0) -
        (∑ v : V, if (deleteEdge G a b).Adj u v then w u * w v else 0)) =
      2 * (w a * w b) := by
    have hpt : ∀ u v : V,
        (if G.Adj u v then w u * w v else 0) -
        (if (deleteEdge G a b).Adj u v then w u * w v else 0) =
        (if u = a ∧ v = b then w a * w b else 0) +
        (if u = b ∧ v = a then w a * w b else 0) := by
      intro u v
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        have hba : ¬(u = v ∧ v = u) := fun h => hab_ne h.1
        simp [deleteEdge, hab, hba]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [deleteEdge, hab.symm, hab_ne, hab_ne.symm, mul_comm]
        · have heq : (deleteEdge G a b).Adj u v ↔ G.Adj u v :=
            ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩
          simp [heq, h1, h2]
    have hrew : ∀ u : V,
        (∑ v : V, if G.Adj u v then w u * w v else 0) -
        (∑ v : V, if (deleteEdge G a b).Adj u v then w u * w v else 0) =
        (if u = a then w a * w b else 0) + (if u = b then w a * w b else 0) := by
      intro u
      rw [← Finset.sum_sub_distrib]
      simp_rw [hpt u]
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hua : u = a <;> simp [hua]
      · by_cases hub : u = b <;> simp [hub]
    simp_rw [hrew]
    rw [Finset.sum_add_distrib]
    simp
    ring
  rw [hsum]
  ring
private lemma triMass_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : G.Adj a b) :
    triMass G w - triMass (deleteEdge G a b) w = w a * w b * commonWeight G w a b := by
  unfold triMass commonWeight
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hba : G.Adj b a := hab.symm
  have hpt : ∀ u v z : V,
      (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
      (if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧ (deleteEdge G a b).Adj u z
        then w u * w v * w z else 0) =
      (if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
      (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
      (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
      (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
      (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) +
      (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) := by
    intro u v z
    by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
    · rcases htri with ⟨huv, hvz, huz⟩
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [deleteEdge, huv, hvz, huz, hab_ne, hab_ne.symm]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          have hlhs :
              (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
              (if (deleteEdge G v u).Adj u v ∧ (deleteEdge G v u).Adj v z ∧
                (deleteEdge G v u).Adj u z then w u * w v * w z else 0) =
              w u * w v * w z := by
            simp [deleteEdge, huv, hvz, huz]
          have hrhs :
              (if u = v ∧ v = u ∧ G.Adj v z ∧ G.Adj u z then w v * w u * w z else 0) +
              (if u = u ∧ v = v ∧ G.Adj v z ∧ G.Adj u z then w v * w u * w z else 0) +
              (if v = v ∧ z = u ∧ G.Adj v u ∧ G.Adj u u then w v * w u * w u else 0) +
              (if v = u ∧ z = v ∧ G.Adj v u ∧ G.Adj u u then w v * w u * w u else 0) +
              (if u = v ∧ z = u ∧ G.Adj v v ∧ G.Adj u v then w v * w u * w v else 0) +
              (if u = u ∧ z = v ∧ G.Adj v v ∧ G.Adj u v then w v * w u * w v else 0) =
              w v * w u * w z := by
            simp [huv, hvz, huz, hab_ne, hab_ne.symm]
          rw [hlhs, hrhs]; ring
        · by_cases h3 : v = a ∧ z = b
          · rcases h3 with ⟨rfl, rfl⟩
            simp [deleteEdge, huv, hvz, huz, huv.symm, huz.symm, hab_ne, hab_ne.symm]
            ring
          · by_cases h4 : v = b ∧ z = a
            · rcases h4 with ⟨rfl, rfl⟩
              simp [deleteEdge, huv, hvz, huz, huv.symm, huz.symm, hab_ne, hab_ne.symm]
              ring
            · by_cases h5 : u = a ∧ z = b
              · rcases h5 with ⟨rfl, rfl⟩
                simp [deleteEdge, huv, hvz, huz, hvz.symm, hab_ne, hab_ne.symm]
                ring
              · by_cases h6 : u = b ∧ z = a
                · rcases h6 with ⟨rfl, rfl⟩
                  simp [deleteEdge, huv, hvz, huz, hvz.symm, hab_ne, hab_ne.symm]
                  ring
                · have htri' : (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
                      (deleteEdge G a b).Adj u z :=
                    ⟨⟨huv, h1, h2⟩, ⟨hvz, h3, h4⟩, ⟨huz, h5, h6⟩⟩
                  have hn1 : ¬(u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z) := fun h => h1 ⟨h.1, h.2.1⟩
                  have hn2 : ¬(u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z) := fun h => h2 ⟨h.1, h.2.1⟩
                  have hn3 : ¬(v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u) := fun h => h3 ⟨h.1, h.2.1⟩
                  have hn4 : ¬(v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u) := fun h => h4 ⟨h.1, h.2.1⟩
                  have hn5 : ¬(u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v) := fun h => h5 ⟨h.1, h.2.1⟩
                  have hn6 : ¬(u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v) := fun h => h6 ⟨h.1, h.2.1⟩
                  simp [huv, hvz, huz, htri', hn1, hn2, hn3, hn4, hn5, hn6]
    · have hnot' : ¬((deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z) :=
        fun ⟨h1, h2, h3⟩ => htri ⟨h1.1, h2.1, h3.1⟩
      have hnone :
          ¬(u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z) ∧
          ¬(u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z) ∧
          ¬(v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u) ∧
          ¬(v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u) ∧
          ¬(u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v) ∧
          ¬(u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨rfl, rfl, haz, hbz⟩; exact htri ⟨hab, hbz, haz⟩
        · rintro ⟨rfl, rfl, haz, hbz⟩; exact htri ⟨hba, haz, hbz⟩
        · rintro ⟨rfl, rfl, hau, hbu⟩; exact htri ⟨hau.symm, hab, hbu.symm⟩
        · rintro ⟨rfl, rfl, hau, hbu⟩; exact htri ⟨hbu.symm, hba, hau.symm⟩
        · rintro ⟨rfl, rfl, hav, hbv⟩; exact htri ⟨hav, hbv.symm, hab⟩
        · rintro ⟨rfl, rfl, hav, hbv⟩; exact htri ⟨hbv, hav.symm, hba⟩
      simp [htri, hnot', hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2.1,
        hnone.2.2.2.2.1, hnone.2.2.2.2.2]
  have hsum :
      ∑ u : V, ((∑ v : V, ∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ v : V, ∑ z : V, if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z then w u * w v * w z else 0)) =
      6 * (w a * w b * ∑ z : V, if G.Adj a z ∧ G.Adj b z then w z else 0) := by
    have hinner : ∀ u : V,
        (∑ v : V, ∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ v : V, ∑ z : V, if (deleteEdge G a b).Adj u v ∧ (deleteEdge G a b).Adj v z ∧
          (deleteEdge G a b).Adj u z then w u * w v * w z else 0) =
        ∑ v : V, ∑ z : V,
          ((if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
           (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) +
           (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
           (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) +
           (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) +
           (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0)) := by
      intro u
      simp_rw [← Finset.sum_sub_distrib, hpt u]
    simp_rw [hinner, Finset.sum_add_distrib]
    set S := ∑ z : V, if G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0
    have hS : S = w a * w b * ∑ z : V, if G.Adj a z ∧ G.Adj b z then w z else 0 := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    have t1 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = a ∧ v = b ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) =
          if u = a then S else 0 := by
        intro u; by_cases hua : u = a
        · subst hua
          simp only [↓reduceIte, true_and]
          have h2 : ∀ v : V, (∑ z : V,
              if v = b ∧ G.Adj u z ∧ G.Adj b z then w u * w b * w z else 0) =
              if v = b then S else 0 := fun v => by by_cases hvb : v = b <;> simp [hvb, S]
          simp_rw [h2]; simp
        · simp [hua]
      simp_rw [h1]; simp
    have t2 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = b ∧ v = a ∧ G.Adj a z ∧ G.Adj b z then w a * w b * w z else 0) =
          if u = b then S else 0 := by
        intro u; by_cases hub : u = b
        · subst hub
          simp only [↓reduceIte, true_and]
          have h2 : ∀ v : V, (∑ z : V,
              if v = a ∧ G.Adj a z ∧ G.Adj u z then w a * w u * w z else 0) =
              if v = a then S else 0 := fun v => by by_cases hva : v = a <;> simp [hva, S]
          simp_rw [h2]; simp
        · simp [hub]
      simp_rw [h1]; simp
    have t3 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) = S := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : V, (∑ z : V,
          if v = a ∧ z = b ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) =
          if v = a then (if G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) else 0 := by
        intro v; by_cases hva : v = a
        · subst hva
          simp only [↓reduceIte, true_and]
          have h2 : ∀ z : V,
              (if z = b ∧ G.Adj v u ∧ G.Adj b u then w v * w b * w u else 0) =
              if z = b then (if G.Adj v u ∧ G.Adj b u then w v * w b * w u else 0) else 0 :=
            fun z => by by_cases hzb : z = b <;> simp [hzb]
          simp_rw [h2]; simp
        · simp [hva]
      simp_rw [h1]; simp
    have t4 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) = S := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : V, (∑ z : V,
          if v = b ∧ z = a ∧ G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) =
          if v = b then (if G.Adj a u ∧ G.Adj b u then w a * w b * w u else 0) else 0 := by
        intro v; by_cases hvb : v = b
        · subst hvb
          simp only [↓reduceIte, true_and]
          have h2 : ∀ z : V,
              (if z = a ∧ G.Adj a u ∧ G.Adj v u then w a * w v * w u else 0) =
              if z = a then (if G.Adj a u ∧ G.Adj v u then w a * w v * w u else 0) else 0 :=
            fun z => by by_cases hza : z = a <;> simp [hza]
          simp_rw [h2]; simp
        · simp [hvb]
      simp_rw [h1]; simp
    have t5 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = a ∧ z = b ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) =
          if u = a then S else 0 := by
        intro u; by_cases hua : u = a
        · subst hua
          simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∀ z : V,
              (if z = b ∧ G.Adj u v ∧ G.Adj b v then w u * w b * w v else 0) =
              if z = b then (if G.Adj u v ∧ G.Adj b v then w u * w b * w v else 0) else 0 :=
            fun z => by by_cases hzb : z = b <;> simp [hzb]
          simp_rw [h2]; simp
        · simp [hua]
      simp_rw [h1]; simp
    have t6 : ∑ u : V, ∑ v : V, ∑ z : V,
        (if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) = S := by
      have h1 : ∀ u : V, (∑ v : V, ∑ z : V,
          if u = b ∧ z = a ∧ G.Adj a v ∧ G.Adj b v then w a * w b * w v else 0) =
          if u = b then S else 0 := by
        intro u; by_cases hub : u = b
        · subst hub
          simp only [↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h2 : ∀ z : V,
              (if z = a ∧ G.Adj a v ∧ G.Adj u v then w a * w u * w v else 0) =
              if z = a then (if G.Adj a v ∧ G.Adj u v then w a * w u * w v else 0) else 0 :=
            fun z => by by_cases hza : z = a <;> simp [hza]
          simp_rw [h2]; simp
        · simp [hub]
      simp_rw [h1]; simp
    rw [t1, t2, t3, t4, t5, t6, hS]
    ring
  rw [hsum]
  ring
private lemma exists_peeled_aux {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (τ : ℝ) :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = n →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧
        (∀ u v, G'.Adj u v → τ ≤ commonWeight G' w u v) ∧
        triMass G w - τ * edgeMass G w ≤ triMass G' w - τ * edgeMass G' w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G instG hcard
    by_cases hex : ∃ a : V, ∃ b : V, G.Adj a b ∧ commonWeight G w a b < τ
    · obtain ⟨a, b, hab, hlt⟩ := hex
      let G₁ := deleteEdge G a b
      have hG₁_le : G₁ ≤ G := fun _ _ h => h.1
      have hsub : (Finset.univ.filter (fun p : V × V => G₁.Adj p.1 p.2)) ⊂
          (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩, ?_⟩
        intro heq
        have hmem : (a, b) ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2.2.1 ⟨rfl, rfl⟩
      have hcard_lt : (Finset.univ.filter (fun p : V × V => G₁.Adj p.1 p.2)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      obtain ⟨G', instG', hle', hcomm', hinv'⟩ := ih _ hcard_lt G₁ rfl
      have hedge_step : edgeMass G w - edgeMass G₁ w = w a * w b := edgeMass_deleteEdge G w hab
      have htri_step : triMass G w - triMass G₁ w = w a * w b * commonWeight G w a b :=
        triMass_deleteEdge G w hab
      have hinv_step : triMass G w - τ * edgeMass G w ≤ triMass G₁ w - τ * edgeMass G₁ w := by
        have hwab : 0 ≤ w a * w b := mul_nonneg (hw a) (hw b)
        have hmul : w a * w b * commonWeight G w a b ≤ w a * w b * τ :=
          mul_le_mul_of_nonneg_left hlt.le hwab
        have hτe : τ * (edgeMass G w - edgeMass G₁ w) = w a * w b * τ := by rw [hedge_step]; ring
        linarith
      exact ⟨G', instG', hle'.trans hG₁_le, hcomm', hinv_step.trans hinv'⟩
    · push Not at hex
      exact ⟨G, instG, le_rfl, fun u v huv => hex u v huv, le_rfl⟩
theorem exists_peeled_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G' ≤ G ∧
      (∀ u v, G'.Adj u v → τ ≤ commonWeight G' w u v) ∧
      triMass G w - τ * edgeMass G w ≤ triMass G' w ∧
      (∀ u, (∃ v, G'.Adj u v) →
        τ ≤ nbhdWeight G' w u ∧ τ * nbhdWeight G' w u ≤ nbhdTriSum G' w u) ∧
      (∀ C : ℝ, CrossMassBound G w C → CrossMassBound G' w C) := by
  obtain ⟨G', instG', hle, hcomm, hinv⟩ :=
    exists_peeled_aux w hw τ (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card G rfl
  refine ⟨G', instG', hle, hcomm, ?_, ?_, ?_⟩
  · have hem_nn : 0 ≤ edgeMass G' w := edgeMass_nonneg G' hw
    nlinarith
  · intro u ⟨v, huv⟩
    refine ⟨?_, ?_⟩
    · calc τ ≤ commonWeight G' w u v := hcomm u v huv
        _ ≤ nbhdWeight G' w u := by
            unfold commonWeight nbhdWeight
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases huz : G'.Adj u z <;> by_cases hvz : G'.Adj v z <;> simp [huz, hvz, hw z]
    · unfold nbhdWeight nbhdTriSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v' _ => ?_
      by_cases huv' : G'.Adj u v'
      · simp only [ite_eq_left huv']
        calc τ * w v' = w v' * τ := by ring
          _ ≤ w v' * commonWeight G' w u v' :=
              mul_le_mul_of_nonneg_left (hcomm u v' huv') (hw v')
      · simp [huv']
  · intro C hCB
    exact crossMassBound_of_dirEdgeInj G G' w hw id (fun a b hab => hle hab)
      (fun _ _ _ _ _ _ h1 h2 => ⟨h1, h2⟩) hCB
end Erdos620.AEKS

namespace Erdos620.AEKS
def IsProbVec {α : Type*} [Fintype α] (a : α → ℝ) : Prop :=
  (∀ y, 0 ≤ a y) ∧ ∑ y, a y = 1
noncomputable def tvDist {α : Type*} [Fintype α] (a b : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y, |a y - b y|
noncomputable def klDiv {α : Type*} [Fintype α] (a b : α → ℝ) : ℝ :=
  ∑ y, a y * Real.log (a y / b y)
noncomputable def weightedEntropy {α : Type*} [Fintype α] (w a : α → ℝ) : ℝ :=
  ∑ y, a y * Real.log (w y / a y)
private lemma isProbVec_le_one {α : Type*} [Fintype α] {a : α → ℝ}
    (ha : IsProbVec a) (y : α) : a y ≤ 1 := by
  rw [← ha.2]
  exact Finset.single_le_sum (fun x _ => ha.1 x) (Finset.mem_univ y)
private lemma isProbVec_exists_pos {α : Type*} [Fintype α] {a : α → ℝ}
    (ha : IsProbVec a) : ∃ y, 0 < a y := by
  by_contra h
  push Not at h
  have hzero : ∀ y, a y = 0 := fun y => le_antisymm (h y) (ha.1 y)
  have hsum : ∑ y, a y = 0 := Finset.sum_eq_zero fun y _ => hzero y
  linarith [ha.2]
theorem tvDist_nonneg {α : Type*} [Fintype α] (a b : α → ℝ) : 0 ≤ tvDist a b :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
theorem tvDist_comm {α : Type*} [Fintype α] (a b : α → ℝ) : tvDist a b = tvDist b a := by
  simp only [tvDist]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
theorem tvDist_triangle {α : Type*} [Fintype α] (a b c : α → ℝ) :
    tvDist a c ≤ tvDist a b + tvDist b c := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => abs_sub_le (a y) (b y) (c y)) (by positivity)
theorem tvDist_le_one {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) : tvDist a b ≤ 1 := by
  unfold tvDist
  have hsum : ∑ y, |a y - b y| ≤ 2 := by
    calc ∑ y, |a y - b y|
        ≤ ∑ y, (a y + b y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 : |a y - b y| ≤ |a y| + |b y| := abs_sub _ _
          rwa [abs_of_nonneg (ha.1 y), abs_of_nonneg (hb.1 y)] at h1
      _ = (∑ y, a y) + ∑ y, b y := Finset.sum_add_distrib
      _ = 2 := by rw [ha.2, hb.2]; norm_num
  linarith
theorem sum_min_eq_one_sub_tvDist {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) :
    (∑ y, min (a y) (b y)) = 1 - tvDist a b := by
  have hpt : ∀ y, min (a y) (b y) = (1 / 2 : ℝ) * (a y + b y - |a y - b y|) := fun y => by
    rcases le_total (a y) (b y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc ∑ y, min (a y) (b y)
      = ∑ y, (1 / 2 : ℝ) * (a y + b y - |a y - b y|) := Finset.sum_congr rfl fun y _ => hpt y
    _ = (1 / 2 : ℝ) * ∑ y, (a y + b y - |a y - b y|) := (Finset.mul_sum ..).symm
    _ = (1 / 2 : ℝ) * ((∑ y, a y) + (∑ y, b y) - ∑ y, |a y - b y|) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 1 - tvDist a b := by
        rw [ha.2, hb.2, tvDist]
        ring
theorem sum_max_eq_one_add_tvDist {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) :
    (∑ y, max (a y) (b y)) = 1 + tvDist a b := by
  have hpt : ∀ y, max (a y) (b y) = (1 / 2 : ℝ) * (a y + b y + |a y - b y|) := fun y => by
    rcases le_total (a y) (b y) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc ∑ y, max (a y) (b y)
      = ∑ y, (1 / 2 : ℝ) * (a y + b y + |a y - b y|) := Finset.sum_congr rfl fun y _ => hpt y
    _ = (1 / 2 : ℝ) * ∑ y, (a y + b y + |a y - b y|) := (Finset.mul_sum ..).symm
    _ = (1 / 2 : ℝ) * ((∑ y, a y) + (∑ y, b y) + ∑ y, |a y - b y|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = 1 + tvDist a b := by
        rw [ha.2, hb.2, tvDist]
        ring
theorem klDiv_nonneg {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (hab : ∀ y, 0 < a y → 0 < b y) :
    0 ≤ klDiv a b := by
  have hpt : ∀ y, a y - b y ≤ a y * Real.log (a y / b y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_sub]
      linarith [hb.1 y]
    · have hbpos : 0 < b y := hab y hpos
      have hlog : Real.log (b y / a y) ≤ b y / a y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hbpos hpos)
      have hneg : Real.log (b y / a y) = -Real.log (a y / b y) := by
        rw [Real.log_div hbpos.ne' hpos.ne', Real.log_div hpos.ne' hbpos.ne']
        ring
      have hmul : a y * Real.log (b y / a y) ≤ a y * (b y / a y - 1) :=
        mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : a y * (b y / a y - 1) = b y - a y := by
        field_simp
      rw [hneg] at hmul
      linarith
  have hsum : ∑ y, (a y - b y) ≤ klDiv a b := Finset.sum_le_sum fun y _ => hpt y
  rw [Finset.sum_sub_distrib, ha.2, hb.2, sub_self] at hsum
  exact hsum
theorem tvDist_le_sqrt_klDiv {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (hab : ∀ y, 0 < a y → 0 < b y) :
    tvDist a b ≤ Real.sqrt (klDiv a b) := by
  have hpt : ∀ y, 2 * a y - 2 * Real.sqrt (a y * b y) ≤ a y * Real.log (a y / b y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hbpos : 0 < b y := hab y hpos
      have hratio : 0 < b y / a y := div_pos hbpos hpos
      have hsqrt_pos : 0 < Real.sqrt (b y / a y) := Real.sqrt_pos.mpr hratio
      have hlog : Real.log (Real.sqrt (b y / a y)) ≤ Real.sqrt (b y / a y) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      have h2log : 2 * Real.log (Real.sqrt (b y / a y)) = -Real.log (a y / b y) := by
        rw [Real.log_sqrt hratio.le, Real.log_div hbpos.ne' hpos.ne',
          Real.log_div hpos.ne' hbpos.ne']
        ring
      have hmul :
          a y * (2 * Real.log (Real.sqrt (b y / a y))) ≤
            a y * (2 * (Real.sqrt (b y / a y) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      have hsqrt_mul : a y * Real.sqrt (b y / a y) = Real.sqrt (a y * b y) := by
        rw [Real.sqrt_div hbpos.le, ← mul_div_assoc]
        have ha_sq : a y = Real.sqrt (a y) * Real.sqrt (a y) := (Real.mul_self_sqrt hpos.le).symm
        have hsq_pos : Real.sqrt (a y) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        calc a y * Real.sqrt (b y) / Real.sqrt (a y)
            = (Real.sqrt (a y) * Real.sqrt (a y)) * Real.sqrt (b y) / Real.sqrt (a y) := by
                rw [← ha_sq]
          _ = Real.sqrt (a y) * Real.sqrt (b y) := by field_simp
          _ = Real.sqrt (a y * b y) := (Real.sqrt_mul hpos.le (b y)).symm
      rw [h2log] at hmul
      have hrhs : a y * (2 * (Real.sqrt (b y / a y) - 1)) =
          2 * Real.sqrt (a y * b y) - 2 * a y := by
        have : a y * (2 * (Real.sqrt (b y / a y) - 1)) =
            2 * (a y * Real.sqrt (b y / a y)) - 2 * a y := by ring
        rw [this, hsqrt_mul]
      linarith
  have hhell : ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 ≤ klDiv a b := by
    have hsum1 :
        ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) ≤ klDiv a b :=
      Finset.sum_le_sum fun y _ => hpt y
    have hsum2 :
        ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 =
          ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) := by
      have hexp : ∀ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 =
          a y + b y - 2 * Real.sqrt (a y * b y) := fun y => by
        rw [sub_sq, Real.sq_sqrt (ha.1 y), Real.sq_sqrt (hb.1 y),
          mul_assoc, ← Real.sqrt_mul (ha.1 y) (b y)]
        ring
      calc ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2
          = ∑ y, (a y + b y - 2 * Real.sqrt (a y * b y)) :=
              Finset.sum_congr rfl fun y _ => hexp y
        _ = (∑ y, a y) + (∑ y, b y) - 2 * ∑ y, Real.sqrt (a y * b y) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (∑ y, a y) - 2 * ∑ y, Real.sqrt (a y * b y) := by rw [ha.2, hb.2]; ring
        _ = ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hplus : ∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2 ≤ 4 := by
    have hpt_plus : ∀ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2 ≤ 2 * (a y + b y) := fun y => by
      have hsq : 0 ≤ (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (a y) ^ 2 = a y := Real.sq_sqrt (ha.1 y)
      have h2 : Real.sqrt (b y) ^ 2 = b y := Real.sq_sqrt (hb.1 y)
      nlinarith
    calc ∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2
        ≤ ∑ y, 2 * (a y + b y) := Finset.sum_le_sum fun y _ => hpt_plus y
      _ = 2 * ((∑ y, a y) + ∑ y, b y) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 := by rw [ha.2, hb.2]; norm_num
  have habs_eq : ∀ y, |a y - b y| =
      |Real.sqrt (a y) - Real.sqrt (b y)| * (Real.sqrt (a y) + Real.sqrt (b y)) := fun y => by
    have hdiff : a y - b y =
        (Real.sqrt (a y) - Real.sqrt (b y)) * (Real.sqrt (a y) + Real.sqrt (b y)) := by
      have hsq := sq_sub_sq (Real.sqrt (a y)) (Real.sqrt (b y))
      rw [Real.sq_sqrt (ha.1 y), Real.sq_sqrt (hb.1 y)] at hsq
      linarith
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs :
      (∑ y, |a y - b y|) ^ 2 ≤
        (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) *
          (∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2) := by
    have hrewrite :
        ∑ y, |a y - b y| =
          ∑ y, |Real.sqrt (a y) - Real.sqrt (b y)| * (Real.sqrt (a y) + Real.sqrt (b y)) :=
      Finset.sum_congr rfl fun y _ => habs_eq y
    rw [hrewrite]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y => |Real.sqrt (a y) - Real.sqrt (b y)|)
      (fun y => Real.sqrt (a y) + Real.sqrt (b y))
    simpa only [sq_abs] using h
  have hhell_nonneg : 0 ≤ ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (tvDist a b) ^ 2 ≤ klDiv a b := by
    have h4 : (∑ y, |a y - b y|) ^ 2 ≤ klDiv a b * 4 := by
      calc (∑ y, |a y - b y|) ^ 2
          ≤ (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) *
              (∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2) := hcs
        _ ≤ (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) * 4 :=
              mul_le_mul_of_nonneg_left hplus hhell_nonneg
        _ ≤ klDiv a b * 4 := mul_le_mul_of_nonneg_right hhell (by positivity)
    unfold tvDist
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le
theorem weightedEntropy_ge_neg_log {α : Type*} [Fintype α] {w a : α → ℝ} {x : ℝ}
    (ha : IsProbVec a) (_hw : ∀ y, 0 < w y) (hx : 0 < x) (hax : ∀ y, a y ≤ x * w y) :
    -Real.log x ≤ weightedEntropy w a := by
  have hpt : ∀ y, a y * (-Real.log x) ≤ a y * Real.log (w y / a y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hinv : x⁻¹ ≤ w y / a y := by
        rw [inv_eq_one_div, div_le_div_iff₀ hx hpos]
        linarith [hax y]
      have hlog : -Real.log x ≤ Real.log (w y / a y) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hx) hinv
      exact mul_le_mul_of_nonneg_left hlog hpos.le
  calc -Real.log x
      = (∑ y, a y) * (-Real.log x) := by rw [ha.2, one_mul]
    _ = ∑ y, a y * (-Real.log x) := Finset.sum_mul ..
    _ ≤ ∑ y, a y * Real.log (w y / a y) := Finset.sum_le_sum fun y _ => hpt y
    _ = weightedEntropy w a := rfl
private lemma sum_weightedEntropy_le_sub {α : Type*} {w a : α → ℝ} {S : Finset α} {M : ℝ}
    (ha_nonneg : ∀ y ∈ S, 0 ≤ a y) (hw : ∀ y ∈ S, 0 < w y)
    (hM : 0 < M) (hW : ∑ y ∈ S, w y ≤ M) :
    ∑ y ∈ S, a y * Real.log (w y / a y) ≤
      (∑ y ∈ S, a y) * Real.log M - (∑ y ∈ S, a y) * Real.log (∑ y ∈ S, a y) := by
  set p := ∑ y ∈ S, a y
  have hp_nonneg : 0 ≤ p := Finset.sum_nonneg ha_nonneg
  rcases hp_nonneg.eq_or_lt with hp0 | hp_pos
  · have hzero : ∀ y ∈ S, a y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha_nonneg).mp hp0.symm
    have hlhs : ∑ y ∈ S, a y * Real.log (w y / a y) = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hzero y hy, zero_mul]
    rw [hlhs, ← hp0]
    simp
  · have hpt : ∀ y ∈ S,
        a y * Real.log (w y / a y) - a y * (Real.log M - Real.log p) ≤
          (p / M) * w y - a y := fun y hy => by
      rcases (ha_nonneg y hy).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp only [zero_mul, sub_self, sub_zero]
        exact mul_nonneg (div_nonneg hp_pos.le hM.le) (hw y hy).le
      · have harg : 0 < (p * w y) / (M * a y) :=
          div_pos (mul_pos hp_pos (hw y hy)) (mul_pos hM hpos)
        have hlog : Real.log ((p * w y) / (M * a y)) ≤ (p * w y) / (M * a y) - 1 :=
          Real.log_le_sub_one_of_pos harg
        have hlog_eq :
            Real.log ((p * w y) / (M * a y)) =
              Real.log (w y / a y) - (Real.log M - Real.log p) := by
          rw [Real.log_div (mul_pos hp_pos (hw y hy)).ne' (mul_pos hM hpos).ne',
            Real.log_mul hp_pos.ne' (hw y hy).ne',
            Real.log_mul hM.ne' hpos.ne',
            Real.log_div (hw y hy).ne' hpos.ne']
          ring
        have hmul :
            a y * Real.log ((p * w y) / (M * a y)) ≤
              a y * ((p * w y) / (M * a y) - 1) :=
          mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : a y * ((p * w y) / (M * a y) - 1) = (p / M) * w y - a y := by
          field_simp
        rw [hlog_eq, mul_sub] at hmul
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hbound : (p / M) * (∑ y ∈ S, w y) ≤ p := by
      calc (p / M) * (∑ y ∈ S, w y)
          ≤ (p / M) * M := mul_le_mul_of_nonneg_left hW (div_nonneg hp_pos.le hM.le)
        _ = p := div_mul_cancel₀ p hM.ne'
    linarith
theorem weightedEntropy_le_log_weight {α : Type*} [Fintype α] {w a : α → ℝ} {D : Finset α}
    (ha : IsProbVec a) (hw : ∀ y, 0 < w y) (hsupp : ∀ y, 0 < a y → y ∈ D) :
    0 < ∑ y ∈ D, w y ∧ weightedEntropy w a ≤ Real.log (∑ y ∈ D, w y) := by
  obtain ⟨y₀, hy₀⟩ := isProbVec_exists_pos ha
  have hM : 0 < ∑ y ∈ D, w y :=
    lt_of_lt_of_le (hw y₀) (Finset.single_le_sum (fun y _ => (hw y).le) (hsupp y₀ hy₀))
  refine ⟨hM, ?_⟩
  have hzero_out : ∀ y, y ∉ D → a y = 0 := fun y hy => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exact (hy (hsupp y hpos)).elim
  have hsum_a : ∑ y ∈ D, a y = 1 := by
    rw [← ha.2]
    exact Finset.sum_subset (Finset.subset_univ D) fun y _ hy => hzero_out y hy
  have hent_eq : weightedEntropy w a = ∑ y ∈ D, a y * Real.log (w y / a y) := by
    unfold weightedEntropy
    symm
    exact Finset.sum_subset (Finset.subset_univ D) fun y _ hy => by
      rw [hzero_out y hy, zero_mul]
  rw [hent_eq]
  have h := sum_weightedEntropy_le_sub (S := D) (M := ∑ y ∈ D, w y)
    (fun y _ => ha.1 y) (fun y _ => hw y) hM le_rfl
  rw [hsum_a, one_mul, Real.log_one, mul_zero, sub_zero] at h
  exact h
private lemma binary_entropy_le_log_two {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    -(1 - δ) * Real.log (1 - δ) - δ * Real.log δ ≤ Real.log 2 := by
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases h0.eq_or_lt with rfl | hδ0
  · simp [hlog2_nonneg]
  rcases h1.eq_or_lt with rfl | hδ1
  · simp [hlog2_nonneg]
  have h1δ : 0 < 1 - δ := by linarith
  have hA : Real.log (1 / (2 * (1 - δ))) ≤ 1 / (2 * (1 - δ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hB : Real.log (1 / (2 * δ)) ≤ 1 / (2 * δ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hA_eq : Real.log (1 / (2 * (1 - δ))) = -Real.log 2 - Real.log (1 - δ) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1δ.ne']
    ring
  have hB_eq : Real.log (1 / (2 * δ)) = -Real.log 2 - Real.log δ := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hδ0.ne']
    ring
  have hAmul : (1 - δ) * (-Real.log 2 - Real.log (1 - δ)) ≤ 1 / 2 - (1 - δ) := by
    have := mul_le_mul_of_nonneg_left (hA_eq ▸ hA) h1δ.le
    have hrhs : (1 - δ) * (1 / (2 * (1 - δ)) - 1) = 1 / 2 - (1 - δ) := by
      field_simp
    linarith
  have hBmul : δ * (-Real.log 2 - Real.log δ) ≤ 1 / 2 - δ := by
    have := mul_le_mul_of_nonneg_left (hB_eq ▸ hB) hδ0.le
    have hrhs : δ * (1 / (2 * δ) - 1) = 1 / 2 - δ := by
      field_simp
    linarith
  linarith
theorem weightedEntropy_split_le {α : Type*} [Fintype α] [DecidableEq α]
    {w a : α → ℝ} {D : Finset α} {mD mAll : ℝ}
    (ha : IsProbVec a) (hw : ∀ y, 0 < w y)
    (hmD : 0 < mD) (hmAll : 0 < mAll)
    (hWD : ∑ y ∈ D, w y ≤ mD) (hWAll : ∑ y : α, w y ≤ mAll) :
    weightedEntropy w a ≤
      Real.log 2 + (1 - ∑ y ∈ Dᶜ, a y) * Real.log mD + (∑ y ∈ Dᶜ, a y) * Real.log mAll := by
  set δ := ∑ y ∈ Dᶜ, a y
  have hsplit_a : (∑ y ∈ D, a y) + δ = 1 := by
    rw [Finset.sum_add_sum_compl D a, ha.2]
  have hD_a : ∑ y ∈ D, a y = 1 - δ := by linarith
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun y _ => ha.1 y
  have hδ1 : δ ≤ 1 := by
    have : 0 ≤ ∑ y ∈ D, a y := Finset.sum_nonneg fun y _ => ha.1 y
    linarith
  have hW_compl : ∑ y ∈ Dᶜ, w y ≤ mAll :=
    (Finset.sum_le_univ_sum_of_nonneg fun y => (hw y).le).trans hWAll
  have h1 := sum_weightedEntropy_le_sub (S := D) (M := mD)
    (fun y _ => ha.1 y) (fun y _ => hw y) hmD hWD
  have h2 := sum_weightedEntropy_le_sub (S := Dᶜ) (M := mAll)
    (fun y _ => ha.1 y) (fun y _ => hw y) hmAll hW_compl
  have hbin := binary_entropy_le_log_two hδ0 hδ1
  have hsplit_ent :
      weightedEntropy w a =
        (∑ y ∈ D, a y * Real.log (w y / a y)) + ∑ y ∈ Dᶜ, a y * Real.log (w y / a y) := by
    unfold weightedEntropy
    exact (Finset.sum_add_sum_compl D (fun y => a y * Real.log (w y / a y))).symm
  rw [hD_a] at h1
  linarith
theorem isProbVec_mixture {α β : Type*} [Fintype α] [Fintype β]
    {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hm : ∀ y, m y = ∑ z, q z * p z y) :
    IsProbVec m := by
  refine ⟨fun y => ?_, ?_⟩
  · rw [hm y]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hq.1 z) ((hp z).1 y)
  · calc ∑ y, m y
        = ∑ y, ∑ z, q z * p z y := Finset.sum_congr rfl fun y _ => hm y
      _ = ∑ z, ∑ y, q z * p z y := Finset.sum_comm
      _ = ∑ z, q z * ∑ y, p z y := Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      _ = ∑ z, q z := Finset.sum_congr rfl fun z _ => by rw [(hp z).2, mul_one]
      _ = 1 := hq.2
theorem mixture_pos_of_pos {α β : Type*} [Fintype α] [Fintype β]
    {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hm : ∀ y, m y = ∑ z, q z * p z y)
    {z : β} {y : α} (hqz : 0 < q z) (hpzy : 0 < p z y) :
    0 < m y := by
  rw [hm y]
  exact lt_of_lt_of_le (mul_pos hqz hpzy)
    (Finset.single_le_sum (fun z' _ => mul_nonneg (hq.1 z') ((hp z').1 y)) (Finset.mem_univ z))
theorem weightedEntropy_mixture_sub {α β : Type*} [Fintype α] [Fintype β]
    {w : α → ℝ} {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hw : ∀ y, 0 < w y)
    (hm : ∀ y, m y = ∑ z, q z * p z y) :
    (∑ z, q z * klDiv (p z) m) = weightedEntropy w m - ∑ z, q z * weightedEntropy w (p z) := by
  have hpt : ∀ z y,
      q z * (p z y * Real.log (p z y / m y)) + q z * (p z y * Real.log (w y / p z y)) =
        q z * p z y * Real.log (w y / m y) := fun z y => by
    rcases (hq.1 z).eq_or_lt with hq0 | hqpos
    · rw [← hq0]; simp
    rcases ((hp z).1 y).eq_or_lt with hp0 | hppos
    · rw [← hp0]; simp
    have hmpos : 0 < m y := mixture_pos_of_pos hq hp hm hqpos hppos
    have hlog : Real.log (p z y / m y) + Real.log (w y / p z y) = Real.log (w y / m y) := by
      rw [← Real.log_mul (div_pos hppos hmpos).ne' (div_pos (hw y) hppos).ne']
      congr 1
      field_simp
    calc q z * (p z y * Real.log (p z y / m y)) + q z * (p z y * Real.log (w y / p z y))
        = q z * p z y * (Real.log (p z y / m y) + Real.log (w y / p z y)) := by ring
      _ = q z * p z y * Real.log (w y / m y) := by rw [hlog]
  have hadd :
      (∑ z, q z * klDiv (p z) m) + (∑ z, q z * weightedEntropy w (p z)) =
        weightedEntropy w m := by
    calc (∑ z, q z * klDiv (p z) m) + (∑ z, q z * weightedEntropy w (p z))
        = ∑ z, (q z * klDiv (p z) m + q z * weightedEntropy w (p z)) :=
            Finset.sum_add_distrib.symm
      _ = ∑ z, ∑ y,
            (q z * (p z y * Real.log (p z y / m y)) +
              q z * (p z y * Real.log (w y / p z y))) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold klDiv weightedEntropy
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ z, ∑ y, q z * p z y * Real.log (w y / m y) :=
            Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => hpt z y
      _ = ∑ y, ∑ z, q z * p z y * Real.log (w y / m y) := Finset.sum_comm
      _ = ∑ y, (∑ z, q z * p z y) * Real.log (w y / m y) :=
            Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
      _ = weightedEntropy w m := by
            unfold weightedEntropy
            exact Finset.sum_congr rfl fun y _ => by rw [← hm y]
  linarith
private def stepUpdate {I J : Type*} {K : ℕ}
    (acc : I → J → Fin K → Bool) (y : J) (k : Fin K) (g : I → J) : I → J :=
  fun i => if acc i y k then y else g i
private noncomputable def rejLaw {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : ℕ}
    (p : I → J → ℝ) (Δ : Fin K → ℝ) (acc : I → J → Fin K → Bool) : ℕ → (I → J) → ℝ
  | 0, f => ∏ i, p i (f i)
  | T + 1, f =>
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J, if stepUpdate acc y k g = f then rejLaw p Δ acc T g else 0
private lemma sum_rejLaw_succ_mul {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : ℕ}
    (p : I → J → ℝ) (Δ : Fin K → ℝ) (acc : I → J → Fin K → Bool)
    (T : ℕ) (φ : (I → J) → ℝ) :
    ∑ f : I → J, rejLaw p Δ acc (T + 1) f * φ f =
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J, rejLaw p Δ acc T g * φ (stepUpdate acc y k g) := by
  calc ∑ f : I → J, rejLaw p Δ acc (T + 1) f * φ f
      = ∑ f : I → J, ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [rejLaw, Finset.sum_mul, mul_assoc]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
    _ = ∑ y : J, ∑ f : I → J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_comm
    _ = ∑ y : J, ∑ k : Fin K, ∑ f : I → J, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ f : I → J, ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J, ∑ f : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J, rejLaw p Δ acc T g * φ (stepUpdate acc y k g) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          simp
private lemma rejLaw_isProbVec {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    (acc : I → J → Fin K → Bool) (T : ℕ) :
    IsProbVec (rejLaw p Δ acc T) := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  induction T with
  | zero =>
    refine ⟨fun f => Finset.prod_nonneg fun i _ => (hp i).1 (f i), ?_⟩
    change ∑ f : I → J, ∏ i : I, p i (f i) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hp i).2
  | succ T ih =>
    refine ⟨fun f => ?_, ?_⟩
    · refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (div_nonneg (hΔ_nonneg k) hm.le)
          (Finset.sum_nonneg fun g _ => ?_)
      split_ifs
      · exact ih.1 g
      · exact le_rfl
    · have h := sum_rejLaw_succ_mul p Δ acc T (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [h]
      simp only [ih.2, mul_one]
      have hinner : ∑ k : Fin K, Δ k / (Fintype.card J : ℝ) = 1 / (Fintype.card J : ℝ) := by
        rw [← Finset.sum_div, hΔ_sum]
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
private lemma rejLaw_marginal {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hacc : ∀ i y, (∑ k : Fin K, if acc i y k then Δ k else 0) = p i y)
    (T : ℕ) (i : I) (z : J) :
    (∑ f : I → J, if f i = z then rejLaw p Δ acc T f else 0) = p i z := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  induction T with
  | zero =>
    have hrewrite :
        ∀ f : I → J,
          (if f i = z then rejLaw p Δ acc 0 f else 0) =
            ∏ j : I, (if j = i then (if f j = z then p j (f j) else 0) else p j (f j)) := by
      intro f
      by_cases hfz : f i = z
      · rw [ite_eq_left hfz]
        change ∏ j, p j (f j) = _
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [hfz]
        · simp [hji]
      · rw [ite_eq_right hfz]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfz])
    calc ∑ f : I → J, (if f i = z then rejLaw p Δ acc 0 f else 0)
        = ∑ f : I → J,
            ∏ j : I, (if j = i then (if f j = z then p j (f j) else 0) else p j (f j)) :=
            Finset.sum_congr rfl fun f _ => hrewrite f
      _ = ∏ j : I, ∑ y : J,
            (if j = i then (if y = z then p j y else 0) else p j y) :=
            (Fintype.prod_sum (fun j y =>
              if j = i then (if y = z then p j y else 0) else p j y)).symm
      _ = ∏ j : I, (if j = i then p i z else 1) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, (hp j).2]
      _ = p i z := by simp
  | succ T ih =>
    have hprob := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T
    have hstep := sum_rejLaw_succ_mul p Δ acc T (fun f => if f i = z then (1 : ℝ) else 0)
    have hlhs :
        (∑ f : I → J, if f i = z then rejLaw p Δ acc (T + 1) f else 0) =
          ∑ f : I → J, rejLaw p Δ acc (T + 1) f * (if f i = z then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hlhs, hstep]
    have hinner : ∀ (y : J) (k : Fin K),
        (∑ g : I → J,
          rejLaw p Δ acc T g * (if stepUpdate acc y k g i = z then (1 : ℝ) else 0)) =
        (if acc i y k then (if y = z then (1 : ℝ) else 0) else p i z) := fun y k => by
      unfold stepUpdate
      cases hacc_val : acc i y k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc ∑ g : I → J, rejLaw p Δ acc T g * (if g i = z then (1 : ℝ) else 0)
            = ∑ g : I → J, if g i = z then rejLaw p Δ acc T g else 0 :=
                Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
          _ = p i z := ih
      · simp only [↓reduceIte]
        rw [← Finset.sum_mul, hprob.2, one_mul]
    have hsum_eq :
        (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            rejLaw p Δ acc T g * (if stepUpdate acc y k g i = z then (1 : ℝ) else 0)) =
        (∑ y : J, ∑ k : Fin K,
          ((if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0) +
            (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z))) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hinner y k]
      cases acc i y k <;> split_ifs <;> ring
    rw [hsum_eq]
    have hsplit :
        (∑ y : J, ∑ k : Fin K,
          ((if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0) +
            (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z))) =
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) +
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_add_distrib
    rw [hsplit]
    have hpart1 :
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) =
          p i z / (Fintype.card J : ℝ) := by
      have hswap : ∀ y : J,
          (∑ k : Fin K,
            (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) =
          (if y = z then (∑ k : Fin K, if acc i y k then Δ k else 0) / (Fintype.card J : ℝ)
            else 0) := fun y => by
        by_cases hyz : y = z
        · subst hyz
          simp only [↓reduceIte, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        · simp [hyz]
      simp only [hswap, hacc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpart2 :
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) =
          ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) * p i z := by
      have hcomp : ∀ y : J,
          (∑ k : Fin K, if acc i y k then (0 : ℝ) else Δ k) = 1 - p i y := fun y => by
        have htot :
            (∑ k : Fin K, if acc i y k then Δ k else 0) +
              (∑ k : Fin K, if acc i y k then 0 else Δ k) = ∑ k : Fin K, Δ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [hacc i y, hΔ_sum] at htot
        linarith
      have hrow : ∀ y : J,
          (∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) =
            (1 - p i y) / (Fintype.card J : ℝ) * p i z := fun y => by
        have hfact : ∀ k : Fin K,
            (if acc i y k then (0 : ℝ) else Δ k / (Fintype.card J : ℝ) * p i z) =
              (if acc i y k then (0 : ℝ) else Δ k) * (p i z / (Fintype.card J : ℝ)) := fun k => by
          split_ifs <;> ring
        calc ∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)
            = ∑ k : Fin K, (if acc i y k then (0 : ℝ) else Δ k) *
                (p i z / (Fintype.card J : ℝ)) := Finset.sum_congr rfl fun k _ => hfact k
          _ = (∑ k : Fin K, if acc i y k then (0 : ℝ) else Δ k) *
                (p i z / (Fintype.card J : ℝ)) := (Finset.sum_mul ..).symm
          _ = (1 - p i y) / (Fintype.card J : ℝ) * p i z := by rw [hcomp y]; ring
      calc ∑ y : J, ∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)
          = ∑ y : J, (1 - p i y) / (Fintype.card J : ℝ) * p i z :=
              Finset.sum_congr rfl fun y _ => hrow y
        _ = (∑ y : J, (1 - p i y)) / (Fintype.card J : ℝ) * p i z := by
              rw [← Finset.sum_mul, Finset.sum_div]
        _ = ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) * p i z := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_one, (hp i).2]
    rw [hpart1, hpart2]
    field_simp
    ring
private lemma rejLaw_disagree_step {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hboth : ∀ i i' y, (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) =
      min (p i y) (p i' y))
    (heither : ∀ i i' y, (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) =
      max (p i y) (p i' y))
    (T : ℕ) (i i' : I) :
    (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0) ≤
      2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
        (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) *
          (∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0) := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprob := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T
  set D := ∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0
  have hstep := sum_rejLaw_succ_mul p Δ acc T (fun f => if f i ≠ f i' then (1 : ℝ) else 0)
  have hlhs :
      (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0) =
        ∑ f : I → J, rejLaw p Δ acc (T + 1) f * (if f i ≠ f i' then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
  rw [hlhs, hstep]
  have hinner : ∀ (y : J) (k : Fin K),
      (∑ g : I → J,
        rejLaw p Δ acc T g * (if stepUpdate acc y k g i ≠ stepUpdate acc y k g i' then (1 : ℝ)
          else 0)) ≤
      (if acc i y k && acc i' y k then (0 : ℝ)
        else if acc i y k || acc i' y k then 1 else D) := fun y k => by
    unfold stepUpdate
    cases ha1 : acc i y k <;> cases ha2 : acc i' y k
    · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have : (∑ g : I → J, rejLaw p Δ acc T g * (if g i ≠ g i' then (1 : ℝ) else 0)) = D :=
        Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
      exact le_of_eq this
    · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      calc ∑ g : I → J, rejLaw p Δ acc T g * (if g i ≠ y then (1 : ℝ) else 0)
          ≤ ∑ g : I → J, rejLaw p Δ acc T g * 1 := by
              refine Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hprob.1 g)
        _ = 1 := by simp [hprob.2]
    · simp only [Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      calc ∑ g : I → J, rejLaw p Δ acc T g * (if y ≠ g i' then (1 : ℝ) else 0)
          ≤ ∑ g : I → J, rejLaw p Δ acc T g * 1 := by
              refine Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hprob.1 g)
        _ = 1 := by simp [hprob.2]
    · simp
  have hle :
      (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J,
          rejLaw p Δ acc T g * (if stepUpdate acc y k g i ≠ stepUpdate acc y k g i' then (1 : ℝ)
            else 0)) ≤
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        (if acc i y k && acc i' y k then (0 : ℝ)
          else if acc i y k || acc i' y k then 1 else D) :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hinner y k) (div_nonneg (hΔ_nonneg k) hm.le)
  have hrhs_eq :
      (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        (if acc i y k && acc i' y k then (0 : ℝ)
          else if acc i y k || acc i' y k then 1 else D)) =
      2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
        (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) * D := by
    have hrow : ∀ y : J,
        (∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          (if acc i y k && acc i' y k then (0 : ℝ)
            else if acc i y k || acc i' y k then 1 else D)) =
        (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ) +
          ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D := fun y => by
      have hpt : ∀ k : Fin K,
          (Δ k / (Fintype.card J : ℝ)) *
            (if acc i y k && acc i' y k then (0 : ℝ)
              else if acc i y k || acc i' y k then 1 else D) =
          ((if acc i y k || acc i' y k then Δ k else 0) -
            (if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ) +
          ((Δ k - (if acc i y k || acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ)) * D :=
        fun k => by
          cases acc i y k <;> cases acc i' y k <;> simp
      calc ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
              (if acc i y k && acc i' y k then (0 : ℝ)
                else if acc i y k || acc i' y k then 1 else D)
          = (∑ k : Fin K, ((if acc i y k || acc i' y k then Δ k else 0) -
              (if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ)) +
            (∑ k : Fin K, ((Δ k - (if acc i y k || acc i' y k then Δ k else 0)) /
              (Fintype.card J : ℝ)) * D) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => hpt k
        _ = ((∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) -
              (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ) +
            (((∑ k : Fin K, Δ k) -
              (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0)) /
                (Fintype.card J : ℝ)) * D := by
              rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
                Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ) +
            ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D := by
              rw [heither i i' y, hboth i i' y, hΔ_sum]
    calc ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
            (if acc i y k && acc i' y k then (0 : ℝ)
              else if acc i y k || acc i' y k then 1 else D)
        = (∑ y : J, (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ)) +
          (∑ y : J, ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => hrow y
      _ = ((∑ y : J, max (p i y) (p i' y)) - (∑ y : J, min (p i y) (p i' y))) /
            (Fintype.card J : ℝ) +
          (((∑ _y : J, (1 : ℝ)) - (∑ y : J, max (p i y) (p i' y))) / (Fintype.card J : ℝ)) * D := by
            rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
              Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = 2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
          (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) * D := by
            rw [sum_max_eq_one_add_tvDist (hp i) (hp i'),
              sum_min_eq_one_sub_tvDist (hp i) (hp i'),
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            field_simp
            ring
  exact hle.trans_eq hrhs_eq
private lemma rejLaw_disagree_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hboth : ∀ i i' y, (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) =
      min (p i y) (p i' y))
    (heither : ∀ i i' y, (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) =
      max (p i y) (p i' y))
    (T : ℕ) (i i' : I) :
    (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc T f else 0) ≤
      2 * tvDist (p i) (p i') / (1 + tvDist (p i) (p i')) +
        (1 - 1 / (Fintype.card J : ℝ)) ^ T := by
  set m : ℝ := (Fintype.card J : ℝ)
  set d : ℝ := tvDist (p i) (p i')
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm0 : 0 < m := by linarith
  have hd0 : 0 ≤ d := tvDist_nonneg (p i) (p i')
  have hd1 : d ≤ 1 := tvDist_le_one (hp i) (hp i')
  have h1d : 0 < 1 + d := by linarith
  have hr_nonneg : 0 ≤ 1 - (1 + d) / m := by
    have hsum_nonneg :
        0 ≤ ∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k) :=
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ => by
        split_ifs
        · exact le_rfl
        · exact hΔ_nonneg k
    have hsum_eq :
        (∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)) =
          m - (1 + d) := by
      have hrow : ∀ y : J,
          (∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)) =
            1 - max (p i y) (p i' y) := fun y => by
        have htot :
            (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) +
              (∑ k : Fin K, if acc i y k || acc i' y k then 0 else Δ k) = ∑ k : Fin K, Δ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [heither i i' y, hΔ_sum] at htot
        linarith
      calc ∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)
          = ∑ y : J, (1 - max (p i y) (p i' y)) := Finset.sum_congr rfl fun y _ => hrow y
        _ = m - (1 + d) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              sum_max_eq_one_add_tvDist (hp i) (hp i')]
    rw [hsum_eq] at hsum_nonneg
    rw [sub_nonneg, div_le_one hm0]
    linarith
  have hr_le : 1 - (1 + d) / m ≤ 1 - 1 / m := by
    have : 1 / m ≤ (1 + d) / m := div_le_div_of_nonneg_right (by linarith) hm0.le
    linarith
  have hbase_nonneg : 0 ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one hm0]
    exact hm1
  induction T with
  | zero =>
    have hprob0 := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc 0
    have hle1 : (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc 0 f else 0) ≤ 1 := by
      calc ∑ f : I → J, (if f i ≠ f i' then rejLaw p Δ acc 0 f else 0)
          ≤ ∑ f : I → J, rejLaw p Δ acc 0 f := by
              refine Finset.sum_le_sum fun f _ => ?_
              split_ifs
              · exact le_rfl
              · exact hprob0.1 f
        _ = 1 := hprob0.2
    have hfrac : 0 ≤ 2 * d / (1 + d) := by positivity
    rw [pow_zero]
    linarith
  | succ T ih =>
    have hstep := rejLaw_disagree_step hp hΔ_nonneg hΔ_sum hboth heither T i i'
    have hfix :
        2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d)) = 2 * d / (1 + d) := by
      field_simp
      ring
    calc (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0)
        ≤ 2 * d / m + (1 - (1 + d) / m) *
            (∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0) := hstep
      _ ≤ 2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d) + (1 - 1 / m) ^ T) := by
            linarith [mul_le_mul_of_nonneg_left ih hr_nonneg]
      _ = (2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d))) +
            (1 - (1 + d) / m) * (1 - 1 / m) ^ T := by ring
      _ = 2 * d / (1 + d) + (1 - (1 + d) / m) * (1 - 1 / m) ^ T := by rw [hfix]
      _ ≤ 2 * d / (1 + d) + (1 - 1 / m) * (1 - 1 / m) ^ T := by
            linarith [mul_le_mul_of_nonneg_right hr_le (pow_nonneg hbase_nonneg T)]
      _ = 2 * d / (1 + d) + (1 - 1 / m) ^ (T + 1) := by rw [pow_succ']
private lemma sum_fin_telescope {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ K),
      (∑ k : Fin K, if k.val < n then f k.succ - f k.castSucc else 0) =
        f ⟨n, Nat.lt_succ_of_le hn⟩ - f 0
  | 0, _ => by simp
  | n + 1, hn => by
    have hsplit : ∀ k : Fin K,
        (if k.val < n + 1 then f k.succ - f k.castSucc else 0) =
          (if k.val < n then f k.succ - f k.castSucc else 0) +
            (if k = ⟨n, Nat.lt_of_succ_le hn⟩ then f k.succ - f k.castSucc else 0) := fun k => by
      by_cases hlt : k.val < n
      · have hne : k ≠ ⟨n, Nat.lt_of_succ_le hn⟩ := fun h => by
          have := congrArg Fin.val h
          simp only at this
          omega
        rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right hne, add_zero]
      · by_cases heq : k = ⟨n, Nat.lt_of_succ_le hn⟩
        · subst heq
          simp
        · have hne : k.val ≠ n := fun h => heq (Fin.ext h)
          rw [ite_eq_right (by omega), ite_eq_right hlt, ite_eq_right heq, add_zero]
    calc ∑ k : Fin K, (if k.val < n + 1 then f k.succ - f k.castSucc else 0)
        = (∑ k : Fin K, if k.val < n then f k.succ - f k.castSucc else 0) +
          (∑ k : Fin K, if k = ⟨n, Nat.lt_of_succ_le hn⟩ then f k.succ - f k.castSucc else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => hsplit k
      _ = (f ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ - f 0) +
          (f ⟨n + 1, Nat.lt_succ_of_le hn⟩ - f ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩) := by
            rw [sum_fin_telescope f n (Nat.le_of_succ_le hn), Finset.sum_ite_eq']
            simp [Fin.succ, Fin.castSucc]
      _ = f ⟨n + 1, Nat.lt_succ_of_le hn⟩ - f 0 := by ring
theorem exists_shared_rejection_law
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (p : I → J → ℝ) (hp : ∀ i, IsProbVec (p i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν : (I → J) → ℝ, IsProbVec ν ∧
      (∀ i y, (∑ f : I → J, if f i = y then ν f else 0) = p i y) ∧
      (∀ i i', (∑ f : I → J, if f i ≠ f i' then ν f else 0) ≤ 2 * tvDist (p i) (p i') + ε) := by
  classical
  let S : Finset ℝ := insert 0 (insert 1 (Finset.univ.image fun z : I × J => p z.1 z.2))
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hpS : ∀ i y, p i y ∈ S := fun i y =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i, y), Finset.mem_univ _, rfl⟩))
  have hS_bounds : ∀ x ∈ S, (0 : ℝ) ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨⟨i, y⟩, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hp i).1 y, isProbVec_le_one (hp i) y⟩
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0S
      · exact h1S
    have h2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by norm_num
    linarith [Finset.card_le_card hsub]
  let K : ℕ := S.card - 1
  have hK1 : S.card = K + 1 := by omega
  let e : Fin (K + 1) ↪o ℝ := S.orderEmbOfFin hK1
  have he_mem : ∀ r : Fin (K + 1), e r ∈ S := fun r => Finset.orderEmbOfFin_mem S hK1 r
  have he_surj : ∀ x ∈ S, ∃ r : Fin (K + 1), e r = x := fun x hx => by
    have hrange : Set.range e = (S : Set ℝ) := Finset.range_orderEmbOfFin S hK1
    have : x ∈ Set.range e := hrange.symm ▸ hx
    exact this
  have he0 : e 0 = 0 := by
    obtain ⟨r0, hr0⟩ := he_surj 0 h0S
    have hle1 : e 0 ≤ e r0 := e.monotone (Fin.zero_le r0)
    have hle2 : 0 ≤ e 0 := (hS_bounds _ (he_mem 0)).1
    linarith
  let Δ : Fin K → ℝ := fun k => e k.succ - e k.castSucc
  have hΔ_nonneg : ∀ k : Fin K, 0 ≤ Δ k := fun k =>
    sub_nonneg.mpr (e.monotone (Fin.castSucc_le_succ k))
  have hΔ_hit_mem : ∀ x ∈ S, (∑ k : Fin K, if e k.succ ≤ x then Δ k else 0) = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := he_surj x hx
    have hiff : ∀ k : Fin K, (e k.succ ≤ e r) ↔ k.val < r.val := fun k => by
      rw [e.le_iff_le]
      simp [Fin.le_def, Fin.succ]
    calc ∑ k : Fin K, (if e k.succ ≤ e r then Δ k else 0)
        = ∑ k : Fin K, (if k.val < r.val then e k.succ - e k.castSucc else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k, Δ]
      _ = e ⟨r.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ r.isLt)⟩ - e 0 :=
            sum_fin_telescope (fun j => e j) r.val (Nat.le_of_lt_succ r.isLt)
      _ = e r := by rw [he0, sub_zero]
  have hΔ_sum : ∑ k : Fin K, Δ k = 1 := by
    have h1 := hΔ_hit_mem 1 h1S
    have hall : ∀ k : Fin K, e k.succ ≤ 1 := fun k => (hS_bounds _ (he_mem k.succ)).2
    simpa only [hall, ↓reduceIte] using h1
  let acc : I → J → Fin K → Bool := fun i y k => decide (e k.succ ≤ p i y)
  have hacc_marg : ∀ i y, (∑ k : Fin K, if acc i y k then Δ k else 0) = p i y := fun i y => by
    simpa [acc] using hΔ_hit_mem (p i y) (hpS i y)
  have hacc_both : ∀ i i' y,
      (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) = min (p i y) (p i' y) := by
    intro i i' y
    have hmem : min (p i y) (p i' y) ∈ S := by
      rcases min_choice (p i y) (p i' y) with h | h <;> rw [h]
      · exact hpS i y
      · exact hpS i' y
    have hiff : ∀ k : Fin K,
        ((acc i y k && acc i' y k) = true) ↔ e k.succ ≤ min (p i y) (p i' y) := fun k => by
      simp [acc]
    calc ∑ k : Fin K, (if acc i y k && acc i' y k then Δ k else 0)
        = ∑ k : Fin K, (if e k.succ ≤ min (p i y) (p i' y) then Δ k else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k]
      _ = min (p i y) (p i' y) := hΔ_hit_mem _ hmem
  have hacc_either : ∀ i i' y,
      (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) = max (p i y) (p i' y) := by
    intro i i' y
    have hmem : max (p i y) (p i' y) ∈ S := by
      rcases max_choice (p i y) (p i' y) with h | h <;> rw [h]
      · exact hpS i y
      · exact hpS i' y
    have hiff : ∀ k : Fin K,
        ((acc i y k || acc i' y k) = true) ↔ e k.succ ≤ max (p i y) (p i' y) := fun k => by
      simp [acc]
    calc ∑ k : Fin K, (if acc i y k || acc i' y k then Δ k else 0)
        = ∑ k : Fin K, (if e k.succ ≤ max (p i y) (p i' y) then Δ k else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k]
      _ = max (p i y) (p i' y) := hΔ_hit_mem _ hmem
  have hm0 : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt1 : 1 - 1 / (Fintype.card J : ℝ) < 1 := by
    have : 0 < 1 / (Fintype.card J : ℝ) := div_pos zero_lt_one hm0
    linarith
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one hε hlt1
  refine ⟨rejLaw p Δ acc T, rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T,
    fun i y => rejLaw_marginal hp hΔ_nonneg hΔ_sum hacc_marg T i y, fun i i' => ?_⟩
  have hdis := rejLaw_disagree_le hp hΔ_nonneg hΔ_sum hacc_both hacc_either T i i'
  have hd0 : 0 ≤ tvDist (p i) (p i') := tvDist_nonneg (p i) (p i')
  have hfrac : 2 * tvDist (p i) (p i') / (1 + tvDist (p i) (p i')) ≤ 2 * tvDist (p i) (p i') := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith
end Erdos620.AEKS

namespace Erdos620.AEKS
def E_const (C : ℝ) : ℝ := 42 * C ^ 2 + 2 * C
def A_const (C : ℝ) : ℝ := 10 + E_const C
noncomputable def B_const (C : ℝ) : ℝ := 2 * Real.sqrt (A_const C + 1)
noncomputable def P_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) : ℝ :=
  if G.Adj u v ∧ G.Adj u y ∧ G.Adj v y then w y / commonWeight G w u v else 0
noncomputable def Q_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) : ℝ :=
  if G.Adj u v then (if v = y then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u v y else 0
noncomputable def K_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u : V) : ℕ → V → V → ℝ
  | 0, v, y => P_step G w u v y
  | j + 1, v, y => ∑ z : V, Q_step G w u v z * K_walk G w u j z y
noncomputable def avgWalkEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (j : ℕ) : ℝ :=
  (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
    if G.Adj u v then w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v) else 0
noncomputable def avgTriTV {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (j : ℕ) : ℝ :=
  (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
    if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
      w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
    else 0
private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
    _ = 1 := Real.log_exp 1
private lemma three_le_log_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : 3 ≤ Real.log x := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he3 : Real.exp 3 < 32 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    norm_num at hlt
    linarith
  have hx_ge : Real.exp 3 ≤ x := le_trans he3.le hx
  calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 3) hx_ge
private lemma log_le_div_eight_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : Real.log x ≤ x / 8 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h32_lt : (32 : ℝ) < Real.exp 4 := by
    have hpow : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (5 / 2 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at hlt
    linarith
  have hlog32 : Real.log 32 ≤ 4 := by
    calc Real.log 32 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h32_lt.le
      _ = 4 := Real.log_exp 4
  have hdiv : Real.log (x / 32) ≤ x / 32 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hsplit : Real.log x = Real.log 32 + Real.log (x / 32) := by
    have hxpos : (0 : ℝ) < x := by linarith
    rw [Real.log_div hxpos.ne' (by norm_num)]
    ring
  linarith
private lemma exp_neg_le_inv_pow_seven {x : ℝ} (hx : 32 ≤ x) :
    Real.exp (-x) ≤ (x ^ (7 : ℕ))⁻¹ := by
  have hxpos : 0 < x := by linarith
  have h7log : 7 * Real.log x ≤ x := by
    have := log_le_div_eight_of_ge_32 hx
    linarith
  have hpow_le : x ^ (7 : ℕ) ≤ Real.exp x := by
    have hpow_eq : x ^ (7 : ℕ) = Real.exp (7 * Real.log x) := by
      rw [show (7 : ℝ) * Real.log x = ((7 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log hxpos]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr h7log
  rw [Real.exp_neg]
  exact inv_anti₀ (pow_pos hxpos 7) hpow_le
private lemma one_add_exp_sq_mul_pow_six_le {x : ℝ} (hx : 32 ≤ x) :
    1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) ≤ Real.exp (4 * x) := by
  have hxpos : 0 < x := by linarith
  have h6log : 6 * Real.log x ≤ x := by
    have := log_le_div_eight_of_ge_32 hx
    linarith
  have hx6 : x ^ (6 : ℕ) ≤ Real.exp x := by
    have hpow_eq : x ^ (6 : ℕ) = Real.exp (6 * Real.log x) := by
      rw [show (6 : ℝ) * Real.log x = ((6 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log hxpos]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr h6log
  have hexp2 : (Real.exp x) ^ (2 : ℕ) = Real.exp (2 * x) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hprod : (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) ≤ Real.exp (3 * x) := by
    calc (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)
        ≤ (Real.exp x) ^ (2 : ℕ) * Real.exp x :=
          mul_le_mul_of_nonneg_left hx6 (sq_nonneg _)
      _ = Real.exp (2 * x) * Real.exp x := by rw [hexp2]
      _ = Real.exp (3 * x) := by rw [← Real.exp_add]; ring_nf
  have h1le : (1 : ℝ) ≤ Real.exp (3 * x) := Real.one_le_exp (by linarith)
  have h2le : (2 : ℝ) ≤ Real.exp x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  calc 1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)
      ≤ Real.exp (3 * x) + Real.exp (3 * x) := by linarith
    _ = 2 * Real.exp (3 * x) := by ring
    _ ≤ Real.exp x * Real.exp (3 * x) :=
        mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
    _ = Real.exp (4 * x) := by rw [← Real.exp_add]; ring_nf
private lemma commonWeight_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v) (u v : V) :
    0 ≤ commonWeight G w u v := by
  unfold commonWeight
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact (hw z).le
  · exact le_rfl
private lemma commonWeight_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v : V) :
    commonWeight G w u v = commonWeight G w v u := by
  unfold commonWeight
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz]
private lemma commonWeight_le_nbhdWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v) (u v : V) :
    commonWeight G w u v ≤ nbhdWeight G w u := by
  unfold commonWeight nbhdWeight
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huz, hvz, (hw z).le]
theorem triMass_pos_of_edge_and_commonWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    0 < triMass G w := by
  obtain ⟨u₀, v₀, huv₀⟩ := hEdge
  have hsum_eq :
      ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) =
        6 * triMass G w := by
    have h := sum_edge_commonWeight_eq G w
    linarith
  have hterm_nn : ∀ u v : V,
      0 ≤ (if G.Adj u v then w u * w v * commonWeight G w u v else 0) := fun u v => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
    · exact le_rfl
  have hterm_pos :
      0 < (if G.Adj u₀ v₀ then w u₀ * w v₀ * commonWeight G w u₀ v₀ else 0) := by
    rw [ite_eq_left huv₀]
    have hc : 0 < commonWeight G w u₀ v₀ := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u₀ v₀ huv₀)
    exact mul_pos (mul_pos (hw u₀) (hw v₀)) hc
  have hinner :
      (if G.Adj u₀ v₀ then w u₀ * w v₀ * commonWeight G w u₀ v₀ else 0) ≤
        ∑ v : V, (if G.Adj u₀ v then w u₀ * w v * commonWeight G w u₀ v else 0) :=
    Finset.single_le_sum (fun v _ => hterm_nn u₀ v) (Finset.mem_univ v₀)
  have houter :
      (∑ v : V, (if G.Adj u₀ v then w u₀ * w v * commonWeight G w u₀ v else 0)) ≤
        ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * commonWeight G w u v else 0) :=
    Finset.single_le_sum
      (fun u _ => Finset.sum_nonneg fun v _ => hterm_nn u v) (Finset.mem_univ u₀)
  linarith
private lemma P_step_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u v y : V) : 0 ≤ P_step G w u v y := by
  unfold P_step
  split_ifs
  · exact div_nonneg (hw y).le (commonWeight_nonneg G w hw u v)
  · exact le_rfl
private lemma P_step_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (y : V) : P_step G w u v y = 0 := by
  simp [P_step, h]
private lemma P_step_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (v : V) : P_step G w u v y = 0 := by
  simp [P_step, h]
private lemma Q_step_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u v y : V) : 0 ≤ Q_step G w u v y := by
  unfold Q_step
  by_cases huv : G.Adj u v
  · rw [ite_eq_left huv]
    have hp := P_step_nonneg G w hw u v y
    have hdiag : (0 : ℝ) ≤ if v = y then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · rw [ite_eq_right huv]
private lemma Q_step_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (y : V) : Q_step G w u v y = 0 := by
  simp [Q_step, h]
private lemma Q_step_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (v : V) : Q_step G w u v y = 0 := by
  unfold Q_step
  split_ifs with huv hvy
  · subst hvy; exact (h huv).elim
  · rw [P_step_eq_zero_of_not_adj_right G w h v]; ring
  · rfl
private lemma P_step_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) : IsProbVec (P_step G w u v) := by
  refine ⟨fun y => P_step_nonneg G w hw u v y, ?_⟩
  have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v huv)
  have hsum :
      ∑ y : V, P_step G w u v y =
        (∑ y : V, if G.Adj u y ∧ G.Adj v y then w y else 0) / commonWeight G w u v := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold P_step
    by_cases huy : G.Adj u y <;> by_cases hvy : G.Adj v y <;> simp [huv, huy, hvy]
  rw [hsum]
  exact div_self hcpos.ne'
private lemma Q_step_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) : IsProbVec (Q_step G w u v) := by
  refine ⟨fun y => Q_step_nonneg G w hw u v y, ?_⟩
  have hp := (P_step_isProbVec G w hw hx hComm huv).2
  calc ∑ y : V, Q_step G w u v y
      = ∑ y : V, ((if v = y then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u v y) := by
          refine Finset.sum_congr rfl fun y _ => by simp [Q_step, huv]
    _ = (∑ y : V, if v = y then (1 / 2 : ℝ) else 0) +
          (1 / 2 : ℝ) * ∑ y : V, P_step G w u v y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 / 2 + (1 / 2 : ℝ) * 1 := by simp [hp]
    _ = 1 := by norm_num
private lemma sum_Q_step_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v : V) : ∑ y : V, Q_step G w u v y ≤ 1 := by
  by_cases huv : G.Adj u v
  · exact le_of_eq (Q_step_isProbVec G w hw hx hComm huv).2
  · have hzero : ∑ y : V, Q_step G w u v y = 0 :=
      Finset.sum_eq_zero fun y _ => Q_step_eq_zero_of_not_adj_left G w huv y
    linarith
theorem K_walk_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (u : V) (j : ℕ) (v y : V) : 0 ≤ K_walk G w u j v y := by
  induction j generalizing v with
  | zero => exact P_step_nonneg G w hw u v y
  | succ j ih =>
    exact Finset.sum_nonneg fun z _ => mul_nonneg (Q_step_nonneg G w hw u v z) (ih z)
private lemma K_walk_eq_zero_of_not_adj_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) (j : ℕ) (y : V) : K_walk G w u j v y = 0 := by
  cases j with
  | zero => exact P_step_eq_zero_of_not_adj_left G w h y
  | succ j =>
    exact Finset.sum_eq_zero fun z _ => by
      rw [Q_step_eq_zero_of_not_adj_left G w h z, zero_mul]
private lemma K_walk_eq_zero_of_not_adj_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {u y : V}
    (h : ¬ G.Adj u y) (j : ℕ) (v : V) : K_walk G w u j v y = 0 := by
  induction j generalizing v with
  | zero => exact P_step_eq_zero_of_not_adj_right G w h v
  | succ j ih =>
    exact Finset.sum_eq_zero fun z _ => by rw [ih z, mul_zero]
theorem K_walk_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {u : V} {j : ℕ} {v y : V} (h : 0 < K_walk G w u j v y) :
    G.Adj u v ∧ G.Adj u y := by
  constructor
  · by_contra huv
    rw [K_walk_eq_zero_of_not_adj_left G w huv j y] at h
    exact lt_irrefl 0 h
  · by_contra huy
    rw [K_walk_eq_zero_of_not_adj_right G w huy j v] at h
    exact lt_irrefl 0 h
theorem K_walk_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) (j : ℕ) : IsProbVec (K_walk G w u j v) := by
  induction j generalizing v with
  | zero => exact P_step_isProbVec G w hw hx hComm huv
  | succ j ih =>
    refine ⟨fun y => K_walk_nonneg G w hw u (j + 1) v y, ?_⟩
    calc ∑ y : V, K_walk G w u (j + 1) v y
        = ∑ y : V, ∑ z : V, Q_step G w u v z * K_walk G w u j z y := rfl
      _ = ∑ z : V, ∑ y : V, Q_step G w u v z * K_walk G w u j z y := Finset.sum_comm
      _ = ∑ z : V, Q_step G w u v z * ∑ y : V, K_walk G w u j z y :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      _ = ∑ z : V, Q_step G w u v z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases huz : G.Adj u z
            · rw [(ih huz).2, mul_one]
            · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul]
      _ = 1 := (Q_step_isProbVec G w hw hx hComm huv).2
private lemma Q_step_comm_P_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u v y : V) :
    ∑ z : V, Q_step G w u v z * P_step G w u z y =
      ∑ z : V, P_step G w u v z * Q_step G w u z y := by
  by_cases huv : G.Adj u v
  · have hlhs :
        ∑ z : V, Q_step G w u v z * P_step G w u z y =
          (1 / 2 : ℝ) * P_step G w u v y +
            (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
      calc ∑ z : V, Q_step G w u v z * P_step G w u z y
          = ∑ z : V,
              ((if v = z then (1 / 2 : ℝ) * P_step G w u z y else 0) +
                (1 / 2 : ℝ) * (P_step G w u v z * P_step G w u z y)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Q_step, ite_eq_left huv]
              split_ifs <;> ring
        _ = (∑ z : V, if v = z then (1 / 2 : ℝ) * P_step G w u z y else 0) +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * P_step G w u v y +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              simp
    have hrhs :
        ∑ z : V, P_step G w u v z * Q_step G w u z y =
          (1 / 2 : ℝ) * P_step G w u v y +
            (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
      calc ∑ z : V, P_step G w u v z * Q_step G w u z y
          = ∑ z : V,
              ((if z = y then (1 / 2 : ℝ) * P_step G w u v z else 0) +
                (1 / 2 : ℝ) * (P_step G w u v z * P_step G w u z y)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases huz : G.Adj u z
              · simp only [Q_step, ite_eq_left huz]
                split_ifs <;> ring
              · rw [P_step_eq_zero_of_not_adj_right G w huz v,
                  Q_step_eq_zero_of_not_adj_left G w huz y]
                split_ifs <;> ring
        _ = (∑ z : V, if z = y then (1 / 2 : ℝ) * P_step G w u v z else 0) +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * P_step G w u v y +
              (1 / 2 : ℝ) * ∑ z : V, P_step G w u v z * P_step G w u z y := by
              simp
    rw [hlhs, hrhs]
  · have hl : ∑ z : V, Q_step G w u v z * P_step G w u z y = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [Q_step_eq_zero_of_not_adj_left G w huv z, zero_mul]
    have hr : ∑ z : V, P_step G w u v z * Q_step G w u z y = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [P_step_eq_zero_of_not_adj_left G w huv z, zero_mul]
    rw [hl, hr]
theorem K_walk_comm_Q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (u : V) (j : ℕ) (v y : V) :
    K_walk G w u (j + 1) v y = ∑ z : V, K_walk G w u j v z * Q_step G w u z y := by
  induction j generalizing v with
  | zero => exact Q_step_comm_P_step G w u v y
  | succ j ih =>
    calc K_walk G w u (j + 2) v y
        = ∑ z : V, Q_step G w u v z * K_walk G w u (j + 1) z y := rfl
      _ = ∑ z : V, Q_step G w u v z * ∑ t : V, K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_congr rfl fun z _ => by rw [ih z]
      _ = ∑ z : V, ∑ t : V, Q_step G w u v z * K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => (mul_assoc ..).symm
      _ = ∑ t : V, ∑ z : V, Q_step G w u v z * K_walk G w u j z t * Q_step G w u t y :=
            Finset.sum_comm
      _ = ∑ t : V, (∑ z : V, Q_step G w u v z * K_walk G w u j z t) * Q_step G w u t y :=
            Finset.sum_congr rfl fun t _ => (Finset.sum_mul ..).symm
      _ = ∑ t : V, K_walk G w u (j + 1) v t * Q_step G w u t y := rfl
private lemma P_step_le_mul_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) : P_step G w u v y ≤ x * w y := by
  unfold P_step
  split_ifs with h
  · have hc : x⁻¹ ≤ commonWeight G w u v := hComm u v h.1
    have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) hc
    rw [div_le_iff₀ hcpos]
    have h1 : 1 ≤ x * commonWeight G w u v := by
      have := mul_le_mul_of_nonneg_left hc hx.le
      rwa [mul_inv_cancel₀ hx.ne'] at this
    calc w y = 1 * w y := (one_mul _).symm
      _ ≤ (x * commonWeight G w u v) * w y := mul_le_mul_of_nonneg_right h1 (hw y).le
      _ = x * w y * commonWeight G w u v := by ring
  · exact mul_nonneg hx.le (hw y).le
theorem K_walk_le_mul_weight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u : V) (j : ℕ) (v y : V) : K_walk G w u j v y ≤ x * w y := by
  induction j generalizing v with
  | zero => exact P_step_le_mul_weight G w hw hx hComm u v y
  | succ j ih =>
    calc K_walk G w u (j + 1) v y
        = ∑ z : V, Q_step G w u v z * K_walk G w u j z y := rfl
      _ ≤ ∑ z : V, Q_step G w u v z * (x * w y) :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (ih z) (Q_step_nonneg G w hw u v z)
      _ = (∑ z : V, Q_step G w u v z) * (x * w y) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (x * w y) :=
            mul_le_mul_of_nonneg_right (sum_Q_step_le_one G w hw hx hComm u v)
              (mul_nonneg hx.le (hw y).le)
      _ = x * w y := one_mul _
private lemma P_step_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) :
    w v * commonWeight G w u v * P_step G w u v y =
      w y * commonWeight G w u y * P_step G w u y v := by
  unfold P_step
  by_cases h : G.Adj u v ∧ G.Adj u y ∧ G.Adj v y
  · have h' : G.Adj u y ∧ G.Adj u v ∧ G.Adj y v := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h']
    have hcv : commonWeight G w u v ≠ 0 :=
      (lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v h.1)).ne'
    have hcy : commonWeight G w u y ≠ 0 :=
      (lt_of_lt_of_le (inv_pos.mpr hx) (hComm u y h.2.1)).ne'
    field_simp
  · have h' : ¬ (G.Adj u y ∧ G.Adj u v ∧ G.Adj y v) := fun ⟨h1, h2, h3⟩ =>
      h ⟨h2, h1, h3.symm⟩
    rw [ite_eq_right h, ite_eq_right h']
    ring
private lemma Q_step_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v y : V) :
    w v * commonWeight G w u v * Q_step G w u v y =
      w y * commonWeight G w u y * Q_step G w u y v := by
  have hQ_eq : ∀ a b : V,
      Q_step G w u a b =
        (if G.Adj u a ∧ a = b then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * P_step G w u a b := by
    intro a b
    by_cases hua : G.Adj u a
    · simp [Q_step, hua]
    · simp [Q_step, hua, P_step_eq_zero_of_not_adj_left G w hua b]
  rw [hQ_eq v y, hQ_eq y v, mul_add, mul_add]
  have hdiag :
      w v * commonWeight G w u v * (if G.Adj u v ∧ v = y then (1 / 2 : ℝ) else 0) =
        w y * commonWeight G w u y * (if G.Adj u y ∧ y = v then (1 / 2 : ℝ) else 0) := by
    by_cases hvy : v = y
    · subst hvy; rfl
    · have hyv : y ≠ v := Ne.symm hvy
      simp [hvy, hyv]
  have hp :
      w v * commonWeight G w u v * ((1 / 2 : ℝ) * P_step G w u v y) =
        w y * commonWeight G w u y * ((1 / 2 : ℝ) * P_step G w u y v) := by
    have := P_step_reversible G w hx hComm u v y
    linarith
  rw [hdiag, hp]
theorem K_walk_reversible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u : V) (j : ℕ) (v y : V) :
    w v * commonWeight G w u v * K_walk G w u j v y =
      w y * commonWeight G w u y * K_walk G w u j y v := by
  induction j generalizing v y with
  | zero => exact P_step_reversible G w hx hComm u v y
  | succ j ih =>
    calc w v * commonWeight G w u v * K_walk G w u (j + 1) v y
        = ∑ z : V, (w v * commonWeight G w u v * Q_step G w u v z) * K_walk G w u j z y := by
            change w v * commonWeight G w u v * ∑ z : V, Q_step G w u v z * K_walk G w u j z y = _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => (mul_assoc ..).symm
      _ = ∑ z : V, (w z * commonWeight G w u z * Q_step G w u z v) * K_walk G w u j z y :=
            Finset.sum_congr rfl fun z _ => by rw [Q_step_reversible G w hx hComm u v z]
      _ = ∑ z : V, Q_step G w u z v * (w z * commonWeight G w u z * K_walk G w u j z y) :=
            Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z : V, Q_step G w u z v * (w y * commonWeight G w u y * K_walk G w u j y z) :=
            Finset.sum_congr rfl fun z _ => by rw [ih z y]
      _ = w y * commonWeight G w u y * ∑ z : V, K_walk G w u j y z * Q_step G w u z v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
      _ = w y * commonWeight G w u y * K_walk G w u (j + 1) y v := by
            rw [← K_walk_comm_Q G w u j y v]
theorem avgWalkEntropy_ge_neg_log {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) : -Real.log x ≤ avgWalkEntropy G w j := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have hsum_ge :
      (-Real.log x) * (6 * triMass G w) ≤
        ∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v)
          else 0 := by
    have h6T :
        6 * triMass G w =
          ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
      have := sum_edge_commonWeight_eq G w
      linarith
    rw [h6T, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases huv : G.Adj u v
    · simp only [ite_eq_left huv]
      have hent : -Real.log x ≤ weightedEntropy w (K_walk G w u j v) :=
        weightedEntropy_ge_neg_log (K_walk_isProbVec G w hw hx hComm huv j) hw hx
          (K_walk_le_mul_weight G w hw hx hComm u j v)
      have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
        mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
      have hmul := mul_le_mul_of_nonneg_left hent hwt_nn
      linarith
    · simp [huv]
  unfold avgWalkEntropy
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h6Tpos]
  exact hsum_ge
private lemma avgWalkEntropy_sub_eq_avgKL {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j =
      (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0 := by
  have hrow : ∀ u v : V, G.Adj u v →
      (∑ z : V, Q_step G w u v z * klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
        weightedEntropy w (K_walk G w u (j + 1) v) -
          ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z) := by
    intro u v huv
    let p : V → V → ℝ := fun z =>
      if G.Adj u z then K_walk G w u j z else fun y => if y = v then (1 : ℝ) else 0
    have hp : ∀ z : V, IsProbVec (p z) := fun z => by
      dsimp only [p]
      split_ifs with huz
      · exact K_walk_isProbVec G w hw hx hComm huz j
      · refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
        simp
    have hm : ∀ y : V, K_walk G w u (j + 1) v y = ∑ z : V, Q_step G w u v z * p z y := fun y => by
      change ∑ z : V, Q_step G w u v z * K_walk G w u j z y = _
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [ite_eq_right huz, Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    have hmix := weightedEntropy_mixture_sub
      (Q_step_isProbVec G w hw hx hComm huv) hp hw hm
    have hlhs :
        ∑ z : V, Q_step G w u v z * klDiv (p z) (K_walk G w u (j + 1) v) =
          ∑ z : V, Q_step G w u v z * klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    have hrhs :
        ∑ z : V, Q_step G w u v z * weightedEntropy w (p z) =
          ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [p]
      by_cases huz : G.Adj u z
      · simp [huz]
      · rw [Q_step_eq_zero_of_not_adj_right G w huz v, zero_mul, zero_mul]
    rw [← hlhs, hmix, hrhs]
  have hstat : ∀ u : V,
      (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z)
        else 0) =
      ∑ z : V, if G.Adj u z then
          w u * w z * commonWeight G w u z * weightedEntropy w (K_walk G w u j z)
        else 0 := fun u => by
    calc (∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              ∑ z : V, Q_step G w u v z * weightedEntropy w (K_walk G w u j z)
          else 0)
        = ∑ v : V, ∑ z : V,
            w u * (w v * commonWeight G w u v * Q_step G w u v z) *
              weightedEntropy w (K_walk G w u j z) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases huv : G.Adj u v
            · rw [ite_eq_left huv, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
            · rw [ite_eq_right huv]
              symm
              exact Finset.sum_eq_zero fun z _ => by
                rw [Q_step_eq_zero_of_not_adj_left G w huv z]; ring
      _ = ∑ v : V, ∑ z : V,
            w u * (w z * commonWeight G w u z * Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => by
              rw [Q_step_reversible G w hx hComm u v z]
      _ = ∑ z : V, ∑ v : V,
            w u * (w z * commonWeight G w u z * Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) := Finset.sum_comm
      _ = ∑ z : V,
            w u * w z * commonWeight G w u z * (∑ v : V, Q_step G w u z v) *
              weightedEntropy w (K_walk G w u j z) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ z : V, if G.Adj u z then
            w u * w z * commonWeight G w u z * weightedEntropy w (K_walk G w u j z)
          else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases huz : G.Adj u z
            · rw [ite_eq_left huz, (Q_step_isProbVec G w hw hx hComm huz).2, mul_one]
            · rw [ite_eq_right huz]
              have hzero : ∑ v : V, Q_step G w u z v = 0 :=
                Finset.sum_eq_zero fun v _ => Q_step_eq_zero_of_not_adj_left G w huz v
              rw [hzero]; ring
  unfold avgWalkEntropy
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hstat u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · simp only [ite_eq_left huv]
    rw [← mul_sub, ← hrow u v huv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  · simp [huv]
private lemma K_walk_succ_pos_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {u v z y : V} {j : ℕ}
    (hq : 0 < Q_step G w u v z) (hk : 0 < K_walk G w u j z y) :
    0 < K_walk G w u (j + 1) v y := by
  change 0 < ∑ z' : V, Q_step G w u v z' * K_walk G w u j z' y
  exact lt_of_lt_of_le (mul_pos hq hk)
    (Finset.single_le_sum
      (fun z' _ => mul_nonneg (Q_step_nonneg G w hw u v z') (K_walk_nonneg G w hw u j z' y))
      (Finset.mem_univ z))
theorem avgWalkEntropy_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) : avgWalkEntropy G w j ≤ avgWalkEntropy G w (j + 1) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have hdiff := avgWalkEntropy_sub_eq_avgKL G w hw hx hComm j
  have hnn : 0 ≤ avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j := by
    rw [hdiff]
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
    split_ifs with huv
    · rcases (Q_step_nonneg G w hw u v z).eq_or_lt with hq0 | hqpos
      · rw [← hq0]; simp
      · have huz : G.Adj u z := by
          by_contra h
          rw [Q_step_eq_zero_of_not_adj_right G w h v] at hqpos
          exact lt_irrefl 0 hqpos
        have hkl : 0 ≤ klDiv (K_walk G w u j z) (K_walk G w u (j + 1) v) :=
          klDiv_nonneg
            (K_walk_isProbVec G w hw hx hComm huz j)
            (K_walk_isProbVec G w hw hx hComm huv (j + 1))
            (fun y hy => K_walk_succ_pos_of_pos G w hw hqpos hy)
        have hwt : 0 ≤ w u * w v * commonWeight G w u v * Q_step G w u v z :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v))
            hqpos.le
        exact mul_nonneg hwt hkl
    · exact le_rfl
  linarith
private lemma avgWalkEntropy_mono_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : avgWalkEntropy G w j₁ ≤ avgWalkEntropy G w j₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (avgWalkEntropy_mono G w hw hx hEdge hComm _)
private noncomputable def S_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) : ℕ → Finset V
  | 0 => Finset.univ.filter (G.Adj v)
  | i + 1 =>
      let prev := S_set G w x v i
      prev ∪ @Finset.filter V
        (fun y => x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ prev))
        (Classical.decPred _) Finset.univ
private lemma mem_S_set_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v y : V) :
    y ∈ S_set G w x v 0 ↔ G.Adj v y := by
  simp [S_set]
private lemma mem_S_set_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (i : ℕ) (y : V) :
    y ∈ S_set G w x v (i + 1) ↔
      y ∈ S_set G w x v i ∨
        x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) := by
  simp [S_set]
private lemma wSum_nbhd_eq_nbhdWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (u : V) :
    wSum w (Finset.univ.filter (G.Adj u)) = nbhdWeight G w u := by
  unfold wSum nbhdWeight
  rw [Finset.sum_filter]
private lemma double_count_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {L : ℝ} (hNbhd : ∀ u, nbhdWeight G w u ≤ L) (S : Finset V) :
    ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S) ≤ L * wSum w S := by
  have heq :
      ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S) =
        ∑ z ∈ S, w z * nbhdWeight G w z := by
    calc ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S)
        = ∑ y : V, w y * ∑ z ∈ S, (if G.Adj y z then w z else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            unfold wSum
            rw [← Finset.sum_filter]
            congr 1
            ext z
            simp [Finset.mem_inter, and_comm]
      _ = ∑ y : V, ∑ z ∈ S, (if G.Adj y z then w y * w z else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      _ = ∑ z ∈ S, ∑ y : V, (if G.Adj y z then w y * w z else 0) := Finset.sum_comm
      _ = ∑ z ∈ S, w z * nbhdWeight G w z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold nbhdWeight
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hyz : G.Adj y z
            · rw [ite_eq_left hyz, ite_eq_left hyz.symm]; ring
            · have hzy : ¬ G.Adj z y := fun h => hyz h.symm
              rw [ite_eq_right hyz, ite_eq_right hzy, mul_zero]
  rw [heq]
  calc ∑ z ∈ S, w z * nbhdWeight G w z
      ≤ ∑ z ∈ S, w z * L :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hNbhd z) (hw z).le
    _ = L * wSum w S := by unfold wSum; rw [← Finset.sum_mul, mul_comm]
private lemma wSum_S_set_succ_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) (i : ℕ) :
    wSum w (S_set G w x v (i + 1)) ≤
      (1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)) * wSum w (S_set G w x v i) := by
  let prev := S_set G w x v i
  let T : Finset V :=
    @Finset.filter V
      (fun y => x⁻¹ ^ (6 : ℕ) / Real.exp x ≤ wSum w (Finset.univ.filter (G.Adj y) ∩ prev))
      (Classical.decPred _) Finset.univ
  have hT_bound :
      (x⁻¹ ^ (6 : ℕ) / Real.exp x) * wSum w T ≤ Real.exp x * wSum w prev := by
    calc (x⁻¹ ^ (6 : ℕ) / Real.exp x) * wSum w T
        = ∑ y ∈ T, w y * (x⁻¹ ^ (6 : ℕ) / Real.exp x) := by
            unfold wSum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      _ ≤ ∑ y ∈ T, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hcond : x⁻¹ ^ (6 : ℕ) / Real.exp x ≤
                wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
              simpa [T] using hy
            exact mul_le_mul_of_nonneg_left hcond (hw y).le
      _ ≤ ∑ y : V, w y * wSum w (Finset.univ.filter (G.Adj y) ∩ prev) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
            exact mul_nonneg (hw y).le (Finset.sum_nonneg fun z _ => (hw z).le)
      _ ≤ Real.exp x * wSum w prev := double_count_inter_le G w hw hNbhd prev
  have hT_le : wSum w T ≤ (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) * wSum w prev := by
    have hcoeff_pos : 0 < x⁻¹ ^ (6 : ℕ) / Real.exp x :=
      div_pos (pow_pos (inv_pos.mpr hx) 6) (Real.exp_pos x)
    have hmul := mul_le_mul_of_nonneg_left hT_bound
      (mul_nonneg (Real.exp_pos x).le (pow_nonneg hx.le 6))
    have hlhs :
        Real.exp x * x ^ (6 : ℕ) * (x⁻¹ ^ (6 : ℕ) / Real.exp x * wSum w T) = wSum w T := by
      have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hx_ne : x ≠ 0 := hx.ne'
      rw [inv_pow]
      field_simp
    have hrhs :
        Real.exp x * x ^ (6 : ℕ) * (Real.exp x * wSum w prev) =
          (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ) * wSum w prev := by ring
    linarith
  have hunion : wSum w (S_set G w x v (i + 1)) ≤ wSum w prev + wSum w T := by
    change wSum w (prev ∪ T) ≤ wSum w prev + wSum w T
    unfold wSum
    have h := Finset.sum_union_inter (s₁ := prev) (s₂ := T) (f := w)
    have hinter_nn : 0 ≤ ∑ y ∈ prev ∩ T, w y := Finset.sum_nonneg fun y _ => (hw y).le
    linarith
  linarith
private lemma wSum_S_set_le_exp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) (i : ℕ) :
    wSum w (S_set G w x v i) ≤ Real.exp (x + 4 * x * (i : ℝ)) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    change wSum w (Finset.univ.filter (G.Adj v)) ≤ Real.exp x
    rw [wSum_nbhd_eq_nbhdWeight]
    exact hNbhd v
  | succ i ih =>
    have hstep := wSum_S_set_succ_le G w hw (by linarith) hNbhd v i
    have hfac := one_add_exp_sq_mul_pow_six_le hx
    have hprev_nn : 0 ≤ wSum w (S_set G w x v i) := Finset.sum_nonneg fun y _ => (hw y).le
    calc wSum w (S_set G w x v (i + 1))
        ≤ (1 + (Real.exp x) ^ (2 : ℕ) * x ^ (6 : ℕ)) * wSum w (S_set G w x v i) := hstep
      _ ≤ Real.exp (4 * x) * wSum w (S_set G w x v i) :=
            mul_le_mul_of_nonneg_right hfac hprev_nn
      _ ≤ Real.exp (4 * x) * Real.exp (x + 4 * x * (i : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (x + 4 * x * ((i + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
private lemma wSum_S_set_ceil_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x) (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (v : V) :
    wSum w (S_set G w x v (Nat.ceil x)) ≤ Real.exp (20 * x ^ (2 : ℕ)) := by
  have hceil_le : ((Nat.ceil x : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hexp_le : x + 4 * x * ((Nat.ceil x : ℕ) : ℝ) ≤ 20 * x ^ (2 : ℕ) := by nlinarith
  exact (wSum_S_set_le_exp G w hw hx hNbhd v (Nat.ceil x)).trans (Real.exp_le_exp.mpr hexp_le)
private lemma K_walk_escape_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (u v : V) (i : ℕ) :
    ∑ y : V, (if y ∉ S_set G w x v i then K_walk G w u i v y else 0) ≤ (i : ℝ) / x ^ (4 : ℕ) := by
  induction i with
  | zero =>
    have hzero :
        ∑ y : V, (if y ∉ S_set G w x v 0 then K_walk G w u 0 v y else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ S_set G w x v 0
      · simp [hy]
      · rw [ite_eq_left hy]
        have hvy : ¬ G.Adj v y := by rwa [mem_S_set_zero] at hy
        simp [K_walk, P_step, hvy]
    rw [hzero]
    simp
  | succ i ih =>
    have hsplit :
        ∑ y : V, (if y ∉ S_set G w x v (i + 1) then K_walk G w u (i + 1) v y else 0) =
          (∑ z : V, if z ∉ S_set G w x v i then
              K_walk G w u i v z *
                ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
            else 0) +
          (∑ y : V, if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) := by
      have hcomm :
          ∑ y : V, (if y ∉ S_set G w x v (i + 1) then K_walk G w u (i + 1) v y else 0) =
            ∑ y : V, ∑ z : V,
              if y ∉ S_set G w x v (i + 1) then
                K_walk G w u i v z * Q_step G w u z y
              else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∉ S_set G w x v (i + 1)
        · simp only [ite_eq_left hy]
          exact K_walk_comm_Q G w u i v y
        · simp [hy]
      rw [hcomm]
      have hpart : ∀ y : V,
          (∑ z : V,
              if y ∉ S_set G w x v (i + 1) then K_walk G w u i v z * Q_step G w u z y else 0) =
          (∑ z : V,
              if z ∉ S_set G w x v i then
                (if y ∉ S_set G w x v (i + 1) then K_walk G w u i v z * Q_step G w u z y else 0)
              else 0) +
          (if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) := fun y => by
        rw [← Finset.sum_add_sum_compl (S_set G w x v i)]
        rw [add_comm]
        congr 1
        · symm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext z; simp
        · by_cases hy : y ∉ S_set G w x v (i + 1)
          · simp [hy]
          · simp [hy]
      simp_rw [hpart]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∉ S_set G w x v i
      · simp only [ite_eq_left hz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · simp [hz]
    have hterm1 :
        (∑ z : V, if z ∉ S_set G w x v i then
            K_walk G w u i v z *
              ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
          else 0) ≤ (i : ℝ) / x ^ (4 : ℕ) := by
      calc (∑ z : V, if z ∉ S_set G w x v i then
              K_walk G w u i v z *
                ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
            else 0)
          ≤ ∑ z : V, if z ∉ S_set G w x v i then K_walk G w u i v z else 0 := by
              refine Finset.sum_le_sum fun z _ => ?_
              by_cases hz : z ∈ S_set G w x v i
              · simp [hz]
              · rw [ite_eq_left hz, ite_eq_left hz]
                have hqle :
                    ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0) ≤ 1 := by
                  calc ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
                      ≤ ∑ y : V, Q_step G w u z y :=
                        Finset.sum_le_sum fun y _ => by
                          by_cases hy : y ∈ S_set G w x v (i + 1)
                          · simp [hy, Q_step_nonneg G w hw u z y]
                          · rw [ite_eq_left hy]
                    _ ≤ 1 := sum_Q_step_le_one G w hw hx hComm u z
                calc K_walk G w u i v z *
                      ∑ y : V, (if y ∉ S_set G w x v (i + 1) then Q_step G w u z y else 0)
                    ≤ K_walk G w u i v z * 1 :=
                      mul_le_mul_of_nonneg_left hqle (K_walk_nonneg G w hw u i v z)
                  _ = K_walk G w u i v z := mul_one _
        _ ≤ (i : ℝ) / x ^ (4 : ℕ) := ih
    have hterm2 :
        (∑ y : V, if y ∉ S_set G w x v (i + 1) then
            ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
          else 0) ≤ 1 / x ^ (4 : ℕ) := by
      have hpt_y : ∀ y : V,
          (if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0) ≤
          if G.Adj u y then w y / (x ^ (4 : ℕ) * Real.exp x) else 0 := fun y => by
        by_cases hy : y ∉ S_set G w x v (i + 1)
        · rw [ite_eq_left hy]
          by_cases huy : G.Adj u y
          · rw [ite_eq_left huy]
            have hnot_cond :
                wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) <
                  x⁻¹ ^ (6 : ℕ) / Real.exp x := by
              rw [mem_S_set_succ] at hy
              push Not at hy
              exact hy.2
            have hnot_prev : y ∉ S_set G w x v i := by
              rw [mem_S_set_succ] at hy
              push Not at hy
              exact hy.1
            have hinner_le :
                ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y ≤
                  x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) := by
              have hrhs_eq :
                  x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) =
                    ∑ z ∈ S_set G w x v i, if G.Adj y z then (x * w z) * (x * w y) else 0 := by
                unfold wSum
                have hfilt :
                    Finset.univ.filter (G.Adj y) ∩ S_set G w x v i =
                      (S_set G w x v i).filter (G.Adj y) := by
                  ext z; simp [and_comm]
                rw [hfilt, Finset.sum_filter, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                split_ifs <;> ring
              rw [hrhs_eq]
              refine Finset.sum_le_sum fun z hz => ?_
              have hzy_ne : z ≠ y := fun h => hnot_prev (h ▸ hz)
              have hq_le : Q_step G w u z y ≤ if G.Adj y z then x * w y else 0 := by
                unfold Q_step
                by_cases huz : G.Adj u z
                · rw [ite_eq_left huz, ite_eq_right hzy_ne, zero_add]
                  by_cases hyz : G.Adj y z
                  · rw [ite_eq_left hyz]
                    have hp_le := P_step_le_mul_weight G w hw hx hComm u z y
                    have hp_nn := P_step_nonneg G w hw u z y
                    linarith
                  · rw [ite_eq_right hyz]
                    have hzy : ¬ G.Adj z y := fun h => hyz h.symm
                    simp [P_step, hzy]
                · rw [ite_eq_right huz]
                  split_ifs
                  · exact mul_nonneg hx.le (hw y).le
                  · exact le_rfl
              have hk_le := K_walk_le_mul_weight G w hw hx hComm u i v z
              have hk_nn := K_walk_nonneg G w hw u i v z
              have hq_nn := Q_step_nonneg G w hw u z y
              by_cases hyz : G.Adj y z
              · rw [ite_eq_left hyz] at hq_le ⊢
                exact mul_le_mul hk_le hq_le hq_nn (mul_nonneg hx.le (hw z).le)
              · rw [ite_eq_right hyz] at hq_le ⊢
                have hq0 : Q_step G w u z y = 0 := le_antisymm hq_le hq_nn
                rw [hq0, mul_zero]
            calc ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
                ≤ x ^ (2 : ℕ) * w y * wSum w (Finset.univ.filter (G.Adj y) ∩ S_set G w x v i) :=
                  hinner_le
              _ ≤ x ^ (2 : ℕ) * w y * (x⁻¹ ^ (6 : ℕ) / Real.exp x) :=
                  mul_le_mul_of_nonneg_left hnot_cond.le (mul_nonneg (sq_nonneg x) (hw y).le)
              _ = w y / (x ^ (4 : ℕ) * Real.exp x) := by
                  have hx_ne : x ≠ 0 := hx.ne'
                  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
                  rw [inv_pow]
                  field_simp
          · rw [ite_eq_right huy]
            have hzero :
                ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y = 0 :=
              Finset.sum_eq_zero fun z _ => by
                rw [Q_step_eq_zero_of_not_adj_right G w huy z, mul_zero]
            rw [hzero]
        · rw [ite_eq_right hy]
          split_ifs
          · exact div_nonneg (hw y).le (mul_nonneg (pow_nonneg hx.le 4) (Real.exp_pos x).le)
          · exact le_rfl
      calc (∑ y : V, if y ∉ S_set G w x v (i + 1) then
              ∑ z ∈ S_set G w x v i, K_walk G w u i v z * Q_step G w u z y
            else 0)
          ≤ ∑ y : V, if G.Adj u y then w y / (x ^ (4 : ℕ) * Real.exp x) else 0 :=
            Finset.sum_le_sum fun y _ => hpt_y y
        _ = nbhdWeight G w u / (x ^ (4 : ℕ) * Real.exp x) := by
            unfold nbhdWeight
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp
        _ ≤ Real.exp x / (x ^ (4 : ℕ) * Real.exp x) :=
            div_le_div_of_nonneg_right (hNbhd u)
              (mul_nonneg (pow_nonneg hx.le 4) (Real.exp_pos x).le)
        _ = 1 / x ^ (4 : ℕ) := by
            have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
            have hx_ne : x ≠ 0 := hx.ne'
            field_simp
    rw [hsplit]
    have hadd : (i : ℝ) / x ^ (4 : ℕ) + 1 / x ^ (4 : ℕ) = ((i + 1 : ℕ) : ℝ) / x ^ (4 : ℕ) := by
      push_cast; ring
    linarith
private noncomputable def B_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) : Finset V :=
  @Finset.filter V
    (fun u => G.Adj v u ∧ x ^ (8 : ℕ) < wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R))
    (Classical.decPred _) Finset.univ
private lemma mem_B_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) (u : V) :
    u ∈ B_set G w x v R ↔
      G.Adj v u ∧ x ^ (8 : ℕ) < wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R) := by
  simp [B_set]
private lemma B_set_subset_nbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (x : ℝ) (v : V) (R : ℕ) :
    B_set G w x v R ⊆ Finset.univ.filter (G.Adj v) := by
  intro u hu
  rw [mem_B_set] at hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1⟩
private lemma wSum_B_set_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (v : V) (hv : ∃ u, G.Adj v u) :
    wSum w (B_set G w x v (Nat.ceil x)) ≤ 21 * C * nbhdWeight G w v / x ^ (6 : ℕ) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set B := B_set G w x v R
  set Nv := Finset.univ.filter (G.Adj v)
  set SR := S_set G w x v R
  obtain ⟨u₀, hvu₀⟩ := hv
  have hsv_ge : x⁻¹ ≤ nbhdWeight G w v :=
    (hComm v u₀ hvu₀).trans (commonWeight_le_nbhdWeight G w hw v u₀)
  have hsv_pos : 0 < nbhdWeight G w v := lt_of_lt_of_le (inv_pos.mpr hxpos) hsv_ge
  have hcm1 :
      crossMass G w Nv SR ≤ C * gx (20 * x ^ (2 : ℕ)) (nbhdWeight G w v) := by
    have hNv_le : wSum w Nv ≤ Real.exp (20 * x ^ (2 : ℕ)) := by
      rw [wSum_nbhd_eq_nbhdWeight]
      exact (hNbhd v).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hSR_le : wSum w SR ≤ Real.exp (20 * x ^ (2 : ℕ)) :=
      wSum_S_set_ceil_le G w hw hx hNbhd v
    have h := hCM (20 * x ^ (2 : ℕ)) (by nlinarith) Nv SR hNv_le hSR_le
    rwa [wSum_nbhd_eq_nbhdWeight] at h
  have hgx_le : gx (20 * x ^ (2 : ℕ)) (nbhdWeight G w v) ≤ 21 * x ^ (2 : ℕ) * nbhdWeight G w v := by
    unfold gx
    rw [ite_eq_right (not_le.mpr hsv_pos)]
    have hinv_le : 1 / nbhdWeight G w v ≤ x := by
      rw [div_le_iff₀ hsv_pos]
      have := mul_le_mul_of_nonneg_left hsv_ge hxpos.le
      rwa [mul_inv_cancel₀ hxpos.ne'] at this
    have hlog_le : Real.log (1 / nbhdWeight G w v) ≤ x ^ (2 : ℕ) := by
      calc Real.log (1 / nbhdWeight G w v)
          ≤ Real.log x := Real.log_le_log (one_div_pos.mpr hsv_pos) hinv_le
        _ ≤ x / 8 := log_le_div_eight_of_ge_32 hx
        _ ≤ x ^ (2 : ℕ) := by nlinarith
    have hmax_le : max 0 (Real.log (1 / nbhdWeight G w v)) ≤ x ^ (2 : ℕ) :=
      max_le (sq_nonneg x) hlog_le
    nlinarith
  have hlower : x ^ (8 : ℕ) * wSum w B ≤ crossMass G w Nv SR := by
    have hcross_eq :
        crossMass G w Nv SR =
          ∑ u ∈ Nv, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) := by
      unfold crossMass wSum
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfilt : Finset.univ.filter (G.Adj u) ∩ SR = SR.filter (G.Adj u) := by
        ext z; simp [and_comm]
      rw [hfilt, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [hcross_eq]
    calc x ^ (8 : ℕ) * wSum w B
        = ∑ u ∈ B, w u * x ^ (8 : ℕ) := by
            unfold wSum; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      _ ≤ ∑ u ∈ B, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hgt := ((mem_B_set G w x v R u).mp hu).2
            exact mul_le_mul_of_nonneg_left hgt.le (hw u).le
      _ ≤ ∑ u ∈ Nv, w u * wSum w (Finset.univ.filter (G.Adj u) ∩ SR) :=
            Finset.sum_le_sum_of_subset_of_nonneg (B_set_subset_nbhd G w x v R)
              fun u _ _ => mul_nonneg (hw u).le (Finset.sum_nonneg fun z _ => (hw z).le)
  have h8 : x ^ (8 : ℕ) * wSum w B ≤ 21 * C * x ^ (2 : ℕ) * nbhdWeight G w v := by
    have h1 := mul_le_mul_of_nonneg_left hgx_le (by linarith : 0 ≤ C)
    linarith
  rw [le_div_iff₀ (pow_pos hxpos 6)]
  have h2 : x ^ (2 : ℕ) * (wSum w B * x ^ (6 : ℕ)) ≤ x ^ (2 : ℕ) * (21 * C * nbhdWeight G w v) := by
    have hl : x ^ (2 : ℕ) * (wSum w B * x ^ (6 : ℕ)) = x ^ (8 : ℕ) * wSum w B := by ring
    have hr : x ^ (2 : ℕ) * (21 * C * nbhdWeight G w v) = 21 * C * x ^ (2 : ℕ) * nbhdWeight G w v := by
      ring
    linarith
  exact le_of_mul_le_mul_left h2 (pow_pos hxpos 2)
private lemma bad_center_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (v : V) :
    (∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v (Nat.ceil x) then
        w u * commonWeight G w u v else 0) ≤
      (E_const C / x ^ (4 : ℕ)) * nbhdTriSum G w v := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set B := B_set G w x v R
  set Nv := Finset.univ.filter (G.Adj v)
  have hlhs_eq :
      (∑ u : V, if G.Adj u v ∧ u ∈ B then w u * commonWeight G w u v else 0) =
        crossMass G w B Nv := by
    have h1 :
        (∑ u : V, if G.Adj u v ∧ u ∈ B then w u * commonWeight G w u v else 0) =
          ∑ u ∈ B, w u * commonWeight G w u v := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hu
      exact ((mem_B_set G w x v R u).mp hu).1.symm
    rw [h1]
    unfold crossMass commonWeight
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    have h2 :
        ∑ z ∈ Nv, (if G.Adj u z then w u * w z else 0) =
          ∑ z : V, if G.Adj v z then (if G.Adj u z then w u * w z else 0) else 0 :=
      Finset.sum_filter (G.Adj v) (fun z => if G.Adj u z then w u * w z else 0)
    rw [h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases huvz : G.Adj u z <;> by_cases hvz : G.Adj v z <;> simp [huvz, hvz]
  rw [hlhs_eq]
  by_cases hv : ∃ u, G.Adj v u
  · obtain ⟨u₀, hvu₀⟩ := hv
    have hsv_ge : x⁻¹ ≤ nbhdWeight G w v :=
      (hComm v u₀ hvu₀).trans (commonWeight_le_nbhdWeight G w hw v u₀)
    have hhv_ge : nbhdWeight G w v / x ≤ nbhdTriSum G w v := by
      unfold nbhdTriSum nbhdWeight
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hvu : G.Adj v u
      · rw [ite_eq_left hvu, ite_eq_left hvu, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hComm v u hvu) (hw u).le
      · simp [hvu]
    have hB_le : wSum w B ≤ 21 * C * nbhdWeight G w v / x ^ (6 : ℕ) :=
      wSum_B_set_le G w hw hC hx hCM hNbhd hComm v ⟨u₀, hvu₀⟩
    have hB_nn : 0 ≤ wSum w B := Finset.sum_nonneg fun u _ => (hw u).le
    have hB_exp : wSum w B ≤ Real.exp x := by
      calc wSum w B ≤ wSum w Nv :=
            Finset.sum_le_sum_of_subset_of_nonneg (B_set_subset_nbhd G w x v R)
              fun u _ _ => (hw u).le
        _ = nbhdWeight G w v := wSum_nbhd_eq_nbhdWeight G w v
        _ ≤ Real.exp x := hNbhd v
    have hNv_exp : wSum w Nv ≤ Real.exp x := by
      rw [wSum_nbhd_eq_nbhdWeight]
      exact hNbhd v
    have hcm2 : crossMass G w B Nv ≤ C * gx x (wSum w B) :=
      hCM x (by linarith) B Nv hB_exp hNv_exp
    have hgx2 : gx x (wSum w B) ≤ 2 * x * (wSum w B + Real.exp (-x)) := by
      have h1 := gx_le_two_mul_x_mul_max hB_nn (by linarith : 1 ≤ x)
      have hmax : max (wSum w B) (Real.exp (-x)) ≤ wSum w B + Real.exp (-x) :=
        max_le (by linarith [Real.exp_pos (-x)]) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hmax (by linarith))
    have h2Cx_nn : 0 ≤ 2 * C * x := by positivity
    have htermA :
        2 * C * x * wSum w B ≤ (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have hx_ne : x ≠ 0 := hxpos.ne'
      have h1 := mul_le_mul_of_nonneg_left hB_le h2Cx_nn
      have h2 :
          2 * C * x * (21 * C * nbhdWeight G w v / x ^ (6 : ℕ)) =
            (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
        field_simp
        ring
      linarith
    have htermB :
        2 * C * x * Real.exp (-x) ≤ (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have hexp7 := exp_neg_le_inv_pow_seven hx
      have hx_ne : x ≠ 0 := hxpos.ne'
      calc 2 * C * x * Real.exp (-x)
          ≤ 2 * C * x * (x ^ (7 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left hexp7 h2Cx_nn
        _ = (2 * C / x ^ (4 : ℕ)) * (x⁻¹ / x) := by field_simp
        _ ≤ (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsv_ge hxpos.le)
              (div_nonneg (by linarith) (pow_nonneg hxpos.le 4))
    have hE_nonneg : 0 ≤ E_const C / x ^ (4 : ℕ) := by
      unfold E_const
      exact div_nonneg (by nlinarith) (pow_nonneg hxpos.le 4)
    have hcomb :
        crossMass G w B Nv ≤ (E_const C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
      have h1 : C * gx x (wSum w B) ≤ 2 * C * x * wSum w B + 2 * C * x * Real.exp (-x) := by
        have := mul_le_mul_of_nonneg_left hgx2 (by linarith : 0 ≤ C)
        linarith
      have hE_split :
          (E_const C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) =
            (42 * C ^ (2 : ℕ) / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) +
              (2 * C / x ^ (4 : ℕ)) * (nbhdWeight G w v / x) := by
        unfold E_const; ring
      linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_left hhv_ge hE_nonneg)
  · push Not at hv
    have hB_empty : B = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      intro hu
      exact hv u ((mem_B_set G w x v R u).mp hu).1
    have hcross0 : crossMass G w B Nv = 0 := by simp [crossMass, hB_empty]
    have htri_nn : 0 ≤ nbhdTriSum G w v := by
      unfold nbhdTriSum
      refine Finset.sum_nonneg fun u _ => ?_
      split_ifs
      · exact mul_nonneg (hw u).le (commonWeight_nonneg G w hw v u)
      · exact le_rfl
    have hE_nonneg : 0 ≤ E_const C / x ^ (4 : ℕ) := by
      unfold E_const
      exact div_nonneg (by nlinarith) (pow_nonneg hxpos.le 4)
    rw [hcross0]
    exact mul_nonneg hE_nonneg htri_nn
private lemma weightedEntropy_K_walk_le_x {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v) (j : ℕ) :
    weightedEntropy w (K_walk G w u j v) ≤ x := by
  have hsupp : ∀ y : V, 0 < K_walk G w u j v y → y ∈ Finset.univ.filter (G.Adj u) := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (K_walk_support G w hy).2⟩
  obtain ⟨hpos, hle⟩ :=
    weightedEntropy_le_log_weight (K_walk_isProbVec G w hw hx hComm huv j) hw hsupp
  have hsum_eq : ∑ y ∈ Finset.univ.filter (G.Adj u), w y = nbhdWeight G w u :=
    wSum_nbhd_eq_nbhdWeight G w u
  rw [hsum_eq] at hpos hle
  calc weightedEntropy w (K_walk G w u j v)
      ≤ Real.log (nbhdWeight G w u) := hle
    _ ≤ Real.log (Real.exp x) := Real.log_le_log hpos (hNbhd u)
    _ = x := Real.log_exp x
private lemma weightedEntropy_K_walk_good_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 32 ≤ x)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {u v : V} (huv : G.Adj u v)
    (hgood : u ∉ B_set G w x v (Nat.ceil x)) :
    weightedEntropy w (K_walk G w u (Nat.ceil x) v) ≤
      Real.log 2 + 8 * Real.log x + ((Nat.ceil x : ℕ) : ℝ) / x ^ (3 : ℕ) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  set α := {y : V // G.Adj u y}
  let w' : α → ℝ := fun y => w y.1
  let a' : α → ℝ := fun y => K_walk G w u R v y.1
  let D' : Finset α := Finset.univ.filter (fun y : α => y.1 ∈ S_set G w x v R)
  have hsum_sub_filter : ∀ (f : V → ℝ),
      ∑ y : α, f y.1 = ∑ y ∈ Finset.univ.filter (G.Adj u), f y := fun f =>
    Finset.sum_bij (fun (y : α) _ => y.1)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsum_sub : ∀ (f : V → ℝ), (∀ y, ¬ G.Adj u y → f y = 0) →
      ∑ y : α, f y.1 = ∑ y : V, f y := fun f hf => by
    rw [hsum_sub_filter]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj u) f]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y => ¬ G.Adj u y), f y = 0 :=
      Finset.sum_eq_zero fun y hy => hf y (Finset.mem_filter.mp hy).2
    linarith
  have ha' : IsProbVec a' := by
    refine ⟨fun y => K_walk_nonneg G w hw u R v y.1, ?_⟩
    have h1 := hsum_sub (K_walk G w u R v) fun y hy => K_walk_eq_zero_of_not_adj_right G w hy R v
    rw [h1]
    exact (K_walk_isProbVec G w hw hxpos hComm huv R).2
  have hent_eq : weightedEntropy w' a' = weightedEntropy w (K_walk G w u R v) := by
    unfold weightedEntropy
    exact hsum_sub (fun y => K_walk G w u R v y * Real.log (w y / K_walk G w u R v y))
      fun y hy => by rw [K_walk_eq_zero_of_not_adj_right G w hy R v, zero_mul]
  have hWAll : ∑ y : α, w' y ≤ Real.exp x := by
    have h1 : ∑ y : α, w' y = nbhdWeight G w u := by
      change ∑ y : α, w y.1 = nbhdWeight G w u
      rw [hsum_sub_filter, ← wSum_nbhd_eq_nbhdWeight]
      rfl
    rw [h1]
    exact hNbhd u
  have hWD : ∑ y ∈ D', w' y ≤ x ^ (8 : ℕ) := by
    have h1 : ∑ y ∈ D', w' y = wSum w (Finset.univ.filter (G.Adj u) ∩ S_set G w x v R) := by
      dsimp only [D', w']
      rw [Finset.sum_filter]
      have hsub :
          ∑ y : α, (if y.1 ∈ S_set G w x v R then w y.1 else 0) =
            ∑ y ∈ Finset.univ.filter (G.Adj u), if y ∈ S_set G w x v R then w y else 0 :=
        hsum_sub_filter (fun y => if y ∈ S_set G w x v R then w y else 0)
      rw [hsub, ← Finset.sum_filter]
      unfold wSum
      congr 1
    rw [h1]
    rw [mem_B_set] at hgood
    push Not at hgood
    exact hgood huv.symm
  have hδ_le : ∑ y ∈ D'ᶜ, a' y ≤ (R : ℝ) / x ^ (4 : ℕ) := by
    have h1 :
        ∑ y ∈ D'ᶜ, a' y =
          ∑ y : V, if y ∉ S_set G w x v R then K_walk G w u R v y else 0 := by
      have hc : D'ᶜ = Finset.univ.filter (fun y : α => y.1 ∉ S_set G w x v R) := by
        ext y; simp [D']
      rw [hc, Finset.sum_filter]
      exact hsum_sub (fun y => if y ∉ S_set G w x v R then K_walk G w u R v y else 0)
        fun y hy => by
          rw [K_walk_eq_zero_of_not_adj_right G w hy R v]
          simp
    rw [h1]
    exact K_walk_escape_mass_le G w hw hxpos hNbhd hComm u v R
  have hsplit := weightedEntropy_split_le ha' (fun y => hw y.1)
    (pow_pos hxpos 8) (Real.exp_pos x) hWD hWAll
  rw [hent_eq, Real.log_pow, Real.log_exp] at hsplit
  set δ := ∑ y ∈ D'ᶜ, a' y
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun y _ => ha'.1 y
  have hlogx_nn : 0 ≤ Real.log x := by linarith [three_le_log_of_ge_32 hx]
  have hterm1 : (1 - δ) * ((8 : ℕ) * Real.log x) ≤ 8 * Real.log x := by
    push_cast
    nlinarith
  have hterm2 : δ * x ≤ (R : ℝ) / x ^ (3 : ℕ) := by
    calc δ * x ≤ ((R : ℝ) / x ^ (4 : ℕ)) * x := mul_le_mul_of_nonneg_right hδ_le hxpos.le
      _ = (R : ℝ) / x ^ (3 : ℕ) := by
          have hx_ne : x ≠ 0 := hxpos.ne'
          field_simp
  linarith
theorem avgWalkEntropy_le_A_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    avgWalkEntropy G w (Nat.ceil x) ≤ A_const C * Real.log x := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  set R := Nat.ceil x
  set c0 := Real.log 2 + 8 * Real.log x + (R : ℝ) / x ^ (3 : ℕ)
  have hc0_nn : 0 ≤ c0 := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogx : 0 ≤ Real.log x := by linarith [three_le_log_of_ge_32 hx]
    have hR : 0 ≤ (R : ℝ) / x ^ (3 : ℕ) := div_nonneg (Nat.cast_nonneg R) (pow_nonneg hxpos.le 3)
    linarith
  have hpt : ∀ u v : V, G.Adj u v →
      weightedEntropy w (K_walk G w u R v) ≤
        c0 + (if u ∈ B_set G w x v R then x else 0) := fun u v huv => by
    by_cases hbad : u ∈ B_set G w x v R
    · rw [ite_eq_left hbad]
      have := weightedEntropy_K_walk_le_x G w hw hxpos hNbhd hComm huv R
      linarith
    · rw [ite_eq_right hbad, add_zero]
      exact weightedEntropy_K_walk_good_le G w hw hx hNbhd hComm huv hbad
  have hsum_le :
      (∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u R v)
          else 0) ≤
        c0 * (6 * triMass G w) +
          x * ∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0 := by
    have h1 :
        (∑ u : V, ∑ v : V,
            if G.Adj u v then
              w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u R v)
            else 0) ≤
          ∑ u : V, ∑ v : V,
            ((if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
              (if G.Adj u v ∧ u ∈ B_set G w x v R then
                w u * w v * commonWeight G w u v * x else 0)) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
          mul_nonneg (mul_nonneg (hw u).le (hw v).le) (commonWeight_nonneg G w hw u v)
        have hmul := mul_le_mul_of_nonneg_left (hpt u v huv) hwt_nn
        by_cases hbad : u ∈ B_set G w x v R
        · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left ⟨huv, hbad⟩]
          rw [ite_eq_left hbad] at hmul
          linarith
        · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_right (fun h => hbad h.2), add_zero]
          rw [ite_eq_right hbad, add_zero] at hmul
          exact hmul
      · simp [huv]
    have hsplit :
        (∑ u : V, ∑ v : V,
            ((if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
              (if G.Adj u v ∧ u ∈ B_set G w x v R then
                w u * w v * commonWeight G w u v * x else 0))) =
        (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ B_set G w x v R then
            w u * w v * commonWeight G w u v * x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
    have hpart1 :
        (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * c0 else 0) =
          c0 * (6 * triMass G w) := by
      have h6T :
          6 * triMass G w =
            ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
        have := sum_edge_commonWeight_eq G w
        linarith
      rw [h6T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hpart2 :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ u ∈ B_set G w x v R then
            w u * w v * commonWeight G w u v * x else 0) =
          x * ∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    linarith
  have hbad_sum :
      (∑ v : V, w v *
          ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0) ≤
        (E_const C / x ^ (4 : ℕ)) * (6 * triMass G w) := by
    calc (∑ v : V, w v *
            ∑ u : V, if G.Adj u v ∧ u ∈ B_set G w x v R then w u * commonWeight G w u v else 0)
        ≤ ∑ v : V, w v * ((E_const C / x ^ (4 : ℕ)) * nbhdTriSum G w v) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left
              (bad_center_mass_le G w hw hC hx hCM hNbhd hComm v) (hw v).le
      _ = (E_const C / x ^ (4 : ℕ)) * ∑ v : V, w v * nbhdTriSum G w v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = (E_const C / x ^ (4 : ℕ)) * (6 * triMass G w) := by rw [sum_nbhdTriSum_eq G w]
  have havg_le : avgWalkEntropy G w R ≤ c0 + E_const C / x ^ (3 : ℕ) := by
    unfold avgWalkEntropy
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h6Tpos]
    have hmul := mul_le_mul_of_nonneg_left hbad_sum hxpos.le
    have hsimp :
        x * ((E_const C / x ^ (4 : ℕ)) * (6 * triMass G w)) =
          (E_const C / x ^ (3 : ℕ)) * (6 * triMass G w) := by
      have hx_ne : x ≠ 0 := hxpos.ne'
      field_simp
    linarith
  have hlog_ge : 3 ≤ Real.log x := three_le_log_of_ge_32 hx
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one
  have hx2 : x ^ (2 : ℕ) ≥ 32 * 32 := by nlinarith
  have hx3 : x ^ (3 : ℕ) ≥ 32 * x ^ (2 : ℕ) := by
    have : x ^ (3 : ℕ) = x * x ^ (2 : ℕ) := by ring
    nlinarith
  have hR_le : (R : ℝ) / x ^ (3 : ℕ) ≤ 1 := by
    have hR_ub : (R : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    rw [div_le_one (pow_pos hxpos 3)]
    nlinarith
  have hE_le : E_const C / x ^ (3 : ℕ) ≤ E_const C * Real.log x := by
    have hE_nn : 0 ≤ E_const C := by unfold E_const; nlinarith
    have hinv : 1 / x ^ (3 : ℕ) ≤ Real.log x := by
      have h1 : 1 / x ^ (3 : ℕ) ≤ 1 := by
        rw [div_le_one (pow_pos hxpos 3)]
        nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left hinv hE_nn
    simpa [div_eq_mul_inv] using this
  have hfinal : c0 + E_const C / x ^ (3 : ℕ) ≤ A_const C * Real.log x := by
    unfold A_const
    dsimp only [c0]
    linarith
  exact havg_le.trans hfinal
private lemma avgTriTV_le_two_mul_avgQTV {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    avgTriTV G w j ≤
      2 * ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have hinner : ∀ u v : V,
      (∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
        else 0) ≤
      2 * ∑ z : V, if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0 := fun u v => by
    by_cases huv : G.Adj u v
    · have hcpos : 0 < commonWeight G w u v := lt_of_lt_of_le (inv_pos.mpr hx) (hComm u v huv)
      have hP_weight : ∀ z : V,
          (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) =
            w u * w v * commonWeight G w u v * P_step G w u v z := fun z => by
        unfold P_step
        by_cases hvz : G.Adj v z <;> by_cases huz : G.Adj u z
        · simp only [huv, hvz, huz, and_self, ↓reduceIte]
          have hcne : commonWeight G w u v ≠ 0 := hcpos.ne'
          field_simp
        · simp [huv, hvz, huz]
        · simp [huv, hvz, huz]
        · simp [huv, hvz, huz]
      have htri :
          (∑ z : V, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
            else 0) ≤
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) +
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have hwt_eq :
            (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
              else 0) =
            w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u j z) := by
          have := hP_weight z
          by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
          · rw [ite_eq_left h] at this ⊢
            rw [← this]
          · rw [ite_eq_right h] at this ⊢
            rw [← this, zero_mul]
        rw [hwt_eq, ← mul_add]
        have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v * P_step G w u v z :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (hw u).le (hw v).le) hcpos.le)
            (P_step_nonneg G w hw u v z)
        have hd := tvDist_triangle (K_walk G w u j v) (K_walk G w u (j + 1) v) (K_walk G w u j z)
        rw [tvDist_comm (K_walk G w u (j + 1) v) (K_walk G w u j z)] at hd
        exact mul_le_mul_of_nonneg_left hd hwt_nn
      have hfirst :
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) =
          ∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v) := by
        have hl :
            (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
                tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v)) =
              w u * w v * commonWeight G w u v * (∑ z : V, P_step G w u v z) *
                tvDist (K_walk G w u j v) (K_walk G w u (j + 1) v) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hl, (P_step_isProbVec G w hw hx hComm huv).2, mul_one]
        have hr :
            (∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
                tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
              ∑ z : V, if v = z then
                w u * w v * commonWeight G w u v *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0 :=
          Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        rw [hr]
        simp
      have hcombine :
          (∑ z : V, w u * w v * commonWeight G w u v * (if v = z then (1 : ℝ) else 0) *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) +
          (∑ z : V, w u * w v * commonWeight G w u v * P_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)) =
          2 * ∑ z : V, if G.Adj u v then
              w u * w v * commonWeight G w u v * Q_step G w u v z *
                tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
            else 0 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Q_step, ite_eq_left huv]
        split_ifs <;> ring
      linarith
    · simp [huv]
  unfold avgTriTV
  calc (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
          (if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
          else 0)
      ≤ (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
          (2 * ∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
          else 0) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hinner u v)
          (by positivity)
    _ = 2 * ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z *
              tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
          else 0) := by
        have hpull :
            (∑ u : V, ∑ v : V, 2 * ∑ z : V, if G.Adj u v then
                w u * w v * commonWeight G w u v * Q_step G w u v z *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0) =
            2 * ∑ u : V, ∑ v : V, ∑ z : V, if G.Adj u v then
                w u * w v * commonWeight G w u v * Q_step G w u v z *
                  tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
              else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
        rw [hpull]
        ring
private lemma avgQTV_le_sqrt_entropy_inc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) :
    ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v then
        w u * w v * commonWeight G w u v * Q_step G w u v z *
          tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
      else 0) ≤
    Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) := by
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hx hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  let μQ : V × V × V → ℝ := fun t =>
    (1 / (6 * triMass G w)) *
      (if G.Adj t.1 t.2.1 then
        w t.1 * w t.2.1 * commonWeight G w t.1 t.2.1 * Q_step G w t.1 t.2.1 t.2.2
      else 0)
  let d : V × V × V → ℝ := fun t =>
    tvDist (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)
  have hμQ_nn : ∀ t : V × V × V, 0 ≤ μQ t := fun t => by
    dsimp only [μQ]
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (hw t.1).le (hw t.2.1).le) (commonWeight_nonneg G w hw t.1 t.2.1))
        (Q_step_nonneg G w hw t.1 t.2.1 t.2.2)
    · exact le_rfl
  have hμQ_sum : ∑ t : V × V × V, μQ t = 1 := by
    simp only [μQ, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hinner : ∀ u v : V,
        (∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z else 0) =
          if G.Adj u v then w u * w v * commonWeight G w u v else 0 := fun u v => by
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, ← Finset.mul_sum, (Q_step_isProbVec G w hw hx hComm huv).2,
          mul_one]
      · simp [huv]
    have hsum :
        (∑ u : V, ∑ v : V, ∑ z : V, if G.Adj u v then
            w u * w v * commonWeight G w u v * Q_step G w u v z else 0) = 6 * triMass G w := by
      simp_rw [hinner]
      have := sum_edge_commonWeight_eq G w
      linarith
    rw [hsum]
    field_simp
  have hlhs_eq :
      ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v then
          w u * w v * commonWeight G w u v * Q_step G w u v z *
            tvDist (K_walk G w u j z) (K_walk G w u (j + 1) v)
        else 0) = ∑ t : V × V × V, μQ t * d t := by
    simp only [μQ, d, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hrhs_eq :
      avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j =
        ∑ t : V × V × V, μQ t * klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
    rw [avgWalkEntropy_sub_eq_avgKL G w hw hx hComm j]
    simp only [μQ, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun t : V × V × V => Real.sqrt (μQ t))
    (fun t : V × V × V => Real.sqrt (μQ t) * d t)
  have hleft_cs :
      ∑ t : V × V × V, Real.sqrt (μQ t) * (Real.sqrt (μQ t) * d t) =
        ∑ t : V × V × V, μQ t * d t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hμQ_nn t)]
  have hsq1 : ∑ t : V × V × V, Real.sqrt (μQ t) ^ (2 : ℕ) = 1 := by
    calc ∑ t : V × V × V, Real.sqrt (μQ t) ^ (2 : ℕ)
        = ∑ t : V × V × V, μQ t := Finset.sum_congr rfl fun t _ => Real.sq_sqrt (hμQ_nn t)
      _ = 1 := hμQ_sum
  have hsq2 :
      ∑ t : V × V × V, (Real.sqrt (μQ t) * d t) ^ (2 : ℕ) ≤
        ∑ t : V × V × V, μQ t * klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμQ_nn t)]
    rcases (hμQ_nn t).eq_or_lt with hμ0 | hμpos
    · rw [← hμ0]; simp
    · have huv : G.Adj t.1 t.2.1 := by
        by_contra h
        simp [μQ, h] at hμpos
      have hqpos : 0 < Q_step G w t.1 t.2.1 t.2.2 := by
        by_contra h
        push Not at h
        have hq0 : Q_step G w t.1 t.2.1 t.2.2 = 0 :=
          le_antisymm h (Q_step_nonneg G w hw t.1 t.2.1 t.2.2)
        simp [μQ, huv, hq0] at hμpos
      have huz : G.Adj t.1 t.2.2 := by
        by_contra h
        rw [Q_step_eq_zero_of_not_adj_right G w h t.2.1] at hqpos
        exact lt_irrefl 0 hqpos
      have hp_z := K_walk_isProbVec G w hw hx hComm huz j
      have hp_v := K_walk_isProbVec G w hw hx hComm huv (j + 1)
      have hab : ∀ y, 0 < K_walk G w t.1 j t.2.2 y → 0 < K_walk G w t.1 (j + 1) t.2.1 y :=
        fun y hy => K_walk_succ_pos_of_pos G w hw hqpos hy
      have htv_le : d t ≤ Real.sqrt (klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)) :=
        tvDist_le_sqrt_klDiv hp_z hp_v hab
      have hkl_nn : 0 ≤ klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) :=
        klDiv_nonneg hp_z hp_v hab
      have hd_sq : d t ^ (2 : ℕ) ≤ klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) := by
        calc d t ^ (2 : ℕ)
            ≤ Real.sqrt (klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (tvDist_nonneg _ _) htv_le 2
          _ = klDiv (K_walk G w t.1 j t.2.2) (K_walk G w t.1 (j + 1) t.2.1) :=
              Real.sq_sqrt hkl_nn
      exact mul_le_mul_of_nonneg_left hd_sq hμpos.le
  rw [hlhs_eq, hrhs_eq]
  rw [hleft_cs, hsq1, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans hsq2)
theorem exists_smooth_walk_index
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    ∃ j : ℕ, j < Nat.ceil x ∧
      avgWalkEntropy G w j ≤ A_const C * Real.log x ∧
      avgTriTV G w j ≤ B_const C * Real.sqrt (Real.log x / x) := by
  have hxpos : 0 < x := by linarith
  set R := Nat.ceil x
  have hR_ge_x : x ≤ (R : ℝ) := Nat.le_ceil x
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le hxpos hR_ge_x
    exact Nat.cast_pos.mp this
  have htele :
      ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) =
        avgWalkEntropy G w R - avgWalkEntropy G w 0 :=
    Finset.sum_range_sub (avgWalkEntropy G w) R
  have hHR := avgWalkEntropy_le_A_const G w hw hC hx hCM hEdge hNbhd hComm
  have hH0 := avgWalkEntropy_ge_neg_log G w hw hxpos hEdge hComm 0
  have hsum_le :
      ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
        (A_const C + 1) * Real.log x := by
    linarith
  have hex :
      ∃ j ∈ Finset.range R,
        (R : ℝ) * (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          (A_const C + 1) * Real.log x := by
    by_contra h
    push Not at h
    have hgt :
        ∑ _j ∈ Finset.range R, ((A_const C + 1) * Real.log x / (R : ℝ)) <
          ∑ j ∈ Finset.range R, (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hR_pos.ne') fun j hj => ?_
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hR_pos)]
      have := h j hj
      linarith
    have hconst :
        ∑ _j ∈ Finset.range R, ((A_const C + 1) * Real.log x / (R : ℝ)) =
          (A_const C + 1) * Real.log x := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR_pos).ne'
      field_simp
    linarith
  obtain ⟨j, hj_mem, hj_bound⟩ := hex
  have hj_lt : j < R := Finset.mem_range.mp hj_mem
  have hinc_nn : 0 ≤ avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j := by
    linarith [avgWalkEntropy_mono G w hw hxpos hEdge hComm j]
  have hinc_le :
      avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j ≤
        (A_const C + 1) * (Real.log x / x) := by
    have hxmul :
        x * (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          (A_const C + 1) * Real.log x :=
      (mul_le_mul_of_nonneg_right hR_ge_x hinc_nn).trans hj_bound
    rw [mul_div_assoc', le_div_iff₀ hxpos]
    linarith
  have hHj_le : avgWalkEntropy G w j ≤ A_const C * Real.log x :=
    (avgWalkEntropy_mono_le G w hw hxpos hEdge hComm hj_lt.le).trans hHR
  have hTV_le : avgTriTV G w j ≤ B_const C * Real.sqrt (Real.log x / x) := by
    have h1 := avgTriTV_le_two_mul_avgQTV G w hw hxpos hEdge hComm j
    have h2 := avgQTV_le_sqrt_entropy_inc G w hw hxpos hEdge hComm j
    have hA_nn : 0 ≤ A_const C + 1 := by
      unfold A_const E_const
      nlinarith
    have h3 :
        Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j) ≤
          Real.sqrt (A_const C + 1) * Real.sqrt (Real.log x / x) := by
      calc Real.sqrt (avgWalkEntropy G w (j + 1) - avgWalkEntropy G w j)
          ≤ Real.sqrt ((A_const C + 1) * (Real.log x / x)) := Real.sqrt_le_sqrt hinc_le
        _ = Real.sqrt (A_const C + 1) * Real.sqrt (Real.log x / x) := Real.sqrt_mul hA_nn _
    unfold B_const
    linarith
  exact ⟨j, hj_lt, hHj_le, hTV_le⟩
end Erdos620.AEKS

namespace Erdos620.AEKS
noncomputable def a_const (C : ℝ) : ℝ := 6 * (B_const C + A_const C + 2)
noncomputable def X_thresh (C : ℝ) : ℝ := max 32 ((16 * a_const C) ^ (4 : ℕ))
noncomputable def C_tri (C : ℝ) : ℝ := 2 * (1 + Real.exp (X_thresh C) / 3)
lemma C_tri_nonneg {C : ℝ} : 0 ≤ C_tri C := by
  unfold C_tri
  have h : 0 ≤ Real.exp (X_thresh C) := (Real.exp_pos _).le
  linarith
private lemma A_const_nonneg {C : ℝ} (hC : 1 ≤ C) : 0 ≤ A_const C := by
  unfold A_const E_const
  nlinarith
private lemma B_const_nonneg {C : ℝ} : 0 ≤ B_const C := by
  unfold B_const
  positivity
private lemma a_const_pos {C : ℝ} (hC : 1 ≤ C) : 0 < a_const C := by
  unfold a_const
  have hA := A_const_nonneg hC
  have hB := B_const_nonneg (C := C)
  linarith
private lemma one_le_log_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hxge : Real.exp 1 ≤ x := by linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hxge
private lemma sqrt_log_div_le_log_div_sqrt {x : ℝ} (hx : 32 ≤ x) :
    Real.sqrt (Real.log x / x) ≤ Real.log x / Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
    refine Real.sqrt_le_iff.mpr ⟨hlog0, ?_⟩
    nlinarith
  rw [Real.sqrt_div hlog0]
  exact div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg x)
private lemma two_mul_a_const_log_div_sqrt_le_half {C t : ℝ} (hC : 1 ≤ C)
    (ht : X_thresh C ≤ t) :
    2 * a_const C * (Real.log t / Real.sqrt t) ≤ 1 / 2 := by
  have ha_pos : 0 < a_const C := a_const_pos hC
  have ht32 : 32 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := by linarith
  have hpow_le : (16 * a_const C) ^ (4 : ℕ) ≤ t := le_trans (le_max_right _ _) ht
  set u : ℝ := t ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos ht_pos _
  have hu4 : u ^ (4 : ℕ) = t := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hu2 : Real.sqrt t = u ^ (2 : ℕ) := by
    rw [← hu4, show u ^ (4 : ℕ) = (u ^ (2 : ℕ)) ^ (2 : ℕ) by ring, Real.sqrt_sq (sq_nonneg u)]
  have hlog_t : Real.log t = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hu_ge : 16 * a_const C ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hu_pos.le ?_
    rw [hu4]
    exact hpow_le
  have hdiv : Real.log t / Real.sqrt t ≤ 4 / u := by
    rw [hlog_t, hu2]
    have h1 : 4 * Real.log u / u ^ (2 : ℕ) ≤ 4 * u / u ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
    have h2 : 4 * u / u ^ (2 : ℕ) = 4 / u := by
      have hune : u ≠ 0 := hu_pos.ne'
      field_simp
    linarith
  calc 2 * a_const C * (Real.log t / Real.sqrt t)
      ≤ 2 * a_const C * (4 / u) := mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = (8 * a_const C) / u := by ring
    _ ≤ (8 * a_const C) / (16 * a_const C) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hu_ge
    _ = 1 / 2 := by
        have hne : a_const C ≠ 0 := ha_pos.ne'
        field_simp
        norm_num
private lemma log_div_sqrt_sq_le_half {t : ℝ} (ht : 32 ≤ t) :
    Real.log (t ^ (2 : ℕ)) / Real.sqrt (t ^ (2 : ℕ)) ≤ (1 / 2 : ℝ) * (Real.log t / Real.sqrt t) := by
  have ht_pos : 0 < t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hlog_nn : 0 ≤ Real.log t := by linarith [one_le_log_of_ge_32 ht]
  have hsqrt_ge4 : 4 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht_pos.le]
    linarith
  have hlog_sq : Real.log (t ^ (2 : ℕ)) = 2 * Real.log t := by
    rw [Real.log_pow]
    norm_num
  have hsqrt_sq : Real.sqrt (t ^ (2 : ℕ)) = Real.sqrt t * Real.sqrt t := by
    rw [Real.sqrt_sq ht_pos.le, Real.mul_self_sqrt ht_pos.le]
  rw [hlog_sq, hsqrt_sq]
  have heq : 2 * Real.log t / (Real.sqrt t * Real.sqrt t) =
      (2 / Real.sqrt t) * (Real.log t / Real.sqrt t) := by
    ring
  rw [heq]
  have h2div : 2 / Real.sqrt t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_right h2div (div_nonneg hlog_nn hsqrt_pos.le)
private lemma commonWeight_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u v : V) :
    0 ≤ commonWeight G w u v := by
  unfold commonWeight
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact hw z
  · exact le_rfl
private lemma edgeMass_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ edgeMass G w := by
  unfold edgeMass
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  split_ifs
  · exact mul_nonneg (hw u) (hw v)
  · exact le_rfl
private lemma triMass_nonneg' {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ triMass G w := by
  unfold triMass
  refine mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => ?_)
  split_ifs
  · exact mul_nonneg (mul_nonneg (hw u) (hw v)) (hw z)
  · exact le_rfl
private lemma K_walk_eq_zero_of_not_adj_left' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {u v : V} (h : ¬ G.Adj u v) (j : ℕ) (y : V) : K_walk G w u j v y = 0 := by
  rcases (K_walk_nonneg G w hw u j v y).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exact (h (K_walk_support G w hpos).1).elim
theorem inadmissible_prob_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hx : 32 ≤ x)
    (hEdge : ∃ u v, G.Adj u v)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    {j : ℕ} (hHj : avgWalkEntropy G w j ≤ A_const C * Real.log x) :
    (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
      (if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) ≤
    (A_const C + 1) * Real.log x / (Real.sqrt x + Real.log x) := by
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hdenom_pos : 0 < Real.sqrt x + Real.log x := by
    have := Real.sqrt_pos.mpr hxpos
    linarith
  have hswap : ∀ u : V,
      (∑ v : V, if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) =
      (∑ v : V, if G.Adj u v then
        w u * w v * commonWeight G w u v *
          (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
            K_walk G w u j v y else 0)
      else 0) := fun u => by
    have hL :
        (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              K_walk G w u j v y else 0)
        else 0) =
        ∑ v : V, ∑ y : V,
          if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
            w u * (w v * commonWeight G w u v * K_walk G w u j v y)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · rw [ite_eq_right huv]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [K_walk_eq_zero_of_not_adj_left' G w hw huv j y]
        split_ifs <;> ring
    have hR :
        (∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v *
            (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
              K_walk G w u j v y else 0)
        else 0) =
        ∑ v : V, ∑ y : V,
          if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
            w u * (w v * commonWeight G w u v * K_walk G w u j v y)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · rw [ite_eq_right huv]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [K_walk_eq_zero_of_not_adj_left' G w hw huv j y]
        split_ifs <;> ring
    rw [hL, hR]
    calc ∑ v : V, ∑ y : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w v * commonWeight G w u v * K_walk G w u j v y)
            else 0)
        = ∑ v : V, ∑ y : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w y * commonWeight G w u y * K_walk G w u j y v)
            else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by
              rw [K_walk_reversible G w hxpos hComm u j v y]
      _ = ∑ y : V, ∑ v : V,
            (if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
              w u * (w y * commonWeight G w u y * K_walk G w u j y v)
            else 0) := Finset.sum_comm
  have hrow : ∀ u v : V, G.Adj u v →
      (Real.sqrt x + Real.log x) *
        (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
          K_walk G w u j v y else 0) ≤
      weightedEntropy w (K_walk G w u j v) + Real.log x := by
    intro u v huv
    have hp := K_walk_isProbVec G w hw hxpos hComm huv j
    have hdens := K_walk_le_mul_weight G w hw hxpos hComm u j v
    have hRHS_eq :
        weightedEntropy w (K_walk G w u j v) + Real.log x =
          ∑ y : V, K_walk G w u j v y * (Real.log (w y / K_walk G w u j v y) + Real.log x) := by
      unfold weightedEntropy
      calc (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) + Real.log x
          = (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) +
              (∑ y : V, K_walk G w u j v y) * Real.log x := by rw [hp.2, one_mul]
        _ = (∑ y : V, K_walk G w u j v y * Real.log (w y / K_walk G w u j v y)) +
              ∑ y : V, K_walk G w u j v y * Real.log x := by rw [Finset.sum_mul]
        _ = ∑ y : V, K_walk G w u j v y * (Real.log (w y / K_walk G w u j v y) + Real.log x) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.mul_sum, hRHS_eq]
    refine Finset.sum_le_sum fun y _ => ?_
    set q := K_walk G w u j v y
    have hq_nn : 0 ≤ q := hp.1 y
    rcases hq_nn.eq_or_lt with hq0 | hqpos
    · rw [← hq0]
      simp
    · have hinv : x⁻¹ ≤ w y / q := by
        rw [inv_eq_one_div, div_le_div_iff₀ hxpos hqpos]
        linarith [hdens y]
      have hlog_ge : -Real.log x ≤ Real.log (w y / q) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hxpos) hinv
      by_cases hbad : q < w y * Real.exp (-Real.sqrt x)
      · rw [ite_eq_left hbad]
        have hexp_lt : Real.exp (Real.sqrt x) < w y / q := by
          rw [lt_div_iff₀ hqpos]
          have h1 := mul_lt_mul_of_pos_right hbad (Real.exp_pos (Real.sqrt x))
          have h2 : w y * Real.exp (-Real.sqrt x) * Real.exp (Real.sqrt x) = w y := by
            rw [mul_assoc, ← Real.exp_add]
            simp
          linarith
        have hlog_gt : Real.sqrt x < Real.log (w y / q) := by
          calc Real.sqrt x = Real.log (Real.exp (Real.sqrt x)) := (Real.log_exp _).symm
            _ < Real.log (w y / q) := Real.log_lt_log (Real.exp_pos _) hexp_lt
        have hmul := mul_le_mul_of_nonneg_left (show Real.sqrt x + Real.log x ≤
          Real.log (w y / q) + Real.log x by linarith) hqpos.le
        linarith
      · rw [ite_eq_right hbad, mul_zero]
        exact mul_nonneg hqpos.le (by linarith)
  have h6T_eq :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v else 0 := by
    have := sum_edge_commonWeight_eq G w
    linarith
  have hmul_le :
      (Real.sqrt x + Real.log x) *
        ((1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
          if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) ≤
      avgWalkEntropy G w j + Real.log x := by
    simp_rw [hswap]
    have hsum_le :
        (Real.sqrt x + Real.log x) *
          (∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) ≤
        (∑ u : V, ∑ v : V, if G.Adj u v then
          w u * w v * commonWeight G w u v * weightedEntropy w (K_walk G w u j v) else 0) +
        (6 * triMass G w) * Real.log x := by
      rw [h6T_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases huv : G.Adj u v
      · simp only [ite_eq_left huv]
        have hwt_nn : 0 ≤ w u * w v * commonWeight G w u v :=
          mul_nonneg (mul_nonneg (hw u).le (hw v).le)
            (commonWeight_nonneg' G (fun z => (hw z).le) u v)
        have h1 := mul_le_mul_of_nonneg_left (hrow u v huv) hwt_nn
        linarith
      · simp [huv]
    unfold avgWalkEntropy
    have hscale := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (6 * triMass G w) by positivity)
    have hcancel : (1 / (6 * triMass G w)) * ((6 * triMass G w) * Real.log x) = Real.log x := by
      have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
      field_simp
    have hLHS_eq :
        (1 / (6 * triMass G w)) * ((Real.sqrt x + Real.log x) *
          ∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) =
        (Real.sqrt x + Real.log x) * ((1 / (6 * triMass G w)) *
          ∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * commonWeight G w u v *
              (∑ y : V, if K_walk G w u j v y < w y * Real.exp (-Real.sqrt x) then
                K_walk G w u j v y else 0)
          else 0) := by ring
    rw [hLHS_eq, mul_add, hcancel] at hscale
    exact hscale
  rw [le_div_iff₀ hdenom_pos]
  linarith
private def prodLaw {V : Type*} [Fintype V]
    (ν : V → (V → V) → ℝ) (Y : V → V → V) : ℝ :=
  ∏ u : V, ν u (Y u)
private lemma prodLaw_isProbVec {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → (V → V) → ℝ} (hν : ∀ u, IsProbVec (ν u)) :
    IsProbVec (prodLaw ν) := by
  refine ⟨fun Y => Finset.prod_nonneg fun u _ => (hν u).1 (Y u), ?_⟩
  change ∑ Y : V → V → V, ∏ u : V, ν u (Y u) = 1
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun u _ => (hν u).2
private lemma sum_prodLaw_single {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → (V → V) → ℝ} (hν : ∀ u, IsProbVec (ν u))
    (u₀ : V) (g : (V → V) → ℝ) :
    ∑ Y : V → V → V, prodLaw ν Y * g (Y u₀) = ∑ f : V → V, ν u₀ f * g f := by
  have hpt : ∀ Y : V → V → V,
      prodLaw ν Y * g (Y u₀) =
        ∏ u : V, if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u) := fun Y => by
    unfold prodLaw
    rw [← Finset.mul_prod_erase Finset.univ (fun u => ν u (Y u)) (Finset.mem_univ u₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun u => if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) (Finset.mem_univ u₀)]
    simp only [↓reduceIte]
    have herase :
        ∏ u ∈ Finset.univ.erase u₀, (if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) =
          ∏ u ∈ Finset.univ.erase u₀, ν u (Y u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hu).1]
    rw [herase]
    ring
  calc ∑ Y : V → V → V, prodLaw ν Y * g (Y u₀)
      = ∑ Y : V → V → V, ∏ u : V, (if u = u₀ then ν u (Y u) * g (Y u) else ν u (Y u)) :=
          Finset.sum_congr rfl fun Y _ => hpt Y
    _ = ∏ u : V, ∑ f : V → V, (if u = u₀ then ν u f * g f else ν u f) :=
          (Fintype.prod_sum (fun u f => if u = u₀ then ν u f * g f else ν u f)).symm
    _ = ∏ u : V, (if u = u₀ then ∑ f : V → V, ν u₀ f * g f else 1) := by
          refine Finset.prod_congr rfl fun u _ => ?_
          by_cases hu : u = u₀
          · subst hu; simp
          · simp [hu, (hν u).2]
    _ = ∑ f : V → V, ν u₀ f * g f := by simp
private lemma sum_marginal_apply {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {ν : (I → J) → ℝ} {p : I → J → ℝ}
    (hmarg : ∀ i y, (∑ f : I → J, if f i = y then ν f else 0) = p i y)
    (i : I) (h : J → ℝ) :
    ∑ f : I → J, ν f * h (f i) = ∑ y : J, p i y * h y := by
  symm
  calc ∑ y : J, p i y * h y
      = ∑ y : J, (∑ f : I → J, if f i = y then ν f else 0) * h y :=
          Finset.sum_congr rfl fun y _ => by rw [hmarg i y]
    _ = ∑ y : J, ∑ f : I → J, (if f i = y then ν f * h y else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    _ = ∑ f : I → J, ∑ y : J, (if f i = y then ν f * h y else 0) := Finset.sum_comm
    _ = ∑ f : I → J, ν f * h (f i) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp
private lemma exists_le_of_expectation_le {α : Type*} [Fintype α]
    {ν : α → ℝ} (hν : IsProbVec ν) {φ : α → ℝ} {B : ℝ}
    (havg : ∑ a : α, ν a * φ a ≤ B) : ∃ a : α, φ a ≤ B := by
  by_contra h
  push Not at h
  have hex_pos : ∃ a₁ : α, 0 < ν a₁ := by
    by_contra h0
    push Not at h0
    have hzero : ∑ a : α, ν a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (h0 a) (hν.1 a)
    linarith [hν.2]
  obtain ⟨a₁, ha₁⟩ := hex_pos
  have hdiff_nn : ∀ a : α, 0 ≤ ν a * (φ a - B) := fun a =>
    mul_nonneg (hν.1 a) (sub_nonneg.mpr (h a).le)
  have hdiff_pos : 0 < ν a₁ * (φ a₁ - B) := mul_pos ha₁ (sub_pos.mpr (h a₁))
  have hsum_pos : 0 < ∑ a : α, ν a * (φ a - B) :=
    lt_of_lt_of_le hdiff_pos (Finset.single_le_sum (fun a _ => hdiff_nn a) (Finset.mem_univ a₁))
  have hsum_eq : ∑ a : α, ν a * (φ a - B) = (∑ a : α, ν a * φ a) - B := by
    calc ∑ a : α, ν a * (φ a - B)
        = ∑ a : α, (ν a * φ a - ν a * B) := Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a : α, ν a * φ a) - ∑ a : α, ν a * B := by rw [Finset.sum_sub_distrib]
      _ = (∑ a : α, ν a * φ a) - (∑ a : α, ν a) * B := by rw [Finset.sum_mul]
      _ = (∑ a : α, ν a * φ a) - B := by rw [hν.2, one_mul]
  linarith
private def splitGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (x : ℝ) (j : ℕ) (Y : V → V → V) : SimpleGraph (V × V) where
  Adj a b :=
    G.Adj a.1 b.1 ∧
    a.2 = Y a.1 b.1 ∧
    b.2 = Y b.1 a.1 ∧
    w b.1 * Real.exp (-Real.sqrt x) ≤ K_walk G w a.1 j a.2 b.1 ∧
    w a.1 * Real.exp (-Real.sqrt x) ≤ K_walk G w b.1 j b.2 a.1
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h3, h2, h5, h4⟩⟩
  loopless := ⟨fun a ⟨h1, _⟩ => G.loopless.irrefl a.1 h1⟩
private lemma splitGraph_nbhdWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {x : ℝ} (hx : 0 < x) (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v)
    (j : ℕ) (Y : V → V → V) [DecidableRel (splitGraph G w x j Y).Adj]
    (a : V × V) :
    nbhdWeight (splitGraph G w x j Y) (fun p => w p.1) a ≤ Real.exp (Real.sqrt x) := by
  rcases a with ⟨u, y⟩
  unfold nbhdWeight
  rw [Fintype.sum_prod_type]
  have hinner : ∀ v : V,
      (∑ y' : V, if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0) ≤
        Real.exp (Real.sqrt x) * K_walk G w u j y v := fun v => by
    have hsingle :
        (∑ y' : V, if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0) =
          if (splitGraph G w x j Y).Adj (u, y) (v, Y v u) then w v else 0 := by
      refine Finset.sum_eq_single (Y v u) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro y' _ hne
      rw [ite_eq_right]
      intro hadj
      exact hne hadj.2.2.1
    rw [hsingle]
    split_ifs with hadj
    · have hadm : w v * Real.exp (-Real.sqrt x) ≤ K_walk G w u j y v := hadj.2.2.2.1
      have hmul := mul_le_mul_of_nonneg_left hadm (Real.exp_pos (Real.sqrt x)).le
      have hcancel : Real.exp (Real.sqrt x) * (w v * Real.exp (-Real.sqrt x)) = w v := by
        calc Real.exp (Real.sqrt x) * (w v * Real.exp (-Real.sqrt x))
            = w v * (Real.exp (Real.sqrt x) * Real.exp (-Real.sqrt x)) := by ring
          _ = w v * 1 := by rw [← Real.exp_add]; simp
          _ = w v := mul_one _
      linarith
    · exact mul_nonneg (Real.exp_pos _).le (K_walk_nonneg G w hw u j y v)
  have hrow_sum : ∑ v : V, K_walk G w u j y v ≤ 1 := by
    by_cases huy : G.Adj u y
    · exact le_of_eq (K_walk_isProbVec G w hw hx hComm huy j).2
    · have h0 : ∑ v : V, K_walk G w u j y v = 0 :=
        Finset.sum_eq_zero fun v _ => K_walk_eq_zero_of_not_adj_left' G w hw huy j v
      linarith
  calc ∑ v : V, ∑ y' : V, (if (splitGraph G w x j Y).Adj (u, y) (v, y') then w v else 0)
      ≤ ∑ v : V, Real.exp (Real.sqrt x) * K_walk G w u j y v :=
          Finset.sum_le_sum fun v _ => hinner v
    _ = Real.exp (Real.sqrt x) * ∑ v : V, K_walk G w u j y v := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (Real.sqrt x) * 1 :=
          mul_le_mul_of_nonneg_left hrow_sum (Real.exp_pos _).le
    _ = Real.exp (Real.sqrt x) := mul_one _
private lemma splitGraph_triMass_loss_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (x : ℝ) (j : ℕ) (Y : V → V → V) [DecidableRel (splitGraph G w x j Y).Adj] :
    6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1)) ≤
      ∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z *
            ((if Y u v ≠ Y u z then (1 : ℝ) else 0) +
             (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
             (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
             (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
             (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0))
        else 0 := by
  classical
  let H' := splitGraph G w x j Y
  let Good : V × V × V → Prop := fun t =>
    let u := t.1; let v := t.2.1; let z := t.2.2
    G.Adj u v ∧ G.Adj v z ∧ G.Adj u z ∧
    Y u v = Y u z ∧ Y v u = Y v z ∧ Y z u = Y z v ∧
    w v * Real.exp (-Real.sqrt x) ≤ K_walk G w u j (Y u v) v ∧
    w u * Real.exp (-Real.sqrt x) ≤ K_walk G w v j (Y v u) u ∧
    w z * Real.exp (-Real.sqrt x) ≤ K_walk G w v j (Y v z) z ∧
    w v * Real.exp (-Real.sqrt x) ≤ K_walk G w z j (Y z v) v ∧
    w z * Real.exp (-Real.sqrt x) ≤ K_walk G w u j (Y u z) z ∧
    w u * Real.exp (-Real.sqrt x) ≤ K_walk G w z j (Y z u) u
  let Sgood : Finset (V × V × V) := Finset.univ.filter Good
  let TH' : Finset ((V × V) × (V × V) × (V × V)) :=
    Finset.univ.filter (fun q => H'.Adj q.1 q.2.1 ∧ H'.Adj q.2.1 q.2.2 ∧ H'.Adj q.1 q.2.2)
  let φ : V × V × V → (V × V) × (V × V) × (V × V) := fun t =>
    ((t.1, Y t.1 t.2.1), (t.2.1, Y t.2.1 t.1), (t.2.2, Y t.2.2 t.1))
  have hφ_inj : Set.InjOn φ (Sgood : Set (V × V × V)) := by
    intro t₁ _ t₂ _ heq
    have h1 : t₁.1 = t₂.1 := congrArg (fun q => q.1.1) heq
    have h2 : t₁.2.1 = t₂.2.1 := congrArg (fun q => q.2.1.1) heq
    have h3 : t₁.2.2 = t₂.2.2 := congrArg (fun q => q.2.2.1) heq
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hφ_sub : Sgood.image φ ⊆ TH' := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨u, v, z⟩, ht, rfl⟩
    have hg := (Finset.mem_filter.mp ht).2
    dsimp only [Good] at hg
    rcases hg with ⟨huv, hvz, huz, heq1, heq2, heq3, ha1, ha2, ha3, ha4, ha5, ha6⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact ⟨huv, rfl, rfl, ha1, ha2⟩
    · refine ⟨hvz, heq2, heq3, ?_, ?_⟩
      · simpa only [φ, heq2] using ha3
      · simpa only [φ, heq3] using ha4
    · refine ⟨huz, heq1, rfl, ?_, ha6⟩
      simpa only [φ, heq1] using ha5
  have hsurv :
      (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) ≤
        6 * triMass H' (fun p => w p.1) := by
    have hLHS :
        (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) =
          ∑ t ∈ Sgood, w t.1 * w t.2.1 * w t.2.2 := by
      simp only [Sgood, Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS :
        6 * triMass H' (fun p => w p.1) =
          ∑ q ∈ TH', w q.1.1 * w q.2.1.1 * w q.2.2.1 := by
      have h6 : 6 * triMass H' (fun p => w p.1) =
          ∑ a : V × V, ∑ b : V × V, ∑ c : V × V,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0 := by
        unfold triMass; ring
      rw [h6]
      simp only [TH', Finset.sum_filter, Fintype.sum_prod_type]
    rw [hLHS, hRHS]
    calc ∑ t ∈ Sgood, w t.1 * w t.2.1 * w t.2.2
        = ∑ q ∈ Sgood.image φ, w q.1.1 * w q.2.1.1 * w q.2.2.1 := by
            rw [Finset.sum_image hφ_inj]
      _ ≤ ∑ q ∈ TH', w q.1.1 * w q.2.1.1 * w q.2.2.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun q _ _ =>
              mul_nonneg (mul_nonneg (hw q.1.1).le (hw q.2.1.1).le) (hw q.2.2.1).le
  have h6TG :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    unfold triMass; ring
  have hdiff_le :
      6 * (triMass G w - triMass H' (fun p => w p.1)) ≤
        ∑ u : V, ∑ v : V, ∑ z : V,
          ((if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
            (if Good (u, v, z) then w u * w v * w z else 0)) := by
    have hsub :
        (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
        (∑ u : V, ∑ v : V, ∑ z : V, if Good (u, v, z) then w u * w v * w z else 0) =
        ∑ u : V, ∑ v : V, ∑ z : V,
          ((if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) -
            (if Good (u, v, z) then w u * w v * w z else 0)) := by
      simp only [← Finset.sum_sub_distrib]
    linarith
  refine hdiff_le.trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    Finset.sum_le_sum fun z _ => ?_)
  by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left htri, ite_eq_left htri]
    have hwt_nn : 0 ≤ w u * w v * w z :=
      mul_nonneg (mul_nonneg (hw u).le (hw v).le) (hw z).le
    have hnn1 : (0 : ℝ) ≤ if Y u v ≠ Y u z then 1 else 0 := by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ if Y v u ≠ Y v z then 1 else 0 := by split_ifs <;> norm_num
    have hnn3 : (0 : ℝ) ≤ if Y z u ≠ Y z v then 1 else 0 := by split_ifs <;> norm_num
    have hnn4 : (0 : ℝ) ≤ if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn5 : (0 : ℝ) ≤ if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn6 : (0 : ℝ) ≤ if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn7 : (0 : ℝ) ≤ if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn8 : (0 : ℝ) ≤ if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    have hnn9 : (0 : ℝ) ≤ if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hg : Good (u, v, z)
    · rw [ite_eq_left hg, sub_self]
      exact mul_nonneg hwt_nn (by linarith)
    · rw [ite_eq_right hg, sub_zero]
      have hge1 : (1 : ℝ) ≤
          (if Y u v ≠ Y u z then (1 : ℝ) else 0) +
          (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
          (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
          (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
          (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) := by
        by_cases c1 : Y u v ≠ Y u z
        · rw [ite_eq_left c1]; linarith
        by_cases c2 : Y v u ≠ Y v z
        · rw [ite_eq_left c2]; linarith
        by_cases c3 : Y z u ≠ Y z v
        · rw [ite_eq_left c3]; linarith
        by_cases c4 : K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c4]; linarith
        by_cases c5 : K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c5]; linarith
        by_cases c6 : K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c6]; linarith
        by_cases c7 : K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c7]; linarith
        by_cases c8 : K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c8]; linarith
        by_cases c9 : K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x)
        · rw [ite_eq_left c9]; linarith
        exfalso
        push Not at c1 c2 c3 c4 c5 c6 c7 c8 c9
        exact hg ⟨htri.1, htri.2.1, htri.2.2, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
      calc w u * w v * w z = w u * w v * w z * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 hwt_nn
  · have hng : ¬ Good (u, v, z) := fun hg => htri ⟨hg.1, hg.2.1, hg.2.2.1⟩
    simp [htri, hng]
private lemma triSum_edge_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v else 0) =
    ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * commonWeight G w u v * F u v else 0 := by
  unfold commonWeight
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · rw [ite_eq_left huv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hvz : G.Adj v z <;> by_cases huz : G.Adj u z <;> simp [huv, hvz, huz]
  · rw [ite_eq_right huv]
    exact Finset.sum_eq_zero fun z _ => by simp [huv]
private lemma triSum_swap_uv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F v u z else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun z _ => ?_
  have hiff : (G.Adj v u ∧ G.Adj u z ∧ G.Adj v z) ↔ (G.Adj u v ∧ G.Adj v z ∧ G.Adj u z) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
private lemma triSum_swap_vz {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u z v else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
  have hiff : (G.Adj u z ∧ G.Adj z v ∧ G.Adj u v) ↔ (G.Adj u v ∧ G.Adj v z ∧ G.Adj u z) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩⟩
  by_cases h : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
private lemma triSum_cycle_zuv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (F : V → V → V → ℝ) :
    (∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F z u v else 0) =
    ∑ u : V, ∑ v : V, ∑ z : V,
      if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * F u v z else 0 := by
  exact (triSum_swap_vz G w (fun a b c => F b a c)).trans (triSum_swap_uv G w F)
theorem exists_split_step
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : 32 ≤ x)
    (hCM : CrossMassBound G w C)
    (hEdge : ∃ u v, G.Adj u v)
    (hNbhd : ∀ u, nbhdWeight G w u ≤ Real.exp x)
    (hComm : ∀ u v, G.Adj u v → x⁻¹ ≤ commonWeight G w u v) :
    ∃ (H' : SimpleGraph (V × V)) (_ : DecidableRel H'.Adj),
      (∀ a b, H'.Adj a b → G.Adj a.1 b.1) ∧
      (∀ a₁ b₁ a₂ b₂, H'.Adj a₁ b₁ → H'.Adj a₂ b₂ →
        a₁.1 = a₂.1 → b₁.1 = b₂.1 → a₁ = a₂ ∧ b₁ = b₂) ∧
      (∀ a : V × V, nbhdWeight H' (fun p => w p.1) a ≤ Real.exp (Real.sqrt x)) ∧
      (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w ≤
        triMass H' (fun p => w p.1) := by
  classical
  have hxpos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_ge_32 hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hTpos : 0 < triMass G w := triMass_pos_of_edge_and_commonWeight G w hw hxpos hEdge hComm
  have h6Tpos : 0 < 6 * triMass G w := by linarith
  have : Nonempty V := by
    obtain ⟨u₀, _, _⟩ := hEdge
    exact ⟨u₀⟩
  obtain ⟨j, _, hHj, hTV⟩ := exists_smooth_walk_index G w hw hC hx hCM hEdge hNbhd hComm
  let p : V → V → V → ℝ := fun u v =>
    if G.Adj u v then K_walk G w u j v else fun y => if y = u then (1 : ℝ) else 0
  have hp : ∀ u v, IsProbVec (p u v) := fun u v => by
    dsimp only [p]
    split_ifs with huv
    · exact K_walk_isProbVec G w hw hxpos hComm huv j
    · refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp
  let ε : ℝ := Real.log x / (6 * Real.sqrt x)
  have hε : 0 < ε := by positivity
  have hex_ν : ∀ u : V, ∃ νu : (V → V) → ℝ, IsProbVec νu ∧
      (∀ v y, (∑ f : V → V, if f v = y then νu f else 0) = p u v y) ∧
      (∀ v z, (∑ f : V → V, if f v ≠ f z then νu f else 0) ≤ 2 * tvDist (p u v) (p u z) + ε) :=
    fun u => exists_shared_rejection_law (p u) (hp u) ε hε
  choose ν_fam hν_prob hν_marg hν_dis using hex_ν
  let ν : (V → V → V) → ℝ := prodLaw ν_fam
  have hν : IsProbVec ν := prodLaw_isProbVec hν_prob
  have hE_dis : ∀ u v z : V, G.Adj u v → G.Adj u z →
      (∑ Y : V → V → V, ν Y * (if Y u v ≠ Y u z then (1 : ℝ) else 0)) ≤
        2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε := by
    intro u v z huv huz
    rw [sum_prodLaw_single hν_prob u (fun f => if f v ≠ f z then (1 : ℝ) else 0)]
    have hrew :
        (∑ f : V → V, ν_fam u f * (if f v ≠ f z then (1 : ℝ) else 0)) =
          ∑ f : V → V, if f v ≠ f z then ν_fam u f else 0 :=
      Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hrew]
    have h := hν_dis u v z
    simpa [p, huv, huz] using h
  let inadmRow : V → V → ℝ := fun u v =>
    ∑ y : V, if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then
      K_walk G w u j v y else 0
  have hE_inadm : ∀ u v : V, G.Adj u v →
      (∑ Y : V → V → V, ν Y *
        (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) =
      inadmRow u v := by
    intro u v huv
    rw [sum_prodLaw_single hν_prob u
      (fun f => if K_walk G w u j (f v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)]
    rw [sum_marginal_apply (hν_marg u) v
      (fun y => if K_walk G w u j y v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)]
    dsimp only [inadmRow, p]
    rw [ite_eq_left huv]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have h6T_eq :
      6 * triMass G w =
        ∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0 := by
    unfold triMass; ring
  have hcorner_sum :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
          w u * w v * w z * (2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε)
        else 0) =
      (6 * triMass G w) * (2 * avgTriTV G w j + ε) := by
    have hsplit :
        (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * (2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε)
          else 0) =
        2 * (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
            w u * w v * w z * tvDist (K_walk G w u j v) (K_walk G w u j z)
          else 0) +
        ε * (∑ u : V, ∑ v : V, ∑ z : V,
          if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hsplit, ← h6T_eq]
    unfold avgTriTV
    have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
    field_simp
  let I_avg : ℝ :=
    (1 / (6 * triMass G w)) * ∑ u : V, ∑ v : V,
      if G.Adj u v then w u * w v * commonWeight G w u v * inadmRow u v else 0
  have hI_le : I_avg ≤ (A_const C + 1) * Real.log x / Real.sqrt x := by
    have h52 : I_avg ≤ (A_const C + 1) * Real.log x / (Real.sqrt x + Real.log x) :=
      inadmissible_prob_le G w hw hx hEdge hComm hHj
    have hnum_nn : 0 ≤ (A_const C + 1) * Real.log x :=
      mul_nonneg (by linarith [A_const_nonneg hC]) hlog_pos.le
    exact h52.trans (div_le_div_of_nonneg_left hnum_nn hsqrt_pos (by linarith))
  have hinadm_sum :
      (∑ u : V, ∑ v : V, ∑ z : V,
        if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) =
      (6 * triMass G w) * I_avg := by
    rw [triSum_edge_eq G w inadmRow]
    dsimp only [I_avg]
    have hne : 6 * triMass G w ≠ 0 := h6Tpos.ne'
    field_simp
  have hexp_loss :
      ∑ Y : V → V → V, ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1))) ≤
        (6 * triMass G w) * (3 * (2 * avgTriTV G w j + ε) + 6 * I_avg) := by
    calc ∑ Y : V → V → V,
            ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1)))
        ≤ ∑ Y : V → V → V, ν Y *
            (∑ u : V, ∑ v : V, ∑ z : V,
              if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z *
                  ((if Y u v ≠ Y u z then (1 : ℝ) else 0) +
                   (if Y v u ≠ Y v z then (1 : ℝ) else 0) +
                   (if Y z u ≠ Y z v then (1 : ℝ) else 0) +
                   (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0) +
                   (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0))
              else 0) :=
            Finset.sum_le_sum fun Y _ =>
              mul_le_mul_of_nonneg_left (splitGraph_triMass_loss_le G w hw x j Y) (hν.1 Y)
      _ = ∑ u : V, ∑ v : V, ∑ z : V,
            if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z *
                ((∑ Y, ν Y * (if Y u v ≠ Y u z then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if Y v u ≠ Y v z then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if Y z u ≠ Y z v then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w u j (Y u v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w v j (Y v u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w v j (Y v z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w z j (Y z v) v < w v * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w u j (Y u z) z < w z * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)) +
                 (∑ Y, ν Y * (if K_walk G w z j (Y z u) u < w u * Real.exp (-Real.sqrt x) then (1 : ℝ) else 0)))
            else 0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
            · simp only [ite_eq_left htri]
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun Y _ => ?_
              ring
            · simp [htri]
      _ ≤ ∑ u : V, ∑ v : V, ∑ z : V,
            if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
              w u * w v * w z *
                ((2 * tvDist (K_walk G w u j v) (K_walk G w u j z) + ε) +
                 (2 * tvDist (K_walk G w v j u) (K_walk G w v j z) + ε) +
                 (2 * tvDist (K_walk G w z j u) (K_walk G w z j v) + ε) +
                 inadmRow u v + inadmRow v u + inadmRow v z +
                 inadmRow z v + inadmRow u z + inadmRow z u)
            else 0 := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun z _ => ?_
            by_cases htri : G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
            · rw [ite_eq_left htri, ite_eq_left htri]
              rcases htri with ⟨huv, hvz, huz⟩
              have hwt_nn : 0 ≤ w u * w v * w z :=
                mul_nonneg (mul_nonneg (hw u).le (hw v).le) (hw z).le
              have d1 := hE_dis u v z huv huz
              have d2 := hE_dis v u z huv.symm hvz
              have d3 := hE_dis z u v huz.symm hvz.symm
              have i1 := hE_inadm u v huv
              have i2 := hE_inadm v u huv.symm
              have i3 := hE_inadm v z hvz
              have i4 := hE_inadm z v hvz.symm
              have i5 := hE_inadm u z huz
              have i6 := hE_inadm z u huz.symm
              exact mul_le_mul_of_nonneg_left (by linarith) hwt_nn
            · simp [htri]
      _ = (6 * triMass G w) * (3 * (2 * avgTriTV G w j + ε) + 6 * I_avg) := by
            let D : V → V → V → ℝ := fun a b c => 2 * tvDist (K_walk G w a j b) (K_walk G w a j c) + ε
            have hdecomp :
                (∑ u : V, ∑ v : V, ∑ z : V,
                  if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                    w u * w v * w z *
                      (D u v z + D v u z + D z u v +
                       inadmRow u v + inadmRow v u + inadmRow v z +
                       inadmRow z v + inadmRow u z + inadmRow z u)
                  else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D v u z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D z u v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v u else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z v else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u z else 0) +
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z u else 0) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun z _ => ?_
              split_ifs <;> ring
            change (∑ u : V, ∑ v : V, ∑ z : V,
              if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then
                w u * w v * w z *
                  (D u v z + D v u z + D z u v +
                   inadmRow u v + inadmRow v u + inadmRow v z +
                   inadmRow z v + inadmRow u z + inadmRow z u)
              else 0) = _
            rw [hdecomp]
            have hc2 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D v u z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) :=
              triSum_swap_uv G w D
            have hc3 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D z u v else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * D u v z else 0) :=
              triSum_cycle_zuv G w D
            have hi2 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v u else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_swap_uv G w (fun a b _ => inadmRow a b)
            have hi3 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow v z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) := by
              rw [triSum_swap_uv G w (fun a b c => inadmRow a c)]
              exact triSum_swap_vz G w (fun a b _ => inadmRow a b)
            have hi4 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z v else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              (triSum_swap_uv G w (fun a b c => inadmRow c b)).symm.trans
                (triSum_cycle_zuv G w (fun a b _ => inadmRow a b))
            have hi5 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u z else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_swap_vz G w (fun a b _ => inadmRow a b)
            have hi6 : (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow z u else 0) =
                (∑ u, ∑ v, ∑ z, if G.Adj u v ∧ G.Adj v z ∧ G.Adj u z then w u * w v * w z * inadmRow u v else 0) :=
              triSum_cycle_zuv G w (fun a b _ => inadmRow a b)
            rw [hc2, hc3, hi2, hi3, hi4, hi5, hi6, hcorner_sum, hinadm_sum]
            ring
  have hrate :
      3 * (2 * avgTriTV G w j + ε) + 6 * I_avg ≤ a_const C * Real.log x / Real.sqrt x := by
    have hTV' : avgTriTV G w j ≤ B_const C * (Real.log x / Real.sqrt x) :=
      hTV.trans (mul_le_mul_of_nonneg_left (sqrt_log_div_le_log_div_sqrt hx) B_const_nonneg)
    have hlog_div_nn : 0 ≤ Real.log x / Real.sqrt x := div_nonneg hlog_pos.le hsqrt_pos.le
    unfold a_const
    dsimp only [ε]
    have hε_eq : 3 * (Real.log x / (6 * Real.sqrt x)) = (1 / 2 : ℝ) * (Real.log x / Real.sqrt x) := by
      ring
    have h6B : 6 * avgTriTV G w j ≤ 6 * B_const C * (Real.log x / Real.sqrt x) := by linarith
    have h6I : 6 * I_avg ≤ 6 * (A_const C + 1) * (Real.log x / Real.sqrt x) := by
      have : (A_const C + 1) * Real.log x / Real.sqrt x = (A_const C + 1) * (Real.log x / Real.sqrt x) := by ring
      linarith
    have hhead : (6 * B_const C + 1 / 2 + 6 * (A_const C + 1)) * (Real.log x / Real.sqrt x) ≤
        6 * (B_const C + A_const C + 2) * (Real.log x / Real.sqrt x) := by
      nlinarith
    have hrhs_eq :
        6 * (B_const C + A_const C + 2) * (Real.log x / Real.sqrt x) =
          6 * (B_const C + A_const C + 2) * Real.log x / Real.sqrt x := by ring
    linarith
  have hexp_bound :
      ∑ Y : V → V → V, ν Y * (6 * (triMass G w - triMass (splitGraph G w x j Y) (fun p => w p.1))) ≤
        (6 * triMass G w) * (a_const C * Real.log x / Real.sqrt x) :=
    hexp_loss.trans (mul_le_mul_of_nonneg_left hrate h6Tpos.le)
  obtain ⟨Y₀, hY₀⟩ := exists_le_of_expectation_le hν hexp_bound
  refine ⟨splitGraph G w x j Y₀, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact hab.1
  · intro a₁ b₁ a₂ b₂ h₁ h₂ ha hb
    refine ⟨Prod.ext ha ?_, Prod.ext hb ?_⟩
    · rw [h₁.2.1, h₂.2.1, ha, hb]
    · rw [h₁.2.2.1, h₂.2.2.1, ha, hb]
  · intro a
    exact splitGraph_nbhdWeight_le G w hw hxpos hComm j Y₀ a
  · linarith
theorem exists_reduction_step
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ) (hw : ∀ v, 0 < w v)
    {C x : ℝ} (hC : 1 ≤ C) (hx : X_thresh C < x)
    (hCM : CrossMassBound G w C)
    (hNbhd : ∀ v, nbhdWeight G w v ≤ Real.exp x) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj) (w' : Fin m → ℝ),
      (∀ v, 0 < w' v) ∧
      CrossMassBound G' w' C ∧
      edgeMass G' w' ≤ edgeMass G w ∧
      (∀ v, nbhdWeight G' w' v ≤ Real.exp (Real.sqrt x)) ∧
      (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w - edgeMass G w / x ≤
        triMass G' w' := by
  have hx32 : 32 ≤ x := le_trans (le_max_left _ _) hx.le
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := by linarith [one_le_log_of_ge_32 hx32]
  have hrate_nn : 0 ≤ a_const C * Real.log x / Real.sqrt x := by
    have := (a_const_pos hC).le
    have := Real.sqrt_nonneg x
    positivity
  have hrate_le : a_const C * Real.log x / Real.sqrt x ≤ 1 / 4 := by
    have h := two_mul_a_const_log_div_sqrt_le_half hC hx.le
    have heq : 2 * a_const C * (Real.log x / Real.sqrt x) =
        2 * (a_const C * Real.log x / Real.sqrt x) := by ring
    linarith
  have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  obtain ⟨H, instH, hH_le, hH_comm, hH_tri, _, hH_cm_fn⟩ :=
    exists_peeled_subgraph G w hw_nn (inv_nonneg.mpr hxpos.le)
  have hH_cm : CrossMassBound H w C := hH_cm_fn C hCM
  have hH_nbhd : ∀ v, nbhdWeight H w v ≤ Real.exp x := fun v => by
    have hle : nbhdWeight H w v ≤ nbhdWeight G w v := by
      unfold nbhdWeight
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hHu : H.Adj v u
      · rw [ite_eq_left hHu, ite_eq_left (hH_le hHu)]
      · rw [ite_eq_right hHu]
        split_ifs
        · exact hw_nn u
        · exact le_rfl
    exact hle.trans (hNbhd v)
  by_cases hEdge : ∃ u v, H.Adj u v
  · 
    obtain ⟨H', instH', hmap, hinj, hNbhd', hTri'⟩ :=
      exists_split_step H w hw hC hx32 hH_cm hEdge hH_nbhd hH_comm
    let m : ℕ := Fintype.card (Fin n × Fin n)
    let e : (Fin n × Fin n) ≃ Fin m := Fintype.equivFin (Fin n × Fin n)
    let G' : SimpleGraph (Fin m) := H'.comap e.symm
    let instG' : DecidableRel G'.Adj := fun i j => instH' (e.symm i) (e.symm j)
    let π : Fin m → Fin n := fun i => (e.symm i).1
    let w' : Fin m → ℝ := fun i => w (π i)
    have hmapG : ∀ i j, G'.Adj i j → G.Adj (π i) (π j) := fun i j hij =>
      hH_le (hmap (e.symm i) (e.symm j) hij)
    have hinjG : ∀ i₁ j₁ i₂ j₂, G'.Adj i₁ j₁ → G'.Adj i₂ j₂ →
        π i₁ = π i₂ → π j₁ = π j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ h₁ h₂ hi hj
      have hpair := hinj (e.symm i₁) (e.symm j₁) (e.symm i₂) (e.symm j₂) h₁ h₂ hi hj
      exact ⟨e.symm.injective hpair.1, e.symm.injective hpair.2⟩
    have hG'_nbhd : ∀ i : Fin m, nbhdWeight G' w' i ≤ Real.exp (Real.sqrt x) := fun i => by
      have heq : nbhdWeight G' w' i = nbhdWeight H' (fun p => w p.1) (e.symm i) := by
        unfold nbhdWeight
        exact Equiv.sum_comp e.symm (fun p => if H'.Adj (e.symm i) p then w p.1 else 0)
      rw [heq]
      exact hNbhd' (e.symm i)
    have hG'_tri : triMass G' w' = triMass H' (fun p => w p.1) := by
      unfold triMass
      congr 1
      have h1 : ∀ a b : Fin n × Fin n,
          (∑ k : Fin m,
            if H'.Adj a b ∧ H'.Adj b (e.symm k) ∧ H'.Adj a (e.symm k) then
              w a.1 * w b.1 * w (e.symm k).1 else 0) =
          (∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0) :=
        fun a b => Equiv.sum_comp e.symm
          (fun c => if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
      have h2 : ∀ a : Fin n × Fin n,
          (∑ j : Fin m, ∑ k : Fin m,
            if H'.Adj a (e.symm j) ∧ H'.Adj (e.symm j) (e.symm k) ∧ H'.Adj a (e.symm k) then
              w a.1 * w (e.symm j).1 * w (e.symm k).1 else 0) =
          (∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0) := fun a => by
        simp_rw [h1 a]
        exact Equiv.sum_comp e.symm
          (fun b => ∑ c : Fin n × Fin n,
            if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
      change (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        if H'.Adj (e.symm i) (e.symm j) ∧ H'.Adj (e.symm j) (e.symm k) ∧
          H'.Adj (e.symm i) (e.symm k) then
          w (e.symm i).1 * w (e.symm j).1 * w (e.symm k).1 else 0) = _
      simp_rw [h2]
      exact Equiv.sum_comp e.symm
        (fun a => ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
          if H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj a c then w a.1 * w b.1 * w c.1 else 0)
    refine ⟨m, G', instG', w', fun i => hw (π i),
      crossMassBound_of_dirEdgeInj G G' w hw_nn π hmapG hinjG hCM,
      edgeMass_le_of_dirEdgeInj G G' w hw_nn π hmapG hinjG,
      hG'_nbhd, ?_⟩
    rw [hG'_tri]
    have hcoeff_nn : 0 ≤ 1 - a_const C * Real.log x / Real.sqrt x := by linarith
    have hcoeff_le1 : 1 - a_const C * Real.log x / Real.sqrt x ≤ 1 := by linarith
    have hem_div_nn : 0 ≤ edgeMass G w / x := div_nonneg (edgeMass_nonneg' G hw_nn) hxpos.le
    have hH_tri' : triMass G w - edgeMass G w / x ≤ triMass H w := by
      have : x⁻¹ * edgeMass G w = edgeMass G w / x := by ring
      linarith
    calc (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w - edgeMass G w / x
        ≤ (1 - a_const C * Real.log x / Real.sqrt x) * triMass G w -
            (1 - a_const C * Real.log x / Real.sqrt x) * (edgeMass G w / x) := by nlinarith
      _ = (1 - a_const C * Real.log x / Real.sqrt x) * (triMass G w - edgeMass G w / x) := by ring
      _ ≤ (1 - a_const C * Real.log x / Real.sqrt x) * triMass H w :=
            mul_le_mul_of_nonneg_left hH_tri' hcoeff_nn
      _ ≤ triMass H' (fun p => w p.1) := hTri'
  · 
    push Not at hEdge
    have htriH0 : triMass H w = 0 := by
      unfold triMass
      have h0 : ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          (if H.Adj u v ∧ H.Adj v z ∧ H.Adj u z then w u * w v * w z else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => by
          simp [hEdge u v]
      rw [h0, mul_zero]
    have htriG_le : triMass G w ≤ edgeMass G w / x := by
      have : x⁻¹ * edgeMass G w = edgeMass G w / x := by ring
      linarith
    have hw_eq : (fun a : Fin 0 => w (Fin.elim0 a)) = Fin.elim0 := by
      funext a; exact Fin.elim0 a
    have hG0_cm : CrossMassBound (⊥ : SimpleGraph (Fin 0)) Fin.elim0 C := by
      rw [← hw_eq]
      exact crossMassBound_of_dirEdgeInj G (⊥ : SimpleGraph (Fin 0)) w hw_nn Fin.elim0
        (fun a _ _ => Fin.elim0 a) (fun a _ _ _ _ _ _ _ => Fin.elim0 a) hCM
    have hG0_em : edgeMass (⊥ : SimpleGraph (Fin 0)) Fin.elim0 ≤ edgeMass G w := by
      rw [← hw_eq]
      exact edgeMass_le_of_dirEdgeInj G (⊥ : SimpleGraph (Fin 0)) w hw_nn Fin.elim0
        (fun a _ _ => Fin.elim0 a) (fun a _ _ _ _ _ _ _ => Fin.elim0 a)
    refine ⟨0, (⊥ : SimpleGraph (Fin 0)), inferInstance, Fin.elim0,
      fun v => Fin.elim0 v, hG0_cm, hG0_em, fun v => Fin.elim0 v, ?_⟩
    have htri0 : triMass (⊥ : SimpleGraph (Fin 0)) Fin.elim0 = 0 := by
      unfold triMass; simp
    rw [htri0]
    have htriG_nn : 0 ≤ triMass G w := triMass_nonneg' G hw_nn
    nlinarith
private noncomputable def stepSeq (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | i + 1 => Real.sqrt (stepSeq x₀ i)
private lemma stepSeq_ge_one {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (i : ℕ) : 1 ≤ stepSeq x₀ i := by
  induction i with
  | zero => exact hx₀
  | succ i ih =>
    change 1 ≤ Real.sqrt (stepSeq x₀ i)
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
private lemma stepSeq_pow {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (i : ℕ) :
    (stepSeq x₀ i) ^ (2 ^ i) = x₀ := by
  induction i with
  | zero => simp [stepSeq]
  | succ i ih =>
    have hnn : 0 ≤ stepSeq x₀ i := by linarith [stepSeq_ge_one hx₀ i]
    calc (stepSeq x₀ (i + 1)) ^ (2 ^ (i + 1))
        = (Real.sqrt (stepSeq x₀ i)) ^ (2 * 2 ^ i) := by rw [pow_succ']; rfl
      _ = ((Real.sqrt (stepSeq x₀ i)) ^ (2 : ℕ)) ^ (2 ^ i) := pow_mul _ _ _
      _ = (stepSeq x₀ i) ^ (2 ^ i) := by rw [Real.sq_sqrt hnn]
      _ = x₀ := ih
private lemma stepSeq_reverse {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (j : ℕ) :
    ∀ r ≤ j, stepSeq x₀ (j - r) = (stepSeq x₀ j) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hr' : r ≤ j := Nat.le_of_succ_le hr
    have hsub : j - r = (j - (r + 1)) + 1 := by omega
    have hnn : 0 ≤ stepSeq x₀ (j - (r + 1)) := by
      linarith [stepSeq_ge_one hx₀ (j - (r + 1))]
    have hih := ih hr'
    rw [hsub] at hih
    calc stepSeq x₀ (j - (r + 1))
        = (Real.sqrt (stepSeq x₀ (j - (r + 1)))) ^ (2 : ℕ) := (Real.sq_sqrt hnn).symm
      _ = (stepSeq x₀ ((j - (r + 1)) + 1)) ^ (2 : ℕ) := rfl
      _ = ((stepSeq x₀ j) ^ (2 ^ r)) ^ (2 : ℕ) := by rw [hih]
      _ = (stepSeq x₀ j) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]
private lemma exists_stepSeq_le {x₀ X : ℝ} (hx₀ : 1 ≤ x₀) (hX : 2 ≤ X) :
    ∃ k : ℕ, stepSeq x₀ k ≤ X := by
  let k : ℕ := Nat.ceil x₀
  refine ⟨k, ?_⟩
  by_contra hgt
  push Not at hgt
  have h2lt : (2 : ℝ) < stepSeq x₀ k := lt_of_le_of_lt hX hgt
  have hpow_lt : (2 : ℝ) ^ (2 ^ k) < x₀ := by
    rw [← stepSeq_pow hx₀ k]
    exact pow_lt_pow_left₀ h2lt (by norm_num) (pow_ne_zero k (by norm_num))
  have hk_lt_nat : k < 2 ^ (2 ^ k) := lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hk_lt_nat
  have hx₀_le : x₀ ≤ (k : ℝ) := Nat.le_ceil x₀
  linarith
private lemma log_div_sqrt_pow_two_pow_le {y : ℝ} (hy : 32 ≤ y) (r : ℕ) :
    Real.log (y ^ (2 ^ r)) / Real.sqrt (y ^ (2 ^ r)) ≤
      (1 / 2 : ℝ) ^ r * (Real.log y / Real.sqrt y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hyr : 32 ≤ y ^ (2 ^ r) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      calc (32 : ℝ) ≤ y := hy
        _ = y ^ (1 : ℕ) := (pow_one y).symm
        _ ≤ y ^ (2 ^ r) := pow_le_pow_right₀ (by linarith) h1
    have hpow : y ^ (2 ^ (r + 1)) = (y ^ (2 ^ r)) ^ (2 : ℕ) := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    calc Real.log ((y ^ (2 ^ r)) ^ (2 : ℕ)) / Real.sqrt ((y ^ (2 ^ r)) ^ (2 : ℕ))
        ≤ (1 / 2 : ℝ) * (Real.log (y ^ (2 ^ r)) / Real.sqrt (y ^ (2 ^ r))) :=
            log_div_sqrt_sq_le_half hyr
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (Real.log y / Real.sqrt y)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1) * (Real.log y / Real.sqrt y) := by rw [pow_succ']; ring
private lemma inv_pow_two_pow_le {y : ℝ} (hy : 32 ≤ y) (r : ℕ) :
    1 / (y ^ (2 ^ r)) ≤ (1 / 2 : ℝ) ^ r * (1 / y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hyr : 32 ≤ y ^ (2 ^ r) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      calc (32 : ℝ) ≤ y := hy
        _ = y ^ (1 : ℕ) := (pow_one y).symm
        _ ≤ y ^ (2 ^ r) := pow_le_pow_right₀ (by linarith) h1
    have hpow : y ^ (2 ^ (r + 1)) = (y ^ (2 ^ r)) ^ (2 : ℕ) := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    have hstep : 1 / (y ^ (2 ^ r)) ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * (1 / (y ^ (2 ^ r))) := by
      have hyr_pos : 0 < y ^ (2 ^ r) := by linarith
      rw [show (1 / (y ^ (2 ^ r)) ^ (2 : ℕ) : ℝ) = (1 / y ^ (2 ^ r)) * (1 / y ^ (2 ^ r)) by ring]
      have hhalf : 1 / y ^ (2 ^ r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hyr_pos (by norm_num)]
        linarith
      exact mul_le_mul_of_nonneg_right hhalf (div_nonneg zero_le_one hyr_pos.le)
    calc 1 / (y ^ (2 ^ r)) ^ (2 : ℕ)
        ≤ (1 / 2 : ℝ) * (1 / (y ^ (2 ^ r))) := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (1 / y)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1) * (1 / y) := by rw [pow_succ']; ring
private lemma sum_half_pow_le_two (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r ≤ 2 := by
  have hexact : ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
  linarith
private lemma one_sub_sum_le_prod_one_sub {ε : ℕ → ℝ} :
    ∀ (k : ℕ), (∀ i < k, 0 ≤ ε i ∧ ε i ≤ 1) →
      1 - ∑ i ∈ Finset.range k, ε i ≤ ∏ i ∈ Finset.range k, (1 - ε i)
  | 0, _ => by simp
  | k + 1, hε => by
    have hprev := one_sub_sum_le_prod_one_sub k (fun i hi => hε i (Nat.lt_succ_of_lt hi))
    have hk := hε k (Nat.lt_succ_self k)
    have hS_nn : 0 ≤ ∑ i ∈ Finset.range k, ε i :=
      Finset.sum_nonneg fun i hi => (hε i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right hprev (sub_nonneg.mpr hk.2)
    nlinarith
theorem triMass_le_of_crossMassBound
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ) (hw : ∀ v, 0 < w v)
    {C : ℝ} (hC : 1 ≤ C) (hCM : CrossMassBound G w C) :
    triMass G w ≤ C_tri C * edgeMass G w := by
  classical
  have hw_nn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  have hem_nn : 0 ≤ edgeMass G w := edgeMass_nonneg' G hw_nn
  have htri_nn : 0 ≤ triMass G w := triMass_nonneg' G hw_nn
  have hX32 : 32 ≤ X_thresh C := le_max_left _ _
  let x₀ : ℝ := max (X_thresh C) (Real.log (1 + ∑ v : Fin n, w v))
  have hx₀_ge_X : X_thresh C ≤ x₀ := le_max_left _ _
  have hx₀_ge_1 : 1 ≤ x₀ := by linarith
  have hNbhd0 : ∀ v : Fin n, nbhdWeight G w v ≤ Real.exp x₀ := fun v => by
    have hsum_nn : 0 ≤ ∑ u : Fin n, w u := Finset.sum_nonneg fun u _ => hw_nn u
    have h1 : nbhdWeight G w v ≤ ∑ u : Fin n, w u := by
      unfold nbhdWeight
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs
      · exact le_rfl
      · exact hw_nn u
    have h2 : 1 + ∑ u : Fin n, w u ≤ Real.exp x₀ := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + ∑ u : Fin n, w u)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    linarith
  have h_exists : ∃ k : ℕ, stepSeq x₀ k ≤ X_thresh C :=
    exists_stepSeq_le hx₀_ge_1 (by linarith)
  let k : ℕ := Nat.find h_exists
  have hk_le : stepSeq x₀ k ≤ X_thresh C := Nat.find_spec h_exists
  have hk_gt : ∀ i < k, X_thresh C < stepSeq x₀ i := fun i hi =>
    lt_of_not_ge (Nat.find_min h_exists hi)
  let f : ℝ → ℝ := fun t => Real.log t / Real.sqrt t
  have hε_bounds : ∀ i < k, 0 ≤ a_const C * f (stepSeq x₀ i) ∧
      a_const C * f (stepSeq x₀ i) ≤ 1 := fun i hi => by
    have hgt : X_thresh C < stepSeq x₀ i := hk_gt i hi
    have h32 : 32 ≤ stepSeq x₀ i := le_trans hX32 hgt.le
    have hf_nn : 0 ≤ f (stepSeq x₀ i) :=
      div_nonneg (by linarith [one_le_log_of_ge_32 h32]) (Real.sqrt_nonneg _)
    have hhalf := two_mul_a_const_log_div_sqrt_le_half hC hgt.le
    refine ⟨mul_nonneg (a_const_pos hC).le hf_nn, ?_⟩
    dsimp only [f]
    linarith
  have hsum_eps : ∑ i ∈ Finset.range k, a_const C * f (stepSeq x₀ i) ≤ 1 / 2 := by
    cases hk_eq : k with
    | zero => simp
    | succ m =>
      set y : ℝ := stepSeq x₀ m
      have hy_gt : X_thresh C < y := hk_gt m (by omega)
      have hy32 : 32 ≤ y := le_trans hX32 hy_gt.le
      have hrefl :
          ∑ i ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ i) =
            ∑ r ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ (m - r)) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun i => a_const C * f (stepSeq x₀ i)) (m + 1)).symm
      rw [hrefl]
      calc ∑ r ∈ Finset.range (m + 1), a_const C * f (stepSeq x₀ (m - r))
          = ∑ r ∈ Finset.range (m + 1), a_const C * f (y ^ (2 ^ r)) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [stepSeq_reverse hx₀_ge_1 m r hrm]
        _ ≤ ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r * (a_const C * f y) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have h1 := mul_le_mul_of_nonneg_left (log_div_sqrt_pow_two_pow_le hy32 r)
                (a_const_pos hC).le
              dsimp only [f]
              linarith
        _ = (∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r) * (a_const C * f y) :=
              (Finset.sum_mul ..).symm
        _ ≤ 2 * (a_const C * f y) := by
              have hfy_nn : 0 ≤ a_const C * f y :=
                mul_nonneg (a_const_pos hC).le
                  (div_nonneg (by linarith [one_le_log_of_ge_32 hy32]) (Real.sqrt_nonneg _))
              exact mul_le_mul_of_nonneg_right (sum_half_pow_le_two (m + 1)) hfy_nn
        _ ≤ 1 / 2 := by
              have := two_mul_a_const_log_div_sqrt_le_half hC hy_gt.le
              dsimp only [f]
              linarith
  have hsum_inv : ∑ i ∈ Finset.range k, (1 / stepSeq x₀ i) ≤ 1 := by
    cases hk_eq : k with
    | zero => simp
    | succ m =>
      set y : ℝ := stepSeq x₀ m
      have hy_gt : X_thresh C < y := hk_gt m (by omega)
      have hy32 : 32 ≤ y := le_trans hX32 hy_gt.le
      have hrefl :
          ∑ i ∈ Finset.range (m + 1), (1 / stepSeq x₀ i) =
            ∑ r ∈ Finset.range (m + 1), (1 / stepSeq x₀ (m - r)) := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun i => 1 / stepSeq x₀ i) (m + 1)).symm
      rw [hrefl]
      calc ∑ r ∈ Finset.range (m + 1), (1 / stepSeq x₀ (m - r))
          = ∑ r ∈ Finset.range (m + 1), (1 / y ^ (2 ^ r)) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [stepSeq_reverse hx₀_ge_1 m r hrm]
        _ ≤ ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r * (1 / y) :=
              Finset.sum_le_sum fun r _ => inv_pow_two_pow_le hy32 r
        _ = (∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r) * (1 / y) := (Finset.sum_mul ..).symm
        _ ≤ 2 * (1 / y) :=
              mul_le_mul_of_nonneg_right (sum_half_pow_le_two (m + 1)) (by positivity)
        _ ≤ 1 := by
              have hypos : 0 < y := by linarith
              rw [mul_one_div, div_le_one hypos]
              linarith
  have hiter : ∀ i ≤ k,
      ∃ (m : ℕ) (Gi : SimpleGraph (Fin m)) (_ : DecidableRel Gi.Adj) (wi : Fin m → ℝ),
        (∀ v, 0 < wi v) ∧
        CrossMassBound Gi wi C ∧
        edgeMass Gi wi ≤ edgeMass G w ∧
        (∀ v, nbhdWeight Gi wi v ≤ Real.exp (stepSeq x₀ i)) ∧
        (∏ j ∈ Finset.range i, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w -
          edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j)) ≤ triMass Gi wi := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨n, G, inferInstance, w, hw, hCM, le_rfl, hNbhd0, ?_⟩
      simp
    | succ i ih =>
      intro hi_le
      have hi_lt : i < k := hi_le
      obtain ⟨mi, Gi, instGi, wi, hwi, hCMi, hemi, hnbi, htrii⟩ := ih (Nat.le_of_succ_le hi_le)
      have hx_gt : X_thresh C < stepSeq x₀ i := hk_gt i hi_lt
      obtain ⟨m', G', instG', w', hw', hCM', hem', hnb', htri'⟩ :=
        exists_reduction_step Gi wi hwi hC hx_gt hCMi hnbi
      have hεi := hε_bounds i hi_lt
      have hc_nn : 0 ≤ 1 - a_const C * f (stepSeq x₀ i) := sub_nonneg.mpr hεi.2
      have hc_le1 : 1 - a_const C * f (stepSeq x₀ i) ≤ 1 := by linarith [hεi.1]
      have hSi_nn : 0 ≤ ∑ j ∈ Finset.range i, (1 / stepSeq x₀ j) :=
        Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (by linarith [stepSeq_ge_one hx₀_ge_1 j])
      have hxi_pos : 0 < stepSeq x₀ i := by linarith [stepSeq_ge_one hx₀_ge_1 i]
      refine ⟨m', G', instG', w', hw', hCM', hem'.trans hemi, hnb', ?_⟩
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 :
          (1 - a_const C * f (stepSeq x₀ i)) *
            ((∏ j ∈ Finset.range i, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w -
              edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j))) ≤
          (1 - a_const C * f (stepSeq x₀ i)) * triMass Gi wi :=
        mul_le_mul_of_nonneg_left htrii hc_nn
      have h2 : edgeMass Gi wi / stepSeq x₀ i ≤ edgeMass G w / stepSeq x₀ i :=
        div_le_div_of_nonneg_right hemi hxi_pos.le
      have h3 : (1 - a_const C * f (stepSeq x₀ i)) *
          (edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j))) ≤
          edgeMass G w * (∑ j ∈ Finset.range i, (1 / stepSeq x₀ j)) := by
        nlinarith [mul_nonneg hem_nn hSi_nn]
      have h4 : a_const C * Real.log (stepSeq x₀ i) / Real.sqrt (stepSeq x₀ i) =
          a_const C * f (stepSeq x₀ i) := by
        dsimp only [f]; ring
      rw [h4] at htri'
      have h5 : edgeMass G w * (1 / stepSeq x₀ i) = edgeMass G w / stepSeq x₀ i := by ring
      linarith
  obtain ⟨mk, Gk, instGk, wk, hwk, _, hemk, hnbk, htrik⟩ := hiter k le_rfl
  have hnbk_X : ∀ v : Fin mk, nbhdWeight Gk wk v ≤ Real.exp (X_thresh C) := fun v =>
    (hnbk v).trans (Real.exp_le_exp.mpr hk_le)
  have hupper : triMass Gk wk ≤ (Real.exp (X_thresh C) / 3) * edgeMass G w := by
    calc triMass Gk wk
        ≤ (Real.exp (X_thresh C) / 3) * edgeMass Gk wk :=
            triMass_le_of_nbhdWeight_le Gk wk (fun v => (hwk v).le) hnbk_X
      _ ≤ (Real.exp (X_thresh C) / 3) * edgeMass G w :=
            mul_le_mul_of_nonneg_left hemk (by positivity)
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - a_const C * f (stepSeq x₀ j)) := by
    have hbern := one_sub_sum_le_prod_one_sub k hε_bounds
    linarith
  have hlower : (1 / 2 : ℝ) * triMass G w - edgeMass G w ≤ triMass Gk wk := by
    have h1 : (1 / 2 : ℝ) * triMass G w ≤
        (∏ j ∈ Finset.range k, (1 - a_const C * f (stepSeq x₀ j))) * triMass G w :=
      mul_le_mul_of_nonneg_right hprod_ge htri_nn
    have h2 : edgeMass G w * (∑ j ∈ Finset.range k, (1 / stepSeq x₀ j)) ≤ edgeMass G w := by
      calc edgeMass G w * (∑ j ∈ Finset.range k, (1 / stepSeq x₀ j))
          ≤ edgeMass G w * 1 := mul_le_mul_of_nonneg_left hsum_inv hem_nn
        _ = edgeMass G w := mul_one _
    linarith
  unfold C_tri
  linarith
theorem triMass_le_of_isMaxPotF
    {r : ℕ} (hr : 2 ≤ r)
    {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (w : Fin m → ℝ) (hKr : H.CliqueFree r) (hw : IsMaxPotF H w) :
    triMass H w ≤ C_tri (16 * (r : ℝ) ^ (2 : ℕ)) * edgeMass H w := by
  have hw_pos : ∀ v, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity H hw v).1
  have hC : 1 ≤ 16 * (r : ℝ) ^ (2 : ℕ) := by
    have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hCM : CrossMassBound H w (16 * (r : ℝ) ^ (2 : ℕ)) :=
    crossMassBound_of_isMaxPotF hr H hKr hw
  exact triMass_le_of_crossMassBound H w hw_pos hC hCM
end Erdos620.AEKS

namespace Erdos620.AEKS
private lemma one_le_log_of_three_le {Δ : ℝ} (hΔ : 3 ≤ Δ) : 1 ≤ Real.log Δ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
private lemma log_le_one_add_quarter {t : ℝ} (ht : 0 < t) : Real.log t ≤ 1 + t / 4 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0 : ℝ) < 4))
  rw [Real.log_div ht.ne' (by norm_num : (4 : ℝ) ≠ 0)] at h1
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp2
  linarith
private lemma sum_mul_nbhdWeight_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ v : V, w v * nbhdWeight G w v = 2 * edgeMass G w := by
  unfold nbhdWeight edgeMass
  have h : ∑ v : V, w v * ∑ u : V, (if G.Adj v u then w u else 0) =
      ∑ v : V, ∑ u : V, (if G.Adj v u then w v * w u else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [h]
  ring
private lemma sum_nbhdWeight_eq_sum_degree_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    ∑ v : V, nbhdWeight G w v = ∑ v : V, (G.degree v : ℝ) * w v := by
  unfold nbhdWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : (∑ v : V, if G.Adj v u then w u else 0) =
      ∑ v : V, if G.Adj u v then w u else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj v u
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.symm)]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]
private lemma wSum_closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) :
    wSum w (insert v (G.neighborFinset v)) = w v + nbhdWeight G w v := by
  unfold wSum nbhdWeight
  have hv_notMem : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_insert hv_notMem]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp [SimpleGraph.mem_neighborFinset]
private lemma potF_sub_zero_on_closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) (v : V) :
    let Av : Finset V := insert v (G.neighborFinset v)
    let q : V → ℝ := fun x => if x ∈ Av then 0 else w x
    potF G w - potF G q = wSum w Av + edgeMass G (fun x => if x ∈ Av then w x else 0) := by
  intro Av q
  have hq : ∀ x : V, 0 ≤ q x := fun x => by
    dsimp [q]
    split_ifs
    · exact le_rfl
    · exact hw.1 x
  have hsub := (potF_sub_eq_of_isMaxPotF G hw hq).2
  rw [hsub]
  congr 1
  · unfold wSum
    have hfilt : (Finset.univ.filter (fun x : V => x ∈ Av)) = Av := by
      ext x; simp
    have hsum : (∑ x : V, (q x * Real.log (q x / w x) - q x + w x)) =
        ∑ x : V, (if x ∈ Av then w x else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [q]
      by_cases hx : x ∈ Av
      · simp [hx]
      · have hwx : 0 < w x := (isMaxPotF_pos_and_stationarity G hw x).1
        simp [hx, div_self hwx.ne']
    rw [hsum, ← Finset.sum_filter, hfilt]
  · unfold edgeMass
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [q]
    by_cases ha : a ∈ Av <;> by_cases hb : b ∈ Av <;> simp [ha, hb]
private lemma weighted_deletion_cost_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : IsMaxPotF G w) :
    ∑ v : V, w v * (wSum w (insert v (G.neighborFinset v)) +
      edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) ≤
    (∑ v : V, w v) + 4 * edgeMass G w + 3 * triMass G w := by
  have hw_pos : ∀ v : V, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hw_le1 : ∀ v : V, w v ≤ 1 := fun v => (isMaxPotF_pos_and_stationarity G hw v).2.1
  have hsplit :
      ∑ v : V, w v * (wSum w (insert v (G.neighborFinset v)) +
        edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) =
      (∑ v : V, w v * wSum w (insert v (G.neighborFinset v))) +
      (∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsplit]
  have hpart1 : ∑ v : V, w v * wSum w (insert v (G.neighborFinset v)) ≤
      (∑ v : V, w v) + 2 * edgeMass G w := by
    have heq : ∑ v : V, w v * wSum w (insert v (G.neighborFinset v)) =
        (∑ v : V, w v * w v) + ∑ v : V, w v * nbhdWeight G w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [wSum_closedNbhd G w v]
      ring
    rw [heq, sum_mul_nbhdWeight_eq G w]
    have hsq : ∑ v : V, w v * w v ≤ ∑ v : V, w v :=
      Finset.sum_le_sum fun v _ => by nlinarith [hw_pos v, hw_le1 v]
    linarith
  have hpart2 :
      ∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0) ≤
      2 * edgeMass G w + 3 * triMass G w := by
    have hrearr :
        ∑ v : V, w v * edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0) =
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then
            ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
              then w v * (w a * w b) else 0)
          else 0) := by
      unfold edgeMass
      have h1 :
          ∑ v : V, w v * ((1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
            if G.Adj a b then
              (if a ∈ insert v (G.neighborFinset v) then w a else 0) *
              (if b ∈ insert v (G.neighborFinset v) then w b else 0)
            else 0) =
          (1 / 2 : ℝ) * ∑ v : V, ∑ a : V, ∑ b : V,
            if G.Adj a b then
              (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
                then w v * (w a * w b) else 0)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc, mul_comm (w v) (1 / 2 : ℝ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hadj : G.Adj a b
        · simp only [hadj, ↓reduceIte]
          by_cases ha : a ∈ insert v (G.neighborFinset v) <;>
            by_cases hb : b ∈ insert v (G.neighborFinset v) <;> simp [ha, hb]
        · simp [hadj]
      rw [h1]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hadj : G.Adj a b
      · simp [hadj]
      · simp [hadj]
    rw [hrearr]
    have hinner : ∀ a b : V, G.Adj a b →
        ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
          then w v * (w a * w b) else 0) =
        w a * (w a * w b) + w b * (w a * w b) + w a * w b * commonWeight G w a b := by
      intro a b hab
      have hne : a ≠ b := G.ne_of_adj hab
      have hpt : ∀ v : V,
          (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
            then w v * (w a * w b) else 0) =
          (if v = a then w a * (w a * w b) else 0) +
          (if v = b then w b * (w a * w b) else 0) +
          (if G.Adj a v ∧ G.Adj b v then w v * (w a * w b) else 0) := by
        intro v
        by_cases hva : v = a
        · subst hva
          have ha_mem : v ∈ insert v (G.neighborFinset v) := Finset.mem_insert_self _ _
          have hb_mem : b ∈ insert v (G.neighborFinset v) :=
            Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hab)
          simp [ha_mem, hb_mem, hne]
        · by_cases hvb : v = b
          · subst hvb
            have ha_mem : a ∈ insert v (G.neighborFinset v) :=
              Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hab.symm)
            have hb_mem : v ∈ insert v (G.neighborFinset v) := Finset.mem_insert_self _ _
            simp [ha_mem, hb_mem, hne.symm]
          · have hiff : (a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)) ↔
                (G.Adj a v ∧ G.Adj b v) := by
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Ne.symm hva,
                Ne.symm hvb, false_or]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
            rw [ite_eq_right hva, ite_eq_right hvb, zero_add, zero_add, if_congr hiff rfl rfl]
      simp_rw [hpt, Finset.sum_add_distrib]
      have h1 : (∑ v : V, if v = a then w a * (w a * w b) else 0) = w a * (w a * w b) := by simp
      have h2 : (∑ v : V, if v = b then w b * (w a * w b) else 0) = w b * (w a * w b) := by simp
      have h3 : (∑ v : V, if G.Adj a v ∧ G.Adj b v then w v * (w a * w b) else 0) =
          w a * w b * commonWeight G w a b := by
        unfold commonWeight
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [h1, h2, h3]
    have hsum_eq :
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then
            ∑ v : V, (if a ∈ insert v (G.neighborFinset v) ∧ b ∈ insert v (G.neighborFinset v)
              then w v * (w a * w b) else 0)
          else 0) =
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) +
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * w b * commonWeight G w a b else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : G.Adj a b
      · simp only [hab, ↓reduceIte, hinner a b hab]
      · simp [hab]
    rw [hsum_eq, sum_edge_commonWeight_eq G w]
    have hdeg_term :
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
          (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) ≤
        2 * edgeMass G w := by
      unfold edgeMass
      have hbound :
          ∑ a : V, ∑ b : V, (if G.Adj a b then w a * (w a * w b) + w b * (w a * w b) else 0) ≤
          ∑ a : V, ∑ b : V, (if G.Adj a b then 2 * (w a * w b) else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · have hab_pos : 0 ≤ w a * w b := mul_nonneg (hw_pos a).le (hw_pos b).le
          nlinarith [hw_le1 a, hw_le1 b]
        · exact le_rfl
      have hfactor :
          ∑ a : V, ∑ b : V, (if G.Adj a b then 2 * (w a * w b) else 0) =
          2 * ∑ a : V, ∑ b : V, (if G.Adj a b then w a * w b else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      linarith
    linarith
  linarith
private lemma two_mul_edgeMass_le_weight_mul_log_delta
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {w : Fin n → ℝ} (hw : IsMaxPotF G w) {Δ : ℝ} (hΔ : 3 ≤ Δ)
    (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) :
    2 * edgeMass G w ≤ (∑ v : Fin n, w v) * Real.log Δ := by
  set W : ℝ := ∑ v : Fin n, w v
  have hw_pos : ∀ v : Fin n, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
  have hstat : ∀ v : Fin n, Real.log (1 / w v) = nbhdWeight G w v :=
    fun v => (isMaxPotF_pos_and_stationarity G hw v).2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun v _ => hw_pos v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlog_sum_ge : (n : ℝ) * Real.log ((n : ℝ) / W) ≤ ∑ v : Fin n, Real.log (1 / w v) := by
    have hpt : ∀ v : Fin n,
        Real.log ((n : ℝ) / W) - Real.log (1 / w v) ≤ ((n : ℝ) / W) * w v - 1 := fun v => by
      have hpos : 0 < ((n : ℝ) / W) * w v := mul_pos (div_pos hn_pos hW_pos) (hw_pos v)
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_mul (div_pos hn_pos hW_pos).ne' (hw_pos v).ne'] at hle
      rw [one_div, Real.log_inv]
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    have hcancel : (n : ℝ) / W * W = (n : ℝ) := div_mul_cancel₀ _ hW_pos.ne'
    linarith
  have hlog_sum_le : ∑ v : Fin n, Real.log (1 / w v) ≤ Δ * W := by
    calc ∑ v : Fin n, Real.log (1 / w v)
        = ∑ v : Fin n, nbhdWeight G w v := Finset.sum_congr rfl fun v _ => hstat v
      _ = ∑ v : Fin n, (G.degree v : ℝ) * w v := sum_nbhdWeight_eq_sum_degree_mul G w
      _ ≤ ∑ v : Fin n, Δ * w v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hdeg v) (hw_pos v).le
      _ = Δ * W := by rw [← Finset.mul_sum]
  have hnW_le_Δ : (n : ℝ) / W ≤ Δ := by
    by_contra hgt
    push Not at hgt
    have hΔ_pos : 0 < Δ := by linarith
    have h1_le : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
    have hlog_lt : Real.log Δ < Real.log ((n : ℝ) / W) := Real.log_lt_log hΔ_pos hgt
    have h1_lt : 1 < Real.log ((n : ℝ) / W) := lt_of_le_of_lt h1_le hlog_lt
    have hΔW_lt : Δ * W < (n : ℝ) := (lt_div_iff₀ hW_pos).mp hgt
    have hn_lt : (n : ℝ) < (n : ℝ) * Real.log ((n : ℝ) / W) := by nlinarith
    linarith
  have hedge_le : 2 * edgeMass G w ≤ W * Real.log ((n : ℝ) / W) := by
    have h2M : 2 * edgeMass G w = ∑ v : Fin n, w v * Real.log (1 / w v) := by
      rw [← sum_mul_nbhdWeight_eq G w]
      exact Finset.sum_congr rfl fun v _ => by rw [hstat v]
    have hpt : ∀ v : Fin n,
        w v * Real.log (1 / w v) - w v * Real.log ((n : ℝ) / W) ≤ W / (n : ℝ) - w v := fun v => by
      have hpos : 0 < W / ((n : ℝ) * w v) := div_pos hW_pos (mul_pos hn_pos (hw_pos v))
      have hle := Real.log_le_sub_one_of_pos hpos
      have hratio : W / ((n : ℝ) * w v) = (1 / w v) / ((n : ℝ) / W) := by
        field_simp [hn_pos.ne', hW_pos.ne', (hw_pos v).ne']
      rw [hratio, Real.log_div (one_div_pos.mpr (hw_pos v)).ne' (div_pos hn_pos hW_pos).ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (hw_pos v).le
      have hrhs : w v * ((1 / w v) / ((n : ℝ) / W) - 1) = W / (n : ℝ) - w v := by
        field_simp [hn_pos.ne', hW_pos.ne', (hw_pos v).ne']
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcancel : (n : ℝ) * (W / (n : ℝ)) = W := mul_div_cancel₀ _ hn_pos.ne'
    linarith
  have hlog_mono : Real.log ((n : ℝ) / W) ≤ Real.log Δ :=
    Real.log_le_log (div_pos hn_pos hW_pos) hnW_le_Δ
  exact hedge_le.trans (mul_le_mul_of_nonneg_left hlog_mono hW_pos.le)
private lemma exists_indepSet_potF_bound
    {r : ℕ} {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree r → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w) :
    ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree r → (∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) →
      ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
        ∀ w : Fin n → ℝ, IsMaxPotF G w →
          potF G w / ((3 + (3 / 2 : ℝ) * B) * Real.log Δ) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_ge : 3 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := by linarith
  have hlogΔ_ge1 : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
  have hDlog_pos : 0 < D * Real.log Δ := mul_pos hD_pos (by linarith)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hKr hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨∅, by simp [SimpleGraph.IsIndepSet], fun w _ => ?_⟩
      have hpot0 : potF G w = 0 := by
        unfold potF edgeMass
        simp
      simp [hpot0]
    · obtain ⟨w, hw⟩ := exists_isMaxPotF G
      set W : ℝ := ∑ v : Fin n, w v
      have hw_pos : ∀ v : Fin n, 0 < w v := fun v => (isMaxPotF_pos_and_stationarity G hw v).1
      have hW_pos : 0 < W :=
        Finset.sum_pos (fun v _ => hw_pos v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hsum_cost_le :
          ∑ v : Fin n, w v * (potF G w -
            potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) ≤
          W * (D * Real.log Δ) := by
        have heq :
            ∑ v : Fin n, w v * (potF G w -
              potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) =
            ∑ v : Fin n, w v * (wSum w (insert v (G.neighborFinset v)) +
              edgeMass G (fun x => if x ∈ insert v (G.neighborFinset v) then w x else 0)) :=
          Finset.sum_congr rfl fun v _ => by rw [potF_sub_zero_on_closedNbhd G hw v]
        rw [heq]
        have hstep1 := weighted_deletion_cost_sum_le G hw
        have htri := hTri G w hKr hw
        have h2M := two_mul_edgeMass_le_weight_mul_log_delta hn G hw hΔ hdeg
        have hcoeff_nonneg : 0 ≤ 2 + (3 / 2 : ℝ) * B := by linarith
        have hW_le : W ≤ W * Real.log Δ := by nlinarith
        have hM_term : (4 + 3 * B) * edgeMass G w ≤ (2 + (3 / 2 : ℝ) * B) * (W * Real.log Δ) := by
          have : (4 + 3 * B) * edgeMass G w = (2 + (3 / 2 : ℝ) * B) * (2 * edgeMass G w) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h2M hcoeff_nonneg
        have hD_def : D = 3 + (3 / 2 : ℝ) * B := rfl
        nlinarith
      have hex_v : ∃ v : Fin n,
          potF G w - potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x) ≤
          D * Real.log Δ := by
        by_contra hall
        push Not at hall
        have hlt : ∑ v : Fin n, w v * (D * Real.log Δ) <
            ∑ v : Fin n, w v * (potF G w -
              potF G (fun x => if x ∈ insert v (G.neighborFinset v) then 0 else w x)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            fun v _ => mul_lt_mul_of_pos_left (hall v) (hw_pos v)
        rw [← Finset.sum_mul] at hlt
        linarith
      obtain ⟨v, hv_cost⟩ := hex_v
      set Av : Finset (Fin n) := insert v (G.neighborFinset v)
      set q : Fin n → ℝ := fun x => if x ∈ Av then 0 else w x
      set R : Finset (Fin n) := Finset.univ \ Av
      set m : ℕ := R.card
      have hm_lt : m < n := by
        have hv_mem : v ∈ Av := Finset.mem_insert_self _ _
        have hsub : R ⊆ Finset.univ.erase v := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hv_mem), Finset.mem_univ x⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
        omega
      let e : {x : Fin n // x ∈ R} ≃ Fin m :=
        Fintype.equivFinOfCardEq (by simp [m])
      let ι : Fin m → Fin n := fun i => (e.symm i).1
      have hι_mem : ∀ i : Fin m, ι i ∈ R := fun i => (e.symm i).2
      have hι_inj : Function.Injective ι := fun i j hij =>
        e.symm.injective (Subtype.ext hij)
      let H : SimpleGraph (Fin m) :=
        { Adj := fun i j => G.Adj (ι i) (ι j)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
      let : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (ι i) (ι j)))
      have hHKr : H.CliqueFree r := by
        intro t ht
        refine hKr (t.image ι) ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => hxy (congrArg ι h)
          exact ht.1 hi hj hij
        · rw [Finset.card_image_of_injective t hι_inj]
          exact ht.2
      have hHdeg : ∀ i : Fin m, (H.degree i : ℝ) ≤ Δ := fun i => by
        have hsub : (H.neighborFinset i).image ι ⊆ G.neighborFinset (ι i) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact (G.mem_neighborFinset (ι i) (ι j)).mpr ((H.mem_neighborFinset i j).mp hj)
        have hle : H.degree i ≤ G.degree (ι i) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree,
            ← Finset.card_image_of_injective (H.neighborFinset i) hι_inj]
          exact Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hle).trans (hdeg (ι i))
      have hpot_eq : potF G q = potF H (fun i => w (ι i)) := by
        have hbij_sum : ∀ f : Fin n → ℝ, (∀ x ∈ Av, f x = 0) →
            (∑ x : Fin n, f x) = ∑ i : Fin m, f (ι i) := fun f hf => by
          have h1 : (∑ x : Fin n, f x) = ∑ x ∈ R, f x := by
            rw [← Finset.sum_subset (Finset.subset_univ R)]
            intro x _ hxR
            have hxAv : x ∈ Av := by
              by_contra hnot
              exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
            exact hf x hxAv
          rw [h1]
          symm
          refine Finset.sum_bij (fun i _ => ι i) (fun i _ => hι_mem i)
            (fun i₁ _ i₂ _ h => hι_inj h)
            (fun x hx => ⟨e ⟨x, hx⟩, Finset.mem_univ _, by
              change (e.symm (e ⟨x, hx⟩)).1 = x
              rw [e.symm_apply_apply]⟩)
            (fun _ _ => rfl)
        unfold potF edgeMass
        congr 1
        · rw [hbij_sum (fun x => q x * (1 - Real.log (q x))) (fun x hx => by simp [q, hx])]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnotAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          simp [q, hnotAv]
        · congr 1
          rw [hbij_sum (fun x => ∑ y : Fin n, if G.Adj x y then q x * q y else 0)
            (fun x hx => by simp [q, hx])]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hbij_sum (fun y => if G.Adj (ι i) y then q (ι i) * q y else 0)
            (fun y hy => by simp [q, hy])]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          have hj_notAv : ι j ∉ Av := (Finset.mem_sdiff.mp (hι_mem j)).2
          simp [q, hi_notAv, hj_notAv, H]
      obtain ⟨S', hS'_ind, hS'_card⟩ := ih m hm_lt H hHKr hHdeg
      obtain ⟨wH, hwH⟩ := exists_isMaxPotF H
      have hq_le_wH : potF G q ≤ potF H wH := by
        rw [hpot_eq]
        exact hwH.2 (fun i => w (ι i)) (fun i => (hw_pos (ι i)).le)
      refine ⟨insert v (S'.image ι), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image] at hx hy
        rcases hx with rfl | ⟨i, hi, rfl⟩
        · rcases hy with rfl | ⟨j, _, rfl⟩
          · exact (hxy rfl).elim
          · intro hadj
            have hj_notAv : ι j ∉ Av := (Finset.mem_sdiff.mp (hι_mem j)).2
            exact hj_notAv (Finset.mem_insert_of_mem ((G.mem_neighborFinset x (ι j)).mpr hadj))
        · rcases hy with rfl | ⟨j, hj, rfl⟩
          · intro hadj
            have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
            exact hi_notAv (Finset.mem_insert_of_mem ((G.mem_neighborFinset y (ι i)).mpr hadj.symm))
          · have hij : i ≠ j := fun h => hxy (congrArg ι h)
            exact hS'_ind hi hj hij
      · intro w' hw'
        have hpot_w'_eq : potF G w' = potF G w :=
          le_antisymm (hw.2 w' hw'.1) (hw'.2 w hw.1)
        rw [hpot_w'_eq]
        have hv_notMem : v ∉ S'.image ι := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hi_notAv : ι i ∉ Av := (Finset.mem_sdiff.mp (hι_mem i)).2
          exact hi_notAv (hi ▸ Finset.mem_insert_self v (G.neighborFinset v))
        have hcard : ((insert v (S'.image ι)).card : ℝ) = (S'.card : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_image_of_injective S' hι_inj]
          push_cast
          ring
        rw [hcard]
        have hS'_bound := hS'_card wH hwH
        have hdiv : potF G w / (D * Real.log Δ) ≤ potF G q / (D * Real.log Δ) + 1 := by
          rw [div_le_iff₀ hDlog_pos]
          have h1 : (potF G q / (D * Real.log Δ) + 1) * (D * Real.log Δ) =
              potF G q + D * Real.log Δ := by
            field_simp [hDlog_pos.ne']
          linarith
        have hq_div : potF G q / (D * Real.log Δ) ≤ potF H wH / (D * Real.log Δ) :=
          div_le_div_of_nonneg_right hq_le_wH hDlog_pos.le
        linarith
theorem exists_indepSet_of_triMass_bound
    {r : ℕ} {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 3 ≤ Δ)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree r → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hKr : G.CliqueFree r) (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ) :
    ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
      (n : ℝ) * Real.log Δ / (4 * (3 + (3 / 2 : ℝ) * B) * Δ) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hlogΔ_ge1 : 1 ≤ Real.log Δ := one_le_log_of_three_le hΔ
  have hlogΔ_pos : 0 < Real.log Δ := by linarith
  have hDlog_pos : 0 < D * Real.log Δ := mul_pos hD_pos hlogΔ_pos
  obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_potF_bound hB hΔ hTri n G hKr hdeg
  obtain ⟨w, hw⟩ := exists_isMaxPotF G
  refine ⟨S, hS_ind, ?_⟩
  set p : ℝ := Real.log Δ / Δ
  have hp_pos : 0 < p := div_pos hlogΔ_pos hΔ_pos
  have hedge_p : edgeMass G (fun _ => p) ≤ (1 / 2 : ℝ) * (n : ℝ) * Δ * p ^ 2 := by
    unfold edgeMass
    have hsum : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then p * p else 0) ≤
        (n : ℝ) * (Δ * (p * p)) := by
      calc ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then p * p else 0)
          = ∑ u : Fin n, (G.degree u : ℝ) * (p * p) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 2
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1
            ext v
            simp [SimpleGraph.mem_neighborFinset]
        _ ≤ ∑ _u : Fin n, Δ * (p * p) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hdeg u) (by positivity)
        _ = (n : ℝ) * (Δ * (p * p)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hpot_p : (n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ) ≤ potF G (fun _ => p) := by
    have hpot_def : potF G (fun _ => p) =
        (n : ℝ) * (p * (1 - Real.log p)) - edgeMass G (fun _ => p) := by
      unfold potF
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlog_p : Real.log p = Real.log (Real.log Δ) - Real.log Δ :=
      Real.log_div hlogΔ_pos.ne' hΔ_pos.ne'
    have hΔp : Δ * p = Real.log Δ := mul_div_cancel₀ _ hΔ_pos.ne'
    have hloglog := log_le_one_add_quarter hlogΔ_pos
    have hbracket : (1 / 4 : ℝ) * Real.log Δ ≤ 1 - Real.log p - Δ * p / 2 := by
      rw [hlog_p, hΔp]
      linarith
    have hnp_nonneg : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp_pos.le
    have hmul := mul_le_mul_of_nonneg_left hbracket hnp_nonneg
    have hlhs : (n : ℝ) * p * ((1 / 4 : ℝ) * Real.log Δ) =
        (n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ) := by
      dsimp [p]
      field_simp [hΔ_pos.ne']
    have hrhs : (n : ℝ) * p * (1 - Real.log p - Δ * p / 2) =
        (n : ℝ) * (p * (1 - Real.log p)) - (1 / 2 : ℝ) * (n : ℝ) * Δ * p ^ 2 := by
      ring
    linarith
  have hp_le_w : potF G (fun _ => p) ≤ potF G w := hw.2 (fun _ => p) (fun _ => hp_pos.le)
  have hbound : (n : ℝ) * Real.log Δ / (4 * D * Δ) ≤ potF G w / (D * Real.log Δ) := by
    have hEq : (n : ℝ) * Real.log Δ / (4 * D * Δ) =
        ((n : ℝ) * (Real.log Δ) ^ 2 / (4 * Δ)) / (D * Real.log Δ) := by
      field_simp [hD_pos.ne', hΔ_pos.ne', hlogΔ_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_right (hpot_p.trans hp_le_w) hDlog_pos.le
  exact hbound.trans (hS_card w hw)
theorem erdos_620_lower_of_triMass_bound
    {B : ℝ} (hB : 0 ≤ B)
    (hTri : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (w : Fin m → ℝ),
      H.CliqueFree 4 → IsMaxPotF H w → triMass H w ≤ B * edgeMass H w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        ∃ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 ∧
          c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (S.card : ℝ) := by
  set D : ℝ := 3 + (3 / 2 : ℝ) * B
  have hD_ge : 3 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := by linarith
  refine ⟨1 / (8 * D), by positivity, Filter.eventually_atTop.mpr ⟨16, fun n hn => ?_⟩⟩
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le (by linarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set Δ : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hΔ_sq : Δ ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
    Real.sq_sqrt (mul_nonneg hn_pos.le hlogn_pos.le)
  have hΔ_ge3 : 3 ≤ Δ := by
    have h9 : (9 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    calc (3 : ℝ) = Real.sqrt 9 := by norm_num
      _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt h9
  have hΔ_pos : 0 < Δ := by linarith
  have hhalf_logn : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log Δ := by
    have hn_le : (n : ℝ) ≤ Δ ^ 2 := by nlinarith
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (Δ ^ 2) := Real.log_le_log hn_pos hn_le
    rw [Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  intro G hK4
  classical
  by_cases hhigh : ∃ v : Fin n, Δ ≤ (G.degree v : ℝ)
  · obtain ⟨v, hv⟩ := hhigh
    refine ⟨G.neighborFinset v, ?_, ?_⟩
    · intro t htS ht
      have hv_notMem : v ∉ t := by
        intro hvt
        have hv_nbhd : v ∈ G.neighborFinset v := Finset.mem_coe.mp (htS hvt)
        exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hv_nbhd)
      refine hK4 (insert v t) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (G.mem_neighborFinset x y).mp (Finset.mem_coe.mp (htS hy))
        · rcases hy with rfl | hy
          · exact ((G.mem_neighborFinset y x).mp (Finset.mem_coe.mp (htS hx))).symm
          · exact ht.1 hx hy hxy
      · rw [Finset.card_insert_of_notMem hv_notMem, ht.2]
    · rw [SimpleGraph.card_neighborFinset_eq_degree]
      have hc_le1 : 1 / (8 * D) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
  · push Not at hhigh
    have hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ Δ := fun v => (hhigh v).le
    obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_of_triMass_bound hB hΔ_ge3 hTri G hK4 hdeg
    refine ⟨S, ?_, ?_⟩
    · intro t htS ht
      have h1lt : 1 < t.card := by
        have hcard : t.card = 3 := ht.2
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
      exact hS_ind (htS hx) (htS hy) hxy (ht.1 hx hy hxy)
    · have hcalc : 1 / (8 * D) * Δ ≤ (n : ℝ) * Real.log Δ / (4 * D * Δ) := by
        have hstep1 : 1 / (8 * D) * Δ = (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) / (4 * D * Δ) := by
          have hsq' : (n : ℝ) * Real.log (n : ℝ) = Δ * Δ := by linarith [hΔ_sq]
          field_simp [hD_pos.ne', hΔ_pos.ne']
          linarith
        rw [hstep1]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhalf_logn hn_pos.le) (by positivity)
      exact hcalc.trans hS_card
end Erdos620.AEKS

theorem OMA.solution : OMA.R_erdos_620_R1.H1 := by
  obtain ⟨c, hc, hEv⟩ := Erdos620.AEKS.erdos_620_lower_of_triMass_bound
    (B := Erdos620.AEKS.C_tri (16 * (4 : ℝ) ^ (2 : ℕ)))
    Erdos620.AEKS.C_tri_nonneg
    (fun H _ w hKr hw => Erdos620.AEKS.triMass_le_of_isMaxPotF (by decide) H w hKr hw)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₀, hN₀⟩ := hEv
  refine ⟨c, hc, N₀, fun n hn G hK4 => ?_⟩
  obtain ⟨S, hS, hcard⟩ := hN₀ n hn G hK4
  refine ⟨S, fun t ht h3 => hS (by exact_mod_cast ht) h3, hcard⟩
