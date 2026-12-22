import OMAStatements.S_mo_448829
import Mathlib
open Finset Polynomial Filter Complex

open MeasureTheory Topology Set
open OMA.S_mo_448829

namespace OMA.P_mo_448829

variable {n : ℕ}

/-- sum of inverses -/
noncomputable def S (a : Fin n → ℂ) (w : ℂ) : ℂ := ∑ i, (w - a i)⁻¹
/-- the monic polynomial with roots a -/
noncomputable def Pf (a : Fin n → ℂ) (w : ℂ) : ℂ := ∏ i, (w - a i)
/-- its derivative -/
noncomputable def Df (a : Fin n → ℂ) (w : ℂ) : ℂ := ∑ i, ∏ j ∈ univ.erase i, (w - a j)

/-- generic field -/
noncomputable def Fg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (z : Fin n → V) (x : V) : V :=
  -∑ i, (‖x - z i‖ ^ 2)⁻¹ • (x - z i)

/-- generic integral curve -/
def Curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (z : Fin n → V) (x : V) (τ : EReal)
    (Y : ℝ → V) : Prop :=
  0 < τ ∧ Y 0 = x ∧ ∀ t : ℝ, 0 ≤ t → (t : EReal) < τ →
    Y t ∉ range z ∧ HasDerivWithinAt Y (Fg z (Y t)) (Set.Ici 0) t

/-- the field is minus the conjugate of S -/
lemma Fg_eq (a : Fin n → ℂ) (w : ℂ) : Fg a w = -(starRingEnd ℂ) (S a w) := by
  unfold Fg S
  rw [map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [inv_def, map_mul, conj_conj, conj_ofReal, real_smul,
    normSq_eq_norm_sq, mul_comm]

/-- D = P * S off the roots -/
lemma Df_eq (a : Fin n → ℂ) (w : ℂ) (hw : w ∉ range a) : Df a w = Pf a w * S a w := by
  unfold Df Pf S
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : w - a i ≠ 0 := fun h => hw ⟨i, (sub_eq_zero.mp h).symm⟩
  rw [← mul_prod_erase univ (fun j => w - a j) (mem_univ i)]
  rw [mul_comm (w - a i), mul_assoc, mul_inv_cancel₀ hi, mul_one]

/-- chain rule for P -/
lemma hasDeriv_Pf (a : Fin n → ℂ) (w : ℝ → ℂ) (w' : ℂ) (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun t => Pf a (w t)) (Df a (w t) * w') s t := by
  have e : (fun t => Pf a (w t)) = fun t => ∏ i, (fun (i : Fin n) (t : ℝ) => w t - a i) i t := rfl
  rw [e]
  have := HasDerivWithinAt.fun_finsetProd (u := univ)
    (f := fun (i : Fin n) (t : ℝ) => w t - a i) (f' := fun _ => w') (fun i _ => h.sub_const (a i))
  simp only [smul_eq_mul, ← Finset.sum_mul] at this
  exact this

/-- derivative of P along a curve -/
lemma deriv_g (a : Fin n → ℂ) (x : ℂ) (T : EReal) (w : ℝ → ℂ) (hc : Curve a x T w) (t : ℝ)
    (h0 : 0 ≤ t) (hT : (t : EReal) < T) :
    HasDerivWithinAt (fun t => Pf a (w t))
      (-(normSq (S a (w t)) : ℂ) * Pf a (w t)) (Ici 0) t := by
  obtain ⟨hr, hd⟩ := hc.2.2 t h0 hT
  have := hasDeriv_Pf a w _ _ t hd
  convert this using 1
  rw [Df_eq a _ hr, Fg_eq, ← mul_conj]
  ring

/-- derivative of the real part of u * P along a curve -/
lemma deriv_re (a : Fin n → ℂ) (x : ℂ) (T : EReal) (w : ℝ → ℂ) (hc : Curve a x T w) (t : ℝ)
    (h0 : 0 ≤ t) (hT : (t : EReal) < T) (u : ℂ) :
    HasDerivWithinAt (fun t => (u * Pf a (w t)).re)
      (-(normSq (S a (w t))) * (u * Pf a (w t)).re) (Ici 0) t := by
  have h := (deriv_g a x T w hc t h0 hT).const_mul u
  have h2 := reCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  have e : u * (-(normSq (S a (w t)) : ℂ) * Pf a (w t))
      = ((-(normSq (S a (w t))) : ℝ) : ℂ) * (u * Pf a (w t)) := by push_cast; ring
  have h3 : HasDerivWithinAt (fun t => (u * Pf a (w t)).re)
      (reCLM (u * (-(normSq (S a (w t)) : ℂ) * Pf a (w t)))) (Ici 0) t := h2
  exact h3.congr_deriv (by rw [e, reCLM_apply, re_ofReal_mul])

/-- derivative of the imaginary part of u * P along a curve -/
lemma deriv_im (a : Fin n → ℂ) (x : ℂ) (T : EReal) (w : ℝ → ℂ) (hc : Curve a x T w) (t : ℝ)
    (h0 : 0 ≤ t) (hT : (t : EReal) < T) (u : ℂ) :
    HasDerivWithinAt (fun t => (u * Pf a (w t)).im)
      (-(normSq (S a (w t))) * (u * Pf a (w t)).im) (Ici 0) t := by
  have h := (deriv_g a x T w hc t h0 hT).const_mul u
  have h2 := imCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  have e : u * (-(normSq (S a (w t)) : ℂ) * Pf a (w t))
      = ((-(normSq (S a (w t))) : ℝ) : ℂ) * (u * Pf a (w t)) := by push_cast; ring
  have h3 : HasDerivWithinAt (fun t => (u * Pf a (w t)).im)
      (imCLM (u * (-(normSq (S a (w t)) : ℂ) * Pf a (w t)))) (Ici 0) t := h2
  exact h3.congr_deriv (by rw [e, imCLM_apply, im_ofReal_mul])

/-- a function with nonpositive right-derivative data on [0,t1] is antitone there -/
lemma anti_of_deriv_nonpos (φ φ' : ℝ → ℝ) (t1 : ℝ)
    (hd : ∀ t ∈ Icc 0 t1, HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hn : ∀ t ∈ Icc 0 t1, φ' t ≤ 0) : AntitoneOn φ (Icc 0 t1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t1)
  · exact fun t ht => ((hd t ht).continuousWithinAt).mono Icc_subset_Ici_self
  · rw [interior_Icc]
    exact fun t ht => (((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Ici_mem_nhds ht.1)).differentiableAt).differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Ici_mem_nhds ht.1)).deriv]
    exact hn t (Ioo_subset_Icc_self ht)

/-- a function with nonpositive right-derivative data on [0,t1] does not increase -/
lemma le_of_deriv_nonpos (φ φ' : ℝ → ℝ) (t1 : ℝ) (h0 : 0 ≤ t1)
    (hd : ∀ t ∈ Icc 0 t1, HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hn : ∀ t ∈ Icc 0 t1, φ' t ≤ 0) : φ t1 ≤ φ 0 :=
  anti_of_deriv_nonpos φ φ' t1 hd hn (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0

/-- the imaginary part of conj(P x) * P(w t) vanishes along a curve -/
lemma im_zero (a : Fin n → ℂ) (x : ℂ) (T : EReal) (w : ℝ → ℂ) (hc : Curve a x T w) (t : ℝ)
    (h0 : 0 ≤ t) (hT : (t : EReal) < T) :
    ((starRingEnd ℂ) (Pf a x) * Pf a (w t)).im = 0 := by
  set u := (starRingEnd ℂ) (Pf a x) with hu
  have key := le_of_deriv_nonpos (fun s => (u * Pf a (w s)).im ^ 2)
    (fun s => 2 * (u * Pf a (w s)).im ^ 1 *
      (-(normSq (S a (w s))) * (u * Pf a (w s)).im)) t h0
    (fun s hs => (deriv_im a x T w hc s hs.1
      (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hs.2) hT) u).pow 2)
    (fun s hs => by
      have := normSq_nonneg (S a (w s))
      nlinarith [sq_nonneg ((u * Pf a (w s)).im), mul_nonneg this (sq_nonneg ((u * Pf a (w s)).im))])
  have h00 : (u * Pf a (w 0)).im = 0 := by
    rw [hc.2.1, hu, mul_comm, mul_conj]; simp
  simp only [h00] at key
  have : (u * Pf a (w t)).im ^ 2 ≤ 0 := by simpa using key
  nlinarith [sq_nonneg ((u * Pf a (w t)).im)]

/-- normSq of P along a curve, plus 2 m t, is antitone when m bounds normSq D from below -/
lemma rho_anti (a : Fin n → ℂ) (x : ℂ) (T : EReal) (w : ℝ → ℂ) (hc : Curve a x T w) (t : ℝ)
    (hT : (t : EReal) < T) (m : ℝ)
    (hm : ∀ s ∈ Icc 0 t, m ≤ normSq (Df a (w s))) :
    AntitoneOn (fun s => normSq (Pf a (w s)) + 2 * m * s) (Icc 0 t) := by
  have hT' : ∀ s ∈ Icc 0 t, (s : EReal) < T :=
    fun s hs => lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hs.2) hT
  have key := anti_of_deriv_nonpos
    (fun s => ((1 * Pf a (w s)).re ^ 2 + (1 * Pf a (w s)).im ^ 2) + 2 * m * s)
    (fun s => (2 * (1 * Pf a (w s)).re ^ 1 *
      (-(normSq (S a (w s))) * (1 * Pf a (w s)).re) + 2 * (1 * Pf a (w s)).im ^ 1 *
      (-(normSq (S a (w s))) * (1 * Pf a (w s)).im)) + 2 * m * 1) t
    (fun s hs => (((deriv_re a x T w hc s hs.1 (hT' s hs) 1).pow 2).add
      ((deriv_im a x T w hc s hs.1 (hT' s hs) 1).pow 2)).add
      (((hasDerivWithinAt_id s (Ici 0)).const_mul (2 * m))))
    (fun s hs => by
      have h1 := hm s hs
      rw [Df_eq a _ (hc.2.2 s hs.1 (hT' s hs)).1, map_mul] at h1
      have h2 : normSq (Pf a (w s)) = (Pf a (w s)).re ^ 2 + (Pf a (w s)).im ^ 2 := by
        rw [normSq_apply]; ring
      rw [h2] at h1
      simp only [one_mul, pow_one]
      nlinarith)
  intro s hs r hr hsr
  have := key hs hr hsr
  simp only [one_mul] at this
  show normSq (Pf a (w r)) + 2 * m * r ≤ normSq (Pf a (w s)) + 2 * m * s
  rw [normSq_apply, normSq_apply]
  nlinarith

/-- continuity of P -/
lemma continuous_Pf (a : Fin n → ℂ) : Continuous (Pf a) :=
  continuous_finsetProd _ fun i _ => continuous_id.sub continuous_const

/-- continuity of D -/
lemma continuous_Df (a : Fin n → ℂ) : Continuous (Df a) :=
  continuous_finsetSum _ fun i _ =>
    continuous_finsetProd _ fun j _ => continuous_id.sub continuous_const

/-- norm of P -/
lemma norm_Pf (a : Fin n → ℂ) (u : ℂ) : ‖Pf a u‖ = ∏ i, ‖u - a i‖ := by
  unfold Pf; exact norm_prod _ _

/-- sublevel sets of P are bounded -/
lemma Pf_proper (hn : 1 ≤ n) (a : Fin n → ℂ) (B : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u, ‖Pf a u‖ ≤ B → ‖u‖ ≤ R := by
  set A := ∑ i, ‖a i‖ with hA
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => norm_nonneg _
  have hmx := le_max_left 1 B
  have hmx2 := le_max_right 1 B
  refine ⟨max 1 B + 1 + A, by linarith, fun u hu => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hb : ∀ i, max 1 B + 1 ≤ ‖u - a i‖ := fun i => by
    have h1 : ‖a i‖ ≤ A :=
      single_le_sum (f := fun i => ‖a i‖) (fun j _ => norm_nonneg _) (mem_univ i)
    have h2 : ‖u‖ - ‖a i‖ ≤ ‖u - a i‖ := norm_sub_norm_le u (a i)
    linarith
  have h3 : (max 1 B + 1) ^ n ≤ ‖Pf a u‖ := by
    rw [norm_Pf]
    calc (max 1 B + 1) ^ n = ∏ _i : Fin n, (max 1 B + 1) := by simp
      _ ≤ ∏ i, ‖u - a i‖ := prod_le_prod (fun i _ => by linarith) (fun i _ => hb i)
  have h4 : max 1 B + 1 ≤ (max 1 B + 1) ^ n := le_self_pow₀ (by linarith) (by omega)
  linarith

/-- lower bound for D on the relevant compact set -/
lemma exists_m (hn : 1 ≤ n) (a : Fin n → ℂ) (x : ℂ)
    (hx : ∀ c, Df a c = 0 → ((starRingEnd ℂ) (Pf a c) * Pf a x).im ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ u, ‖Pf a u‖ ≤ ‖Pf a x‖ →
      ((starRingEnd ℂ) (Pf a x) * Pf a u).im = 0 → m ≤ ‖Df a u‖ := by
  obtain ⟨R, hR0, hR⟩ := Pf_proper hn a ‖Pf a x‖
  set K : Set ℂ := {u | ‖Pf a u‖ ≤ ‖Pf a x‖ ∧ ((starRingEnd ℂ) (Pf a x) * Pf a u).im = 0} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {u | ‖Pf a u‖ ≤ ‖Pf a x‖} :=
        isClosed_le (continuous_Pf a).norm continuous_const
      have h2 : IsClosed {u | ((starRingEnd ℂ) (Pf a x) * Pf a u).im = 0} :=
        isClosed_eq (continuous_im.comp (continuous_const.mul (continuous_Pf a)))
          continuous_const
      exact h1.inter h2
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun u hu => by
        rw [mem_closedBall_zero_iff]; exact hR u hu.1
  have hxK : x ∈ K := ⟨le_rfl, by rw [mul_comm, mul_conj]; simp⟩
  obtain ⟨u0, hu0, hmin⟩ := hKc.exists_isMinOn ⟨x, hxK⟩ (continuous_Df a).norm.continuousOn
  refine ⟨‖Df a u0‖, ?_, fun u h1 h2 => isMinOn_iff.mp hmin u ⟨h1, h2⟩⟩
  rw [norm_pos_iff]
  intro h0
  apply hx u0 h0
  have e : (starRingEnd ℂ) (Pf a u0) * Pf a x
      = (starRingEnd ℂ) ((starRingEnd ℂ) (Pf a x) * Pf a u0) := by
    rw [map_mul, conj_conj, mul_comm]
  rw [e, conj_im, hu0.2, neg_zero]

/-- away from zero level of P means away from the roots -/
lemma exists_delta (hn : 1 ≤ n) (a : Fin n → ℂ) (B L : ℝ) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, ‖Pf a u‖ ≤ B → L ≤ ‖Pf a u‖ → ∀ i, 2 * δ ≤ ‖u - a i‖ := by
  obtain ⟨R, hR0, hR⟩ := Pf_proper hn a (max B 0)
  have ha : ∀ j, ‖a j‖ ≤ R := fun j => hR (a j) (by
    have : Pf a (a j) = 0 := prod_eq_zero (mem_univ j) (sub_self _)
    rw [this, norm_zero]; exact le_max_right _ _)
  set M := (2 * R + 1) ^ n with hM
  have hMpos : 0 < M := by positivity
  refine ⟨L / M / 2, by positivity, fun u hB hLu i => ?_⟩
  have hu : ‖u‖ ≤ R := hR u (hB.trans (le_max_left _ _))
  have h1 : ‖Pf a u‖ = ‖u - a i‖ * ∏ j ∈ univ.erase i, ‖u - a j‖ := by
    rw [norm_Pf, mul_prod_erase univ (fun j => ‖u - a j‖) (mem_univ i)]
  have h2 : ∏ j ∈ univ.erase i, ‖u - a j‖ ≤ M := by
    calc ∏ j ∈ univ.erase i, ‖u - a j‖
        ≤ ∏ _j ∈ univ.erase i, (2 * R + 1) :=
          prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => by
            have := norm_sub_le u (a j)
            have := ha j
            linarith)
      _ = (2 * R + 1) ^ (univ.erase i).card := prod_const _
      _ ≤ M := pow_le_pow_right₀ (by linarith) (by
            have := card_erase_le (s := (univ : Finset (Fin n))) (a := i)
            simpa using this)
  have h3 : L ≤ ‖u - a i‖ * M := by
    rw [h1] at hLu
    exact hLu.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have e : 2 * (L / M / 2) = L / M := by ring
  rw [e, div_le_iff₀ hMpos]; exact h3

/-- bound on S away from the roots -/
lemma S_bound (a : Fin n → ℂ) (δ : ℝ) (hδ : 0 < δ) (u : ℂ) (hu : ∀ i, δ ≤ ‖u - a i‖) :
    ‖S a u‖ ≤ n / δ := by
  unfold S
  calc ‖∑ i, (u - a i)⁻¹‖ ≤ ∑ i, ‖(u - a i)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, 1 / δ := sum_le_sum fun i _ => by
        rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le hδ (hu i)
    _ = n / δ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Lipschitz bound on S away from the roots -/
lemma S_lip (a : Fin n → ℂ) (δ : ℝ) (hδ : 0 < δ) (u v : ℂ) (hu : ∀ i, δ ≤ ‖u - a i‖)
    (hv : ∀ i, δ ≤ ‖v - a i‖) : ‖S a u - S a v‖ ≤ n / δ ^ 2 * ‖u - v‖ := by
  unfold S
  rw [← sum_sub_distrib]
  calc ‖∑ i, ((u - a i)⁻¹ - (v - a i)⁻¹)‖ ≤ ∑ i, ‖(u - a i)⁻¹ - (v - a i)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖u - v‖ / δ ^ 2 := sum_le_sum fun i _ => by
        have h1 : u - a i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hu i))
        have h2 : v - a i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hv i))
        rw [inv_sub_inv h1 h2, norm_div, norm_mul]
        have e : v - a i - (u - a i) = -(u - v) := by ring
        rw [e, norm_neg]
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        rw [sq]; exact mul_le_mul (hu i) (hv i) hδ.le (norm_nonneg _)
    _ = n / δ ^ 2 * ‖u - v‖ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- local solutions with a uniform existence time away from the roots -/
lemma local_sol (hn : 1 ≤ n) (a : Fin n → ℂ) (δ : ℝ) (hδ : 0 < δ) (u0 : ℂ)
    (hu0 : ∀ i, 2 * δ ≤ ‖u0 - a i‖) (t0 : ℝ) :
    ∃ α : ℝ → ℂ, α t0 = u0 ∧ ∀ t ∈ Icc t0 (t0 + δ ^ 2 / n),
      (α t ∉ range a ∧ HasDerivWithinAt α (Fg a (α t)) (Icc t0 (t0 + δ ^ 2 / n)) t) := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set ε := δ ^ 2 / n with hε
  have hεpos : 0 < ε := by positivity
  have hLε : (n : ℝ) / δ * ε = δ := by rw [hε]; field_simp
  set f : ℂ → ℂ := fun u => if u ∈ Metric.closedBall u0 δ then Fg a u else 0 with hf
  have hball : ∀ u ∈ Metric.closedBall u0 δ, ∀ i, δ ≤ ‖u - a i‖ := fun u hu i => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h1 := hu0 i
    have h2 := norm_sub_le (u - a i) (u - u0)
    have e : u - a i - (u - u0) = u0 - a i := by ring
    rw [e] at h2
    linarith
  have hfb : ∀ u, ‖f u‖ ≤ n / δ := fun u => by
    simp only [hf]
    split_ifs with h
    · rw [Fg_eq, norm_neg, RCLike.norm_conj]; exact S_bound a δ hδ u (hball u h)
    · rw [norm_zero]; positivity
  have hPL : IsPicardLindelof (fun _ => f) (tmin := t0) (tmax := t0 + ε)
      ⟨t0, le_rfl, by linarith⟩ u0 ⟨δ, hδ.le⟩ 0 ⟨n / δ, by positivity⟩
      ⟨n / δ ^ 2, by positivity⟩ := by
    refine ⟨fun _ _ => ?_, fun _ _ => continuousOn_const, fun _ _ u _ => hfb u, ?_⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      have hu' : u ∈ Metric.closedBall u0 δ := hu
      have hv' : v ∈ Metric.closedBall u0 δ := hv
      simp only [hf, if_pos hu', if_pos hv', NNReal.coe_mk]
      rw [dist_eq_norm, dist_eq_norm, Fg_eq, Fg_eq]
      have e : -(starRingEnd ℂ) (S a u) - -(starRingEnd ℂ) (S a v)
          = -(starRingEnd ℂ) (S a u - S a v) := by rw [map_sub]; ring
      rw [e, norm_neg, RCLike.norm_conj]
      exact S_lip a δ hδ u v (hball u hu') (hball v hv')
    · simp only [NNReal.coe_mk, NNReal.coe_zero, sub_zero]
      rw [add_sub_cancel_left, sub_self, max_eq_left hεpos.le]
      exact hLε.le
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α t0 = u0 := hα0
  have hmem : ∀ t ∈ Icc t0 (t0 + ε), α t ∈ Metric.closedBall u0 δ := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := α) (f' := fun t => f (α t))
      (C := n / δ) (a := t0) (b := t0 + ε) (fun s hs => hα s hs) (fun s _ => hfb _) t ht
    rw [Metric.mem_closedBall, dist_eq_norm, ← hα0']
    have h2 : (n : ℝ) / δ * (t - t0) ≤ n / δ * ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [ht.2]
    linarith
  refine ⟨α, hα0', fun t ht => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    have := hball _ (hmem t ht) i
    rw [← hi, sub_self, norm_zero] at this
    linarith
  · have := hα t ht
    simp only [hf, if_pos (hmem t ht)] at this
    exact this

/-- a curve that stays away from the roots up to a finite end time can be extended -/
lemma extend (hn : 1 ≤ n) (a : Fin n → ℂ) (x : ℂ) (Tr : ℝ) (w : ℝ → ℂ)
    (hc : Curve a x (Tr : EReal) w) (δ : ℝ) (hδ : 0 < δ)
    (hw : ∀ t, 0 ≤ t → t < Tr → ∀ i, 2 * δ ≤ ‖w t - a i‖) :
    ∃ (T' : EReal) (w' : ℝ → ℂ), Curve a x T' w' ∧ (Tr : EReal) < T' := by
  classical
  have hTr : 0 < Tr := EReal.coe_pos.mp hc.1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set ε := δ ^ 2 / n with hε
  have hεpos : 0 < ε := by positivity
  set t0 := max 0 (Tr - ε / 2) with ht0def
  have ht0 : 0 ≤ t0 := le_max_left _ _
  have ht0T : t0 < Tr := max_lt hTr (by linarith)
  have ht0e : Tr < t0 + ε := by have := le_max_right 0 (Tr - ε / 2); linarith
  obtain ⟨α, hα0, hα⟩ := local_sol hn a δ hδ (w t0) (hw t0 ht0 ht0T) t0
  set w' : ℝ → ℂ := fun t => if t ≤ t0 then w t else α t with hw'
  have hw'l : ∀ s, s ≤ t0 → w' s = w s := fun s hs => if_pos hs
  have hw'r : ∀ s, t0 ≤ s → w' s = α s := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · rw [← h, hα0]; exact if_pos le_rfl
    · exact if_neg (not_le.mpr h)
  refine ⟨((t0 + ε : ℝ) : EReal), w', ⟨EReal.coe_pos.mpr (by linarith), ?_, ?_⟩,
    EReal.coe_lt_coe_iff.mpr ht0e⟩
  · rw [hw'l 0 ht0]; exact hc.2.1
  · intro t h0 hT
    have hT' : t < t0 + ε := EReal.coe_lt_coe_iff.mp hT
    rcases lt_trichotomy t t0 with hlt | heq | hgt
    · have hcur := hc.2.2 t h0 (EReal.coe_lt_coe_iff.mpr (hlt.trans ht0T))
      rw [hw'l t hlt.le]
      refine ⟨hcur.1, hcur.2.congr_of_eventuallyEq ?_ (hw'l t hlt.le)⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with s hs
      exact hw'l s (le_of_lt hs)
    · rw [heq]
      have hcur := hc.2.2 t0 ht0 (EReal.coe_lt_coe_iff.mpr ht0T)
      have hcα := hα t0 ⟨le_rfl, by linarith⟩
      rw [hw'l t0 le_rfl]
      refine ⟨hcur.1, ?_⟩
      have h1 : HasDerivWithinAt w' (Fg a (w t0)) (Icc 0 t0) t0 :=
        (hcur.2.mono Icc_subset_Ici_self).congr (fun s hs => hw'l s hs.2) (hw'l t0 le_rfl)
      have h2 : HasDerivWithinAt w' (Fg a (w t0)) (Icc t0 (t0 + ε)) t0 := by
        have h := hcα.2
        rw [hα0] at h
        exact h.congr (fun s hs => hw'r s hs.1) (hw'r t0 le_rfl)
      have h3 := h1.union h2
      rw [Icc_union_Icc_eq_Icc ht0 (by linarith)] at h3
      refine h3.mono_of_mem_nhdsWithin ?_
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    · have hmem : t ∈ Icc t0 (t0 + ε) := ⟨hgt.le, hT'.le⟩
      have hcur := hα t hmem
      rw [hw'r t hgt.le]
      refine ⟨hcur.1, ?_⟩
      have hd : HasDerivAt α (Fg a (α t)) t := hcur.2.hasDerivAt (Icc_mem_nhds hgt hT')
      refine (hd.hasDerivWithinAt).congr_of_eventuallyEq ?_ (hw'r t hgt.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with s hs
      exact hw'r s (le_of_lt hs)

/-- a positive separation between distinct roots -/
lemma exists_eta (a : Fin n → ℂ) (ha : Function.Injective a) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, i ≠ j → 3 * η ≤ ‖a i - a j‖ := by
  classical
  set s : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 ≠ p.2) with hs
  rcases s.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun i j hij => ?_⟩
    have hmem : (i, j) ∈ s := by simp [hs, hij]
    rw [h] at hmem
    exact absurd hmem (notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => ‖a p.1 - a p.2‖) h
    have hp' : p.1 ≠ p.2 := by simpa [hs] using hp
    refine ⟨‖a p.1 - a p.2‖ / 3, ?_, fun i j hij => ?_⟩
    · have : 0 < ‖a p.1 - a p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hp' (ha e)))
      positivity
    · have h2 : ‖a p.1 - a p.2‖ ≤ ‖a i - a j‖ := hmin (i, j) (by simp [hs, hij])
      linarith

/-- small values of P force closeness to a root -/
lemma near_root (a : Fin n → ℂ) (η : ℝ) (hη : 0 < η) (u : ℂ) (hu : ‖Pf a u‖ < η ^ n) :
    ∃ i, ‖u - a i‖ < η := by
  by_contra h
  push_neg at h
  have : η ^ n ≤ ‖Pf a u‖ := by
    rw [norm_Pf]
    calc η ^ n = ∏ _i : Fin n, η := by simp
      _ ≤ ∏ i, ‖u - a i‖ := prod_le_prod (fun i _ => hη.le) (fun i _ => h i)
  linarith

/-- the complex core: off the exceptional set a maximal curve converges to a root -/
theorem core (hn : 1 ≤ n) (a : Fin n → ℂ) (ha : Function.Injective a) (x : ℂ)
    (hx : ∀ c, Df a c = 0 → ((starRingEnd ℂ) (Pf a c) * Pf a x).im ≠ 0)
    (T : EReal) (w : ℝ → ℂ) (hc : Curve a x T w)
    (hmax : ∀ (T' : EReal) (w' : ℝ → ℂ), Curve a x T' w' → T' ≤ T) :
    ∃ i, Filter.Tendsto w (comap (fun t : ℝ => (t : EReal)) (𝓝[<] T)) (𝓝 (a i)) := by
  obtain ⟨m, hm, hmK⟩ := exists_m hn a x hx
  have hmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → (t : EReal) < T →
      normSq (Pf a (w t)) ≤ normSq (Pf a (w s)) := by
    intro s t hs hst hT
    have := rho_anti a x T w hc t hT 0 (fun r _ => normSq_nonneg _)
      (⟨hs, hst⟩ : s ∈ Icc 0 t) (⟨hs.trans hst, le_rfl⟩ : t ∈ Icc 0 t) hst
    simpa using this
  have hnorm : ∀ s t : ℝ, 0 ≤ s → s ≤ t → (t : EReal) < T →
      ‖Pf a (w t)‖ ≤ ‖Pf a (w s)‖ := by
    intro s t hs hst hT
    have := hmono s t hs hst hT
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at this
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hK : ∀ t : ℝ, 0 ≤ t → (t : EReal) < T → m ^ 2 ≤ normSq (Df a (w t)) := by
    intro t ht hT
    have h1 := hnorm 0 t le_rfl ht hT
    rw [hc.2.1] at h1
    have h2 := hmK (w t) h1 (im_zero a x T w hc t ht hT)
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hm.le h2 2
  have hbound : ∀ t : ℝ, 0 ≤ t → (t : EReal) < T →
      2 * m ^ 2 * t ≤ normSq (Pf a x) := by
    intro t ht hT
    have := rho_anti a x T w hc t hT (m ^ 2)
      (fun r hr => hK r hr.1 (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hr.2) hT))
      (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Icc 0 t) (⟨ht, le_rfl⟩ : t ∈ Icc 0 t) ht
    simp only [mul_zero, add_zero, hc.2.1] at this
    have := normSq_nonneg (Pf a (w t))
    linarith
  have hTtop : T ≠ ⊤ := by
    intro h
    have hm2 : 0 < 2 * m ^ 2 := by positivity
    have hns := normSq_nonneg (Pf a x)
    have h0 : 0 ≤ normSq (Pf a x) / (2 * m ^ 2) + 1 := by positivity
    have := hbound (normSq (Pf a x) / (2 * m ^ 2) + 1) h0
      (by rw [h]; exact EReal.coe_lt_top _)
    have e : 2 * m ^ 2 * (normSq (Pf a x) / (2 * m ^ 2) + 1)
        = normSq (Pf a x) + 2 * m ^ 2 := by field_simp
    linarith
  have hTbot : T ≠ ⊥ := fun h => by
    have := hc.1
    rw [h] at this
    exact not_lt_bot this
  lift T to ℝ using ⟨hTtop, hTbot⟩
  have hT0 : 0 < T := EReal.coe_pos.mp hc.1
  have hv : ∀ t : ℝ, t < T → (t : EReal) < (T : EReal) := fun t h => EReal.coe_lt_coe_iff.mpr h
  have hsmall : ∀ L : ℝ, 0 < L → ∃ t, 0 ≤ t ∧ t < T ∧ ‖Pf a (w t)‖ < L := by
    intro L hL
    by_contra hcon
    push_neg at hcon
    obtain ⟨δ, hδ, hδ'⟩ := exists_delta hn a ‖Pf a x‖ L hL
    obtain ⟨T', w', hc', hlt⟩ := extend hn a x T w hc δ hδ (fun t ht htT =>
      hδ' (w t) (by have := hnorm 0 t le_rfl ht (hv t htT); rwa [hc.2.1] at this)
        (hcon t ht htT))
    exact absurd (hmax T' w' hc') (not_le.mpr hlt)
  obtain ⟨η, hη, hsep⟩ := exists_eta a ha
  obtain ⟨t0, ht0, ht0T, hg0⟩ := hsmall (η ^ n) (by positivity)
  have hg : ∀ t, t0 ≤ t → t < T → ‖Pf a (w t)‖ < η ^ n := fun t h1 h2 =>
    lt_of_le_of_lt (hnorm t0 t ht0 h1 (hv t h2)) hg0
  obtain ⟨i0, hi0⟩ := near_root a η hη (w t0) hg0
  have hcont : ∀ t, t0 ≤ t → t < T → ContinuousOn (fun s => ‖w s - a i0‖) (Icc t0 t) := by
    intro t h1 h2 s hs
    have hd := (hc.2.2 s (ht0.trans hs.1) (hv s (lt_of_le_of_lt hs.2 h2))).2
    have hsub : Icc t0 t ⊆ Ici (0 : ℝ) := fun r hr => ht0.trans hr.1
    exact ((hd.continuousWithinAt.mono hsub).sub continuousWithinAt_const).norm
  have hstay : ∀ t, t0 ≤ t → t < T → ‖w t - a i0‖ < η := by
    intro t h1 h2
    by_contra hcon
    push_neg at hcon
    obtain ⟨j, hj⟩ := near_root a η hη (w t) (hg t h1 h2)
    have hji : j ≠ i0 := fun e => by rw [e] at hj; linarith
    have hfar : 2 * η ≤ ‖w t - a i0‖ := by
      have h3 := hsep j i0 hji
      have h4 := norm_sub_le (w t - a i0) (w t - a j)
      have e : w t - a i0 - (w t - a j) = a j - a i0 := by ring
      rw [e] at h4
      linarith
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc h1 (hcont t h1 h2)
      (⟨by linarith, by linarith⟩ : 3 / 2 * η ∈ Icc (‖w t0 - a i0‖) (‖w t - a i0‖))
    have hsv' : ‖w s - a i0‖ = 3 / 2 * η := hsv
    obtain ⟨k, hk⟩ := near_root a η hη (w s) (hg s hs.1 (lt_of_le_of_lt hs.2 h2))
    by_cases hki : k = i0
    · rw [hki] at hk; linarith
    · have h3 := hsep k i0 hki
      have h4 := norm_sub_le (w s - a i0) (w s - a k)
      have e : w s - a i0 - (w s - a k) = a k - a i0 := by ring
      rw [e] at h4
      linarith
  refine ⟨i0, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c := (2 * η) ^ (univ.erase i0).card with hcdef
  have hcpos : 0 < c := by positivity
  obtain ⟨t1, ht1, ht1T, hg1⟩ := hsmall (ε * c) (by positivity)
  have hmem : Ioo ((max t0 t1 : ℝ) : EReal) (T : EReal) ∈ 𝓝[<] (T : EReal) :=
    Ioo_mem_nhdsLT (hv _ (max_lt ht0T ht1T))
  refine mem_of_superset (preimage_mem_comap hmem) ?_
  intro t ht
  have ht' : max t0 t1 < t ∧ t < T :=
    ⟨EReal.coe_lt_coe_iff.mp ht.1, EReal.coe_lt_coe_iff.mp ht.2⟩
  have h0t : t0 ≤ t := (le_max_left _ _).trans ht'.1.le
  have h1t : t1 ≤ t := (le_max_right _ _).trans ht'.1.le
  have hgt : ‖Pf a (w t)‖ < ε * c := lt_of_le_of_lt (hnorm t1 t ht1 h1t (hv t ht'.2)) hg1
  have hprod : c ≤ ∏ j ∈ univ.erase i0, ‖w t - a j‖ := by
    rw [hcdef, ← prod_const]
    apply prod_le_prod (fun j _ => by positivity)
    intro j hj
    have hji : j ≠ i0 := (mem_erase.mp hj).1
    have h3 := hsep j i0 hji
    have h4 := norm_sub_le (w t - a i0) (w t - a j)
    have e : w t - a i0 - (w t - a j) = a j - a i0 := by ring
    rw [e] at h4
    have := hstay t h0t ht'.2
    linarith
  have h5 : ‖Pf a (w t)‖ = ‖w t - a i0‖ * ∏ j ∈ univ.erase i0, ‖w t - a j‖ := by
    rw [norm_Pf, mul_prod_erase univ (fun j => ‖w t - a j‖) (mem_univ i0)]
  show dist (w t) (a i0) < ε
  rw [dist_eq_norm]
  by_contra hcon
  push_neg at hcon
  have : ε * c ≤ ‖w t - a i0‖ * ∏ j ∈ univ.erase i0, ‖w t - a j‖ :=
    mul_le_mul hcon hprod hcpos.le (norm_nonneg _)
  linarith

/-- zeros on the real line of the imaginary part of a complex polynomial: all or finitely many -/
lemma im_poly_zeros (Q : Polynomial ℂ) :
    (∀ s : ℝ, (Q.eval (s : ℂ)).im = 0) ∨ {s : ℝ | (Q.eval (s : ℂ)).im = 0}.Finite := by
  set R : Polynomial ℝ := ∑ k ∈ range (Q.natDegree + 1),
    Polynomial.C ((Q.coeff k).im) * Polynomial.X ^ k with hR
  have hev : ∀ s : ℝ, R.eval s = (Q.eval (s : ℂ)).im := by
    intro s
    rw [hR, eval_finset_sum, eval_eq_sum_range, im_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X,
      ← ofReal_pow, im_mul_ofReal]
  by_cases h : R = 0
  · left; intro s; rw [← hev, h, eval_zero]
  · right
    refine (finite_setOfPred_isRoot h).subset fun s hs => ?_
    show R.IsRoot s
    rw [Polynomial.IsRoot, hev]; exact hs

/-- the polynomial with roots a -/
noncomputable def Pp (a : Fin n → ℂ) : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (a i))

/-- evaluation of Pp -/
lemma eval_Pp (a : Fin n → ℂ) (u : ℂ) : (Pp a).eval u = Pf a u := by
  simp [Pp, Pf, eval_prod]

/-- P is onto -/
lemma Pf_surj (hn : 1 ≤ n) (a : Fin n → ℂ) (y : ℂ) : ∃ u, Pf a u = y := by
  have hdeg : (Pp a).natDegree = n := by
    unfold Pp
    rw [natDegree_finsetProd_X_sub_C_eq_card]; simp
  have hpos : 0 < (Pp a).degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have h2 : (Pp a - Polynomial.C y).degree ≠ 0 := by
    rw [degree_sub_C hpos]; exact hpos.ne'
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ h2
  refine ⟨u, ?_⟩
  rw [Polynomial.IsRoot, eval_sub, eval_C, eval_Pp] at hu
  exact sub_eq_zero.mp hu

/-- the preimage under P of a real line through 0 is Lebesgue null -/
lemma null_line (hn : 1 ≤ n) (a : Fin n → ℂ) (v : ℂ) (hv : v ≠ 0) :
    volume {x : ℂ | ((starRingEnd ℂ) v * Pf a x).im = 0} = 0 := by
  set Z : Set ℂ := {x : ℂ | ((starRingEnd ℂ) v * Pf a x).im = 0} with hZ
  have hZc : IsClosed Z :=
    isClosed_eq (continuous_im.comp (continuous_const.mul (continuous_Pf a)))
      continuous_const
  set f : ℝ → ℝ → ℝ :=
    fun s t => ((starRingEnd ℂ) v * Pf a ((s : ℂ) + (t : ℂ) * Complex.I)).im with hf
  have h1 : ∀ t : ℝ, (∀ s, f s t = 0) ∨ {s | f s t = 0}.Finite := by
    intro t
    have hev : ∀ s : ℝ, (Polynomial.C ((starRingEnd ℂ) v) *
        (Pp a).comp (Polynomial.X + Polynomial.C ((t : ℂ) * Complex.I))).eval (s : ℂ)
        = (starRingEnd ℂ) v * Pf a ((s : ℂ) + (t : ℂ) * Complex.I) := by
      intro s
      rw [eval_mul, eval_C, eval_comp, eval_add,
        eval_X, eval_C, eval_Pp]
    have := im_poly_zeros (Polynomial.C ((starRingEnd ℂ) v) *
        (Pp a).comp (Polynomial.X + Polynomial.C ((t : ℂ) * Complex.I)))
    simp only [hev] at this
    exact this
  have h2 : ∀ s : ℝ, (∀ t, f s t = 0) ∨ {t | f s t = 0}.Finite := by
    intro s
    have hev : ∀ t : ℝ, (Polynomial.C ((starRingEnd ℂ) v) *
        (Pp a).comp (Polynomial.C (s : ℂ) + Polynomial.X * Polynomial.C Complex.I)).eval (t : ℂ)
        = (starRingEnd ℂ) v * Pf a ((s : ℂ) + (t : ℂ) * Complex.I) := by
      intro t
      rw [eval_mul, eval_C, eval_comp, eval_add,
        eval_mul, eval_X, eval_C, eval_C, eval_Pp]
    have := im_poly_zeros (Polynomial.C ((starRingEnd ℂ) v) *
        (Pp a).comp (Polynomial.C (s : ℂ) + Polynomial.X * Polynomial.C Complex.I))
    simp only [hev] at this
    exact this
  have h3 : ∃ s t, f s t ≠ 0 := by
    obtain ⟨u, hu⟩ := Pf_surj hn a (Complex.I * v)
    refine ⟨u.re, u.im, ?_⟩
    simp only [hf, re_add_im, hu]
    have e : (starRingEnd ℂ) v * (Complex.I * v) = Complex.I * (normSq v : ℂ) := by
      rw [← mul_conj]; ring
    rw [e, Complex.I_mul_im, ofReal_re]
    exact fun h => hv (normSq_eq_zero.mp h)
  set B : Set ℝ := {s | ∀ t, f s t = 0} with hB
  have hBfin : B.Finite := by
    by_contra hinf
    obtain ⟨s0, t0, h⟩ := h3
    rcases h1 t0 with hall | hfin
    · exact h (hall s0)
    · exact hinf (hfin.subset fun s hs => hs t0)
  have hpre : volume Z = volume (measurableEquivRealProd.symm ⁻¹' Z) := by
    have := volume_preserving_equiv_real_prod.measure_preimage_equiv
      (measurableEquivRealProd.symm ⁻¹' Z)
    rw [← this]
    congr 1 <;> (ext z; simp)
  rw [hpre, Measure.volume_eq_prod,
    Measure.measure_prod_null (measurableEquivRealProd.symm.measurable hZc.measurableSet)]
  have hBnull : volume B = 0 := hBfin.measure_zero volume
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun s hs => ?_) hBnull
  by_contra hsB
  apply hs
  rcases h2 s with hall | hfin
  · exact absurd hall hsB
  · refine measure_mono_null (fun t ht => ?_) (hfin.measure_zero volume)
    have e : measurableEquivRealProd.symm (s, t) = (s : ℂ) + (t : ℂ) * Complex.I := by
      rw [measurableEquivRealProd_symm_apply]
      apply Complex.ext <;> simp
    have ht' : measurableEquivRealProd.symm (s, t) ∈ Z := ht
    rw [e] at ht'
    exact ht'

/-- D at a root -/
lemma Df_root (a : Fin n → ℂ) (i : Fin n) :
    Df a (a i) = ∏ j ∈ univ.erase i, (a i - a j) := by
  unfold Df
  rw [sum_eq_single i]
  · intro k _ hk
    exact prod_eq_zero (mem_erase.mpr ⟨hk.symm, mem_univ i⟩) (sub_self _)
  · intro h; exact absurd (Finset.mem_univ i) h

/-- D does not vanish at a root when the roots are distinct -/
lemma Df_root_ne (a : Fin n → ℂ) (ha : Function.Injective a) (i : Fin n) : Df a (a i) ≠ 0 := by
  rw [Df_root]
  exact prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun e => (mem_erase.mp hj).1 (ha e).symm

/-- D has finitely many zeros -/
lemma crit_finite (hn : 1 ≤ n) (a : Fin n → ℂ) (ha : Function.Injective a) :
    {c | Df a c = 0}.Finite := by
  set Dp : Polynomial ℂ :=
    ∑ i, ∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (a j)) with hDp
  have hev : ∀ c, Dp.eval c = Df a c := fun c => by
    simp [hDp, Df, eval_finset_sum, eval_prod]
  have hne : Dp ≠ 0 := by
    intro h
    have := hev (a ⟨0, hn⟩)
    rw [h, eval_zero] at this
    exact Df_root_ne a ha _ this.symm
  refine (finite_setOfPred_isRoot hne).subset fun c hc => ?_
  show Dp.IsRoot c
  rw [Polynomial.IsRoot, hev]; exact hc

/-- almost every point of the complex plane is non-exceptional -/
theorem ae_good (hn : 1 ≤ n) (a : Fin n → ℂ) (ha : Function.Injective a) :
    ∀ᵐ x ∂(volume : Measure ℂ),
      ∀ c, Df a c = 0 → ((starRingEnd ℂ) (Pf a c) * Pf a x).im ≠ 0 := by
  rw [ae_iff]
  have hfin := crit_finite hn a ha
  have hsub : {x | ¬ ∀ c, Df a c = 0 → ((starRingEnd ℂ) (Pf a c) * Pf a x).im ≠ 0} ⊆
      ⋃ c ∈ {c | Df a c = 0}, {x | ((starRingEnd ℂ) (Pf a c) * Pf a x).im = 0} := by
    intro x hx
    by_contra hnot
    apply hx
    intro c hc him
    exact hnot (mem_biUnion hc him)
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff hfin.countable]
  intro c hc
  apply null_line hn a
  intro h0
  obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp h0
  have hci : c = a i := sub_eq_zero.mp hi
  rw [hci] at hc
  exact Df_root_ne a ha i hc

/-- transport of the field under a linear isometry equivalence -/
lemma Fg_map {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (e : V ≃ₗᵢ[ℝ] V') (z : Fin n → V) (x : V) :
    e (Fg z x) = Fg (fun i => e (z i)) (e x) := by
  unfold Fg
  rw [map_neg, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h : ‖e x - e (z i)‖ = ‖x - z i‖ := by rw [← map_sub, e.norm_map]
  rw [map_smul, map_sub, h]

/-- transport of integral curves under a linear isometry equivalence -/
lemma Curve_map {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (e : V ≃ₗᵢ[ℝ] V') (z : Fin n → V) (x : V) (τ : EReal) (Y : ℝ → V)
    (h : Curve z x τ Y) : Curve (fun i => e (z i)) (e x) τ (fun t => e (Y t)) := by
  refine ⟨h.1, by show e (Y 0) = e x; rw [h.2.1], fun t h0 hT => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2 t h0 hT
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact h1 ⟨i, e.injective hi⟩
  · rw [← Fg_map]
    exact (e.toContinuousLinearEquiv : V →L[ℝ] V').hasFDerivAt.comp_hasDerivWithinAt t h2

end OMA.P_mo_448829

open OMA.P_mo_448829

theorem OMA.solution : type_of% @OMA.S_mo_448829.main := by
  intro n hn z hz
  set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm with he
  set a : Fin n → ℂ := fun i => e (z i) with ha
  have hainj : Function.Injective a := fun i j h => hz (e.injective h)
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hgood := ae_good hn a hainj
  have hgood' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ c, Df a c = 0 → ((starRingEnd ℂ) (Pf a c) * Pf a (e x)).im ≠ 0 :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually hgood
  filter_upwards [hgood'] with x hx τ Y hY
  have hY1 : Curve z x τ Y := hY.1
  have hc := Curve_map e z x τ Y hY1
  have hmax : ∀ (T' : EReal) (w' : ℝ → ℂ), Curve a (e x) T' w' → T' ≤ τ := by
    intro T' w' hc'
    have h := Curve_map e.symm a (e x) T' w' hc'
    have e1 : (fun i => e.symm (a i)) = z := by funext i; simp [ha]
    rw [e1, e.symm_apply_apply] at h
    have h' : IsIntegralCurve z x T' (fun t => e.symm (w' t)) := h
    exact hY.2 T' (fun t => e.symm (w' t)) h'
  obtain ⟨i, hi⟩ := core hn a hainj (e x) hx τ (fun t => e (Y t)) hc hmax
  refine ⟨i, ?_⟩
  have hcont : Filter.Tendsto (fun y => e.symm y) (𝓝 (a i)) (𝓝 (e.symm (a i))) :=
    e.symm.continuous.tendsto _
  have hcomp := hcont.comp hi
  have hfun : ((fun y => e.symm y) ∘ fun t => e (Y t)) = Y := by funext t; simp
  have hzi : e.symm (a i) = z i := by simp [ha]
  rw [hfun, hzi] at hcomp
  exact hcomp
