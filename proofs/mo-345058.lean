import OMAStatements.S_mo_345058
import Mathlib.Tactic.Linarith

/-!
Proof of strict monotonicity of `flux p t = |t|^{p-2} t` (`p ≥ 2`) and uniqueness of weak
solutions to the anisotropic `p⃗`-Laplace equation:
1. Show `StrictMono (flux p)` by splitting `p = 2` vs `p > 2` and using `Real.rpow_lt_rpow` on
   `[0, ∞)` together with oddness `flux p (-t) = -flux p t`.
2. Subtract the two weak equations to obtain `∫ D ∂μ = 0` where `D ≥ 0` is a sum of nonnegative
   monotonicity terms; `MeasureTheory.integral_eq_zero_iff_of_nonneg` gives `D =ᵐ[μ] 0`, forcing
   `u =ᵐ[μ] v` and `Du i =ᵐ[μ] Dv i` for every `i`.
-/

namespace OMA.P_mo_345058

open OMA.S_mo_345058 MeasureTheory

private lemma flux_neg (p t : ℝ) : flux p (-t) = -flux p t := by
  simp [flux, abs_neg]

private lemma flux_eq_rpow_of_nonneg {p t : ℝ} (hp : 2 ≤ p) (ht : 0 ≤ t) :
    flux p t = t ^ (p - 1) := by
  unfold flux
  rw [abs_of_nonneg ht]
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have h1 : p - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow h1]
  · calc t ^ (p - 2) * t = t ^ (p - 2) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ ((p - 2) + 1) := (Real.rpow_add htpos _ _).symm
      _ = t ^ (p - 1) := by ring_nf

private lemma strictMono_flux {p : ℝ} (hp : 2 ≤ p) : StrictMono (flux p) := by
  intro a b hab
  have hp1 : 0 < p - 1 := by linarith
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans (le_of_lt hab)
    rw [flux_eq_rpow_of_nonneg hp ha, flux_eq_rpow_of_nonneg hp hb]
    exact Real.rpow_lt_rpow ha hab hp1
  · push Not at ha
    by_cases hb : 0 ≤ b
    · have hfa : flux p a < 0 := by
        have hpos : 0 < -a := by linarith
        have h1 : 0 < flux p (-a) := by
          rw [flux_eq_rpow_of_nonneg hp (le_of_lt hpos)]
          exact Real.rpow_pos_of_pos hpos _
        rw [flux_neg] at h1
        linarith
      have hfb : 0 ≤ flux p b := by
        rw [flux_eq_rpow_of_nonneg hp hb]
        exact Real.rpow_nonneg hb _
      linarith
    · push Not at hb
      have hlt : -b < -a := by linarith
      have hpos : 0 ≤ -b := by linarith
      have h1 : flux p (-b) < flux p (-a) := by
        rw [flux_eq_rpow_of_nonneg hp hpos, flux_eq_rpow_of_nonneg hp (hpos.trans (le_of_lt hlt))]
        exact Real.rpow_lt_rpow hpos hlt hp1
      rw [flux_neg, flux_neg] at h1
      linarith

private lemma flux_mono_pos {p a b : ℝ} (hp : 2 ≤ p) (hne : a ≠ b) :
    0 < (flux p a - flux p b) * (a - b) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (strictMono_flux hp hlt)) (sub_neg.mpr hlt)
  · exact mul_pos (sub_pos.mpr (strictMono_flux hp hgt)) (sub_pos.mpr hgt)

private lemma flux_mono_nonneg {p a b : ℝ} (hp : 2 ≤ p) :
    0 ≤ (flux p a - flux p b) * (a - b) := by
  by_cases h : a = b
  · simp [h]
  · exact le_of_lt (flux_mono_pos hp h)

end OMA.P_mo_345058

open OMA.S_mo_345058 OMA.P_mo_345058 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_345058.main := by
  refine ⟨fun p a b hp hne => flux_mono_pos hp hne, ?_⟩
  intro Ω _ μ n p q u v f Du Dv hp hq hIu hIv hequ heqv
  let D : Ω → ℝ := fun x =>
    (∑ i : Fin n, (flux (p i) (Du i x) - flux (p i) (Dv i x)) * (Du i x - Dv i x)) +
      (flux q (u x) - flux q (v x)) * (u x - v x)
  have hDeq : D = fun x =>
      ((∑ i : Fin n, flux (p i) (Du i x) * (Du i x - Dv i x)) + flux q (u x) * (u x - v x)) -
      ((∑ i : Fin n, flux (p i) (Dv i x) * (Du i x - Dv i x)) + flux q (v x) * (u x - v x)) := by
    ext x
    dsimp only [D]
    have hsum : (∑ i : Fin n, (flux (p i) (Du i x) - flux (p i) (Dv i x)) * (Du i x - Dv i x)) =
        (∑ i : Fin n, flux (p i) (Du i x) * (Du i x - Dv i x)) -
        (∑ i : Fin n, flux (p i) (Dv i x) * (Du i x - Dv i x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    ring
  have hID : Integrable D μ := by
    rw [hDeq]
    exact hIu.sub hIv
  have hD0 : ∫ x, D x ∂μ = 0 := by
    rw [hDeq, integral_sub hIu hIv, hequ, heqv, sub_self]
  have hDnonneg : 0 ≤ D := fun x =>
    add_nonneg (Finset.sum_nonneg fun i _ => flux_mono_nonneg (hp i)) (flux_mono_nonneg hq)
  have hDae : D =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hDnonneg hID).mp hD0
  refine ⟨?_, fun i => ?_⟩
  · filter_upwards [hDae] with x hx
    change D x = 0 at hx
    have hsum_nn : 0 ≤ ∑ i : Fin n,
        (flux (p i) (Du i x) - flux (p i) (Dv i x)) * (Du i x - Dv i x) :=
      Finset.sum_nonneg fun i _ => flux_mono_nonneg (hp i)
    have hq_nn : 0 ≤ (flux q (u x) - flux q (v x)) * (u x - v x) := flux_mono_nonneg hq
    have hq_zero : (flux q (u x) - flux q (v x)) * (u x - v x) = 0 := by
      dsimp only [D] at hx
      linarith
    by_contra hne
    have hpos := flux_mono_pos hq hne
    linarith
  · filter_upwards [hDae] with x hx
    change D x = 0 at hx
    have hq_nn : 0 ≤ (flux q (u x) - flux q (v x)) * (u x - v x) := flux_mono_nonneg hq
    have hsum_nn : 0 ≤ ∑ j : Fin n,
        (flux (p j) (Du j x) - flux (p j) (Dv j x)) * (Du j x - Dv j x) :=
      Finset.sum_nonneg fun j _ => flux_mono_nonneg (hp j)
    have hsum_zero : ∑ j : Fin n,
        (flux (p j) (Du j x) - flux (p j) (Dv j x)) * (Du j x - Dv j x) = 0 := by
      dsimp only [D] at hx
      linarith
    have hi_zero : (flux (p i) (Du i x) - flux (p i) (Dv i x)) * (Du i x - Dv i x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => flux_mono_nonneg (hp j)).mp hsum_zero i
        (Finset.mem_univ i)
    by_contra hne
    have hpos := flux_mono_pos (hp i) hne
    linarith
