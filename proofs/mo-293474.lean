import OMAStatements.S_mo_293474
import Mathlib

namespace OMA293474

open Finset OMA.S_mo_293474

variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq H]

theorem push_add (F : G → H) (u v : G → ℝ) (h : H) :
    push F (fun g => u g + v g) h = push F u h + push F v h := by
  simp only [push, Finset.sum_add_distrib]

theorem sum_card (F : G → H) : ∑ h, ((fiber F h).card : ℝ) = Fintype.card G := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset H))
    (f := F) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_univ] at this
  rw [this]
  push_cast
  rfl

theorem empty_push (F : G → H) (r : G → ℝ) (h : H) (hc : (fiber F h).card = 0) :
    push F r h = 0 := by
  rw [Finset.card_eq_zero] at hc
  simp [push, hc]

theorem abs_le_sqrt (F : G → H) (r : G → ℝ) :
    ∑ h, |push F r h| ≤ Real.sqrt ((Fintype.card G : ℝ) * energy F r) := by
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset H)
    (fun h => Real.sqrt ((fiber F h).card : ℝ))
    (fun h => |push F r h| / Real.sqrt ((fiber F h).card : ℝ))
  have e1 : ∀ h, Real.sqrt ((fiber F h).card : ℝ) *
      (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) = |push F r h| := by
    intro h
    by_cases hc : (fiber F h).card = 0
    · simp [hc, empty_push F r h hc]
    · have : 0 < Real.sqrt ((fiber F h).card : ℝ) := by
        apply Real.sqrt_pos.mpr; exact_mod_cast Nat.pos_of_ne_zero hc
      field_simp
  have e2 : ∀ h, Real.sqrt ((fiber F h).card : ℝ) ^ 2 = ((fiber F h).card : ℝ) := by
    intro h; exact Real.sq_sqrt (by positivity)
  have e3 : ∀ h, (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) ^ 2 =
      (push F r h) ^ 2 / ((fiber F h).card : ℝ) := by
    intro h
    rw [div_pow, sq_abs, e2]
  simp only [e1, e2, e3] at hcs
  rw [sum_card] at hcs
  exact hcs

theorem energy_le (F : G → H) (r : G → ℝ) : energy F r ≤ ∑ g, r g ^ 2 := by
  have hfib : ∑ g, r g ^ 2 = ∑ h, ∑ g ∈ fiber F h, r g ^ 2 := by
    rw [← Finset.sum_fiberwise (univ : Finset G) F (fun g => r g ^ 2)]
    rfl
  rw [hfib]
  apply Finset.sum_le_sum
  intro h _
  by_cases hc : (fiber F h).card = 0
  · rw [hc, Nat.cast_zero, div_zero]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · have hpos : (0 : ℝ) < (fiber F h).card := by exact_mod_cast Nat.pos_of_ne_zero hc
    rw [div_le_iff₀ hpos, mul_comm]
    exact sq_sum_le_card_mul_sum_sq

theorem energy_bilin (F : G → H) (r : G → ℝ) (I : Type) [Fintype I] (a : I → ℝ)
    (φ : I → G → ℝ) (hr : ∀ g, r g = ∑ i, a i * φ i g) :
    energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  have hp : ∀ h, push F r h = ∑ i, a i * push F (φ i) h := by
    intro h
    simp only [push, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
  calc energy F r = ∑ h, ∑ i, ∑ j, a i * a j *
        (push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)) := by
        unfold energy
        apply Finset.sum_congr rfl
        intro h _
        rw [hp, sq, Finset.sum_mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ i, ∑ j, a i * a j * gram F φ i j := by
        unfold gram
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]

end OMA293474

theorem OMA.solution : type_of% @OMA.S_mo_293474.main := by
  intro G H _ _ _ _ _ Q F c k _ _ _ _ l
  refine ⟨?_, OMA293474.energy_le F _, fun I _ a φ hr => OMA293474.energy_bilin F _ I a φ hr⟩
  have hsplit : ∀ h, OMA.S_mo_293474.push F (OMA.S_mo_293474.discrepancy Q k) h =
      OMA.S_mo_293474.push F l h +
        OMA.S_mo_293474.push F (fun g => OMA.S_mo_293474.discrepancy Q k g - l g) h := by
    intro h
    rw [← OMA293474.push_add]
    congr 1
    funext g
    ring
  have h1 : OMA.S_mo_293474.observed F (OMA.S_mo_293474.discrepancy Q k) ≤
      OMA.S_mo_293474.observed F l + ∑ h, |OMA.S_mo_293474.push F
        (fun g => OMA.S_mo_293474.discrepancy Q k g - l g) h| := by
    simp only [OMA.S_mo_293474.observed]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    rw [hsplit]
    exact abs_add_le _ _
  exact h1.trans (add_le_add le_rfl (OMA293474.abs_le_sqrt F _))
