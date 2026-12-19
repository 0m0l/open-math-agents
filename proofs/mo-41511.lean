import OMAStatements.S_mo_41511
import Mathlib

-- Problem: mo-41511
-- Upstream: https://mathoverflow.net/questions/41511
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_41511 Zsqrtd

namespace OMA.Aux_mo_41511

lemma generator : Ideal.span ({(2 : R)} : Set R) = primeAboveTwo ^ 2 := by
  let u : R := ⟨1, 1⟩
  rw [primeAboveTwo, sq, Ideal.span_pair_mul_span_pair]
  change Ideal.span {(2 : R)} = Ideal.span {2 * 2, 2 * u, u * 2, u * u}
  apply _root_.le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    let I : Ideal R := Ideal.span {2 * 2, 2 * u, u * 2, u * u}
    have h : 2 * u - u * u - 2 * 2 ∈ I :=
      I.sub_mem (I.sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
    have e : 2 * u - u * u - 2 * 2 = 2 := by decide
    rwa [e] at h
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hz with rfl | rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨⟨-2, 1⟩, by decide⟩

lemma ndvd {a b : R} (h : Ideal.span {a} ≤ Ideal.span {b}) : b.norm ∣ a.norm := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.norm, norm_mul _ _⟩

lemma small (a : R) (h : a.norm ≤ 2) : a.im = 0 := by
  rw [norm_def] at h
  by_contra hn
  have : 1 ≤ a.im * a.im := by
    have := mul_self_pos.mpr hn
    omega
  nlinarith [sq_nonneg a.re]

lemma residue (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | h
  · left
    rw [← Int.dvd_iff_emod_eq_zero]
    exact ⟨k^2, by ring⟩
  · exact Or.inr (Int.sq_mod_four_eq_one_of_odd h)

end OMA.Aux_mo_41511

open OMA.Aux_mo_41511

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41511.main) := by
  intro h
  have hn : ¬ primeAboveTwo.IsPrincipal := by
    intro hp
    obtain ⟨a, ha⟩ := hp.principal
    have e := generator
    rw [ha, sq, Ideal.span_singleton_mul_span_singleton] at e
    have he := Int.dvd_antisymm (norm_nonneg (by decide) (2 : R))
      (norm_nonneg (by decide) (a * a)) (ndvd e.ge) (ndvd e.le)
    rw [norm_mul, show (2 : R).norm = 4 by decide] at he
    have ha2 : a.norm = 2 := by
      have := norm_nonneg (by decide) a
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · have : a.norm ≤ 1 := by omega
        nlinarith
      · nlinarith
    have hi := small a ha2.le
    rw [norm_def, hi] at ha2
    have := residue a.re
    rw [sq] at this
    norm_num at ha2
    omega
  obtain ⟨η, x, y, he⟩ := h hn 2 generator
  have hu := (norm_eq_one_iff' (by decide) (η : R)).mpr η.isUnit
  have hi := small (η : R) (by omega)
  rw [norm_def, hi] at hu
  norm_num at hu
  have hr := congrArg Zsqrtd.re he
  simp only [sq, re_mul, im_ofNat, re_ofNat, re_add] at hr
  norm_num at hr
  have ha := residue x.re
  have hb := residue x.im
  rw [sq] at ha hb
  have he' : (η : R).re * 2 = x.re * x.re - 5 * (x.im * x.im) + 4 * y.re := by
    linarith
  have : (η : R).re = 1 ∨ (η : R).re = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa [sq] using hu
  omega
