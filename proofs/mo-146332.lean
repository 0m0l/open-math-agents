import OMAStatements.S_mo_146332
import Mathlib

namespace OMA_H_S
open OMA.S_mo_146332

lemma ks {d : ℕ} (i j : Fin d) : kdelta i j = kdelta j i := by
  unfold kdelta; simp [eq_comm]

lemma sum_kd {d : ℕ} (f : Fin d → ℝ) (k : Fin d) : ∑ j, f j * kdelta k j = f k := by
  unfold kdelta; simp
lemma sum_kd' {d : ℕ} (f : Fin d → ℝ) (k : Fin d) : ∑ j, f j * kdelta j k = f k := by
  unfold kdelta; simp
lemma sum_dd (d : ℕ) : ∑ j : Fin d, kdelta j j = d := by
  unfold kdelta; simp

lemma ric_kn {d : ℕ} (P : Fin d → Fin d → ℝ) (i k : Fin d) :
    ∑ j, kNom P kdelta i j k j = ((d:ℝ) - 2) * P i k + (∑ j, P j j) * kdelta i k := by
  unfold kNom
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin d, P i k * kdelta j j = P i k * d := by
    rw [← Finset.mul_sum, sum_dd]
  have h2 : ∑ j : Fin d, P i j * kdelta j k = P i k := sum_kd' (fun j => P i j) k
  have h3 : ∑ j : Fin d, P j k * kdelta i j = P i k := sum_kd (fun j => P j k) i
  have h4 : ∑ j : Fin d, P j j * kdelta i k = (∑ j, P j j) * kdelta i k := by
    rw [Finset.sum_mul]
  rw [h1,h2,h3,h4]; ring

lemma ric_weyl {d : ℕ} (hd : 3 ≤ d) (R : Fin d → Fin d → Fin d → Fin d → ℝ) (i k : Fin d) :
    ricOf (weylOf R) i k = 0 := by
  have h3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  have a : (d:ℝ) - 2 ≠ 0 := by intro h; linarith
  have b : (d:ℝ) - 1 ≠ 0 := by intro h; linarith
  have tr : ∑ j, schoutenOf R j j = scalOf R / (2 * ((d:ℝ) - 1)) := by
    unfold schoutenOf
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dd]
    change (scalOf R - _) / _ = _
    field_simp
    ring
  unfold ricOf weylOf
  rw [Finset.sum_sub_distrib, ric_kn, tr]
  change ricOf R i k - _ = 0
  unfold schoutenOf
  field_simp
  ring

lemma ric_symm {d : ℕ} (R : Fin d → Fin d → Fin d → Fin d → ℝ)
    (h3 : ∀ a b c e, R c e a b = R a b c e) (i k : Fin d) : ricOf R i k = ricOf R k i := by
  unfold ricOf
  exact Finset.sum_congr rfl (fun j _ => h3 _ _ _ _)

lemma sch_symm {d : ℕ} (R : Fin d → Fin d → Fin d → Fin d → ℝ)
    (h3 : ∀ a b c e, R c e a b = R a b c e) (i k : Fin d) : schoutenOf R i k = schoutenOf R k i := by
  unfold schoutenOf
  rw [ric_symm R h3, ks]

lemma sf_ric {d : ℕ} (K : ℝ) (i k : Fin d) :
    ricOf (spaceForm (d := d) K) i k = ((d : ℝ) - 1) * K * kdelta i k := by
  unfold ricOf spaceForm
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dd]
  have : ∑ j : Fin d, kdelta i j * kdelta j k = kdelta i k := sum_kd' (fun j => kdelta i j) k
  rw [this]; ring

lemma sf_scal {d : ℕ} (K : ℝ) : scalOf (spaceForm (d := d) K) = (d : ℝ) * ((d : ℝ) - 1) * K := by
  unfold scalOf
  simp only [sf_ric]
  rw [← Finset.mul_sum, sum_dd]; ring

end OMA_H_S

open OMA.S_mo_146332 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_146332.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d R i j k l hd h1 h2 h3
    refine ⟨?_, ?_, ?_, ric_weyl hd R i k⟩
    · unfold weylOf kNom; rw [h1 i j k l]; ring
    · unfold weylOf kNom; rw [h2 i j k l]; ring
    · unfold weylOf kNom
      rw [h3 i j k l, sch_symm R h3 k i, sch_symm R h3 l j, sch_symm R h3 k j, sch_symm R h3 l i,
        ks k i, ks l j, ks k j, ks l i]
      ring
  · intro R i j k l r h1 h2 h3
    have z1 : ∀ a c e, R a a c e = 0 := fun a c e => by have := h1 a a c e; linarith
    have z2 : ∀ a b c, R a b c c = 0 := fun a b c => by have := h2 a b c c; linarith
    have e1 : R 1 0 0 1 = -R 0 1 0 1 := h1 0 1 0 1
    have e2 : R 0 1 1 0 = -R 0 1 0 1 := h2 0 1 0 1
    have e3 : R 1 0 1 0 = R 0 1 0 1 := by rw [h1 0 1 1 0, e2, neg_neg]
    have hs : scalOf R = 2 * R 0 1 0 1 := by
      simp only [scalOf, ricOf, Fin.sum_univ_two, z1, e3]; ring
    refine ⟨?_, hs, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [spaceForm, kdelta, z1, z2, e1, e2, e3]
    · rw [hs]
      fin_cases i <;> fin_cases k <;>
        simp [ricOf, Fin.sum_univ_two, kdelta, z1, z2, e3]
    · intro hr
      have := Real.pi_ne_zero
      field_simp
      skip
  · intro R i j k l h1 h2 h3
    have z1 : ∀ a c e, R a a c e = 0 := fun a c e => by have := h1 a a c e; linarith
    have z2 : ∀ a b c, R a b c c = 0 := fun a b c => by have := h2 a b c c; linarith
    have s10 : ∀ c e, R 1 0 c e = -R 0 1 c e := fun c e => h1 0 1 c e
    have s20 : ∀ c e, R 2 0 c e = -R 0 2 c e := fun c e => h1 0 2 c e
    have s21 : ∀ c e, R 2 1 c e = -R 1 2 c e := fun c e => h1 1 2 c e
    have t10 : ∀ c e, R c e 1 0 = -R c e 0 1 := fun c e => h2 c e 0 1
    have t20 : ∀ c e, R c e 2 0 = -R c e 0 2 := fun c e => h2 c e 0 2
    have t21 : ∀ c e, R c e 2 1 = -R c e 1 2 := fun c e => h2 c e 1 2
    have p1 : R 0 2 0 1 = R 0 1 0 2 := h3 0 1 0 2
    have p2 : R 1 2 0 1 = R 0 1 1 2 := h3 0 1 1 2
    have p3 : R 1 2 0 2 = R 0 2 1 2 := h3 0 2 1 2
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      (simp [weylOf, kNom, schoutenOf, scalOf, ricOf, Fin.sum_univ_three, kdelta, z1, z2, s10, s20, s21, t10, t20, t21, p1, p2, p3] <;> ring)
  · intro d K lam W i j k l
    refine ⟨fun hd => ⟨sf_ric K i k, sf_scal K, ?_⟩, fun hl => ⟨?_, fun hd => ?_⟩⟩
    · have h3 : (3:ℝ) ≤ d := by exact_mod_cast hd
      have a : (d:ℝ) - 2 ≠ 0 := by intro h; linarith
      have b : (d:ℝ) - 1 ≠ 0 := by intro h; linarith
      have hs : ∀ x y : Fin d, schoutenOf (spaceForm (d := d) K) x y = K/2 * kdelta x y := by
        intro x y
        unfold schoutenOf
        rw [sf_ric, sf_scal]
        field_simp
        ring
      unfold weylOf kNom
      simp only [hs, spaceForm]
      ring
    · rw [show (lam:ℝ) ^ 4 = lam ^ (4:ℝ) by norm_cast, mul_right_comm, ← Real.rpow_add hl]
      norm_num
    · by_cases hW : W < 0
      · exact Or.inr hW
      · left
        push Not at hW
        rw [Real.mul_rpow (Real.rpow_nonneg hl.le _) hW, ← Real.rpow_mul hl.le, mul_right_comm,
          ← Real.rpow_add hl, show (-2:ℝ) * ((d:ℝ)/2) + d = 0 by ring, Real.rpow_zero, one_mul]
  · intro W2 Ric2 R
    refine ⟨fun h => ?_, ?_⟩
    · have e : gb4 W2 Ric2 R = W2 + R^2/6 := by unfold gb4; rw [h]; ring
      exact ⟨e, fun hW => by rw [e]; positivity⟩
    · unfold gb4
      have := Real.pi_ne_zero
      field_simp
      ring
