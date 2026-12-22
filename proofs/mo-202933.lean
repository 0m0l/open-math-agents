import OMAStatements.S_mo_202933
import Mathlib

namespace LabA
open OMA.S_mo_202933

/-- The witness: P 0 0 = P 0 1 = P 1 0 = 1/8, P 1 1 = 5/8. -/
noncomputable def P : Fin 2 → Fin 2 → ℝ := ![![1/8, 1/8], ![1/8, 5/8]]

/-- Both marginals. -/
noncomputable def w : Fin 2 → ℝ := ![1/4, 3/4]

/-- The mean-zero direction. -/
noncomputable def u : Fin 2 → ℝ := ![3, -1]

/-- The p-norm of `u` with respect to `w`. -/
noncomputable def A (p : ℝ) : ℝ := ((1/4 : ℝ) * (3:ℝ) ^ p + 3/4) ^ (1 / p)

lemma P00 : P 0 0 = 1/8 := by simp [P]
lemma P01 : P 0 1 = 1/8 := by simp [P]
lemma P10 : P 1 0 = 1/8 := by simp [P]
lemma P11 : P 1 1 = 5/8 := by simp [P]
lemma w0 : w 0 = 1/4 := by simp [w]
lemma w1 : w 1 = 3/4 := by simp [w]
lemma u0 : u 0 = 3 * 1 := by simp [u]
lemma u1 : u 1 = -1 := by simp [u]

lemma margX' : ∀ x : Fin 2, ∑ y, P x y = w x := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.sum_univ_two] <;> norm_num [P00, P01, P10, P11, w0, w1]

lemma margY' : ∀ y : Fin 2, ∑ x, P x y = w y := by
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.sum_univ_two] <;> norm_num [P00, P01, P10, P11, w0, w1]

lemma margX : (fun x => ∑ y, P x y) = w := funext margX'

lemma margY : (fun y => ∑ x, P x y) = w := funext margY'

lemma A_pos (p : ℝ) : 0 < A p := by
  unfold A
  apply Real.rpow_pos_of_pos
  have : 0 < (3:ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  linarith

/-- Homogeneity: a function of the form `l * u` has p-norm `|l| * A p`. -/
lemma pnorm_scale (p : ℝ) (hp : 0 < p) (l : ℝ) (f : Fin 2 → ℝ)
    (hf0 : f 0 = 3 * l) (hf1 : f 1 = -l) : pnorm w f p = |l| * A p := by
  have h3 : |(3:ℝ)| = 3 := abs_of_pos (by norm_num)
  have hl : 0 ≤ |l| ^ p := Real.rpow_nonneg (abs_nonneg l) p
  have h3p : 0 < (3:ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hsum : ∑ x, w x * |f x| ^ p = |l| ^ p * ((1/4 : ℝ) * (3:ℝ) ^ p + 3/4) := by
    rw [Fin.sum_univ_two, hf0, hf1, abs_mul, abs_neg, h3,
      Real.mul_rpow (by norm_num) (abs_nonneg l), w0, w1]
    ring
  unfold pnorm A
  rw [hsum, Real.mul_rpow hl (by linarith), ← Real.rpow_mul (abs_nonneg l),
    mul_one_div_cancel hp.ne', Real.rpow_one]

lemma num_eq (l m : ℝ) (f g : Fin 2 → ℝ) (hf0 : f 0 = 3 * l) (hf1 : f 1 = -l)
    (hg0 : g 0 = 3 * m) (hg1 : g 1 = -m) :
    ∑ x, ∑ y, P x y * f x * g y = l * m := by
  simp only [Fin.sum_univ_two, P00, P01, P10, P11, hf0, hf1, hg0, hg1]
  ring

lemma u_mean : ∑ x, w x * u x = 0 := by
  rw [Fin.sum_univ_two, w0, w1, u0, u1]
  norm_num

lemma pnorm_u (p : ℝ) (hp : 0 < p) : pnorm w u p = A p := by
  rw [pnorm_scale p hp 1 u u0 u1, abs_one, one_mul]

lemma num_u : ∑ x, ∑ y, P x y * u x * u y = 1 := by
  rw [num_eq 1 1 u u u0 u1 u0 u1, one_mul]

/-- Every admissible ratio is at most `1 / (A p * A q)`. -/
lemma elem_le (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (f g : Fin 2 → ℝ)
    (hf : ∑ x, w x * f x = 0) (hg : ∑ y, w y * g y = 0)
    (hfn : pnorm w f p ≠ 0) (hgn : pnorm w g q ≠ 0) :
    (∑ x, ∑ y, P x y * f x * g y) / (pnorm w f p * pnorm w g q) ≤ 1 / (A p * A q) := by
  rw [Fin.sum_univ_two, w0, w1] at hf hg
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = -f 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = -g 1 := ⟨_, rfl⟩
  have hf0 : f 0 = 3 * l := by rw [hl]; linarith
  have hg0 : g 0 = 3 * m := by rw [hm]; linarith
  have hf1 : f 1 = -l := by rw [hl]; ring
  have hg1 : g 1 = -m := by rw [hm]; ring
  have e1 := pnorm_scale p hp l f hf0 hf1
  have e2 := pnorm_scale q hq m g hg0 hg1
  have en := num_eq l m f g hf0 hf1 hg0 hg1
  have hAp := A_pos p
  have hAq := A_pos q
  rw [e1] at hfn
  rw [e2] at hgn
  have hlpos : 0 < |l| :=
    lt_of_le_of_ne (abs_nonneg _) (fun h => hfn (by rw [← h, zero_mul]))
  have hmpos : 0 < |m| :=
    lt_of_le_of_ne (abs_nonneg _) (fun h => hgn (by rw [← h, zero_mul]))
  rw [en, e1, e2, div_le_div_iff₀ (mul_pos (mul_pos hlpos hAp) (mul_pos hmpos hAq))
    (mul_pos hAp hAq)]
  have h1 : l * m ≤ |l| * |m| := by
    rw [← abs_mul]; exact le_abs_self _
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos hAp hAq).le]

lemma mem_set (p : ℝ) (hp : 0 < p) (hq : 0 < p / (p - 1)) :
    1 / (A p * A (p / (p - 1))) ∈ {r : ℝ | ∃ (f : Fin 2 → ℝ) (g : Fin 2 → ℝ),
    ∑ x, (∑ y, P x y) * f x = 0 ∧ ∑ y, (∑ x, P x y) * g y = 0 ∧
    pnorm (fun x => ∑ y, P x y) f p ≠ 0 ∧ pnorm (fun y => ∑ x, P x y) g (p / (p - 1)) ≠ 0 ∧
    r = (∑ x, ∑ y, P x y * f x * g y) /
      (pnorm (fun x => ∑ y, P x y) f p * pnorm (fun y => ∑ x, P x y) g (p / (p - 1)))} := by
  refine ⟨u, u, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [margX']; exact u_mean
  · simp only [margY']; exact u_mean
  · rw [margX, pnorm_u p hp]; exact (A_pos p).ne'
  · rw [margY, pnorm_u _ hq]; exact (A_pos _).ne'
  · rw [margX, margY, pnorm_u p hp, pnorm_u _ hq, num_u]

lemma set_le (p : ℝ) (hp : 0 < p) (hq : 0 < p / (p - 1)) :
    ∀ r ∈ {r : ℝ | ∃ (f : Fin 2 → ℝ) (g : Fin 2 → ℝ),
    ∑ x, (∑ y, P x y) * f x = 0 ∧ ∑ y, (∑ x, P x y) * g y = 0 ∧
    pnorm (fun x => ∑ y, P x y) f p ≠ 0 ∧ pnorm (fun y => ∑ x, P x y) g (p / (p - 1)) ≠ 0 ∧
    r = (∑ x, ∑ y, P x y * f x * g y) /
      (pnorm (fun x => ∑ y, P x y) f p * pnorm (fun y => ∑ x, P x y) g (p / (p - 1)))},
    r ≤ 1 / (A p * A (p / (p - 1))) := by
  rintro r ⟨f, g, hf, hg, hfn, hgn, rfl⟩
  simp only [margX'] at hf
  simp only [margY'] at hg
  rw [margX] at hfn ⊢
  rw [margY] at hgn ⊢
  exact elem_le p _ hp hq f g hf hg hfn hgn

/-- The closed form of `rho P p` (needs only `0 < p` and `0 < p / (p - 1)`). -/
lemma rho_eq (p : ℝ) (hp : 0 < p) (hq : 0 < p / (p - 1)) :
    rho P p = 1 / (A p * A (p / (p - 1))) := by
  apply le_antisymm
  · exact csSup_le ⟨_, mem_set p hp hq⟩ (set_le p hp hq)
  · exact le_csSup ⟨_, set_le p hp hq⟩ (mem_set p hp hq)

lemma A2 : A 2 * A 2 = 3 := by
  have h : (1/4 : ℝ) * (3:ℝ) ^ (2:ℝ) + 3/4 = 3 := by
    rw [Real.rpow_two]; norm_num
  unfold A
  rw [h, ← Real.rpow_add (by norm_num)]
  norm_num

lemma three_rpow_three : (3:ℝ) ^ (3:ℝ) = 27 := by
  rw [Real.rpow_ofNat]; norm_num

lemma A3_cube : A 3 ^ 3 = 15/2 := by
  have h : (1/4 : ℝ) * (3:ℝ) ^ (3:ℝ) + 3/4 = 15/2 := by
    rw [three_rpow_three]; norm_num
  unfold A
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma five_le : 5 ≤ (3:ℝ) ^ (3/2 : ℝ) := by
  have hpos : 0 < (3:ℝ) ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : ((3:ℝ) ^ (3/2 : ℝ)) ^ 2 = 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have he : (3/2 : ℝ) * ((2:ℕ) : ℝ) = 3 := by norm_num
    rw [he, three_rpow_three]
  nlinarith

lemma A32_cube : 4 ≤ A (3/2) ^ 3 := by
  have h5 := five_le
  unfold A
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (1/4 : ℝ) * (3:ℝ) ^ (3/2 : ℝ) + 3/4 := ⟨_, rfl⟩
  rw [← hS]
  have hS2 : 2 ≤ S := by rw [hS]; linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have he : (1 / (3/2 : ℝ)) * ((3:ℕ) : ℝ) = ((2:ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast]
  nlinarith

lemma prod_gt : 3 < A 3 * A (3/2) := by
  have h3 := A3_cube
  have h32 := A32_cube
  have hp3 := A_pos 3
  have hp32 := A_pos (3/2)
  apply lt_of_pow_lt_pow_left₀ 3 (mul_pos hp3 hp32).le
  rw [mul_pow, h3]
  norm_num
  linarith

lemma rho2 : rho P 2 = 1/3 := by
  rw [rho_eq 2 (by norm_num) (by norm_num)]
  have h : (2:ℝ) / (2 - 1) = 2 := by norm_num
  rw [h, A2]

lemma rho3 : rho P 3 < 1/3 := by
  rw [rho_eq 3 (by norm_num) (by norm_num)]
  have h : (3:ℝ) / (3 - 1) = 3/2 := by norm_num
  rw [h]
  exact one_div_lt_one_div_of_lt (by norm_num) prod_gt

lemma rho32 : rho P (3/2) < 1/3 := by
  rw [rho_eq (3/2) (by norm_num) (by norm_num)]
  have h : (3/2 : ℝ) / (3/2 - 1) = 3 := by norm_num
  rw [h, mul_comm]
  exact one_div_lt_one_div_of_lt (by norm_num) prod_gt

theorem result : ∃ P : Fin 2 → Fin 2 → ℝ, (∀ x y, 0 ≤ P x y) ∧ ∑ x, ∑ y, P x y = 1 ∧
    ¬ MonotoneOn (rho P) (Set.Ioi 1) ∧ ¬ AntitoneOn (rho P) (Set.Ioi 1) := by
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two, P00, P01, P10, P11]
    norm_num
  · simp only [Fin.sum_univ_two, P00, P01, P10, P11]
    norm_num
  · intro h
    have h23 := h (show (2:ℝ) ∈ Set.Ioi 1 by norm_num) (show (3:ℝ) ∈ Set.Ioi 1 by norm_num)
      (by norm_num : (2:ℝ) ≤ 3)
    rw [rho2] at h23
    linarith [rho3]
  · intro h
    have h23 := h (show (3/2 : ℝ) ∈ Set.Ioi 1 by norm_num) (show (2:ℝ) ∈ Set.Ioi 1 by norm_num)
      (by norm_num : (3/2 : ℝ) ≤ 2)
    rw [rho2] at h23
    linarith [rho32]

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_202933.main := LabA.result
