import OMAStatements.S_mo_496095
import Mathlib.Tactic

open OMA.S_mo_496095 Complex ComplexConjugate

namespace OMA.P_mo_496095

noncomputable def H {n : ℕ} (u v : Fin (n+1) → ℂ) : ℂ :=
  ∑ j, u j * conj (v j)

lemma realH {n : ℕ} (u v : Fin (n+1) → ℂ) : (H u v).re = rInner u v :=
  map_sum reAddGroupHom _ _

lemma diagH {n : ℕ} (u : Fin (n+1) → ℂ) : H u u = (normSqVec u : ℂ) := by
  simp [H, normSqVec, mul_conj, normSq_eq_norm_sq]

lemma swapH {n : ℕ} (u v : Fin (n+1) → ℂ) : H u v = conj (H v u) := by
  simp [H, map_sum, mul_comm]

lemma scaleH {n : ℕ} (c : ℂ) (u v : Fin (n+1) → ℂ) :
    H (fun j => c * u j) v = c * H u v := by
  simp [H, Finset.mul_sum, mul_assoc]

lemma subH {n : ℕ} (u v w : Fin (n+1) → ℂ) :
    H (fun j => u j - v j) w = H u w - H v w := by
  simp [H, sub_mul, Finset.sum_sub_distrib]

lemma scaleHr {n : ℕ} (c : ℂ) (u v : Fin (n+1) → ℂ) :
    H u (fun j => c * v j) = conj c * H u v := by
  rw [swapH, scaleH, map_mul, ← swapH]

lemma subHr {n : ℕ} (u v w : Fin (n+1) → ℂ) :
    H u (fun j => v j - w j) = H u v - H u w := by
  rw [swapH, subH, map_sub, ← swapH, ← swapH]

lemma reSq (w : ℂ) : w.re ^ 2 ≤ normSq w := by
  rw [normSq_apply]
  nlinarith [sq_nonneg w.im]

lemma vecNonneg {n : ℕ} (v : Fin (n+1) → ℂ) : 0 ≤ normSqVec v :=
  Finset.sum_nonneg fun j _ => sq_nonneg ‖v j‖

lemma hessBound {n : ℕ} (z v : Fin (n+1) → ℂ) (hz : ‖z (Fin.last n)‖ ≤ 1) :
    ‖hessF z v‖ ≤ 6 * normSqVec v := by
  have hs := norm_sum_le Finset.univ (fun j : Fin n => (2 : ℂ) * v j.castSucc ^ 2)
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, ← Finset.mul_sum] at hs
  unfold hessF normSqVec
  rw [Fin.sum_univ_castSucc, mul_add]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_pow, Complex.norm_ofNat]
  have ht := mul_le_mul_of_nonneg_right hz (sq_nonneg ‖v (Fin.last n)‖)
  have hp : 0 ≤ ∑ j : Fin n, ‖v j.castSucc‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← Finset.mul_sum, norm_mul, Complex.norm_ofNat]
  linarith

lemma solveCoeff (A B : ℝ) (d q : ℂ) (hB : B = A - normSq d)
    (ha : A ≠ 0) (hb : B ≠ 0) :
    ∃ c : ℂ, (A : ℂ) * c - ((c * d).re : ℂ) * conj d = q := by
  let k := (q * d).re / B
  let c := (q + (k : ℂ) * conj d) / (A : ℂ)
  have hk : (q * d).re = k * B := by dsimp [k]; field_simp
  have hc : (A : ℂ) * c = q + (k : ℂ) * conj d := by
    dsimp [c]
    field_simp [show (A : ℂ) ≠ 0 by exact_mod_cast ha]
  have hp : (c * d).re = k := by
    have h := congrArg (fun w : ℂ => (w * d).re) hc
    change (((A : ℂ) * c) * d).re = ((q + (k : ℂ) * conj d) * d).re at h
    rw [mul_assoc, add_mul, mul_assoc, ← normSq_eq_conj_mul_self] at h
    rw [add_re, mul_re (A : ℂ), mul_re (k : ℂ)] at h
    simp only [ofReal_re, ofReal_im, zero_mul, sub_zero] at h
    rw [hk, hB] at h
    exact (mul_left_cancel₀ ha (by linarith : A * (c*d).re = A * k))
  exact ⟨c, by rw [hc, hp]; ring⟩

end OMA.P_mo_496095

open OMA.P_mo_496095

theorem OMA.solution : type_of% @OMA.S_mo_496095.main := by
  intro n _ z hz hf
  dsimp only
  let a := gradF z
  let t := ‖z (Fin.last n)‖ ^ 2
  let A := 9 * t ^ 2 - 4 * t + 4
  let B := A - t ^ 3
  let d := H a z
  have ht₀ : 0 ≤ t := sq_nonneg _
  have hzsplit : (∑ j : Fin n, ‖z j.castSucc‖ ^ 2) + t = 1 := by
    simpa only [normSqVec, Fin.sum_univ_castSucc] using hz
  have ht₁ : t ≤ 1 := by linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (fun j _ => sq_nonneg ‖z j.castSucc‖)]
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht₀ ht₁
  have ha : (32 / 9 : ℝ) ≤ A := by dsimp [A]; nlinarith [sq_nonneg (9*t-2)]
  have hb : (23 / 9 : ℝ) ≤ B := by dsimp [B]; linarith
  have hzz : H z z = 1 := by rw [diagH, hz]; norm_num
  have haa : H a a = (A : ℂ) := by
    rw [diagH]
    congr 1
    unfold normSqVec
    rw [Fin.sum_univ_castSucc]
    simp only [a, gradF, Fin.snoc_castSucc, Fin.snoc_last, norm_mul, norm_pow, norm_conj,
      Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
    dsimp [A, t] at *
    norm_num
    nlinarith
  have hd : d = conj (z (Fin.last n)) ^ 3 := by
    simp only [d, H, Fin.sum_univ_castSucc, a, gradF, Fin.snoc_castSucc, Fin.snoc_last]
    have h := congrArg conj hf
    simp only [map_add, map_sum, map_pow, map_zero] at h
    have hs : (∑ j : Fin n, 2 * conj (z j.castSucc) * conj (z j.castSucc)) =
        2 * ∑ j : Fin n, conj (z j.castSucc) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    calc
      _ = 2 * ((∑ j : Fin n, conj (z j.castSucc) ^ 2) + conj (z (Fin.last n)) ^ 3) +
          conj (z (Fin.last n)) ^ 3 := by ring
      _ = _ := by rw [h]; ring
  have hdSq : normSq d = t ^ 3 := by rw [hd, map_pow, normSq_conj, normSq_eq_norm_sq]
  have hg : d.re ^ 2 + (-d.im) ^ 2 = t ^ 3 := by rw [← hdSq, normSq_apply]; ring
  have hI (u : Fin (n+1) → ℂ) : rInner u (fun j => I * a j) = (H u a).im := by
    rw [← realH, scaleHr, conj_I]
    simp [neg_mul, I_mul_re]
  change _ ∧ _ ∧ rInner a a = A ∧ rInner (fun j => I * a j) (fun j => I * a j) = A ∧
    rInner a (fun j => I * a j) = 0 ∧ _
  rw [← realH (u := a) (v := z), ← realH (u := fun j => I * a j) (v := z), scaleH, I_mul_re]
  refine ⟨ha, hb, ?_, ?_, ?_, hg, by rw [hg], ?_⟩
  · rw [← realH, haa, ofReal_re]
  · rw [hI, scaleH, haa]; simp
  · rw [hI, haa, ofReal_im]
  intro v
  let N := normSqVec v
  let f := hessF z v
  let q := -f + (N : ℂ) * conj d
  obtain ⟨c, hc⟩ := solveCoeff A B d q (by rw [hdSq]) (by linarith) (by linarith)
  let p := (c * d).re
  let S := fun j => c * a j - (p : ℂ) * z j
  let C := fun j => S j - (N : ℂ) * z j
  have hza : H z a = conj d := swapH _ _
  have hSz : H S z = c * d - p := by rw [show H S z = _ from subH _ _ _, scaleH, scaleH, hzz, mul_one]
  have hSa : H S a = q := by
    rw [show H S a = _ from subH _ _ _, scaleH, scaleH, haa, hza, mul_comm c]
    exact hc
  have hCz : H C z = H S z - N := by rw [show H C z = _ from subH _ _ _, scaleH, hzz, mul_one]
  have hCa : H C a = -f := by rw [show H C a = _ from subH _ _ _, scaleH, hSa, hza]; dsimp [q]; ring
  have hSreal : (H S z).re = 0 := by rw [hSz, sub_re, ofReal_re]; exact sub_self _
  have hEnergy : normSqVec S = (q * conj c).re := by
    rw [← ofReal_re (normSqVec S), ← diagH, show H S S = _ from subHr _ _ _,
      scaleHr, scaleHr, hSa, conj_ofReal, sub_re, mul_re (p : ℂ), ofReal_re, ofReal_im, hSreal]
    simp [mul_comm]
  have hLower : B * normSq c ≤ normSqVec S := by
    have hh := reSq (c*d)
    rw [normSq_mul, hdSq] at hh
    have hc' : q = (A : ℂ) * c - (p : ℂ) * conj d := hc.symm
    have hh' : q * conj c = (A : ℂ) * (normSq c : ℂ) - (p : ℂ) * conj (c*d) := by
      rw [hc', sub_mul, mul_assoc, mul_conj, map_mul, mul_assoc, mul_comm (conj c)]
    rw [hEnergy, hh', sub_re]
    simp only [mul_re (A : ℂ), mul_re (p : ℂ), ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re]
    dsimp [B, p]
    nlinarith
  have hCenergy : normSqVec C = normSqVec S + N ^ 2 := by
    have hZS : (H z S).re = 0 := by rw [swapH, conj_re, hSreal]
    rw [← ofReal_re (normSqVec C), ← diagH, show H C C = _ from subH _ _ _,
      scaleH, show H S C = _ from subHr _ _ _, scaleHr,
      show H z C = _ from subHr _ _ _, scaleHr, diagH, hzz]
    simp [sub_re, mul_re, hSreal, hZS]
    ring
  have hN : 0 ≤ N := vecNonneg v
  have htz : ‖z (Fin.last n)‖ ≤ 1 := by dsimp [t] at ht₁; nlinarith [norm_nonneg (z (Fin.last n))]
  have hdn : ‖d‖ ≤ 1 := by rw [hd, norm_pow, norm_conj]; exact pow_le_one₀ (norm_nonneg _) htz
  have hqn : ‖q‖ ≤ 7 * N := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_conj, norm_real, Real.norm_eq_abs, abs_of_nonneg hN]
    linarith [hessBound z v htz, mul_le_mul_of_nonneg_left hdn hN]
  have he : 0 ≤ normSqVec S := vecNonneg S
  have hqSq : normSq q ≤ 49 * N ^ 2 := by
    rw [normSq_eq_norm_sq]
    nlinarith [mul_le_mul hqn hqn (norm_nonneg q) (by positivity : 0 ≤ 7*N)]
  have heSq : normSqVec S ^ 2 ≤ 49 * N ^ 2 * normSq c := by
    rw [hEnergy]
    exact (reSq _).trans (by
      rw [normSq_mul, normSq_conj]
      exact mul_le_mul_of_nonneg_right hqSq (normSq_nonneg c))
  have hBound : normSqVec S ≤ (441 / 23 : ℝ) * N ^ 2 := by
    by_contra! h
    have hepos : 0 < normSqVec S := lt_of_le_of_lt (by positivity) h
    have h₁ := mul_le_mul_of_nonneg_left heSq (show 0 ≤ B by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hLower (show 0 ≤ 49 * N ^ 2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hb (sq_nonneg (normSqVec S))
    have h₄ := mul_lt_mul_of_pos_right h hepos
    nlinarith
  refine ⟨S, C, ⟨c.re, c.im, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, hBound, ?_⟩
  · intro j
    have h₁ : ((c.re : ℂ) + (c.im : ℂ) * I) = c := by apply Complex.ext <;> simp
    have h₂ : p = c.re * d.re + c.im * (-d.im) := by dsimp [p]; rw [mul_re]; ring
    dsimp [S]
    rw [h₂, ofReal_add, ofReal_mul, ofReal_mul]
    linear_combination -(a j) * h₁
  · rwa [← realH]
  · rw [← realH, hCz, sub_re, hSreal, ofReal_re]; ring
  · rw [← realH, hCa, neg_re]
  · rw [hI, hCa, neg_im]
  · rw [hCenergy]; linarith
