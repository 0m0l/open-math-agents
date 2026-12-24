import OMAStatements.S_mo_323355
import Mathlib

/-!
Parity obstruction.  For an integer vector `k` with `|k|^2 = n`, `∑ k_l ≡ ∑ k_l^2 = n (mod 2)`,
so shifting every coordinate by `π` multiplies `cos (k · x)` and `sin (k · x)` by `(-1)^n`.
Hence every eigenfunction satisfies `f (x + π𝟙) = (-1)^n f x`.  Take `d = 2` and the six
points `θ_i = (iπ/3, iπ/3)`, so that `θ_{i+3} = θ_i + π𝟙`, with signs `+,+,-,+,-,-`.  The pair
`θ_0, θ_3` (both `+`) forces `(-1)^n = 1`, the pair `θ_1, θ_4` (`+`, `-`) forces `(-1)^n = -1`.
-/

namespace OMA.S_mo_323355.Proof

open OMA.S_mo_323355

theorem zsmul_pi_parity (m n : ℤ) (h : Even (m - n)) :
    m • (Real.pi : Real.Angle) = n • (Real.pi : Real.Angle) := by
  obtain ⟨j, hj⟩ := h
  have : m = n + j * 2 := by linarith
  rw [this, add_zsmul, mul_zsmul, Real.Angle.two_zsmul_coe_pi, zsmul_zero, add_zero]

theorem cos_add_nsmul_pi (y : Real.Angle) (n : ℕ) :
    Real.Angle.cos (y + (n : ℤ) • (Real.pi : Real.Angle)) = (-1) ^ n * Real.Angle.cos y ∧
    Real.Angle.sin (y + (n : ℤ) • (Real.pi : Real.Angle)) = (-1) ^ n * Real.Angle.sin y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : y + ((n + 1 : ℕ) : ℤ) • (Real.pi : Real.Angle)
        = (y + (n : ℤ) • (Real.pi : Real.Angle)) + Real.pi := by
      push_cast
      rw [add_zsmul, one_zsmul, add_assoc]
    rw [e, Real.Angle.cos_add_pi, Real.Angle.sin_add_pi, ih.1, ih.2, pow_succ]
    constructor <;> ring

theorem sum_parity (k : Fin 2 → ℤ) (n : ℕ) (hk : ∑ l, (k l) ^ 2 = (n : ℤ)) :
    Even ((∑ l, k l) - (n : ℤ)) := by
  rw [← hk, ← Finset.sum_sub_distrib]
  apply Finset.even_sum
  intro l _
  have := Int.even_mul_pred_self (k l)
  have e : k l - k l ^ 2 = -(k l * (k l - 1)) := by ring
  rw [e]
  exact this.neg

theorem shift (f : (Fin 2 → Real.Angle) → ℝ) (hf : IsLaplaceEigenfunction 2 f) :
    ∃ n : ℕ, ∀ x : Fin 2 → Real.Angle,
      f (fun l => x l + Real.pi) = (-1) ^ n * f x := by
  obtain ⟨_, n, S, a, b, hS, hfx⟩ := hf
  refine ⟨n, fun x => ?_⟩
  rw [hfx, hfx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have e : ∑ l, k l • (x l + (Real.pi : Real.Angle))
      = (∑ l, k l • x l) + (n : ℤ) • (Real.pi : Real.Angle) := by
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_smul]
    exact zsmul_pi_parity _ _ (sum_parity k n (hS k hk))
  rw [e, (cos_add_nsmul_pi _ n).1, (cos_add_nsmul_pi _ n).2]
  ring

theorem pos_of_sign {x : ℝ} (h : Real.sign x = 1) : 0 < x := by
  unfold Real.sign at h
  split_ifs at h with h1 h2
  · norm_num at h
  · exact h2
  · norm_num at h

theorem neg_of_sign {x : ℝ} (h : Real.sign x = -1) : x < 0 := by
  unfold Real.sign at h
  split_ifs at h with h1 h2
  · exact h1
  · norm_num at h
  · norm_num at h

noncomputable def pt (i : Fin 6) : Fin 2 → Real.Angle :=
  fun _ => (((i : ℕ) : ℝ) * Real.pi / 3 : ℝ)

theorem pt_inj : Function.Injective pt := by
  intro i j h
  have h0 := congrFun h 0
  simp only [pt] at h0
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h0
  obtain ⟨m, hm⟩ := h0
  have hpi := Real.pi_pos
  have e : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) = 6 * m := by
    have : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * Real.pi = (6 * m) * Real.pi := by
      linear_combination 3 * hm
    exact mul_right_cancel₀ hpi.ne' this
  have hi := i.2
  have hj := j.2
  have e' : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 6 * m := by exact_mod_cast e
  apply Fin.ext
  omega

theorem pt_shift (i : ℕ) (hi : i < 3) :
    pt ⟨i + 3, by omega⟩ = fun l => pt ⟨i, by omega⟩ l + Real.pi := by
  funext l
  simp only [pt]
  rw [← Real.Angle.coe_add]
  congr 1
  push_cast
  ring

end OMA.S_mo_323355.Proof

open OMA.S_mo_323355 OMA.S_mo_323355.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323355.main) := by
  intro h
  let z : Fin 6 → ℝ := ![1, 1, -1, 1, -1, -1]
  obtain ⟨f, hf, hsign⟩ := h 2 le_rfl 6 (by norm_num) pt z pt_inj
    (by intro i; fin_cases i <;> simp [z])
    (by simp [z, Fin.sum_univ_succ])
  obtain ⟨n, hn⟩ := shift f hf
  have s0 := pos_of_sign (hsign 0)
  have s3 := pos_of_sign (hsign 3)
  have s1 := pos_of_sign (hsign 1)
  have s4 := neg_of_sign (hsign 4)
  have e3 : f (pt 3) = (-1) ^ n * f (pt 0) := by
    rw [show (3 : Fin 6) = ⟨0 + 3, by omega⟩ from rfl, pt_shift 0 (by omega)]
    exact hn _
  have e4 : f (pt 4) = (-1) ^ n * f (pt 1) := by
    rw [show (4 : Fin 6) = ⟨1 + 3, by omega⟩ from rfl, pt_shift 1 (by omega)]
    exact hn _
  rcases neg_one_pow_eq_or ℝ n with hp | hp
  · rw [e4, hp, one_mul] at s4
    linarith
  · rw [e3, hp, neg_one_mul] at s3
    linarith
