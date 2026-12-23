import OMAStatements.S_mo_414387

open OMA.S_mo_414387
open scoped BigOperators

namespace OMA.P_mo_414387

lemma cos_sum (k m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 2*k)
    (d : ℝ) (hd : 0 < d) (he : d * (2*(k:ℝ)+1) = Real.pi) :
    (∑ j : Fin k, Real.cos (2*d*((j:ℝ)+1)*(m:ℝ))) = -1/2 := by
  let x := d * (m:ℝ)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmk : (m:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hm'
  have hx : 0 < x := mul_pos hd hmp
  have hx' : x < Real.pi := by dsimp [x]; nlinarith
  have hs : Real.sin x ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx hx')
  have hxm : (2*(k:ℝ)+1)*x = (m:ℝ)*Real.pi := by dsimp [x]; linear_combination (m:ℝ) * he
  have hzero : Real.sin ((2*(k:ℝ)+1)*x) = 0 := by rw [hxm, Real.sin_nat_mul_pi]
  have h := Real.sin_mul_sum_cos k (2*x) (2*x)
  rw [show 2*x/2=x by ring, show (k:ℝ)*(2*x)/2=(k:ℝ)*x by ring,
    show ((k:ℝ)-1)*(2*x)/2+2*x=((k:ℝ)+1)*x by ring] at h
  have ht := Real.sin_add ((k:ℝ)*x) (((k:ℝ)+1)*x)
  have hu := Real.sin_sub ((k:ℝ)*x) (((k:ℝ)+1)*x)
  rw [show (k:ℝ)*x+((k:ℝ)+1)*x=(2*(k:ℝ)+1)*x by ring, hzero] at ht
  rw [show (k:ℝ)*x-((k:ℝ)+1)*x = -x by ring, Real.sin_neg] at hu
  have hsum : (∑ j : Fin k, Real.cos (2*d*((j:ℝ)+1)*(m:ℝ))) =
      ∑ i ∈ Finset.range k, Real.cos (2*x*(i:ℝ)+2*x) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    dsimp [x]
    ring
  rw [hsum]
  have hh : Real.sin x * (2 * (∑ i ∈ Finset.range k, Real.cos (2*x*(i:ℝ)+2*x)) + 1) = 0 := by
    linear_combination 2*h - ht - hu
  have := (mul_eq_zero.mp hh).resolve_left hs
  linarith

end OMA.P_mo_414387

open OMA.P_mo_414387

theorem OMA.solution : type_of% @OMA.S_mo_414387.main := by
  intro k hk
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  let d := Real.pi/(2*(k:ℝ)+1)
  let b := d/(k:ℝ)
  let e := Real.exp (-(2*(k:ℝ)))/(2*(k:ℝ))
  have dp : 0 < d := div_pos Real.pi_pos (by positivity)
  have de : d*(2*(k:ℝ)+1)=Real.pi := by dsimp [d]; field_simp
  have bp : 0 < b := div_pos dp kp
  have be : b*(k:ℝ)=d := by dsimp [b]; field_simp
  have ep : 0 < e := div_pos (Real.exp_pos _) (by positivity)
  have ee : e*(2*(k:ℝ))=Real.exp (-(2*(k:ℝ))) := by dsimp [e]; field_simp
  have ji (j : Fin k) : (j:ℝ)+1 ≤ k := by exact_mod_cast (by omega : (j:ℕ)+1 ≤ k)
  have jp (j : Fin k) : 0 ≤ (j:ℝ) := by positivity
  have lbound (j : Fin k) : 0 < 2*d*((j:ℝ)+1) ∧ 2*d*((j:ℝ)+1) < Real.pi := by
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left (ji j) dp.le]
  have rbound (j : Fin k) : 0 < b*((j:ℝ)+1) ∧ b*((j:ℝ)+1) ≤ d := by
    exact ⟨by positivity, be ▸ mul_le_mul_of_nonneg_left (ji j) bp.le⟩
  have dsmall : d ≤ Real.pi/3 := by nlinarith [mul_nonneg dp.le (show 0 ≤ (k:ℝ)-2 by linarith)]
  refine ⟨Sum.elim (fun _ => e) (fun _ => 2*(k:ℝ)+1),
    Sum.elim (fun j => 2*d*((j:ℝ)+1)) (fun j => b*((j:ℝ)+1)), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | inl i => exact ⟨ep, lbound i⟩
    | inr i =>
      simp only [Sum.elim_inr]
      exact ⟨by linarith, (rbound i).1, by linarith [(rbound i).2, Real.pi_pos]⟩
  · intro i j hij
    cases i <;> cases j
    · congr 1
      apply Fin.ext
      rename_i i j
      simp only [Sum.elim_inl] at hij
      have ht : (2*d) ≠ 0 := by positivity
      have := mul_left_cancel₀ ht hij
      exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hij
      rename_i i j
      nlinarith [rbound j, jp i]
    · simp only [Sum.elim_inl, Sum.elim_inr] at hij
      rename_i i j
      nlinarith [rbound i, jp j]
    · congr 1
      apply Fin.ext
      simp only [Sum.elim_inr] at hij
      rename_i i j
      have := mul_left_cancel₀ (ne_of_gt bp) hij
      exact_mod_cast (show (i:ℝ) = (j:ℝ) by linarith)
  · intro m hm hm'
    have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
    have mm : (m:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hm'
    have hsum := cos_sum k m hm hm' d dp de
    simp only [dampedFourier, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hsum]
    have he1 : 0 ≤ 1 - Real.exp (-e*(m:ℝ)) := by
      have := Real.exp_le_one_iff.mpr (show -e*(m:ℝ) ≤ 0 by nlinarith)
      linarith
    have he2 : 1 - Real.exp (-e*(m:ℝ)) ≤ Real.exp (-(m:ℝ)) := by
      have h := Real.add_one_le_exp (-e*(m:ℝ))
      have h' := mul_le_mul_of_nonneg_left mm ep.le
      rw [ee] at h'
      have h'' := Real.exp_le_exp.mpr (show -(2*(k:ℝ)) ≤ -(m:ℝ) by linarith)
      linarith
    have hr : |∑ j : Fin k, Real.cos (b*((j:ℝ)+1)*(m:ℝ))| ≤ (k:ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin k, (1:ℝ) := Finset.sum_le_sum (fun j _ => Real.abs_cos_le_one _)
        _ = _ := by simp
    have hc : 2*(k:ℝ)*Real.exp (-(2*(k:ℝ)+1)*(m:ℝ)) ≤ Real.exp (-(m:ℝ)) := by
      have h : 2*(k:ℝ) ≤ Real.exp (2*(k:ℝ)*(m:ℝ)) := by
        have := Real.add_one_le_exp (2*(k:ℝ)*(m:ℝ))
        nlinarith
      calc
        _ ≤ _ * _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    rw [show 1 + 2 * (Real.exp (-e*(m:ℝ)) * (-1/2) +
        Real.exp (-(2*(k:ℝ)+1)*(m:ℝ)) * ∑ j : Fin k, Real.cos (b*((j:ℝ)+1)*(m:ℝ))) =
        (1-Real.exp (-e*(m:ℝ))) + 2 * Real.exp (-(2*(k:ℝ)+1)*(m:ℝ)) *
        (∑ j : Fin k, Real.cos (b*((j:ℝ)+1)*(m:ℝ))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg he1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (-(2*(k:ℝ)+1)*(m:ℝ)))]
    have h := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * Real.exp (-(2*(k:ℝ)+1)*(m:ℝ)))
    linarith
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have h := cos_sum k 1 (by omega) (by omega) d dp de
    norm_num at h
    rw [h, le_div_iff₀ (by positivity)]
    have hr : (k:ℝ)/2 ≤ ∑ j : Fin k, Real.cos (b*((j:ℝ)+1)) := by
      calc
        _ = ∑ _j : Fin k, (1/2:ℝ) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun j _ => by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (rbound j).1.le (by linarith [Real.pi_pos]) ((rbound j).2.trans dsmall))
    linarith
  · intro j
    exact lt_add_one _
