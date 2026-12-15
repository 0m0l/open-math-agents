import OMAStatements.S_mo_414387

open OMA.S_mo_414387
open scoped BigOperators

private noncomputable def gap (k : ℕ) : ℝ :=
  Real.pi / (2 * (k : ℝ) + 1)

private noncomputable def polygonAngle (k j : ℕ) : ℝ :=
  2 * (j : ℝ) * gap k

private noncomputable def extraAngle (k : ℕ) (j : Fin k) : ℝ :=
  (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * gap k

private theorem gap_pos (k : ℕ) : 0 < gap k :=
  div_pos Real.pi_pos (by positivity)

private theorem polygon_cancellation (k m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 2 * k) :
    1 + 2 * (∑ i : Fin k, Real.cos (polygonAngle k (i.val + 1) * (m : ℝ))) = 0 := by
  -- The regular polygon has zero Fourier sum at these frequencies.
  let d : ℕ := 2 * k + 1
  let z : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp _ (by dsimp [d]; omega)
  have hne : z ^ m ≠ 1 := by
    intro h
    have hle := Nat.le_of_dvd (by omega : 0 < m) ((hz.pow_eq_one_iff_dvd m).mp h)
    dsimp [d] at hle
    omega
  have hsum : ∑ j ∈ Finset.range d, (z ^ m) ^ j = 0 := by
    rw [geom_sum_eq hne, ← pow_mul, Nat.mul_comm m d, pow_mul, hz.pow_eq_one]
    simp
  let f : ℕ → ℝ := fun j => Real.cos (polygonAngle k j * (m : ℝ))
  have hre (j : ℕ) : ((z ^ m) ^ j).re = f j := by
    dsimp [z, f]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have he : (j : ℂ) * ((m : ℂ) * (2 * ↑Real.pi * Complex.I / (d : ℂ))) =
        ((polygonAngle k j * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      dsimp [d, polygonAngle, gap]
      push_cast
      ring
    rw [he, Complex.exp_ofReal_mul_I_re]
  have hreal : ∑ j ∈ Finset.range d, f j = 0 := by
    simpa only [Complex.re_sum, hre, Complex.zero_re] using congrArg Complex.re hsum
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have hs := Real.sin_sq_add_cos_sq ((m : ℝ) * (2 * Real.pi))
    rw [Real.cos_nat_mul_two_pi, one_pow, add_eq_right] at hs
    simpa [pow_two, mul_eq_zero] using hs
  have hreflect : (∑ j ∈ Finset.range k, f (k + (j + 1))) =
      ∑ j ∈ Finset.range k, f (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => f (k + (j + 1))) k]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    have hsum_nat : k + (k - 1 - j + 1) + (j + 1) = 2 * k + 1 := by omega
    have hcast : ((k + (k - 1 - j + 1) : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) =
        2 * (k : ℝ) + 1 := by exact_mod_cast hsum_nat
    have hangle : polygonAngle k (k + (k - 1 - j + 1)) * (m : ℝ) =
        (m : ℝ) * (2 * Real.pi) - polygonAngle k (j + 1) * (m : ℝ) := by
      apply (eq_sub_iff_add_eq).2
      unfold polygonAngle
      calc
        _ = 2 * (((k + (k - 1 - j + 1) : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) *
            gap k * (m : ℝ) := by ring
        _ = _ := by
          rw [hcast]
          unfold gap
          have hd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp <;> ring
    change Real.cos (polygonAngle k (k + (k - 1 - j + 1)) * (m : ℝ)) =
      Real.cos (polygonAngle k (j + 1) * (m : ℝ))
    rw [hangle, Real.cos_sub, Real.cos_nat_mul_two_pi, hsin, one_mul, zero_mul, add_zero]
  dsimp [d] at hreal
  rw [Finset.sum_range_succ', two_mul, Finset.sum_range_add] at hreal
  simp only [Nat.add_assoc, hreflect] at hreal
  have hf0 : f 0 = 1 := by simp [f, polygonAngle]
  rw [hf0] at hreal
  change 1 + 2 * (∑ i : Fin k, f (i.val + 1)) = 0
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j + 1))]
  linarith

private theorem extraAngle_bounds {k : ℕ} (j : Fin k) :
    0 < extraAngle k j ∧ extraAngle k j < gap k := by
  have hj : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast j.isLt
  unfold extraAngle
  refine ⟨mul_pos (div_pos (by positivity) (by positivity)) (gap_pos k), ?_⟩
  calc
    _ < 1 * gap k := mul_lt_mul_of_pos_right
      ((div_lt_iff₀ (by positivity)).2 (by linarith)) (gap_pos k)
    _ = _ := one_mul _

private theorem polygonAngle_bounds {k : ℕ} (j : Fin k) :
    gap k ≤ polygonAngle k (j.val + 1) ∧ polygonAngle k (j.val + 1) < Real.pi := by
  have hj' : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
  unfold polygonAngle
  constructor
  · calc
      gap k = 1 * gap k := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        push_cast
        linarith [show 0 ≤ (j.val : ℝ) by positivity]) (gap_pos k).le
  · calc
      _ < (2 * (k : ℝ) + 1) * gap k :=
        mul_lt_mul_of_pos_right (by push_cast; linarith) (gap_pos k)
      _ = _ := by
        unfold gap
        have hd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp

private theorem gap_le_pi_div_three {k : ℕ} (hk : 2 ≤ k) : gap k ≤ Real.pi / 3 := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold gap
  apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 1)).2
  nlinarith [mul_nonneg Real.pi_pos.le (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith)]

private theorem angle_injective (k : ℕ) :
    Function.Injective (Sum.elim (fun j : Fin k => polygonAngle k (j.val + 1))
      (extraAngle k)) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · change polygonAngle k (a.val + 1) = polygonAngle k (b.val + 1) at h
    unfold polygonAngle at h
    have he := mul_right_cancel₀ (gap_pos k).ne' h
    push_cast at he
    have hv : (a.val : ℝ) = (b.val : ℝ) := by linarith
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast hv))
  · exact False.elim ((not_lt_of_ge (polygonAngle_bounds a).1)
      (h.trans_lt (extraAngle_bounds b).2))
  · exact False.elim ((not_lt_of_ge (polygonAngle_bounds b).1)
      (h.symm.trans_lt (extraAngle_bounds a).2))
  · change extraAngle k a = extraAngle k b at h
    unfold extraAngle at h
    have he := mul_right_cancel₀ (gap_pos k).ne' h
    have hd : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp at he
    have hv : (a.val : ℝ) = (b.val : ℝ) := by linarith
    exact congrArg Sum.inr (Fin.ext (by exact_mod_cast hv))

theorem OMA.solution : type_of% @OMA.S_mo_414387.main := by
  intro k hk
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- The polygon sits close to the real axis. The extra points are high above it.
  let c₀ : ℝ := Real.exp (-(2 * (k : ℝ))) / (2 * (k : ℝ))
  let c₁ : ℝ := 2 * (k : ℝ) + 1
  let c : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => c₀) (fun _ => c₁)
  let γ : Fin k ⊕ Fin k → ℝ :=
    Sum.elim (fun j => polygonAngle k (j.val + 1)) (extraAngle k)
  have hc₀ : 0 < c₀ := div_pos (Real.exp_pos _) (by positivity)
  refine ⟨c, γ, ?_, angle_injective k, ?_, ?_, ?_⟩
  · intro j
    rcases j with j | j
    · exact ⟨hc₀, (gap_pos k).trans_le (polygonAngle_bounds j).1, (polygonAngle_bounds j).2⟩
    · refine ⟨by change 0 < c₁; dsimp [c₁]; positivity, (extraAngle_bounds j).1, ?_⟩
      exact (extraAngle_bounds j).2.trans_le ((gap_le_pi_div_three hk).trans (by linarith [Real.pi_pos]))
  · intro m hm hm'
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmR' : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hm'
    have hpoly := polygon_cancellation k m hm hm'
    let T : ℝ := ∑ j : Fin k, Real.cos (extraAngle k j * (m : ℝ))
    have hsplit : dampedFourier c γ m =
        (1 - Real.exp (-c₀ * (m : ℝ))) + 2 * Real.exp (-c₁ * (m : ℝ)) * T := by
      unfold dampedFourier
      rw [Fintype.sum_sum_type]
      simp only [c, γ, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [T]
      linear_combination Real.exp (-c₀ * (m : ℝ)) * hpoly
    have hsmall₀ : |1 - Real.exp (-c₀ * (m : ℝ))| ≤ Real.exp (-(m : ℝ)) := by
      have harg : -c₀ * (m : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr harg))]
      calc
        _ ≤ c₀ * (m : ℝ) := by linarith [Real.add_one_le_exp (-c₀ * (m : ℝ))]
        _ ≤ Real.exp (-(2 * (k : ℝ))) := by
          dsimp [c₀]
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ (by positivity)).2
            (mul_le_mul_of_nonneg_left hmR' (Real.exp_pos _).le)
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have hT : |T| ≤ (k : ℝ) := by
      dsimp [T]
      calc
        _ ≤ ∑ j : Fin k, |Real.cos (extraAngle k j * (m : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
        _ = _ := by simp
    have hkexp : 2 * (k : ℝ) ≤ Real.exp (2 * (k : ℝ) * (m : ℝ)) := by
      have hprod := mul_nonneg (show 0 ≤ 2 * (k : ℝ) by positivity)
        (show 0 ≤ (m : ℝ) - 1 by linarith)
      nlinarith [Real.add_one_le_exp (2 * (k : ℝ) * (m : ℝ))]
    have hsmall₁ : |2 * Real.exp (-c₁ * (m : ℝ)) * T| ≤ Real.exp (-(m : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (-c₁ * (m : ℝ)))]
      calc
        _ ≤ (2 * (k : ℝ)) * Real.exp (-c₁ * (m : ℝ)) := by
          rw [show 2 * (k : ℝ) * Real.exp (-c₁ * (m : ℝ)) =
            (2 * Real.exp (-c₁ * (m : ℝ))) * (k : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left hT (by positivity)
        _ ≤ Real.exp (2 * (k : ℝ) * (m : ℝ)) * Real.exp (-c₁ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hkexp (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [c₁]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  · have hpoly := polygon_cancellation k 1 (by omega) (by omega)
    simp only [Nat.cast_one, mul_one] at hpoly
    have hfill : (k : ℝ) / 2 ≤ ∑ j : Fin k, Real.cos (extraAngle k j) := by
      calc
        _ = ∑ _ : Fin k, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (extraAngle_bounds j).1.le
            (by linarith [Real.pi_pos]) ((extraAngle_bounds j).2.le.trans (gap_le_pi_div_three hk))
    rw [Fintype.sum_sum_type]
    change (1 : ℝ) / 8 ≤
      ((∑ j : Fin k, Real.cos (polygonAngle k (j.val + 1))) +
        ∑ j : Fin k, Real.cos (extraAngle k j)) / (2 * (k : ℝ))
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  · intro j
    change 2 * (k : ℝ) < 2 * (k : ℝ) + 1
    linarith
