import OMAStatements.S_mo_459602

open OMA.S_mo_459602
open scoped BigOperators

namespace OMA.P_mo_459602

noncomputable def B (i j k : Fin 5) : ℝ :=
  exponent i * delta j 0 * delta i k - exponent j * delta i 0 * delta j k

noncomputable def C (i j k : Fin 5) : ℝ :=
  exponent i * (delta j 0 * delta i k - delta i j * delta k 0)

noncomputable def K (i j k l : Fin 5) : ℝ :=
  -C j k l * delta i 0 + C i k l * delta j 0 +
    ∑ a, (C j k a * C i a l - C i k a * C j a l - B i j a * C a k l)

lemma dirExp (x : Point) (i : Fin 5) (a b : ℝ) :
    direction x i (fun y => Real.exp (a * y 0) * b) =
      Real.exp (a * x 0) * a * b * (Real.exp (-x 0) * delta i 0) := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 5 => ℝ) 0 x).const_mul a).exp).mul_const b
  rw [direction, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
  have hframe : frame x i 0 = Real.exp (-x 0) * delta i 0 := by
    by_cases hi : i = 0
    · subst i; simp [frame, frameExponent]
    · simp [frame, delta, hi]
  rw [hframe]
  ring

lemma cancelWeight (x : Point) (i j : Fin 5) :
    weight x j * Real.exp (-frameExponent i * x 0) * delta i j = delta i j := by
  by_cases h : i = j
  · subst j
    rw [weight, ← Real.exp_add]
    simp [show frameExponent i * x 0 + -frameExponent i * x 0 = 0 by ring]
  · simp [delta, h]

lemma bracket_eq (x : Point) (i j k : Fin 5) :
    bracket x i j k = B i j k * Real.exp (-x 0) := by
  unfold bracket frame
  rw [dirExp, dirExp]
  have hi := cancelWeight x i k
  have hj := cancelWeight x j k
  calc
    _ = (weight x k * Real.exp (-frameExponent j * x 0) * delta j k) *
          (-frameExponent j) * delta i 0 * Real.exp (-x 0) -
        (weight x k * Real.exp (-frameExponent i * x 0) * delta i k) *
          (-frameExponent i) * delta j 0 * Real.exp (-x 0) := by ring
    _ = _ := by
      rw [hi, hj]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [B, delta, frameExponent, exponent, Fin.ext_iff] <;> ring

set_option maxHeartbeats 2000000 in
lemma conn_eq (x : Point) (i j k : Fin 5) :
    connection x i j k = C i j k * Real.exp (-x 0) := by
  simp only [connection, bracket_eq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [B, C, delta, exponent, Fin.ext_iff] <;> ring

lemma curv_eq (x : Point) (i j k l : Fin 5) :
    curvature x i j k l = K i j k l * Real.exp (-x 0) ^ 2 := by
  simp only [curvature, conn_eq, bracket_eq]
  have h (a b c d : Fin 5) :
      direction x a (fun y => C b c d * Real.exp (-y 0)) =
        -C b c d * delta a 0 * Real.exp (-x 0)^2 := by
    rw [show (fun y : Point => C b c d * Real.exp (-y 0)) =
        (fun y : Point => Real.exp ((-1 : ℝ) * y 0) * C b c d) by
          funext y; rw [neg_one_mul, mul_comm]]
    rw [dirExp]
    simp only [neg_one_mul]
    ring
  rw [h,h]
  unfold K
  rw [add_mul, Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intros
    ring

lemma sum5 (f : Fin 5 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = _
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma ricci_zero (x : Point) (i j : Fin 5) : ricci x i j = 0 := by
  simp only [ricci, curv_eq, ← Finset.sum_mul]
  suffices ∑ a, K a i j a = 0 by rw [this, zero_mul]
  simp only [sum5, K]
  fin_cases i <;> fin_cases j <;>
    norm_num [C, B, delta, exponent, Fin.ext_iff]

lemma schouten_zero (x : Point) (i j : Fin 5) : schouten x i j = 0 := by
  simp [schouten, scalar, ricci_zero]

lemma weyl_eq (x : Point) (i j k l : Fin 5) :
    weyl x i j k l = K i j k l * Real.exp (-x 0)^2 := by
  simp [weyl, schouten_zero, curv_eq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma row (i l : Fin 5) :
    K i (if i = 0 then 1 else 0) (if i = 0 then 1 else 0) l =
      (if i = 0 ∨ i = 1 then (-3/4 : ℝ) else 1/4) * delta i l := by
  simp only [K, sum5]
  fin_cases i <;> fin_cases l <;>
    norm_num [C, B, delta, exponent, Fin.ext_iff]

lemma nullity (x v : Point)
    (h : ∀ i j k, ∑ l, weyl x i j k l * v l = 0) : v = 0 := by
  funext i
  change v i = 0
  have hh := h i (if i = 0 then 1 else 0) (if i = 0 then 1 else 0)
  simp only [weyl_eq, row] at hh
  rw [Finset.sum_eq_single i] at hh
  · have hc : (if i = 0 ∨ i = 1 then (-3/4 : ℝ) else 1/4) ≠ 0 := by
      split <;> norm_num
    have hn : Real.exp (-x 0)^2 ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
    simp only [delta, if_true, mul_one] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hc hn)
  · intro b _ hb
    simp [delta, Ne.symm hb]
  · simp

end OMA.P_mo_459602

open OMA.P_mo_459602

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_459602.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ricci_zero, ?_, nullity, ?_⟩
  · intro i n
    have hc : ContDiff ℝ n (fun x : Point => x 0) := contDiff_apply ℝ ℝ 0
    have hm : ContDiff ℝ n (fun x : Point => frameExponent i * x 0) := contDiff_const.mul hc
    exact hm.exp
  · intro x u hu
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h; exact hu (funext h)
    unfold metric
    apply Finset.sum_pos' (fun j _ => by
      have := sq_nonneg (weight x j); nlinarith [sq_nonneg (u j), mul_nonneg this (sq_nonneg (u j))])
    exact ⟨i, Finset.mem_univ _, by
      have := Real.exp_pos (frameExponent i * x 0)
      have hw : 0 < weight x i ^ 2 := sq_pos_of_pos this
      rw [mul_assoc, ← sq]
      exact mul_pos hw (sq_pos_of_ne_zero hi)⟩
  · intro x u v
    simp [metric, innerWarp, outerWarp, Fin.sum_univ_succ, weight, frameExponent, exponent]
    ring
  · intro x
    exact ⟨Real.exp_pos _, Real.exp_pos _⟩
  · refine ⟨0, fun _ => 1, ?_, ?_⟩ <;>
      intro h <;> have he := Real.exp_injective h <;>
      norm_num [innerWarp, outerWarp, weight, frameExponent, exponent,
        show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide] at he
  · intro x i j
    fin_cases i <;> fin_cases j <;>
      norm_num [metric, frame, delta, weight, frameExponent, exponent, Fin.sum_univ_succ] <;>
      simp [Real.exp_neg, mul_comm, mul_left_comm, mul_assoc, Real.exp_ne_zero] <;>
      field_simp [Real.exp_ne_zero] <;> ring
  · intro x i j k
    simp only [schoutenDerivative, schouten_zero, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
    simp [direction]
  · intro f hf h x y
    have hd (z : Point) : (fun l => direction z l f) = 0 := nullity z _ (h z)
    have hz (z : Point) : fderiv ℝ f z = 0 := by
      ext u
      change fderiv ℝ f z u = 0
      have hv : u = ∑ i, (u i * weight z i) • frame z i := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frame]
        rw [Finset.sum_eq_single j]
        · have hc := cancelWeight z j j
          simp only [delta, eq_self_iff_true, if_true, mul_one] at hc
          calc
            u j = u j * (weight z j * Real.exp (-frameExponent j * z 0)) := by rw [hc, mul_one]
            _ = _ := by simp [delta]; ring
        · intro b _ hb; simp [delta, hb]
        · simp
      rw [hv, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul]
      have hh := congrFun (hd z) i
      change fderiv ℝ f z (frame z i) = 0 at hh
      rw [hh, smul_zero]
    have he : f = fun _ => f x :=
      eq_of_fderiv_eq hf (differentiable_const _) (by intro z; simp [hz]) x rfl
    exact (congrFun he x).trans (congrFun he y).symm
