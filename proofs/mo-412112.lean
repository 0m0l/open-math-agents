import OMAStatements.S_mo_412112

open OMA.S_mo_412112
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

private theorem sum_pair {m : ℕ} (w : Fin m → ℝ) (a b : ℝ) :
    (∑ i, ∑ j, (w i * w j) * (if i = j then a else b)) =
      (a-b)*(∑ i, w i^2) + b*(∑ i, w i)^2 := by
  classical
  have hh (i j : Fin m) : (w i * w j) * (if i = j then a else b) =
      (if i = j then (a-b)*w i^2 else 0) + b*(w i*w j) := by
    split_ifs with h <;> simp_all <;> ring
  simp only [hh, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]
  have hsum : (∑ i, ∑ j, b * (w i * w j)) = b * (∑ i, w i)^2 := by
    calc
      _ = b * (∑ i, ∑ j, w i*w j) := by simp only [Finset.mul_sum]
      _ = _ := by rw [← Fintype.sum_mul_sum, pow_two]
  rw [hsum]

theorem OMA.solution : type_of% @OMA.S_mo_412112.main := by
  classical
  intro Ω _ _ _ _ μ _ m n hm hn hnm F hF w
  let E : C(Ω,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ ω, f ω ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
      map_smul' := fun r f => integral_smul r f }
  have intg (f : C(Ω,ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have ec (r : ℝ) : E (ContinuousMap.const Ω r) = r := by
    change (∫ _ : Ω, r ∂μ) = r
    simp
  have en (k : ℕ) : E (k : C(Ω,ℝ)) = k := by
    have h : (k : C(Ω,ℝ)) = ContinuousMap.const Ω (k : ℝ) := by
      ext x; simp
    rw [h, ec]
  have eone : E 1 = 1 := by simpa using en 1
  let P := projection F
  have hp : P * P = P := by
    dsimp [P, projection]
    calc
      (F * F.transpose) * (F * F.transpose) = F * ((F.transpose * F) * F.transpose) := by simp only [Matrix.mul_assoc]
      _ = F * F.transpose := by rw [hF.orthonormal, Matrix.one_mul]
  have hs (i j : Fin m) : P j i = P i j := by
    simp only [P, projection, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have ht : ∑ i, P i i = (n : C(Ω,ℝ)) := by
    change trace P = _
    rw [show P = F * F.transpose from rfl, trace_mul_comm, hF.orthonormal, trace_one, Fintype.card_fin]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0,i1] at this
  let d := E (P i0 i0)
  let a := E (P i0 i0 ^ 2)
  let b := E (P i0 i0 * P i1 i1)
  let c := E (P i0 i1 ^ 2)
  have ex (i j : Fin m) (h : i ≠ j) := hF.exchange i j i0 i1 h h01
  have hd (i : Fin m) : E (P i i) = d := by
    obtain ⟨j,hj⟩ : ∃ j : Fin m, i ≠ j := by
      by_cases hi : i = i0
      · exact ⟨i1, hi ▸ h01⟩
      · exact ⟨i0,hi⟩
    exact ((ex i j hj).comp (u := fun x : ℝ × ℝ × ℝ => x.1) (by fun_prop)).integral_eq
  have ha (i : Fin m) : E (P i i ^ 2) = a := by
    obtain ⟨j,hj⟩ : ∃ j : Fin m, i ≠ j := by
      by_cases hi : i = i0
      · exact ⟨i1, hi ▸ h01⟩
      · exact ⟨i0,hi⟩
    exact ((ex i j hj).comp (u := fun x : ℝ × ℝ × ℝ => x.1 ^ 2) (by fun_prop)).integral_eq
  have hb (i j : Fin m) : E (P i i * P j j) = if i = j then a else b := by
    split_ifs with hij
    · subst j; simpa [pow_two] using ha i
    · exact ((ex i j hij).comp (u := fun x : ℝ × ℝ × ℝ => x.1*x.2.1) (by fun_prop)).integral_eq
  have hc (i j : Fin m) : E (P i j ^ 2) = if i = j then a else c := by
    split_ifs with hij
    · subst j; exact ha i
    · exact ((ex i j hij).comp (u := fun x : ℝ × ℝ × ℝ => x.2.2 ^ 2) (by fun_prop)).integral_eq
  have hr (s : ℝ) (h : s ∈ ({-2,2} : Set ℝ)) : E (rotated P i0 i1 s ^ 2) = a := by
    change (∫ x, (rotated P i0 i1 s ^ 2) x ∂μ) = ∫ x, (P i0 i0 ^ 2) x ∂μ
    simpa only [ContinuousMap.pow_apply, Function.comp_apply, P] using
      ((hF.rotation i0 i1 h01 s h).comp (u := fun x : ℝ => x^2) (by fun_prop)).integral_eq
  have he : a = b + 2*c := by
    have h : rotated P i0 i1 (-2)^2 + rotated P i0 i1 2^2 =
        (1/2:ℝ) • (P i0 i0^2 + P i1 i1^2) + P i0 i0*P i1 i1 + (2:ℝ) • P i0 i1^2 := by
      ext x
      simp [rotated, smul_eq_mul]
      ring
    have hh := congrArg E h
    simp [map_add, map_smul, hr (-2) (by simp), hr 2 (by simp), ha, ← show E (P i0 i0 * P i1 i1) = b from rfl, show E (P i0 i1^2) = c from rfl, smul_eq_mul] at hh
    linarith
  have md : (m:ℝ)*d = n := by
    have hh := congrArg E ht
    simpa [map_sum, hd, en, nsmul_eq_mul] using hh
  have ma : (m:ℝ)*(a-c) + c*m^2 = n := by
    have h : ∑ i, ∑ j, P i j^2 = (n : C(Ω,ℝ)) := by
      rw [← ht]
      apply Finset.sum_congr rfl
      intro i _
      have hh := congrArg (fun M : FMat Ω m m => M i i) hp
      simpa [Matrix.mul_apply, hs, pow_two] using hh
    have hh := congrArg E h
    simp only [map_sum, hc, en] at hh
    have hpair := sum_pair (fun _ : Fin m => (1:ℝ)) a c
    simp [nsmul_eq_mul] at hpair
    rw [hh] at hpair
    linear_combination -hpair
  have mb : (m:ℝ)*(a-b) + b*m^2 = (n:ℝ)^2 := by
    have h : ∑ i, ∑ j, P i i * P j j = (n : C(Ω,ℝ))^2 := by
      rw [← ht, pow_two, Fintype.sum_mul_sum]
    have hh := congrArg E h
    have hconst : E ((n : C(Ω,ℝ))^2) = (n:ℝ)^2 := by
      have heq : (n : C(Ω,ℝ))^2 = ContinuousMap.const Ω ((n:ℝ)^2) := by
        ext x; simp
      rw [heq, ec]
    simp only [map_sum, hb, hconst] at hh
    have hpair := sum_pair (fun _ : Fin m => (1:ℝ)) a b
    simp [nsmul_eq_mul] at hpair
    rw [hh] at hpair
    linear_combination -hpair
  have hmR : (m:ℝ) ≥ 2 := by exact_mod_cast hm
  have hnR : (n:ℝ) > 0 := by exact_mod_cast hn
  have m0 : (m:ℝ) ≠ 0 := by linarith
  have n0 : (n:ℝ) ≠ 0 := by linarith
  have m1 : (m:ℝ)-1 ≠ 0 := by linarith
  have m2 : (m:ℝ)+2 ≠ 0 := by linarith
  have cd : c = (n:ℝ)*(m-n)/(m*(m-1)*(m+2)) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero m0 m1) m2)).2
    linear_combination (m:ℝ)*ma - mb - m*(m-1)*he
  have dd : d = (n:ℝ)/m := by apply (eq_div_iff m0).2; linarith
  have ad : a = (n:ℝ)/m-(m-1)*c := by
    calc
      a = ((n:ℝ) - m*(m-1)*c)/m := (eq_div_iff m0).2 (by linear_combination ma)
      _ = _ := by field_simp [m0] <;> ring
  let r := (m:ℝ)/n
  let D : FMat Ω m m := diagonal (fun i => ContinuousMap.const Ω (w i))
  have eqw (i : Fin m) : ContinuousMap.const Ω (w i) * P i i = w i • P i i := by
    ext x; simp [smul_eq_mul]
  have h1 : E (compressed F w).trace = r * d * ∑ i, w i := by
    change E (r • (F.transpose * (D * F))).trace = _
    have ht1 : (F.transpose * (D * F)).trace = (D * P).trace := by
      rw [trace_mul_comm F.transpose (D * F)]
      rw [Matrix.mul_assoc D F F.transpose]
      rfl
    rw [trace_smul, map_smul, ht1]
    have heq : (D * P).trace = ∑ i, w i • P i i := by
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      change (D * P) i i = _
      rw [show D = diagonal (fun i => ContinuousMap.const Ω (w i)) from rfl, Matrix.diagonal_mul, eqw]
    rw [heq]
    simp only [map_sum, map_smul, hd, smul_eq_mul, ← Finset.sum_mul]
    ring
  have h2 : E ((compressed F w)^2).trace = r^2 * ((a-c)*(∑ i,w i^2) + c*(∑ i,w i)^2) := by
    change E ((r • (F.transpose * (D * F)))^2).trace = _
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, trace_smul, map_smul]
    have ht2 : ((F.transpose * (D * F)) * (F.transpose * (D * F))).trace = (D * P * D * P).trace := by
      rw [Matrix.mul_assoc F.transpose (D * F) (F.transpose * (D * F))]
      rw [trace_mul_comm F.transpose ((D * F) * (F.transpose * (D * F)))]
      simp only [Matrix.mul_assoc, P, projection]
    have hh : (D * P * D * P).trace = ∑ i, ∑ j, (w i*w j) • P i j^2 := by
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      change (D * P * D * P) i i = _
      rw [Matrix.mul_apply (M := D * P * D) (N := P)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, hs i j]
      ext x; simp [smul_eq_mul]; ring
    rw [ht2, hh]
    simp only [map_sum, map_smul, hc, smul_eq_mul, ← pow_two, sum_pair] <;> ring
  have hdev : E (deviation F w) = E ((compressed F w)^2).trace - ∑ i,w i^2 := by
    have heach (i j : Fin m) : E ((w i*w j) • ((r • P i j) - (if i=j then 1 else 0))^2) =
        r^2 * ((w i*w j) * E (P i j^2)) + (if i=j then (1-2*r*d)*w i^2 else 0) := by
      by_cases hij : i=j
      · subst j
        have h : ((r • P i i) - 1)^2 = r^2 • P i i^2 - (2*r) • P i i + 1 := by
          ext x; simp [smul_eq_mul]; ring
        simp [h, map_smul, map_add, map_sub, hd, eone, smul_eq_mul]; ring
      · have h : (r • P i j)^2 = r^2 • P i j^2 := by
          ext x; simp [smul_eq_mul]; ring
        simp [hij, h, map_smul, smul_eq_mul]; ring
    change E (∑ i, ∑ j, (w i*w j) • ((r • P i j) - (if i=j then 1 else 0))^2) = _
    simp only [map_sum, heach, Finset.sum_add_distrib, hc, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, h2, sum_pair]
    have hrd : r*d=1 := by dsimp [r]; rw [dd]; field_simp
    try rw [← Finset.mul_sum]
    linear_combination -2*(∑ i,w i^2)*hrd
  have hfirst : E (compressed F w).trace = ∑ i,w i := by
    rw [h1, dd]; dsimp [r]; field_simp
  have hsecond : E ((compressed F w)^2).trace = (∑ i,w i^2) + correction m n w := by
    rw [h2, ad, cd]
    dsimp [r, correction]
    field_simp [m0, n0, m1, m2]
    <;> ring
  have hthird : E (deviation F w) = correction m n w := by rw [hdev,hsecond]; ring
  refine ⟨hfirst,hsecond,hthird,?_⟩
  intro hw t _
  rw [← hthird]
  apply mul_meas_ge_le_integral_of_nonneg _ (intg _)
  filter_upwards with x
  simp only [deviation, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.pow_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
