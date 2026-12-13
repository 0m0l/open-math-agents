import OMAStatements.S_mo_195491

namespace OMA.X_mo_195491

open OMA.S_mo_195491
open MvPolynomial Filter Topology Set
open scoped BigOperators

abbrev Vec := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ

noncomputable def ev (p : Fin 3 → Poly) (v : Vec) : Vec := fun i => (p i).eval v

theorem eval_scale {p : Poly} {m : ℕ} (hp : p.IsHomogeneous m) (t : ℝ) (v : Vec) :
    p.eval (t • v) = t ^ m * p.eval v := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hd : a.sum (fun _ k => k) = m := by
    simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp ha)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  change a.support.sum (fun i => a i) = m at hd
  rw [hd]
  ring

theorem ev_scale (p : Fin 3 → Poly) {m : ℕ} (hp : ∀ i, (p i).IsHomogeneous m)
    (t : ℝ) (v : Vec) : ev p (t • v) = (t ^ m) • ev p v := by
  ext i
  exact eval_scale (hp i) t v

theorem injective_ev (p : Fin 3 → Poly) {m : ℕ} (hp : ∀ i, (p i).IsHomogeneous m)
    (hi : Set.InjOn (polynomialMap p) (Metric.ball 0 1)) : Function.Injective (ev p) := by
  intro x y hxy
  let xl : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  let yl : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 y
  let t : ℝ := (1 + ‖xl‖ + ‖yl‖)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hxl : t • xl ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith [norm_nonneg yl]
  have hyl : t • yl ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith [norm_nonneg xl]
  have he : polynomialMap p (t • xl) = polynomialMap p (t • yl) := by
    apply (WithLp.equiv 2 Vec).injective
    change ev p (t • x) = ev p (t • y)
    simp only [ev_scale p hp, hxy]
  have hc := hi hxl hyl he
  have hc' : t • x = t • y := congrArg (WithLp.equiv 2 Vec) hc
  ext i
  exact mul_left_cancel₀ ht.ne' (congrFun hc' i)

theorem pderiv_comm' {R : Type*} [CommRing R] {ι : Type*}
    (p : MvPolynomial ι R) (i j : ι) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  by_cases hij : i = j
  · simp [hij]
  ext a
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, if_neg hij,
    if_neg (Ne.symm hij), add_zero, add_assoc]
  rw [add_comm (Finsupp.single i 1) (Finsupp.single j 1), mul_right_comm]

noncomputable def dir {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (p : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ i, C (a i) * pderiv i p

@[simp] theorem pderiv_X' {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (i j : ι) :
    pderiv i (X j : MvPolynomial ι R) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [h, MvPolynomial.pderiv_X]

@[simp] theorem dir_C {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (a : ι → R) (c : R) : dir a (C c) = 0 := by simp [dir]

@[simp] theorem dir_X {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (a : ι → R) (j : ι) : dir a (X j) = C (a j) := by
  classical
  simp only [dir, pderiv_X', mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem dir_add {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (p q : MvPolynomial ι R) : dir a (p+q) = dir a p + dir a q := by
  simp [dir, mul_add, Finset.sum_add_distrib]

theorem dir_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (p q : MvPolynomial ι R) :
    dir a (p * q) = dir a p * q + p * dir a q := by
  simp only [dir, pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

noncomputable def pull {R : Type*} [CommRing R] {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ R) : MvPolynomial ι R →ₐ[R] MvPolynomial κ R :=
  aeval (fun i => ∑ j, C (A i j) * X j)

theorem eval_pull {R : Type*} [CommRing R] [IsDomain R] {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ R) (p : MvPolynomial ι R) (x : κ → R) :
    (pull A p).eval x = p.eval (A.mulVec x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [pull, Matrix.mulVec, dotProduct] at hp ⊢
    exact Or.inl hp

theorem homogeneous_pull {R : Type*} [CommRing R] {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ R) {p : MvPolynomial ι R} {m : ℕ}
    (h : p.IsHomogeneous m) : (pull A p).IsHomogeneous m := by
  have hlin (i : ι) : (∑ j, C (A i j) * X j : MvPolynomial κ R).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j hj
    exact isHomogeneous_C_mul_X (A i j) j
  simpa [pull] using h.aeval _ hlin

theorem pderiv_pull {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ R) (p : MvPolynomial ι R) (j : κ) :
    pderiv j (pull A p) = pull A (dir (fun i => A i j) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [dir]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, dir_add, map_add]
  | mul_X p k hp =>
    have hx : pderiv j (pull A (X k)) = C (A k j) := by
      simp only [pull, aeval_X, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add,
        pderiv_X', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [map_mul, pderiv_mul, hp, hx, dir_mul, dir_X, map_add]
    simp [pull]

theorem hasDeriv_eval_line (p : Poly) (a v : Vec) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.eval (a + s • v)) ((dir v p).eval (a + t • v)) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [dir] using (hasDerivAt_const t c)
  | add p q hp hq =>
    rw [dir_add, map_add]
    have hh : (fun s : ℝ => (eval (a+s • v)) (p+q)) =
        (fun s : ℝ => (eval (a+s • v)) p) + (fun s : ℝ => (eval (a+s • v)) q) := by
      funext s
      simp
    rw [hh]
    exact hp.add hq
  | mul_X p i hp =>
    have hv : HasDerivAt (fun s : ℝ => a i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (a i)
    rw [dir_mul, dir_X, map_add, map_mul, map_mul, eval_C, eval_X]
    have hh : (fun s : ℝ => (eval (a+s • v)) (p * X i)) =
        (fun s : ℝ => (eval (a+s • v)) p) * (fun s => a i + s * v i) := by
      funext s
      simp
    rw [hh]
    exact hp.mul hv

theorem eval_cont (p : Poly) : Continuous (fun x : Vec => p.eval x) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (continuous_const : Continuous (fun _ : Vec => c))
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    simp
  | mul_X p i hp =>
    convert hp.mul (continuous_apply i) using 1
    funext x
    simp

theorem euler_eval {p : Poly} {m : ℕ} (hp : p.IsHomogeneous m) (x : Vec) :
    (dir x p).eval x = (m : ℝ) * p.eval x := by
  have he := congrArg (eval x) hp.sum_X_mul_pderiv
  simpa [dir, nsmul_eq_mul] using he


noncomputable def unit (i : Fin 3) : Vec := Pi.single i 1

theorem dir_unit (p : Poly) (i : Fin 3) : dir (unit i) p = pderiv i p := by
  simp [dir, unit, Pi.single_apply, apply_ite C, ite_mul]

noncomputable def axis (q : Poly) (x : Vec) (i : Fin 3) (t : ℝ) : ℝ :=
  q.eval (x + t • unit i)

theorem axis_deriv (q : Poly) (x : Vec) (i : Fin 3) :
    deriv (axis q x i) = axis (pderiv i q) x i := by
  ext t
  exact (hasDeriv_eval_line q x (unit i) t).deriv.trans
    (by rw [dir_unit]; rfl)

theorem second_deriv_nonneg_of_min {f : ℝ → ℝ} (hmin : IsLocalMin f 0)
    (hcont : ContinuousAt f 0) : 0 ≤ deriv (deriv f) 0 := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hcont
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hmin, hmax] with x hx hy
    exact le_antisymm hy hx
  rw [he.deriv.deriv_eq] at hneg
  simp at hneg

noncomputable def J (p : Fin 3 → Poly) : Poly :=
  Matrix.det (Matrix.of (fun i j => pderiv j (p i)))

noncomputable def e : Vec := unit 2

noncomputable def value (q : Poly) : ℝ := q.eval e

theorem homogeneous_J (p : Fin 3 → Poly) {m : ℕ} (hp : ∀ i, (p i).IsHomogeneous m) :
    (J p).IsHomogeneous (3 * (m - 1)) := by
  let r := m - 1
  have hm (i j : Fin 3) : (pderiv j (p i)).IsHomogeneous r := (hp i).pderiv
  have ht (i j k l a b : Fin 3) :
      (pderiv j (p i) * pderiv l (p k) * pderiv b (p a)).IsHomogeneous (3 * r) := by
    simpa only [show r + r + r = 3 * r by omega] using
      ((hm i j).mul (hm k l)).mul (hm a b)
  unfold J
  rw [Matrix.det_fin_three]
  simpa only [Matrix.of_apply] using (((((ht 0 0 1 1 2 2).sub (ht 0 0 1 2 2 1)).sub (ht 0 1 1 0 2 2)).add
    (ht 0 1 1 2 2 0)).add (ht 0 2 1 0 2 1)).sub (ht 0 2 1 1 2 0)

theorem eval_deriv_z_at_e {q : Poly} {m : ℕ} (hq : q.IsHomogeneous m) :
    value (pderiv 2 q) = m * value q := by
  simpa [value, e, dir_unit] using euler_eval hq e

theorem J_eval_one {p : Fin 3 → Poly}
    (h : ∀ i j, value (pderiv j (p i)) = if i = j then 1 else 0) :
    value (J p) = 1 := by
  unfold J value at *
  rw [Matrix.det_fin_three]
  norm_num [Matrix.of_apply, h, Fin.ext_iff]

noncomputable def H (p : Fin 3 → Poly) (i j k : Fin 3) : ℝ :=
  value (pderiv k (pderiv j (p i)))

theorem H_symm (p : Fin 3 → Poly) (i j k : Fin 3) : H p i j k = H p i k j := by
  rw [H, H, pderiv_comm']

theorem J_eval_first {p : Fin 3 → Poly} (k : Fin 3)
    (h : ∀ i j, value (pderiv j (p i)) = if i = j then 1 else 0) :
    value (pderiv k (J p)) = H p 0 0 k + H p 1 1 k + H p 2 2 k := by
  unfold J H value at *
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, pderiv_mul, map_add, map_sub, map_mul]
  norm_num [Matrix.of_apply, h, Fin.ext_iff]

theorem J_eval_second {p : Fin 3 → Poly} (k : Fin 3)
    (h : ∀ i j, value (pderiv j (p i)) = if i = j then 1 else 0) :
    value (pderiv k (pderiv k (J p))) =
      value (pderiv k (pderiv k (pderiv 0 (p 0)))) +
      value (pderiv k (pderiv k (pderiv 1 (p 1)))) +
      value (pderiv k (pderiv k (pderiv 2 (p 2)))) +
      2 * (H p 0 0 k * H p 1 1 k + H p 0 0 k * H p 2 2 k +
        H p 1 1 k * H p 2 2 k - H p 0 1 k * H p 1 0 k -
        H p 0 2 k * H p 2 0 k - H p 1 2 k * H p 2 1 k) := by
  unfold J H value at *
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, pderiv_mul, map_add, map_sub, map_mul]
  norm_num [Matrix.of_apply, h, Fin.ext_iff]
  ring

theorem H_radial {p : Fin 3 → Poly} {m : ℕ} (hh : ∀ i, (p i).IsHomogeneous m)
    (h : ∀ i j, value (pderiv j (p i)) = if i = j then 1 else 0) (i j : Fin 3) :
    H p i j 2 = if i = j then ((m - 1 : ℕ) : ℝ) else 0 := by
  rw [H, eval_deriv_z_at_e (hh i).pderiv, h]
  split <;> simp

theorem H_trace {p : Fin 3 → Poly} (hh : ∀ i, polynomialLaplacian (p i) = 0)
    (i : Fin 3) : H p i 0 0 + H p i 1 1 + H p i 2 2 = 0 := by
  have he := congrArg (eval e) (hh i)
  simpa [polynomialLaplacian, Fin.sum_univ_three, H, value] using he

theorem third_trace {p : Fin 3 → Poly} (hh : ∀ i, polynomialLaplacian (p i) = 0)
    (i j : Fin 3) : ∑ k, value (pderiv k (pderiv k (pderiv j (p i)))) = 0 := by
  have he := congrArg (fun q => (pderiv j q).eval e) (hh i)
  simp only [polynomialLaplacian, map_sum, map_zero] at he
  unfold value
  rw [← he]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pderiv_comm' (p i) k j, pderiv_comm' (pderiv k (p i)) k j]

theorem J_lap {p : Fin 3 → Poly} {m : ℕ} (hh : ∀ i, polynomialLaplacian (p i) = 0)
    (hm : ∀ i, (p i).IsHomogeneous m)
    (hn : ∀ i j, value (pderiv j (p i)) = if i = j then 1 else 0)
    (h0 : value (pderiv 0 (J p)) = 0) (h1 : value (pderiv 1 (J p)) = 0) :
    ∑ k, value (pderiv k (pderiv k (J p))) =
      8 * ((m - 1 : ℕ) : ℝ)^2 - 4 * ((H p 0 0 0)^2 + (H p 0 0 1)^2) := by
  have hd := H_radial hm hn
  have ha := H_trace hh 0
  have hb := H_trace hh 1
  have hc := H_trace hh 2
  have hthird0 := third_trace hh 0 0
  have hthird1 := third_trace hh 1 1
  have hthird2 := third_trace hh 2 2
  have hs0 := H_symm p 1 1 0
  have hs1 := H_symm p 0 1 0
  have hs3 := H_symm p 2 2 0
  have hs4 := H_symm p 2 2 1
  have hs5 := H_symm p 0 2 0
  have hs6 := H_symm p 0 2 1
  have hs7 := H_symm p 1 2 0
  have hs8 := H_symm p 1 2 1
  rw [J_eval_first 0 hn] at h0
  rw [J_eval_first 1 hn] at h1
  simp only [Fin.sum_univ_three] at hthird0 hthird1 hthird2 ⊢
  simp only [J_eval_second _ hn]
  simp only [hs3, hs4] at h0 h1
  norm_num [hd, Fin.ext_iff] at h0 h1 ha hb hc
  have hd0 : H p 1 0 1 = -H p 0 0 0 := by linarith
  have hd1 : H p 1 0 0 = H p 0 0 1 := by linarith
  have hd2 : H p 0 1 1 = -H p 0 0 0 := by linarith
  have hd3 : H p 1 1 1 = -H p 0 0 1 := by linarith
  simp only [hs0, hs1, hs3, hs4, hs5, hs6, hs7, hs8, hd0, hd1, hd2, hd3]
  norm_num [hd, Fin.ext_iff]
  have hd4 : H p 2 0 0 + H p 2 1 1 = -((m - 1 : ℕ) : ℝ) := by linarith
  linear_combination hthird0 + hthird1 + hthird2 - (2 * ((m - 1 : ℕ) : ℝ)) * hd4


noncomputable def N : Poly := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

theorem N_at_e : value N = 1 := by
  norm_num [value, N, e, unit, Pi.single_apply, Fin.ext_iff]

theorem N_deriv_at_e (i : Fin 3) (hi : i ≠ 2) :
    value (pderiv i N) = 0 := by
  fin_cases i
  all_goals norm_num [value, N, e, unit, Pi.single_apply, Fin.ext_iff, pderiv_pow, pderiv_X'] at *

theorem N_second_at_e (i : Fin 3) (hi : i ≠ 2) :
    value (pderiv i (pderiv i N)) = 2 := by
  fin_cases i
  all_goals norm_num [value, N, e, unit, Pi.single_apply, Fin.ext_iff, pderiv_pow,
      pderiv_X', pderiv_mul, nsmul_eq_mul] at *

theorem N_power_deriv_at_e (i : Fin 3) (hi : i ≠ 2) (d : ℕ) :
    value (pderiv i (N ^ d)) = 0 := by
  rw [pderiv_pow]
  change (eval e) _ = _
  simp only [nsmul_eq_mul, map_mul, map_pow, map_natCast]
  change (d : ℝ) * (value N) ^ (d - 1) * value (pderiv i N) = _
  rw [N_deriv_at_e i hi, mul_zero]

theorem N_power_second_at_e (i : Fin 3) (hi : i ≠ 2) (d : ℕ) :
    value (pderiv i (pderiv i (N ^ d))) = 2 * d := by
  rw [pderiv_pow]
  have hcast : pderiv i (d : Poly) = 0 := by rw [← map_natCast C d, pderiv_C]
  simp only [pderiv_mul, pderiv_pow, hcast, zero_mul, zero_add]
  change (eval e) _ = _
  simp only [map_mul, map_add, map_pow, map_natCast, nsmul_eq_mul]
  have h0 := N_deriv_at_e i hi
  have h1 := N_at_e
  have h2 := N_second_at_e i hi
  unfold value at h0 h1 h2
  simp [h0, h1, h2, mul_comm]

theorem normalized_cannot_minimize (p : Fin 3 → Poly) {m : ℕ} (hm : 1 < m)
    (hh : ∀ i, polynomialLaplacian (p i) = 0)
    (degree : ∀ i, (p i).IsHomogeneous m)
    (hn : ∀ i j, value (pderiv j (p i)) = if i = j then 1 else 0)
    (hmin : ∀ x : Vec, (N.eval x) ^ (3 * (m - 1)) ≤ ((J p).eval x) ^ 2) : False := by
  let Q := J p ^ 2 - N ^ (3 * (m - 1))
  have hj := J_eval_one hn
  have hv : value Q = 0 := by
    change (eval e) (_ - _) = _
    rw [map_sub, map_pow, map_pow]
    change value (J p) ^ 2 - value N ^ (3 * (m-1)) = _
    simp [hj, N_at_e]
  have hcritical (i : Fin 3) (hi : i ≠ 2) :
      value (pderiv i (J p)) = 0 ∧
        ((3 * (m - 1) : ℕ) : ℝ) ≤ value (pderiv i (pderiv i (J p))) := by
    have hmin' : IsLocalMin (axis Q e i) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change (eval (e + (0 : ℝ) • unit i)) Q ≤ (eval (e + t • unit i)) Q
      rw [zero_smul, add_zero]
      change value Q ≤ (eval (e + t • unit i)) (_ - _)
      rw [hv, map_sub, map_pow, map_pow]
      exact sub_nonneg.mpr (hmin _)
    have hd := hmin'.deriv_eq_zero
    have he := second_deriv_nonneg_of_min hmin' ((hasDeriv_eval_line Q e (unit i) 0).continuousAt)
    rw [axis_deriv] at hd
    rw [axis_deriv, axis_deriv] at he
    simp only [axis, zero_smul, add_zero] at hd he
    change value (pderiv i Q) = 0 at hd
    change 0 ≤ value (pderiv i (pderiv i Q)) at he
    have hq : value (pderiv i (J p ^ 2)) = 2 * value (pderiv i (J p)) := by
      rw [pderiv_pow]
      change (eval e) _ = _
      simp only [nsmul_eq_mul, map_mul, map_pow, map_natCast]
      change (2 : ℝ) * value (J p) ^ (2 - 1) * value (pderiv i (J p)) = _
      norm_num [hj]
    have hd0 : value (pderiv i (J p)) = 0 := by
      have hd' : value (pderiv i (J p ^ 2)) - value (pderiv i (N ^ (3 * (m - 1)))) = 0 := by
        simpa only [Q, value, map_sub] using hd
      rw [hq, N_power_deriv_at_e i hi, sub_zero] at hd'
      linarith
    refine ⟨hd0, ?_⟩
    have hq2 : value (pderiv i (pderiv i (J p ^ 2))) =
        2 * value (pderiv i (pderiv i (J p))) := by
      rw [pderiv_pow]
      norm_num [pderiv_mul, nsmul_eq_mul, value] at *
      simp [hj, hd0]
    have he' : 0 ≤ value (pderiv i (pderiv i (J p ^ 2))) -
        value (pderiv i (pderiv i (N ^ (3 * (m - 1))))) := by
      simpa only [Q, value, map_sub] using he
    rw [hq2, N_power_second_at_e i hi] at he'
    linarith
  obtain ⟨h0, h00⟩ := hcritical 0 (by decide)
  obtain ⟨h1, h11⟩ := hcritical 1 (by decide)
  have hl := J_lap hh degree hn h0 h1
  have hj2 := (homogeneous_J p degree).pderiv (i := (2 : Fin 3))
  have hz1 := eval_deriv_z_at_e (homogeneous_J p degree)
  rw [hj, mul_one] at hz1
  have hz2 := eval_deriv_z_at_e hj2
  rw [hz1] at hz2
  rw [Fin.sum_univ_three, hz2] at hl
  have hdcast :
      (((3 * (m - 1) - 1 : ℕ)) : ℝ) = 3 * ((m - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hdcast] at hl
  push_cast at hl h00 h11
  have hm' : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  nlinarith [sq_nonneg (H p 0 0 0), sq_nonneg (H p 0 0 1),
    sq_nonneg ((m - 1 : ℕ) : ℝ)]


theorem no_three_arms {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hcont : ContinuousOn f S) (hinj : S.InjOn f) {a : ℝ} (ha : 0 < a)
    (c : Fin 3 → ℝ → X) (z : X)
    (hc : ∀ i, ContinuousOn (c i) (Icc 0 a))
    (hcS : ∀ i, MapsTo (c i) (Icc 0 a) S)
    (hz : ∀ i, c i 0 = z)
    (hne : ∀ i t, t ∈ Ioc 0 a → c i t ≠ z)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ∈ Ioc 0 a → t ∈ Ioc 0 a → c i s ≠ c j t) :
    False := by
  classical
  let g (i : Fin 3) (t : ℝ) := f (c i t)
  have hgc (i : Fin 3) : ContinuousOn (g i) (Icc 0 a) := hcont.comp (hc i) (hcS i)
  have hga (i : Fin 3) : g i a ≠ f z := by
    have hzero : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
    have hzS : z ∈ S := hz i ▸ hcS i hzero
    exact fun he => hne i a ⟨ha, le_rfl⟩ (hinj (hcS i ⟨ha.le, le_rfl⟩) hzS he)
  let tag (i : Fin 3) : Bool := decide (f z < g i a)
  have htag : ¬ Function.Injective tag := by
    intro hi
    have h := Fintype.card_le_of_injective tag hi
    norm_num at h
  obtain ⟨i, j, hij, hneij⟩ : ∃ i j, tag i = tag j ∧ i ≠ j := by
    simpa [Function.Injective, not_forall] using htag
  have hc0 (i : Fin 3) : g i 0 = f z := congrArg f (hz i)
  have impossible (r : ℝ) (hr : r ≠ f z)
      (hri : r ∈ g i '' Icc 0 a) (hrj : r ∈ g j '' Icc 0 a) : False := by
    obtain ⟨s, hs, hsr⟩ := hri
    obtain ⟨t, ht, htr⟩ := hrj
    have hsp : 0 < s := lt_of_le_of_ne hs.1 (fun h => hr (by simpa [← h, hc0] using hsr.symm))
    have htp : 0 < t := lt_of_le_of_ne ht.1 (fun h => hr (by simpa [← h, hc0] using htr.symm))
    exact hdisj i j hneij s t ⟨hsp, hs.2⟩ ⟨htp, ht.2⟩
      (hinj (hcS i hs) (hcS j ht) (hsr.trans htr.symm))
  by_cases hi : f z < g i a
  · have hj : f z < g j a := by simpa [tag, hi] using hij.symm
    let r := min (g i a) (g j a)
    have hr : f z < r := lt_min hi hj
    exact impossible r hr.ne'
      (intermediate_value_Icc ha.le (hgc i) ⟨(hc0 i).trans_le hr.le, min_le_left _ _⟩)
      (intermediate_value_Icc ha.le (hgc j) ⟨(hc0 j).trans_le hr.le, min_le_right _ _⟩)
  · have hj : ¬ f z < g j a := by simpa [tag, hi] using hij.symm
    have hir := lt_of_le_of_ne (not_lt.mp hi) (hga i)
    have hjr := lt_of_le_of_ne (not_lt.mp hj) (hga j)
    let r := max (g i a) (g j a)
    have hr : r < f z := max_lt hir hjr
    exact impossible r hr.ne
      (intermediate_value_Icc' ha.le (hgc i) ⟨le_max_left _ _, hr.le.trans_eq (hc0 i).symm⟩)
      (intermediate_value_Icc' ha.le (hgc j) ⟨le_max_right _ _, hr.le.trans_eq (hc0 j).symm⟩)


noncomputable def combine (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → Poly) (i : Fin 3) : Poly :=
  ∑ j, C (A i j) * p j

theorem combine_hom (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → Poly) {m : ℕ}
    (h : ∀ i, (p i).IsHomogeneous m) (i : Fin 3) :
    (combine A p i).IsHomogeneous m :=
  IsHomogeneous.sum Finset.univ _ m (fun j _ => (h j).C_mul _)

theorem lap_combine (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → Poly)
    (h : ∀ i, polynomialLaplacian (p i) = 0) (i : Fin 3) :
    polynomialLaplacian (combine A p i) = 0 := by
  unfold polynomialLaplacian combine
  simp only [map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change ∑ j, C (A i j) * polynomialLaplacian (p j) = 0
  simp [h]

theorem dir_dir (b : Vec) (p : Poly) :
    dir b (dir b p) = ∑ i, ∑ j, C (b i * b j) * pderiv i (pderiv j p) := by
  unfold dir
  simp only [map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, Finset.mul_sum, map_mul, mul_assoc]

theorem lap_pull (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Poly) (hA : A * A.transpose = 1) :
    polynomialLaplacian (pull A p) = pull A (polynomialLaplacian p) := by
  unfold polynomialLaplacian
  simp only [pderiv_pull, ← map_sum]
  congr 1
  simp only [dir_dir]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  have he : (∑ j : Fin 3, if i = j then pderiv i (pderiv j p) else 0) =
      pderiv i (pderiv i p) := by simp
  rw [← he]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_mul, ← map_sum]
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hA
  change (∑ k, A i k * A j k) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j at h
  rw [h, Matrix.one_apply]
  split <;> simp

noncomputable def jac (p : Fin 3 → Poly) (x : Vec) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => (pderiv j (p i)).eval x)

theorem J_eq_det (p : Fin 3 → Poly) (x : Vec) : (J p).eval x = (jac p x).det := by
  rw [J, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [jac]

theorem jac_pull (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → Poly) (x : Vec) :
    jac (fun i => pull A (p i)) x = jac p (A.mulVec x) * A := by
  ext i j
  simp [jac, pderiv_pull, dir, eval_pull, Matrix.mul_apply, mul_comm]

theorem jac_combine (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → Poly) (x : Vec) :
    jac (combine A p) x = A * jac p x := by
  ext i j
  simp [jac, combine, pderiv_mul, Matrix.mul_apply]


abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem norm_sq (v : Vec) : ‖(WithLp.toLp 2 v : Space)‖ ^ 2 = N.eval v := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [N, Real.norm_eq_abs, sq_abs]

theorem equiv_at_e (x : Vec) (hx : N.eval x = 1) :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ), A * A.transpose = 1 ∧ A.mulVec e = x ∧
      (∀ v, N.eval (A.mulVec v) = N.eval v) := by
  let u : Space := WithLp.toLp 2 e
  let w : Space := WithLp.toLp 2 x
  have hnorm : ‖u‖ = ‖w‖ := by
    have hu := norm_sq e
    have hw := norm_sq x
    change ‖u‖ ^ 2 = value N at hu
    change ‖w‖ ^ 2 = N.eval x at hw
    rw [N_at_e] at hu
    rw [hx] at hw
    nlinarith [norm_nonneg u, norm_nonneg w]
  let F := (ℝ ∙ (u - w))ᗮ.reflection
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let A := LinearMap.toMatrix b.toBasis b.toBasis F.toLinearEquiv.toLinearMap
  have hF : F u = w := Submodule.reflection_sub hnorm
  have hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := F.toMatrix_mem_unitaryGroup b b
  have hAA : A * A.transpose = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hA
  have hmul (v : Vec) : A.mulVec v = (F (WithLp.toLp 2 v : Space)).ofLp := by
    have h := F.toLinearEquiv.toLinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
      (WithLp.toLp 2 v : Space)
    funext i
    exact congrFun h i
  refine ⟨A, hAA, ?_, ?_⟩
  · rw [hmul, hF]
  · intro v
    rw [hmul, ← norm_sq, ← norm_sq, WithLp.toLp_ofLp, F.norm_map]

theorem exists_J_zero (p : Fin 3 → Poly) {m : ℕ} (hm : 1 < m)
    (degree : ∀ i, (p i).IsHomogeneous m) (hlap : ∀ i, polynomialLaplacian (p i) = 0) :
    ∃ x : Vec, N.eval x = 1 ∧ (J p).eval x = 0 := by
  by_contra! hno
  have hs : (Metric.sphere (0 : Space) 1).Nonempty := by
    refine ⟨WithLp.toLp 2 e, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have h := norm_sq e
    change _ = value N at h
    rw [N_at_e] at h
    nlinarith [norm_nonneg (WithLp.toLp 2 e : Space)]
  let jf (u : Space) := (J p).eval u.ofLp ^ 2
  have hc : Continuous jf :=
    ((eval_cont (J p)).comp (PiLp.continuous_ofLp 2 _)).pow 2
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn hs hc.continuousOn
  let x : Vec := u.ofLp
  have hx : N.eval x = 1 := by
    rw [← norm_sq, show WithLp.toLp 2 x = u from rfl]
    have hnu : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    rw [hnu, one_pow]
  have hjx : (J p).eval x ≠ 0 := hno x hx
  have hscale (v : Vec) :
      (N.eval v) ^ (3 * (m - 1)) * (J p).eval x ^ 2 ≤ (J p).eval v ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv
    · have hd : 3 * (m - 1) ≠ 0 := by omega
      have hz : N.eval (0 : Vec) = 0 := by simp [N]
      rw [hz, zero_pow hd, zero_mul]
      exact sq_nonneg _
    let t := ‖(WithLp.toLp 2 v : Space)‖
    have ht : 0 < t := norm_pos_iff.mpr (fun h => hv (congrArg WithLp.ofLp h))
    let y : Space := t⁻¹ • WithLp.toLp 2 v
    have hy : y ∈ Metric.sphere (0 : Space) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
      exact inv_mul_cancel₀ ht.ne'
    have hh := hmin hy
    change (J p).eval x ^ 2 ≤ (J p).eval (t⁻¹ • v) ^ 2 at hh
    rw [eval_scale (homogeneous_J p degree)] at hh
    have hvn := norm_sq v
    change t ^ 2 = N.eval v at hvn
    rw [← hvn, pow_right_comm t 2 (3 * (m - 1))]
    calc
      (t ^ (3 * (m - 1))) ^ 2 * (J p).eval x ^ 2 ≤
        (t ^ (3 * (m - 1))) ^ 2 * ((t⁻¹) ^ (3 * (m - 1)) * (J p).eval v) ^ 2 :=
          mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = (J p).eval v ^ 2 := by
        rw [← mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  obtain ⟨A, hA, hAe, hAn⟩ := equiv_at_e x hx
  let r (i : Fin 3) := pull A (p i)
  let U := jac r e
  have hAdet : A.det ≠ 0 := by
    have hd := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hUdet : U.det ≠ 0 := by
    change (jac r e).det ≠ 0
    rw [show jac r e = jac p (A.mulVec e) * A from jac_pull A p e,
      hAe, Matrix.det_mul, ← J_eq_det]
    exact mul_ne_zero hjx hAdet
  let q := combine U⁻¹ r
  have heq (v : Vec) : jac q v = U⁻¹ * (jac p (A.mulVec v) * A) := by
    rw [show jac q v = U⁻¹ * jac r v from jac_combine _ _ _, jac_pull A p v]
  have hident : jac q e = 1 := by
    rw [show jac q e = U⁻¹ * U from jac_combine _ _ _, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hUdet)]
  have hrL (i : Fin 3) : polynomialLaplacian (r i) = 0 := by
    rw [show r i = pull A (p i) from rfl, lap_pull A (p i) hA, hlap, map_zero]
  have hqL (i : Fin 3) : polynomialLaplacian (q i) = 0 := lap_combine _ r hrL i
  have hqH (i : Fin 3) : (q i).IsHomogeneous m :=
    combine_hom _ r (fun j => homogeneous_pull A (degree j)) i
  have hqI (i j : Fin 3) : value (pderiv j (q i)) = if i = j then 1 else 0 := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hident
    simpa only [jac, Matrix.of_apply, Matrix.one_apply, value] using he
  have hdet (v : Vec) : (J q).eval v = U⁻¹.det * ((J p).eval (A.mulVec v) * A.det) := by
    rw [J_eq_det, heq, Matrix.det_mul, Matrix.det_mul, J_eq_det]
  have he1 := hdet e
  change value (J q) = _ at he1
  rw [J_eval_one hqI, hAe] at he1
  have hecoef : U⁻¹.det * A.det * (J p).eval x = 1 := by
    linarith [he1]
  apply normalized_cannot_minimize q hm hqL hqH hqI
  intro v
  have hv := hscale (A.mulVec v)
  rw [hAn] at hv
  have hmult := mul_le_mul_of_nonneg_left hv (sq_nonneg (U⁻¹.det * A.det))
  rw [hdet]
  calc
    (N.eval v) ^ (3 * (m - 1)) =
        (U⁻¹.det * A.det)^2 * ((N.eval v) ^ (3 * (m - 1)) * (J p).eval x ^ 2) := by
          calc
            _ = (U⁻¹.det * A.det * (J p).eval x)^2 * (N.eval v) ^ (3 * (m - 1)) := by
              rw [hecoef, one_pow, one_mul]
            _ = _ := by ring
    _ ≤ (U⁻¹.det * A.det)^2 * (J p).eval (A.mulVec v)^2 := hmult
    _ = (U⁻¹.det * ((J p).eval (A.mulVec v) * A.det)) ^ 2 := by ring


noncomputable def cut : Poly →ₐ[ℝ] Poly :=
  aeval (fun i => if i = 2 then 1 else X i)

noncomputable def flat (a b t : ℝ) : Vec := ![a, b, t]

theorem cut_eval (q : Poly) (a b t : ℝ) : (cut q).eval (flat a b t) = q.eval (flat a b 1) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [cut]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X]
    fin_cases i <;> norm_num [cut, flat, Fin.ext_iff]

theorem pderiv_cut (q : Poly) (i : Fin 3) :
    pderiv i (cut q) = if i = 2 then 0 else cut (pderiv i q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    split <;> simp
  | mul_X p j hp =>
    have hx : pderiv i (cut (X j)) = if i = 2 then 0 else cut (pderiv i (X j)) := by
      fin_cases i <;> fin_cases j <;> norm_num [cut, pderiv_X', Fin.ext_iff]
    rw [map_mul, pderiv_mul, hp, hx]
    split <;> simp [mul_comm, add_comm]

theorem cut_radial {q : Poly} {m : ℕ} (hq : q.IsHomogeneous m) :
    cut (pderiv 2 q) = (m : ℕ) • cut q -
      (X 0 * pderiv 0 (cut q) + X 1 * pderiv 1 (cut q)) := by
  have he := congrArg cut hq.sum_X_mul_pderiv
  simp only [Fin.sum_univ_three, map_add, map_mul, map_nsmul] at he
  have h0 := pderiv_cut q 0
  have h1 := pderiv_cut q 1
  norm_num [Fin.ext_iff] at h0 h1
  rw [← h0, ← h1] at he
  have x0 : cut (X 0) = X 0 := by norm_num [cut, Fin.ext_iff]
  have x1 : cut (X 1) = X 1 := by norm_num [cut, Fin.ext_iff]
  have x2 : cut (X 2) = 1 := by norm_num [cut]
  rw [x0, x1, x2, one_mul] at he
  exact eq_sub_of_add_eq (by simpa [add_comm] using he)

theorem component_deriv (q : Poly) (k : ℕ) (i : Fin 3) :
    homogeneousComponent k (pderiv i q) = pderiv i (homogeneousComponent (k + 1) q) := by
  ext d
  have ht : (d + Finsupp.single i 1).degree = d.degree + 1 := by simp
  simp only [coeff_homogeneousComponent, coeff_pderiv, ht, Nat.add_right_cancel_iff]
  split <;> simp

theorem component_Xderiv (q : Poly) (k : ℕ) (i : Fin 3) :
    homogeneousComponent k (X i * pderiv i q) =
      X i * pderiv i (homogeneousComponent k q) := by
  ext d
  by_cases hi : d i = 0
  · simp [coeff_homogeneousComponent, coeff_X_mul', hi]
  · have he : (d - Finsupp.single i 1) + Finsupp.single i 1 = d :=
      Finsupp.sub_add_single_one_cancel hi
    simp only [coeff_X_mul', if_neg hi, coeff_pderiv, he, coeff_homogeneousComponent]
    split <;> simp

theorem component_cut_radial {q : Poly} {m : ℕ} (hq : q.IsHomogeneous m)
    (k : ℕ) (hz : homogeneousComponent k (cut q) = 0) :
    homogeneousComponent k (cut (pderiv 2 q)) = 0 := by
  rw [cut_radial hq, map_sub, map_nsmul, map_add, component_Xderiv, component_Xderiv, hz]
  simp

theorem leading_component_harmonic {q : Poly} {m k : ℕ} (hq : q.IsHomogeneous m)
    (hl : polynomialLaplacian q = 0) (hk : 2 ≤ k)
    (hz : ∀ j < k, homogeneousComponent j (cut q) = 0) :
    polynomialLaplacian (homogeneousComponent k (cut q)) = 0 := by
  have he := congrArg (fun q0 => homogeneousComponent (k - 2) (cut q0)) hl
  simp only [polynomialLaplacian, Fin.sum_univ_three, map_add, map_zero] at he ⊢
  have hc (i : Fin 3) (hi : i ≠ 2) :
      cut (pderiv i (pderiv i q)) = pderiv i (pderiv i (cut q)) := by
    have h0 := pderiv_cut (pderiv i q) i
    rw [if_neg hi] at h0
    rw [← h0, pderiv_cut q i, if_neg hi]
  rw [hc 0 (by decide), hc 1 (by decide), component_deriv, component_deriv,
    component_deriv, component_deriv, show k - 2 + 1 + 1 = k by omega,
    component_cut_radial hq.pderiv _ (component_cut_radial hq _ (hz _ (by omega))),
    add_zero] at he
  have hz' : pderiv 2 (cut q) = 0 := by simp [pderiv_cut]
  have hz'' := congrArg (homogeneousComponent (k - 1)) hz'
  rw [component_deriv, show k - 1 + 1 = k by omega, map_zero] at hz''
  rw [hz'', map_zero, add_zero]
  exact he


theorem dir_two {R : Type*} [CommRing R] (a b : Fin 3 → R) (p : MvPolynomial (Fin 3) R) :
    dir a (dir b p) = ∑ i, ∑ j, C (a i * b j) * pderiv i (pderiv j p) := by
  unfold dir
  simp only [map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, Finset.mul_sum, map_mul, mul_assoc]

noncomputable def complexFrame : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1/2, 1/2, 0; -Complex.I/2, Complex.I/2, 0; 0, 0, 1]

theorem frame_mixed (q : MvPolynomial (Fin 3) ℂ)
    (h : pderiv 0 (pderiv 0 q) + pderiv 1 (pderiv 1 q) = 0) :
    pderiv 0 (pderiv 1 (pull complexFrame q)) = 0 := by
  rw [pderiv_pull, pderiv_pull, dir_two]
  have hi : (-Complex.I / 2) * (Complex.I / 2) = (1/4 : ℂ) := by
    linear_combination -(1/4 : ℂ) * Complex.I_sq
  have hz : ∑ i : Fin 3, ∑ j : Fin 3,
      C (complexFrame i 0 * complexFrame j 1) * pderiv i (pderiv j q) = 0 := by
    simp [Fin.sum_univ_three, complexFrame, Matrix.of_apply, hi, pderiv_comm' q 1 0]
    have hc0 : C ((2 : ℂ)⁻¹) * C (2⁻¹ : ℂ) = (C (1/4 : ℂ) : MvPolynomial (Fin 3) ℂ) := by
      rw [← map_mul]
      congr 1
      norm_num
    have hc1 : C (-Complex.I / 2) * C (Complex.I / 2) = (C (1/4 : ℂ) : MvPolynomial (Fin 3) ℂ) := by
      rw [← map_mul, hi]
    have hcross : C (2⁻¹ : ℂ) * C (Complex.I / 2) +
        C (-Complex.I / 2) * C (2⁻¹ : ℂ) = (0 : MvPolynomial (Fin 3) ℂ) := by
      rw [← map_mul, ← map_mul, ← map_add]
      have he : (2 : ℂ)⁻¹ * (Complex.I / 2) + (-Complex.I / 2) * 2⁻¹ = 0 := by ring
      rw [he, map_zero]
    rw [hc0, hc1]
    calc
      _ = C (1 / 4 : ℂ) * (pderiv 0 (pderiv 0 q) + pderiv 1 (pderiv 1 q)) +
          (C (2⁻¹ : ℂ) * C (Complex.I / 2) + C (-Complex.I / 2) * C (2⁻¹ : ℂ)) *
            pderiv 0 (pderiv 1 q) := by ring
      _ = 0 := by simp [h, hcross]
  rw [hz, map_zero]


theorem coeff_vanish_of_deriv {q : MvPolynomial (Fin 3) ℂ} {i : Fin 3}
    (h : pderiv i q = 0) {d : Fin 3 →₀ ℕ} (hd : d i ≠ 0) :
    coeff d q = 0 := by
  have hh := congrArg (coeff (d - Finsupp.single i 1)) h
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hd, coeff_zero] at hh
  apply (mul_eq_zero.mp hh).resolve_right
  let b : Fin 3 →₀ ℕ := d - Finsupp.single i 1
  exact_mod_cast Nat.succ_ne_zero (b i)

theorem coeff_vanish_of_mixed {q : MvPolynomial (Fin 3) ℂ}
    (h : pderiv 0 (pderiv 1 q) = 0) {d : Fin 3 →₀ ℕ}
    (d0 : d 0 ≠ 0) (d1 : d 1 ≠ 0) : coeff d q = 0 := by
  let b := d - Finsupp.single 1 1
  have hb : b 0 ≠ 0 := by simpa [b, Finsupp.sub_apply, Finsupp.single_apply, Fin.ext_iff] using d0
  have hh := coeff_vanish_of_deriv h hb
  rw [coeff_pderiv, show b + Finsupp.single 1 1 = d from Finsupp.sub_add_single_one_cancel d1] at hh
  apply (mul_eq_zero.mp hh).resolve_right
  exact_mod_cast Nat.succ_ne_zero (b 1)

theorem pure_terms {q : MvPolynomial (Fin 3) ℂ} {k : ℕ} (hk : 0 < k)
    (hh : q.IsHomogeneous k) (hxy : pderiv 0 (pderiv 1 q) = 0) (hz : pderiv 2 q = 0) :
    q = C (coeff (Finsupp.single 0 k) q) * X 0 ^ k +
      C (coeff (Finsupp.single 1 k) q) * X 1 ^ k := by
  classical
  ext d
  simp only [coeff_add, coeff_C_mul, coeff_X_pow]
  by_cases h0 : d = Finsupp.single 0 k
  · subst d
    have hne : Finsupp.single (0 : Fin 3) k ≠ Finsupp.single 1 k := by
      intro h
      have he := congrArg (fun d : Fin 3 →₀ ℕ => d 0) h
      norm_num [Finsupp.single_apply, Fin.ext_iff] at he
      omega
    simp [hne, Ne.symm hne]
  by_cases h1 : d = Finsupp.single 1 k
  · subst d
    simp [h0, Ne.symm h0]
  simp [h0, h1, Ne.symm h0, Ne.symm h1]
  by_contra hn
  have hd2 : d 2 = 0 := by
    by_contra h
    exact hn (coeff_vanish_of_deriv hz h)
  have hd : d 0 + d 1 = k := by
    have hd' := hh hn
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, hd2] using hd'
  by_cases hd0 : d 0 = 0
  · apply h1
    ext i
    fin_cases i
    · simpa [Finsupp.single_apply, Fin.ext_iff] using hd0
    · norm_num [Finsupp.single_apply]
      omega
    · simpa [Finsupp.single_apply, Fin.ext_iff] using hd2
  by_cases hd1 : d 1 = 0
  · apply h0
    ext i
    fin_cases i
    · norm_num [Finsupp.single_apply]
      omega
    · simpa [Finsupp.single_apply, Fin.ext_iff] using hd1
    · simpa [Finsupp.single_apply, Fin.ext_iff] using hd2
  exact hn (coeff_vanish_of_mixed hxy hd0 hd1)


theorem eval_complex_map (p : Poly) (v : Vec) :
    (MvPolynomial.map Complex.ofRealHom p).eval (fun i => (v i : ℂ)) = (p.eval v : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem planar_harmonic_form {p : Poly} {k : ℕ} (hk : 0 < k)
    (hh : p.IsHomogeneous k) (hz : pderiv 2 p = 0)
    (hl : polynomialLaplacian p = 0) :
    ∃ c : ℂ, ∀ x y z : ℝ, p.eval (flat x y z) = (c * ((x : ℂ) + y * Complex.I)^k).re := by
  let q := MvPolynomial.map Complex.ofRealHom p
  have hq : q.IsHomogeneous k := hh.map _
  have hqz : pderiv 2 q = 0 := by
    rw [show q = MvPolynomial.map Complex.ofRealHom p from rfl, pderiv_map, hz, map_zero]
  have hqL : pderiv 0 (pderiv 0 q) + pderiv 1 (pderiv 1 q) = 0 := by
    have h := congrArg (MvPolynomial.map Complex.ofRealHom) hl
    simpa [polynomialLaplacian, Fin.sum_univ_three, pderiv_map, hz, q] using h
  have hz' : pderiv 2 (pull complexFrame q) = 0 := by
    rw [pderiv_pull, dir, Fin.sum_univ_three]
    simp [complexFrame, Matrix.of_apply, Matrix.cons_val_two, hqz]
  have hh' := pure_terms hk (homogeneous_pull complexFrame hq) (frame_mixed q hqL) hz'
  let A := coeff (Finsupp.single 0 k) (pull complexFrame q)
  let B := coeff (Finsupp.single 1 k) (pull complexFrame q)
  refine ⟨A + star B, ?_⟩
  intro x y z
  let w : ℂ := (x : ℂ) + y * Complex.I
  let u : Fin 3 → ℂ := ![w, star w, z]
  have hu : complexFrame.mulVec u = fun i => (flat x y z i : ℂ) := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, complexFrame, u, w, flat,
        Matrix.of_apply, mul_add, add_mul] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have he := congrArg (eval u) hh'
  rw [eval_pull, hu, eval_complex_map] at he
  simp only [map_add, map_mul, map_pow, eval_C, eval_X] at he
  change ((p.eval (flat x y z) : ℝ) : ℂ) = A * w ^ k + B * (star w) ^ k at he
  have hstar : B * (star w) ^ k = star (star B * w ^ k) := by simp
  rw [hstar] at he
  have he' := congrArg Complex.re he
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re, add_mul] using he'


theorem implicit_branch {F : ℝ × ℝ → ℝ} {z : ℝ}
    (hSmooth : ContDiffAt ℝ 1 F (0,z))
    (hzero : F (0,z) = 0) (hderiv : deriv (fun t => F (0,t)) z ≠ 0) :
    ∃ g : ℝ → ℝ, g 0 = z ∧ ContDiffAt ℝ 1 g 0 ∧ ∀ᶠ t in 𝓝 0, F (t, g t) = 0 := by
  let D := fderiv ℝ F (0,z) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hD : D 1 = deriv (fun t => F (0,t)) z := by
    have hf := hSmooth.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hg := (hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)
    exact (hf.hasFDerivAt.comp_hasDerivAt z hg).deriv.symm
  have hinv : D.IsInvertible := by
    let u := Units.mk0 (D 1) (hD.symm ▸ hderiv)
    let L := ContinuousLinearEquiv.unitsEquivAut ℝ u
    refine ⟨L, ?_⟩
    apply ContinuousLinearMap.ext_ring
    simp [L, u]
  refine ⟨hSmooth.implicitFunction (by norm_num) hinv,
    hSmooth.implicitFunction_apply_self _ _, hSmooth.contDiffAt_implicitFunction _ _, ?_⟩
  simpa only [hzero] using hSmooth.eventually_apply_implicitFunction (by norm_num) hinv


theorem contDiff_eval {n : WithTop ℕ∞} (p : Poly) : ContDiff ℝ n (fun x : Vec => p.eval x) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℝ n (fun _ : Vec => c))
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    simp
  | mul_X p i hp =>
    have he : (fun x : Vec => (p * X i).eval x) = (fun x : Vec => p.eval x) * (fun x : Vec => x i) := by
      funext x
      simp
    rw [he]
    exact hp.mul (contDiff_apply ℝ ℝ i)

noncomputable def angleVec (θ : ℝ) : Vec := flat (Real.cos θ) (Real.sin θ) 0
noncomputable def anglePoint (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem anglePoint_norm (θ : ℝ) : ‖anglePoint θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem anglePoint_coord (θ : ℝ) :
    anglePoint θ = (Real.cos θ : ℂ) + Real.sin θ * Complex.I := Complex.exp_ofReal_mul_I θ

theorem contDiff_angleVec {n : WithTop ℕ∞} : ContDiff ℝ n angleVec := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [angleVec, flat] <;> fun_prop

noncomputable def phase (c : ℂ) (k : ℕ) (i : Fin 3) : ℝ :=
  (Real.pi / 2 + i.val * Real.pi - Complex.arg c) / k

theorem phase_identity (c : ℂ) (k : ℕ) (hk : 0 < k) (i : Fin 3) :
    Complex.arg c + k * phase c k i = Real.pi / 2 + i.val * Real.pi := by
  dsimp [phase]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

theorem phase_distinct (c : ℂ) (k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (fun i : Fin 3 => anglePoint (phase c k i)) := by
  intro i j h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hr := congrArg Complex.im hn
  simp [Complex.mul_im] at hr
  have h' : (i.val : ℝ) - j.val = (n : ℝ) * (2 * k) := by
    have he : (k : ℝ) * (phase c k i - phase c k j) = ((i.val : ℝ) - j.val) * Real.pi := by
      linarith [phase_identity c k (by omega) i, phase_identity c k (by omega) j]
    have hz : ((i.val : ℝ) - j.val) * Real.pi =
        ((n : ℝ) * (2 * k)) * Real.pi := by
      rw [← he, hr]
      ring
    exact mul_right_cancel₀ Real.pi_ne_zero hz
  have hh : (i.val : ℤ) - (j.val : ℤ) = n * (2 * (k : ℤ)) := by exact_mod_cast h'
  have hn0 : n = 0 := by
    by_contra hn0
    have hb : -(2 : ℤ) ≤ (i.val : ℤ) - j.val ∧ (i.val : ℤ) - j.val ≤ 2 := by omega
    have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
    rcases lt_or_gt_of_ne hn0 with hnneg | hnpos <;> nlinarith
  apply Fin.ext
  simp [hn0] at hh
  omega

theorem re_angle_pow (c : ℂ) (k : ℕ) (θ : ℝ) :
    (c * anglePoint θ ^ k).re = ‖c‖ * Real.cos (Complex.arg c + k * θ) := by
  rw [anglePoint, ← Complex.exp_nat_mul]
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I c]
  rw [mul_assoc, ← Complex.exp_add]
  have he : (Complex.arg c : ℂ) * Complex.I + (k : ℂ) * ((θ : ℂ) * Complex.I) =
      ((Complex.arg c + k * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem phase_deriv (c : ℂ) (hc : c ≠ 0) (k : ℕ) (hk : 0 < k) (i : Fin 3) :
    deriv (fun θ => ‖c‖ * Real.cos (Complex.arg c + k * θ)) (phase c k i) ≠ 0 := by
  let t := phase c k i
  have hlin : HasDerivAt (fun θ : ℝ => Complex.arg c + (k : ℝ) * θ) (k : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).const_add (Complex.arg c)
  have he := (hlin.cos.const_mul ‖c‖).deriv
  change deriv (fun θ => ‖c‖ * Real.cos (Complex.arg c + k * θ)) t ≠ 0
  rw [he, show Complex.arg c + k * t = _ from phase_identity c k hk i, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  exact mul_ne_zero hcn (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero)) hkn)


theorem flat_eta (v : Vec) : flat (v 0) (v 1) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

theorem low_cut {p : Poly} (h0 : value p = 0) (hd : ∀ i, value (pderiv i p) = 0) :
    homogeneousComponent 0 (cut p) = 0 ∧ homogeneousComponent 1 (cut p) = 0 := by
  have he (q : Poly) : (cut q).eval 0 = value q := by
    have hf : flat 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
    rw [← hf]
    rw [cut_eval]
    have hflat : flat 0 0 1 = e := by
      funext i
      fin_cases i <;> simp [flat, e, unit]
    rw [hflat, value]
  have h00 : homogeneousComponent 0 (cut p) = 0 := by
    rw [homogeneousComponent_zero, ← constantCoeff_eq, ← eval_zero, he, h0, map_zero]
  refine ⟨h00, ?_⟩
  have he' (i : Fin 3) : pderiv i (homogeneousComponent 1 (cut p)) = 0 := by
    have h := component_deriv (cut p) 0 i
    rw [pderiv_cut] at h
    by_cases hi : i = 2
    · rw [if_pos hi, map_zero] at h
      exact h.symm
    · rw [if_neg hi, homogeneousComponent_zero, ← constantCoeff_eq, ← eval_zero, he, hd, map_zero] at h
      exact h.symm
  have hh := (homogeneousComponent_isHomogeneous (n := 1) (φ := cut p)).sum_X_mul_pderiv
  simpa [he'] using hh.symm

noncomputable def gamma (t θ : ℝ) : Vec := e + t • angleVec θ

theorem gamma_apply_two (t θ : ℝ) : gamma t θ 2 = 1 := by simp [gamma, e, unit, angleVec, flat]

theorem gamma_zero (θ : ℝ) : gamma 0 θ = e := by simp [gamma]

theorem gamma_eq_flat (t θ : ℝ) : gamma t θ = flat (t * Real.cos θ) (t * Real.sin θ) 1 := by
  ext i
  fin_cases i <;> norm_num [gamma, e, unit, Pi.single_apply, angleVec, flat, Fin.ext_iff]

noncomputable def coord (v : Vec) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

theorem gamma_coord (t θ : ℝ) : coord (gamma t θ) = (t : ℂ) * anglePoint θ := by
  rw [gamma_eq_flat, anglePoint_coord, coord]
  simp [flat, Complex.ofReal_mul]
  ring

theorem gamma_ne (t θ : ℝ) (ht : 0 < t) : gamma t θ ≠ e := by
  intro h
  have hr := congrArg coord h
  rw [gamma_coord] at hr
  have h0 : coord e = 0 := by norm_num [coord, e, unit, Pi.single_apply, Fin.ext_iff]
  rw [h0] at hr
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact mul_ne_zero ht' (Complex.exp_ne_zero _) hr

theorem gamma_separate {t u θ φ : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : anglePoint θ ≠ anglePoint φ) : gamma t θ ≠ gamma u φ := by
  intro he
  have hh := congrArg coord he
  rw [gamma_coord, gamma_coord] at hh
  have hn := congrArg norm hh
  simp [norm_mul, anglePoint_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hu] at hn
  rw [← hn] at hh
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact h (mul_left_cancel₀ ht' hh)

theorem local_nodal_family {p : Poly} {m : ℕ} (hm : p.IsHomogeneous m)
    (hl : polynomialLaplacian p = 0) (h0 : value p = 0)
    (hd : ∀ i, value (pderiv i p) = 0) :
    ∃ g : Fin 3 → ℝ → ℝ,
      (∀ i, ContDiffAt ℝ 1 (g i) 0) ∧
      Function.Injective (fun i => anglePoint (g i 0)) ∧
      ∀ᶠ t in 𝓝 0, ∀ i, p.eval (gamma t (g i t)) = 0 := by
  classical
  by_cases hcut : cut p = 0
  · refine ⟨fun i _ => phase 1 2 i, fun i => contDiffAt_const, phase_distinct 1 2 (by decide), ?_⟩
    filter_upwards with t i
    rw [gamma_eq_flat, ← cut_eval p _ _ 0, hcut, map_zero]
  let q := cut p
  let T := Finset.range (q.totalDegree + 1)
  let Hc (j : ℕ) := homogeneousComponent j q
  have hsum : ∑ j ∈ T, Hc j = q := sum_homogeneousComponent q
  have hex : ∃ j, Hc j ≠ 0 := by
    by_contra! h
    simp [h] at hsum
    exact hcut hsum.symm
  let k := Nat.find hex
  have hkN : Hc k ≠ 0 := Nat.find_spec hex
  have hkMin : ∀ j < k, Hc j = 0 := by
    intro j hj
    exact Classical.not_not.mp (Nat.find_min hex hj)
  have hkT : k ∈ T := by
    by_contra h
    have hh : ¬k < q.totalDegree + 1 := by simpa [T] using h
    exact hkN (homogeneousComponent_eq_zero k q (by omega))
  have hk2 : 2 ≤ k := by
    have hlow := low_cut h0 hd
    by_contra! h
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with h | h
    · exact hkN (by simpa [Hc, h, q] using hlow.1)
    · exact hkN (by simpa [Hc, h, q] using hlow.2)
  have hkpos : 0 < k := by omega
  have hkL : polynomialLaplacian (Hc k) = 0 :=
    leading_component_harmonic hm hl hk2 hkMin
  have hz : pderiv 2 q = 0 := by simp [q, pderiv_cut]
  have hkz : pderiv 2 (Hc k) = 0 := by
    have hz' := congrArg (homogeneousComponent (k-1)) hz
    rw [component_deriv, show k - 1 + 1 = k by omega, map_zero] at hz'
    exact hz'
  obtain ⟨c, hc⟩ := planar_harmonic_form hkpos (homogeneousComponent_isHomogeneous k q) hkz hkL
  have hc0 : c ≠ 0 := by
    intro h
    apply hkN
    apply MvPolynomial.funext
    intro v
    rw [← flat_eta v, hc, h]
    simp
  let F : ℝ × ℝ → ℝ := fun u => ∑ j ∈ T, u.1^(j-k) * (Hc j).eval (angleVec u.2)
  have hFs : ContDiff ℝ 1 F := by
    apply ContDiff.sum
    intro j _
    exact (contDiff_fst.pow _).mul ((contDiff_eval _).comp (contDiff_angleVec.comp contDiff_snd))
  have hF0 (θ : ℝ) : F (0,θ) = ‖c‖ * Real.cos (Complex.arg c + k * θ) := by
    have he : F (0,θ) = (Hc k).eval (angleVec θ) := by
      unfold F
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hl | hg
        · simp [hkMin j hl]
        · simp [zero_pow (Nat.sub_ne_zero_of_lt hg)]
      · exact fun h => (h hkT).elim
    rw [he, angleVec, hc, ← anglePoint_coord, re_angle_pow]
  have hroot (i : Fin 3) : F (0,phase c k i) = 0 := by
    rw [hF0, phase_identity c k hkpos i, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]
  have hD (i : Fin 3) : deriv (fun t => F (0,t)) (phase c k i) ≠ 0 := by
    rw [show (fun t => F (0,t)) = _ from funext hF0]
    exact phase_deriv c hc0 k hkpos i
  choose g hg0 hgs hgF using fun i => implicit_branch hFs.contDiffAt (hroot i) (hD i)
  refine ⟨g, hgs, ?_, ?_⟩
  · simpa only [hg0] using phase_distinct c k hk2
  · have hall := Filter.eventually_all.mpr hgF
    filter_upwards [hall] with t ht i
    have hscale : t • angleVec (g i t) = flat (t * Real.cos (g i t)) (t * Real.sin (g i t)) 0 := by
      ext j
      fin_cases j <;> simp [angleVec, flat]
    rw [gamma_eq_flat, ← cut_eval p _ _ 0, ← hscale]
    change q.eval (t • angleVec (g i t)) = 0
    have hsumEval := congrArg (eval (t • angleVec (g i t))) hsum
    simp only [map_sum, Hc, eval_scale (homogeneousComponent_isHomogeneous _ _)] at hsumEval
    rw [← hsumEval]
    have he : ∑ j ∈ T, t^j * (Hc j).eval (angleVec (g i t)) = t^k * F (t, g i t) := by
      simp only [F, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j < k
      · simp [hkMin j h]
      · rw [← mul_assoc, ← pow_add, show k + (j-k) = j by omega]
    rw [he, ht i, mul_zero]


theorem no_inj_nodal {p : Poly} {m : ℕ} (hm : p.IsHomogeneous m)
    (hl : polynomialLaplacian p = 0) (h0 : value p = 0)
    (hd : ∀ i, value (pderiv i p) = 0) (U : Set Vec) (hU : U ∈ 𝓝 e)
    (f : Vec → ℝ) (hf : ContinuousOn f U)
    (hinj : Set.InjOn f {v : Vec | v ∈ U ∧ v 2 = 1 ∧ p.eval v = 0}) : False := by
  obtain ⟨g, hg, hgi, hzero⟩ := local_nodal_family hm hl h0 hd
  let c (i : Fin 3) (r : ℝ) := gamma r (g i r)
  have hc0 (i : Fin 3) : c i 0 = e := gamma_zero _
  have angleC : Continuous anglePoint := by
    rw [show anglePoint = fun θ : ℝ => (Real.cos θ : ℂ) + Real.sin θ * Complex.I
        from funext anglePoint_coord]
    fun_prop
  let a (i : Fin 3) := anglePoint (g i 0)
  let δ := min (dist (a 0) (a 1)) (min (dist (a 0) (a 2)) (dist (a 1) (a 2))) / 3
  have hdist (i j : Fin 3) (hij : i ≠ j) : 0 < dist (a i) (a j) :=
    dist_pos.mpr (hgi.ne hij)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (lt_min (hdist 0 1 (by decide))
      (lt_min (hdist 0 2 (by decide)) (hdist 1 2 (by decide)))) (by norm_num)
  have hδdist (i j : Fin 3) (hij : i ≠ j) : 3 * δ ≤ dist (a i) (a j) := by
    have he : 3 * δ = min (dist (a 0) (a 1)) (min (dist (a 0) (a 2)) (dist (a 1) (a 2))) := by
      dsimp [δ]
      ring
    rw [he]
    fin_cases i <;> fin_cases j
    all_goals first | (exfalso; exact hij rfl) | skip
    all_goals
      first
      | exact min_le_left _ _
      | exact (min_le_right _ _).trans (min_le_left _ _)
      | exact (min_le_right _ _).trans (min_le_right _ _)
      | exact (min_le_left _ _).trans_eq (dist_comm (a 0) (a 1))
      | exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (dist_comm (a 0) (a 2))
      | exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (dist_comm (a 1) (a 2))
  have hclose (i : Fin 3) : ∀ᶠ t in 𝓝 0, dist (anglePoint (g i t)) (a i) < δ := by
    have hc' := angleC.continuousAt.comp (hg i).continuousAt
    exact hc'.eventually (Metric.ball_mem_nhds _ hδ)
  have hcont (i : Fin 3) : ∀ᶠ t in 𝓝 0, ContinuousAt (c i) t := by
    filter_upwards [(hg i).eventually (by norm_num)] with t ht
    exact continuousAt_const.add (continuousAt_id.smul ((contDiff_angleVec (n := 1)).continuous.continuousAt.comp ht.continuousAt))
  have hwithin (i : Fin 3) : ∀ᶠ t in 𝓝 0, c i t ∈ U := by
    have hi : ContinuousAt (c i) 0 :=
      continuousAt_const.add (continuousAt_id.smul ((contDiff_angleVec (n := 1)).continuous.continuousAt.comp (hg i).continuousAt))
    apply hi.preimage_mem_nhds
    rwa [hc0]
  have all : ∀ᶠ t in 𝓝 0, ∀ i, p.eval (c i t) = 0 ∧ c i t ∈ U ∧
      ContinuousAt (c i) t ∧ dist (anglePoint (g i t)) (a i) < δ := by
    filter_upwards [hzero, Filter.eventually_all.mpr hwithin, Filter.eventually_all.mpr hcont,
      Filter.eventually_all.mpr hclose] with t hz hu hc hd i
    exact ⟨hz i, hu i, hc i, hd i⟩
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp all
  have hdata (t : ℝ) (ht : t ∈ Icc 0 (ε/2)) (i : Fin 3) :
      p.eval (c i t) = 0 ∧ c i t ∈ U ∧ ContinuousAt (c i) t ∧
        dist (anglePoint (g i t)) (a i) < δ := by
    apply hε'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  apply no_three_arms (hf.mono (fun _ hv => hv.1)) hinj (by positivity : 0 < ε/2) c e _ _ hc0 _ _
  · intro i t ht
    exact (hdata t ht i).2.2.1.continuousWithinAt
  · intro i t ht
    have hh := hdata t ht i
    exact ⟨hh.2.1, gamma_apply_two _ _, hh.1⟩
  · intro i t ht
    exact gamma_ne _ _ ht.1
  · intro i j hij t u ht hu
    apply gamma_separate ht.1 hu.1
    intro hh
    have hi := (hdata t ⟨ht.1.le, ht.2⟩ i).2.2.2
    have hj := (hdata u ⟨hu.1.le, hu.2⟩ j).2.2.2
    rw [hh] at hi
    have hd := dist_triangle (a i) (anglePoint (g j u)) (a j)
    rw [dist_comm (anglePoint (g j u)) (a i)] at hi
    linarith [hδdist i j hij]

theorem singular_not_injective (r : Fin 3 → Poly) {m : ℕ} (hm : 0 < m)
    (hdegree : ∀ i, (r i).IsHomogeneous m) (hlap : ∀ i, polynomialLaplacian (r i) = 0)
    (hsing : (jac r e).det = 0) (hinj : Function.Injective (ev r)) : False := by
  classical
  obtain ⟨a, ha, han⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (jac r e).transpose.det = 0 by simpa using hsing)
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun _ j => a j)
  let s := combine A r 0
  have hsH : s.IsHomogeneous m := combine_hom A r hdegree 0
  have hsL : polynomialLaplacian s = 0 := lap_combine A r hlap 0
  have hsD (j : Fin 3) : value (pderiv j s) = 0 := by
    have hh := congrFun han j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, jac,
      Matrix.of_apply] at hh
    simpa [s, combine, A, value, pderiv_mul, mul_comm] using hh
  have hs0 : value s = 0 := by
    have hh := eval_deriv_z_at_e hsH
    rw [hsD] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast hm.ne')
  have hsEval (v : Vec) : s.eval v = ∑ j, a j * ev r v j := by simp [s, combine, A, ev]
  have hr0 : ev r 0 = 0 := by simpa [zero_pow hm.ne'] using ev_scale r hdegree 0 e
  have hre : ev r e ≠ 0 := by
    rw [← hr0]
    apply hinj.ne
    intro he
    have hh := congrFun he 2
    norm_num [e, unit] at hh
  obtain ⟨i, hi⟩ : ∃ i, ev r e i ≠ 0 := by
    by_contra! h
    exact hre (funext h)
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ a j ≠ 0 := by
    by_contra! h
    have hh := hs0
    change s.eval e = 0 at hh
    rw [hsEval, Finset.sum_eq_single i (fun j _ hji => by rw [h j hji, zero_mul])
      (fun hi => (hi (Finset.mem_univ _)).elim)] at hh
    have hz := (mul_eq_zero.mp hh).resolve_right hi
    apply ha
    ext j
    by_cases hji : j = i
    · simpa [hji] using hz
    · exact h j hji
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide +revert
  have hijk (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
    exact (by decide : ∀ i j k l : Fin 3, j ≠ i → k ≠ i → k ≠ j → l = i ∨ l = j ∨ l = k)
      i j k l hji hki hkj
  let b := ev r e i
  let U := {v : Vec | 0 < b * ev r v i}
  have heU : e ∈ U := mul_self_pos.mpr hi
  have hU : U ∈ 𝓝 e := by
    have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.mul (eval_cont (r i)))
    exact hUo.mem_nhds heU
  have hden (v : Vec) (hv : v ∈ U) : ev r v i ≠ 0 := by
    have hh : 0 < b * ev r v i := hv
    exact right_ne_zero_of_mul hh.ne'
  let f (v : Vec) := ev r v k / ev r v i
  have hf : ContinuousOn f U :=
    (eval_cont (r k)).continuousOn.div (eval_cont (r i)).continuousOn hden
  apply no_inj_nodal hsH hsL hs0 hsD U hU f hf
  rintro v ⟨hvU, hv2, hvS⟩ w ⟨hwU, hw2, hwS⟩ hrat
  let ratio := ev r v i / ev r w i
  have hratio : 0 < ratio := by
    have hv : 0 < b * ev r v i := hvU
    have hw : 0 < b * ev r w i := hwU
    have hh := div_pos hv hw
    rwa [mul_div_mul_left _ _ hi] at hh
  have hι : ev r v i = ratio * ev r w i := by
    dsimp [ratio]
    field_simp [hden w hwU]
  have hκ : ev r v k = ratio * ev r w k := by
    change ev r v k / ev r v i = ev r w k / ev r w i at hrat
    dsimp [ratio]
    field_simp [hden v hvU, hden w hwU] at hrat ⊢
    nlinarith
  have hd : ∑ l, a l * (ev r v l - ratio * ev r w l) = 0 := by
    rw [hsEval] at hvS hwS
    simp_rw [mul_sub, mul_left_comm (a _) ratio, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hvS, hwS, mul_zero, sub_zero]
  have hother (l : Fin 3) (hl : l ≠ j) : ev r v l = ratio * ev r w l := by
    rcases hijk l with rfl | rfl | rfl
    · exact hι
    · exact (hl rfl).elim
    · exact hκ
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [hother l hl, sub_self, mul_zero])
    (fun hj => (hj (Finset.mem_univ _)).elim)] at hd
  have hcoord := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hj)
  have hprop : ev r v = ratio • ev r w := by
    ext l
    by_cases hl : l = j
    · simpa [hl] using hcoord
    · exact hother l hl
  let d := ratio ^ ((m : ℝ)⁻¹)
  have hdp : d ^ m = ratio := by
    have hmn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    dsimp [d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio.le, inv_mul_cancel₀ hmn, Real.rpow_one]
  have hscale : v = d • w := hinj (by rwa [ev_scale r hdegree, hdp])
  have hd1 := congrFun hscale 2
  change v 2 = d * w 2 at hd1
  rw [hv2, hw2, mul_one] at hd1
  rwa [← hd1, one_smul] at hscale


theorem harmonic_not_injective (p : Fin 3 → Poly) {m : ℕ} (hm : 1 < m)
    (hdegree : ∀ i, (p i).IsHomogeneous m) (hlap : ∀ i, polynomialLaplacian (p i) = 0)
    (hinj : Function.Injective (ev p)) : False := by
  obtain ⟨x, hx, hxJ⟩ := exists_J_zero p hm hdegree hlap
  obtain ⟨A, hA, hAe, _⟩ := equiv_at_e x hx
  let r (i : Fin 3) := pull A (p i)
  have hAdet : A.det ≠ 0 := by
    have hd := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hAi : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAdet))
  have hrinj : Function.Injective (ev r) := by
    intro v w hvw
    apply hAi
    apply hinj
    ext i
    simpa [ev, r, eval_pull] using congrFun hvw i
  have hsing : (jac r e).det = 0 := by
    change (jac (fun i => pull A (p i)) e).det = 0
    rw [jac_pull, hAe, Matrix.det_mul, ← J_eq_det, hxJ, zero_mul]
  exact singular_not_injective r (by omega) (fun i => homogeneous_pull A (hdegree i))
    (fun i => by simp [r, lap_pull A _ hA, hlap]) hsing hrinj

end OMA.X_mo_195491

open OMA.S_mo_195491 OMA.X_mo_195491

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195491.main) := by
  rintro ⟨m, p, hm, _, _, hp, hinj⟩
  have hdeg : ∀ i, (p i).IsHomogeneous m := fun i => (hp i).1
  exact harmonic_not_injective p (by omega) hdeg (fun i => (hp i).2) (injective_ev p hdeg hinj)
