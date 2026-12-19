import OMAStatements.S_mo_448123

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open OMA.S_mo_448123

theorem OMA.solution : type_of% @OMA.S_mo_448123.main := by
  refine ⟨?p1, ?p2, ?p3, ?p4, ?p5, ?p6, ?p7⟩
  case p1 =>
    intro n m A x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e f i
      refine ⟨?_, by unfold localMixed; ring⟩
      have hxi := hx i
      have hs : 0 < Real.sqrt (x i) := Real.sqrt_pos.2 hxi
      have h1 : HasDerivAt (fun t : ℝ => x i + t * localField A x f i) (localField A x f i) 0 := by
        exact ((((hasDerivAt_id' (0:ℝ)).mul_const (localField A x f i)).const_add (x i))).congr_deriv
          (by ring)
      have h2 := (h1.sqrt (by simp; exact hxi.ne')).const_mul (A i e)
      have key : localMixed A e f i =
          A i e * (localField A x f i / (2 * Real.sqrt (x i + 0 * localField A x f i))) := by
        simp only [zero_mul, add_zero, localField, localMixed]
        field_simp
      rw [key]; exact h2
    · intro dt z i
      simp only [localMilstein, localMixed, driverStep, driverCov]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      have h1 : ∑ e, ∑ f, A i e * A i f / 2 * (z e * z f) = (∑ e, A i e * z e) ^ 2 / 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun f _ => by ring
      have h2 : ∑ e, A i e * A i e / 2 * dt = dt * (∑ e, A i e * A i e) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]; ring
    · intro i
      simp only [localMixed, driverCov, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro i j
      have hc : driverCov A j i = driverCov A i j := by
        simp only [driverCov]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hc, sub_mul, sub_eq_zero]
  case p2 =>
    intro x r s hx
    rw [show (Real.sqrt x + r / 2) ^ 2 = Real.sqrt x ^ 2 + Real.sqrt x * r + r ^ 2 / 4 by ring,
      Real.sq_sqrt hx]
    ring
  case p3 =>
    intro Ω _ μ n m A x Z dt hZ hZZ hm hc
    constructor
    · intro i
      rw [integral_const_mul]
      unfold driverStep
      rw [integral_finsetSum _ (fun e _ => (hZ e).const_mul _)]
      simp [integral_const_mul, hm]
    · intro i j
      have hexp : ∀ ω, (Real.sqrt (x i) * driverStep A (fun e => Z e ω) i) *
          (Real.sqrt (x j) * driverStep A (fun e => Z e ω) j) =
          (Real.sqrt (x i) * Real.sqrt (x j)) * ∑ e, ∑ f, (A i e * A j f) * (Z e ω * Z f ω) := by
        intro ω; unfold driverStep; rw [mul_mul_mul_comm, Finset.sum_mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
      simp_rw [hexp]
      rw [integral_const_mul, integral_finsetSum _
        (fun e _ => integrable_finsetSum _ (fun f _ => (hZZ e f).const_mul _))]
      have h3 : ∀ e, ∫ ω, ∑ f, A i e * A j f * (Z e ω * Z f ω) ∂μ = A i e * A j e * dt := by
        intro e
        rw [integral_finsetSum _ (fun f _ => (hZZ e f).const_mul _)]
        simp only [integral_const_mul, hc, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
      rw [Finset.sum_congr rfl (fun e _ => h3 e)]
      have h4 : ∑ e, A i e * A j e * dt = dt * driverCov A i j := by
        unfold driverCov; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h4]; ring
  case p4 =>
    intro n m tail head w x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e f i hV
      have h1 : HasDerivAt (fun t : ℝ => w e * ((x (tail e) + t * faceField tail head w x f (tail e)) +
          (x (head e) + t * faceField tail head w x f (head e))))
          (w e * (faceField tail head w x f (tail e) + faceField tail head w x f (head e))) 0 := by
        have := ((((hasDerivAt_id' (0:ℝ)).mul_const (faceField tail head w x f (tail e))).const_add
          (x (tail e))).add (((hasDerivAt_id' (0:ℝ)).mul_const
          (faceField tail head w x f (head e))).const_add (x (head e)))).const_mul (w e)
        exact this.congr_deriv (by ring)
      have hpos : w e * ((x (tail e) + 0 * faceField tail head w x f (tail e)) +
          (x (head e) + 0 * faceField tail head w x f (head e))) ≠ 0 := by
        simpa [faceVariance] using hV.ne'
      have h2 := (h1.sqrt hpos).const_mul (incidence tail head i e)
      have key : faceMixed tail head w x e f i = incidence tail head i e *
          (w e * (faceField tail head w x f (tail e) + faceField tail head w x f (head e)) /
          (2 * Real.sqrt (w e * ((x (tail e) + 0 * faceField tail head w x f (tail e)) +
          (x (head e) + 0 * faceField tail head w x f (head e)))))) := by
        simp only [zero_mul, add_zero, faceMixed, faceVariance]; ring
      rw [key]; exact h2
    · intro i
      have h0 : ∀ e, faceField tail head w x e (tail e) + faceField tail head w x e (head e) = 0 := by
        intro e; simp only [faceField, incidence]
        by_cases h : tail e = head e
        · simp [h]
        · simp only [h, Ne.symm h, if_true, if_false]; ring
      simp [faceMixed, h0]
    · intro z
      simp only [faceStep, faceField]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      simp only [incidence, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    · intro J
      simp only [faceSecondOrder, faceMixed]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      simp only [incidence, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  case p5 =>
    intro Ω _ μ n m tail head w x Z dt hV hZ hZZ hm hc
    constructor
    · intro i
      unfold faceStep
      rw [integral_finsetSum _ (fun e _ => (hZ e).const_mul _)]
      simp [integral_const_mul, hm]
    · intro i j
      have hexp : ∀ ω, faceStep tail head w x (fun e => Z e ω) i *
          faceStep tail head w x (fun e => Z e ω) j = ∑ e, ∑ f,
          (faceField tail head w x e i * faceField tail head w x f j) * (Z e ω * Z f ω) := by
        intro ω; unfold faceStep; rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
      simp_rw [hexp]
      rw [integral_finsetSum _
        (fun e _ => integrable_finsetSum _ (fun f _ => (hZZ e f).const_mul _))]
      have h3 : ∀ e, ∫ ω, ∑ f, faceField tail head w x e i * faceField tail head w x f j *
          (Z e ω * Z f ω) ∂μ = faceField tail head w x e i * faceField tail head w x e j * dt := by
        intro e
        rw [integral_finsetSum _ (fun f _ => (hZZ e f).const_mul _)]
        simp only [integral_const_mul, hc, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
      rw [Finset.sum_congr rfl (fun e _ => h3 e), faceCov, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [faceField]
      linear_combination (incidence tail head i e * incidence tail head j e * dt) *
        Real.mul_self_sqrt (hV e)
  case p6 =>
    norm_num [faceMixed, faceField, faceVariance, incidence, Fin.ext_iff]
  case p7 =>
    intro u v drift hu hv dt hdt
    have hc : 0 < Real.sqrt (u + v) := Real.sqrt_pos.2 (by linarith)
    have hstep : ∀ z : ℝ, faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
        (![u, v] : State 2) (fun _ => z) 0 = -(Real.sqrt (u + v) * z) := by
      intro z
      simp [faceStep, faceField, faceVariance, incidence]
    have hset : Set.Ioi ((u + drift) / Real.sqrt (u + v)) ⊆ {z | u + drift +
        faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
          (![u, v] : State 2) (fun _ => z) 0 < 0} := by
      intro z hz
      have hz' : u + drift < z * Real.sqrt (u + v) := (div_lt_iff₀ hc).1 hz
      rw [Set.mem_ofPred_eq, hstep]; linarith
    have hvol : volume {z | u + drift +
        faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
          (![u, v] : State 2) (fun _ => z) 0 < 0} ≠ 0 := by
      intro h0
      have := measure_mono_null hset h0
      simp at this
    exact pos_iff_ne_zero.2 (fun h => hvol (gaussianReal_absolutelyContinuous' 0 hdt h))
