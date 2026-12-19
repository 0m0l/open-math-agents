import OMAStatements.S_mo_412112
import Mathlib

/-! First and second spectral moments by invariance and the projection identities. Credit: @seionwon. -/
open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_412112
noncomputable section
namespace OMA.P_mo_412112

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem integ (f : C(Ω,ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private def mean : C(Ω,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ ω, f ω ∂μ
  map_add' f g := integral_add (integ μ f) (integ μ g)
  map_smul' t f := integral_smul t f

private theorem mean_one : mean μ 1 = 1 := by
  change (∫ _, (1:ℝ) ∂μ) = 1
  simp

private theorem trace_proj {m n} (F : FMat Ω m n) (h : Isotropic F μ) :
    (projection F).trace = (n:ℝ) • (1:C(Ω,ℝ)) := by
  rw [projection, trace_mul_comm, h.orthonormal, trace_one, Fintype.card_fin]
  ext ω
  simp

private theorem sym_proj {m n} (F : FMat Ω m n) (i j : Fin m) :
    projection F j i = projection F i j := by
  have h : (projection F).transpose = projection F := by simp [projection, transpose_mul]
  exact congrArg (fun (M : FMat Ω m m) => M i j) h

private theorem row_squares {m n} (F : FMat Ω m n) (h : Isotropic F μ) (i : Fin m) :
    ∑ j, (projection F i j)^2 = projection F i i := by
  have hi : projection F * projection F = projection F := by
    dsimp [projection]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.transpose F, h.orthonormal, Matrix.one_mul]
  calc
    _ = (projection F * projection F) i i := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [sym_proj F i j, pow_two]
    _ = _ := congrArg (fun (M : FMat Ω m m) => M i i) hi

private theorem split_sum {m : ℕ} (i : Fin m) (a b : ℝ) :
    (∑ j : Fin m, if i=j then a else b) = a+(m-1:ℝ)*b := by
  calc
    _ = ∑ j : Fin m, ((if i=j then a-b else 0) + b) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]; ring

private theorem invariant_moments {m n} (F : FMat Ω m n) (h : Isotropic F μ) (hm : 2 ≤ m) :
    ∃ u a d : ℝ, (m:ℝ)*u = n ∧
      (m:ℝ)*(m-1:ℝ)*(m+2:ℝ)*d = (n:ℝ)*(m-n:ℝ) ∧
      a+(m-1:ℝ)*d=u ∧
      (∀ i, mean μ (projection F i i) = u) ∧
      (∀ i j, mean μ ((projection F i j)^2) = if i=j then a else d) := by
  classical
  let k : Fin m := ⟨0,by omega⟩
  let l : Fin m := ⟨1,by omega⟩
  have hkl : k≠l := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  let P := projection F
  let u := mean μ (P k k)
  let a := mean μ (P k k ^ 2)
  let b := mean μ (P k k * P l l)
  let d := mean μ (P k l ^ 2)
  have partner (i : Fin m) : ∃ j, i ≠ j := by
    by_cases hi : i=k
    · exact ⟨l,hi ▸ hkl⟩
    · exact ⟨k,hi⟩
  have hu (i : Fin m) : mean μ (P i i) = u := by
    obtain ⟨j,hij⟩ := partner i
    exact ((h.exchange i j k l hij hkl).comp (u:=fun t : ℝ×ℝ×ℝ => t.1) (by fun_prop)).integral_eq
  have ha (i : Fin m) : mean μ ((P i i)^2) = a := by
    obtain ⟨j,hij⟩ := partner i
    exact ((h.exchange i j k l hij hkl).comp (u:=fun t : ℝ×ℝ×ℝ => t.1^2) (by fun_prop)).integral_eq
  have hb (i j : Fin m) (hij : i≠j) : mean μ (P i i*P j j) = b :=
    ((h.exchange i j k l hij hkl).comp (u:=fun t : ℝ×ℝ×ℝ => t.1*t.2.1) (by fun_prop)).integral_eq
  have hd (i j : Fin m) : mean μ ((P i j)^2) = if i=j then a else d := by
    by_cases hij : i=j
    · subst j; simpa using ha i
    · rw [if_neg hij]
      exact ((h.exchange i j k l hij hkl).comp (u:=fun t : ℝ×ℝ×ℝ => t.2.2^2) (by fun_prop)).integral_eq
  have htrace : (m:ℝ)*u = n := by
    have H := congrArg (mean μ) (trace_proj μ F h)
    change mean μ (∑ i, P i i) = mean μ ((n:ℝ) • (1:C(Ω,ℝ))) at H
    simpa [hu,mean_one,nsmul_eq_mul,smul_eq_mul] using H
  have hrow : a+(m-1:ℝ)*d=u := by
    have H := congrArg (mean μ) (row_squares μ F h k)
    change mean μ (∑ j, P k j ^ 2) = mean μ (P k k) at H
    simpa only [map_sum,hd,split_sum,hu] using H
  have hprod : a+(m-1:ℝ)*b = (n:ℝ)*u := by
    have t : ∑ j, P k k * P j j = (n:ℝ) • P k k := by
      rw [← Finset.mul_sum]
      change P k k * (projection F).trace = _
      rw [trace_proj μ F h, mul_smul_comm, mul_one]
    have pair (j : Fin m) : mean μ (P k k * P j j) = if k=j then a else b := by
      by_cases he : k=j
      · subst j; simpa [← pow_two] using ha k
      · simpa [he] using hb k j he
    have H := congrArg (mean μ) t
    simpa only [map_sum,pair,split_sum,map_smul,smul_eq_mul,hu] using H
  have rot (s : ℝ) (hs : s ∈ ({-2,2}:Set ℝ)) : mean μ ((rotated P k l s)^2) = a := by
    simpa [mean,a,P,Function.comp_def] using
      ((h.rotation k l hkl s hs).comp (u:=fun z : ℝ => z^2) (by fun_prop)).integral_eq
  have rp := rot 2 (by simp)
  have rm := rot (-2) (by simp)
  have cross : rotated P k l 2 ^2 + rotated P k l (-2)^2 =
      (1/2:ℝ) • (P k k^2 + P l l^2 + (2:ℝ) • (P k k * P l l) + (4:ℝ) • (P k l^2)) := by
    ext ω
    simp [rotated]
    <;> ring
  have eqcross := congrArg (mean μ) cross
  simp only [map_add,map_smul,smul_eq_mul,rp,rm,ha,hb k l hkl,hd,if_neg hkl] at eqcross
  have hrot : a=b+2*d := by linarith
  have he : (m-1:ℝ)*(m+2:ℝ)*d = (m-n:ℝ)*u := by
    linear_combination (m:ℝ)*hrow - hprod - (m-1:ℝ)*hrot
  refine ⟨u,a,d,htrace,?_,hrow,hu,hd⟩
  linear_combination (m:ℝ)*he + (m-n:ℝ)*htrace

private theorem diagonal_sum {m : ℕ} (w : Fin m → ℝ) (a d : ℝ) :
    (∑ i, ∑ j, w i*w j*(if i=j then a else d)) =
      d*(∑ i, w i)^2 + (a-d)*(∑ i, w i^2) := by
  classical
  have row (i : Fin m) : (∑ j, w i*w j*(if i=j then a else d)) =
      (w i * (d*(∑ j, w j))) + (a-d)*w i^2 := by
    calc
      _ = ∑ j, (w i*d*w j + (if i=j then (a-d)*w i^2 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i=j
        · subst j; simp; ring
        · simp [hij]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private theorem first_trace {m n} (F : FMat Ω m n) (w : Fin m → ℝ) :
    (compressed F w).trace = ((m:ℝ)/n) • (∑ i, w i • projection F i i) := by
  rw [compressed,trace_smul,trace_mul_comm,Matrix.mul_assoc]
  congr 1
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  rfl

private theorem second_trace {m n} (F : FMat Ω m n) (w : Fin m → ℝ) :
    ((compressed F w)^2).trace =
      ((m:ℝ)/n)^2 • (∑ i, ∑ j, (w i*w j) • (projection F i j)^2) := by
  let D := diagonal (fun i => ContinuousMap.const Ω (w i))
  let A := F.transpose
  let B := D*F
  have cyc : ((A*B)*(A*B)).trace = ((B*A)*(B*A)).trace := by
    calc
      _ = (A*(B*(A*B))).trace := by rw [Matrix.mul_assoc]
      _ = ((B*(A*B))*A).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  change ((((m:ℝ)/n) • (A*B))^2).trace = _
  rw [pow_two, Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,cyc,← pow_two]
  congr 1
  have ba : B*A = D*projection F := Matrix.mul_assoc _ _ _
  rw [ba]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [D,Matrix.diagonal_mul,sym_proj F i j]
  ext ω
  simp
  <;> ring

private theorem diagonal_weight {m : ℕ} (w : Fin m → ℝ) (e : ℝ) :
    (∑ i, ∑ j, w i*w j*(if i=j then e else 0)) = e*(∑ i, w i^2) := by
  simpa using diagonal_sum w e 0

private theorem expected_deviation {m n} (F : FMat Ω m n) (w : Fin m → ℝ)
    (u : ℝ) (hu : ∀ i, mean μ (projection F i i) = u) :
    mean μ (deviation F w) = mean μ (((compressed F w)^2).trace) +
      (1-2*((m:ℝ)/n)*u)*(∑ i, w i^2) := by
  classical
  let s := (m:ℝ)/n
  let P := projection F
  have entry (i j : Fin m) :
      mean μ ((s • P i j - (if i=j then 1 else 0))^2) =
      s^2 * mean μ (P i j^2) + (if i=j then 1-2*s*u else 0) := by
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl,if_pos rfl]
      have eqn : (s • P i i - 1)^2 = s^2 • (P i i^2) + 1 - (2*s) • P i i := by
        ext ω; simp; ring
      rw [eqn,map_sub,map_add,map_smul,map_smul,mean_one,hu]
      simp only [smul_eq_mul]; ring
    · rw [if_neg hij,if_neg hij,sub_zero,add_zero]
      have eqn : (s • P i j)^2 = s^2 • (P i j^2) := by ext ω; simp; ring
      rw [eqn,map_smul,smul_eq_mul]
  unfold deviation
  rw [second_trace,map_smul]
  change (mean μ) (∑ i, ∑ j, (w i*w j) • ((s • P i j - (if i=j then 1 else 0))^2)) =
      s^2 * mean μ (∑ i, ∑ j, (w i*w j) • (P i j^2)) + (1-2*s*u)*(∑ i, w i^2)
  simp only [map_sum,map_smul,smul_eq_mul,entry]
  calc
    _ = ∑ i, ∑ j, (s^2*(w i*w j*mean μ (P i j^2)) +
        w i*w j*(if i=j then 1-2*s*u else 0)) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [diagonal_weight]

private theorem moment_arithmetic (M N u a d W V : ℝ) (hM : 1<M) (hN : 0<N)
    (hmu : M*u=N) (hd : M*(M-1)*(M+2)*d=N*(M-N)) (ha : a+(M-1)*d=u) :
    M/N*u = 1 ∧
    (M/N)^2*(d*W^2+(a-d)*V) = V + (M-N)/(N*(M-1)*(M+2))*(M*W^2+(M-2)*V) := by
  have hm : M≠0 := by linarith
  have hm1 : M-1≠0 := by linarith
  have hm2 : M+2≠0 := by linarith
  have eu : u=N/M := (eq_div_iff hm).2 (by linarith)
  have ed : d=N*(M-N)/(M*(M-1)*(M+2)) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero hm hm1) hm2)).2 (by linarith)
  have ea : a=u-(M-1)*d := by linarith
  rw [ea,ed,eu]
  constructor <;> field_simp [hN.ne',hm,hm1,hm2] <;> ring

theorem spectral_moments : type_of% @OMA.S_mo_412112.main := by
  intro Ω _ _ _ _ μ _ m n hm hn _ F h w
  classical
  obtain ⟨u,a,d,hmu,hd,ha,hu,he⟩ := invariant_moments μ F h hm
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨unit,second⟩ := moment_arithmetic m n u a d (∑ i, w i) (∑ i, w i^2) hm' hn' hmu hd ha
  have first : mean μ (compressed F w).trace = ∑ i, w i := by
    rw [first_trace,map_smul,map_sum]
    simp only [map_smul,smul_eq_mul,hu, ← Finset.sum_mul]
    calc
      (m:ℝ)/n * ((∑ i, w i)*u) = ((m:ℝ)/n*u)*(∑ i, w i) := by ring
      _ = _ := by rw [unit,one_mul]
  have power : mean μ (((compressed F w)^2).trace) = (∑ i, w i^2)+correction m n w := by
    rw [second_trace,map_smul]
    simp only [map_sum,map_smul,smul_eq_mul,he,diagonal_sum]
    exact second
  have dev : mean μ (deviation F w)=correction m n w := by
    rw [expected_deviation μ F w u hu,power]
    have hscale : 2*((m:ℝ)/n)*u=2 := by linear_combination 2*unit
    rw [hscale]; ring
  refine ⟨first,power,dev,?_⟩
  intro hw t _
  rw [← dev]
  apply mul_meas_ge_le_integral_of_nonneg _ (integ μ _) t
  apply Filter.Eventually.of_forall
  intro ω
  simp [deviation]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)

end OMA.P_mo_412112

theorem OMA.solution : type_of% @OMA.S_mo_412112.main := OMA.P_mo_412112.spectral_moments
