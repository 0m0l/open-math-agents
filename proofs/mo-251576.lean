import OMAStatements.S_mo_251576

namespace OMA.S_mo_251576
open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace
noncomputable section

private theorem frame_aux {d : ℕ} (hd : 0<d) :
    let s := (Real.sqrt ((d:ℝ)+1))⁻¹
    let w := (1-s)/d
    (d:ℝ)*w=1-s ∧ s*s=((d:ℝ)+1)⁻¹ ∧ 2*w-(d:ℝ)*w*w=s*s := by
  dsimp only
  have h : (0:ℝ)<d := by exact_mod_cast hd
  have hr : 0 < Real.sqrt ((d:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ (d:ℝ)+1 by positivity)
  constructor
  · field_simp
  constructor
  · rw [← mul_inv, ← sq, hs]
  · field_simp
    nlinarith [hs]

private theorem frame_center {d : ℕ} (hd : 0<d) (a : Fin d) : ∑ i, frame d i a = 0 := by
  obtain ⟨h,_,_⟩ := frame_aux hd
  rw [Fintype.sum_option]
  simp [frame, sum_sub_distrib]
  linarith

private theorem gram {d : ℕ} (hd : 0<d) (a b : Fin d) :
    ∑ i, frame d i a * frame d i b = if a=b then 1 else 0 := by
  obtain ⟨_,_,hw⟩ := frame_aux hd
  let s := (Real.sqrt ((d:ℝ)+1))⁻¹
  let w := (1-s)/d
  change 2*w-(d:ℝ)*w*w=s*s at hw
  rw [Fintype.sum_option]
  change (-s)*(-s) + (∑ i : Fin d,
      ((if i=a then 1 else 0)-w)*((if i=b then 1 else 0)-w)) = _
  simp_rw [sub_mul, mul_sub, sum_sub_distrib]
  by_cases h : a=b
  · subst b
    simp [ite_mul, mul_ite]
    nlinarith
  · simp [ite_mul, mul_ite, h, Ne.symm h]
    nlinarith

private theorem frame_orth {d : ℕ} (hd : 0<d) : (frame d).transpose * frame d = 1 := by
  ext a b
  simpa [Matrix.mul_apply, Matrix.one_apply] using gram hd a b

private theorem frame_proj {d : ℕ} (hd : 0<d) : frame d * (frame d).transpose = 1-meanMat d := by
  obtain ⟨hw,hs,he⟩ := frame_aux hd
  let s := (Real.sqrt ((d:ℝ)+1))⁻¹
  let w := (1-s)/d
  change (d:ℝ)*w=1-s at hw
  change s*s=((d:ℝ)+1)⁻¹ at hs
  change 2*w-(d:ℝ)*w*w=s*s at he
  have hk : ((d:ℝ)+1)*((d:ℝ)+1)⁻¹=1 := mul_inv_cancel₀ (by positivity)
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, meanMat]
  cases i with
  | none =>
    cases j with
    | none =>
      change (∑ a : Fin d, (-s)*(-s))=1-_
      simp
      nlinarith [hs, hk, congrArg (fun x : ℝ => (d:ℝ)*x) hs]
    | some j =>
      change (∑ a : Fin d, (-s)*((if j=a then 1 else 0)-w))=0-_
      simp [mul_sub, mul_ite, sum_add_distrib]
      nlinarith [congrArg (fun x : ℝ => s*x) hw]
  | some i =>
    cases j with
    | none =>
      change (∑ a : Fin d, ((if i=a then 1 else 0)-w)*(-s))=0-_
      simp [sub_mul, ite_mul, sum_sub_distrib]
      nlinarith [congrArg (fun x : ℝ => s*x) hw]
    | some j =>
      change (∑ a : Fin d, ((if i=a then 1 else 0)-w)*((if j=a then 1 else 0)-w))=_
      simp_rw [sub_mul, mul_sub, sum_sub_distrib]
      simp [ite_mul, mul_ite]
      split <;> nlinarith
end
end OMA.S_mo_251576

namespace OMA.S_mo_251576
open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace
noncomputable section

private theorem perm_mean {d : ℕ} (π : Perm d) :
    permMat π * meanMat d = meanMat d ∧ meanMat d * permMat π = meanMat d := by
  constructor
  · ext i j
    simp [Matrix.mul_apply, permMat, meanMat, ite_mul]
  · ext i j
    simp [Matrix.mul_apply, permMat, meanMat, mul_ite, ← Equiv.eq_symm_apply]

private theorem mean_sq (d : ℕ) : meanMat d * meanMat d = meanMat d := by
  ext i j
  change (∑ _ : I d, ((d:ℝ)+1)⁻¹*((d:ℝ)+1)⁻¹)=_
  simp [meanMat, ← mul_assoc, mul_inv_cancel₀ (show (d:ℝ)+1≠0 by positivity)]

private theorem entry_matrix {d : ℕ} (π : Perm d) :
    (frame d).transpose * (permMat π * frame d) = (fun a b => entry π a b) := by
  ext a b
  simp [Matrix.mul_apply, permMat, ite_mul, entry]

private theorem compress_sum {d m : ℕ} (p : Fin m → Perm d) :
    (frame d).transpose * ((∑ j, permMat (p j)) * frame d) = compressed p := by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  ext a b
  rw [Matrix.sum_apply]
  simp only [entry_matrix, compressed]

private theorem reconstruct {d : ℕ} (hd : 0<d) {m : ℕ} (p : Fin m → Perm d) :
    frame d * (compressed p * (frame d).transpose) = (∑ j, permMat (p j)) - (m:ℝ) • meanMat d := by
  let U := frame d
  let A := ∑ j, permMat (p j)
  let J := meanMat d
  have hJ₁ : A*J = (m:ℝ) • J := by
    dsimp [A,J]
    rw [Matrix.sum_mul]
    simp only [(perm_mean _).1, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hJ₂ : J*A = (m:ℝ) • J := by
    dsimp [A,J]
    rw [Matrix.mul_sum]
    simp only [(perm_mean _).2, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hfull : U * (compressed p * U.transpose) = A-(m:ℝ) • J := by
    rw [← compress_sum]
    change U*(U.transpose*(A*U)*U.transpose)=_
    calc _ = (U*U.transpose)*A*(U*U.transpose) := by simp only [Matrix.mul_assoc]
         _ = _ := by
           rw [show U*U.transpose=1-J from frame_proj hd, sub_mul, mul_sub, one_mul, mul_one,
             sub_mul, hJ₂, hJ₁, smul_mul_assoc, mean_sq]
           abel
  exact hfull

private theorem char_split {d : ℕ} (hd : 0<d) {m : ℕ} (p : Fin m → Perm d) :
    ((∑ j, permMat (p j)) - (m:ℝ) • meanMat d).charpoly = X*(compressed p).charpoly := by
  rw [← reconstruct hd p, Matrix.charpoly_mul_comm_of_le]
  · simp [Matrix.mul_assoc, frame_orth hd]
  · simp

private theorem literal_row {d m : ℕ} (p : Fin m → Perm d) (i : I d) :
    ∑ j, ((∑ t, permMat (p t))-meanMat d) i j = (m:ℝ)-1 := by
  simp only [Matrix.sub_apply, Matrix.sum_apply, sum_sub_distrib]
  rw [sum_comm]
  simp [permMat, meanMat, mul_inv_cancel₀ (show (d:ℝ)+1≠0 by positivity)]
end
end OMA.S_mo_251576

namespace OMA.S_mo_251576
open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace
noncomputable section

private abbrev avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := univ.expect f
private theorem avg_pre {d : ℕ} (τ : Perm d) (f : Perm d → ℝ) :
    avg (fun π => f (π * τ)) = avg f := by
  exact Fintype.expect_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

private theorem avg_single {d : ℕ} (v : I d → ℝ) (i : I d) :
    avg (fun π : Perm d => v (π i)) = (∑ j, v j)/((d:ℝ)+1) := by
  classical
  have same (j : I d) : avg (fun π : Perm d => v (π j)) = avg (fun π : Perm d => v (π i)) := by
    simpa [Equiv.Perm.mul_apply] using avg_pre (Equiv.swap i j) (fun π : Perm d => v (π i))
  have hh : ∑ j : I d, avg (fun π : Perm d => v (π j)) = ∑ j, v j := by
    rw [← expect_sum_comm]
    simp only [Equiv.sum_comp, Fintype.expect_const]
  simp only [same, sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hh
  apply (eq_div_iff (by positivity)).2
  linarith

private theorem pair_mean {d : ℕ} (hd : 0<d) (v q : I d → ℝ) (hq : ∑ j, q j=0) (i j : I d) :
    avg (fun π : Perm d => v (π i)*q (π j)) =
      if i=j then (∑ l, v l*q l)/((d:ℝ)+1) else -((∑ l, v l*q l)/((d:ℝ)+1))/d := by
  classical
  let D := (∑ l, v l*q l)/((d:ℝ)+1)
  let f := fun (j : I d) => avg (fun π : Perm d => v (π i)*q (π j))
  have diag : f i = D := avg_single (fun l => v l*q l) i
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    exact diag
  rw [if_neg hij]
  change f j = -D/d
  have same (l : I d) (hl : l≠i) : f l=f j := by
    have hfix := Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hl)
    simpa [f, Equiv.Perm.mul_apply, hfix] using
      avg_pre (Equiv.swap j l) (fun π : Perm d => v (π i)*q (π j))
  have hsum : ∑ l, f l=0 := by
    dsimp [f, avg]
    rw [← expect_sum_comm]
    simp only [← mul_sum, Equiv.sum_comp, hq, mul_zero, Fintype.expect_const]
  rw [← sum_erase_add _ _ (mem_univ i), diag] at hsum
  have h' : ∑ l ∈ univ.erase i, f l = (d:ℝ)*f j := by
    calc _ = ∑ _l ∈ univ.erase i, f j := sum_congr rfl fun l hl => same l (ne_of_mem_erase hl)
         _ = _ := by simp
  rw [h'] at hsum
  apply (eq_div_iff (by exact_mod_cast Nat.ne_of_gt hd)).2
  linarith

private def stat {d : ℕ} (u v : I d → ℝ) (π : Perm d) := ∑ i, u i*v (π i)
private theorem stat_mean {d : ℕ} (u v : I d → ℝ) (hv : ∑ i, v i=0) :
    avg (stat u v)=0 := by
  change univ.expect (fun π : Perm d => ∑ i, u i*v (π i))=0
  rw [expect_sum_comm]
  simp only [← mul_expect]
  change (∑ i, u i * avg (fun π : Perm d => v (π i)))=0
  simp only [avg_single, hv, zero_div, mul_zero, sum_const_zero]

private theorem stat_pair {d : ℕ} (hd : 0<d) (u v p q : I d → ℝ)
    (hp : ∑ j, p j=0) (hq : ∑ j, q j=0) :
    avg (fun π : Perm d => stat u v π*stat p q π) = (∑ i, u i*p i)*(∑ j, v j*q j)/d := by
  classical
  let D := (∑ j, v j*q j)/((d:ℝ)+1)
  let O := -D/d
  have expand (π : Perm d) : stat u v π * stat p q π =
      ∑ i, ∑ j, (u i*p j)*(v (π i)*q (π j)) := by
    unfold stat
    rw [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [expand]
  change univ.expect _=_
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm, ← mul_expect]
  change (∑ i, ∑ j, u i*p j * avg (fun π : Perm d => v (π i)*q (π j)))=_
  simp_rw [pair_mean hd v q hq]
  change (∑ i, ∑ j, u i*p j*(if i=j then D else O))=_
  have piece (i j : I d) : u i*p j*(if i=j then D else O) =
      (if i=j then u i*p j*(D-O) else 0) + u i*p j*O := by split <;> ring
  simp only [piece, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← sum_mul, ← mul_sum, hp, mul_zero,
    zero_mul, add_zero]
  dsimp [O,D]
  have hn : (0:ℝ)<d := by exact_mod_cast hd
  field_simp
  ring
end
end OMA.S_mo_251576

namespace OMA.S_mo_251576
open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace
noncomputable section

private def y {d : ℕ} (π : Perm d) (a : Fin d × Fin d) : ℝ := Real.sqrt d * entry π a.1 a.2
private def z {d : ℕ} (t : E d) (π : Perm d) : ℝ := ∑ a, t a * y π a
private theorem ymean {d : ℕ} (hd : 0<d) (a : Fin d × Fin d) :
    avg (fun π : Perm d => y π a)=0 := by
  unfold y avg
  rw [← mul_expect]
  have h := stat_mean (fun i => frame d i a.1) (fun i => frame d i a.2) (frame_center hd _)
  change _ * avg (stat (fun i => frame d i a.1) (fun i => frame d i a.2))=0
  rw [h, mul_zero]

private theorem ypair {d : ℕ} (hd : 0<d) (a b : Fin d × Fin d) :
    avg (fun π : Perm d => y π a * y π b)=if a=b then 1 else 0 := by
  have he (π : Perm d) : y π a*y π b = (d:ℝ)*(entry π a.1 a.2 * entry π b.1 b.2) := by
    dsimp [y]
    calc _ = (Real.sqrt d)^2 * (entry π a.1 a.2 * entry π b.1 b.2) := by ring
         _ = _ := by rw [Real.sq_sqrt (by positivity)]
  simp only [he, avg, ← mul_expect]
  have h := stat_pair hd (fun i => frame d i a.1) (fun i => frame d i a.2)
    (fun i => frame d i b.1) (fun i => frame d i b.2) (frame_center hd _) (frame_center hd _)
  change avg (fun π => entry π a.1 a.2*entry π b.1 b.2)=_ at h
  change (d:ℝ)*avg (fun π => entry π a.1 a.2*entry π b.1 b.2)=_
  rw [h, gram hd, gram hd]
  have hn : (d:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  by_cases h₁ : a.1=b.1 <;> by_cases h₂ : a.2=b.2 <;> simp [Prod.ext_iff,h₁,h₂,hn]

private theorem zmom {d : ℕ} (hd : 0<d) (t : E d) :
    avg (z t)=0 ∧ avg (fun π => (z t π)^2)=‖t‖^2 := by
  constructor
  · change univ.expect (fun π : Perm d => ∑ a, t a*y π a)=_
    rw [expect_sum_comm]
    simp only [← mul_expect]
    change (∑ a, t a * avg (fun π : Perm d => y π a))=0
    simp only [ymean hd, mul_zero, sum_const_zero]
  · have expand (π : Perm d) : (z t π)^2 =
        ∑ a, ∑ b, (t a*t b)*(y π a*y π b) := by
      dsimp [z]
      rw [sq,sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    simp_rw [expand]
    change univ.expect _=_
    rw [expect_sum_comm]
    simp_rw [expect_sum_comm, ← mul_expect]
    change (∑ a, ∑ b, t a*t b * avg (fun π : Perm d => y π a*y π b))=_
    simp only [ypair hd, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [← real_inner_self_eq_norm_sq]
    rfl

private theorem proj_obs {d m : ℕ} (p : Fin m → Perm d) (t : E d) :
    inner ℝ (observed p) t = (Real.sqrt m)⁻¹ * ∑ j, z t (p j) := by
  change (∑ a, t a * ((Real.sqrt m)⁻¹*(Real.sqrt d * ∑ j, entry (p j) a.1 a.2)))=_
  unfold z y
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
end
end OMA.S_mo_251576

namespace OMA.S_mo_251576
open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace
noncomputable section

private theorem uniform_integral {α K : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [RCLike K] (f : α → K) :
    ∫ x, f x ∂(PMF.uniformOfFintype α).toMeasure = univ.expect f := by
  rw [PMF.integral_eq_sum, Fintype.expect_eq_sum_div_card]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, RCLike.real_smul_eq_coe_mul,
    ← mul_sum, div_eq_inv_mul]

private theorem image_integral {α B K : Type*} [Fintype α] [Nonempty α] [MeasurableSpace B]
    [RCLike K] (f : α → B) (g : B → K) (hg : Measurable g) :
    ∫ x, g x ∂((PMF.uniformOfFintype α).map f).toMeasure = univ.expect (fun a => g (f a)) := by
  let : MeasurableSpace α := ⊤
  have hf : Measurable f := Measurable.of_discrete
  rw [← PMF.toMeasure_map _ _ hf, integral_map hf.aemeasurable hg.aestronglyMeasurable]
  exact uniform_integral _

private theorem normal_limit {d : ℕ} (hd : 0<d) :
    Tendsto (law d) atTop (𝓝 (⟨stdGaussian (E d), inferInstance⟩ : ProbabilityMeasure (E d))) := by
  classical
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto _ _ (𝓝 (charFun (stdGaussian (E d)) t))
  rw [charFun_stdGaussian]
  by_cases ht : t=0
  · subst t
    simp
  have hnorm : ‖t‖≠0 := norm_ne_zero_iff.mpr ht
  let Y := fun π : Perm d => z t π / ‖t‖
  let : MeasurableSpace (Perm d) := ⊤
  let P := (PMF.uniformOfFintype (Perm d)).toMeasure
  have hY : Measurable Y := Measurable.of_discrete
  have h₀ : ∫ π, Y π ∂P = 0 := by
    rw [show P=(PMF.uniformOfFintype (Perm d)).toMeasure from rfl, uniform_integral]
    dsimp [Y]
    rw [← expect_div]
    change avg (z t)/‖t‖=0
    rw [(zmom hd t).1,zero_div]
  have h₁ : ∫ π, (Y^2) π ∂P = 1 := by
    rw [show P=(PMF.uniformOfFintype (Perm d)).toMeasure from rfl, uniform_integral]
    simp only [Pi.pow_apply, Y, div_pow, ← expect_div, (zmom hd t).2, div_self (pow_ne_zero 2 hnorm)]
  have hh := tendsto_charFun_inv_sqrt_mul_pow (P := P) hY.aemeasurable h₀ h₁ ‖t‖
  apply hh.congr' (Filter.Eventually.of_forall _)
  intro m
  rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop), show P=(PMF.uniformOfFintype (Perm d)).toMeasure from rfl, uniform_integral, expect_pow]
  change _=charFun ((PMF.uniformOfFintype (Fin m → Perm d)).map observed).toMeasure t
  rw [charFun_apply, image_integral _ _ (by fun_prop), Fintype.piFinset_univ]
  apply expect_congr rfl
  intro p _
  rw [proj_obs]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, sum_mul, Complex.exp_sum]
  apply prod_congr rfl
  intro j _
  dsimp only [Y]
  push_cast
  have hc : (‖t‖:ℂ)≠0 := by exact_mod_cast hnorm
  field_simp
end
end OMA.S_mo_251576

namespace OMA.S_mo_251576
open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace
noncomputable section

private theorem literal_char {d : ℕ} (hd : 0<d) {m : ℕ} (p : Fin m → Perm d) :
    ((∑ j, permMat (p j)) - meanMat d).charpoly =
      (X-C ((m:ℝ)-1)) * (compressed p).charpoly := by
  let T : Matrix (I d) Unit ℝ := fun _ _ => 1
  let R : Matrix Unit (I d) ℝ := fun _ _ => ((m:ℝ)-1)*((d:ℝ)+1)⁻¹
  let L := fromCols T (frame d)
  let B := fromRows R (compressed p*(frame d).transpose)
  have hTR : T*R = ((m:ℝ)-1) • meanMat d := by
    ext i j
    rw [Matrix.mul_apply]
    simp [T,R,meanMat]
  have hl : L*B = (∑ j, permMat (p j))-meanMat d := by
    dsimp [L,B]
    rw [fromCols_mul_fromRows,hTR,reconstruct hd,sub_smul,one_smul]
    abel
  have hRT : R * T = fun _ _ => (m:ℝ)-1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [R,T]
    field_simp
  have hRU : R * frame d=0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [R, ← mul_sum, frame_center hd, mul_zero, Matrix.zero_apply]
  have hc : (R*T).charpoly = X-C ((m:ℝ)-1) := by
    rw [hRT]
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]
    change C ((m:ℝ)-1) = _
    simp
  have hcard : Fintype.card (I d) = Fintype.card (Unit ⊕ Fin d) := by simp [I,Nat.add_comm]
  rw [←hl, Matrix.charpoly_mul_comm_of_le _ _ hcard.ge, hcard, Nat.sub_self, pow_zero, one_mul]
  dsimp [B,L]
  rw [fromRows_mul_fromCols,hRU,charpoly_fromBlocks_zero₁₂,hc,Matrix.mul_assoc,frame_orth hd,Matrix.mul_one]

private theorem coeff_cont (d : ℕ) : Continuous (coefficients d) := by
  classical
  apply continuous_pi
  intro k
  have h := fun (x : E d) => Matrix.charpoly_coeff_eq_sum_minors (Matrix.of fun i j : Fin d => x (i,j)) k (by simp; omega)
  simp only [Fintype.card_fin] at h
  simp only [coefficients, h]
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro s _
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun x : E d => x (i.val,j.val))
  exact PiLp.continuous_apply 2 (fun _ : Fin d × Fin d => ℝ) (i.val,j.val)
end
end OMA.S_mo_251576

open OMA.S_mo_251576 in
theorem OMA.solution : type_of% @OMA.S_mo_251576.main := by
  intro d hd
  refine ⟨frame_orth hd, fun m p => ⟨char_split hd p, literal_char hd p, literal_row p⟩,
    normal_limit hd, coeff_cont d, ?_⟩
  exact MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (normal_limit hd) (coeff_cont d)
