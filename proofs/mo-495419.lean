import OMAStatements.S_mo_495419

open MeasureTheory ProbabilityTheory Matrix Polynomial OMA.S_mo_495419
namespace HarmonicGaussianSpectra

private theorem q0 {n m:ℕ} (r:Sample n m) : (leftGram r).IsHermitian := by
  change _ = _; simp [leftGram]

private theorem q1 {n:ℕ} (i:Fin n) : 0 < weight i := by unfold weight; positivity
private theorem q2 {n:ℕ} (hn : 0 < n) : 0 < harm n :=
  Finset.sum_pos' (fun i _ => (q1 i).le) ⟨⟨0,hn⟩,Finset.mem_univ _,q1 _⟩
private theorem q3 (n:ℕ) : Antitone (@weight n) := by
  intro i j h
  apply inv_anti₀ (by positivity)
  have he : i.val ≤ j.val := h
  exact_mod_cast Nat.add_le_add_right he 1

private noncomputable def q4 (n:ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem q5 {n m:ℕ} (r:Sample n m) (i:Fin n) :
    (q0 r).eigenvalues (q4 n i)=eig r i := by simp [eig,q4,Matrix.IsHermitian.eigenvalues]

private theorem q6 {n m:ℕ} (r:Sample n m) (i:Fin n) : 0 ≤ eig r i := by
  rw [← q5]
  have H : (leftGram r).PosSemidef := by simpa [leftGram] using Matrix.posSemidef_self_mul_conjTranspose (dataMat r)
  exact H.eigenvalues_nonneg _

private theorem q7 {n m:ℕ} (r:Sample n m) : Antitone (eig r) := fun _ _ h =>
  (q0 r).eigenvalues₀_antitone h

private theorem q8 {n m:ℕ} (r:Sample n m) :
    X^n * ((dataMat r)ᵀ * dataMat r).charpoly =
        X^m * ∏ i : Fin n, (X - Polynomial.C (eig r i)) := by
  have E := Matrix.charpoly_mul_comm' (dataMat r)ᵀ (dataMat r)
  rw [Fintype.card_fin,Fintype.card_fin] at E
  rw [E]
  congr 1
  change (leftGram r).charpoly=_
  rw [(q0 r).charpoly_eq]
  simpa only [q5,RCLike.ofReal_real_eq_id,id_eq] using ((q4 n).prod_comp (fun j => X - Polynomial.C ((q0 r).eigenvalues j))).symm

private theorem q9 {n m:ℕ} (r:Sample n m) : ∃ U : Matrix (Fin n) (Fin n) ℝ,
    U*Uᵀ=1 ∧ Uᵀ*U=1 ∧ leftGram r * U=U * diagonal (eig r) := by
  let V : Matrix (Fin n) (Fin n) ℝ := (q0 r).eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => V i (q4 n j)
  have H : V*Vᵀ=1 := by simpa only [V,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self (q0 r).eigenvectorUnitary
  have E : U*Uᵀ=1 := by
    ext i j
    calc
      _ = ∑ k, V i k * V j k := (q4 n).sum_comp _
      _ = _ := congrFun (congrFun H i) j
  refine ⟨U,E,mul_eq_one_comm.mp E,?_⟩
  ext i j
  have HH := congrFun ((q0 r).mulVec_eigenvectorBasis (q4 n j)) i
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simpa only [Matrix.mulVec,dotProduct,U,V,
    Matrix.IsHermitian.eigenvectorUnitary_apply,Pi.smul_apply,smul_eq_mul,q5,mul_comm] using HH

private def q10 {n:ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i,∑ j,(A i j)^2

private theorem q11 {n:ℕ} (A:Matrix (Fin n) (Fin n) ℝ) : q10 A=(A*Aᵀ).trace := by
  simp [q10,Matrix.trace,Matrix.mul_apply,pow_two]

private theorem q12 {n:ℕ} (A U:Matrix (Fin n) (Fin n) ℝ) (hu:U*Uᵀ=1) :
    q10 (A*U)=q10 A := by
  rw [q11,q11,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hu,Matrix.one_mul]

private theorem q13 {n:ℕ} {a d:Fin n→ℝ} (ha : Antitone a) (hd : Antitone d)
    (s : Equiv.Perm (Fin n)) :
    ∑ i,(a i-d i)^2 ≤ ∑ i,(a (s i)-d i)^2 := by
  have h := (hd.monovary ha).sum_mul_comp_perm_le_sum_mul (σ:=s)
  have ex (p q:ℝ) : (p-q)^2=p^2+q^2-2*(q*p) := by ring
  simp only [ex,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have same := Equiv.sum_comp s (fun i => (a i)^2)
  linarith

private theorem q14 {n:ℕ} {a d:Fin n→ℝ} (ha : Antitone a) (hd : Antitone d)
    {P : Matrix (Fin n) (Fin n) ℝ} (q2 : P∈doublyStochastic ℝ (Fin n)) :
    ∑ i,(a i-d i)^2 ≤ ∑ i,∑ j,P i j*(a j-d i)^2 := by
  classical
  obtain ⟨w,hw,tot,repr⟩ := exists_eq_sum_perm_of_mem_doublyStochastic q2
  let f (i j:Fin n) := (a j-d i)^2
  have perm (s:Equiv.Perm (Fin n)) (i:Fin n) :
      ∑ j,s.permMatrix ℝ i j * f i j = f i (s i) := by simp [Equiv.toPEquiv_apply]
  calc
    _ = ∑ s,w s*(∑ i,f i i) := by rw [← Finset.sum_mul,tot,one_mul]
    _ ≤ ∑ s,w s*(∑ i,f i (s i)) := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (q13 ha hd s) (hw s))
    _ = _ := by
      have q29 (i j:Fin n) : P i j=∑ s,w s*s.permMatrix ℝ i j := by
        rw [← repr,Matrix.sum_apply]; rfl
      change (∑ s,w s*∑ i,f i (s i)) = ∑ i,∑ j,P i j*f i j
      simp_rw [q29,Finset.sum_mul,mul_assoc]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (f:=fun s i => w s * f i (s i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,perm]


private theorem q15 {n m:ℕ} (r:Sample n m) :
    (∑ i,(eig r i-weight i)^2) ≤ q10 (leftGram r - diagonal weight) ∧
    (∑ i,Real.sqrt (eig r i)) ≤ ∑ i,Real.sqrt (leftGram r i i) := by
  classical
  obtain ⟨U,hu,hv,he⟩ := q9 r
  let P : Matrix (Fin n) (Fin n) ℝ := fun i j => (U i j)^2
  have row (i:Fin n) : ∑ j,P i j=1 := by simpa [P,mul_apply,pow_two] using congrFun (congrFun hu i) i
  have col (j:Fin n) : ∑ i,P i j=1 := by simpa [P,mul_apply,pow_two] using congrFun (congrFun hv j) j
  have sto : P ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun i j => sq_nonneg _,row,col⟩
  constructor
  · apply (q14 (q7 r) (q3 n) sto).trans_eq
    rw [← q12 _ U hu]
    simp only [q10,Matrix.sub_mul,he,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,P]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have de : leftGram r=(U*diagonal (eig r))*Uᵀ := by rw [← he,Matrix.mul_assoc,hu,Matrix.mul_one]
    have diag (i:Fin n) : leftGram r i i=∑ j,P i j*eig r j := by
      conv_lhs => rw [de]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.transpose_apply,P]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      _ = ∑ j,∑ i,P i j*Real.sqrt (eig r j) := by simp_rw [← Finset.sum_mul,col,one_mul]
      _ = ∑ i,∑ j,P i j*Real.sqrt (eig r j) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        rw [diag]
        apply Real.le_sqrt_of_sq_le
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => U i j) (fun j => U i j*Real.sqrt (eig r j))
        have z (j:Fin n) : U i j*(U i j*Real.sqrt (eig r j))=P i j*Real.sqrt (eig r j) := by dsimp [P]; ring
        simp_rw [z, mul_pow,Real.sq_sqrt (q6 r _)] at h
        rwa [show ∑ j,(U i j)^2=1 from row i,one_mul] at h)

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
private noncomputable abbrev q16 (n:ℕ) := Measure.pi (fun _ : Fin n => γ)
private instance law_prob (n m:ℕ) : IsProbabilityMeasure (law n m) := by unfold law; infer_instance
private noncomputable abbrev q17 {n:ℕ} (i j:Fin n) (x:Fin n→ℝ) := x i*x j
private noncomputable def q18 {n m:ℕ} (i j:Fin n) (r:Sample n m) := ∑ s,q17 i j (r s)
private noncomputable def q19 : ℝ := ∫ x:ℝ,x^4 ∂γ

private theorem q20 {n:ℕ} (i:Fin n) : MemLp (fun x:Fin n→ℝ => x i) 4 (q16 n) :=
  (memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving (measurePreserving_eval _ i)

private theorem q21 {n:ℕ} (i j:Fin n) : MemLp (q17 i j) 2 (q16 n) := by
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨by apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_add]⟩
  exact (q20 j).mul' (q20 i)

private theorem q22 {n:ℕ} (i j:Fin n) : ∫ x,q17 i j x ∂q16 n=if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [if_true,q17,← pow_two]
    rw [integral_comp_eval (μ:=fun _ : Fin n => γ) (f:=fun a:ℝ => a^2) (by fun_prop)]
    have V := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (by fun_prop)] at V
    simpa [γ] using V
  · rw [if_neg h]
    have I := (iIndepFun_pi (μ:=fun _ : Fin n => γ) (X:=fun _ => id) (fun _ => aemeasurable_id)).indepFun h
    have e := I.integral_fun_mul_eq_mul_integral (q20 i).aestronglyMeasurable (q20 j).aestronglyMeasurable
    change (∫ x,q17 i j x ∂q16 n)=(∫ x:Fin n→ℝ,x i ∂q16 n)*(∫ x:Fin n→ℝ,x j ∂q16 n) at e
    simpa [q16,integral_eval,γ] using e

private theorem q23 {n:ℕ} (i:Fin n) : ∫ x:Fin n→ℝ,(x i)^4 ∂q16 n=q19 :=
  integral_comp_eval (μ:=fun _ : Fin n => γ) (i:=i) (f:=fun a:ℝ => a^4) (by fun_prop)

private theorem q24 {n:ℕ} (i:Fin n) : Integrable (fun x:Fin n→ℝ => (x i)^4) (q16 n) := by
  have h := (q21 i i).integrable_sq
  convert h using 2; unfold q17; ring

private theorem q25 {n:ℕ} (i j:Fin n) : variance (q17 i j) (q16 n) ≤ q19 := by
  apply (variance_le_expectation_sq (q21 i j).aestronglyMeasurable).trans
  calc
    _ ≤ ∫ x:Fin n→ℝ, ((x i)^4+(x j)^4)/2 ∂q16 n := by
      apply integral_mono (q21 i j).integrable_sq (((q24 i).add (q24 j)).div_const _)
      intro x
      change (x i*x j)^2 ≤ ((x i)^4+(x j)^4)/2
      nlinarith [sq_nonneg ((x i)^2-(x j)^2)]
    _ = _ := by rw [integral_div,integral_add (q24 i) (q24 j),q23,q23]; ring

private theorem q26 {n m:ℕ} (i j:Fin n) : MemLp (@q18 n m i j) 2 (law n m) := by
  apply memLp_finsetSum
  intro s _
  exact (q21 i j).comp_measurePreserving (measurePreserving_eval _ s)

private theorem q27 {n m:ℕ} (i j:Fin n) :
    ∫ r:Sample n m,q18 i j r ∂law n m = (m:ℝ)*(if i=j then 1 else 0) := by
  unfold q18
  rw [integral_finsetSum]
  · simp_rw [show ∀ s:Fin m, (∫ r:Sample n m, q17 i j (r s) ∂law n m) =
        ∫ x,q17 i j x ∂q16 n from fun s => integral_comp_eval (q21 i j).aestronglyMeasurable]
    simp [q22]
  · intro s _
    exact ((q21 i j).comp_measurePreserving (measurePreserving_eval _ s)).integrable (by norm_num)

private theorem q28 {n m:ℕ} (i j:Fin n) :
    ∫ r:Sample n m,(q18 i j r-(m:ℝ)*(if i=j then 1 else 0))^2 ∂law n m ≤ (m:ℝ)*q19 := by
  rw [← q27,← variance_eq_integral (q26 i j).aemeasurable]
  have v := variance_sum_pi (μ:=fun _ : Fin m => q16 n) (X:=fun _ => q17 i j) (fun _ => q21 i j)
  have eq : (∑ s:Fin m, fun r:Sample n m => q17 i j (r s)) = q18 i j := by funext r; simp [q18,Finset.sum_apply]
  rw [eq] at v
  change variance (@q18 n m i j) (law n m) = _ at v
  rw [v]
  simpa using mul_le_mul_of_nonneg_left (q25 i j) (Nat.cast_nonneg m:0≤(m:ℝ))

private theorem q29 {n m:ℕ} (hm : 0 < m) (r:Sample n m) (i j:Fin n) :
    leftGram r i j=(Real.sqrt (weight i)*Real.sqrt (weight j)/(m:ℝ))*q18 i j r := by
  have sm : Real.sqrt (m:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  simp only [leftGram,Matrix.mul_apply,Matrix.transpose_apply,dataMat,Real.sqrt_div (q1 _).le,q18,q17,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

private theorem q30 {n m:ℕ} (hm : 0 < m) (r:Sample n m) (i j:Fin n) :
    ((leftGram r-diagonal weight : Matrix (Fin n) (Fin n) ℝ) i j)^2 =
      (weight i*weight j/(m:ℝ)^2)*(q18 i j r-(m:ℝ)*(if i=j then 1 else 0))^2 := by
  have mm : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  rw [Matrix.sub_apply,q29 hm]
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,if_true,mul_one,← pow_two,Real.sq_sqrt (q1 i).le]
    field_simp
  · simp only [Matrix.diagonal_apply_ne _ h,if_neg h,mul_zero,sub_zero,mul_pow,div_pow,Real.sq_sqrt (q1 _).le]

private theorem q31 {n m:ℕ} (i j:Fin n) :
    Integrable (fun r:Sample n m => (q18 i j r-(m:ℝ)*(if i=j then 1 else 0))^2) (law n m) :=
  ((q26 i j).sub (memLp_const _)).integrable_sq

private theorem q32 {n m:ℕ} (hm : 0 < m) :
    Integrable (fun r:Sample n m => q10 (leftGram r-diagonal weight)) (law n m) := by
  unfold q10
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  simp_rw [q30 hm]
  exact (q31 i j).const_mul _

private theorem q33 {n m:ℕ} (hm : 0 < m) :
    ∫ r:Sample n m,q10 (leftGram r-diagonal weight) ∂law n m ≤ q19*harm n^2/m := by
  have mm : (0:ℝ) < m := by exact_mod_cast hm
  let c (i j:Fin n) := weight i*weight j/(m:ℝ)^2
  have ig (i j:Fin n) : Integrable (fun r:Sample n m => c i j*(q18 i j r-(m:ℝ)*(if i=j then 1 else 0))^2) (law n m) :=
    (q31 i j).const_mul _
  simp only [q10,q30 hm]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ig i j))]
  simp_rw [integral_finsetSum _ (fun j _ => ig _ j),integral_const_mul]
  calc
    _ ≤ ∑ i:Fin n,∑ j:Fin n,c i j*((m:ℝ)*q19) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (q28 i j) (by dsimp [c]; positivity [q1 i,q1 j])))
    _ = _ := by
      have e (i j:Fin n) : c i j*((m:ℝ)*q19) = weight i*weight j*(q19/m) := by
        dsimp [c]; field_simp
      simp only [e,← Finset.sum_mul,← Finset.mul_sum,harm]
      ring

private theorem q34 (n:ℕ) : ∑ i:Fin n,Real.sqrt (weight i) ≤ 2*Real.sqrt (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.cast_succ]
    change (∑ i:Fin n,Real.sqrt (weight i)) + Real.sqrt (((n:ℝ)+1)⁻¹) ≤ _
    rw [Real.sqrt_inv]
    have h : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have h' : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have aux : (Real.sqrt ((n:ℝ)+1))⁻¹ ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      rw [inv_le_iff_one_le_mul₀ h]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity),
        sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    linarith

private noncomputable def q35 {n m:ℕ} (r:Sample n m) : ℝ :=
  ∑ i:Fin n,(Real.sqrt (weight i)/2)*(1+q18 i i r/m)

private theorem q36 {n m:ℕ} (r:Sample n m) (i:Fin n) : 0≤q18 i i r := by
  unfold q18
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

private theorem q37 {n m:ℕ} (r:Sample n m) : 0≤q35 r := by
  unfold q35
  apply Finset.sum_nonneg
  intro i _
  positivity [q36 r i]

private theorem q38 {n m:ℕ} (hm : 0 < m) (r:Sample n m) :
    (∑ i,Real.sqrt (eig r i)) ≤ q35 r := by
  apply (q15 r).2.trans
  apply Finset.sum_le_sum
  intro i _
  have g : 0≤q18 i i r/(m:ℝ) := div_nonneg (q36 r i) (Nat.cast_nonneg m)
  have he : leftGram r i i=weight i*(q18 i i r/m) := by
    rw [q29 hm,← pow_two,Real.sq_sqrt (q1 _).le]; ring
  rw [he,Real.sqrt_mul (q1 i).le]
  have z : Real.sqrt (q18 i i r/m) ≤ (1+q18 i i r/m)/2 := by
    nlinarith [sq_nonneg (Real.sqrt (q18 i i r/m)-1),Real.sq_sqrt g]
  nlinarith [mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg (weight i))]

private theorem q39 {n m:ℕ} : Integrable (@q35 n m) (law n m) := by
  apply integrable_finsetSum
  intro i _
  exact (integrable_const (1:ℝ) |>.add (((q26 i i).integrable (by norm_num)).div_const _)).const_mul _

private theorem q40 {n m:ℕ} (hm : 0 < m) : ∫ r:Sample n m,q35 r ∂law n m ≤ 2*Real.sqrt n := by
  have mm : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold q35
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_add (integrable_const _) (((q26 _ _).integrable (by norm_num)).div_const _),
      integral_const,integral_div,q27]
    simpa [mm,show (1:ℝ)+1=2 by norm_num] using q34 n
  · intro i _
    exact (integrable_const (1:ℝ) |>.add (((q26 i i).integrable (by norm_num)).div_const _)).const_mul _

private theorem q41 {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (le : ∀ x,f x≤g x) (pos: ∀ x,0≤g x)
    (ig:Integrable g μ) {B:ℝ} (I:(∫ x,g x ∂μ)≤B) {t:ℝ} (ht : 0 < t) :
    μ {x | t≤f x} ≤ ENNReal.ofReal (B/t) := by
  apply (measure_mono (t:={x | t≤g x}) (fun x hx => hx.trans (le x))).trans
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ ht).mpr
  simpa only [mul_comm] using (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ pos) ig t).trans I

end HarmonicGaussianSpectra

open HarmonicGaussianSpectra in
theorem OMA.solution : type_of% @OMA.S_mo_495419.main := by
  have cp : 0≤q19 := integral_nonneg (fun _ => by positivity)
  refine ⟨q19+1,by linarith,?_⟩
  intro n m hn hm
  refine ⟨fun r => q8 r,?_⟩
  intro t ht
  have mm : (0:ℝ) < m := by exact_mod_cast hm
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hH := q2 hn
  constructor
  · apply (q41 (fun r => (q15 r).1) (fun r => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      (q32 hm) (q33 hm) ht).trans
    apply ENNReal.ofReal_le_ofReal
    rw [div_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (harm n)]) (by positivity)
  · let scale := Real.sqrt ((n:ℝ)/harm n)/(m:ℝ)
    have sc : 0 ≤ scale := by dsimp [scale]; positivity
    have le (r:Sample n m) : (∑ i,Real.sqrt (((n:ℝ)/harm n)*eig r i))/m ≤ scale*q35 r := by
      simp_rw [Real.sqrt_mul (div_nonneg nn.le hH.le)]
      rw [← Finset.mul_sum]
      calc
        _ = scale*(∑ i,Real.sqrt (eig r i)) := by dsimp [scale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (q38 hm r) sc
    apply (q41 (B:=scale*(2*Real.sqrt (n:ℝ))) le (fun r => mul_nonneg sc (q37 r)) (q39.const_mul scale)
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (q40 hm) sc) ht).trans_eq
    congr 1
    dsimp [scale]
    rw [Real.sqrt_div nn.le]
    field_simp
    nlinarith [Real.sq_sqrt nn.le]
