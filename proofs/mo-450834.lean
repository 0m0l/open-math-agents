import OMAStatements.S_mo_450834

namespace Counter450834

open OMA.S_mo_450834 Matrix Finset MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

variable {m n : ℕ}

private lemma jj (x : V m) : turnI (turnI x) = -x := by ext ⟨i,b⟩; cases b <;> simp [turnI]
private lemma jadd (x y : V m) : turnI (x+y) = turnI x+turnI y := by ext ⟨i,b⟩; cases b <;> simp [turnI,add_comm]
private lemma jscale (c : ℝ) (x : V m) : turnI (c • x) = c • turnI x := by ext ⟨i,b⟩; cases b <;> simp [turnI]
private lemma jdot (x y : V m) : turnI x ⬝ᵥ turnI y = x ⬝ᵥ y := by
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,turnI,Bool.false_eq_true,if_false,if_true,neg_mul_neg]
  apply sum_congr rfl; intros; ring
private lemma jskew (x y : V m) : x ⬝ᵥ turnI y = -(turnI x ⬝ᵥ y) := by
  have h := jdot (turnI x) y
  rw [jj,neg_dotProduct] at h
  linarith

private lemma outer_apply (x v : V m) : vecMulVec x x *ᵥ v = (x ⬝ᵥ v) • x := by
  rw [vecMulVec_mulVec]; ext i; simp [mul_comm]
private lemma pairJ (x v : V m) : pair x *ᵥ turnI v = turnI (pair x *ᵥ v) := by
  simp only [pair,add_mulVec,outer_apply,jadd,jscale,jj,jdot,jskew,neg_dotProduct,neg_neg]
  module

private lemma psum (s : Finset (Fin n)) (x : Fin n → V m) :
    (∑ j ∈ s, pair (x j)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Mat m).PosSemidef)
  | insert a s h ih =>
    rw [sum_insert h]
    apply Matrix.PosSemidef.add _ ih
    apply Matrix.PosSemidef.add
    · simpa using posSemidef_vecMulVec_self_star (x a)
    · simpa using posSemidef_vecMulVec_self_star (turnI (x a))

private lemma gpos (s : Finset (Fin n)) (x : Fin n → V m) : (regularized s x).PosDef :=
  Matrix.PosDef.one.add_posSemidef (psum s x)

private lemma gramJ (s : Finset (Fin n)) (x : Fin n → V m) (v : V m) :
    regularized s x *ᵥ turnI v = turnI (regularized s x *ᵥ v) := by
  induction s using Finset.induction_on with
  | empty => simp [regularized]
  | insert a s h ih =>
    have he : regularized (insert a s) x = pair (x a)+regularized s x := by simp [regularized,h]; abel
    rw [he,add_mulVec,add_mulVec,pairJ,ih,jadd]

private noncomputable abbrev R (s : Finset (Fin n)) (x : Fin n → V m) := (regularized s x)⁻¹
private lemma gr (s : Finset (Fin n)) (x : Fin n → V m) : regularized s x * R s x = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (gpos s x).isUnit)
private lemma rg (s : Finset (Fin n)) (x : Fin n → V m) : R s x * regularized s x = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (gpos s x).isUnit)
private lemma rJ (s : Finset (Fin n)) (x : Fin n → V m) (v : V m) :
    R s x *ᵥ turnI v = turnI (R s x *ᵥ v) := by
  have he : v = regularized s x *ᵥ (R s x *ᵥ v) := by rw [mulVec_mulVec,gr,one_mulVec]
  conv_lhs => rw [he,← gramJ,mulVec_mulVec,rg,one_mulVec]

private lemma symmR (s : Finset (Fin n)) (x : Fin n → V m) : (R s x).IsSymm := by
  have h := (gpos s x).inv.isHermitian.eq
  ext i j
  simpa using congrFun (congrFun h i) j

private lemma rorth (s : Finset (Fin n)) (x : Fin n → V m) (v : V m) :
    turnI v ⬝ᵥ (R s x *ᵥ v) = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec (R s x) (turnI v) v
  rw [(symmR s x).eq,rJ,jskew] at h
  linarith

private lemma rcontract (s : Finset (Fin n)) (x : Fin n → V m) (v : V m) :
    (R s x *ᵥ v) ⬝ᵥ (R s x *ᵥ v) ≤ v ⬝ᵥ (R s x *ᵥ v) := by
  let z := R s x *ᵥ v
  have hz : regularized s x *ᵥ z = v := by dsimp [z]; rw [mulVec_mulVec,gr,one_mulVec]
  change z ⬝ᵥ z ≤ v ⬝ᵥ z
  conv_rhs => rw [← hz]; change ((1 + ∑ j ∈ s, pair (x j)) *ᵥ z) ⬝ᵥ z
  rw [add_mulVec,one_mulVec,add_dotProduct]
  have hr := (psum s x).dotProduct_mulVec_nonneg z
  simpa [dotProduct_comm z] using hr


private noncomputable def quad (H : Mat m) (v : V m) := v ⬝ᵥ (H *ᵥ v)
private lemma qpos (s : Finset (Fin n)) (x : Fin n → V m) (v : V m) : 0 ≤ quad (R s x) v := by
  simpa [quad] using (gpos s x).inv.posSemidef.dotProduct_mulVec_nonneg v

private lemma rvec (s : Finset (Fin n)) (x : Fin n → V m) (v : V m) :
    v ᵥ* R s x = R s x *ᵥ v := by
  simpa only [(symmR s x).eq] using vecMul_transpose (R s x) v

private lemma rankstep (s : Finset (Fin n)) (x : Fin n → V m) (j : Fin n) (hj : j ∉ s) :
    let z := R s x *ᵥ x j
    let u := quad (R s x) (x j)
    R (insert j s) x *ᵥ x j = (1+u)⁻¹ • z ∧
    0 ≤ (R s x).trace-(R (insert j s) x).trace ∧
    (R s x).trace-(R (insert j s) x).trace ≤ 2 := by
  let z := R s x *ᵥ x j
  let u := quad (R s x) (x j)
  let t := insert j s
  have he : regularized t x = pair (x j) + regularized s x := by simp [t,regularized,hj]; abel
  have hu := qpos s x (x j)
  have hden : 0 < 1+u := by dsimp [u]; linarith
  have hz : regularized s x *ᵥ z = x j := by dsimp [z]; rw [mulVec_mulVec,gr,one_mulVec]
  have ho : turnI (x j) ⬝ᵥ z = 0 := rorth s x (x j)
  have hy : regularized t x *ᵥ z = (1+u) • x j := by
    rw [he,add_mulVec,hz,pair,add_mulVec,outer_apply,outer_apply,ho,zero_smul,add_zero]
    change u • x j + x j = _
    rw [add_smul,one_smul,add_comm]
  have hy' := congrArg (fun v => R t x *ᵥ v) hy
  simp only [mulVec_mulVec,rg,one_mulVec,mulVec_smul] at hy'
  have hy2 : R t x *ᵥ x j = (1+u)⁻¹ • z := by
    conv_rhs => rw [hy',smul_smul,inv_mul_cancel₀ hden.ne',one_smul]
  refine ⟨hy2,?_⟩
  have iden : R s x - R t x = R s x * pair (x j) * R t x := by
    have hd : pair (x j) = regularized t x - regularized s x := by rw [he]; abel
    rw [hd,mul_sub,sub_mul,Matrix.mul_assoc,gr,mul_one,rg,one_mul]
  have htrace := congrArg Matrix.trace iden
  simp only [trace_sub,pair,mul_add,add_mul,mul_vecMulVec,vecMulVec_mul,trace_add,
    trace_vecMulVec,rvec,rJ,hy2,jscale,smul_dotProduct,dotProduct_smul,jdot] at htrace
  change _ = (1+u)⁻¹*(z ⬝ᵥ z)+(1+u)⁻¹*(z ⬝ᵥ z) at htrace
  change 0 ≤ (R s x).trace-(R t x).trace ∧ _ ≤ 2
  rw [htrace]
  have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hzle : z ⬝ᵥ z ≤ u := rcontract s x (x j)
  have h1 : (1+u)⁻¹*(z ⬝ᵥ z) ≤ 1 := by rw [← div_eq_inv_mul]; exact (div_le_one hden).mpr (by linarith)
  exact ⟨by positivity,by linarith⟩

private noncomputable def sat (u : ℝ) := u/(1+u)

private lemma erase_data (x : Fin n → V m) (j : Fin n) :
    quad (R univ x) (x j) = sat (quad (R (univ.erase j) x) (x j)) ∧
    |(R (univ.erase j) x).trace-(R univ x).trace| ≤ 2 := by
  have hh := rankstep (univ.erase j) x j (notMem_erase _ _)
  rw [insert_erase (mem_univ j)] at hh
  refine ⟨?_,by rw [abs_of_nonneg hh.2.1]; exact hh.2.2⟩
  unfold quad sat
  rw [hh.1,dotProduct_smul]
  dsimp [quad]; ring

private lemma trace_sum (x : Fin n → V m) :
    (R univ x).trace + 2*∑ j, quad (R univ x) (x j) = 2*m := by
  have eq := congrArg Matrix.trace (gr univ x)
  change ((1 + ∑ j, pair (x j)) * R univ x).trace = (1 : Mat m).trace at eq
  simp only [add_mul,one_mul,sum_mul,trace_add,Matrix.trace_sum,pair,vecMulVec_mul,
    trace_vecMulVec,rvec,rJ,jdot,trace_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat] at eq
  change _ + ∑ j, ((x j ⬝ᵥ R univ x *ᵥ x j)+(x j ⬝ᵥ R univ x *ᵥ x j)) = _ at eq
  simp only [sum_add_distrib] at eq
  unfold quad; linarith


private noncomputable abbrev normal := gaussianReal 0 1
private noncomputable abbrev singleLaw (m : ℕ) : Measure (V m) := Measure.pi fun _ => normal
private noncomputable def noiseVar := variance (fun t : ℝ => t^2) normal

set_option maxHeartbeats 750000 in
private lemma diag_error (a : Fin m × Bool → ℝ) (ha : ∀ i, (a i)^2 ≤ 1) :
    (∫ x : V m, |(∑ i, a i*(x i)^2) - ∑ i, a i| ∂singleLaw m) ≤
      Real.sqrt (2*noiseVar)*Real.sqrt m := by
  let P := singleLaw m
  let Z := fun x : V m => ∑ i, a i*(x i)^2
  haveI : (4:ENNReal).HolderTriple 4 2 := ⟨by apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp; rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; norm_num⟩
  have h4 : MemLp (fun x : ℝ => x) 4 normal := memLp_id_gaussianReal' 4 (by norm_num)
  have hsq : MemLp (fun t : ℝ => t^2) 2 normal := by simpa [sq,Pi.mul_def] using h4.mul (r := 2) h4
  have h2 (i) : MemLp (fun t : ℝ => a i*t^2) 2 normal := hsq.const_mul _
  have hz : MemLp Z 2 P := memLp_finsetSum _ fun i _ =>
    (h2 i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin m × Bool => normal) i)
  have hsecond : (∫ t : ℝ, t^2 ∂normal) = 1 := by
    have ht := variance_eq_integral (μ := normal) (X := fun x : ℝ => x) measurable_id.aemeasurable
    simpa [normal] using ht.symm
  have mean : (∫ x, Z x ∂P) = ∑ i, a i := by
    unfold Z
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_comp_eval (μ := fun _ => normal) (i := i) (f := fun t => a i*t^2) (by fun_prop),
        integral_const_mul,hsecond,mul_one]
    · intro i _
      exact ((h2 i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin m × Bool => normal) i)).integrable (by norm_num)
  have hvar := variance_sum_pi (μ := fun _ => normal) h2
  simp only [Finset.sum_apply,variance_const_mul] at hvar
  have hv : variance Z P ≤ (m:ℝ)*2*noiseVar := by
    have ef : Z = ∑ i, fun x : V m => a i*(x i)^2 := by ext y; simp [Z]
    rw [ef,hvar]
    calc _ ≤ ∑ _ : Fin m × Bool, noiseVar := Finset.sum_le_sum fun i _ =>
              mul_le_of_le_one_left (variance_nonneg _ _) (ha i)
         _ = _ := by simp [nsmul_eq_mul]
  let b := ∑ i, a i
  have haux : MemLp (fun x => ‖Z x-b‖) 2 P := (hz.sub (memLp_const b)).norm
  have hx := variance_nonneg (fun x : V m => ‖Z x-b‖) P
  rw [variance_eq_sub haux] at hx
  have hcenter := variance_eq_integral (μ := P) hz.aemeasurable
  rw [mean] at hcenter
  change variance Z P = ∫ x, (Z x-b)^2 ∂P at hcenter
  have he : (∫ x, |Z x-b| ∂P)^2 ≤ (m:ℝ)*2*noiseVar := by
    simp only [Pi.pow_apply,Real.norm_eq_abs,sq_abs] at hx
    linarith
  have hv0 : 0 ≤ noiseVar := variance_nonneg _ _
  have hr := Real.sq_sqrt (show 0 ≤ 2*noiseVar by positivity)
  have hm := Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)
  change (∫ x, |Z x-b| ∂P) ≤ _
  exact le_of_sq_le_sq (by rw [mul_pow,hr,hm]; linarith) (by positivity)

private lemma q_error (s : Finset (Fin n)) (x : Fin n → V m) :
    (∫ z, |quad (R s x) z - (R s x).trace| ∂singleLaw m) ≤ Real.sqrt (2*noiseVar)*Real.sqrt m := by
  let H := R s x
  let hH := (gpos s x).inv.isHermitian
  let b := hH.eigenvectorBasis
  let a := hH.eigenvalues
  let E := EuclideanSpace ℝ (Fin m × Bool)
  have hnorm (i) : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
    have hi : ‖b i‖^2 = 1 := by rw [b.orthonormal.1 i,one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hi
    simpa only [dotProduct,← sq] using hi
  have hae (i) : (a i)^2 ≤ 1 := by
    have h := rcontract s x (b i).ofLp
    rw [hH.mulVec_eigenvectorBasis] at h
    change (a i • (b i).ofLp) ⬝ᵥ (a i • (b i).ofLp) ≤ (b i).ofLp ⬝ᵥ (a i • (b i).ofLp) at h
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,hnorm,mul_one] at h
    change a i * a i ≤ a i at h
    have h1 : a i ≤ 1 := by by_contra! hh; nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < a i by linarith)]
    nlinarith
  let f := fun z : E => |quad H z.ofLp-H.trace|
  have hm : Measurable f := by change Measurable (fun z : EuclideanSpace ℝ (Fin m × Bool) => |quad H z.ofLp-H.trace|); unfold quad dotProduct mulVec; fun_prop
  have integral0 : (∫ z, |quad H z-H.trace| ∂singleLaw m) = ∫ z, f z ∂stdGaussian E := by
    rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) hm.aestronglyMeasurable]
  have heig (i) : H.toEuclideanLin (b i) = a i • b i := by
    apply WithLp.ofLp_injective
    simpa [Matrix.toEuclideanLin_apply] using hH.mulVec_eigenvectorBasis i
  have eq (y : V m) : f (∑ i, y i • b i) = |(∑ i, a i*(y i)^2)-∑ i, a i| := by
    unfold f
    congr 2
    · let v := ∑ i, y i • b i
      have hz : quad H v.ofLp = inner ℝ (H.toEuclideanLin v) v := by
        simp [quad,EuclideanSpace.inner_eq_star_dotProduct,Matrix.toEuclideanLin_apply]
      rw [hz]
      dsimp [v]
      simp only [map_sum,map_smul,heig,sum_inner,real_inner_smul_left,b.orthonormal.inner_right_fintype]
      apply sum_congr rfl; intros; ring
    · simpa [H,a] using hH.trace_eq_sum_eigenvalues
  change (∫ z, |quad H z-H.trace| ∂singleLaw m) ≤ _
  have hme : Measurable (fun y : V m => ∑ i, y i • b i) := Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).smul measurable_const)
  rw [integral0,stdGaussian_eq_map_pi_orthonormalBasis b,integral_map hme.aemeasurable hm.aestronglyMeasurable]
  simpa only [eq] using (diag_error a hae)


private lemma qle (s : Finset (Fin n)) (x : Fin n → V m) (v : V m) : quad (R s x) v ≤ v ⬝ᵥ v := by
  let z := R s x *ᵥ v
  have h : 0 ≤ (v-z) ⬝ᵥ (v-z) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm z v] at h
  have hh : z ⬝ᵥ z ≤ v ⬝ᵥ z := rcontract s x v
  change v ⬝ᵥ z ≤ _
  linarith

private lemma trace_range (s : Finset (Fin n)) (x : Fin n → V m) :
    0 ≤ (R s x).trace ∧ (R s x).trace ≤ 2*m := by
  have he (i : Fin m × Bool) : quad (R s x) (Pi.single i 1) = R s x i i := by
    simp [quad,Matrix.mulVec,dotProduct_single_one,single_one_dotProduct]
  have lo (i) : 0 ≤ R s x i i := he i ▸ qpos s x _
  have hi (i) : R s x i i ≤ 1 := by
    have hh := qle s x (Pi.single i 1)
    simpa [he] using hh
  exact ⟨sum_nonneg fun i _ => lo i,calc
    (∑ i, R s x i i) ≤ ∑ _ : Fin m × Bool, (1:ℝ) := sum_le_sum fun i _ => hi i
    _ = _ := by simp; ring⟩

private lemma contR (s : Finset (Fin n)) : Continuous (fun g : Fin n → V m => R s (scaledColumn g)) := by
  have hc : Continuous (fun g : Fin n → V m => regularized s (scaledColumn g)) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    simp only [regularized,Matrix.add_apply,Matrix.sum_apply,pair,vecMulVec_apply,turnI,scaledColumn,Pi.smul_apply]
    rcases i with ⟨i,bi⟩; rcases j with ⟨j,bj⟩; cases bi <;> cases bj <;> simp <;> fun_prop
  apply continuous_iff_continuousAt.mpr
  intro g
  apply (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (gpos s (scaledColumn g)).isUnit))

private noncomputable def err (g : Fin n → V m) (j : Fin n) :=
  let H := R (univ.erase j) (scaledColumn g)
  |quad H (g j)-H.trace|

private instance : IsProbabilityMeasure (law m n) := by unfold law; infer_instance

private lemma cquad : Continuous (fun z : Mat m × V m => quad z.1 z.2) := by
  unfold quad Matrix.mulVec dotProduct
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul (continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)))

private lemma i_err (j : Fin n) : Integrable (fun g : Fin n → V m => err g j) (law m n) := by
  have ie : Integrable (fun z : V m => z ⬝ᵥ z) (singleLaw m) := by
    apply integrable_finsetSum
    intro i _
    exact integrable_comp_eval (μ := fun _ => normal) (i := i)
      (f := fun t => t*t) (by simpa [sq] using (IsGaussian.memLp_two_id (μ := normal)).integrable_sq)
  have ii : Integrable (fun g : Fin n → V m => g j ⬝ᵥ g j) (law m n) :=
    integrable_comp_eval (μ := fun _ => singleLaw m) (i := j) ie
  apply (ii.add (integrable_const (2*(m:ℝ)))).mono'
  · have h := contR (m := m) (univ.erase j)
    exact ((cquad.comp (h.prodMk (continuous_apply j))).sub h.matrix_trace).abs.aestronglyMeasurable
  · apply ae_of_all; intro g
    let s := univ.erase j
    let x := scaledColumn g
    change ‖|quad (R s x) (g j) - (R s x).trace|‖ ≤ g j ⬝ᵥ g j + 2*(m:ℝ)
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (qpos ..),abs_of_nonneg (trace_range s x).1]; linarith [qle s x (g j),(trace_range s x).2])

private lemma mean_err (j : Fin n) :
    (∫ g : Fin n → V m, err g j ∂law m n) ≤ Real.sqrt (2*noiseVar)*Real.sqrt m := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => V m) j).symm
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => singleLaw m) j).symm
    let F := fun g : Fin (n+1) → V m => err g j
    change (∫ g, F g ∂Measure.pi _) ≤ _
    rw [← hp.integral_comp' F,integral_prod_symm (fun z => F (e z)) (hp.integrable_comp_of_integrable (i_err j))]
    have hi := (hp.integrable_comp_of_integrable (i_err j)).integral_prod_right
    calc _ ≤ ∫ _ : Fin n → V m, Real.sqrt (2*noiseVar)*Real.sqrt m ∂Measure.pi (fun _ => singleLaw m) := by
           apply integral_mono hi (integrable_const _)
           intro y
           let s := univ.erase j
           let x := scaledColumn (j.insertNth (α := fun _ => V m) 0 y)
           have same (z : V m) : R s (scaledColumn (j.insertNth z y)) = R s x := by
             unfold R regularized
             congr 2
             apply sum_congr rfl
             intro l hl
             obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase hl)
             simp [x,scaledColumn]
           change (∫ z, err (j.insertNth z y) j ∂singleLaw m) ≤ _
           simp only [err,Fin.insertNth_apply_same]
           change (∫ z, |quad (R s (scaledColumn (j.insertNth z y))) z - (R s (scaledColumn (j.insertNth z y))).trace| ∂singleLaw m) ≤ _
           simp_rw [same]
           exact q_error s x
         _ = _ := by simp


private lemma sat_lip {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    |sat u - sat t| ≤ |u-t| := by
  have hd : 1 ≤ (1+u)*(1+t) := by nlinarith [mul_nonneg hu ht]
  have eq : sat u-sat t = (u-t)/((1+u)*(1+t)) := by
    unfold sat; field_simp; ring
  rw [eq,abs_div,abs_of_pos (by linarith : 0 < (1+u)*(1+t))]
  exact div_le_self (abs_nonneg _) hd

private lemma sat_inc {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) : sat u ≤ sat t := by
  unfold sat; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith

private lemma root_data (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ c-profile c ∧ sat (c-profile c) = profile c := by
  have hs := Real.sq_sqrt (show 0 ≤ c^2+4 by positivity)
  have h2 : 2 ≤ Real.sqrt (c^2+4) := by nlinarith [Real.sqrt_nonneg (c^2+4),sq_nonneg c]
  have hr : 0 ≤ c-profile c := by dsimp [profile]; linarith
  refine ⟨hr,?_⟩
  unfold sat
  apply (div_eq_iff (show 1+(c-profile c) ≠ 0 by linarith)).mpr
  unfold profile; nlinarith

private lemma profile_pos (c : ℝ) (hc : 0 < c) : 0 < profile c := by
  have hs := Real.sq_sqrt (show 0 ≤ c^2+4 by positivity)
  have h : Real.sqrt (c^2+4) < 2+c := by nlinarith [Real.sqrt_nonneg (c^2+4)]
  dsimp [profile]; linarith

private lemma fixed_bound (hn : 0 < n) (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (u e : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (he : ∀ i, |u i-t| ≤ e i)
    (eq : t+(∑ i, sat (u i))/(n:ℝ) = c) (j : Fin n) :
    |sat (u j)-profile c| ≤ e j+(∑ i, e i)/(n:ℝ) := by
  let r := c-profile c
  have ⟨hr,hf⟩ := root_data c hc
  have hR : r+sat r = c := by rw [hf]; dsimp [r]; ring
  have h1 : |t-r| ≤ |(t+sat t)-(r+sat r)| := by
    rcases le_total t r with h | h
    · have hh := sat_inc ht h
      rw [abs_of_nonpos (by linarith : t-r ≤ 0),abs_of_nonpos (by linarith : (t+sat t)-(r+sat r) ≤ 0)]
      linarith
    · have hh := sat_inc hr h
      rw [abs_of_nonneg (by linarith : 0 ≤ t-r),abs_of_nonneg (by linarith : 0 ≤ (t+sat t)-(r+sat r))]
      linarith
  have h2 : (t+sat t)-(r+sat r) = (∑ i, (sat t-sat (u i)))/(n:ℝ) := by
    rw [hR,← eq,sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have h3 : |t-r| ≤ (∑ i, e i)/(n:ℝ) := by
    rw [h2,abs_div,(abs_of_nonneg (Nat.cast_nonneg n) : |(n:ℝ)| = (n:ℝ))] at h1
    exact h1.trans (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_sub_comm]; exact (sat_lip (hu i) ht).trans (he i))) (Nat.cast_nonneg n))
  rw [← hf]
  exact (abs_sub_le _ (sat t) _).trans (add_le_add ((sat_lip (hu j) ht).trans (he j)) ((sat_lip ht hr).trans h3))

private noncomputable def eps (g : Fin n → V m) (j : Fin n) := (err g j+2)/(2*n)

private lemma pointwise (hn : 0 < n) (g : Fin n → V m) (j : Fin n) :
    |lev g j-profile ((m:ℝ)/n)| ≤ eps g j+(∑ i,eps g i)/(n:ℝ) := by
  let x := scaledColumn g
  let t := (R univ x).trace/(2*n)
  let u := fun i => quad (R (univ.erase i) x) (x i)
  have hsc : (Real.sqrt (2*(n:ℝ)))⁻¹ ^2 = (2*(n:ℝ))⁻¹ := by rw [inv_pow,Real.sq_sqrt (by positivity)]
  have he (i : Fin n) : |u i-t| ≤ eps g i := by
    let H := R (univ.erase i) x
    have us : u i = quad H (g i)/(2*n) := by
      dsimp only [u,quad]
      change (_ • g i) ⬝ᵥ (H *ᵥ (_ • g i)) = _
      rw [mulVec_smul,smul_dotProduct,dotProduct_smul]
      simp only [smul_eq_mul,← mul_assoc,← sq,hsc]
      ring
    rw [us]
    dsimp only [t,eps,err]
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(n:ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_sub_le _ H.trace _).trans (add_le_add le_rfl (erase_data x i).2)
  have hh (i : Fin n) : lev g i = sat (u i) := (erase_data x i).1
  rw [hh]
  apply fixed_bound hn _ t (by positivity) (div_nonneg (trace_range univ x).1 (by positivity)) u _
    (fun i => qpos ..) he _ j
  have hs := trace_sum x
  change (R univ x).trace/(2*n)+(∑ i,sat (u i))/(n:ℝ) = (m:ℝ)/n
  simp_rw [← hh]
  change _ + (∑ i, quad (R univ x) (x i))/(n:ℝ) = _
  field_simp; linarith

private lemma i_lev (j : Fin n) (a : ℝ) : Integrable (fun g : Fin n → V m => |lev g j-a|) (law m n) := by
  refine Integrable.of_bound ?_ (1+|a|) ?_
  · apply Continuous.aestronglyMeasurable
    have h := contR (m := m) (univ : Finset (Fin n))
    have hv : Continuous (fun g : Fin n → V m => scaledColumn g j) := by unfold scaledColumn; fun_prop
    exact ((cquad.comp (h.prodMk hv)).sub continuous_const).abs
  · apply ae_of_all
    intro g
    have eq := (erase_data (scaledColumn g) j).1
    change quad (R univ (scaledColumn g)) (scaledColumn g j) = _ at eq
    have hu := qpos (univ.erase j) (scaledColumn g) (scaledColumn g j)
    change ‖|quad (R univ (scaledColumn g)) (scaledColumn g j)-a|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs,eq]
    apply (abs_sub _ _).trans
    refine add_le_add ?_ le_rfl
    unfold sat
    rw [abs_of_nonneg (div_nonneg hu (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)

private lemma finite_bound (m n : ℕ) (hn : 0 < n) (j : Fin n) :
    (∫ g, |lev g j-profile ((m:ℝ)/n)| ∂law m n) ≤
    (Real.sqrt (2*noiseVar)+2)*(Real.sqrt m+1)/n := by
  let μ := law m n
  let B := (Real.sqrt (2*noiseVar)*Real.sqrt m+2)/(2*n)
  have ii (i : Fin n) : Integrable (fun g : Fin n → V m => eps g i) μ :=
    ((i_err i).add (integrable_const _)).div_const _
  have hb (i : Fin n) : (∫ g, eps g i ∂μ) ≤ B := by
    unfold eps B
    rw [integral_div,integral_add (i_err i) (integrable_const _)]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact div_le_div_of_nonneg_right (add_le_add (mean_err i) le_rfl) (by positivity)
  have it : Integrable (fun g : Fin n → V m => ∑ i, eps g i) μ := integrable_finsetSum _ (fun i _ => ii i)
  have hi := integral_mono (i_lev j (profile ((m:ℝ)/n))) ((ii j).add (it.div_const (n:ℝ))) (fun g => pointwise hn g j)
  change _ ≤ ∫ g, (eps g j+(∑ i,eps g i)/(n:ℝ)) ∂μ at hi
  rw [integral_add (ii j) (it.div_const _),integral_div,integral_finsetSum _ (fun i _ => ii i)] at hi
  have hs : (∑ i, ∫ g, eps g i ∂μ) ≤ (n:ℝ)*B := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hb i)
  apply hi.trans
  calc _ ≤ B + (n:ℝ)*B/n := add_le_add (hb j) (div_le_div_of_nonneg_right hs (by positivity))
       _ ≤ _ := by dsimp [B]; field_simp; nlinarith [Real.sqrt_nonneg (2*noiseVar),Real.sqrt_nonneg (m:ℝ)]


private lemma asymptotic (m : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hm : Tendsto (fun k : ℕ => (m k : ℝ)/(k+1)) atTop (𝓝 c))
    (j : (k : ℕ) → Fin (k+1)) :
    Tendsto (fun k => ∫ g, |lev g (j k)-profile c| ∂law (m k) (k+1)) atTop (𝓝 0) ∧
    ∀ B : ℝ, Tendsto (fun k => (law (m k) (k+1)).real {g | (k+1:ℝ)*lev g (j k) ≤ B})
      atTop (𝓝 0) := by
  let T := fun k : ℕ => (k:ℝ)+1
  let C := Real.sqrt (2*noiseVar)+2
  have hT (k) : 0 < T k := by dsimp [T]; positivity
  have hinv : Tendsto (fun k => (T k)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hs0 := Real.continuous_sqrt.continuousAt.tendsto.comp (hm.mul hinv)
  simp only [mul_zero,Real.sqrt_zero] at hs0
  have hs : Tendsto (fun k => Real.sqrt (m k)/(T k)) atTop (𝓝 0) := by
    apply hs0.congr
    intro k
    change Real.sqrt ((m k:ℝ)/T k*(T k)⁻¹) = _
    rw [show (m k:ℝ)/T k*(T k)⁻¹ = (m k:ℝ)/(T k)^2 by simp [div_eq_mul_inv,pow_two,mul_assoc],Real.sqrt_div (by positivity),
      Real.sqrt_sq (hT _).le]
  have hbound : Tendsto (fun k => C*(Real.sqrt (m k)+1)/T k) atTop (𝓝 0) := by
    have h := (hs.add hinv).const_mul C
    simp only [add_zero,mul_zero] at h
    exact h.congr (fun k => by ring)
  have hp : Continuous profile := by unfold profile; fun_prop
  have hdiff := ((hp.continuousAt.tendsto.comp hm).sub_const (profile c)).abs
  simp only [sub_self,abs_zero] at hdiff
  have hL : Tendsto (fun k => ∫ g, |lev g (j k)-profile c| ∂law (m k) (k+1)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => integral_nonneg (fun _ => abs_nonneg _)) _ (by simpa using hbound.add hdiff)
    intro k
    let b := profile ((m k:ℝ)/T k)
    have hh := integral_mono (i_lev (m := m k) (j k) (profile c))
      ((i_lev (m := m k) (j k) b).add (integrable_const |b-profile c|))
      (fun g => abs_sub_le (lev g (j k)) b (profile c))
    change _ ≤ ∫ g, (|lev g (j k)-b|+|b-profile c|) ∂law (m k) (k+1) at hh
    rw [integral_add (i_lev _ _) (integrable_const _)] at hh
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
    apply hh.trans
    have hfin := finite_bound (m k) (k+1) (by omega) (j k)
    simpa only [b,T,C,Nat.cast_add,Nat.cast_one] using add_le_add hfin (le_refl |b-profile c|)
  refine ⟨hL,fun B => ?_⟩
  have hd : 0 < profile c/2 := by linarith [profile_pos c hc]
  have ht := hinv.const_mul B
  simp only [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun k => measureReal_nonneg) _ (by simpa using hL.div_const (profile c/2))
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with k hk
  let μ := law (m k) (k+1)
  let f := fun g : Fin (k+1) → V (m k) => |lev g (j k)-profile c|
  have sub : {g | T k*lev g (j k) ≤ B} ⊆ {g | profile c/2 ≤ f g} := by
    intro g h
    have hh : lev g (j k) ≤ B/T k := (le_div_iff₀ (hT k)).mpr (by simpa [mul_comm] using h)
    change B*(T k)⁻¹ < profile c/2 at hk
    rw [← div_eq_mul_inv] at hk
    change profile c/2 ≤ |lev g (j k)-profile c|
    rw [abs_of_nonpos (by linarith : lev g (j k)-profile c ≤ 0)]
    linarith
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun g => abs_nonneg _) (i_lev (m := m k) (j k) (profile c)) (profile c/2)
  apply (measureReal_mono sub).trans
  apply (le_div_iff₀ hd).mpr
  simpa only [mul_comm] using mark

end Counter450834

open OMA.S_mo_450834 in
theorem OMA.solution : type_of% @OMA.S_mo_450834.main := by
  exact ⟨⟨_,by positivity,fun m n _ hn j => Counter450834.finite_bound m n hn j⟩,Counter450834.asymptotic⟩

